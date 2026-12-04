/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DiffusionMollification

import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Uniqueness of weak divergence-form parabolic solutions on whole space

This module establishes the `L²` energy stability and uniqueness theorem for weak divergence-form
parabolic solutions `∂ₜ u = ∇ · (A(y(t), ·) ∇ u)` on `(a, b) × ℝ^d` by lifting `H¹(ℝ^d)`-valued
solutions to the Gelfand triple `H¹(ℝ^d) ↪ L²(ℝ^d) ↪ H⁻¹(ℝ^d)` (using `H¹₀(ℝ^d) = H¹(ℝ^d)`)
and applying `TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual`.

## Main declarations

- `TauCeti.PDE.IsWeakParabolicDivSolutionOnIoo`: weak divergence-form parabolic solution on a
  general open time interval `(a, b) × ℝ^d`.
- `TauCeti.PDE.isWeakParabolicDivSolutionOn_iff_Ioo`: equivalence with
  `IsWeakParabolicDivSolutionOn T` on `(0, T)`.
- `TauCeti.PDE.IsWeakParabolicDivSolutionOnIoo.mono`,
  `TauCeti.PDE.IsWeakParabolicDivSolutionOnIoo.shift`: interval restriction and time-translation
  invariance of weak solutions.
- `TauCeti.PDE.isWeakParabolicDivSolutionOnIoo_zero`,
  `TauCeti.PDE.not_isWeakParabolicDivSolutionOnIoo_const_one`: positive and negative non-vacuity
  witnesses for `IsWeakParabolicDivSolutionOnIoo`.
- `TauCeti.PDE.weak_parabolic_unique_on_Ioo`, `TauCeti.PDE.weak_parabolic_unique_on`: uniqueness
  of weak divergence-form parabolic solutions for a prescribed continuous curve `y` on `(a, b)` and
  `(0, T)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace PaperLib.PDE
open scoped ENNReal NNReal Topology Distributions InnerProductSpace Matrix

/-! ### 1. Weak solutions on a general open time interval `(a, b)` -/

/-- Weak divergence-form parabolic solution on `(a, b) × ℝ^d`. -/
def IsWeakParabolicDivSolutionOnIoo {d : ℕ} (a b : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Ioo a b, MemWholeSpaceSobolevH1 (u t)) ∧
  ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b ×ˢ univ →
    IntegrableOn (fun t ↦ ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) (Ioo a b) volume ∧
    IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
      ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) (Ioo a b) volume ∧
    -(∫ t in Ioo a b, ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) +
      (∫ t in Ioo a b, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) = 0

/-- Definitional characterization of `IsWeakParabolicDivSolutionOnIoo`. -/
@[grind =]
lemma isWeakParabolicDivSolutionOnIoo_iff {d : ℕ} {a b : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakParabolicDivSolutionOnIoo a b A u ↔
      (∀ t ∈ Ioo a b, MemWholeSpaceSobolevH1 (u t)) ∧
      ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b ×ˢ univ →
        IntegrableOn (fun t ↦ ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) (Ioo a b) volume ∧
        IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) (Ioo a b) volume ∧
        -(∫ t in Ioo a b, ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) +
          (∫ t in Ioo a b, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
            ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) = 0 :=
  Iff.rfl

/-- `IsWeakParabolicDivSolutionOn T` coincides with `IsWeakParabolicDivSolutionOnIoo 0 T`. -/
theorem isWeakParabolicDivSolutionOn_iff_Ioo {d : ℕ} {T : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakParabolicDivSolutionOn T A u ↔ IsWeakParabolicDivSolutionOnIoo 0 T A u := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ψ hcd hcs hts ↦ h2 ψ ⟨hcd, hcs, hts⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ψ hψ ↦ h2 ψ hψ.1 hψ.2.1 hψ.2.2⟩

/-- Restriction of a weak divergence-form parabolic solution to a smaller open time interval
`(a₁, b₁) ⊆ (a₂, b₂)`. -/
theorem IsWeakParabolicDivSolutionOnIoo.mono {d : ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakParabolicDivSolutionOnIoo a₂ b₂ A u) :
    IsWeakParabolicDivSolutionOnIoo a₁ b₁ A u := by
  have hsub : Ioo a₁ b₁ ⊆ Ioo a₂ b₂ := Ioo_subset_Ioo ha hb
  refine ⟨fun t ht ↦ hu.1 t (hsub ht), fun ψ hcd hcs hts ↦ ?_⟩
  obtain ⟨hi1, hi2, hid⟩ := hu.2 ψ hcd hcs (hts.trans (prod_mono_left hsub))
  have hzero_t : ∀ t, t ∉ Ioo a₁ b₁ → ∀ v, deriv (fun s ↦ ψ (s, v)) t = 0 := fun t ht v ↦ by
    have hnot : (t, v) ∉ tsupport ψ := fun h ↦ ht (hts h).1
    have hnhds : (fun s ↦ ψ (s, v)) =ᶠ[𝓝 t] 0 := by
      have ho : (tsupport ψ)ᶜ ∈ 𝓝 (t, v) := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot
      have hc : Continuous (fun s : ℝ ↦ (s, v)) := continuous_id.prodMk continuous_const
      filter_upwards [hc.continuousAt.preimage_mem_nhds ho] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    simpa [deriv_const] using hnhds.deriv_eq
  have hzero_v : ∀ t, t ∉ Ioo a₁ b₁ → ∀ v, gradient (fun w ↦ ψ (t, w)) v = 0 := fun t ht v ↦ by
    have hnot : (t, v) ∉ tsupport ψ := fun h ↦ ht (hts h).1
    have hnhds : (fun w ↦ ψ (t, w)) =ᶠ[𝓝 v] 0 := by
      have ho : (tsupport ψ)ᶜ ∈ 𝓝 (t, v) := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot
      have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (t, w)) :=
        continuous_const.prodMk continuous_id
      filter_upwards [hc.continuousAt.preimage_mem_nhds ho] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    simpa [gradient_fun_const] using hnhds.gradient_eq
  refine ⟨hi1.mono_set hsub, hi2.mono_set hsub, ?_⟩
  rw [← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      (Eventually.of_forall fun t ht ↦ by simp [hzero_t t ht.2]),
    ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      (Eventually.of_forall fun t ht ↦ by simp [hzero_v t ht.2])]
  exact hid

/-- Time-translation invariance of weak divergence-form parabolic solutions: shifting `(A, u)` by
`c` transforms a solution on `(a, b)` into a solution on `(a - c, b - c)`. -/
theorem IsWeakParabolicDivSolutionOnIoo.shift {d : ℕ} {a b c : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsWeakParabolicDivSolutionOnIoo a b A u) :
    IsWeakParabolicDivSolutionOnIoo (a - c) (b - c) (fun t ↦ A (t + c)) (fun t ↦ u (t + c)) := by
  refine ⟨fun t ht ↦ hu.1 (t + c) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun ψ hcd hcs hts ↦ ?_⟩
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ψ (p.1 - c, p.2)
  have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 - c, p.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hcd.comp hshift_cd
  let e : ℝ × EuclideanSpace ℝ (Fin d) ≃ₜ ℝ × EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.subRight c).prodCongr (Homeomorph.refl _)
  have hφ_cs : HasCompactSupport φ := hcs.comp_homeomorph e
  have hφ_ts : tsupport φ ⊆ Ioo a b ×ˢ univ := by
    have hsup : Function.support φ ⊆ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 + c, p.2)) ''
        tsupport ψ := by
      rintro ⟨t, v⟩ htv
      refine ⟨(t - c, v), subset_tsupport ψ htv, ?_⟩
      ext <;> simp
    have hcl : IsClosed ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1 + c, p.2)) '' tsupport ψ) :=
      ((Homeomorph.addRight c).prodCongr (Homeomorph.refl _)).isClosed_image.mpr
        (isClosed_tsupport ψ)
    refine (closure_minimal hsup hcl).trans ?_
    rintro _ ⟨⟨s, v⟩, hsv, rfl⟩
    have hs := (hts hsv).1
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_univ _⟩
  obtain ⟨hi1, hi2, hid⟩ := hu.2 φ hφ_cd hφ_cs hφ_ts
  have hdt : ∀ t v, deriv (fun s ↦ φ (s, v)) (t + c) = deriv (fun s ↦ ψ (s, v)) t := fun t v ↦ by
    have hdiff : DifferentiableAt ℝ (fun s ↦ ψ (s, v)) t := by
      have : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ ψ (s, v)) :=
        hcd.comp (contDiff_id.prodMk contDiff_const)
      exact this.differentiable (by simp) _
    have h1 : HasDerivAt (fun s ↦ ψ (s, v)) (deriv (fun s ↦ ψ (s, v)) t) ((t + c) - c) := by
      rw [add_sub_cancel_right]; exact hdiff.hasDerivAt
    have h2 : HasDerivAt (fun s ↦ s - c) 1 (t + c) := (hasDerivAt_id (t + c)).sub_const c
    have h3 : HasDerivAt ((fun s ↦ ψ (s, v)) ∘ fun s ↦ s - c)
        (deriv (fun s ↦ ψ (s, v)) t * 1) (t + c) := h1.comp (t + c) h2
    simpa [φ, Function.comp_def] using h3.deriv
  have hgv : ∀ t v, gradient (fun w ↦ φ (t + c, w)) v = gradient (fun w ↦ ψ (t, w)) v :=
    fun t v ↦ by simp [φ]
  have hind : ∀ g : ℝ → ℝ, (Ioo (a - c) (b - c)).indicator (fun t ↦ g (t + c)) =
      fun t ↦ (Ioo a b).indicator g (t + c) := fun g ↦ by
    ext t
    by_cases ht : t ∈ Ioo (a - c) (b - c)
    · have ht' : t + c ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [ht, ht']
    · have ht' : t + c ∉ Ioo a b := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [ht, ht']
  have hi1' : IntegrableOn (fun t ↦ ∫ v, u (t + c) v * deriv (fun s ↦ ψ (s, v)) t)
      (Ioo (a - c) (b - c)) volume := by
    have h := ((integrable_indicator_iff measurableSet_Ioo).mpr hi1).comp_add_right c
    rw [← hind, integrable_indicator_iff measurableSet_Ioo] at h
    exact h.congr_fun (fun t _ ↦ by simp_rw [hdt]) measurableSet_Ioo
  have hi2' : IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A (t + c) v).toEuclideanLin (wholeSpaceWeakGradient (u (t + c)) v)))
      (Ioo (a - c) (b - c)) volume := by
    have h := ((integrable_indicator_iff measurableSet_Ioo).mpr hi2).comp_add_right c
    rw [← hind, integrable_indicator_iff measurableSet_Ioo] at h
    exact h.congr_fun (fun t _ ↦ by simp_rw [hgv]) measurableSet_Ioo
  refine ⟨hi1', hi2', ?_⟩
  have heq1 : ∫ t in Ioo (a - c) (b - c), ∫ v, u (t + c) v * deriv (fun s ↦ ψ (s, v)) t =
      ∫ t in Ioo a b, ∫ v, u t v * deriv (fun s ↦ φ (s, v)) t := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    have hfn : (Ioo (a - c) (b - c)).indicator
        (fun t ↦ ∫ v, u (t + c) v * deriv (fun s ↦ ψ (s, v)) t) =
        fun t ↦ (Ioo a b).indicator
          (fun s ↦ ∫ v, u s v * deriv (fun r ↦ φ (r, v)) s) (t + c) := by
      rw [← hind]
      ext t
      by_cases ht : t ∈ Ioo (a - c) (b - c) <;> simp [ht, hdt]
    rw [hfn]
    exact integral_add_right_eq_self _ c
  have heq2 : ∫ t in Ioo (a - c) (b - c), ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A (t + c) v).toEuclideanLin (wholeSpaceWeakGradient (u (t + c)) v)) =
      ∫ t in Ioo a b, ∫ v, inner ℝ (gradient (fun w ↦ φ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v)) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    have hfn : (Ioo (a - c) (b - c)).indicator
        (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A (t + c) v).toEuclideanLin (wholeSpaceWeakGradient (u (t + c)) v))) =
        fun t ↦ (Ioo a b).indicator
          (fun s ↦ ∫ v, inner ℝ (gradient (fun w ↦ φ (s, w)) v)
            ((A s v).toEuclideanLin (wholeSpaceWeakGradient (u s) v))) (t + c) := by
      rw [← hind]
      ext t
      by_cases ht : t ∈ Ioo (a - c) (b - c) <;> simp [ht, hgv]
    rw [hfn]
    exact integral_add_right_eq_self _ c
  rw [heq1, heq2]
  exact hid

/-- The identically zero function is a weak divergence-form parabolic solution on `(a, b) × ℝ^d`
for any diffusion matrix field `A`. -/
theorem isWeakParabolicDivSolutionOnIoo_zero {d : ℕ} (a b : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsWeakParabolicDivSolutionOnIoo a b A (fun _ _ ↦ 0) := by
  refine ⟨fun _ _ ↦ memWholeSpaceSobolevH1_zero, fun ψ _ _ _ ↦ ?_⟩
  have hgrad : ∀ t, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
      ((A t v).toEuclideanLin
        (wholeSpaceWeakGradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) v)) = 0 :=
    fun t ↦ by
      have hae : (fun v ↦ inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A t v).toEuclideanLin
            (wholeSpaceWeakGradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) v))) =ᵐ[volume]
          fun _ ↦ 0 :=
        wholeSpaceWeakGradient_zero_ae.mono fun v hv ↦ by
          change inner ℝ _ ((A t v).toEuclideanLin (wholeSpaceWeakGradient 0 v)) = 0
          rw [hv]; simp
      rw [integral_congr_ae hae, integral_zero]
  refine ⟨by simp, ?_, ?_⟩
  · simp_rw [hgrad]; exact integrableOn_zero
  · simp_rw [hgrad]; simp

/-- For $d \ge 1$ and $a < b$, the constant function $u \equiv 1$ is not a weak divergence-form
parabolic solution on `(a, b) × ℝ^d`. -/
theorem not_isWeakParabolicDivSolutionOnIoo_const_one {d : ℕ} [NeZero d] {a b : ℝ} (hab : a < b)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ¬IsWeakParabolicDivSolutionOnIoo a b A (fun _ _ ↦ (1 : ℝ)) :=
  fun h ↦ not_memWholeSpaceSobolevH1_const_one (h.1 ((a + b) / 2) ⟨by linarith, by linarith⟩)

/-! ### 2. Lifting `H¹(ℝ^d)` functions to `W1p volume ⊤ 2` and energy operators -/

private def liftW1p {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 := by
  classical
  exact if h : MemWholeSpaceSobolevH1 f then h.exists_w1p.choose else 0

private lemma value_liftW1p_ae {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWholeSpaceSobolevH1 f) :
    (W1p.value (liftW1p f) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f := by
  classical
  simp only [liftW1p, hf, ↓reduceDIte]
  exact hf.exists_w1p.choose_spec.1

private lemma gradient_liftW1p_ae {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWholeSpaceSobolevH1 f) :
    (W1p.gradient (liftW1p f) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      wholeSpaceWeakGradient f := by
  classical
  simp only [liftW1p, hf, ↓reduceDIte]
  exact hf.exists_w1p.choose_spec.2

private lemma ae_restrict_top_of_ae {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), p x := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma norm_Lp_sub_eq_lpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {a b : Lp E 2 μ}
    {f g : EuclideanSpace ℝ (Fin d) → E}
    (ha : (a : EuclideanSpace ℝ (Fin d) → E) =ᵐ[μ] f)
    (hb : (b : EuclideanSpace ℝ (Fin d) → E) =ᵐ[μ] g) :
    ‖a - b‖ = lpNorm (f - g) 2 μ := by
  rw [Lp.norm_def, lpNorm]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub a b, ha, hb] with x hx h1 h2
  rw [hx, Pi.sub_apply, Pi.sub_apply, h1, h2]

private lemma norm_valueL_liftW1p_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWholeSpaceSobolevH1 f) (hg : MemWholeSpaceSobolevH1 g) :
    ‖W1p.valueL (liftW1p f - liftW1p g)‖ = lpNorm (f - g) 2 volume := by
  rw [map_sub, W1p.valueL_apply, W1p.valueL_apply,
    norm_Lp_sub_eq_lpNorm (ae_restrict_top_of_ae (value_liftW1p_ae hf))
      (ae_restrict_top_of_ae (value_liftW1p_ae hg)), lpNorm, lpNorm,
    Opens.coe_top, Measure.restrict_univ]

private lemma norm_liftW1p_sub_le {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemWholeSpaceSobolevH1 f) (hg : MemWholeSpaceSobolevH1 g) :
    ‖liftW1p f - liftW1p g‖ ≤
      lpNorm (f - g) 2 volume +
        lpNorm (wholeSpaceWeakGradient f - wholeSpaceWeakGradient g) 2 volume := by
  have hsq : ‖liftW1p f - liftW1p g‖ ^ 2 =
      ‖W1p.value (liftW1p f - liftW1p g)‖ ^ 2 +
      ‖W1p.gradient (liftW1p f - liftW1p g)‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (liftW1p f - liftW1p g)
  have hv : ‖W1p.value (liftW1p f - liftW1p g)‖ = lpNorm (f - g) 2 volume := by
    rw [← W1p.valueL_apply, norm_valueL_liftW1p_sub hf hg]
  have hgr : ‖W1p.gradient (liftW1p f - liftW1p g)‖ =
      lpNorm (wholeSpaceWeakGradient f - wholeSpaceWeakGradient g) 2 volume := by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
      norm_Lp_sub_eq_lpNorm (ae_restrict_top_of_ae (gradient_liftW1p_ae hf))
        (ae_restrict_top_of_ae (gradient_liftW1p_ae hg)), lpNorm, lpNorm,
      Opens.coe_top, Measure.restrict_univ]
  have h0 : 0 ≤ lpNorm (f - g) 2 volume := ENNReal.toReal_nonneg
  have h1 : 0 ≤ lpNorm (wholeSpaceWeakGradient f - wholeSpaceWeakGradient g) 2 volume :=
    ENNReal.toReal_nonneg
  rw [hv, hgr] at hsq
  have hle : ‖liftW1p f - liftW1p g‖ ^ 2 ≤
      (lpNorm (f - g) 2 volume +
        lpNorm (wholeSpaceWeakGradient f - wholeSpaceWeakGradient g) 2 volume) ^ 2 := by
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg h0 h1)).mp hle

/-- Uniform ellipticity and local parameter-Lipschitz bounds on a non-convex compact subset `K ⊆ U`
of an open set `U`, obtained by thickening `K` into a compact neighborhood inside `U`. -/
private structure CompactDiffusionBounds {d m : ℕ}
    (U K : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (lam Lam C_A r : ℝ) : Prop where
  open_U : IsOpen U
  isElliptic : IsUniformlyEllipticDiffusion U A
  r_pos : 0 < r
  thick_sub : Metric.cthickening r K ⊆ U
  thick_compact : IsCompact (Metric.cthickening r K)
  lam_pos : 0 < lam
  lam_le_Lam : lam ≤ Lam
  C_A_nonneg : 0 ≤ C_A
  elliptic : ∀ y ∈ Metric.cthickening r K, ∀ v ξ,
    lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A y v).toEuclideanLin ξ) ∧
    inner ℝ ξ ((A y v).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2
  deriv_bounds : ∀ i j, ∀ y ∈ Metric.cthickening r K, ∀ v,
    ‖fderiv ℝ (fun w ↦ A y w i j) v‖ ≤ C_A ∧
    ‖fderiv ℝ (fun z ↦ A z v i j) y‖ ≤ C_A ∧
    ‖iteratedFDeriv ℝ 2 (fun w ↦ A y w i j) v‖ ≤ C_A

private lemma exists_compactDiffusionBounds {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hU_open : IsOpen U) (hA : IsUniformlyEllipticDiffusion U A)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ lam Lam C_A r : ℝ, CompactDiffusionBounds U K A lam Lam C_A r := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hK.exists_cthickening_subset_open hU_open hKU
  obtain ⟨δ₂, hδ₂, hcomp₂⟩ := hK.exists_isCompact_cthickening
  set r := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  have hthick_sub : Metric.cthickening r K ⊆ U :=
    (Metric.cthickening_mono (min_le_left _ _) K).trans hsub₁
  have hthick_comp : IsCompact (Metric.cthickening r K) :=
    hcomp₂.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) K)
  obtain ⟨lam, Lam, hlam, hle, hell⟩ := hA.2.2.1 _ hthick_sub hthick_comp
  obtain ⟨C_A, hCA0, hCA⟩ := hA.2.2.2 _ hthick_sub hthick_comp
  exact ⟨lam, Lam, C_A, r,
    ⟨hU_open, hA, hr, hthick_sub, hthick_comp, hlam, hle, hCA0, hell, hCA⟩⟩

private lemma CompactDiffusionBounds.ball_diffusionBoundsOn {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ K) :
    DiffusionBoundsOn U (Metric.closedBall y₀ r) A lam Lam C_A := by
  have hsub_thick : Metric.closedBall y₀ r ⊆ Metric.cthickening r K := fun z hz ↦
    Metric.mem_cthickening_of_dist_le z y₀ r K hy₀ (Metric.mem_closedBall.mp hz)
  exact ⟨hB.isElliptic, hsub_thick.trans hB.thick_sub, isCompact_closedBall y₀ r,
    convex_closedBall y₀ r, hB.lam_pos, hB.lam_le_Lam, hB.C_A_nonneg,
    fun z hz v ξ ↦ hB.elliptic z (hsub_thick hz) v ξ,
    fun i j z hz v ↦ hB.deriv_bounds i j z (hsub_thick hz) v⟩

private lemma matrixBilinearForm_eq_inner_toEuclideanLin {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (η ξ : EuclideanSpace ℝ (Fin d)) :
    matrixBilinearForm M η ξ = inner ℝ η (M.toEuclideanLin ξ) := by
  rw [matrixBilinearForm_apply, PiLp.inner_apply]
  simp only [dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma CompactDiffusionBounds.uniformlyEllipticOn {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ K) :
    UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ (Fin d))) (A y) lam Lam := by
  have hball := hB.ball_diffusionBoundsOn hy
  have hy_mem : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hB.r_pos.le
  refine UniformlyEllipticOn.of_bounds hB.lam_pos hB.lam_le_Lam (fun {x} _ ξ ↦ ?_)
    (fun {x} _ η ξ ↦ ?_)
  · rw [← matrixBilinearForm_self, matrixBilinearForm_eq_inner_toEuclideanLin]
    exact (hball.elliptic y hy_mem x ξ).1
  · rw [← matrixBilinearForm_apply, matrixBilinearForm_eq_inner_toEuclideanLin]
    calc |inner ℝ η ((A y x).toEuclideanLin ξ)|
        ≤ ‖η‖ * ‖(A y x).toEuclideanLin ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖η‖ * (Lam * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (hball.norm_toEuclideanLin_le hy_mem x ξ) (norm_nonneg _)
      _ = Lam * ‖η‖ * ‖ξ‖ := by ring

private lemma CompactDiffusionBounds.aestronglyMeasurable_A {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ K) :
    AEStronglyMeasurable (A y)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hball := hB.ball_diffusionBoundsOn hy
  have hy_mem : y ∈ Metric.closedBall y r := Metric.mem_closedBall_self hB.r_pos.le
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (A y w : Fin d → Fin d → ℝ)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (hball.contDiff_space hy_mem i j).continuous
  exact Continuous.aestronglyMeasurable (β := Fin d → Fin d → ℝ) hcont

private lemma CompactDiffusionBounds.memLp_energyIntegrand {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ K) :
    MemLp (fun x ↦ energyIntegrand (A y x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hell := hB.uniformlyEllipticOn hy
  exact memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
    hell.upper_nonneg (hB.aestronglyMeasurable_A hy)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun x _ η ξ ↦ hell.upper_bound (mem_univ x) η ξ)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma norm_energyFormH1_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    (hdist : ‖y₁ - y₂‖ ≤ r)
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    ‖energyFormH1 (A y₁) 0 0 u v - energyFormH1 (A y₂) 0 0 u v‖ ≤
      (d : ℝ) * C_A * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖ := by
  have hball := hB.ball_diffusionBoundsOn hy₁
  have hy₁_b : y₁ ∈ Metric.closedBall y₁ r := Metric.mem_closedBall_self hB.r_pos.le
  have hy₂_b : y₂ ∈ Metric.closedBall y₁ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hdist
  have hCnn : 0 ≤ (d : ℝ) * C_A * ‖y₁ - y₂‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hB.C_A_nonneg) (norm_nonneg _)
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hsub_pt : ∀ x,
      matrixBilinearForm (A y₁ x) (W1p.gradient v x) (W1p.gradient u x) -
      matrixBilinearForm (A y₂ x) (W1p.gradient v x) (W1p.gradient u x) =
      matrixBilinearForm (A y₁ x - A y₂ x) (W1p.gradient v x) (W1p.gradient u x) :=
    fun x ↦ by simp [matrixBilinearForm_apply]
  have hint1 : Integrable (fun x ↦ matrixBilinearForm (A y₁ x)
      (W1p.gradient v x) (W1p.gradient u x)) volume := by
    have h := (hB.uniformlyEllipticOn hy₁).integrable_energyIntegrand_jetField
      (mu := volume) (Omega := ⊤) (b := 0) (c := 0) (beta := 0) (gamma := 0)
      (hB.aestronglyMeasurable_A hy₁) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u v
    simpa [Opens.coe_top, Measure.restrict_univ, energyIntegrand_apply] using h
  have hint2 : Integrable (fun x ↦ matrixBilinearForm (A y₂ x)
      (W1p.gradient v x) (W1p.gradient u x)) volume := by
    have h := (hB.uniformlyEllipticOn hy₂).integrable_energyIntegrand_jetField
      (mu := volume) (Omega := ⊤) (b := 0) (c := 0) (beta := 0) (gamma := 0)
      (hB.aestronglyMeasurable_A hy₂) aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u v
    simpa [Opens.coe_top, Measure.restrict_univ, energyIntegrand_apply] using h
  rw [← integral_sub hint1 hint2]
  have hnorm_pt : ∀ x,
      ‖matrixBilinearForm (A y₁ x) (W1p.gradient v x) (W1p.gradient u x) -
        matrixBilinearForm (A y₂ x) (W1p.gradient v x) (W1p.gradient u x)‖ ≤
      ((d : ℝ) * C_A * ‖y₁ - y₂‖) * (‖W1p.gradient v x‖ * ‖W1p.gradient u x‖) := fun x ↦ by
    rw [hsub_pt x, matrixBilinearForm_apply, Real.norm_eq_abs]
    set η := W1p.gradient v x
    set ξ := W1p.gradient u x
    have hsum : η ⬝ᵥ ((A y₁ x - A y₂ x) *ᵥ ξ) =
        ∑ i : Fin d, ∑ j : Fin d, (A y₁ x i j - A y₂ x i j) * η i * ξ j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    calc |∑ i : Fin d, ∑ j : Fin d, (A y₁ x i j - A y₂ x i j) * η i * ξ j|
        ≤ ∑ i : Fin d, ∑ j : Fin d, |(A y₁ x i j - A y₂ x i j) * η i * ξ j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, (C_A * ‖y₁ - y₂‖) * |η i| * |ξ j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (hball.abs_sub_param_le hB.open_U hy₁_b hy₂_b i j x) (abs_nonneg _))
              (abs_nonneg _)
      _ = (C_A * ‖y₁ - y₂‖) * ((∑ i : Fin d, |η i|) * (∑ j : Fin d, |ξ j|)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (C_A * ‖y₁ - y₂‖) * ((Real.sqrt d * ‖η‖) * (Real.sqrt d * ‖ξ‖)) := by
          have hcs : ∀ w : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, |w i| ≤ Real.sqrt d * ‖w‖ := by
            intro w
            have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
              (f := fun _ : Fin d ↦ (1 : ℝ)) (g := fun i ↦ |w i|)
            simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, sq_abs] at h1
            have hnw : ∑ i : Fin d, (w i) ^ 2 = ‖w‖ ^ 2 := by
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              simp [Real.norm_eq_abs, sq_abs]
            rw [hnw] at h1
            have hsq' : (∑ i : Fin d, |w i|) ^ 2 ≤ (Real.sqrt d * ‖w‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; exact h1
            exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq'
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hcs η) (hcs ξ) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
            (mul_nonneg hB.C_A_nonneg (norm_nonneg _))
      _ = ((d : ℝ) * C_A * ‖y₁ - y₂‖) * (‖η‖ * ‖ξ‖) := by
          have hsd : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
          calc C_A * ‖y₁ - y₂‖ * (Real.sqrt d * ‖η‖ * (Real.sqrt d * ‖ξ‖))
              = (Real.sqrt d * Real.sqrt d) * C_A * ‖y₁ - y₂‖ * (‖η‖ * ‖ξ‖) := by ring
            _ = ((d : ℝ) * C_A * ‖y₁ - y₂‖) * (‖η‖ * ‖ξ‖) := by rw [hsd]
  have hgu : MemLp (fun x ↦ ‖W1p.gradient u x‖) 2 volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.gradient u)).norm
  have hgv : MemLp (fun x ↦ ‖W1p.gradient v x‖) 2 volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using (Lp.memLp (W1p.gradient v)).norm
  have hint_prod : Integrable (fun x ↦ ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖) volume :=
    hgv.integrable_mul hgu
  have hint_mul_le : ∫ x, ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖ ≤ ‖u‖ * ‖v‖ := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by simpa using hgv) (by simpa using hgu)
    have hgrad_le : ∀ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
        (∫ x, ‖W1p.gradient w x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖w‖ := fun w ↦ by
      have hsq : ∫ x, ‖W1p.gradient w x‖ ^ (2 : ℝ) = ‖W1p.gradient w‖ ^ 2 := by
        simpa [Real.rpow_two, Opens.coe_top, Measure.restrict_univ] using
          W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w
      rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      have hnw := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
      have : ‖W1p.gradient w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W1p.value w‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    calc ∫ x, ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖
        ≤ (∫ x, ‖W1p.gradient v x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖W1p.gradient u x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
      _ ≤ ‖v‖ * ‖u‖ := mul_le_mul (hgrad_le v) (hgrad_le u)
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          (norm_nonneg _)
      _ = ‖u‖ * ‖v‖ := mul_comm _ _
  calc ‖∫ x, (matrixBilinearForm (A y₁ x) (W1p.gradient v x) (W1p.gradient u x) -
        matrixBilinearForm (A y₂ x) (W1p.gradient v x) (W1p.gradient u x))‖
      ≤ ∫ x, ‖matrixBilinearForm (A y₁ x) (W1p.gradient v x) (W1p.gradient u x) -
        matrixBilinearForm (A y₂ x) (W1p.gradient v x) (W1p.gradient u x)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x, ((d : ℝ) * C_A * ‖y₁ - y₂‖) * (‖W1p.gradient v x‖ * ‖W1p.gradient u x‖) :=
        integral_mono (hint1.sub hint2).norm (hint_prod.const_mul _) hnorm_pt
    _ = ((d : ℝ) * C_A * ‖y₁ - y₂‖) * ∫ x, ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖ :=
        integral_const_mul _ _
    _ ≤ ((d : ℝ) * C_A * ‖y₁ - y₂‖) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hint_mul_le hCnn
    _ = (d : ℝ) * C_A * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖ := by ring

/-! ### 3. Weak time derivative in the Gelfand triple and `L²` energy stability -/

private abbrev wholeValueL (d : ℕ) :=
  W1p.valueL (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := ⊤) (p := 2)

private lemma continuousOn_bilinear_apply {E V : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b r Lam C : ℝ}
    (hr : 0 < r) (hLam : 0 ≤ Lam) (hC : 0 ≤ C)
    {y : ℝ → E} (hy : ContinuousOn y (Icc a b))
    {w : ℝ → V} (hw : ContinuousOn w (Icc a b))
    {B : ℝ → V →L[ℝ] StrongDual ℝ V}
    (hB_norm : ∀ s ∈ Icc a b, ∀ u v, ‖B s u v‖ ≤ Lam * ‖u‖ * ‖v‖)
    (hB_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖y s - y t‖ ≤ r →
      ∀ u v, ‖B s u v - B t u v‖ ≤ C * ‖y s - y t‖ * ‖u‖ * ‖v‖) :
    ContinuousOn (fun t ↦ B t (w t)) (Icc a b) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnear : ∀ᶠ s in 𝓝[Icc a b] t, ‖y s - y t‖ < r :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (hy t ht)).eventually (Iio_mem_nhds hr)
  have h1 : ∀ᶠ s in 𝓝[Icc a b] t,
      ‖B s (w s) - B t (w t)‖ ≤ Lam * ‖w s - w t‖ + (C * ‖w t‖) * ‖y s - y t‖ := by
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hlt
    have hbd_nn : 0 ≤ Lam * ‖w s - w t‖ + (C * ‖w t‖) * ‖y s - y t‖ :=
      add_nonneg (mul_nonneg hLam (norm_nonneg _))
        (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (norm_nonneg _))
    refine ContinuousLinearMap.opNorm_le_bound _ hbd_nn fun v ↦ ?_
    have hsplit : (B s (w s) - B t (w t)) v =
        B s (w s - w t) v + (B s (w t) v - B t (w t) v) := by
      rw [sub_apply, map_sub, sub_apply]
      ring
    rw [hsplit]
    calc ‖B s (w s - w t) v + (B s (w t) v - B t (w t) v)‖
        ≤ ‖B s (w s - w t) v‖ + ‖B s (w t) v - B t (w t) v‖ := norm_add_le _ _
      _ ≤ Lam * ‖w s - w t‖ * ‖v‖ + C * ‖y s - y t‖ * ‖w t‖ * ‖v‖ :=
          add_le_add (hB_norm s hs (w s - w t) v) (hB_lip s hs t ht hlt.le (w t) v)
      _ = (Lam * ‖w s - w t‖ + (C * ‖w t‖) * ‖y s - y t‖) * ‖v‖ := by ring
  have h2 : Tendsto (fun s ↦ Lam * ‖w s - w t‖ + (C * ‖w t‖) * ‖y s - y t‖)
      (𝓝[Icc a b] t) (𝓝 0) := by
    have ha := (tendsto_iff_norm_sub_tendsto_zero.mp (hw t ht)).const_mul Lam
    have hb := (tendsto_iff_norm_sub_tendsto_zero.mp (hy t ht)).const_mul (C * ‖w t‖)
    simpa using ha.add hb
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h1 h2

private lemma locallyIntegrableOn_Ioo_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) :
    LocallyIntegrableOn g (Ioo a b) volume :=
  (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self).locallyIntegrableOn

private lemma memLp_two_Ioo_of_continuousOn_Icc {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) :
    MemLp g 2 (volume.restrict (Ioo a b)) :=
  (memLp_two_iff_integrable_sq_norm
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
    (((continuous_pow 2).comp_continuousOn hg.norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

private lemma hasWeakLineDerivOn_neg_strongDual_of_dense {V ι : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a b : ℝ} (e : ι → V)
    (hS : ∀ L₁ L₂ : StrongDual ℝ V, (∀ η, L₁ (e η) = L₂ (e η)) → L₁ = L₂)
    {F G : ℝ → StrongDual ℝ V}
    (hF_cont : ContinuousOn F (Icc a b)) (hG_cont : ContinuousOn G (Icc a b))
    (hid : ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ), ∀ η : ι,
      -(∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t * F t (e η)) +
        (∫ t in Ioo a b, (φ : ℝ → ℝ) t * G t (e η)) = 0) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ F (fun t ↦ -(G t)) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    locallyIntegrableOn_Ioo_of_continuousOn_Icc hF_cont,
    locallyIntegrableOn_Ioo_of_continuousOn_Icc hG_cont.neg, fun φ ↦ ?_⟩
  refine hS _ _ fun η ↦ ?_
  have hsupp_φ : tsupport (φ : ℝ → ℝ) ⊆ Ioo a b := φ.tsupport_subset
  have hcomp_φ : IsCompact (tsupport (φ : ℝ → ℝ)) := φ.hasCompactSupport
  have hzero_f1 : ∀ t, t ∉ tsupport (φ : ℝ → ℝ) →
      lineDeriv ℝ (φ : ℝ → ℝ) t 1 • F t = 0 := fun t ht ↦ by
    have hnhds : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
      filter_upwards [(isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds ht] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have hd0 : lineDeriv ℝ (φ : ℝ → ℝ) t 1 = 0 := by
      rw [lineDeriv_one]; simpa [deriv_const] using hnhds.deriv_eq
    rw [hd0, zero_smul]
  have hzero_f2 : ∀ t, t ∉ tsupport (φ : ℝ → ℝ) → (φ : ℝ → ℝ) t • (-(G t)) = 0 := fun t ht ↦ by
    rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]
  have hcont_f1 : ContinuousOn (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • F t)
      (tsupport (φ : ℝ → ℝ)) := by
    have hld : Continuous (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1) := by
      simp_rw [lineDeriv_one]; exact φ.contDiff.continuous_deriv (by simp)
    exact hld.continuousOn.smul (hF_cont.mono (hsupp_φ.trans Ioo_subset_Icc_self))
  have hcont_f2 : ContinuousOn (fun t ↦ (φ : ℝ → ℝ) t • (-(G t))) (tsupport (φ : ℝ → ℝ)) :=
    φ.contDiff.continuous.continuousOn.smul (hG_cont.neg.mono (hsupp_φ.trans Ioo_subset_Icc_self))
  have hint_f1 : Integrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • F t) volume := by
    rw [← integrableOn_univ, ← union_compl_self (tsupport (φ : ℝ → ℝ)), integrableOn_union]
    exact ⟨hcont_f1.integrableOn_compact hcomp_φ,
      (integrableOn_zero (μ := volume) (s := (tsupport (φ : ℝ → ℝ))ᶜ)).congr_fun
        (fun t ht ↦ (hzero_f1 t ht).symm)
        (isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.measurableSet⟩
  have hint_f2 : Integrable (fun t ↦ (φ : ℝ → ℝ) t • (-(G t))) volume := by
    rw [← integrableOn_univ, ← union_compl_self (tsupport (φ : ℝ → ℝ)), integrableOn_union]
    exact ⟨hcont_f2.integrableOn_compact hcomp_φ,
      (integrableOn_zero (μ := volume) (s := (tsupport (φ : ℝ → ℝ))ᶜ)).congr_fun
        (fun t ht ↦ (hzero_f2 t ht).symm)
        (isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.measurableSet⟩
  have hL1 : (∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • F t ∂volume) (e η) =
      ∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t * F t (e η) := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ (e η)).integral_comp_comm hint_f1
    change (ContinuousLinearMap.apply ℝ ℝ (e η)) (∫ t, _) = _
    rw [← happ, ← integral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
        lineDeriv_one]
    · rw [indicator_of_notMem ht, hzero_f1 t fun h ↦ ht (hsupp_φ h), map_zero]
  have hL2 : (-∫ t, (φ : ℝ → ℝ) t • (-(G t)) ∂volume) (e η) =
      ∫ t in Ioo a b, (φ : ℝ → ℝ) t * G t (e η) := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ (e η)).integral_comp_comm hint_f2
    change -((ContinuousLinearMap.apply ℝ ℝ (e η)) (∫ t, _)) = _
    rw [← happ, ← integral_neg, ← integral_indicator measurableSet_Ioo]
    congr 1; ext t
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
        neg_apply, mul_neg, neg_neg]
    · rw [indicator_of_notMem ht, hzero_f2 t fun h ↦ ht (hsupp_φ h), map_zero, neg_zero]
  rw [hL1, hL2]
  linarith [hid φ η]

private lemma l2_diff_le_of_gelfandDual_bilinear {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b lam : ℝ} (hlam : 0 < lam)
    (ι : V →L[ℝ] H) (E : ℝ → V →L[ℝ] StrongDual ℝ V)
    {u₁ u₂ : ℝ → V}
    (hu₁_cont : ContinuousOn u₁ (Icc a b)) (hu₂_cont : ContinuousOn u₂ (Icc a b))
    (hE₁_cont : ContinuousOn (fun s ↦ E s (u₁ s)) (Icc a b))
    (hE₂_cont : ContinuousOn (fun s ↦ E s (u₂ s)) (Icc a b))
    (hw₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun s ↦ ι.gelfandDual (ι (u₁ s))) (fun s ↦ -(E s (u₁ s))) 1)
    (hw₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun s ↦ ι.gelfandDual (ι (u₂ s))) (fun s ↦ -(E s (u₂ s))) 1)
    (hgard : ∀ s ∈ Ioo a b, ∀ z : V, lam / 2 * ‖z‖ ^ 2 - lam / 2 * ‖ι z‖ ^ 2 ≤ E s z z)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖ι (u₁ t - u₂ t)‖ ^ 2 ≤ Real.exp (lam * (t - a)) * ‖ι (u₁ a - u₂ a)‖ ^ 2 := by
  let v : ℝ → V := fun s ↦ u₁ s - u₂ s
  let v' : ℝ → StrongDual ℝ V := fun s ↦ -(E s (v s))
  have hv_cont : ContinuousOn v (Icc a b) := hu₁_cont.sub hu₂_cont
  have hv'_eq : v' = fun s ↦ -(E s (u₁ s)) - -(E s (u₂ s)) := by
    funext s
    simp only [v', v, map_sub, neg_sub]
    abel
  have hv'_cont : ContinuousOn v' (Icc a b) := by
    rw [hv'_eq]; exact hE₁_cont.neg.sub hE₂_cont.neg
  have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun s ↦ ι.gelfandDual (ι (v s))) v' 1 := by
    have hfun : (fun s ↦ ι.gelfandDual (ι (v s))) =
        (fun s ↦ ι.gelfandDual (ι (u₁ s))) - (fun s ↦ ι.gelfandDual (ι (u₂ s))) := by
      funext s; simp [v, map_sub]
    rw [hfun, hv'_eq]
    exact hw₁.sub hw₂
  have hv_mem : MemLp v 2 (volume.restrict (Ioo a b)) := memLp_two_Ioo_of_continuousOn_Icc hv_cont
  have hv'_mem : MemLp v' 2 (volume.restrict (Ioo a b)) :=
    memLp_two_Ioo_of_continuousOn_Icc hv'_cont
  have hgard_ae : ∀ᵐ s ∂volume.restrict (Ioo a b),
      ∀ z : V, lam / 2 * ‖z‖ ^ 2 - lam / 2 * ‖ι z‖ ^ 2 ≤ E s z z :=
    ae_restrict_of_forall_mem measurableSet_Ioo hgard
  have heq_pde : ∀ᵐ s ∂volume.restrict (Ioo a b), v' s + E s (v s) = 0 :=
    Eventually.of_forall fun s ↦ neg_add_cancel _
  have hw_cont : ContinuousOn (fun s ↦ ι (v s)) (Icc a b) :=
    fun s hs ↦ ι.continuous.continuousAt.comp_continuousWithinAt (hv_cont s hs)
  have hest := hw.norm_sq_add_mul_integral_le_of_gelfandDual
    (f := 0) (α := lam / 2) (β := lam / 2)
    hv_mem hv'_mem (MemLp.zero) (half_pos hlam) (half_pos hlam).le
    hgard_ae heq_pde hw_cont EventuallyEq.rfl ht
  have hint_nn : 0 ≤ lam / 2 * ∫ s in a..t, ‖v s‖ ^ 2 :=
    mul_nonneg (half_pos hlam).le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, intervalIntegral.integral_zero,
    mul_zero, add_zero] at hest
  have hexp_eq : 2 * (lam / 2) * (t - a) = lam * (t - a) := by ring
  rw [hexp_eq] at hest
  exact (le_add_of_nonneg_right hint_nn).trans hest

private def energyOpAt {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ K) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 →L[ℝ]
      StrongDual ℝ (W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :=
  let L := energyFormH1L (hB.memLp_energyIntegrand hy)
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ L u v)
      (fun u₁ u₂ v ↦ by simp [map_add])
      (fun c u v ↦ by simp [map_smul])
      (fun u v₁ v₂ ↦ map_add (L u) v₁ v₂)
      (fun c u v ↦ map_smul (L u) c v))
    Lam fun u v ↦ by
      change ‖L u v‖ ≤ Lam * ‖u‖ * ‖v‖
      rw [energyFormH1L_apply]
      have h := (hB.uniformlyEllipticOn hy).norm_energyFormH1_le
        (b := 0) (c := 0) (beta := 0) (gamma := 0)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u v
      simpa [mul_assoc] using h

private def energyOpOnIcc {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {a b : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hyK : ∀ t ∈ Icc a b, y t ∈ K) (t : ℝ) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 →L[ℝ]
      StrongDual ℝ (W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) := by
  classical
  exact if ht : t ∈ Icc a b then energyOpAt hB (hyK t ht) else 0

private lemma energyOpOnIcc_apply_apply {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {a b : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hyK : ∀ t ∈ Icc a b, y t ∈ K) {t : ℝ} (ht : t ∈ Icc a b)
    (u v : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) :
    energyOpOnIcc hB hyK t u v = energyFormH1 (A (y t)) 0 0 u v := by
  classical
  simp only [energyOpOnIcc, ht, ↓reduceDIte, energyOpAt, LinearMap.mkContinuous₂_apply,
    LinearMap.mk₂_apply, energyFormH1L_apply]

private lemma strongDual_eq_of_eq_on_testFunctions {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    (L₁ L₂ : StrongDual ℝ (W1p mu ⊤ 2))
    (h : ∀ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      L₁ (W1p.ofTestFunctionₗ mu ⊤ 2 η) = L₂ (W1p.ofTestFunctionₗ mu ⊤ 2 η)) :
    L₁ = L₂ := by
  ext z
  exact w1p0Submodule_subset_of_isClosed (isClosed_eq L₁.continuous L₂.continuous) h
    (W1p.mem_w1p0Submodule_top (by norm_num) z)

private lemma continuousOn_energyOp_apply {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {a b : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Icc a b)) (hyK : ∀ t ∈ Icc a b, y t ∈ K)
    {w : ℝ → W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    (hw_cont : ContinuousOn w (Icc a b)) :
    ContinuousOn (fun t ↦ energyOpOnIcc hB hyK t (w t)) (Icc a b) := by
  refine continuousOn_bilinear_apply hB.r_pos (hB.lam_pos.le.trans hB.lam_le_Lam)
    (mul_nonneg (Nat.cast_nonneg d) hB.C_A_nonneg) hy_cont hw_cont
    (fun s hs u v ↦ ?_) (fun s hs t ht hdist u v ↦ ?_)
  · rw [energyOpOnIcc_apply_apply hB hyK hs]
    have h := (hB.uniformlyEllipticOn (hyK s hs)).norm_energyFormH1_le
      (b := 0) (c := 0) (beta := 0) (gamma := 0)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) u v
    simpa [mul_assoc] using h
  · rw [energyOpOnIcc_apply_apply hB hyK hs, energyOpOnIcc_apply_apply hB hyK ht]
    exact norm_energyFormH1_sub_le hB (hyK s hs) (hyK t ht) hdist u v

private lemma hasWeakLineDerivOn_of_isWeakParabolicDivSolutionOnIoo {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {a b : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Icc a b)) (hyK : ∀ t ∈ Icc a b, y t ∈ K)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_H1 : ∀ t ∈ Icc a b, MemWholeSpaceSobolevH1 (u t))
    (hu_cont : ContinuousOn (fun t ↦ liftW1p (u t)) (Icc a b))
    (hu_weak : IsWeakParabolicDivSolutionOnIoo a b (fun t v ↦ A (y t) v) u) :
    ContinuousOn (fun t ↦ energyOpOnIcc hB hyK t (liftW1p (u t))) (Icc a b) ∧
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (wholeValueL d).gelfandDual (wholeValueL d (liftW1p (u t))))
      (fun t ↦ -(energyOpOnIcc hB hyK t (liftW1p (u t)))) 1 := by
  have hval_cont : ContinuousOn
      (fun t ↦ (wholeValueL d).gelfandDual (wholeValueL d (liftW1p (u t)))) (Icc a b) :=
    fun t ht ↦ ((wholeValueL d).gelfandDual.continuous.comp
      (wholeValueL d).continuous).continuousAt.comp_continuousWithinAt (hu_cont t ht)
  have hE_cont : ContinuousOn (fun t ↦ energyOpOnIcc hB hyK t (liftW1p (u t))) (Icc a b) :=
    continuousOn_energyOp_apply hB hy_cont hyK hu_cont
  refine ⟨hE_cont, hasWeakLineDerivOn_neg_strongDual_of_dense
    (W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    strongDual_eq_of_eq_on_testFunctions hval_cont hE_cont fun φ η ↦ ?_⟩
  let zη : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 :=
    W1p.ofTestFunctionₗ volume ⊤ 2 η
  have hL1 : (∫ t in Ioo a b, deriv (φ : ℝ → ℝ) t *
        (wholeValueL d).gelfandDual (wholeValueL d (liftW1p (u t))) zη) =
      ∫ t in Ioo a b, ∫ v,
        u t v * deriv (fun s ↦ (φ : ℝ → ℝ) s * (η : EuclideanSpace ℝ (Fin d) → ℝ) v) t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [ContinuousLinearMap.gelfandDual_apply, L2.inner_def, Opens.coe_top,
      Measure.restrict_univ, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [value_liftW1p_ae (hu_H1 t (Ioo_subset_Icc_self ht)),
      W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) η] with v hv1 hv2
    have hdv : deriv (fun s ↦ (φ : ℝ → ℝ) s * (η : EuclideanSpace ℝ (Fin d) → ℝ) v) t =
        deriv (φ : ℝ → ℝ) t * (η : EuclideanSpace ℝ (Fin d) → ℝ) v :=
      (((φ.contDiff.differentiable (by simp)) t).hasDerivAt.mul_const _).deriv
    simp only [zη, wholeValueL]
    rw [W1p.valueL_apply, W1p.valueL_apply, hv1, hv2, RCLike.inner_apply, conj_trivial, hdv]
    ring
  have hL2 : (∫ t in Ioo a b, (φ : ℝ → ℝ) t *
        energyOpOnIcc hB hyK t (liftW1p (u t)) zη) =
      ∫ t in Ioo a b, ∫ v,
        inner ℝ (gradient (fun w ↦ (φ : ℝ → ℝ) t * (η : EuclideanSpace ℝ (Fin d) → ℝ) w) v)
          ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    rw [energyOpOnIcc_apply_apply hB hyK ht_icc]
    simp only [energyFormH1_zero_zero_eq_setIntegral, Opens.coe_top,
      Measure.restrict_univ, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [gradient_liftW1p_ae (hu_H1 t ht_icc),
      W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) η] with v hv1 hv2
    have hgv : gradient (fun w ↦ (φ : ℝ → ℝ) t *
        (η : EuclideanSpace ℝ (Fin d) → ℝ) w) v =
        (φ : ℝ → ℝ) t • gradient (η : EuclideanSpace ℝ (Fin d) → ℝ) v := by
      simp [gradient, fderiv_const_mul ((η.contDiff.differentiable (by simp)) v)]
    simp only [zη]
    rw [hv1, hv2, hgv, inner_smul_left, RCLike.conj_to_real,
      matrixBilinearForm_eq_inner_toEuclideanLin]
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (φ : ℝ → ℝ) p.1 * (η : EuclideanSpace ℝ (Fin d) → ℝ) p.2
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (φ.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
  have hψ_ts_sub : tsupport ψ ⊆ tsupport (φ : ℝ → ℝ) ×ˢ
      tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine closure_minimal ?_
      ((isClosed_tsupport (φ : ℝ → ℝ)).prod (isClosed_tsupport (η : _ → ℝ)))
    rintro ⟨t, v⟩ htv
    have hne : (φ : ℝ → ℝ) t * (η : EuclideanSpace ℝ (Fin d) → ℝ) v ≠ 0 := htv
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
      subset_tsupport _ (right_ne_zero_of_mul hne)⟩
  have hψ_cs : HasCompactSupport ψ :=
    (φ.hasCompactSupport.prod η.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport ψ) hψ_ts_sub
  have hψ_ts : tsupport ψ ⊆ Ioo a b ×ˢ univ :=
    hψ_ts_sub.trans (prod_mono φ.tsupport_subset (subset_univ _))
  have hid := (hu_weak.2 ψ hψ_cd hψ_cs hψ_ts).2.2
  rw [hL1, hL2]
  exact hid

private lemma weak_parabolic_l2_diff_le_on_Icc_compact {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A r : ℝ} (hB : CompactDiffusionBounds U K A lam Lam C_A r)
    {a b : ℝ} (hab : a < b)
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Icc a b)) (hyK : ∀ t ∈ Icc a b, y t ∈ K)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_H1 : ∀ t ∈ Icc a b, MemWholeSpaceSobolevH1 (u₁ t))
    (hu₂_H1 : ∀ t ∈ Icc a b, MemWholeSpaceSobolevH1 (u₂ t))
    (hu₁_cont : ∀ t₀ ∈ Icc a b, Tendsto (fun t ↦
      lpNorm (u₁ t - u₁ t₀) 2 volume +
        lpNorm (wholeSpaceWeakGradient (u₁ t) - wholeSpaceWeakGradient (u₁ t₀)) 2 volume)
      (𝓝[Icc a b] t₀) (𝓝 0))
    (hu₂_cont : ∀ t₀ ∈ Icc a b, Tendsto (fun t ↦
      lpNorm (u₂ t - u₂ t₀) 2 volume +
        lpNorm (wholeSpaceWeakGradient (u₂ t) - wholeSpaceWeakGradient (u₂ t₀)) 2 volume)
      (𝓝[Icc a b] t₀) (𝓝 0))
    (hu₁_weak : IsWeakParabolicDivSolutionOnIoo a b (fun t v ↦ A (y t) v) u₁)
    (hu₂_weak : IsWeakParabolicDivSolutionOnIoo a b (fun t v ↦ A (y t) v) u₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    lpNorm (u₁ t - u₂ t) 2 volume ^ 2 ≤
      Real.exp (lam * (t - a)) * lpNorm (u₁ a - u₂ a) 2 volume ^ 2 := by
  have hcont_lift : ∀ (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ s ∈ Icc a b, MemWholeSpaceSobolevH1 (u s)) →
      (∀ t₀ ∈ Icc a b, Tendsto (fun s ↦ lpNorm (u s - u t₀) 2 volume +
        lpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume)
        (𝓝[Icc a b] t₀) (𝓝 0)) →
      ContinuousOn (fun s ↦ liftW1p (u s)) (Icc a b) := fun u huH1 huc t₀ ht₀ ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (huc t₀ ht₀) ε hε),
      self_mem_nhdsWithin] with s hs hs_mem
    rw [dist_eq_norm]
    have h1 := norm_liftW1p_sub_le (huH1 s hs_mem) (huH1 t₀ ht₀)
    have h2 : lpNorm (u s - u t₀) 2 volume +
        lpNorm (wholeSpaceWeakGradient (u s) - wholeSpaceWeakGradient (u t₀)) 2 volume < ε :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hs)
    exact lt_of_le_of_lt h1 h2
  have hv₁_cont := hcont_lift u₁ hu₁_H1 hu₁_cont
  have hv₂_cont := hcont_lift u₂ hu₂_H1 hu₂_cont
  obtain ⟨hE₁_cont, hw₁⟩ := hasWeakLineDerivOn_of_isWeakParabolicDivSolutionOnIoo
    hB hy_cont hyK hu₁_H1 hv₁_cont hu₁_weak
  obtain ⟨hE₂_cont, hw₂⟩ := hasWeakLineDerivOn_of_isWeakParabolicDivSolutionOnIoo
    hB hy_cont hyK hu₂_H1 hv₂_cont hu₂_weak
  have hgard : ∀ s ∈ Ioo a b, ∀ z : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
      lam / 2 * ‖z‖ ^ 2 - lam / 2 * ‖wholeValueL d z‖ ^ 2 ≤
        energyOpOnIcc hB hyK s z z := fun s hs z ↦ by
    have hs_icc : s ∈ Icc a b := Ioo_subset_Icc_self hs
    rw [energyOpOnIcc_apply_apply hB hyK hs_icc, wholeValueL, W1p.valueL_apply]
    have hg := (hB.uniformlyEllipticOn (hyK s hs_icc)).garding_energyFormH1_self_norm
      (mu := volume) (Omega := ⊤) (b := 0) (c := 0) (beta := 0) (gamma := 0)
      (hB.aestronglyMeasurable_A (hyK s hs_icc))
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) z
    simpa using hg
  have hest := l2_diff_le_of_gelfandDual_bilinear hB.lam_pos (wholeValueL d)
    (energyOpOnIcc hB hyK) hv₁_cont hv₂_cont hE₁_cont hE₂_cont hw₁ hw₂ hgard ht
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  rw [norm_valueL_liftW1p_sub (hu₁_H1 t ht) (hu₂_H1 t ht),
    norm_valueL_liftW1p_sub (hu₁_H1 a ha_mem) (hu₂_H1 a ha_mem)] at hest
  exact hest

/-! ### 4. Uniqueness of weak solutions on `(a, b)` and `(0, T)` -/

private lemma tendsto_h1_from_parabolicENorm {d : ℕ} {a b t₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : ∀ t ∈ Icc a b, MemParabolicInitialSpace (u t))
    (ht₀ : t₀ ∈ Icc a b)
    (htend : Tendsto (fun t ↦ parabolicInitialSpaceENorm (u t - u t₀)) (𝓝 t₀) (𝓝 0)) :
    Tendsto (fun t ↦ lpNorm (u t - u t₀) 2 volume +
      lpNorm (wholeSpaceWeakGradient (u t) - wholeSpaceWeakGradient (u t₀)) 2 volume)
      (𝓝[Icc a b] t₀) (𝓝 0) := by
  have hnorm : Tendsto (fun t ↦ parabolicInitialSpaceNorm (u t - u t₀)) (𝓝[Icc a b] t₀) (𝓝 0) := by
    have hmem_ev : ∀ᶠ t in 𝓝[Icc a b] t₀, MemParabolicInitialSpace (u t - u t₀) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hu_mem t ht).sub (hu_mem t₀ ht₀)
    exact (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff hmem_ev).mpr
      (htend.mono_left nhdsWithin_le_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hnorm
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hgr_eq : lpNorm (wholeSpaceWeakGradient (u t) - wholeSpaceWeakGradient (u t₀)) 2 volume =
      lpNorm (wholeSpaceWeakGradient (u t - u t₀)) 2 volume := by
    rw [lpNorm, lpNorm, eLpNorm_congr_ae (wholeSpaceWeakGradient_sub_ae (hu_mem t ht).2
      (hu_mem t₀ ht₀).2).symm]
  rw [hgr_eq, parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply]
  have h0 : 0 ≤ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (u t - u t₀) v) 1 volume :=
    ENNReal.toReal_nonneg
  linarith

/-- Uniqueness of weak divergence-form parabolic solutions on `(a, b)` for a continuous curve
`y : [a, b) → U` in an open set `U` and initial `L²` convergence as `t → a⁺`. -/
theorem weak_parabolic_unique_on_Ioo {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hU_open : IsOpen U) (hA : IsUniformlyEllipticDiffusion U A)
    {a b : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Ico a b)) (hyU : ∀ t ∈ Ico a b, y t ∈ U)
    {u_init : EuclideanSpace ℝ (Fin d) → ℝ} (hu_init : MemLp u_init 2 volume)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_mem : ∀ t ∈ Ioo a b, MemParabolicInitialSpace (u₁ t))
    (hu₂_mem : ∀ t ∈ Ioo a b, MemParabolicInitialSpace (u₂ t))
    (hu₁_cont : ∀ t₀ ∈ Ioo a b,
      Tendsto (fun t ↦ parabolicInitialSpaceENorm (u₁ t - u₁ t₀)) (𝓝 t₀) (𝓝 0))
    (hu₂_cont : ∀ t₀ ∈ Ioo a b,
      Tendsto (fun t ↦ parabolicInitialSpaceENorm (u₂ t - u₂ t₀)) (𝓝 t₀) (𝓝 0))
    (hu₁_init : Tendsto (fun t ↦ eLpNorm (u₁ t - u_init) 2 volume) (𝓝[>] a) (𝓝 0))
    (hu₂_init : Tendsto (fun t ↦ eLpNorm (u₂ t - u_init) 2 volume) (𝓝[>] a) (𝓝 0))
    (hu₁_weak : IsWeakParabolicDivSolutionOnIoo a b (fun t v ↦ A (y t) v) u₁)
    (hu₂_weak : IsWeakParabolicDivSolutionOnIoo a b (fun t v ↦ A (y t) v) u₂) :
    ∀ t ∈ Ioo a b, u₁ t =ᵐ[volume] u₂ t := by
  intro t₁ ht₁
  have hsub_ico : Icc a t₁ ⊆ Ico a b := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
  set K : Set (EuclideanSpace ℝ (Fin m)) := y '' Icc a t₁
  have hK_sub : K ⊆ U := by rintro _ ⟨s, hs, rfl⟩; exact hyU s (hsub_ico hs)
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn (hy_cont.mono hsub_ico)
  obtain ⟨lam, Lam, C_A, r, hB⟩ := exists_compactDiffusionBounds hU_open hA hK_sub hK_comp
  have hbound : ∀ δ ∈ Ioo a t₁,
      lpNorm (u₁ t₁ - u₂ t₁) 2 volume ^ 2 ≤
        Real.exp (lam * (t₁ - a)) *
          (lpNorm (u₁ δ - u_init) 2 volume + lpNorm (u₂ δ - u_init) 2 volume) ^ 2 := fun δ hδ ↦ by
    have hsub_oo : Icc δ t₁ ⊆ Ioo a b := fun s hs ↦
      ⟨lt_of_lt_of_le hδ.1 hs.1, lt_of_le_of_lt hs.2 ht₁.2⟩
    have hsub_cc : Icc δ t₁ ⊆ Icc a t₁ := Icc_subset_Icc_left hδ.1.le
    have hest := weak_parabolic_l2_diff_le_on_Icc_compact hB hδ.2
      (hy_cont.mono (hsub_cc.trans hsub_ico)) (fun s hs ↦ ⟨s, hsub_cc hs, rfl⟩)
      (fun s hs ↦ (hu₁_mem s (hsub_oo hs)).2) (fun s hs ↦ (hu₂_mem s (hsub_oo hs)).2)
      (fun t₀ ht₀ ↦ tendsto_h1_from_parabolicENorm (fun s hs ↦ hu₁_mem s (hsub_oo hs)) ht₀
        (hu₁_cont t₀ (hsub_oo ht₀)))
      (fun t₀ ht₀ ↦ tendsto_h1_from_parabolicENorm (fun s hs ↦ hu₂_mem s (hsub_oo hs)) ht₀
        (hu₂_cont t₀ (hsub_oo ht₀)))
      (hu₁_weak.mono hδ.1.le ht₁.2.le) (hu₂_weak.mono hδ.1.le ht₁.2.le)
      (right_mem_Icc.mpr hδ.2.le)
    have htri : lpNorm (u₁ δ - u₂ δ) 2 volume ≤
        lpNorm (u₁ δ - u_init) 2 volume + lpNorm (u₂ δ - u_init) 2 volume := by
      have hδ_oo : δ ∈ Ioo a b := hsub_oo (left_mem_Icc.mpr hδ.2.le)
      have hmem1 : MemLp (u₁ δ - u_init) 2 volume := (hu₁_mem δ hδ_oo).1.2.sub hu_init
      have hmem2 : MemLp (u₂ δ - u_init) 2 volume := (hu₂_mem δ hδ_oo).1.2.sub hu_init
      have hsplit : u₁ δ - u₂ δ = (u₁ δ - u_init) - (u₂ δ - u_init) := by ext x; simp
      have he : eLpNorm (u₁ δ - u₂ δ) 2 volume ≤
          eLpNorm (u₁ δ - u_init) 2 volume + eLpNorm (u₂ δ - u_init) 2 volume := by
        rw [hsplit]
        exact eLpNorm_sub_le one_le_two
      rw [lpNorm, lpNorm, lpNorm,
        ← ENNReal.toReal_add hmem1.eLpNorm_lt_top.ne hmem2.eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hmem1.eLpNorm_lt_top.ne, hmem2.eLpNorm_lt_top.ne⟩) he
    have hexp_le : Real.exp (lam * (t₁ - δ)) ≤ Real.exp (lam * (t₁ - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hδ.1]) hB.lam_pos.le)
    have hsq_le : lpNorm (u₁ δ - u₂ δ) 2 volume ^ 2 ≤
        (lpNorm (u₁ δ - u_init) 2 volume + lpNorm (u₂ δ - u_init) 2 volume) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2
    exact hest.trans (mul_le_mul hexp_le hsq_le (sq_nonneg _) (Real.exp_pos _).le)
  have htend_rhs : Tendsto (fun δ ↦ Real.exp (lam * (t₁ - a)) *
      (lpNorm (u₁ δ - u_init) 2 volume + lpNorm (u₂ δ - u_init) 2 volume) ^ 2)
      (𝓝[>] a) (𝓝 0) := by
    have h1 : Tendsto (fun δ ↦ lpNorm (u₁ δ - u_init) 2 volume) (𝓝[>] a) (𝓝 0) := by
      simpa [lpNorm, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu₁_init
    have h2 : Tendsto (fun δ ↦ lpNorm (u₂ δ - u_init) 2 volume) (𝓝[>] a) (𝓝 0) := by
      simpa [lpNorm, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu₂_init
    have hsum := h1.add h2
    rw [add_zero] at hsum
    have hsq := hsum.pow 2
    rw [zero_pow two_ne_zero] at hsq
    simpa using hsq.const_mul (Real.exp (lam * (t₁ - a)))
  have hle_zero : lpNorm (u₁ t₁ - u₂ t₁) 2 volume ^ 2 ≤ 0 :=
    ge_of_tendsto htend_rhs (by
      filter_upwards [Ioo_mem_nhdsGT ht₁.1] with δ hδ
      exact hbound δ hδ)
  have hlp0 : lpNorm (u₁ t₁ - u₂ t₁) 2 volume = 0 := by
    have hsq0 : lpNorm (u₁ t₁ - u₂ t₁) 2 volume ^ 2 = 0 := le_antisymm hle_zero (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have he0 : eLpNorm (u₁ t₁ - u₂ t₁) 2 volume = 0 := by
    have hfin := ((hu₁_mem t₁ ht₁).1.2.sub (hu₂_mem t₁ ht₁).1.2).eLpNorm_lt_top.ne
    exact (ENNReal.toReal_eq_zero_iff _).mp hlp0 |>.resolve_right hfin
  have hae0 := (eLpNorm_eq_zero_iff two_ne_zero).mp he0
  exact hae0.mono fun x hx ↦ sub_eq_zero.mp hx

/-- Uniqueness of weak divergence-form parabolic solutions on `(0, T)` for a continuous curve
`y : [0, T) → U` in an open set `U` and initial `L¹₁ ∩ L²` convergence as `t → 0⁺`. -/
theorem weak_parabolic_unique_on {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hU_open : IsOpen U) (hA : IsUniformlyEllipticDiffusion U A)
    {T : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hy_cont : ContinuousOn y (Ico 0 T)) (hyU : ∀ t ∈ Ico 0 T, y t ∈ U)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemWeightedSpaceL 1 u₀)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁_mem : ∀ t ∈ Ioo 0 T, MemParabolicInitialSpace (u₁ t))
    (hu₂_mem : ∀ t ∈ Ioo 0 T, MemParabolicInitialSpace (u₂ t))
    (hu₁_cont : ∀ t₀ ∈ Ioo 0 T,
      Tendsto (fun t ↦ parabolicInitialSpaceENorm (u₁ t - u₁ t₀)) (𝓝 t₀) (𝓝 0))
    (hu₂_cont : ∀ t₀ ∈ Ioo 0 T,
      Tendsto (fun t ↦ parabolicInitialSpaceENorm (u₂ t - u₂ t₀)) (𝓝 t₀) (𝓝 0))
    (hu₁_init : Tendsto (fun t ↦ weightedSpaceLENorm 1 (u₁ t - u₀)) (𝓝[>] 0) (𝓝 0))
    (hu₂_init : Tendsto (fun t ↦ weightedSpaceLENorm 1 (u₂ t - u₀)) (𝓝[>] 0) (𝓝 0))
    (hu₁_weak : IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y t) v) u₁)
    (hu₂_weak : IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y t) v) u₂) :
    ∀ t ∈ Ioo 0 T, u₁ t =ᵐ[volume] u₂ t := by
  have hl2 : ∀ {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ},
      Tendsto (fun t ↦ weightedSpaceLENorm 1 (u t - u₀)) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun t ↦ eLpNorm (u t - u₀) 2 volume) (𝓝[>] 0) (𝓝 0) := fun ht ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ ↦ zero_le) (fun _ ↦ le_add_self)
  exact weak_parabolic_unique_on_Ioo hU_open hA hy_cont hyU hu₀.2 hu₁_mem hu₂_mem hu₁_cont
    hu₂_cont (hl2 hu₁_init) (hl2 hu₂_init)
    (isWeakParabolicDivSolutionOn_iff_Ioo.mp hu₁_weak)
    (isWeakParabolicDivSolutionOn_iff_Ioo.mp hu₂_weak)

end TauCeti.PDE
