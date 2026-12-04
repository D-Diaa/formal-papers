module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMaximizer
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Uniqueness and Stability Gap for Continuum Lozenge Variational Maximizers

This module proves the Cohn--Kenyon--Propp uniqueness theorem and uniform stability gap for
continuum lozenge-tiling variational entropy maximizers under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Lattice closure and valuation identity**: `IsAdmissibleHeight.max`, `IsAdmissibleHeight.min`,
   `admissibleExtensions_max`, `admissibleExtensions_min`, and `lozengeEntropy_max_add_min`.
2. **Global uniqueness**: `eqOn_closure_of_isMaximizer_lozengeEntropy` on preconnected bounded open
   regions, and `exists_unique_lozengeEntropy_maximizer` on simply connected bounded open regions.
3. **Uniform entropy gap and hexagon witness**: `exists_lozengeEntropy_gap_of_dist_ge` and
   `exists_unique_lozengeEntropy_maximizer_continuumUnitHexagon`.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set Topology

/-! ### 1. Lattice Operations on Admissible Height Functions and Valuation Identity -/

private lemma abs_max_sub_max_le_max (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  set M := max |a - c| |b - d|
  have h1 : |a - c| ≤ M := le_max_left _ _
  have h2 : |b - d| ≤ M := le_max_right _ _
  rw [abs_le] at h1 h2 ⊢
  constructor
  · linarith [max_le (show c ≤ max a b + M by linarith [le_max_left a b])
      (show d ≤ max a b + M by linarith [le_max_right a b])]
  · linarith [max_le (show a ≤ max c d + M by linarith [le_max_left c d])
      (show b ≤ max c d + M by linarith [le_max_right c d])]

private lemma abs_min_sub_min_le_max (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  have hmin : ∀ x y : ℝ, min x y = -max (-x) (-y) := fun x y ↦ by
    rcases le_total x y with h | h <;> simp [h]
  have h := abs_max_sub_max_le_max (-a) (-b) (-c) (-d)
  rw [show -a - -c = -(a - c) by ring, show -b - -d = -(b - d) by ring, abs_neg, abs_neg] at h
  rw [hmin a b, hmin c d, show -max (-a) (-b) - -max (-c) (-d) = -(max (-a) (-b) - max (-c) (-d))
    by ring, abs_neg]
  exact h

private lemma ae_differentiableAt_of_triangularRealNorm_lip {R : Set (ℝ × ℝ)}
    {H : (ℝ × ℝ) → ℝ} (hR : IsOpen R)
    (hH : ∀ u ∈ closure R, ∀ v ∈ closure R, |H u - H v| ≤ triangularRealNorm (u - v)) :
    ∀ᵐ u ∂(volume.restrict R), DifferentiableAt ℝ H u := by
  have hlip : LipschitzOnWith 2 H (closure R) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact_mod_cast (hH u hu v hv).trans (triangularRealNorm_le_two_mul_norm (u - v))
  obtain ⟨G, hG_lip, hHG⟩ := hlip.extend_real
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  filter_upwards [ae_restrict_of_ae (hG_lip.ae_differentiableAt_of_real (μ := volume)),
    ae_restrict_mem hR.measurableSet] with u hdiff hu
  have heq : H =ᶠ[𝓝 u] G := by
    filter_upwards [hR.mem_nhds hu] with x hx
    exact hHG (subset_closure hx)
  exact heq.differentiableAt_iff.mpr hdiff

private lemma gradientPair_eq_of_le_and_eq {F G : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hle : ∀ u, F u ≤ G u) (heq : F z = G z)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    gradientPair G z = gradientPair F z := by
  have hmin : IsLocalMin (G - F) z :=
    Filter.Eventually.of_forall fun u ↦ by simp only [Pi.sub_apply]; linarith [hle u]
  have hfderiv : fderiv ℝ G z = fderiv ℝ F z :=
    sub_eq_zero.mp ((hG.hasFDerivAt.sub hF.hasFDerivAt).fderiv ▸ hmin.fderiv_eq_zero)
  simp [gradientPair_def, hfderiv]

private lemma gradientPair_max_cases {H₁ H₂ : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ H₁ z) (h₂ : DifferentiableAt ℝ H₂ z)
    (hmax : DifferentiableAt ℝ (fun u ↦ max (H₁ u) (H₂ u)) z) :
    (H₂ z ≤ H₁ z → gradientPair (fun u ↦ max (H₁ u) (H₂ u)) z = gradientPair H₁ z) ∧
    (H₁ z ≤ H₂ z → gradientPair (fun u ↦ max (H₁ u) (H₂ u)) z = gradientPair H₂ z) :=
  ⟨fun hle ↦ gradientPair_eq_of_le_and_eq (fun _ ↦ le_max_left _ _) (max_eq_left hle).symm h₁ hmax,
   fun hle ↦ gradientPair_eq_of_le_and_eq (fun _ ↦ le_max_right _ _)
     (max_eq_right hle).symm h₂ hmax⟩

private lemma gradientPair_min_cases {H₁ H₂ : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (h₁ : DifferentiableAt ℝ H₁ z) (h₂ : DifferentiableAt ℝ H₂ z)
    (hmin : DifferentiableAt ℝ (fun u ↦ min (H₁ u) (H₂ u)) z) :
    (H₁ z ≤ H₂ z → gradientPair (fun u ↦ min (H₁ u) (H₂ u)) z = gradientPair H₁ z) ∧
    (H₂ z ≤ H₁ z → gradientPair (fun u ↦ min (H₁ u) (H₂ u)) z = gradientPair H₂ z) :=
  ⟨fun hle ↦ (gradientPair_eq_of_le_and_eq (fun _ ↦ min_le_left _ _)
    (min_eq_left hle) hmin h₁).symm,
   fun hle ↦ (gradientPair_eq_of_le_and_eq (fun _ ↦ min_le_right _ _)
     (min_eq_right hle) hmin h₂).symm⟩

private lemma isAdmissibleHeight_max {R : Set (ℝ × ℝ)} {H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂) :
    IsAdmissibleHeight R (fun z ↦ max (H₁ z) (H₂ z)) := by
  have hlip : ∀ u ∈ closure R, ∀ v ∈ closure R,
      |max (H₁ u) (H₂ u) - max (H₁ v) (H₂ v)| ≤ triangularRealNorm (u - v) := fun u hu v hv ↦
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h₁.1 u hu v hv) (h₂.1 u hu v hv))
  refine ⟨hlip, ?_⟩
  filter_upwards [h₁.ae_differentiableAt hR, h₂.ae_differentiableAt hR,
    ae_differentiableAt_of_triangularRealNorm_lip hR hlip, h₁.2, h₂.2] with z hd₁ hd₂ hdmax hg₁ hg₂
  rcases le_total (H₁ z) (H₂ z) with hle | hle
  · rw [(gradientPair_max_cases hd₁ hd₂ hdmax).2 hle]; exact hg₂
  · rw [(gradientPair_max_cases hd₁ hd₂ hdmax).1 hle]; exact hg₁

private lemma isAdmissibleHeight_min {R : Set (ℝ × ℝ)} {H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂) :
    IsAdmissibleHeight R (fun z ↦ min (H₁ z) (H₂ z)) := by
  have hlip : ∀ u ∈ closure R, ∀ v ∈ closure R,
      |min (H₁ u) (H₂ u) - min (H₁ v) (H₂ v)| ≤ triangularRealNorm (u - v) := fun u hu v hv ↦
    (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h₁.1 u hu v hv) (h₂.1 u hu v hv))
  refine ⟨hlip, ?_⟩
  filter_upwards [h₁.ae_differentiableAt hR, h₂.ae_differentiableAt hR,
    ae_differentiableAt_of_triangularRealNorm_lip hR hlip, h₁.2, h₂.2] with z hd₁ hd₂ hdmin hg₁ hg₂
  rcases le_total (H₁ z) (H₂ z) with hle | hle
  · rw [(gradientPair_min_cases hd₁ hd₂ hdmin).1 hle]; exact hg₁
  · rw [(gradientPair_min_cases hd₁ hd₂ hdmin).2 hle]; exact hg₂

/-- Pointwise maximum of two admissible height functions on an open region `R` is admissible. -/
theorem IsAdmissibleHeight.max {R : Set (ℝ × ℝ)} {H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂) :
    IsAdmissibleHeight R (fun z ↦ max (H₁ z) (H₂ z)) :=
  isAdmissibleHeight_max hR h₁ h₂

/-- Pointwise minimum of two admissible height functions on an open region `R` is admissible. -/
theorem IsAdmissibleHeight.min {R : Set (ℝ × ℝ)} {H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (h₁ : IsAdmissibleHeight R H₁) (h₂ : IsAdmissibleHeight R H₂) :
    IsAdmissibleHeight R (fun z ↦ min (H₁ z) (H₂ z)) :=
  isAdmissibleHeight_min hR h₁ h₂

/-- Pointwise maximum of two admissible boundary extensions is an admissible boundary extension. -/
theorem admissibleExtensions_max {R : Set (ℝ × ℝ)} {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h) :
    (fun z ↦ max (H₁ z) (H₂ z)) ∈ admissibleExtensions R h :=
  ⟨h₁.1.max hR h₂.1, fun w hw ↦ by simp [h₁.2 w hw, h₂.2 w hw]⟩

/-- Pointwise minimum of two admissible boundary extensions is an admissible boundary extension. -/
theorem admissibleExtensions_min {R : Set (ℝ × ℝ)} {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h) :
    (fun z ↦ min (H₁ z) (H₂ z)) ∈ admissibleExtensions R h :=
  ⟨h₁.1.min hR h₂.1, fun w hw ↦ by simp [h₁.2 w hw, h₂.2 w hw]⟩

/-- Exact lattice valuation identity for the continuum lozenge entropy functional: for any two
admissible extensions `H₁, H₂` on a bounded open region `R`,
`lozengeEntropy R (max H₁ H₂) + lozengeEntropy R (min H₁ H₂) = lozengeEntropy R H₁ +
lozengeEntropy R H₂`. -/
theorem lozengeEntropy_max_add_min {R : Set (ℝ × ℝ)} {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hR : IsOpen R) (hbdd : Bornology.IsBounded R)
    (h₁ : H₁ ∈ admissibleExtensions R h) (h₂ : H₂ ∈ admissibleExtensions R h) :
    lozengeEntropy R (fun z ↦ max (H₁ z) (H₂ z)) +
      lozengeEntropy R (fun z ↦ min (H₁ z) (H₂ z)) =
    lozengeEntropy R H₁ + lozengeEntropy R H₂ := by
  let H_max : (ℝ × ℝ) → ℝ := fun z ↦ max (H₁ z) (H₂ z)
  let H_min : (ℝ × ℝ) → ℝ := fun z ↦ min (H₁ z) (H₂ z)
  rw [lozengeEntropy_def, lozengeEntropy_def, lozengeEntropy_def, lozengeEntropy_def,
    ← MeasureTheory.integral_add
      (integrableOn_lozengeSurfaceTension_gradientPair hbdd H_max)
      (integrableOn_lozengeSurfaceTension_gradientPair hbdd H_min),
    ← MeasureTheory.integral_add
      (integrableOn_lozengeSurfaceTension_gradientPair hbdd H₁)
      (integrableOn_lozengeSurfaceTension_gradientPair hbdd H₂)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h₁.1.ae_differentiableAt hR, h₂.1.ae_differentiableAt hR,
    (h₁.1.max hR h₂.1).ae_differentiableAt hR,
    (h₁.1.min hR h₂.1).ae_differentiableAt hR] with z hd₁ hd₂ hdmax hdmin
  rcases le_total (H₁ z) (H₂ z) with hle | hle
  · rw [(gradientPair_max_cases hd₁ hd₂ hdmax).2 hle,
      (gradientPair_min_cases hd₁ hd₂ hdmin).1 hle, add_comm]
  · rw [(gradientPair_max_cases hd₁ hd₂ hdmax).1 hle,
      (gradientPair_min_cases hd₁ hd₂ hdmin).2 hle]

/-! ### 2. Local Constancy on Open Boxes and Global Uniqueness -/

private lemma eq_of_continuousOn_Ioo_ae_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioo a b))
    (hg_ae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), g t = 0) :
    ∀ t ∈ Ioo a b, g t = 0 := by
  intro t ht
  by_contra hne
  have hW_open : IsOpen (Ioo a b ∩ {s | g s ≠ 0}) := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    exact Filter.inter_mem (isOpen_Ioo.mem_nhds hs.1)
      ((hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs.1)).eventually_ne hs.2)
  have hW_pos : 0 < volume (Ioo a b ∩ {s | g s ≠ 0}) := hW_open.measure_pos volume ⟨t, ht, hne⟩
  have hzero : volume ({s | g s ≠ 0} ∩ Ioo a b) = 0 := by
    have h1 : volume.restrict (Ioo a b) {s | ¬ g s = 0} = 0 := by rwa [← ae_iff]
    rwa [Measure.restrict_apply' measurableSet_Ioo] at h1
  rw [inter_comm] at hzero
  exact hW_pos.ne' hzero

private lemma eq_on_Ioo_of_lipschitz_ae_deriv_zero {a b : ℝ} {K : NNReal} {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith K g (Ioo a b))
    (hg_zero : ∀ᵐ s ∂(volume.restrict (Ioo a b)), deriv g s = 0) :
    ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, g s₁ = g s₂ := by
  have hle_case : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, s₁ ≤ s₂ → g s₁ = g s₂ := by
    intro s₁ hs₁ s₂ hs₂ hle
    have hsub : uIcc s₁ s₂ ⊆ Ioo a b := by
      rw [uIcc_of_le hle]
      exact fun _ hs ↦ ⟨lt_of_lt_of_le hs₁.1 hs.1, lt_of_le_of_lt hs.2 hs₂.2⟩
    have hIoc_sub : Ioc s₁ s₂ ⊆ Ioo a b := fun _ hs ↦
      ⟨lt_of_lt_of_le hs₁.1 hs.1.le, lt_of_le_of_lt hs.2 hs₂.2⟩
    have hftc : ∫ s in Ioc s₁ s₂, deriv g s = g s₂ - g s₁ := by
      rw [← intervalIntegral.integral_of_le hle,
        (hg_lip.mono hsub).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    have hzero : ∫ s in Ioc s₁ s₂, deriv g s = 0 := by
      have hcongr := MeasureTheory.integral_congr_ae
        (ae_mono (Measure.restrict_mono hIoc_sub le_rfl) hg_zero)
      simpa using hcongr
    linarith
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with hle | hle
  · exact hle_case s₁ hs₁ s₂ hs₂ hle
  · exact (hle_case s₂ hs₂ s₁ hs₁ hle).symm

private lemma eq_on_openBox_of_ae_gradientPair_eq_zero {f : (ℝ × ℝ) → ℝ}
    {a₁ b₁ a₂ b₂ : ℝ} {K : NNReal}
    (hLip : LipschitzOnWith K f (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdiff : ∀ᵐ z ∂(volume.restrict (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)), DifferentiableAt ℝ f z)
    (hgrad : ∀ᵐ z ∂(volume.restrict (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)), gradientPair f z = 0) :
    ∀ u ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, ∀ v ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, f u = f v := by
  have hboth : ∀ᵐ z ∂((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))),
      DifferentiableAt ℝ f z ∧ gradientPair f z = 0 := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hdiff.and hgrad
  have hhoriz_slice_ae : ∀ᵐ y ∂(volume.restrict (Ioo a₂ b₂)),
      ∀ s₁ ∈ Ioo a₁ b₁, ∀ s₂ ∈ Ioo a₁ b₁, f (s₁, y) = f (s₂, y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hboth),
      ae_restrict_mem measurableSet_Ioo] with y hy_ae hy_mem
    refine eq_on_Ioo_of_lipschitz_ae_deriv_zero (K := K)
      (LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
        simpa [Prod.dist_eq] using hLip.dist_le_mul (x₁, y) ⟨hx₁, hy_mem⟩ (x₂, y) ⟨hx₂, hy_mem⟩)
      (hy_ae.mono fun s hs ↦ ?_)
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (r, y)) (fderiv ℝ f (s, y) (1, 0)) s :=
      hs.1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    rw [hcomp.deriv]; simpa [gradientPair_fst] using congrArg Prod.fst hs.2
  have hhoriz : ∀ y ∈ Ioo a₂ b₂, ∀ s₁ ∈ Ioo a₁ b₁, ∀ s₂ ∈ Ioo a₁ b₁, f (s₁, y) = f (s₂, y) := by
    intro y hy s₁ hs₁ s₂ hs₂
    refine sub_eq_zero.mp (eq_of_continuousOn_Ioo_ae_zero
      ((hLip.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨hs₁, ht⟩).sub
       (hLip.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨hs₂, ht⟩))
      (hhoriz_slice_ae.mono fun _ ht ↦ sub_eq_zero.mpr (ht s₁ hs₁ s₂ hs₂)) y hy)
  have hvert_slice_ae : ∀ᵐ x ∂(volume.restrict (Ioo a₁ b₁)),
      ∀ t₁ ∈ Ioo a₂ b₂, ∀ t₂ ∈ Ioo a₂ b₂, f (x, t₁) = f (x, t₂) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hboth, ae_restrict_mem measurableSet_Ioo] with
        x hx_ae hx_mem
    refine eq_on_Ioo_of_lipschitz_ae_deriv_zero (K := K)
      (LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
        simpa [Prod.dist_eq] using hLip.dist_le_mul (x, y₁) ⟨hx_mem, hy₁⟩ (x, y₂) ⟨hx_mem, hy₂⟩)
      (hx_ae.mono fun t ht ↦ ?_)
    have hcomp : HasDerivAt (fun r : ℝ ↦ f (x, r)) (fderiv ℝ f (x, t) (0, 1)) t :=
      ht.1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    rw [hcomp.deriv]; simpa [gradientPair_snd] using congrArg Prod.snd ht.2
  have hvert : ∀ x ∈ Ioo a₁ b₁, ∀ t₁ ∈ Ioo a₂ b₂, ∀ t₂ ∈ Ioo a₂ b₂, f (x, t₁) = f (x, t₂) := by
    intro x hx t₁ ht₁ t₂ ht₂
    refine sub_eq_zero.mp (eq_of_continuousOn_Ioo_ae_zero
      ((hLip.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, ht₁⟩).sub
       (hLip.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, ht₂⟩))
      (hvert_slice_ae.mono fun _ hs ↦ sub_eq_zero.mpr (hs t₁ ht₁ t₂ ht₂)) x hx)
  rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
  exact (hhoriz y₁ hy₁ x₁ hx₁ x₂ hx₂).trans (hvert x₂ hx₂ y₁ hy₁ y₂ hy₂)

private lemma frontier_nonempty_of_isOpen_bounded_nonempty {R : Set (ℝ × ℝ)}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne : R.Nonempty) :
    (frontier R).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclopen : IsClopen R :=
    ⟨by rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset R, hopen⟩
  have huniv : R = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
  rw [huniv] at hbdd
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have hmem : ((max C 0 + 1, 0) : ℝ × ℝ) ∈ Metric.closedBall (0 : ℝ × ℝ) C := hC (mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  simp only [Real.norm_eq_abs, abs_zero] at hmem
  linarith [le_max_left C 0, (le_abs_self (max C 0 + 1)).trans (le_max_left _ 0)]

private lemma eqOn_closure_of_continuousOn_eqOn {R : Set (ℝ × ℝ)} {F G : (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (closure R)) (hG : ContinuousOn G (closure R))
    (heq : Set.EqOn F G R) : Set.EqOn F G (closure R) := by
  intro z hz
  by_contra hne
  have hev : ∀ᶠ u in 𝓝[closure R] z, F u - G u ≠ 0 :=
    ((hF.sub hG).continuousWithinAt hz).eventually_ne (sub_ne_zero.mpr hne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  obtain ⟨y, hyR, hydist⟩ := Metric.mem_closure_iff.mp hz ε hε
  exact hball (by rwa [dist_comm]) (subset_closure hyR) (sub_eq_zero.mpr (heq hyR))

private lemma lozengeSurfaceTension_eq_of_ae_max_min {R : Set (ℝ × ℝ)} {h H_max H_min : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R)
    (hH_max : H_max ∈ admissibleExtensions R h) (hH_min : H_min ∈ admissibleExtensions R h)
    (hmax_max : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_max)
    (hmax_min : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_min) :
    ∀ᵐ z ∂(volume.restrict R),
      lozengeSurfaceTension (gradientPair H_max z) =
        lozengeSurfaceTension (gradientPair H_min z) := by
  have hae : ∀ᵐ z ∂(volume.restrict R),
      ¬ (gradientPair H_max z ≠ gradientPair H_min z ∧
        ((1 / 2 : ℝ) • gradientPair H_max z + (1 / 2 : ℝ) • gradientPair H_min z) ∈
          liquidSlopeTriangle) :=
    ae_iff.mpr (by
      simpa [not_not] using ae_gradientPair_eq_or_boundary_of_isMaximizer hopen hbdd
        hH_max hH_min hmax_max hmax_min)
  filter_upwards [hae, hH_max.1.2, hH_min.1.2] with z hz hg_max hg_min
  by_cases heq : gradientPair H_max z = gradientPair H_min z
  · rw [heq]
  · have hnot : ((1 / 2 : ℝ) • gradientPair H_max z + (1 / 2 : ℝ) • gradientPair H_min z) ∉
        liquidSlopeTriangle := fun hmem ↦ hz ⟨heq, hmem⟩
    have h1 : gradientPair H_max z ∉ liquidSlopeTriangle := fun hmem ↦ hnot <| by
      rw [add_comm]
      exact convex_comb_mem_liquidSlopeTriangle hg_min hmem
        (by norm_num) (by norm_num) (by norm_num)
    have h2 : gradientPair H_min z ∉ liquidSlopeTriangle := fun hmem ↦
      hnot (convex_comb_mem_liquidSlopeTriangle hg_max hmem
        (by norm_num) (by norm_num) (by norm_num))
    rw [lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle h1,
      lozengeSurfaceTension_eq_zero_of_notMem_liquidSlopeTriangle h2]

private lemma barycenter_plane_props (R : Set (ℝ × ℝ)) (a : ℝ) (z₀ : ℝ × ℝ) :
    let T : (ℝ × ℝ) → ℝ := fun z ↦ a + (2 / 3 : ℝ) * (z.1 - z₀.1) - (1 / 3 : ℝ) * (z.2 - z₀.2)
    IsAdmissibleHeight R T ∧
      (∀ z, DifferentiableAt ℝ T z) ∧
      (∀ z, gradientPair T z = ((2 / 3 : ℝ), (-1 / 3 : ℝ))) := by
  intro T
  have hmem_bary : ((2 / 3 : ℝ), (-1 / 3 : ℝ)) ∈ closedSlopeTriangle := by
    rw [mem_closedSlopeTriangle]; norm_num
  have hadm : IsAdmissibleHeight R T := by
    refine isAdmissibleHeight_of_asymmetricSlopeGauge R fun u v ↦ ?_
    rw [show T u - T v = (2 / 3 : ℝ) * (u - v).1 + (-1 / 3 : ℝ) * (u - v).2 by
      simp only [T, Prod.fst_sub, Prod.snd_sub]; ring]
    exact inner_le_asymmetricSlopeGauge hmem_bary (u - v)
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (2 / 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hhas : ∀ z, HasFDerivAt T L z := by
    intro z
    rw [show T = fun u : ℝ × ℝ ↦ (a - (2 / 3 : ℝ) * z₀.1 + (1 / 3 : ℝ) * z₀.2) + L u by
      funext u; simp [T, L]; ring]
    exact L.hasFDerivAt.const_add _
  refine ⟨hadm, fun z ↦ (hhas z).differentiableAt, fun z ↦ ?_⟩
  rw [gradientPair_def, (hhas z).fderiv]; ext <;> simp [L]

/-- **Global uniqueness of continuum lozenge variational entropy maximizers**:
on any nonempty, bounded, preconnected open region `R ⊆ ℝ × ℝ`, any two maximizers
`H₁, H₂ ∈ admissibleExtensions R h` of `lozengeEntropy R` coincide on `closure R`. -/
theorem eqOn_closure_of_isMaximizer_lozengeEntropy
    {R : Set (ℝ × ℝ)} {h H₁ H₂ : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hconn : IsPreconnected R)
    (hH₁ : H₁ ∈ admissibleExtensions R h) (hH₂ : H₂ ∈ admissibleExtensions R h)
    (hmax₁ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₁)
    (hmax₂ : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H₂) :
    Set.EqOn H₁ H₂ (closure R) := by
  let H_max : (ℝ × ℝ) → ℝ := fun z ↦ max (H₁ z) (H₂ z)
  let H_min : (ℝ × ℝ) → ℝ := fun z ↦ min (H₁ z) (H₂ z)
  have hH_max : H_max ∈ admissibleExtensions R h := admissibleExtensions_max hopen hH₁ hH₂
  have hH_min : H_min ∈ admissibleExtensions R h := admissibleExtensions_min hopen hH₁ hH₂
  have hE12 : lozengeEntropy R H₁ = lozengeEntropy R H₂ :=
    le_antisymm (hmax₂ H₁ hH₁) (hmax₁ H₂ hH₂)
  have hval := lozengeEntropy_max_add_min hopen hbdd hH₁ hH₂
  have hEmax : lozengeEntropy R H_max = lozengeEntropy R H₁ := by
    linarith [hmax₁ H_max hH_max, hmax₁ H_min hH_min]
  have hEmin : lozengeEntropy R H_min = lozengeEntropy R H₁ := by
    linarith [hmax₁ H_max hH_max, hmax₁ H_min hH_min]
  have hmax_max : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_max :=
    fun H hH ↦ (hmax₁ H hH).trans_eq hEmax.symm
  have hmax_min : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_min :=
    fun H hH ↦ (hmax₁ H hH).trans_eq hEmin.symm
  suffices hEqMinMax : Set.EqOn H_min H_max (closure R) by
    intro z hz
    have hmm : min (H₁ z) (H₂ z) = max (H₁ z) (H₂ z) := hEqMinMax hz
    rcases le_total (H₁ z) (H₂ z) with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using hmm
    · simpa [min_eq_right hle, max_eq_left hle] using hmm.symm
  by_contra hnot_eq
  obtain ⟨z₀, hz₀R, hz₀lt⟩ : ∃ z₀ ∈ R, H_min z₀ < H_max z₀ := by
    by_contra hall; push Not at hall
    exact hnot_eq (eqOn_closure_of_continuousOn_eqOn hH_min.1.continuousOn_closure
      hH_max.1.continuousOn_closure fun z hz ↦ le_antisymm min_le_max (hall z hz))
  let c : ℝ := (H_max z₀ - H_min z₀) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let T : (ℝ × ℝ) → ℝ := fun z ↦
    (H_min z₀ + H_max z₀) / 2 + (2 / 3 : ℝ) * (z.1 - z₀.1) - (1 / 3 : ℝ) * (z.2 - z₀.2)
  obtain ⟨hT_adm, hT_diff, hT_grad⟩ := barycenter_plane_props R ((H_min z₀ + H_max z₀) / 2) z₀
  let H_tilde : (ℝ × ℝ) → ℝ := fun z ↦ max (H_min z) (min (H_max z) (T z))
  have hH_tilde_adm : IsAdmissibleHeight R H_tilde :=
    hH_min.1.max hopen (hH_max.1.min hopen hT_adm)
  have hH_tilde : H_tilde ∈ admissibleExtensions R h :=
    ⟨hH_tilde_adm, fun w hw ↦ by
      dsimp only [H_tilde]; rw [hH_min.2 w hw, hH_max.2 w hw, max_eq_left (min_le_left _ _)]⟩
  have hsigma_eq := lozengeSurfaceTension_eq_of_ae_max_min hopen hbdd
    hH_max hH_min hmax_max hmax_min
  let A : Set (ℝ × ℝ) := {z ∈ R | H_min z < T z ∧ T z < H_max z}
  have hsigma_le_ae : ∀ᵐ z ∂(volume.restrict R),
      lozengeSurfaceTension (gradientPair H_max z) ≤
        lozengeSurfaceTension (gradientPair H_tilde z) ∧
      (z ∈ A → gradientPair H_tilde z = ((2 / 3 : ℝ), (-1 / 3 : ℝ))) := by
    filter_upwards [hH_min.1.ae_differentiableAt hopen, hH_max.1.ae_differentiableAt hopen,
      hH_tilde_adm.ae_differentiableAt hopen, hsigma_eq] with z hd_min hd_max hd_tilde hsig
    by_cases hle1 : T z ≤ H_min z
    · have heq_grad : gradientPair H_tilde z = gradientPair H_min z :=
        gradientPair_eq_of_le_and_eq (fun _ ↦ le_max_left _ _)
          (max_eq_left ((min_le_right _ _).trans hle1)).symm hd_min hd_tilde
      exact ⟨by rw [heq_grad, hsig], fun hzA ↦ by linarith [hzA.2.1]⟩
    · push Not at hle1
      by_cases hle2 : H_max z ≤ T z
      · have heq_grad : gradientPair H_tilde z = gradientPair H_max z :=
          (gradientPair_eq_of_le_and_eq (fun _ ↦ max_le min_le_max (min_le_left _ _))
            (by change max (H_min z) (min (H_max z) (T z)) = H_max z
                rw [min_eq_left hle2, max_eq_right min_le_max]) hd_tilde hd_max).symm
        exact ⟨by rw [heq_grad], fun hzA ↦ by linarith [hzA.2.2]⟩
      · push Not at hle2
        have hloc : H_tilde =ᶠ[𝓝 z] T := by
          filter_upwards [hd_min.continuousAt.eventually_lt (hT_diff z).continuousAt hle1,
            (hT_diff z).continuousAt.eventually_lt hd_max.continuousAt hle2] with u hu1 hu2
          dsimp only [H_tilde]; rw [min_eq_right hu2.le, max_eq_right hu1.le]
        have heq_grad : gradientPair H_tilde z = ((2 / 3 : ℝ), (-1 / 3 : ℝ)) := by
          rw [gradientPair_def, hloc.fderiv_eq, ← gradientPair_def, hT_grad z]
        exact ⟨heq_grad ▸ lozengeSurfaceTension_le_barycenter _, fun _ ↦ heq_grad⟩
  have hdiff_ae_zero :
      ∀ᵐ z ∂(volume.restrict R),
        lozengeSurfaceTension (gradientPair H_tilde z) -
          lozengeSurfaceTension (gradientPair H_max z) = 0 := by
    have hnonneg : 0 ≤ᵐ[volume.restrict R] fun z ↦
        lozengeSurfaceTension (gradientPair H_tilde z) -
          lozengeSurfaceTension (gradientPair H_max z) :=
      hsigma_le_ae.mono fun _ hz ↦ sub_nonneg.mpr hz.1
    have hint := (integrableOn_lozengeSurfaceTension_gradientPair hbdd H_tilde).sub
      (integrableOn_lozengeSurfaceTension_gradientPair hbdd H_max)
    have hint_le : ∫ z in R, (lozengeSurfaceTension (gradientPair H_tilde z) -
        lozengeSurfaceTension (gradientPair H_max z)) ≤ 0 := by
      rw [MeasureTheory.integral_sub
        (integrableOn_lozengeSurfaceTension_gradientPair hbdd H_tilde)
        (integrableOn_lozengeSurfaceTension_gradientPair hbdd H_max),
        ← lozengeEntropy_def, ← lozengeEntropy_def]
      linarith [hmax_max H_tilde hH_tilde]
    exact (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp
      (le_antisymm hint_le (MeasureTheory.integral_nonneg_of_ae hnonneg))
  have hae_grad_A : ∀ᵐ z ∂(volume.restrict R), z ∈ A →
      gradientPair (H_max - T) z = 0 ∧ gradientPair (T - H_min) z = 0 := by
    filter_upwards [hsigma_le_ae, hdiff_ae_zero, hsigma_eq,
      hH_max.1.ae_differentiableAt hopen, hH_min.1.ae_differentiableAt hopen] with
        z hle hdz hsig hd_max hd_min hzA
    have hg_max : gradientPair H_max z = ((2 / 3 : ℝ), (-1 / 3 : ℝ)) :=
      lozengeSurfaceTension_eq_barycenter_iff.mp (by rw [← hle.2 hzA]; linarith)
    have hg_min : gradientPair H_min z = ((2 / 3 : ℝ), (-1 / 3 : ℝ)) :=
      lozengeSurfaceTension_eq_barycenter_iff.mp (by rw [← hle.2 hzA]; linarith)
    refine ⟨?_, ?_⟩
    · rw [gradientPair_def, (hd_max.hasFDerivAt.sub (hT_diff z).hasFDerivAt).fderiv]; ext
      · simp only [sub_apply, ← gradientPair_fst, hg_max, hT_grad z, Prod.fst_zero, sub_self]
      · simp only [sub_apply, ← gradientPair_snd, hg_max, hT_grad z, Prod.snd_zero, sub_self]
    · rw [gradientPair_def, ((hT_diff z).hasFDerivAt.sub hd_min.hasFDerivAt).fderiv]; ext
      · simp only [sub_apply, ← gradientPair_fst, hg_min, hT_grad z, Prod.fst_zero, sub_self]
      · simp only [sub_apply, ← gradientPair_snd, hg_min, hT_grad z, Prod.snd_zero, sub_self]
  have hc_min : ∀ z ∈ R, ContinuousAt H_min z := fun z hz ↦
    hH_min.1.continuousOn_closure.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hz) subset_closure)
  have hc_max : ∀ z ∈ R, ContinuousAt H_max z := fun z hz ↦
    hH_max.1.continuousOn_closure.continuousAt
      (Filter.mem_of_superset (hopen.mem_nhds hz) subset_closure)
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [hopen.mem_nhds hz.1,
      (hc_min z hz.1).eventually_lt (hT_diff z).continuousAt hz.2.1,
      (hT_diff z).continuousAt.eventually_lt (hc_max z hz.1) hz.2.2] with u huR hu1 hu2
    exact ⟨huR, hu1, hu2⟩
  let C : Set (ℝ × ℝ) := {z ∈ R | H_max z - T z = c ∧ T z - H_min z = c}
  have hz₀C : z₀ ∈ C := ⟨hz₀R, by dsimp only [T, c]; ring, by dsimp only [T, c]; ring⟩
  have hC_sub_A : C ⊆ A := fun _ hz ↦ ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩
  have hC_open : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro z hzC
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA_open z (hC_sub_A hzC)
    let U : Set (ℝ × ℝ) := Ioo (z.1 - δ) (z.1 + δ) ×ˢ Ioo (z.2 - δ) (z.2 + δ)
    have hU_sub_A : U ⊆ A := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hU_sub_R : U ⊆ R := fun _ hu ↦ (hU_sub_A hu).1
    have hU_sub_cl : U ⊆ closure R := hU_sub_R.trans subset_closure
    have hzU : z ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hconst_box : ∀ {F G : (ℝ × ℝ) → ℝ}, IsAdmissibleHeight R F → IsAdmissibleHeight R G →
        (∀ᵐ u ∂(volume.restrict R), u ∈ A → gradientPair (F - G) u = 0) →
        ∀ u ∈ U, F u - G u = F z - G z := by
      intro F G hF hG hgr u huU
      have hlip : LipschitzOnWith 4 (F - G) U := by
        rw [show (4 : NNReal) = 2 + 2 by norm_num]
        exact (hF.lipschitzOnWith.mono hU_sub_cl).sub (hG.lipschitzOnWith.mono hU_sub_cl)
      have hdiff : ∀ᵐ x ∂(volume.restrict U), DifferentiableAt ℝ (F - G) x := by
        filter_upwards [ae_mono (Measure.restrict_mono hU_sub_R le_rfl)
            (hF.ae_differentiableAt hopen),
          ae_mono (Measure.restrict_mono hU_sub_R le_rfl)
            (hG.ae_differentiableAt hopen)] with x hFx hGx
        exact hFx.sub hGx
      have hgrad : ∀ᵐ x ∂(volume.restrict U), gradientPair (F - G) x = 0 := by
        filter_upwards [ae_mono (Measure.restrict_mono hU_sub_R le_rfl) hgr,
          ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with x hx hxU
        exact hx (hU_sub_A hxU)
      simpa only [Pi.sub_apply] using
        eq_on_openBox_of_ae_gradientPair_eq_zero hlip hdiff hgrad u huU z hzU
    exact Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hzU) fun u huU ↦
      ⟨hU_sub_R huU,
       (hconst_box hH_max.1 hT_adm (hae_grad_A.mono fun _ h hA ↦ (h hA).1) u huU).trans hzC.2.1,
       (hconst_box hT_adm hH_min.1 (hae_grad_A.mono fun _ h hA ↦ (h hA).2) u huU).trans hzC.2.2⟩
  have hRC_open : IsOpen (R \ C) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzR, hzNotC⟩
    have hne : H_max z - T z ≠ c ∨ T z - H_min z ≠ c := by
      by_contra h; push Not at h; exact hzNotC ⟨hzR, h.1, h.2⟩
    rcases hne with hne1 | hne2
    · filter_upwards [hopen.mem_nhds hzR,
        ((hc_max z hzR).sub (hT_diff z).continuousAt).eventually_ne hne1] with u huR hu1
      simp only [Pi.sub_apply] at hu1; exact ⟨huR, fun huC ↦ hu1 huC.2.1⟩
    · filter_upwards [hopen.mem_nhds hzR,
        ((hT_diff z).continuousAt.sub (hc_min z hzR)).eventually_ne hne2] with u huR hu2
      simp only [Pi.sub_apply] at hu2; exact ⟨huR, fun huC ↦ hu2 huC.2.2⟩
  have hR_sub_C : R ⊆ C := by
    by_contra hnot
    obtain ⟨z₁, hz₁R, hz₁NotC⟩ := Set.not_subset.mp hnot
    have hcov : R ⊆ C ∪ (R \ C) := fun z hz ↦ (em (z ∈ C)).imp_right fun h ↦ ⟨hz, h⟩
    obtain ⟨_, _, hwC, _, hwNotC⟩ := hconn C (R \ C) hC_open hRC_open hcov
      ⟨z₀, hz₀R, hz₀C⟩ ⟨z₁, hz₁R, hz₁R, hz₁NotC⟩
    exact hwNotC hwC
  have hgap_cl : Set.EqOn (fun z ↦ H_max z - H_min z) (fun _ ↦ 2 * c) (closure R) :=
    eqOn_closure_of_continuousOn_eqOn
      (hH_max.1.continuousOn_closure.sub hH_min.1.continuousOn_closure) continuousOn_const
      fun z hz ↦ by have hzC := hR_sub_C hz; linarith [hzC.2.1, hzC.2.2]
  obtain ⟨w, hw⟩ := frontier_nonempty_of_isOpen_bounded_nonempty hopen hbdd hne_R
  have hgap_w : H_max w - H_min w = 2 * c := hgap_cl (frontier_subset_closure hw)
  rw [hH_max.2 w hw, hH_min.2 w hw, sub_self] at hgap_w
  linarith

/-- **Cohn--Kenyon--Propp Unique Variational Entropy Maximizer Theorem** (proved unconditionally
under standard Lean axioms): on any nonempty bounded simply connected open domain `R ⊆ ℝ × ℝ` with
a nonempty admissible extension class `admissibleExtensions R h`, `lozengeEntropy R` attains its
maximum at an admissible extension `H_star` that is unique on `closure R`. -/
theorem exists_unique_lozengeEntropy_maximizer
    (R : Set (ℝ × ℝ)) (h : (ℝ × ℝ) → ℝ)
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hsc : SimplyConnectedSpace R) (hne_adm : (admissibleExtensions R h).Nonempty) :
    ∃ H_star ∈ admissibleExtensions R h,
      (∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star) ∧
      (∀ H ∈ admissibleExtensions R h, lozengeEntropy R H_star ≤ lozengeEntropy R H →
        Set.EqOn H H_star (closure R)) := by
  have : SimplyConnectedSpace R := hsc
  have hconn : IsPreconnected R := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  obtain ⟨H_star, hstar_mem, hstar_max⟩ :=
    exists_lozengeEntropy_maximizer hopen hbdd hne_R hne_adm
  refine ⟨H_star, hstar_mem, hstar_max, fun H hH hge ↦ ?_⟩
  exact eqOn_closure_of_isMaximizer_lozengeEntropy hopen hbdd hne_R hconn
    hH hstar_mem (fun H' hH' ↦ (hstar_max H' hH').trans hge) hstar_max

/-! ### 3. Uniform Variational Entropy Gap and Concrete Hexagon Witness -/

/-- **Uniform variational entropy gap**: for the unique maximizer `H_star` on a nonempty, bounded,
preconnected open region `R`, every uniform deviation `ε > 0` on `closure R` incurs a uniform
strict entropy defect `γ > 0`. -/
theorem exists_lozengeEntropy_gap_of_dist_ge
    {R : Set (ℝ × ℝ)} {h H_star : (ℝ × ℝ) → ℝ}
    (hopen : IsOpen R) (hbdd : Bornology.IsBounded R) (hne_R : R.Nonempty)
    (hconn : IsPreconnected R)
    (hstar_mem : H_star ∈ admissibleExtensions R h)
    (hstar_max : ∀ H ∈ admissibleExtensions R h, lozengeEntropy R H ≤ lozengeEntropy R H_star)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ H ∈ admissibleExtensions R h,
      (∃ z ∈ closure R, ε ≤ |H z - H_star z|) →
        lozengeEntropy R H ≤ lozengeEntropy R H_star - γ := by
  classical
  by_contra hno
  push Not at hno
  choose H_n hH_adm hH_far hH_ent using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have : CompactSpace (closure R) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
  have hcomp : IsCompact (admissibleContinuousMapSet R h) :=
    isCompact_admissibleContinuousMapSet_of_isOpen_nonempty hopen hne_R hbdd h
  obtain ⟨f_lim, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq
    (fun n ↦ continuousMap_restrict_mem_admissibleContinuousMapSet (hH_adm n))
  let H_lim : (ℝ × ℝ) → ℝ := fun u ↦ if hu : u ∈ closure R then f_lim ⟨u, hu⟩ else 0
  have hunif : TendstoUniformlyOn (fun n ↦ H_n (φ n)) H_lim atTop (closure R) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
      show (H_lim ∘ ((↑) : closure R → ℝ × ℝ)) = ⇑f_lim from funext fun u ↦ by simp [H_lim, u.2]]
    exact ContinuousMap.tendsto_iff_tendstoUniformly.mp hφ_tend
  have ⟨hlim_mem, husc⟩ := lozengeEntropy_upperSemicontinuous hopen hbdd
    (fun n ↦ hH_adm (φ n)) hunif
  have hstar_le_lim : lozengeEntropy R H_star ≤ lozengeEntropy R H_lim := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    have hev : ∀ᶠ n in atTop, lozengeEntropy R H_star - δ ≤ lozengeEntropy R (H_n (φ n)) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hφ_ge : N ≤ φ n := hn.trans (hφ_mono.id_le n)
      have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith [hH_ent (φ n)]
    linarith [husc (lozengeEntropy R H_star - δ) hev]
  have heq_cl : Set.EqOn H_lim H_star (closure R) :=
    eqOn_closure_of_isMaximizer_lozengeEntropy hopen hbdd hne_R hconn hlim_mem hstar_mem
      (fun H hH ↦ (hstar_max H hH).trans hstar_le_lim) hstar_max
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)).mono fun _ hn z hz ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using hn z hz
  obtain ⟨z, hz_cl, hfar⟩ := hH_far (φ N)
  have hclose := hN N le_rfl z hz_cl
  rw [heq_cl hz_cl] at hclose
  linarith

/-- Non-degenerate concrete uniqueness witness on `continuumUnitHexagon`: the variational entropy
functional admits a unique maximizer on `closure continuumUnitHexagon` achieving strictly positive
macroscopic entropy. -/
theorem exists_unique_lozengeEntropy_maximizer_continuumUnitHexagon :
    ∃ H_star ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness,
      (∀ H ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness,
        lozengeEntropy continuumUnitHexagon H ≤ lozengeEntropy continuumUnitHexagon H_star) ∧
      (∀ H ∈ admissibleExtensions continuumUnitHexagon hexagonLowerWitness,
        lozengeEntropy continuumUnitHexagon H_star ≤ lozengeEntropy continuumUnitHexagon H →
          Set.EqOn H H_star (closure continuumUnitHexagon)) ∧
      0 < lozengeEntropy continuumUnitHexagon H_star := by
  have hopen : IsOpen continuumUnitHexagon := by
    have hcont : Continuous triangularRealNorm := by
      rw [show triangularRealNorm = fun u : ℝ × ℝ ↦ max (max |u.1| |u.2|) |u.1 - u.2| from
        funext triangularRealNorm_def]
      exact (continuous_fst.abs.max continuous_snd.abs).max (continuous_fst.sub continuous_snd).abs
    exact isOpen_Iio.preimage hcont
  have hbdd : Bornology.IsBounded continuumUnitHexagon :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨1, fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have hlt : triangularRealNorm u < 1 := hu; rw [triangularRealNorm_def] at hlt
      simpa [Real.norm_eq_abs] using max_le
        (((le_max_left _ _).trans (le_max_left _ _)).trans hlt.le)
        (((le_max_right _ _).trans (le_max_left _ _)).trans hlt.le)⟩
  have hne_R : continuumUnitHexagon.Nonempty :=
    ⟨(0, 0), by change triangularRealNorm (0, 0) < 1; rw [triangularRealNorm_def]; norm_num⟩
  have hconv : Convex ℝ continuumUnitHexagon := by
    intro u hu v hv a b ha hb hab
    change triangularRealNorm (a • u + b • v) < 1
    have hu' : triangularRealNorm u < 1 := hu; have hv' : triangularRealNorm v < 1 := hv
    have hcomb : ∀ x y : ℝ, |a * x + b * y| ≤ a * |x| + b * |y| := fun x y ↦
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have htri_add : triangularRealNorm (a • u + b • v) ≤
        a * triangularRealNorm u + b * triangularRealNorm v := by
      rw [triangularRealNorm_def, triangularRealNorm_def, triangularRealNorm_def]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h3 : |a * u.1 + b * v.1 - (a * u.2 + b * v.2)| ≤
          a * |u.1 - u.2| + b * |v.1 - v.2| := by
        rw [show a * u.1 + b * v.1 - (a * u.2 + b * v.2) =
          a * (u.1 - u.2) + b * (v.1 - v.2) by ring]; exact hcomb _ _
      refine max_le (max_le ((hcomb u.1 v.1).trans ?_) ((hcomb u.2 v.2).trans ?_)) (h3.trans ?_)
      · gcongr <;> exact (le_max_left _ _).trans (le_max_left _ _)
      · gcongr <;> exact (le_max_right _ _).trans (le_max_left _ _)
      · gcongr <;> exact le_max_right _ _
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · linarith [mul_lt_mul_of_pos_left hu' ha_pos, mul_le_mul_of_nonneg_left hv'.le hb]
  obtain ⟨H_star, hstar_mem, hstar_max, hstar_pos⟩ :=
    exists_lozengeEntropy_maximizer_continuumUnitHexagon
  refine ⟨H_star, hstar_mem, hstar_max, fun H hH hge ↦ ?_, hstar_pos⟩
  exact eqOn_closure_of_isMaximizer_lozengeEntropy hopen hbdd hne_R hconv.isPreconnected
    hH hstar_mem (fun H' hH' ↦ (hstar_max H' hH').trans hge) hstar_max

end PaperLib.Combinatorics.LozengeTiling
