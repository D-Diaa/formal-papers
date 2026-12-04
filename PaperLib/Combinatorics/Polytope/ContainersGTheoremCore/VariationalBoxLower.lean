module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalPatchBounds
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.LozengeRonkinDuality
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.ToroidalEntropyAsymptotics
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalLower
import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMaximizer
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Local Liquid Box Entropy Lower Bound for Planar Lozenge Tilings

This module establishes the local liquid-slope box entropy lower bound for planar lozenge tilings
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quasi-periodic continuum entropy rigidity and uniform gap**: on the unit square
   `Q₀ = (0, 1)²`, any admissible continuum height function `H` on an enlarged square
   `U_r = (-r, 1 + r)²` with `H(0, 0) = 0` and quasi-periodic shifts
   `H(1, y) = H(0, y) + p.1`, `H(x, 1) = H(x, 0) + p.2` for a liquid slope
   `p ∈ liquidSlopeTriangle` satisfies `lozengeEntropy Q₀ H ≤ lozengeSurfaceTension p`, with
   equality only when `H` coincides with `z ↦ p.1 * z.1 + p.2 * z.2` on `[0, 1]²`. By
   Arzelà--Ascoli compactness and upper semicontinuity of `lozengeEntropy`, any uniform deviation
   `≥ τ` on `[0, 1]²` incurs a uniform strict entropy defect `γ > 0`.
2. **Discrete-to-continuum McShane lifting and finite open covering**: lifting toroidal dimer
   coverings via `torusUnwrapHeight` and their rescaled asymmetric McShane extensions produces a
   finite family of `δ_i`-balls covering all bad toroidal coverings for large `L`, each bounded in
   cardinality via `eventually_card_discreteHeights_near_cont_le`.
3. **Local liquid box lower bound and two-sided entropy sandwich**: combining the bad-profile
   upper bound with `eventually_exists_torusFixedCount_ge_surfaceTension` proves
   `eventually_card_boxHeights_near_affine_ge` uniformly over all shifts `(a, b) ∈ ℤ × ℤ` and
   offsets `c ∈ ℝ`, and pairing it with `eventually_card_boxHeights_near_affine_le` yields
   `eventually_card_boxHeights_near_affine_mem_Icc` for arbitrary `p ∈ liquidSlopeTriangle` and
   `ε > 0`.

## Main declarations

- `PaperLib.Combinatorics.LozengeTiling.eventually_card_boxHeights_near_affine_ge`
- `PaperLib.Combinatorics.LozengeTiling.eventually_card_boxHeights_near_affine_mem_Icc`
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set Topology

/-! ### 1. Quasi-Periodic Continuum Entropy Rigidity -/

private def unitSquare : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private def padSquare (r : ℝ) : Set (ℝ × ℝ) := Ioo (-r) (1 + r) ×ˢ Ioo (-r) (1 + r)

private noncomputable def baseBox : Set (ℝ × ℝ) := padSquare (1 / 2)

private lemma isOpen_unitSquare : IsOpen unitSquare := isOpen_Ioo.prod isOpen_Ioo

private lemma isBounded_unitSquare : Bornology.IsBounded unitSquare :=
  (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)

private lemma isOpen_padSquare (r : ℝ) : IsOpen (padSquare r) := isOpen_Ioo.prod isOpen_Ioo

private lemma isBounded_padSquare (r : ℝ) : Bornology.IsBounded (padSquare r) :=
  (Metric.isBounded_Ioo (-r) (1 + r)).prod (Metric.isBounded_Ioo (-r) (1 + r))

private lemma closure_padSquare {r : ℝ} (hr : 0 < r) :
    closure (padSquare r) = Icc (-r) (1 + r) ×ˢ Icc (-r) (1 + r) := by
  rw [padSquare, closure_prod_eq, closure_Ioo (by linarith)]

private lemma unitSquare_subset_padSquare {r : ℝ} (hr : 0 < r) : unitSquare ⊆ padSquare r := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma padSquare_subset_padSquare {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    padSquare r₁ ⊆ padSquare r₂ := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma unitIcc_subset_closure_baseBox :
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ closure baseBox := by
  rw [baseBox, closure_padSquare (by norm_num)]
  rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma volume_real_unitSquare : volume.real unitSquare = 1 := by
  rw [Measure.real, unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.toReal_one]

private lemma volume_real_padSquare_diff {r : ℝ} (hr : 0 < r) :
    volume.real (padSquare r \ unitSquare) = (1 + 2 * r) ^ 2 - 1 := by
  have hvol_pad : volume (padSquare r) = ENNReal.ofReal ((1 + 2 * r) ^ 2) := by
    rw [padSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      show (1 + r) - (-r) = 1 + 2 * r by ring, ← ENNReal.ofReal_mul (by linarith), sq]
  have hvol_unit : volume unitSquare = 1 := by
    rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, one_mul]
  rw [Measure.real, measure_sdiff (unitSquare_subset_padSquare hr)
    isOpen_unitSquare.nullMeasurableSet (by rw [hvol_unit]; exact ENNReal.one_ne_top),
    hvol_pad, hvol_unit, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
    ENNReal.toReal_ofReal (by nlinarith)]

private lemma asymmetricSlopeGauge_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (u : ℝ × ℝ) :
    asymmetricSlopeGauge (c • u) = c * asymmetricSlopeGauge u := by
  rw [asymmetricSlopeGauge_def, asymmetricSlopeGauge_def, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_eq_mul, ← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero,
    mul_max_of_nonneg _ _ hc]

private lemma strict_supporting_gap {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle)
    {q : ℝ × ℝ} (hq : q ∈ closedSlopeTriangle) :
    let u := Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))
    let v := Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))
    lozengeSurfaceTension q ≤ lozengeSurfaceTension p + (q.1 - p.1) * u + (q.2 - p.2) * v ∧
      (q ≠ p → lozengeSurfaceTension q <
        lozengeSurfaceTension p + (q.1 - p.1) * u + (q.2 - p.2) * v) := by
  intro u v
  have hdu := lozengeRonkin_eq_surfaceTension_add_linear hp
  have hle := lozengeSurfaceTension_add_linear_le_lozengeRonkin u v hq
  refine ⟨by linarith, fun hne ↦ lt_of_le_of_ne (by linarith) fun heq ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • p ∈ liquidSlopeTriangle :=
    convex_comb_mem_liquidSlopeTriangle hq hp (by norm_num) (by norm_num) (by norm_num)
  have hstrict := lozengeSurfaceTension_strict_concave_of_comb_mem_liquidSlopeTriangle
    hq (liquidSlopeTriangle_subset_closedSlopeTriangle hp) hne (by norm_num) (by norm_num)
    (by norm_num) hmid
  have hmid_le := lozengeSurfaceTension_add_linear_le_lozengeRonkin u v
    (liquidSlopeTriangle_subset_closedSlopeTriangle hmid)
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hmid_le
  linarith

private lemma eq_on_Ioo_of_lipschitz_ae_deriv_zero' {K : NNReal} {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith K g (Ioo (0 : ℝ) 1))
    (hg_zero : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)), deriv g s = 0) :
    ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1, g s₁ = g s₂ := by
  have hle : ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1, s₁ ≤ s₂ → g s₁ = g s₂ := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hsub : uIcc s₁ s₂ ⊆ Ioo (0 : ℝ) 1 := by
      rw [uIcc_of_le h12]
      exact fun _ hs ↦ ⟨lt_of_lt_of_le hs₁.1 hs.1, lt_of_le_of_lt hs.2 hs₂.2⟩
    have hIoc : Ioc s₁ s₂ ⊆ Ioo (0 : ℝ) 1 := fun _ hs ↦
      ⟨lt_of_lt_of_le hs₁.1 hs.1.le, lt_of_le_of_lt hs.2 hs₂.2⟩
    have hftc : ∫ s in Ioc s₁ s₂, deriv g s = g s₂ - g s₁ := by
      rw [← intervalIntegral.integral_of_le h12,
        (hg_lip.mono hsub).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    have hzero : ∫ s in Ioc s₁ s₂, deriv g s = 0 := by
      simpa using MeasureTheory.integral_congr_ae
        (ae_mono (Measure.restrict_mono hIoc le_rfl) hg_zero)
    linarith
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with h | h
  · exact hle s₁ hs₁ s₂ hs₂ h
  · exact (hle s₂ hs₂ s₁ hs₁ h).symm

private lemma eq_on_unitSquare_of_ae_gradientPair_eq_zero {f : (ℝ × ℝ) → ℝ} {K : NNReal}
    (hLip : LipschitzOnWith K f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ᵐ z ∂(volume.restrict unitSquare), DifferentiableAt ℝ f z)
    (hgrad : ∀ᵐ z ∂(volume.restrict unitSquare), gradientPair f z = 0) (hf0 : f (0, 0) = 0) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f z = 0 := by
  have hae0 : ∀ g : ℝ → ℝ, ContinuousOn g (Ioo (0 : ℝ) 1) →
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), g t = 0) → ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 := by
    intro g hg_cont hg_ae t ht; by_contra hne
    have hW : IsOpen (Ioo (0 : ℝ) 1 ∩ {s | g s ≠ 0}) := isOpen_iff_mem_nhds.mpr fun s hs ↦
      Filter.inter_mem (isOpen_Ioo.mem_nhds hs.1)
        ((hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs.1)).eventually_ne hs.2)
    have hzero : volume ({s | g s ≠ 0} ∩ Ioo (0 : ℝ) 1) = 0 := by
      have h1 : volume.restrict (Ioo (0 : ℝ) 1) {s | ¬ g s = 0} = 0 := by rwa [← ae_iff]
      rwa [Measure.restrict_apply' measurableSet_Ioo] at h1
    exact (hW.measure_pos volume ⟨t, ht, hne⟩).ne' (inter_comm _ _ ▸ hzero)
  have hLo : LipschitzOnWith K f unitSquare :=
    hLip.mono fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hboth : ∀ᵐ z ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
      DifferentiableAt ℝ f z ∧ gradientPair f z = 0 := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hdiff.and hgrad
  have hhoriz : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
      f (s₁, y) = f (s₂, y) := fun y hy s₁ hs₁ s₂ hs₂ ↦ by
    have hae : ∀ᵐ y' ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, f (a, y') = f (b, y') := by
      filter_upwards [Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hboth),
        ae_restrict_mem measurableSet_Ioo] with y' hy_ae hy_m
      refine eq_on_Ioo_of_lipschitz_ae_deriv_zero' (K := K)
        (LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ by
          simpa [Prod.dist_eq] using hLo.dist_le_mul (x₁, y') ⟨hx₁, hy_m⟩ (x₂, y') ⟨hx₂, hy_m⟩)
        (hy_ae.mono fun s hs ↦ ?_)
      have hs1 : DifferentiableAt ℝ f (s, y') := hs.1
      have hhd := (hs1.hasFDerivAt.comp s
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const y' s))).hasDerivAt
      change deriv (f ∘ fun x ↦ (id x, y')) s = 0
      rw [hhd.deriv]
      simpa [gradientPair_fst] using congrArg Prod.fst hs.2
    exact sub_eq_zero.mp (hae0 _
      ((hLo.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨hs₁, ht⟩).sub
       (hLo.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨hs₂, ht⟩))
      (hae.mono fun _ ht ↦ sub_eq_zero.mpr (ht s₁ hs₁ s₂ hs₂)) y hy)
  have hvert : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      f (x, t₁) = f (x, t₂) := fun x hx t₁ ht₁ t₂ ht₂ ↦ by
    have hae : ∀ᵐ x' ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, f (x', a) = f (x', b) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hboth, ae_restrict_mem measurableSet_Ioo] with
          x' hx_ae hx_m
      refine eq_on_Ioo_of_lipschitz_ae_deriv_zero' (K := K)
        (LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
          simpa [Prod.dist_eq] using hLo.dist_le_mul (x', y₁) ⟨hx_m, hy₁⟩ (x', y₂) ⟨hx_m, hy₂⟩)
        (hx_ae.mono fun t ht ↦ ?_)
      have hhd := (ht.1.hasFDerivAt.comp t
        ((hasFDerivAt_const x' t).prodMk (hasFDerivAt_id t))).hasDerivAt
      change deriv (f ∘ Prod.mk x') t = 0
      rw [hhd.deriv]
      simpa [gradientPair_snd] using congrArg Prod.snd ht.2
    exact sub_eq_zero.mp (hae0 _
      ((hLo.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, ht₁⟩).sub
       (hLo.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, ht₂⟩))
      (hae.mono fun _ hs ↦ sub_eq_zero.mpr (hs t₁ ht₁ t₂ ht₂)) x hx)
  have hcl : closure unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [unitSquare, closure_prod_eq, closure_Ioo (by norm_num)]
  have hconst_cl : ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f u = f ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    intro u hu; by_contra hne
    have hev : ∀ᶠ w in 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] u,
        f w - f ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ 0 :=
      ((hLip.continuousOn.sub continuousOn_const).continuousWithinAt hu).eventually_ne
        (sub_ne_zero.mpr hne)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    obtain ⟨w, hw_o, hw_d⟩ := Metric.mem_closure_iff.mp (hcl.symm ▸ hu) ε hε
    exact hball (by rwa [dist_comm]) ⟨Ioo_subset_Icc_self hw_o.1, Ioo_subset_Icc_self hw_o.2⟩
      (sub_eq_zero.mpr ((hhoriz w.2 hw_o.2 w.1 hw_o.1 (1 / 2) ⟨by norm_num, by norm_num⟩).trans
        (hvert (1 / 2) ⟨by norm_num, by norm_num⟩ w.2 hw_o.2 (1 / 2) ⟨by norm_num, by norm_num⟩)))
  have hhalf : f ((1 / 2 : ℝ), (1 / 2 : ℝ)) = 0 := by
    have := hconst_cl (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩; linarith
  intro z hz; rw [hconst_cl z hz, hhalf]

private lemma integral_gradientPair_unitSquare_of_quasiPeriodic
    {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} {H : (ℝ × ℝ) → ℝ}
    (hH : IsAdmissibleHeight (padSquare r) H)
    (hper1 : ∀ y ∈ Icc (0 : ℝ) 1, H (1, y) = H (0, y) + p.1)
    (hper2 : ∀ x ∈ Icc (0 : ℝ) 1, H (x, 1) = H (x, 0) + p.2) :
    (∫ z in unitSquare, (gradientPair H z).1) = p.1 ∧
    (∫ z in unitSquare, (gradientPair H z).2) = p.2 := by
  have hz0 : ((0 : ℝ), (0 : ℝ)) ∈ innerBoxRegion (padSquare r) 1 := by
    rw [mem_innerBoxRegion]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have havg := boxAvgGrad_eq_setAverage_gradientPair (isOpen_padSquare r) hH one_pos hz0
  have hvol1 : volume.real (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) = 1 := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, one_mul, ENNReal.toReal_one]
  have hmeas_eq : volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) =
      volume.restrict unitSquare := by
    have h1 : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, h1]
  have hint_eq : boxAvgGrad 1 H (0, 0) = ∫ z in unitSquare, gradientPair H z := by
    rw [havg, setAverage_eq, hvol1, inv_one, one_smul, hmeas_eq]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [show ((0 : ℝ), (0 : ℝ)) + z = z by ext <;> simp])
  have hbox_eq : boxAvgGrad 1 H (0, 0) = p := by
    ext
    · rw [boxAvgGrad_fst, intervalIntegral.integral_congr (g := fun _ ↦ p.1) fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; simp only [zero_add]; linarith [hper1 t ht],
        intervalIntegral.integral_const]; norm_num
    · rw [boxAvgGrad_snd, intervalIntegral.integral_congr (g := fun _ ↦ p.2) fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs; simp only [zero_add]; linarith [hper2 s hs],
        intervalIntegral.integral_const]; norm_num
  have hgp_int : IntegrableOn (gradientPair H) unitSquare volume := by
    have : IsFiniteMeasure (volume.restrict unitSquare) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquare.measure_lt_top⟩
    refine Integrable.of_bound (aestronglyMeasurable_gradientPair _ H) 1 ?_
    filter_upwards [ae_mono (Measure.restrict_mono (unitSquare_subset_padSquare hr) le_rfl) hH.2]
      with z ⟨h1, h2, h3, h4, _⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨h3, by linarith⟩)
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hgp_int
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hgp_int
  rw [← hint_eq, hbox_eq] at hfst hsnd
  exact ⟨hfst, hsnd⟩

private lemma quasiPeriodic_entropy_le_and_rigidity
    {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle) {H : (ℝ × ℝ) → ℝ}
    (hH : IsAdmissibleHeight (padSquare r) H) (hH0 : H (0, 0) = 0)
    (hper1 : ∀ y ∈ Icc (0 : ℝ) 1, H (1, y) = H (0, y) + p.1)
    (hper2 : ∀ x ∈ Icc (0 : ℝ) 1, H (x, 1) = H (x, 0) + p.2) :
    lozengeEntropy unitSquare H ≤ lozengeSurfaceTension p ∧
      (lozengeEntropy unitSquare H = lozengeSurfaceTension p →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H z = p.1 * z.1 + p.2 * z.2) := by
  set u := Real.log (Real.sin (Real.pi * (1 - p.1)) / Real.sin (Real.pi * (p.1 + p.2)))
  set v := Real.log (Real.sin (-Real.pi * p.2) / Real.sin (Real.pi * (p.1 + p.2)))
  let L_aff : (ℝ × ℝ) → ℝ := fun q ↦
    lozengeSurfaceTension p + (q.1 - p.1) * u + (q.2 - p.2) * v
  have : IsFiniteMeasure (volume.restrict unitSquare) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_unitSquare.measure_lt_top⟩
  have hgp_int : IntegrableOn (gradientPair H) unitSquare volume := by
    refine Integrable.of_bound (aestronglyMeasurable_gradientPair _ H) 1 ?_
    filter_upwards [ae_mono (Measure.restrict_mono (unitSquare_subset_padSquare hr) le_rfl) hH.2]
      with z ⟨h1, h2, h3, h4, _⟩
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.mpr ⟨by linarith, h2⟩) (abs_le.mpr ⟨h3, by linarith⟩)
  have h1_int : IntegrableOn (fun z ↦ (gradientPair H z).1) unitSquare volume :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hgp_int
  have h2_int : IntegrableOn (fun z ↦ (gradientPair H z).2) unitSquare volume :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hgp_int
  have hc : IntegrableOn (fun _ : ℝ × ℝ ↦ lozengeSurfaceTension p) unitSquare volume :=
    integrableOn_const isBounded_unitSquare.measure_lt_top.ne
  have hc1 : IntegrableOn (fun _ : ℝ × ℝ ↦ p.1) unitSquare volume :=
    integrableOn_const isBounded_unitSquare.measure_lt_top.ne
  have hc2 : IntegrableOn (fun _ : ℝ × ℝ ↦ p.2) unitSquare volume :=
    integrableOn_const isBounded_unitSquare.measure_lt_top.ne
  have hL_int : IntegrableOn (fun z ↦ L_aff (gradientPair H z)) unitSquare volume :=
    (hc.add ((h1_int.sub hc1).mul_const u)).add ((h2_int.sub hc2).mul_const v)
  have hσ_int := integrableOn_lozengeSurfaceTension_gradientPair isBounded_unitSquare H
  obtain ⟨hint1, hint2⟩ := integral_gradientPair_unitSquare_of_quasiPeriodic hr hH hper1 hper2
  have hL_eval : ∫ z in unitSquare, L_aff (gradientPair H z) = lozengeSurfaceTension p := by
    have hadd1 := MeasureTheory.integral_add
      (f := fun z ↦ lozengeSurfaceTension p + ((gradientPair H z).1 - p.1) * u)
      (g := fun z ↦ ((gradientPair H z).2 - p.2) * v)
      (hc.add ((h1_int.sub hc1).mul_const u)) ((h2_int.sub hc2).mul_const v)
    have hadd2 := MeasureTheory.integral_add
      (f := fun _ : ℝ × ℝ ↦ lozengeSurfaceTension p)
      (g := fun z ↦ ((gradientPair H z).1 - p.1) * u) hc ((h1_int.sub hc1).mul_const u)
    change ∫ z in unitSquare,
      (lozengeSurfaceTension p + ((gradientPair H z).1 - p.1) * u) +
        ((gradientPair H z).2 - p.2) * v = lozengeSurfaceTension p
    rw [hadd1, hadd2, MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub h1_int hc1, MeasureTheory.integral_sub h2_int hc2,
      MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
      MeasureTheory.setIntegral_const, volume_real_unitSquare, hint1, hint2]
    simp
  have hgap_ae : ∀ᵐ z ∂(volume.restrict unitSquare),
      0 ≤ L_aff (gradientPair H z) - lozengeSurfaceTension (gradientPair H z) := by
    filter_upwards [ae_mono (Measure.restrict_mono (unitSquare_subset_padSquare hr) le_rfl) hH.2]
      with z hz; dsimp only [L_aff]; linarith [(strict_supporting_gap hp hz).1]
  have hle_ent : lozengeEntropy unitSquare H ≤ lozengeSurfaceTension p := by
    rw [lozengeEntropy_def, ← hL_eval]
    exact MeasureTheory.integral_mono_ae hσ_int hL_int (hgap_ae.mono fun _ hz ↦ by linarith)
  refine ⟨hle_ent, fun heq ↦ ?_⟩
  have hdiff_zero : ∫ z in unitSquare,
      (L_aff (gradientPair H z) - lozengeSurfaceTension (gradientPair H z)) = 0 := by
    rw [MeasureTheory.integral_sub hL_int hσ_int, hL_eval, ← lozengeEntropy_def, heq, sub_self]
  have hae_grad_eq : ∀ᵐ z ∂(volume.restrict unitSquare), gradientPair H z = p := by
    filter_upwards [(MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hgap_ae
      (hL_int.sub hσ_int)).mp hdiff_zero,
      ae_mono (Measure.restrict_mono (unitSquare_subset_padSquare hr) le_rfl) hH.2] with z hz0 hztri
    by_contra hne
    simp only [Pi.zero_apply, L_aff] at hz0
    linarith [(strict_supporting_gap hp hztri).2 hne]
  let f : (ℝ × ℝ) → ℝ := fun z ↦ H z - (p.1 * z.1 + p.2 * z.2)
  have hf_lip : LipschitzOnWith 4 f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hH_lip : LipschitzOnWith 2 H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hH.lipschitzOnWith.mono (by
        rw [closure_padSquare hr]; rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h1 := hH_lip.dist_le_mul x hx y hy
    have h2 := (abs_inner_le_triangularRealNorm (liquidSlopeTriangle_subset_closedSlopeTriangle hp)
      (x - y)).trans (triangularRealNorm_le_two_mul_norm (x - y))
    rw [Real.dist_eq, dist_eq_norm] at h1 ⊢
    have htri : |f x - f y| ≤ |H x - H y| + |p.1 * (x - y).1 + p.2 * (x - y).2| := by
      rw [show f x - f y = (H x - H y) - (p.1 * (x - y).1 + p.2 * (x - y).2) by
        simp [f]; ring]
      exact abs_sub _ _
    push_cast at h1 ⊢; linarith
  let L_p : (ℝ × ℝ) →L[ℝ] ℝ :=
    p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA_fd : ∀ z, HasFDerivAt (fun w : ℝ × ℝ ↦ p.1 * w.1 + p.2 * w.2) L_p z := fun z ↦ by
    convert L_p.hasFDerivAt (x := z) using 1; ext w; simp [L_p]
  have hf_diff : ∀ᵐ z ∂(volume.restrict unitSquare), DifferentiableAt ℝ f z := by
    filter_upwards [ae_mono (Measure.restrict_mono (unitSquare_subset_padSquare hr) le_rfl)
      (hH.ae_differentiableAt (isOpen_padSquare r))] with z hdz
    exact hdz.sub (hA_fd z).differentiableAt
  have hf_grad : ∀ᵐ z ∂(volume.restrict unitSquare), gradientPair f z = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono (unitSquare_subset_padSquare hr) le_rfl)
      (hH.ae_differentiableAt (isOpen_padSquare r)), hae_grad_eq] with z hdz hgz
    have hfd : fderiv ℝ f z = fderiv ℝ H z - L_p := (hdz.hasFDerivAt.sub (hA_fd z)).fderiv
    ext
    · rw [gradientPair_fst, hfd, sub_apply]
      have h1 := congrArg Prod.fst hgz; rw [gradientPair_fst] at h1; simp [L_p, h1]
    · rw [gradientPair_snd, hfd, sub_apply]
      have h2 := congrArg Prod.snd hgz; rw [gradientPair_snd] at h2; simp [L_p, h2]
  intro z hz
  have hfz := eq_on_unitSquare_of_ae_gradientPair_eq_zero hf_lip hf_diff hf_grad (by simp [f, hH0])
    z hz
  dsimp only [f] at hfz; linarith

/-! ### 2. Compactness, McShane Extension, and Uniform Quasi-Periodic Entropy Gap -/

private def admBaseSet : Set C(closure baseBox, ℝ) :=
  {f | (∀ u v : closure baseBox, f u - f v ≤ asymmetricSlopeGauge (u.1 - v.1)) ∧
    f ⟨(0, 0), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩ = 0}

private lemma isCompact_admBaseSet : IsCompact admBaseSet := by
  have : CompactSpace (closure baseBox) :=
    isCompact_iff_compactSpace.mp (isBounded_padSquare (1 / 2)).isCompact_closure
  let z₀ : closure baseBox :=
    ⟨(0, 0), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let P : Set (closure baseBox → ℝ) :=
    {g | (∀ u v : closure baseBox, g u - g v ≤ asymmetricSlopeGauge (u.1 - v.1)) ∧ g z₀ = 0}
  have himg : ContinuousMap.toFun '' admBaseSet = P := by
    ext g; constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · rintro ⟨hasym, h0⟩
      have hlip : LipschitzWith 2 g := LipschitzWith.of_dist_le_mul fun u v ↦ by
        rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
        have habs : |g u - g v| ≤ triangularRealNorm (u.1 - v.1) := by
          rw [abs_le]
          refine ⟨?_, (hasym u v).trans (asymmetricSlopeGauge_le_triangularRealNorm _)⟩
          have hvu := (hasym v u).trans (asymmetricSlopeGauge_le_triangularRealNorm _)
          rw [show v.1 - u.1 = -(u.1 - v.1) by abel, triangularRealNorm_neg] at hvu; linarith
        exact_mod_cast habs.trans (triangularRealNorm_le_two_mul_norm (u.1 - v.1))
      exact ⟨⟨g, hlip.continuous⟩, ⟨hasym, h0⟩, rfl⟩
  have hP_closed : IsClosed P := by
    have hPeq : P =
        {g : closure baseBox → ℝ | ∀ u v, g u - g v ≤ asymmetricSlopeGauge (u.1 - v.1)} ∩
          {g : closure baseBox → ℝ | g z₀ = 0} := rfl
    rw [hPeq]
    refine IsClosed.inter ?_
      (isClosed_eq (continuous_apply z₀ : Continuous fun g : closure baseBox → ℝ ↦ g z₀)
        continuous_const)
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      isClosed_le ((continuous_apply u : Continuous fun g : closure baseBox → ℝ ↦ g u).sub
        (continuous_apply v : Continuous fun g : closure baseBox → ℝ ↦ g v)) continuous_const
  have hP_sub : P ⊆ Set.pi Set.univ fun u : closure baseBox ↦
      Icc (-triangularRealNorm (u.1 - (0, 0))) (triangularRealNorm (u.1 - (0, 0))) := by
    intro g ⟨hasym, h0⟩ u _
    have h1 := (hasym u z₀).trans (asymmetricSlopeGauge_le_triangularRealNorm _)
    have h2 := (hasym z₀ u).trans (asymmetricSlopeGauge_le_triangularRealNorm _)
    rw [show z₀.1 - u.1 = -(u.1 - z₀.1) by abel, triangularRealNorm_neg] at h2
    rw [h0, sub_zero] at h1; rw [h0, zero_sub] at h2
    exact ⟨by linarith, h1⟩
  have hS1 : IsCompact (ContinuousMap.toFun '' admBaseSet) :=
    himg ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  have hS2 : Equicontinuous ((↑) : admBaseSet → closure baseBox → ℝ) := fun u ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ⟨ε / 2, by positivity, fun v hv f ↦ by
      have h1 := (f.2.1 v u).trans (asymmetricSlopeGauge_le_triangularRealNorm _)
      have h2 := (f.2.1 u v).trans (asymmetricSlopeGauge_le_triangularRealNorm _)
      rw [show u.1 - v.1 = -(v.1 - u.1) by abel, triangularRealNorm_neg] at h2
      have hnorm := triangularRealNorm_le_two_mul_norm (v.1 - u.1)
      rw [Real.dist_eq, abs_lt]; rw [Subtype.dist_eq, dist_eq_norm] at hv
      exact ⟨by linarith, by linarith⟩⟩
  exact ArzelaAscoli.isCompact_of_equicontinuous admBaseSet hS1 hS2

private def quasiPeriodicBadSet (p : ℝ × ℝ) (τ : ℝ) : Set C(closure baseBox, ℝ) :=
  {f ∈ admBaseSet |
    (∀ y (hy : y ∈ Icc (0 : ℝ) 1),
      f ⟨(1, y), unitIcc_subset_closure_baseBox ⟨⟨zero_le_one, le_rfl⟩, hy⟩⟩ =
        f ⟨(0, y), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩ + p.1) ∧
    (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      f ⟨(x, 1), unitIcc_subset_closure_baseBox ⟨hx, ⟨zero_le_one, le_rfl⟩⟩⟩ =
        f ⟨(x, 0), unitIcc_subset_closure_baseBox ⟨hx, ⟨le_rfl, zero_le_one⟩⟩⟩ + p.2) ∧
    (∃ z, ∃ hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      τ ≤ |f ⟨z, unitIcc_subset_closure_baseBox hz⟩ - (p.1 * z.1 + p.2 * z.2)|)}

private lemma tendsto_eval_of_tendsto_continuousMap {X : Type*} [MetricSpace X] [CompactSpace X]
    {f_n : ℕ → C(X, ℝ)} {f : C(X, ℝ)} {x_n : ℕ → X} {x : X}
    (hf : Tendsto f_n atTop (𝓝 f)) (hx : Tendsto x_n atTop (𝓝 x)) :
    Tendsto (fun k ↦ f_n k (x_n k)) atTop (𝓝 (f x)) := by
  have hunif := ContinuousMap.tendsto_iff_tendstoUniformly.mp hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif (ε / 2)
    (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (f.continuous.continuousAt.tendsto.comp hx) (ε / 2)
    (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 := hN₁ k ((le_max_left _ _).trans hk) (x_n k)
  have h2 := hN₂ k ((le_max_right _ _).trans hk)
  dsimp only [Function.comp_apply] at h2
  rw [dist_comm] at h1
  exact (dist_triangle _ (f (x_n k)) _).trans_lt (by linarith)

private lemma isCompact_quasiPeriodicBadSet (p : ℝ × ℝ) (τ : ℝ) :
    IsCompact (quasiPeriodicBadSet p τ) := by
  have : CompactSpace (closure baseBox) :=
    isCompact_iff_compactSpace.mp (isBounded_padSquare (1 / 2)).isCompact_closure
  refine isCompact_admBaseSet.of_isClosed_subset ?_ (fun _ hf ↦ hf.1)
  rw [← isSeqClosed_iff_isClosed]
  intro f_n f hf_mem hf_lim
  have hpt : ∀ u : closure baseBox, Tendsto (fun n ↦ f_n n u) atTop (𝓝 (f u)) := fun u ↦
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hf_lim).tendsto_at u
  refine ⟨⟨fun u v ↦ le_of_tendsto ((hpt u).sub (hpt v))
      (Eventually.of_forall fun n ↦ (hf_mem n).1.1 u v),
    tendsto_nhds_unique (hpt _) (by
      simpa only [(hf_mem _).1.2] using tendsto_const_nhds (x := (0 : ℝ)))⟩,
    fun y hy ↦ tendsto_nhds_unique (hpt _)
      (by simpa only [(hf_mem _).2.1 y hy] using (hpt _).add tendsto_const_nhds),
    fun x hx ↦ tendsto_nhds_unique (hpt _)
      (by simpa only [(hf_mem _).2.2.1 x hx] using (hpt _).add tendsto_const_nhds), ?_⟩
  choose z_n hz_n hfar_n using fun n ↦ (hf_mem n).2.2.2
  obtain ⟨z, hz, φ, hφ_mono, hφ_lim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hz_n
  refine ⟨z, hz, ?_⟩
  have hfz := tendsto_eval_of_tendsto_continuousMap (hf_lim.comp hφ_mono.tendsto_atTop)
    (tendsto_subtype_rng.mpr hφ_lim :
      Tendsto (fun k ↦ (⟨z_n (φ k), unitIcc_subset_closure_baseBox (hz_n (φ k))⟩ :
        closure baseBox)) atTop (𝓝 ⟨z, unitIcc_subset_closure_baseBox hz⟩))
  have hA : Tendsto (fun k ↦ p.1 * (z_n (φ k)).1 + p.2 * (z_n (φ k)).2) atTop
      (𝓝 (p.1 * z.1 + p.2 * z.2)) :=
    (tendsto_const_nhds.mul (continuous_fst.continuousAt.tendsto.comp hφ_lim)).add
      (tendsto_const_nhds.mul (continuous_snd.continuousAt.tendsto.comp hφ_lim))
  exact ge_of_tendsto (hfz.sub hA).abs (Eventually.of_forall fun k ↦ hfar_n (φ k))

private noncomputable def extBaseFun (f : C(closure baseBox, ℝ)) (z : ℝ × ℝ) : ℝ :=
  sInf {y : ℝ | ∃ u : closure baseBox, y = f u + asymmetricSlopeGauge (z - u.1)}

private lemma extBaseFun_props {f : C(closure baseBox, ℝ)} (hf : f ∈ admBaseSet) :
    (∀ z₁ z₂ : ℝ × ℝ, extBaseFun f z₁ - extBaseFun f z₂ ≤ asymmetricSlopeGauge (z₁ - z₂)) ∧
    (∀ u : closure baseBox, extBaseFun f u.1 = f u) := by
  let z₀ : closure baseBox :=
    ⟨(0, 0), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let S : (ℝ × ℝ) → Set ℝ := fun z ↦
    {y : ℝ | ∃ u : closure baseBox, y = f u + asymmetricSlopeGauge (z - u.1)}
  have hSne : ∀ z, (S z).Nonempty := fun z ↦ ⟨_, z₀, rfl⟩
  have hSbdd : ∀ z, BddBelow (S z) := fun z ↦ ⟨f z₀ - asymmetricSlopeGauge (z₀.1 - z), by
    rintro y ⟨u, rfl⟩
    have htri := asymmetricSlopeGauge_add_le (z₀.1 - z) (z - u.1)
    rw [show (z₀.1 - z) + (z - u.1) = z₀.1 - u.1 by abel] at htri
    linarith [hf.1 z₀ u]⟩
  refine ⟨fun z₁ z₂ ↦ ?_, fun u ↦ le_antisymm ?_ ?_⟩
  · suffices extBaseFun f z₁ - asymmetricSlopeGauge (z₁ - z₂) ≤ extBaseFun f z₂ by linarith
    refine le_csInf (hSne z₂) ?_
    rintro y ⟨u, rfl⟩
    have h1 : extBaseFun f z₁ ≤ f u + asymmetricSlopeGauge (z₁ - u.1) :=
      csInf_le (hSbdd z₁) ⟨u, rfl⟩
    have htri := asymmetricSlopeGauge_add_le (z₁ - z₂) (z₂ - u.1)
    rw [show (z₁ - z₂) + (z₂ - u.1) = z₁ - u.1 by abel] at htri
    linarith
  · exact (csInf_le (hSbdd u.1) ⟨u, rfl⟩).trans_eq (by simp [sub_self, asymmetricSlopeGauge_zero])
  · refine le_csInf (hSne u.1) ?_
    rintro y ⟨v, rfl⟩; linarith [hf.1 u v]

private lemma lozengeEntropy_upperSemicontinuous_general {R : Set (ℝ × ℝ)}
    (hR : IsOpen R) (hbdd : Bornology.IsBounded R)
    {H_n : ℕ → (ℝ × ℝ) → ℝ} {H : (ℝ × ℝ) → ℝ}
    (hAdm : ∀ n, IsAdmissibleHeight R (H_n n))
    (hunif : TendstoUniformlyOn H_n H atTop (closure R))
    (L : ℝ) (hL : ∀ᶠ n in atTop, L ≤ lozengeEntropy R (H_n n)) :
    L ≤ lozengeEntropy R H := by
  have hH_adm := isAdmissibleHeight_of_tendstoUniformlyOn hR hAdm hunif
  have hε_bd : ∀ ε : ℝ, 0 < ε →
      L - lozengeSurfaceTension (2 / 3, -1 / 3) * volume.real (R \ innerSymBoxRegion R ε) ≤
        ∫ z in innerBoxRegion R ε, lozengeSurfaceTension (boxAvgGrad ε H z) := fun ε hε ↦
    ge_of_tendsto (tendsto_integral_boxAvgGrad_of_tendstoUniformlyOn hR hbdd hε
      (fun n ↦ (hAdm n).lipschitzOnWith) hunif)
      (hL.mono fun n hn ↦ by
        linarith [lozengeEntropy_sub_le_integral_boxAvgGrad hR hbdd (hAdm n) hε])
  have hlhs : Tendsto (fun ε : ℝ ↦ L - lozengeSurfaceTension (2 / 3, -1 / 3) *
      volume.real (R \ innerSymBoxRegion R ε)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h0 := (tendsto_volume_real_diff_innerSymBoxRegion hR hbdd).const_mul
      (lozengeSurfaceTension (2 / 3, -1 / 3))
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto hlhs (tendsto_integral_boxAvgGrad_lozengeEntropy hR hbdd hH_adm)
    (Filter.eventually_of_mem self_mem_nhdsWithin hε_bd)

private lemma exists_quasiPeriodicBadSet_entropy_gap {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ γ > 0, ∀ f ∈ quasiPeriodicBadSet p τ,
      lozengeEntropy unitSquare (extBaseFun f) ≤ lozengeSurfaceTension p - γ := by
  classical
  by_contra hno; push Not at hno
  choose f_n hf_bad hf_ent using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have : CompactSpace (closure baseBox) :=
    isCompact_iff_compactSpace.mp (isBounded_padSquare (1 / 2)).isCompact_closure
  obtain ⟨f_lim, hf_lim_bad, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_quasiPeriodicBadSet p τ).tendsto_subseq hf_bad
  have hunif_base : TendstoUniformlyOn (fun k ↦ extBaseFun (f_n (φ k))) (extBaseFun f_lim)
      atTop (closure baseBox) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hlim := ContinuousMap.tendsto_iff_tendstoUniformly.mp hφ_tend
    have hEq1 : (fun k (u : closure baseBox) ↦ (extBaseFun (f_n (φ k))) u.1) =
        fun k (u : closure baseBox) ↦ f_n (φ k) u :=
      funext fun k ↦ funext fun u ↦ (extBaseFun_props (hf_bad (φ k)).1).2 u
    have hEq2 : (fun (u : closure baseBox) ↦ extBaseFun f_lim u.1) = ⇑f_lim :=
      funext fun u ↦ (extBaseFun_props hf_lim_bad.1).2 u
    simpa only [Function.comp_def, hEq1, hEq2] using hlim
  have hunif_unit := hunif_base.mono
    (closure_mono (unitSquare_subset_padSquare (r := 1 / 2) (by norm_num)))
  have hσ_le : lozengeSurfaceTension p ≤ lozengeEntropy unitSquare (extBaseFun f_lim) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    have hev : ∀ᶠ k in atTop,
        lozengeSurfaceTension p - η ≤ lozengeEntropy unitSquare (extBaseFun (f_n (φ k))) := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hφ_ge : N ≤ φ k := hk.trans (hφ_mono.id_le k)
      have hinv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith [hf_ent (φ k)]
    linarith [lozengeEntropy_upperSemicontinuous_general isOpen_unitSquare isBounded_unitSquare
      (fun k ↦ isAdmissibleHeight_of_asymmetricSlopeGauge unitSquare
        (extBaseFun_props (hf_bad (φ k)).1).1) hunif_unit (lozengeSurfaceTension p - η) hev]
  have heq_cl := (extBaseFun_props hf_lim_bad.1).2
  have hrig := quasiPeriodic_entropy_le_and_rigidity (r := 1 / 2) (by norm_num) hp
    (isAdmissibleHeight_of_asymmetricSlopeGauge (padSquare (1 / 2))
      (extBaseFun_props hf_lim_bad.1).1)
    ((heq_cl ⟨(0, 0), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩,
      ⟨le_rfl, zero_le_one⟩⟩⟩).trans hf_lim_bad.1.2)
    (fun y hy ↦ by
      rw [heq_cl ⟨(1, y), unitIcc_subset_closure_baseBox ⟨⟨zero_le_one, le_rfl⟩, hy⟩⟩,
        heq_cl ⟨(0, y), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩]
      exact hf_lim_bad.2.1 y hy)
    (fun x hx ↦ by
      rw [heq_cl ⟨(x, 1), unitIcc_subset_closure_baseBox ⟨hx, ⟨zero_le_one, le_rfl⟩⟩⟩,
        heq_cl ⟨(x, 0), unitIcc_subset_closure_baseBox ⟨hx, ⟨le_rfl, zero_le_one⟩⟩⟩]
      exact hf_lim_bad.2.2.1 x hx)
  obtain ⟨z, hz, hfar⟩ := hf_lim_bad.2.2.2
  have hz_eq := hrig.2 (le_antisymm hrig.1 hσ_le) z hz
  rw [heq_cl ⟨z, unitIcc_subset_closure_baseBox hz⟩] at hz_eq
  rw [hz_eq, sub_self, abs_zero] at hfar; linarith

private lemma exists_quasiPeriodic_cover_tol {p : ℝ × ℝ} {τ : ℝ}
    {U_cov : Set C(closure baseBox, ℝ)} (hU_open : IsOpen U_cov)
    (hsub : quasiPeriodicBadSet p τ ⊆ U_cov) :
    ∃ η > 0, ∀ f ∈ admBaseSet,
      (∀ y (hy : y ∈ Icc (0 : ℝ) 1),
        |f ⟨(1, y), unitIcc_subset_closure_baseBox ⟨⟨zero_le_one, le_rfl⟩, hy⟩⟩ -
          (f ⟨(0, y), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩ + p.1)| ≤ η) →
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        |f ⟨(x, 1), unitIcc_subset_closure_baseBox ⟨hx, ⟨zero_le_one, le_rfl⟩⟩⟩ -
          (f ⟨(x, 0), unitIcc_subset_closure_baseBox ⟨hx, ⟨le_rfl, zero_le_one⟩⟩⟩ + p.2)| ≤ η) →
      (∃ z, ∃ hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        τ ≤ |f ⟨z, unitIcc_subset_closure_baseBox hz⟩ - (p.1 * z.1 + p.2 * z.2)|) →
      f ∈ U_cov := by
  classical
  by_contra hno; push Not at hno
  choose f_n hf_adm hf_p1 hf_p2 hf_far hf_nout using
    fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have : CompactSpace (closure baseBox) :=
    isCompact_iff_compactSpace.mp (isBounded_padSquare (1 / 2)).isCompact_closure
  obtain ⟨f_lim, hf_lim_mem, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_admBaseSet.diff hU_open).tendsto_subseq fun n ↦ ⟨hf_adm n, hf_nout n⟩
  have hpt : ∀ u : closure baseBox, Tendsto (fun k ↦ f_n (φ k) u) atTop (𝓝 (f_lim u)) := fun u ↦
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hφ_tend).tendsto_at u
  have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hp1_lim : ∀ y (hy : y ∈ Icc (0 : ℝ) 1),
      f_lim ⟨(1, y), unitIcc_subset_closure_baseBox ⟨⟨zero_le_one, le_rfl⟩, hy⟩⟩ =
        f_lim ⟨(0, y), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩ + p.1 := by
    intro y hy
    have hle0 := le_of_tendsto_of_tendsto (((hpt _).sub ((hpt _).add tendsto_const_nhds)).abs) hzero
      (Eventually.of_forall fun k ↦ hf_p1 (φ k) y hy)
    linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
  have hp2_lim : ∀ x (hx : x ∈ Icc (0 : ℝ) 1),
      f_lim ⟨(x, 1), unitIcc_subset_closure_baseBox ⟨hx, ⟨zero_le_one, le_rfl⟩⟩⟩ =
        f_lim ⟨(x, 0), unitIcc_subset_closure_baseBox ⟨hx, ⟨le_rfl, zero_le_one⟩⟩⟩ + p.2 := by
    intro x hx
    have hle0 := le_of_tendsto_of_tendsto (((hpt _).sub ((hpt _).add tendsto_const_nhds)).abs) hzero
      (Eventually.of_forall fun k ↦ hf_p2 (φ k) x hx)
    linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
  choose z_n hz_n hfar_n using hf_far
  obtain ⟨z, hz, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (fun k ↦ hz_n (φ k))
  have hfz := tendsto_eval_of_tendsto_continuousMap (hφ_tend.comp hψ_mono.tendsto_atTop)
    (tendsto_subtype_rng.mpr hψ_lim :
      Tendsto (fun k ↦ (⟨z_n (φ (ψ k)), unitIcc_subset_closure_baseBox (hz_n (φ (ψ k)))⟩ :
        closure baseBox)) atTop (𝓝 ⟨z, unitIcc_subset_closure_baseBox hz⟩))
  have hA : Tendsto (fun k ↦ p.1 * (z_n (φ (ψ k))).1 + p.2 * (z_n (φ (ψ k))).2) atTop
      (𝓝 (p.1 * z.1 + p.2 * z.2)) :=
    (tendsto_const_nhds.mul (continuous_fst.continuousAt.tendsto.comp hψ_lim)).add
      (tendsto_const_nhds.mul (continuous_snd.continuousAt.tendsto.comp hψ_lim))
  exact hf_lim_mem.2 (hsub ⟨hf_lim_mem.1, hp1_lim, hp2_lim, z, hz,
    ge_of_tendsto (hfz.sub hA).abs (Eventually.of_forall fun k ↦ hfar_n (φ (ψ k)))⟩)

/-! ### 3. Rescaled Asymmetric McShane Extension of Toroidal Discrete Heights -/

private noncomputable def rescaledMcShane (L : ℕ) (H : (ℤ × ℤ) → ℤ) (z : ℝ × ℝ) : ℝ :=
  sInf {y : ℝ | ∃ u : ℤ × ℤ,
    y = (L : ℝ)⁻¹ * (H u : ℝ) + asymmetricSlopeGauge (z - (L : ℝ)⁻¹ • toShiftedReal u)}

private lemma rescaledMcShane_bddBelow (L : ℕ) {H : (ℤ × ℤ) → ℤ}
    (hH : IsDiscreteHeightOn Set.univ H) (z : ℝ × ℝ) :
    BddBelow {y : ℝ | ∃ u : ℤ × ℤ,
      y = (L : ℝ)⁻¹ * (H u : ℝ) + asymmetricSlopeGauge (z - (L : ℝ)⁻¹ • toShiftedReal u)} := by
  have hnn : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg L)
  refine ⟨(L : ℝ)⁻¹ * (H (0, 0) : ℝ) -
    asymmetricSlopeGauge ((L : ℝ)⁻¹ • toShiftedReal (0, 0) - z), ?_⟩
  rintro y ⟨u, rfl⟩
  have hscale : (L : ℝ)⁻¹ * (H (0, 0) : ℝ) - (L : ℝ)⁻¹ * (H u : ℝ) ≤
      asymmetricSlopeGauge ((L : ℝ)⁻¹ • toShiftedReal (0, 0) - (L : ℝ)⁻¹ • toShiftedReal u) := by
    rw [← mul_sub, ← smul_sub, asymmetricSlopeGauge_smul_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hH.sub_le_asymmetricSlopeGauge_univ (0, 0) u) hnn
  have htri := asymmetricSlopeGauge_add_le ((L : ℝ)⁻¹ • toShiftedReal (0, 0) - z)
    (z - (L : ℝ)⁻¹ • toShiftedReal u)
  rw [show ((L : ℝ)⁻¹ • toShiftedReal (0, 0) - z) + (z - (L : ℝ)⁻¹ • toShiftedReal u) =
    (L : ℝ)⁻¹ • toShiftedReal (0, 0) - (L : ℝ)⁻¹ • toShiftedReal u by abel] at htri
  linarith

private lemma rescaledMcShane_props (L : ℕ) {H : (ℤ × ℤ) → ℤ} (hH : IsDiscreteHeightOn Set.univ H) :
    (∀ z₁ z₂ : ℝ × ℝ, rescaledMcShane L H z₁ - rescaledMcShane L H z₂ ≤
      asymmetricSlopeGauge (z₁ - z₂)) ∧
    (∀ u : ℤ × ℤ, rescaledMcShane L H ((L : ℝ)⁻¹ • toShiftedReal u) = (L : ℝ)⁻¹ * (H u : ℝ)) := by
  have hnn : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg L)
  refine ⟨fun z₁ z₂ ↦ ?_, fun u ↦ le_antisymm ?_ ?_⟩
  · suffices rescaledMcShane L H z₁ - asymmetricSlopeGauge (z₁ - z₂) ≤ rescaledMcShane L H z₂ by
      linarith
    refine le_csInf ⟨_, (0, 0), rfl⟩ ?_
    rintro y ⟨u, rfl⟩
    have h1 : rescaledMcShane L H z₁ ≤
        (L : ℝ)⁻¹ * (H u : ℝ) + asymmetricSlopeGauge (z₁ - (L : ℝ)⁻¹ • toShiftedReal u) :=
      csInf_le (rescaledMcShane_bddBelow L hH z₁) ⟨u, rfl⟩
    have htri := asymmetricSlopeGauge_add_le (z₁ - z₂) (z₂ - (L : ℝ)⁻¹ • toShiftedReal u)
    rw [show (z₁ - z₂) + (z₂ - (L : ℝ)⁻¹ • toShiftedReal u) =
      z₁ - (L : ℝ)⁻¹ • toShiftedReal u by abel] at htri
    linarith
  · exact (csInf_le (rescaledMcShane_bddBelow L hH _) ⟨u, rfl⟩).trans_eq
      (by simp [sub_self, asymmetricSlopeGauge_zero])
  · refine le_csInf ⟨_, (0, 0), rfl⟩ ?_
    rintro y ⟨v, rfl⟩
    have hscale : (L : ℝ)⁻¹ * (H u : ℝ) - (L : ℝ)⁻¹ * (H v : ℝ) ≤
        asymmetricSlopeGauge ((L : ℝ)⁻¹ • toShiftedReal u - (L : ℝ)⁻¹ • toShiftedReal v) := by
      rw [← mul_sub, ← smul_sub, asymmetricSlopeGauge_smul_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hH.sub_le_asymmetricSlopeGauge_univ u v) hnn
    linarith

private lemma rescaledMcShane_shift {L : ℕ} (hL : 0 < L) {H : (ℤ × ℤ) → ℤ} {d : ℤ × ℤ} {Δ : ℤ}
    (hH : IsDiscreteHeightOn Set.univ H)
    (hper : ∀ u : ℤ × ℤ, H (u + ((L : ℤ) * d.1, (L : ℤ) * d.2)) = H u + Δ) (z : ℝ × ℝ) :
    rescaledMcShane L H (z + ((d.1 : ℝ), (d.2 : ℝ))) =
      rescaledMcShane L H z + (L : ℝ)⁻¹ * (Δ : ℝ) := by
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hsh : ∀ u : ℤ × ℤ, (z + ((d.1 : ℝ), (d.2 : ℝ))) -
      (L : ℝ)⁻¹ • toShiftedReal (u + ((L : ℤ) * d.1, (L : ℤ) * d.2)) =
      z - (L : ℝ)⁻¹ • toShiftedReal u := fun u ↦ by
    ext <;> (simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, toShiftedReal_fst,
      toShiftedReal_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]; field_simp [hLne]; ring)
  refine le_antisymm ?_ ?_
  · suffices rescaledMcShane L H (z + ((d.1 : ℝ), (d.2 : ℝ))) - (L : ℝ)⁻¹ * (Δ : ℝ) ≤
        rescaledMcShane L H z by linarith
    refine le_csInf ⟨_, (0, 0), rfl⟩ ?_
    rintro y ⟨u, rfl⟩
    have h1 : rescaledMcShane L H (z + ((d.1 : ℝ), (d.2 : ℝ))) ≤
        (L : ℝ)⁻¹ * (H (u + ((L : ℤ) * d.1, (L : ℤ) * d.2)) : ℝ) +
          asymmetricSlopeGauge ((z + ((d.1 : ℝ), (d.2 : ℝ))) -
            (L : ℝ)⁻¹ • toShiftedReal (u + ((L : ℤ) * d.1, (L : ℤ) * d.2))) :=
      csInf_le (rescaledMcShane_bddBelow L hH _) ⟨u + ((L : ℤ) * d.1, (L : ℤ) * d.2), rfl⟩
    rw [hsh u, hper u, Int.cast_add, mul_add] at h1; linarith
  · refine le_csInf ⟨_, (0, 0), rfl⟩ ?_
    rintro y ⟨u, rfl⟩
    set u' : ℤ × ℤ := u - ((L : ℤ) * d.1, (L : ℤ) * d.2)
    have hu' : u' + ((L : ℤ) * d.1, (L : ℤ) * d.2) = u := sub_add_cancel _ _
    have h1 : rescaledMcShane L H z ≤ (L : ℝ)⁻¹ * (H u' : ℝ) +
        asymmetricSlopeGauge (z - (L : ℝ)⁻¹ • toShiftedReal u') :=
      csInf_le (rescaledMcShane_bddBelow L hH z) ⟨u', rfl⟩
    have hsu := hsh u'; rw [hu'] at hsu
    have hpu := hper u'; rw [hu'] at hpu
    have hcast : (H u' : ℝ) = (H u : ℝ) - (Δ : ℝ) := by
      exact_mod_cast (show H u' = H u - Δ by omega)
    rw [← hsu, hcast, mul_sub] at h1; linarith

/-! ### 4. Local Liquid Box Lower Bound and Two-Sided Entropy Sandwich -/

private lemma finite_restrict_near_fun {V : Finset (ℤ × ℤ)} (target : ℤ × ℤ → ℝ) (R : ℝ)
    (P : (ℤ × ℤ → ℤ) → Prop) :
    Finite {g : V → ℤ // ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧ P H ∧
      ∀ v ∈ V, |(H v : ℝ) - target v| ≤ R} := by
  set B : ℕ := Nat.ceil (max R 0) + 2
  have hbd : ∀ g : {g : V → ℤ // ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧ P H ∧
      ∀ v ∈ V, |(H v : ℝ) - target v| ≤ R}, ∀ v : V,
      -(B : ℤ) ≤ g.1 v - ⌊target v.1⌋ ∧ g.1 v - ⌊target v.1⌋ ≤ (B : ℤ) := by
    rintro ⟨g, H, hHg, _, hcl⟩ ⟨v, hv⟩
    dsimp only; rw [← hHg ⟨v, hv⟩]
    have h1 := abs_le.mp ((hcl v hv).trans (le_max_left R 0))
    have hfl := Int.floor_le (target v); have hfl' := Int.sub_one_lt_floor (target v)
    have hcl' : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    exact ⟨by exact_mod_cast (show -((B : ℤ) : ℝ) ≤ ((H v - ⌊target v⌋ : ℤ) : ℝ) by
        push_cast [B]; linarith),
      by exact_mod_cast (show ((H v - ⌊target v⌋ : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) by
        push_cast [B]; linarith)⟩
  exact Finite.of_injective (fun g ↦ fun v : V ↦
    (⟨(g.1 v - ⌊target v.1⌋ + (B : ℤ)).toNat, by have := hbd g v; omega⟩ : Fin (2 * B + 1)))
    fun g₁ g₂ hEq ↦ Subtype.ext (funext fun v ↦ by
      have hv : (g₁.1 v - ⌊target v.1⌋ + (B : ℤ)).toNat =
          (g₂.1 v - ⌊target v.1⌋ + (B : ℤ)).toNat := congrArg Fin.val (congrFun hEq v)
      have := hbd g₁ v; have := hbd g₂ v; omega)

private lemma torus_bad_mem_openCov {p : ℝ × ℝ} {δ η_q : ℝ} (hδ : 0 < δ)
    {U_cov : Set C(closure baseBox, ℝ)}
    (hη_q : ∀ f ∈ admBaseSet,
      (∀ y (hy : y ∈ Icc (0 : ℝ) 1),
        |f ⟨(1, y), unitIcc_subset_closure_baseBox ⟨⟨zero_le_one, le_rfl⟩, hy⟩⟩ -
          (f ⟨(0, y), unitIcc_subset_closure_baseBox ⟨⟨le_rfl, zero_le_one⟩, hy⟩⟩ + p.1)| ≤ η_q) →
      (∀ x (hx : x ∈ Icc (0 : ℝ) 1),
        |f ⟨(x, 1), unitIcc_subset_closure_baseBox ⟨hx, ⟨zero_le_one, le_rfl⟩⟩⟩ -
          (f ⟨(x, 0), unitIcc_subset_closure_baseBox ⟨hx, ⟨le_rfl, zero_le_one⟩⟩⟩ + p.2)| ≤ η_q) →
      (∃ z, ∃ hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        δ / 2 ≤ |f ⟨z, unitIcc_subset_closure_baseBox hz⟩ - (p.1 * z.1 + p.2 * z.2)|) →
      f ∈ U_cov)
    {L c₁ c₂ : ℕ} [NeZero L] (hL2 : 2 ≤ L) (hL_δ : 6 / δ < (L : ℝ))
    (hslope : ‖(1 - (c₁ : ℝ) / (L : ℝ) ^ 2, -((c₂ : ℝ) / (L : ℝ) ^ 2)) - swapSlope p‖ < η_q / 2)
    {M : TorusDimerCovering L} (hc1 : typeICount M = c₁) (hc2 : typeIICount M = c₂)
    {u₀ : ℤ × ℤ} (hu₀ : u₀ ∈ latticeBox 0 0 L)
    (hfar : δ * (L : ℝ) < |(torusUnwrapHeight M u₀ : ℝ) - (p.1 * (u₀.1 : ℝ) + p.2 * (u₀.2 : ℝ))|) :
    ∃ g_M : C(closure baseBox, ℝ), g_M ∈ U_cov ∧
      ∀ u : ℤ × ℤ, (hu : (L : ℝ)⁻¹ • toShiftedReal u ∈ closure baseBox) →
        |(L : ℝ)⁻¹ * (torusUnwrapHeight M u : ℝ) - g_M ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu⟩| ≤
          (L : ℝ)⁻¹ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let H := torusUnwrapHeight M
  have hHdisc : IsDiscreteHeightOn Set.univ H := isDiscreteHeightOn_torusUnwrapHeight hL2 M
  obtain ⟨hd2, hd12⟩ := dvd_typeIICount_and_add hL2 M
  set Δ₁ : ℤ := (((typeICount M + typeIICount M) / L : ℕ) : ℤ)
  set Δ₂ : ℤ := -((typeIICount M / L : ℕ) : ℤ)
  have hΔ1_r : (L : ℝ)⁻¹ * (Δ₁ : ℝ) = ((c₁ : ℝ) + (c₂ : ℝ)) / (L : ℝ) ^ 2 := by
    have hmul : (L : ℝ) * (Δ₁ : ℝ) = (c₁ : ℝ) + (c₂ : ℝ) := by
      rw [← hc1, ← hc2]
      have hnat : L * ((typeICount M + typeIICount M) / L) = typeICount M + typeIICount M :=
        Nat.mul_div_cancel' hd12
      have hcast : ((L * ((typeICount M + typeIICount M) / L) : ℕ) : ℝ) =
          ((typeICount M + typeIICount M : ℕ) : ℝ) := congrArg Nat.cast hnat
      simpa only [Δ₁, Int.cast_natCast, Nat.cast_mul, Nat.cast_add] using hcast
    field_simp [hL_pos.ne']; linarith
  have hΔ2_r : (L : ℝ)⁻¹ * (Δ₂ : ℝ) = -((c₂ : ℝ) / (L : ℝ) ^ 2) := by
    have hmul : (L : ℝ) * (-(Δ₂ : ℝ)) = (c₂ : ℝ) := by
      rw [← hc2]
      have hnat : L * (typeIICount M / L) = typeIICount M := Nat.mul_div_cancel' hd2
      have hcast : ((L * (typeIICount M / L) : ℕ) : ℝ) = (typeIICount M : ℝ) :=
        congrArg Nat.cast hnat
      simpa only [Δ₂, Int.cast_neg, neg_neg, Int.cast_natCast, Nat.cast_mul] using hcast
    field_simp [hL_pos.ne']; linarith
  have h1s : |(1 - (c₁ : ℝ) / (L : ℝ) ^ 2) - (1 - (p.1 + p.2))| < η_q / 2 := by
    have hfst := norm_fst_le
      ((1 - (c₁ : ℝ) / (L : ℝ) ^ 2, -((c₂ : ℝ) / (L : ℝ) ^ 2)) - swapSlope p)
    have hlt := lt_of_le_of_lt hfst hslope
    simpa only [Prod.fst_sub, Real.norm_eq_abs, swapSlope_fst] using hlt
  have h2s : |(-((c₂ : ℝ) / (L : ℝ) ^ 2)) - p.2| < η_q / 2 := by
    have hsnd := norm_snd_le
      ((1 - (c₁ : ℝ) / (L : ℝ) ^ 2, -((c₂ : ℝ) / (L : ℝ) ^ 2)) - swapSlope p)
    have hlt := lt_of_le_of_lt hsnd hslope
    simpa only [Prod.snd_sub, Real.norm_eq_abs, swapSlope_snd] using hlt
  have hq1 : |(L : ℝ)⁻¹ * (Δ₁ : ℝ) - p.1| ≤ η_q := by
    rw [hΔ1_r, show ((c₁ : ℝ) + (c₂ : ℝ)) / (L : ℝ) ^ 2 - p.1 =
      -((1 - (c₁ : ℝ) / (L : ℝ) ^ 2) - (1 - (p.1 + p.2))) - ((-((c₂ : ℝ) / (L : ℝ) ^ 2)) - p.2)
      by ring]
    have htri := abs_sub (-((1 - (c₁ : ℝ) / (L : ℝ) ^ 2) - (1 - (p.1 + p.2))))
      ((-((c₂ : ℝ) / (L : ℝ) ^ 2)) - p.2)
    rw [abs_neg] at htri; linarith
  have hq2 : |(L : ℝ)⁻¹ * (Δ₂ : ℝ) - p.2| ≤ η_q := by
    rw [hΔ2_r]
    have hη_pos : 0 < η_q := by linarith [abs_nonneg (-((c₂ : ℝ) / (L : ℝ) ^ 2) - p.2)]
    linarith
  obtain ⟨hMc_lip, hMc_eq⟩ := rescaledMcShane_props L hHdisc
  have hMc_p1 : ∀ z : ℝ × ℝ, rescaledMcShane L H (z.1 + 1, z.2) =
      rescaledMcShane L H z + (L : ℝ)⁻¹ * (Δ₁ : ℝ) := fun z ↦ by
    have hz1 : (z.1 + 1, z.2) = z + (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
      ext <;> simp
    rw [hz1]
    refine rescaledMcShane_shift (by omega : 0 < L) (d := (1, 0)) (Δ := Δ₁) hHdisc (fun u ↦ ?_) z
    have hp1 := (torusUnwrapHeight_periodic hL2 M u).1
    have hΔ1_eq : (((typeICount M : ℤ) + (typeIICount M : ℤ)) / (L : ℤ)) = Δ₁ := by
      simp only [Δ₁, ← Int.natCast_add, ← Int.natCast_ediv]
    change torusUnwrapHeight M (u.1 + (L : ℤ) * 1, u.2 + (L : ℤ) * 0) =
      torusUnwrapHeight M u + Δ₁
    simpa [mul_one, mul_zero, add_zero, hΔ1_eq] using hp1
  have hMc_p2 : ∀ z : ℝ × ℝ, rescaledMcShane L H (z.1, z.2 + 1) =
      rescaledMcShane L H z + (L : ℝ)⁻¹ * (Δ₂ : ℝ) := fun z ↦ by
    have hz2 : (z.1, z.2 + 1) = z + (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) := by
      ext <;> simp
    rw [hz2]
    refine rescaledMcShane_shift (by omega : 0 < L) (d := (0, 1)) (Δ := Δ₂) hHdisc (fun u ↦ ?_) z
    have hp2 := (torusUnwrapHeight_periodic hL2 M u).2
    have hΔ2_eq : -((typeIICount M : ℤ) / (L : ℤ)) = Δ₂ := by
      simp only [Δ₂, ← Int.natCast_ediv]
    change torusUnwrapHeight M (u.1 + (L : ℤ) * 0, u.2 + (L : ℤ) * 1) =
      torusUnwrapHeight M u + Δ₂
    simpa [mul_one, mul_zero, add_zero, sub_eq_add_neg, hΔ2_eq] using hp2
  let G : (ℝ × ℝ) → ℝ := fun z ↦ rescaledMcShane L H z - rescaledMcShane L H (0, 0)
  have hG_asym : ∀ z₁ z₂, G z₁ - G z₂ ≤ asymmetricSlopeGauge (z₁ - z₂) := fun z₁ z₂ ↦ by
    dsimp only [G]; linarith [hMc_lip z₁ z₂]
  have hG_tri : ∀ z₁ z₂, |G z₁ - G z₂| ≤ triangularRealNorm (z₁ - z₂) := fun z₁ z₂ ↦ by
    rw [abs_le]
    refine ⟨?_, (hG_asym z₁ z₂).trans (asymmetricSlopeGauge_le_triangularRealNorm _)⟩
    have h2 := (hG_asym z₂ z₁).trans (asymmetricSlopeGauge_le_triangularRealNorm _)
    rw [show z₂ - z₁ = -(z₁ - z₂) by abel, triangularRealNorm_neg] at h2; linarith
  have hG_lip : LipschitzWith 2 G := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact_mod_cast (hG_tri z₁ z₂).trans (triangularRealNorm_le_two_mul_norm (z₁ - z₂))
  let g_M : C(closure baseBox, ℝ) := ⟨fun u ↦ G u.1, hG_lip.continuous.comp continuous_subtype_val⟩
  have hhalf_tn : triangularRealNorm ((L : ℝ)⁻¹ * (1 / 2 : ℝ), (0 : ℝ)) = (L : ℝ)⁻¹ * (1 / 2) := by
    rw [triangularRealNorm_def]
    have hp : (0 : ℝ) < (L : ℝ)⁻¹ * (1 / 2) := by positivity
    simp only [sub_zero, abs_zero, abs_of_pos hp, max_eq_left hp.le, max_self]
  have hF0_bd : |rescaledMcShane L H (0, 0)| ≤ (L : ℝ)⁻¹ := by
    have h0eq : rescaledMcShane L H ((L : ℝ)⁻¹ • toShiftedReal (0, 0)) = 0 := by
      rw [hMc_eq (0, 0)]; simp [H, torusUnwrapHeight_zero]
    have htri : |rescaledMcShane L H (0, 0)| ≤
        triangularRealNorm ((0, 0) - (L : ℝ)⁻¹ • toShiftedReal (0, 0)) := by
      have h := hG_tri (0, 0) ((L : ℝ)⁻¹ • toShiftedReal (0, 0))
      dsimp only [G] at h
      rwa [h0eq, sub_self, zero_sub, zero_sub, neg_neg] at h
    have hd : (0, 0) - (L : ℝ)⁻¹ • toShiftedReal (0, 0) = ((L : ℝ)⁻¹ * (1 / 2 : ℝ), (0 : ℝ)) := by
      ext <;> simp [toShiftedReal_def, smul_eq_mul]
    rw [hd, hhalf_tn] at htri; linarith [inv_pos.mpr hL_pos]
  have hg_far : ∃ z, ∃ hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      δ / 2 ≤ |g_M ⟨z, unitIcc_subset_closure_baseBox hz⟩ - (p.1 * z.1 + p.2 * z.2)| := by
    let z₀ : ℝ × ℝ := ((L : ℝ)⁻¹ * (u₀.1 : ℝ), (L : ℝ)⁻¹ * (u₀.2 : ℝ))
    rw [mem_latticeBox] at hu₀
    have hz₀ : z₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      have h1 : (0 : ℝ) ≤ (u₀.1 : ℝ) := by exact_mod_cast hu₀.1
      have h2 : (u₀.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : u₀.1 ≤ (L : ℤ))
      have h3 : (0 : ℝ) ≤ (u₀.2 : ℝ) := by exact_mod_cast hu₀.2.2.1
      have h4 : (u₀.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : u₀.2 ≤ (L : ℤ))
      exact ⟨⟨by positivity, (inv_mul_le_iff₀ hL_pos).mpr (by linarith)⟩,
        ⟨by positivity, (inv_mul_le_iff₀ hL_pos).mpr (by linarith)⟩⟩
    refine ⟨z₀, hz₀, ?_⟩
    have hdiv : δ < |(L : ℝ)⁻¹ * (H u₀ : ℝ) - (p.1 * z₀.1 + p.2 * z₀.2)| := by
      have h1 : (L : ℝ)⁻¹ * (δ * (L : ℝ)) <
          (L : ℝ)⁻¹ * |(torusUnwrapHeight M u₀ : ℝ) - (p.1 * (u₀.1 : ℝ) + p.2 * (u₀.2 : ℝ))| :=
        mul_lt_mul_of_pos_left hfar (inv_pos.mpr hL_pos)
      have h2 : (L : ℝ)⁻¹ * (δ * (L : ℝ)) = δ := by field_simp [hL_pos.ne']
      have h3 : (L : ℝ)⁻¹ *
            |(torusUnwrapHeight M u₀ : ℝ) - (p.1 * (u₀.1 : ℝ) + p.2 * (u₀.2 : ℝ))| =
          |(L : ℝ)⁻¹ * (H u₀ : ℝ) - (p.1 * z₀.1 + p.2 * z₀.2)| := by
        calc (L : ℝ)⁻¹ * |(H u₀ : ℝ) - (p.1 * (u₀.1 : ℝ) + p.2 * (u₀.2 : ℝ))|
            = |(L : ℝ)⁻¹| * |(H u₀ : ℝ) - (p.1 * (u₀.1 : ℝ) + p.2 * (u₀.2 : ℝ))| := by
              rw [abs_of_pos (inv_pos.mpr hL_pos)]
          _ = |(L : ℝ)⁻¹ * ((H u₀ : ℝ) - (p.1 * (u₀.1 : ℝ) + p.2 * (u₀.2 : ℝ)))| :=
              (abs_mul _ _).symm
          _ = |(L : ℝ)⁻¹ * (H u₀ : ℝ) - (p.1 * z₀.1 + p.2 * z₀.2)| := by
              congr 1; dsimp only [z₀]; ring
      linarith
    have hGu0 : |G ((L : ℝ)⁻¹ • toShiftedReal u₀) - (L : ℝ)⁻¹ * (H u₀ : ℝ)| ≤ (L : ℝ)⁻¹ := by
      dsimp only [G]; rw [hMc_eq u₀, sub_sub_cancel_left, abs_neg]; exact hF0_bd
    have hGsh : |G z₀ - G ((L : ℝ)⁻¹ • toShiftedReal u₀)| ≤ (L : ℝ)⁻¹ := by
      have h1 := hG_tri z₀ ((L : ℝ)⁻¹ • toShiftedReal u₀)
      have hd : z₀ - (L : ℝ)⁻¹ • toShiftedReal u₀ = ((L : ℝ)⁻¹ * (1 / 2 : ℝ), (0 : ℝ)) := by
        ext <;> simp [z₀, toShiftedReal_def, smul_eq_mul, mul_sub]
      rw [hd, hhalf_tn] at h1; linarith [inv_pos.mpr hL_pos]
    have h2L : 2 * (L : ℝ)⁻¹ ≤ δ / 2 := by
      have : 6 < (L : ℝ) * δ := (div_lt_iff₀ hδ).mp hL_δ
      rw [← mul_le_mul_iff_right₀ hL_pos]
      have : 2 * (L : ℝ)⁻¹ * (L : ℝ) = 2 := by field_simp [hL_pos.ne']
      linarith
    have htri : |(L : ℝ)⁻¹ * (H u₀ : ℝ) - (p.1 * z₀.1 + p.2 * z₀.2)| ≤
        |G z₀ - (p.1 * z₀.1 + p.2 * z₀.2)| + |G z₀ - G ((L : ℝ)⁻¹ • toShiftedReal u₀)| +
          |G ((L : ℝ)⁻¹ • toShiftedReal u₀) - (L : ℝ)⁻¹ * (H u₀ : ℝ)| := by
      have h1 := abs_sub_le ((L : ℝ)⁻¹ * (H u₀ : ℝ) - (p.1 * z₀.1 + p.2 * z₀.2))
        (G z₀ - (p.1 * z₀.1 + p.2 * z₀.2)) 0
      have h2 := abs_sub_le ((L : ℝ)⁻¹ * (H u₀ : ℝ)) (G ((L : ℝ)⁻¹ • toShiftedReal u₀)) (G z₀)
      rw [sub_sub_sub_cancel_right, sub_zero, sub_zero] at h1
      rw [abs_sub_comm ((L : ℝ)⁻¹ * (H u₀ : ℝ)) (G ((L : ℝ)⁻¹ • toShiftedReal u₀)),
        abs_sub_comm (G ((L : ℝ)⁻¹ • toShiftedReal u₀)) (G z₀)] at h2
      linarith
    dsimp only [g_M, ContinuousMap.coe_mk]; linarith
  refine ⟨g_M, hη_q g_M ⟨fun u v ↦ hG_asym u.1 v.1, by simp [g_M, G]⟩
    (fun y _ ↦ by
      have hp1 := hMc_p1 (0, y); rw [zero_add] at hp1
      dsimp only [g_M, G, ContinuousMap.coe_mk]
      rw [show rescaledMcShane L H (1, y) - rescaledMcShane L H (0, 0) -
        (rescaledMcShane L H (0, y) - rescaledMcShane L H (0, 0) + p.1) =
        (L : ℝ)⁻¹ * (Δ₁ : ℝ) - p.1 by linarith]; exact hq1)
    (fun x _ ↦ by
      have hp2 := hMc_p2 (x, 0); rw [zero_add] at hp2
      dsimp only [g_M, G, ContinuousMap.coe_mk]
      rw [show rescaledMcShane L H (x, 1) - rescaledMcShane L H (0, 0) -
        (rescaledMcShane L H (x, 0) - rescaledMcShane L H (0, 0) + p.2) =
        (L : ℝ)⁻¹ * (Δ₂ : ℝ) - p.2 by linarith]; exact hq2)
    hg_far, fun u _ ↦ ?_⟩
  dsimp only [g_M, G, ContinuousMap.coe_mk]; rw [hMc_eq u, sub_sub_cancel]; exact hF0_bd

private lemma eventually_card_boxHeights_origin_near_affine_ge {p : ℝ × ℝ}
    (hp : p ∈ liquidSlopeTriangle) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε)) ≤
        (Nat.card {g : latticeBox 0 0 L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧
            IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox 0 0 L,
              |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)} : ℝ) := by
  classical
  have hσ_pos := lozengeSurfaceTension_pos_of_mem_liquidSlopeTriangle hp
  obtain ⟨γ, hγ_pos, hγ_gap⟩ := exists_quasiPeriodicBadSet_entropy_gap hp (τ := δ / 2) (by linarith)
  let B_σ : ℝ := lozengeSurfaceTension (2 / 3, -1 / 3) + 1
  have hB_pos : 0 < B_σ := by
    change 0 < lozengeSurfaceTension (2 / 3, -1 / 3) + 1
    linarith [lozengeSurfaceTension_nonneg (2 / 3, -1 / 3)]
  let r : ℝ := min (1 / 8) (γ / (24 * B_σ))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_half : r ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hvol_diff : lozengeSurfaceTension (2 / 3, -1 / 3) *
      volume.real (padSquare r \ unitSquare) ≤ γ / 4 := by
    rw [volume_real_padSquare_diff hr_pos]
    have hr1 : r ≤ 1 / 8 := min_le_left _ _
    have hr2 : r ≤ γ / (24 * B_σ) := min_le_right _ _
    have h3 : (1 + 2 * r) ^ 2 - 1 ≤ γ / (4 * B_σ) := by
      have : 6 * (γ / (24 * B_σ)) = γ / (4 * B_σ) := by field_simp [hB_pos.ne']; ring
      nlinarith
    have h4 : lozengeSurfaceTension (2 / 3, -1 / 3) * (γ / (4 * B_σ)) ≤ γ / 4 := by
      have hleB : lozengeSurfaceTension (2 / 3, -1 / 3) ≤ B_σ := by
        change lozengeSurfaceTension (2 / 3, -1 / 3) ≤ lozengeSurfaceTension (2 / 3, -1 / 3) + 1
        linarith
      calc lozengeSurfaceTension (2 / 3, -1 / 3) * (γ / (4 * B_σ))
          ≤ B_σ * (γ / (4 * B_σ)) := by gcongr
        _ = γ / 4 := by field_simp [hB_pos.ne']
    exact (mul_le_mul_of_nonneg_left h3 (lozengeSurfaceTension_nonneg _)).trans h4
  have hbad_pad : ∀ f ∈ quasiPeriodicBadSet p (δ / 2),
      lozengeEntropy (padSquare r) (extBaseFun f) ≤ lozengeSurfaceTension p - 3 * γ / 4 := by
    intro f hf
    have hsplit : lozengeEntropy (padSquare r) (extBaseFun f) =
        lozengeEntropy unitSquare (extBaseFun f) +
          lozengeEntropy (padSquare r \ unitSquare) (extBaseFun f) := by
      rw [lozengeEntropy_def, lozengeEntropy_def, lozengeEntropy_def]
      have hint := integrableOn_lozengeSurfaceTension_gradientPair
        (isBounded_padSquare r) (extBaseFun f)
      have hadd := MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        ((isOpen_padSquare r).measurableSet.diff isOpen_unitSquare.measurableSet)
        (hint.mono_set (unitSquare_subset_padSquare hr_pos)) (hint.mono_set sdiff_subset)
      rwa [union_sdiff_cancel (unitSquare_subset_padSquare hr_pos)] at hadd
    have hdiff_le := lozengeEntropy_le_barycenter_mul_volume
      (R := padSquare r \ unitSquare) ((isBounded_padSquare r).subset sdiff_subset) (extBaseFun f)
    linarith [hγ_gap f hf]
  let K_r : Set (ℝ × ℝ) := Icc (-r / 2) (1 + r / 2) ×ˢ Icc (-r / 2) (1 + r / 2)
  have hK_sub : K_r ⊆ padSquare r := fun ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcover_ex : ∀ f : quasiPeriodicBadSet p (δ / 2),
      ∃ δf > 0, ∀ᶠ L : ℕ in atTop, ∀ (V : Finset (ℤ × ℤ)),
        (∀ v ∈ V, (L : ℝ)⁻¹ • toShiftedReal v ∈ K_r) →
        let U_L : Set (ℤ × ℤ) := {u : ℤ × ℤ | (L : ℝ)⁻¹ • toShiftedReal u ∈ padSquare r}
        (Nat.card {g : V → ℤ //
            ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧ IsDiscreteHeightOn U_L H ∧
              ∀ u ∈ U_L, |(L : ℝ)⁻¹ * (H u : ℝ) -
                extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal u)| ≤ δf} : ℝ) ≤
          Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 2)) := by
    intro f
    obtain ⟨δf, hδf, hev⟩ := eventually_card_discreteHeights_near_cont_le
      (isOpen_padSquare r) (isBounded_padSquare r) (isCompact_Icc.prod isCompact_Icc) hK_sub
      (isAdmissibleHeight_of_asymmetricSlopeGauge (padSquare r) (extBaseFun_props f.2.1).1)
      (η := γ / 4) (by linarith)
    exact ⟨δf, hδf, hev.mono fun L hL V hVK ↦ (hL V hVK).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hbad_pad f.1 f.2])
        (sq_nonneg _)))⟩
  choose δf hδf hev_f using hcover_ex
  have : CompactSpace (closure baseBox) :=
    isCompact_iff_compactSpace.mp (isBounded_padSquare (1 / 2)).isCompact_closure
  obtain ⟨F, hF_cov⟩ := (isCompact_quasiPeriodicBadSet p (δ / 2)).elim_finite_subcover
    (fun f : quasiPeriodicBadSet p (δ / 2) ↦ Metric.ball f.1 (δf f / 2))
    (fun _ ↦ Metric.isOpen_ball)
    fun f hf ↦ mem_iUnion.mpr ⟨⟨f, hf⟩, Metric.mem_ball_self (half_pos (hδf ⟨f, hf⟩))⟩
  let U_cov : Set C(closure baseBox, ℝ) := ⋃ f ∈ F, Metric.ball f.1 (δf f / 2)
  obtain ⟨η_q, hη_q_pos, hη_q⟩ :=
    exists_quasiPeriodic_cover_tol (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hF_cov
  set ε' : ℝ := min (min (ε / 2) (γ / 4)) (lozengeSurfaceTension p / 2)
  have hε'_pos : 0 < ε' := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hev_tor := eventually_exists_torusFixedCount_ge_surfaceTension
    (swapSlope_mem_liquidSlopeTriangle.mpr hp) (half_pos hη_q_pos) hε'_pos
  have hev_F : ∀ᶠ L : ℕ in atTop, ∀ f ∈ F, 2 / δf f ≤ (L : ℝ) ∧
      ∀ (V : Finset (ℤ × ℤ)), (∀ v ∈ V, (L : ℝ)⁻¹ • toShiftedReal v ∈ K_r) →
        let U_L : Set (ℤ × ℤ) := {u : ℤ × ℤ | (L : ℝ)⁻¹ • toShiftedReal u ∈ padSquare r}
        (Nat.card {g : V → ℤ //
            ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧ IsDiscreteHeightOn U_L H ∧
              ∀ u ∈ U_L, |(L : ℝ)⁻¹ * (H u : ℝ) -
                extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal u)| ≤ δf f} : ℝ) ≤
          Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 2)) :=
    (Filter.eventually_all_finset F).mpr fun f _ ↦
      ((eventually_ge_atTop (Nat.ceil (2 / δf f))).mono fun L hL ↦
        (Nat.le_ceil _).trans (by exact_mod_cast hL)).and (hev_f f)
  have hexp_atTop : ∀ c > (0 : ℝ), Tendsto (fun L : ℕ ↦ Real.exp (((L : ℝ) ^ 2) * c)) atTop atTop :=
    fun c hc ↦ Real.tendsto_exp_atTop.comp
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).atTop_mul_const hc)
  obtain ⟨L_sz, hL_sz⟩ := exists_nat_gt (max (2 : ℝ) (max (2 / r) (6 / δ)))
  filter_upwards [eventually_ge_atTop L_sz, hev_tor, hev_F,
    (hexp_atTop (γ / 4) (by positivity)).eventually_ge_atTop (2 * ((F.card : ℝ) + 1)),
    (hexp_atTop (ε / 2) (by positivity)).eventually_ge_atTop 2] with
    L hL_ge htor hF_bd hexp_F hexp_2
  have hL_gt : max (2 : ℝ) (max (2 / r) (6 / δ)) < (L : ℝ) :=
    lt_of_lt_of_le hL_sz (Nat.cast_le.mpr hL_ge)
  have hL2 : 2 ≤ L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hL_gt).le
  have : NeZero L := ⟨by omega⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL_r : 2 / r < (L : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hL_gt
  have hL_δ : 6 / δ < (L : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hL_gt
  obtain ⟨c₁, c₂, hslope_dist, htor_log⟩ := htor
  rw [lozengeSurfaceTension_swapSlope] at htor_log
  have htor_pos : 0 < torusFixedCount L c₁ c₂ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, Real.log_zero, mul_zero] at htor_log
    linarith [min_le_right (min (ε / 2) (γ / 4)) (lozengeSurfaceTension p / 2)]
  have htor_exp : Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε')) ≤
      (torusFixedCount L c₁ c₂ : ℝ) := by
    have hL2pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left htor_log hL2pos.le
    rw [← mul_assoc, mul_one_div_cancel hL2pos.ne', one_mul] at h1
    exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (Nat.cast_pos.mpr htor_pos))
  set TorS := {M : TorusDimerCovering L // typeICount M = c₁ ∧ typeIICount M = c₂}
  let isGood : TorS → Prop := fun M ↦
    ∀ u ∈ latticeBox 0 0 L,
      |(torusUnwrapHeight M.1 u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)
  let GoodFin : Finset TorS := Finset.univ.filter fun M ↦ isGood M
  let BadFin : Finset TorS := Finset.univ.filter fun M ↦ ¬ isGood M
  have hsplit_card : GoodFin.card + BadFin.card = torusFixedCount L c₁ c₂ := by
    rw [torusFixedCount_of_neZero, ← Finset.card_univ, Finset.card_filter_add_card_filter_not]
  have hV_in_K : ∀ v ∈ latticeBox 0 0 L, (L : ℝ)⁻¹ • toShiftedReal v ∈ K_r := by
    intro v hv; rw [mem_latticeBox] at hv
    have hv1_lo : (0 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hv.1
    have hv1_hi : (v.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : v.1 ≤ (L : ℤ))
    have hv2_lo : (0 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast hv.2.2.1
    have hv2_hi : (v.2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : v.2 ≤ (L : ℤ))
    have h12 : (L : ℝ)⁻¹ * (1 / 2 : ℝ) ≤ r / 2 := by
      rw [inv_mul_le_iff₀ hL_pos]; linarith [(div_lt_iff₀ hr_pos).mp hL_r]
    have h1 : (L : ℝ)⁻¹ * (v.1 : ℝ) ≤ 1 := (inv_mul_le_iff₀ hL_pos).mpr (by linarith)
    have h2 : (L : ℝ)⁻¹ * (v.2 : ℝ) ≤ 1 := (inv_mul_le_iff₀ hL_pos).mpr (by linarith)
    have hnn1 : 0 ≤ (L : ℝ)⁻¹ * (v.1 : ℝ) := by positivity
    have hnn2 : 0 ≤ (L : ℝ)⁻¹ * (v.2 : ℝ) := by positivity
    have hnn12 : 0 ≤ (L : ℝ)⁻¹ * (1 / 2 : ℝ) := by positivity
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, toShiftedReal_fst, toShiftedReal_snd,
        mul_sub] <;> linarith
  let U_L : Set (ℤ × ℤ) := {u : ℤ × ℤ | (L : ℝ)⁻¹ • toShiftedReal u ∈ padSquare r}
  let BadOf : quasiPeriodicBadSet p (δ / 2) → Finset TorS := fun f ↦
    BadFin.filter fun M ↦ ∀ u ∈ U_L,
      |(L : ℝ)⁻¹ * (torusUnwrapHeight M.1 u : ℝ) -
        extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal u)| ≤ δf f
  have hsub_biUnion : BadFin ⊆ F.biUnion BadOf := by
    intro M hM
    have hnot : ¬ isGood M := (Finset.mem_filter.mp hM).2
    simp only [isGood, not_forall, not_le] at hnot
    obtain ⟨u₀, hu₀, hfar⟩ := hnot
    obtain ⟨g_M, hg_cov, hg_eq⟩ := torus_bad_mem_openCov hδ hη_q hL2 hL_δ hslope_dist M.2.1 M.2.2
      hu₀ hfar
    simp only [mem_iUnion, exists_prop] at hg_cov
    obtain ⟨f, hfF, hdist_f⟩ := hg_cov
    refine Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨hM, fun u hu ↦ ?_⟩⟩
    have hu_cl : (L : ℝ)⁻¹ • toShiftedReal u ∈ closure baseBox :=
      subset_closure (padSquare_subset_padSquare hr_half hu)
    have h1 : |g_M ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu_cl⟩ -
        f.1 ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu_cl⟩| < δf f / 2 := by
      have hpt := ContinuousMap.dist_apply_le_dist (f := g_M) (g := f.1)
        ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu_cl⟩
      rw [Metric.mem_ball] at hdist_f; simpa only [Real.dist_eq] using lt_of_le_of_lt hpt hdist_f
    have h3 : (L : ℝ)⁻¹ ≤ δf f / 2 := by
      rw [inv_le_iff_one_le_mul₀ hL_pos]; linarith [(div_le_iff₀ (hδf f)).mp (hF_bd f hfF).1]
    have htri := abs_sub_le ((L : ℝ)⁻¹ * (torusUnwrapHeight M.1 u : ℝ))
      (g_M ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu_cl⟩) (f.1 ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu_cl⟩)
    rw [(extBaseFun_props f.2.1).2 ⟨(L : ℝ)⁻¹ • toShiftedReal u, hu_cl⟩]
    linarith [hg_eq u hu_cl]
  have hBad_card_le : (BadFin.card : ℝ) ≤
      (F.card : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 2)) := by
    have hcard_f : ∀ f ∈ F, ((BadOf f).card : ℝ) ≤
        Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 2)) := by
      intro f hfF
      set Target_f := {g : latticeBox 0 0 L → ℤ //
        ∃ H : (ℤ × ℤ) → ℤ, (∀ v : latticeBox 0 0 L, H v.1 = g v) ∧ IsDiscreteHeightOn U_L H ∧
          ∀ u ∈ U_L, |(L : ℝ)⁻¹ * (H u : ℝ) -
            extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal u)| ≤ δf f}
      have hTarget_fin : Finite Target_f := by
        let Sup_f := {g : latticeBox 0 0 L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ v : latticeBox 0 0 L, H v.1 = g v) ∧ IsDiscreteHeightOn U_L H ∧
            ∀ v ∈ latticeBox 0 0 L,
              |(H v : ℝ) - (L : ℝ) * extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)| ≤
                δf f * (L : ℝ)}
        have hfin : Finite Sup_f := finite_restrict_near_fun (V := latticeBox 0 0 L)
          (fun v ↦ (L : ℝ) * extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)) (δf f * (L : ℝ))
          (IsDiscreteHeightOn U_L)
        let ι : Target_f → Sup_f := fun g ↦ ⟨g.1, by
          rcases g.2 with ⟨H, hHg, hHdisc, hcl⟩
          refine ⟨H, hHg, hHdisc, fun v hv ↦ ?_⟩
          have hc := mul_le_mul_of_nonneg_left (hcl v (hK_sub (hV_in_K v hv))) hL_pos.le
          have habs : (L : ℝ) * |(L : ℝ)⁻¹ * (H v : ℝ) -
              extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)| =
              |(H v : ℝ) - (L : ℝ) * extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)| := by
            calc (L : ℝ) * |(L : ℝ)⁻¹ * (H v : ℝ) -
                  extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)|
                = |(L : ℝ)| * |(L : ℝ)⁻¹ * (H v : ℝ) -
                  extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)| := by rw [abs_of_pos hL_pos]
              _ = |(L : ℝ) * ((L : ℝ)⁻¹ * (H v : ℝ) -
                  extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v))| := (abs_mul _ _).symm
              _ = |(H v : ℝ) - (L : ℝ) * extBaseFun f.1 ((L : ℝ)⁻¹ • toShiftedReal v)| := by
                  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
          linarith⟩
        exact Finite.of_injective ι fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Sup_f → _) h)
      let Ψ : BadOf f → Target_f := fun M ↦
        ⟨fun v ↦ torusUnwrapHeight M.1.1 v.1, torusUnwrapHeight M.1.1, fun _ ↦ rfl,
          (isDiscreteHeightOn_torusUnwrapHeight hL2 M.1.1).mono (subset_univ _),
          (Finset.mem_filter.mp M.2).2⟩
      have hle : (BadOf f).card ≤ Nat.card Target_f := by
        have h1 := Nat.card_le_card_of_injective Ψ fun M₁ M₂ hEq ↦ by
          apply Subtype.ext; apply Subtype.ext
          exact injective_torusUnwrapHeight_on_box hL2 (congrArg Subtype.val hEq)
        rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
      exact (Nat.cast_le.mpr hle).trans ((hF_bd f hfF).2 (latticeBox 0 0 L) hV_in_K)
    have hsum : (BadFin.card : ℝ) ≤ ∑ f ∈ F, ((BadOf f).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_biUnion).trans Finset.card_biUnion_le
    exact hsum.trans ((Finset.sum_le_sum hcard_f).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hBad_half : (BadFin.card : ℝ) ≤ (1 / 2 : ℝ) * (torusFixedCount L c₁ c₂ : ℝ) := by
    have hε'_γ : ε' ≤ γ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    calc (BadFin.card : ℝ)
        ≤ (F.card : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 2)) :=
          hBad_card_le
      _ ≤ ((1 / 2 : ℝ) * Real.exp (((L : ℝ) ^ 2) * (γ / 4))) *
            Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 2)) := by gcongr; linarith
      _ = (1 / 2 : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - γ / 4)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε')) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (torusFixedCount L c₁ c₂ : ℝ) := by gcongr
  have hGood_ge : (1 / 2 : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε')) ≤
      (GoodFin.card : ℝ) := by
    have : (GoodFin.card : ℝ) + (BadFin.card : ℝ) = (torusFixedCount L c₁ c₂ : ℝ) := by
      exact_mod_cast hsplit_card
    linarith
  set BoxS := {g : latticeBox 0 0 L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox 0 0 L,
        |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ δ * (L : ℝ)}
  have hBoxS_fin : Finite BoxS := finite_restrict_near_fun
    (fun u ↦ p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ)) (δ * (L : ℝ))
    (IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)))
  let ι : GoodFin → BoxS := fun M ↦
    ⟨fun u ↦ torusUnwrapHeight M.1.1 u.1, torusUnwrapHeight M.1.1, fun _ ↦ rfl,
      (isDiscreteHeightOn_torusUnwrapHeight hL2 M.1.1).mono (subset_univ _),
      (Finset.mem_filter.mp M.2).2⟩
  have hGood_le_BoxS : GoodFin.card ≤ Nat.card BoxS := by
    have h1 := Nat.card_le_card_of_injective ι fun M₁ M₂ hEq ↦ by
      apply Subtype.ext; apply Subtype.ext
      exact injective_torusUnwrapHeight_on_box hL2 (congrArg Subtype.val hEq)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  have hε'_ε : ε' ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  calc Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε))
      = Real.exp (-(((L : ℝ) ^ 2) * (ε / 2))) *
          Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε / 2)) := by
        gcongr; rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp_2
    _ ≤ (1 / 2 : ℝ) * Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε')) := by gcongr
    _ ≤ (GoodFin.card : ℝ) := hGood_ge
    _ ≤ (Nat.card BoxS : ℝ) := by exact_mod_cast hGood_le_BoxS

/-- **Local liquid box entropy lower bound**: for every interior liquid slope
`p ∈ liquidSlopeTriangle` and every `δ > 0`, `ε > 0`, eventually for all large `L ∈ ℕ`, uniformly
over all lattice shifts `(a, b) ∈ ℤ × ℤ` and vertical offsets `c ∈ ℝ`, the number of discrete
height functions on `latticeBox a b L` staying within `δ L` of the affine plane
`p.1 * (u.1 - a) + p.2 * (u.2 - b) + c` is at least `exp (L² (lozengeSurfaceTension p - ε))`. -/
theorem eventually_card_boxHeights_near_affine_ge {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (a b : ℤ) (c : ℝ),
      Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε)) ≤
        (Nat.card {g : latticeBox a b L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
            IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox a b L,
              |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
                δ * (L : ℝ)} : ℝ) := by
  have hev0 := eventually_card_boxHeights_origin_near_affine_ge hp (half_pos hδ) hε
  obtain ⟨L₁, hL₁⟩ := exists_nat_gt (2 / δ)
  filter_upwards [hev0, eventually_ge_atTop L₁] with L hL0 hL1 a b c
  have h1_le : (1 : ℝ) ≤ (δ / 2) * (L : ℝ) := by
    linarith [(div_lt_iff₀ hδ).mp (lt_of_lt_of_le hL₁ (Nat.cast_le.mpr hL1))]
  set S₀ := {g : latticeBox 0 0 L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox 0 0 L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox 0 0 L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox 0 0 L,
        |(H u : ℝ) - (p.1 * (u.1 : ℝ) + p.2 * (u.2 : ℝ))| ≤ (δ / 2) * (L : ℝ)}
  set S_abc := {g : latticeBox a b L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox a b L,
        |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
          δ * (L : ℝ)}
  have hfin : Finite S_abc := finite_restrict_near_fun
    (fun u ↦ p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c) (δ * (L : ℝ))
    (IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)))
  let Φ : S₀ → S_abc := fun g ↦
    ⟨fun v ↦ g.1 ⟨(v.1.1 - a, v.1.2 - b), by
        have hv := mem_latticeBox.mp v.2; rw [mem_latticeBox]; omega⟩ + ⌊c⌋, by
      rcases g.2 with ⟨H, hHg, hHdisc, hHclose⟩
      refine ⟨fun v ↦ H (v.1 - a, v.2 - b) + ⌊c⌋, fun v ↦ by
        dsimp only; rw [hHg ⟨(v.1.1 - a, v.1.2 - b), by
          have hv := mem_latticeBox.mp v.2; rw [mem_latticeBox]; omega⟩], ?_, ?_⟩
      · rw [isDiscreteHeightOn_iff] at hHdisc ⊢
        intro v hv
        have hv' : (v.1 - a, v.2 - b) ∈ (latticeBox 0 0 L : Set (ℤ × ℤ)) := by
          rw [Finset.mem_coe, mem_latticeBox] at hv ⊢; omega
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
        · have h1' : (v.1 - a, v.2 - b) + (1, 0) ∈ (latticeBox 0 0 L : Set (ℤ × ℤ)) := by
            rw [Finset.mem_coe, mem_latticeBox] at h1 ⊢; simp at h1 ⊢; omega
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (hHdisc _ hv').1 h1'
        · have h2' : (v.1 - a, v.2 - b) + (0, -1) ∈ (latticeBox 0 0 L : Set (ℤ × ℤ)) := by
            rw [Finset.mem_coe, mem_latticeBox] at h2 ⊢; simp at h2 ⊢; omega
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (hHdisc _ hv').2.1 h2'
        · have h3' : (v.1 - a, v.2 - b) + (1, 1) ∈ (latticeBox 0 0 L : Set (ℤ × ℤ)) := by
            rw [Finset.mem_coe, mem_latticeBox] at h3 ⊢; simp at h3 ⊢; omega
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using (hHdisc _ hv').2.2 h3'
      · intro u hu
        have hu' : (u.1 - a, u.2 - b) ∈ latticeBox 0 0 L := by
          rw [mem_latticeBox] at hu ⊢; omega
        have hfl_abs : |(⌊c⌋ : ℝ) - c| ≤ 1 :=
          abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor c], by linarith [Int.floor_le c]⟩
        have hrew : ((H (u.1 - a, u.2 - b) + ⌊c⌋ : ℤ) : ℝ) -
            (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c) =
            ((H (u.1 - a, u.2 - b) : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) +
              p.2 * ((u.2 - b : ℤ) : ℝ))) + ((⌊c⌋ : ℝ) - c) := by push_cast; ring
        rw [hrew]
        exact (abs_add_le _ _).trans (by linarith [hHclose (u.1 - a, u.2 - b) hu'])⟩
  have hΦ_inj : Function.Injective Φ := fun g₁ g₂ hEq ↦ Subtype.ext (funext fun u ↦ by
    have hu' : (u.1.1 + a, u.1.2 + b) ∈ latticeBox a b L := by
      have hu := mem_latticeBox.mp u.2; rw [mem_latticeBox]; omega
    have hv := congrFun (congrArg Subtype.val hEq) ⟨(u.1.1 + a, u.1.2 + b), hu'⟩
    dsimp only [Φ] at hv
    have hpt : (⟨(u.1.1 + a - a, u.1.2 + b - b), by
        have := mem_latticeBox.mp hu'; rw [mem_latticeBox]; omega⟩ : latticeBox 0 0 L) = u :=
      Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    rw [hpt] at hv; omega)
  exact hL0.trans (by exact_mod_cast Nat.card_le_card_of_injective Φ hΦ_inj)

/-- **Two-sided local liquid box entropy sandwich**: for every interior liquid slope
`p ∈ liquidSlopeTriangle` and every `ε > 0`, there exists a tolerance `δ > 0` such that
eventually for all large `L ∈ ℕ`, uniformly over all lattice shifts `(a, b) ∈ ℤ × ℤ` and vertical
offsets `c ∈ ℝ`, the cardinality of discrete height functions on `latticeBox a b L` staying within
`δ L` of the affine plane `p.1 * (u.1 - a) + p.2 * (u.2 - b) + c` is sandwiched in the closed
exponential interval
`[exp (L² (lozengeSurfaceTension p - ε)), exp (L² (lozengeSurfaceTension p + ε))]`. -/
theorem eventually_card_boxHeights_near_affine_mem_Icc {p : ℝ × ℝ} (hp : p ∈ liquidSlopeTriangle)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ L : ℕ in atTop, ∀ (a b : ℤ) (c : ℝ),
      (Nat.card {g : latticeBox a b L → ℤ //
        ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
          IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
          ∀ u ∈ latticeBox a b L,
            |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
              δ * (L : ℝ)} : ℝ) ∈
        Icc (Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p - ε)))
          (Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p + ε))) := by
  obtain ⟨δ, hδ, hev_up⟩ := eventually_card_boxHeights_near_affine_le
    (liquidSlopeTriangle_subset_closedSlopeTriangle hp) hε
  have hev_lo := eventually_card_boxHeights_near_affine_ge hp hδ hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev_lo, hev_up] with L hlo hup a b c
  exact ⟨hlo a b c, hup a b c⟩

end PaperLib.Combinatorics.LozengeTiling
