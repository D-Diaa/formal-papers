/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import PaperLib.Analysis.StokesOseenExterior.HatBoxMultiplier

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Singularity-Free Hat-Box Bogovskii Operator: Smoothness, Support, and Divergence

This module constructs and analyzes the smooth Archimedes hat-box Bogovskii operator
$$(B_{w, D} f)(x) = \int_{p \in \mathrm{hatBoxDomain}(D)} \int_{r \in (0, D)}
  \bigl(f(x - \hat{\Phi}(p))\, w(x + r\,\theta(p_1, p_2))\, (r + p_0)^2\bigr)
  \cdot \theta(p_1, p_2)\, dr\, dp$$
for smooth weights $w$ and inputs $f$ on $\mathbb{R}^3$:

1. **Global $C^\infty$ regularity and linearity**: `contDiff_bogovskiiOp`, `bogovskiiOp_add`,
   `bogovskiiOp_smul`, and exact differentiation under the integral sign
   (`fderiv_bogovskiiOp_apply`) via `TauCeti.contDiffOn_integral_smul_of_contDiffOn` and
   `TauCeti.hasFDerivAt_integral_smul_of_contDiffOn`.
2. **Compact support inside star-shaped domains**:
   `hasCompactSupport_and_tsupport_subset_bogovskiiOp`.
3. **Exact pointwise divergence identity**:
   $\sum_{j=0}^2 \partial_j (B_{w, D} f)_j(x) = f(x) - (\int f)\, w(x)$ (`div_bogovskiiOp_eq`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

/-! ### Part 1: Singularity-Free Hat-Box Bogovskii Operator, Smoothness, and Derivative -/

section BogovskiiSmooth

/-- Singularity-free Archimedes hat-box Bogovskii operator: for weight `w : Euclid3 → ℝ`,
cutoff diameter `D : ℝ`, and input `f : Euclid3 → ℝ`,
$$(B_{w, D} f)(x) = \int_{p \in \mathrm{hatBoxDomain}(D)} \int_{r \in (0, D)}
  \bigl(f(x - \hat{\Phi}(p))\, w(x + r\,\theta(p_1, p_2))\, (r + p_0)^2\bigr)
  \cdot \theta(p_1, p_2)\, dr\, dp.$$ -/
def bogovskiiOp (w : Euclid3 → ℝ) (D : ℝ) (f : Euclid3 → ℝ) (x : Euclid3) : Euclid3 :=
  ∫ p in hatBoxDomain D, ∫ r in Ioo (0 : ℝ) D,
    (f (x - hatBoxMap p) * w (x + r • hatBoxUnit (p 1) (p 2)) * (r + p 0) ^ 2) •
      hatBoxUnit (p 1) (p 2)

theorem bogovskiiOp_def (w : Euclid3 → ℝ) (D : ℝ) (f : Euclid3 → ℝ) (x : Euclid3) :
    bogovskiiOp w D f x =
      ∫ p in hatBoxDomain D, ∫ r in Ioo (0 : ℝ) D,
        (f (x - hatBoxMap p) * w (x + r • hatBoxUnit (p 1) (p 2)) * (r + p 0) ^ 2) •
          hatBoxUnit (p 1) (p 2) := by
  rfl

@[simp]
theorem bogovskiiOp_zero_input (w : Euclid3 → ℝ) (D : ℝ) (x : Euclid3) :
    bogovskiiOp w D 0 x = 0 := by
  simp [bogovskiiOp]

/-- `hatBoxDomain D` is contained in `closedBall 0 (D + 2 + π)` whenever `0 < D`. -/
theorem hatBoxDomain_subset_closedBall {D : ℝ} (hD : 0 < D) :
    hatBoxDomain D ⊆ closedBall (0 : Euclid3) (D + 2 + π) := by
  intro p hp
  rw [mem_closedBall_zero_iff]
  have hp' := mem_hatBoxDomain.mp hp
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hpi : 0 < π := Real.pi_pos
  have hle : ‖p‖ ^ 2 ≤ (D + 2 + π) ^ 2 := by
    nlinarith [hsq, hp'.1.1, hp'.1.2, hp'.2.1.1, hp'.2.1.2, hp'.2.2.1, hp'.2.2.2]
  nlinarith [norm_nonneg p]

private lemma integrable_hatBox_integrand {w f : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : Continuous w) (hf : Continuous f) (x : Euclid3) :
    IntegrableOn (fun q : Euclid3 × ℝ ↦
      (f (x - hatBoxMap q.1) * w (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) * (q.2 + q.1 0) ^ 2) •
        hatBoxUnit (q.1 1) (q.1 2))
      (hatBoxDomain D ×ˢ Ioo (0 : ℝ) D) volume := by
  have hθ : Continuous (fun q : Euclid3 × ℝ ↦ hatBoxUnit (q.1 1) (q.1 2)) :=
    continuous_hatBoxUnit.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_fst).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_fst))
  have hc : Continuous (fun q : Euclid3 × ℝ ↦
      (f (x - hatBoxMap q.1) * w (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) * (q.2 + q.1 0) ^ 2) •
        hatBoxUnit (q.1 1) (q.1 2)) :=
    (((hf.comp (continuous_const.sub (continuous_hatBoxMap.comp continuous_fst))).mul
      (hw.comp (continuous_const.add (continuous_snd.smul hθ)))).mul
      ((continuous_snd.add
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst)).pow 2)).smul hθ
  exact (hc.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0 : Euclid3) (D + 2 + π)).prod isCompact_Icc)).mono_set
    (Set.prod_mono (hatBoxDomain_subset_closedBall hD) Ioo_subset_Icc_self)

private lemma bogovskiiOp_eq_prod_integral {w f : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : Continuous w) (hf : Continuous f) (x : Euclid3) :
    bogovskiiOp w D f x = ∫ q in (hatBoxDomain D ×ˢ Ioo (0 : ℝ) D),
      (f (x - hatBoxMap q.1) * w (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) * (q.2 + q.1 0) ^ 2) •
        hatBoxUnit (q.1 1) (q.1 2) := by
  have hprod : (volume : Measure (Euclid3 × ℝ)).restrict (hatBoxDomain D ×ˢ Ioo (0 : ℝ) D) =
      (volume.restrict (hatBoxDomain D)).prod (volume.restrict (Ioo (0 : ℝ) D)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint := integrable_hatBox_integrand hD hw hf x
  rw [hprod, integral_prod _ (by rwa [← hprod])]
  rfl

private abbrev hatBoxCompact (D : ℝ) : Set (Euclid3 × ℝ) :=
  closedBall (0 : Euclid3) (D + 2 + π) ×ˢ Icc (0 : ℝ) D

private def hatBoxMeasure (D : ℝ) : Measure (hatBoxCompact D) :=
  (volume : Measure (Euclid3 × ℝ)).comap Subtype.val

private def hatBoxWeight (D : ℝ) (q : hatBoxCompact D) : ℝ :=
  (hatBoxDomain D ×ˢ Ioo (0 : ℝ) D).indicator (fun p ↦ (p.2 + p.1 0) ^ 2) q.1

private def hatBoxParamMap (D : ℝ) (q : hatBoxCompact D) :
    Euclid3 × (Euclid3 × Euclid3) :=
  (hatBoxMap q.1.1, (q.1.2 • hatBoxUnit (q.1.1 1) (q.1.1 2), hatBoxUnit (q.1.1 1) (q.1.1 2)))

private def hatBoxIntegrand (w f : Euclid3 → ℝ)
    (q : Euclid3 × (Euclid3 × (Euclid3 × Euclid3))) : Euclid3 :=
  (f (q.1 - q.2.1) * w (q.1 + q.2.2.1)) • q.2.2.2

private lemma bogovskiiOp_eq_compact_param_integral {w f : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : Continuous w) (hf : Continuous f) (x : Euclid3) :
    bogovskiiOp w D f x =
      ∫ q : hatBoxCompact D,
        hatBoxWeight D q • hatBoxIntegrand w f (x, hatBoxParamMap D q) ∂hatBoxMeasure D := by
  set S : Set (Euclid3 × ℝ) := hatBoxDomain D ×ˢ Ioo (0 : ℝ) D
  have hK_meas : MeasurableSet (hatBoxCompact D) := measurableSet_closedBall.prod measurableSet_Icc
  have hS_meas : MeasurableSet S := (isOpen_hatBoxDomain D).measurableSet.prod measurableSet_Ioo
  have hSK : S ⊆ hatBoxCompact D :=
    Set.prod_mono (hatBoxDomain_subset_closedBall hD) Ioo_subset_Icc_self
  have hsub : ∫ q : hatBoxCompact D,
        hatBoxWeight D q • hatBoxIntegrand w f (x, hatBoxParamMap D q) ∂hatBoxMeasure D =
      ∫ q in hatBoxCompact D, S.indicator (fun p : Euclid3 × ℝ ↦
        (f (x - hatBoxMap p.1) * w (x + p.2 • hatBoxUnit (p.1 1) (p.1 2)) * (p.2 + p.1 0) ^ 2) •
          hatBoxUnit (p.1 1) (p.1 2)) q := by
    have h1 : ∫ q : hatBoxCompact D,
          hatBoxWeight D q • hatBoxIntegrand w f (x, hatBoxParamMap D q) ∂hatBoxMeasure D =
        ∫ q in hatBoxCompact D, S.indicator (fun p : Euclid3 × ℝ ↦ (p.2 + p.1 0) ^ 2) q •
          ((f (x - hatBoxMap q.1) * w (x + q.2 • hatBoxUnit (q.1 1) (q.1 2))) •
            hatBoxUnit (q.1 1) (q.1 2)) :=
      integral_subtype_comap hK_meas (μ := (volume : Measure (Euclid3 × ℝ)))
        (fun q : Euclid3 × ℝ ↦ S.indicator (fun p ↦ (p.2 + p.1 0) ^ 2) q •
          ((f (x - hatBoxMap q.1) * w (x + q.2 • hatBoxUnit (q.1 1) (q.1 2))) •
            hatBoxUnit (q.1 1) (q.1 2)))
    rw [h1]
    refine setIntegral_congr_fun hK_meas fun q _ ↦ ?_
    by_cases hq : q ∈ S
    · simp only [Set.indicator_of_mem hq, smul_smul]; congr 1; ring
    · simp only [Set.indicator_of_notMem hq, zero_smul]
  rw [hsub, setIntegral_indicator hS_meas, Set.inter_eq_right.mpr hSK,
    bogovskiiOp_eq_prod_integral hD hw hf x]

private lemma integrable_hatBox_weight (D : ℝ) :
    Integrable (hatBoxWeight D) (hatBoxMeasure D) := by
  set S : Set (Euclid3 × ℝ) := hatBoxDomain D ×ˢ Ioo (0 : ℝ) D
  have hK_meas : MeasurableSet (hatBoxCompact D) := measurableSet_closedBall.prod measurableSet_Icc
  have hS_meas : MeasurableSet S := (isOpen_hatBoxDomain D).measurableSet.prod measurableSet_Ioo
  have hK_comp : IsCompact (hatBoxCompact D) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hbase : IntegrableOn (fun p : Euclid3 × ℝ ↦ (p.2 + p.1 0) ^ 2) (hatBoxCompact D) volume :=
    ((continuous_snd.add ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
      continuous_fst)).pow 2).continuousOn.integrableOn_compact hK_comp
  have hind : IntegrableOn (S.indicator (fun p : Euclid3 × ℝ ↦ (p.2 + p.1 0) ^ 2))
      (hatBoxCompact D) volume :=
    hbase.indicator hS_meas
  change Integrable ((S.indicator fun p : Euclid3 × ℝ ↦ (p.2 + p.1 0) ^ 2) ∘ Subtype.val)
    (hatBoxMeasure D)
  rw [← (MeasurableEmbedding.subtype_coe hK_meas).integrable_map_iff]
  have hmap : Measure.map Subtype.val (hatBoxMeasure D) =
      (volume : Measure (Euclid3 × ℝ)).restrict (hatBoxCompact D) := by
    simpa only [hatBoxMeasure, Subtype.range_coe_subtype, Set.ofPred_mem_eq] using
      (MeasurableEmbedding.subtype_coe hK_meas).map_comap (volume : Measure (Euclid3 × ℝ))
  rw [hmap]
  exact hind

private lemma continuous_hatBox_param_map (D : ℝ) :
    Continuous (hatBoxParamMap D) := by
  have hcoe : Continuous (fun q : hatBoxCompact D ↦ q.1) := continuous_subtype_val
  have hθ : Continuous (fun q : hatBoxCompact D ↦ hatBoxUnit (q.1.1 1) (q.1.1 2)) :=
    continuous_hatBoxUnit.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp (continuous_fst.comp hcoe)).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp (continuous_fst.comp hcoe)))
  exact (continuous_hatBoxMap.comp (continuous_fst.comp hcoe)).prodMk
    (((continuous_snd.comp hcoe).smul hθ).prodMk hθ)

/-- Additivity of `bogovskiiOp w D` in the input function for continuous `w, f, g` and `D > 0`. -/
theorem bogovskiiOp_add {w f g : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) (x : Euclid3) :
    bogovskiiOp w D (f + g) x = bogovskiiOp w D f x + bogovskiiOp w D g x := by
  rw [bogovskiiOp_eq_prod_integral hD hw (hf.add hg) x,
    bogovskiiOp_eq_prod_integral hD hw hf x, bogovskiiOp_eq_prod_integral hD hw hg x,
    ← integral_add (integrable_hatBox_integrand hD hw hf x)
      (integrable_hatBox_integrand hD hw hg x)]
  refine setIntegral_congr_fun ((isOpen_hatBoxDomain D).measurableSet.prod measurableSet_Ioo)
    fun q _ ↦ ?_
  simp only [Pi.add_apply, add_mul, add_smul]

/-- Homogeneity of `bogovskiiOp w D` in the input function. -/
theorem bogovskiiOp_smul (w f : Euclid3 → ℝ) (D c : ℝ) (x : Euclid3) :
    bogovskiiOp w D (c • f) x = c • bogovskiiOp w D f x := by
  simp only [bogovskiiOp, Pi.smul_apply, smul_eq_mul, ← integral_smul]
  refine setIntegral_congr_fun (isOpen_hatBoxDomain D).measurableSet fun p _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [smul_smul]; congr 1; ring

/-- `bogovskiiOp w D f` is globally `C^∞` whenever `w` and `f` are `C^∞` and `D > 0`. -/
theorem contDiff_bogovskiiOp {w f : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (bogovskiiOp w D f) := by
  have : CompactSpace (hatBoxCompact D) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (hatBoxIntegrand w f) :=
    ((hf.comp (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))).mul
      (hw.comp (contDiff_fst.add (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))).smul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hon : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Euclid3 ↦ ∫ q : hatBoxCompact D,
        hatBoxWeight D q • hatBoxIntegrand w f (x, hatBoxParamMap D q) ∂hatBoxMeasure D) univ :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_hatBox_weight D)
      (continuous_hatBox_param_map D) isOpen_univ hF_smooth.contDiffOn
      (fun _ _ _ ↦ trivial)
  rw [← contDiffOn_univ]
  exact hon.congr fun x _ ↦ bogovskiiOp_eq_compact_param_integral hD hw.continuous hf.continuous x

/-- Exact directional Fréchet derivative of `bogovskiiOp w D f` (product rule under the integral):
$$D_v(B_{w, D} f)(x) = B_{w, D}(D_v f)(x) + B_{D_v w, D}(f)(x).$$ -/
theorem fderiv_bogovskiiOp_apply {w f : Euclid3 → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x v : Euclid3) :
    fderiv ℝ (bogovskiiOp w D f) x v =
      bogovskiiOp w D (fun y ↦ fderiv ℝ f y v) x +
      bogovskiiOp (fun y ↦ fderiv ℝ w y v) D f x := by
  have : CompactSpace (hatBoxCompact D) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hF_smooth : ContDiff ℝ 2 (hatBoxIntegrand w f) :=
    (((hf.of_le (by simp)).comp (contDiff_fst.sub (contDiff_fst.comp contDiff_snd))).mul
      ((hw.of_le (by simp)).comp
        (contDiff_fst.add (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))).smul
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have hfun : bogovskiiOp w D f = fun y : Euclid3 ↦ ∫ q : hatBoxCompact D,
      hatBoxWeight D q • hatBoxIntegrand w f (y, hatBoxParamMap D q) ∂hatBoxMeasure D :=
    funext fun y ↦ bogovskiiOp_eq_compact_param_integral hD hw.continuous hf.continuous y
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (integrable_hatBox_weight D)
    (continuous_hatBox_param_map D) isOpen_univ (hF_smooth.of_le (by norm_num)).contDiffOn
    (x₀ := x) (fun _ ↦ trivial)
  rw [hfun, hfd.fderiv]
  have hD_cont : Continuous (fun p : Euclid3 × (Euclid3 × (Euclid3 × Euclid3)) ↦
      fderiv ℝ (fun y ↦ hatBoxIntegrand w f (y, p.2)) p.1) := by
    have hon := ContDiffOn.fderiv_partial_of_isOpen (m := 0)
      (by simpa using (hF_smooth.of_le (by norm_num)).contDiffOn) isOpen_univ
    rwa [contDiffOn_zero, continuousOn_univ] at hon
  have hint_smul : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (h : hatBoxCompact D → E),
      Continuous h → Integrable (fun q : hatBoxCompact D ↦ hatBoxWeight D q • h q)
        (hatBoxMeasure D) := fun h hc ↦ by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ((integrable_hatBox_weight D).norm.mul_const M).mono'
      ((integrable_hatBox_weight D).aestronglyMeasurable.smul hc.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM q trivial) (norm_nonneg _))
  have hint_fd : Integrable (fun q : hatBoxCompact D ↦
      hatBoxWeight D q • fderiv ℝ (fun y ↦ hatBoxIntegrand w f (y, hatBoxParamMap D q)) x)
      (hatBoxMeasure D) :=
    hint_smul _ (hD_cont.comp (continuous_const.prodMk (continuous_hatBox_param_map D)))
  rw [ContinuousLinearMap.integral_apply hint_fd]
  have hpt : ∀ q : hatBoxCompact D,
      (hatBoxWeight D q • fderiv ℝ (fun y ↦ hatBoxIntegrand w f (y, hatBoxParamMap D q)) x) v =
      hatBoxWeight D q • hatBoxIntegrand w (fun y ↦ fderiv ℝ f y v) (x, hatBoxParamMap D q) +
      hatBoxWeight D q • hatBoxIntegrand (fun y ↦ fderiv ℝ w y v) f (x, hatBoxParamMap D q) := by
    intro q
    set ιq := hatBoxParamMap D q
    have h1 : HasFDerivAt (fun y ↦ f (y - ιq.1)) (fderiv ℝ f (x - ιq.1)) x := by
      have hsub : HasFDerivAt (fun y : Euclid3 ↦ y - ιq.1)
          (ContinuousLinearMap.id ℝ Euclid3) x := (hasFDerivAt_id x).sub_const _
      have hc := ((hf.differentiable (by simp) (x - ιq.1)).hasFDerivAt).comp x hsub
      rwa [ContinuousLinearMap.comp_id] at hc
    have h2 : HasFDerivAt (fun y ↦ w (y + ιq.2.1)) (fderiv ℝ w (x + ιq.2.1)) x := by
      have hadd : HasFDerivAt (fun y : Euclid3 ↦ y + ιq.2.1)
          (ContinuousLinearMap.id ℝ Euclid3) x := (hasFDerivAt_id x).add_const _
      have hc := ((hw.differentiable (by simp) (x + ιq.2.1)).hasFDerivAt).comp x hadd
      rwa [ContinuousLinearMap.comp_id] at hc
    have hsm : HasFDerivAt (fun y ↦ hatBoxIntegrand w f (y, ιq))
        ((f (x - ιq.1) • fderiv ℝ w (x + ιq.2.1) +
          w (x + ιq.2.1) • fderiv ℝ f (x - ιq.1)).smulRight ιq.2.2) x :=
      (h1.mul h2).smul_const ιq.2.2
    rw [smul_apply, hsm.fderiv]
    simp only [hatBoxIntegrand, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
      smul_eq_mul]
    rw [add_smul, smul_add, add_comm, mul_comm (w _)]
  simp_rw [hpt]
  have hdf_cont : Continuous (fun y ↦ fderiv ℝ f y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by simp))
  have hdw_cont : Continuous (fun y ↦ fderiv ℝ w y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hw.continuous_fderiv (by simp))
  have hint1 : Integrable (fun q : hatBoxCompact D ↦
      hatBoxWeight D q • hatBoxIntegrand w (fun y ↦ fderiv ℝ f y v) (x, hatBoxParamMap D q))
      (hatBoxMeasure D) :=
    hint_smul _ (((hdf_cont.comp (continuous_const.sub
        (continuous_fst.comp (continuous_hatBox_param_map D)))).mul
      (hw.continuous.comp (continuous_const.add
        (continuous_fst.comp (continuous_snd.comp (continuous_hatBox_param_map D)))))).smul
      (continuous_snd.comp (continuous_snd.comp (continuous_hatBox_param_map D))))
  have hint2 : Integrable (fun q : hatBoxCompact D ↦
      hatBoxWeight D q • hatBoxIntegrand (fun y ↦ fderiv ℝ w y v) f (x, hatBoxParamMap D q))
      (hatBoxMeasure D) :=
    hint_smul _ (((hf.continuous.comp (continuous_const.sub
        (continuous_fst.comp (continuous_hatBox_param_map D)))).mul
      (hdw_cont.comp (continuous_const.add
        (continuous_fst.comp (continuous_snd.comp (continuous_hatBox_param_map D)))))).smul
      (continuous_snd.comp (continuous_snd.comp (continuous_hatBox_param_map D))))
  rw [integral_add hint1 hint2,
    bogovskiiOp_eq_compact_param_integral hD hw.continuous hdf_cont x,
    bogovskiiOp_eq_compact_param_integral hD hdw_cont hf.continuous x]

/-- Compact support inside a star-shaped domain: if `IsStarShapedBall U x₀ r₀ R₁`,
`tsupport w ⊆ closedBall x₀ (r₀ / 2)`, `HasCompactSupport f`, and `tsupport f ⊆ U`, then
`bogovskiiOp w D f` has compact support contained in `U`. -/
theorem hasCompactSupport_and_tsupport_subset_bogovskiiOp {U : Set Euclid3} {x₀ : Euclid3}
    {r₀ R₁ D : ℝ} (hU : IsStarShapedBall U x₀ r₀ R₁) {w f : Euclid3 → ℝ}
    (hw_supp : tsupport w ⊆ closedBall x₀ (r₀ / 2))
    (hf_comp : HasCompactSupport f) (hf_sub : tsupport f ⊆ U) :
    HasCompactSupport (bogovskiiOp w D f) ∧ tsupport (bogovskiiOp w D f) ⊆ U := by
  obtain ⟨_, hr₀, _, _, _, hstar⟩ := isStarShapedBall_iff.mp hU
  let φ : (Euclid3 × Euclid3) × ℝ → Euclid3 := fun q ↦ (1 - q.2) • q.1.1 + q.2 • q.1.2
  let K_seg : Set Euclid3 := φ '' ((closedBall x₀ (r₀ / 2) ×ˢ tsupport f) ×ˢ Icc (0 : ℝ) 1)
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub continuous_snd).smul (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  have hK_comp : IsCompact K_seg :=
    (((isCompact_closedBall x₀ (r₀ / 2)).prod hf_comp).prod isCompact_Icc).image hφ_cont
  have hK_sub : K_seg ⊆ U := by
    rintro _ ⟨⟨⟨z, y⟩, t⟩, ⟨⟨hz, hy⟩, ht⟩, rfl⟩
    exact hstar z (closedBall_subset_ball (by linarith) hz) y (hf_sub hy) t ht
  have hsupp_sub : Function.support (bogovskiiOp w D f) ⊆ K_seg := by
    intro x hx
    by_contra hxK
    apply hx
    have hzero : ∀ p ∈ hatBoxDomain D, ∀ r ∈ Ioo (0 : ℝ) D,
        (f (x - hatBoxMap p) * w (x + r • hatBoxUnit (p 1) (p 2)) * (r + p 0) ^ 2) •
          hatBoxUnit (p 1) (p 2) = 0 := by
      intro p hp r hr
      by_cases hf0 : f (x - hatBoxMap p) = 0
      · simp [hf0]
      · by_cases hw0 : w (x + r • hatBoxUnit (p 1) (p 2)) = 0
        · simp [hw0]
        · exfalso
          apply hxK
          have hp' := mem_hatBoxDomain.mp hp
          have hsum_pos : 0 < r + p 0 := by linarith [hp'.1.1, hr.1]
          let t := r / (r + p 0)
          refine ⟨⟨⟨x + r • hatBoxUnit (p 1) (p 2), x - hatBoxMap p⟩, t⟩,
            ⟨⟨hw_supp (subset_tsupport w hw0), subset_tsupport f hf0⟩,
              ⟨div_nonneg hr.1.le hsum_pos.le, (div_le_one hsum_pos).mpr (by linarith [hp'.1.1])⟩⟩,
            ?_⟩
          have h1t : 1 - t = p 0 / (r + p 0) := by
            simp only [t]; field_simp [hsum_pos.ne']; ring
          have hcoeff : p 0 / (r + p 0) + r / (r + p 0) = 1 := by
            field_simp [hsum_pos.ne']; ring
          have hθ : p 0 / (r + p 0) * r = r / (r + p 0) * p 0 := by ring
          simp only [φ, hatBoxMap_eq, h1t, t, smul_add, smul_sub, smul_smul]
          calc (p 0 / (r + p 0)) • x + (p 0 / (r + p 0) * r) • hatBoxUnit (p 1) (p 2) +
                ((r / (r + p 0)) • x - (r / (r + p 0) * p 0) • hatBoxUnit (p 1) (p 2))
              = (p 0 / (r + p 0) + r / (r + p 0)) • x +
                (p 0 / (r + p 0) * r - r / (r + p 0) * p 0) • hatBoxUnit (p 1) (p 2) := by
                rw [add_smul, sub_smul]; abel
            _ = (1 : ℝ) • x + (0 : ℝ) • hatBoxUnit (p 1) (p 2) := by rw [hcoeff, hθ, sub_self]
            _ = x := by simp
    rw [bogovskiiOp]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hzero p hp r hr
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub,
    (closure_minimal hsupp_sub hK_comp.isClosed).trans hK_sub⟩

end BogovskiiSmooth

/-! ### Part 2: Exact Pointwise Divergence Identity -/

section ExactDivergence

private lemma bogovskii_inner_radial_identity {y x₀ θ : Euclid3} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hy : y ∈ ball x₀ R₁) (hθ : ‖θ‖ = 1) {w φ : Euclid3 → ℝ}
    (hw_cont : Continuous w) (hw_supp : tsupport w ⊆ ball x₀ R₁)
    (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) :
    let D := 2 * R₁
    ∫ ρ in Ioo (0 : ℝ) D, ∫ r in Ioo (0 : ℝ) D,
      ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ * w (y + (ρ + r) • θ) * (ρ + r) ^ 2 =
    ∫ R in Ioo (0 : ℝ) D, R ^ 2 * (w (y + R • θ) * (φ (y + R • θ) - φ y)) := by
  intro D
  have hD : 0 < D := by positivity
  have hw_far : ∀ R : ℝ, D ≤ R → w (y + R • θ) = 0 := by
    intro R hR
    by_contra hne
    have hmem : y + R • θ ∈ ball x₀ R₁ := hw_supp (subset_tsupport w hne)
    rw [mem_ball, dist_eq_norm] at hy hmem
    have htri : ‖R • θ‖ ≤ ‖y + R • θ - x₀‖ + ‖y - x₀‖ :=
      calc ‖R • θ‖ = ‖(y + R • θ - x₀) - (y - x₀)‖ := by congr 1; abel
        _ ≤ ‖y + R • θ - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hθ, mul_one] at htri
    linarith
  set T : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < q.2}
  have hT_meas : MeasurableSet T := (isOpen_lt continuous_fst continuous_snd).measurableSet
  let H : ℝ × ℝ → ℝ := fun q ↦
    ⟪_root_.gradient φ (y + q.1 • θ), θ⟫_ℝ * w (y + q.2 • θ) * q.2 ^ 2
  have hφ_grad_cont : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
      (hφ_smooth.continuous_fderiv (by simp))
  have hH_cont : Continuous H :=
    (((hφ_grad_cont.comp (continuous_const.add (continuous_fst.smul continuous_const))).inner
      continuous_const).mul
      (hw_cont.comp (continuous_const.add (continuous_snd.smul continuous_const)))).mul
      (continuous_snd.pow 2)
  have hstep1 : ∀ ρ ∈ Ioo (0 : ℝ) D,
      (∫ r in Ioo (0 : ℝ) D,
          ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ * w (y + (ρ + r) • θ) * (ρ + r) ^ 2) =
      ∫ R in Ioo (0 : ℝ) D, T.indicator H (ρ, R) := by
    intro ρ hρ
    have hshift : (∫ r in Ioo (0 : ℝ) D, H (ρ, ρ + r)) = ∫ R in Ioo ρ (ρ + D), H (ρ, R) := by
      have h1 := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun R ↦ (Ioo ρ (ρ + D)).indicator (fun t ↦ H (ρ, t)) R) ρ
      have hind1 : ∀ r : ℝ, (Ioo ρ (ρ + D)).indicator (fun t ↦ H (ρ, t)) (ρ + r) =
          (Ioo (0 : ℝ) D).indicator (fun t ↦ H (ρ, ρ + t)) r := fun r ↦ by
        by_cases hr : r ∈ Ioo (0 : ℝ) D
        · rw [Set.indicator_of_mem (s := Ioo ρ (ρ + D))
              ⟨by linarith [hr.1], by linarith [hr.2]⟩,
            Set.indicator_of_mem (s := Ioo (0 : ℝ) D) hr]
        · rw [Set.indicator_of_notMem (s := Ioo ρ (ρ + D))
              (fun h ↦ hr ⟨by linarith [h.1], by linarith [h.2]⟩),
            Set.indicator_of_notMem (s := Ioo (0 : ℝ) D) hr]
      simp_rw [hind1] at h1
      rwa [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo] at h1
    change (∫ r in Ioo (0 : ℝ) D, H (ρ, ρ + r)) = _
    rw [hshift, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext R
    by_cases hR1 : R ∈ Ioo ρ (ρ + D)
    · rw [Set.indicator_of_mem (s := Ioo ρ (ρ + D)) hR1]
      by_cases hRD : R < D
      · rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) D) ⟨by linarith [hρ.1, hR1.1], hRD⟩,
          Set.indicator_of_mem (s := T) (show (ρ, R) ∈ T from hR1.1)]
      · push Not at hRD
        rw [Set.indicator_of_notMem (s := Ioo (0 : ℝ) D) (fun h ↦ absurd h.2 (not_lt.mpr hRD))]
        simp only [H, hw_far R hRD, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem (s := Ioo ρ (ρ + D)) hR1]
      by_cases hR2 : R ∈ Ioo (0 : ℝ) D
      · rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) D) hR2,
          Set.indicator_of_notMem (s := T)
            (show (ρ, R) ∉ T from fun h ↦ hR1 ⟨h, by linarith [hρ.1, hR2.2]⟩)]
      · rw [Set.indicator_of_notMem (s := Ioo (0 : ℝ) D) hR2]
  rw [setIntegral_congr_fun measurableSet_Ioo hstep1]
  have hint_prod : Integrable (Function.uncurry fun ρ R ↦ T.indicator H (ρ, R))
      ((volume.restrict (Ioo (0 : ℝ) D)).prod (volume.restrict (Ioo (0 : ℝ) D))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hH_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).indicator hT_meas
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioo fun R hR ↦ ?_
  have hinner : (∫ ρ in Ioo (0 : ℝ) D, T.indicator H (ρ, R)) =
      ∫ ρ in Ioo (0 : ℝ) R, H (ρ, R) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext ρ
    by_cases hρR : ρ ∈ Ioo (0 : ℝ) R
    · rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) D) ⟨hρR.1, hρR.2.trans hR.2⟩,
        Set.indicator_of_mem (s := T) (show (ρ, R) ∈ T from hρR.2),
        Set.indicator_of_mem (s := Ioo (0 : ℝ) R) hρR]
    · rw [Set.indicator_of_notMem (s := Ioo (0 : ℝ) R) hρR]
      by_cases hρD : ρ ∈ Ioo (0 : ℝ) D
      · rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) D) hρD,
          Set.indicator_of_notMem (s := T) (show (ρ, R) ∉ T from fun h ↦ hρR ⟨hρD.1, h⟩)]
      · rw [Set.indicator_of_notMem (s := Ioo (0 : ℝ) D) hρD]
  rw [hinner]
  have hfactor : (∫ ρ in Ioo (0 : ℝ) R, H (ρ, R)) =
      (w (y + R • θ) * R ^ 2) * ∫ ρ in (0 : ℝ)..R, ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ := by
    rw [intervalIntegral.integral_of_le hR.1.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ by simp only [H]; ring
  rw [hfactor]
  have hftc : (∫ ρ in (0 : ℝ)..R, ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ) =
      φ (y + R • θ) - φ y := by
    have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ ↦ φ (y + t • θ)) ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ ρ := by
      intro ρ _
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • θ) θ ρ := by
        simpa using ((hasDerivAt_id ρ).smul_const θ).const_add y
      have hc := ((hφ_smooth.differentiable (by simp) (y + ρ • θ)).hasFDerivAt).comp_hasDerivAt ρ
        hline
      have hval : ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ = fderiv ℝ φ (y + ρ • θ) θ := by
        simp [gradient]
      rw [hval]
      exact hc
    have hint_g : IntervalIntegrable (fun ρ : ℝ ↦ ⟪_root_.gradient φ (y + ρ • θ), θ⟫_ℝ)
        volume 0 R :=
      ((hφ_grad_cont.comp (continuous_const.add (continuous_id'.smul continuous_const))).inner
        continuous_const).intervalIntegrable 0 R
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
  rw [hftc]; ring

private lemma swap_first_of_three_Ioo {D : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ} (hF_cont : Continuous F) :
    (∫ ρ in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π, F (ρ, (z, α))) =
      ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π, ∫ ρ in Ioo (0 : ℝ) D, F (ρ, (z, α)) := by
  have hF_int : Integrable F
      ((volume.restrict (Ioo (0 : ℝ) D)).prod
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π)))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod,
      ← Measure.volume_eq_prod]
    exact (hF_cont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have h1 : (∫ ρ in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π, F (ρ, (z, α))) =
      ∫ ρ in Ioo (0 : ℝ) D, ∫ za in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-π) π, F (ρ, za) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
    have hza_int : Integrable (fun za : ℝ × ℝ ↦ F (ρ, za))
        ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioo (-π) π))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcomp : Continuous (fun za : ℝ × ℝ ↦ F (ρ, za)) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      exact (hcomp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hza_int]
  rw [h1]
  have h2 : (∫ ρ in Ioo (0 : ℝ) D, ∫ za in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-π) π, F (ρ, za)) =
      ∫ za in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-π) π, ∫ ρ in Ioo (0 : ℝ) D, F (ρ, za) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_integral_swap hF_int
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ hF_int.swap.integral_prod_left

private lemma bogovskii_weak_divergence {x₀ : Euclid3} {R₁ : ℝ} (hR₁ : 0 < R₁)
    {w f : Euclid3 → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_supp : HasCompactSupport w)
    (hw_sub : tsupport w ⊆ ball x₀ R₁) (hw_int : ∫ z, w z = 1)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ ball x₀ R₁) (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let D := 2 * R₁
    ∫ x : Euclid3, ⟪_root_.gradient (φ : Euclid3 → ℝ) x, bogovskiiOp w D f x⟫_ℝ =
      -∫ x : Euclid3, (φ : Euclid3 → ℝ) x * (f x - (∫ y, f y) * w x) := by
  intro D
  have hD : 0 < D := by positivity
  have hφ_grad_cont : Continuous (_root_.gradient (φ : Euclid3 → ℝ)) :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  set S : Set (Euclid3 × ℝ) := hatBoxDomain D ×ˢ Ioo (0 : ℝ) D
  have hS_meas : MeasurableSet S := (isOpen_hatBoxDomain D).measurableSet.prod measurableSet_Ioo
  have hS_fin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_hatBoxDomain_lt_top D) (measure_Ioo_lt_top (μ := volume))
  have hprodS : (volume : Measure (Euclid3 × ℝ)).restrict S =
      (volume.restrict (hatBoxDomain D)).prod (volume.restrict (Ioo (0 : ℝ) D)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let G : Euclid3 → Euclid3 × ℝ → ℝ := fun x q ↦
    ⟪_root_.gradient (φ : Euclid3 → ℝ) x, hatBoxUnit (q.1 1) (q.1 2)⟫_ℝ *
      (f (x - hatBoxMap q.1) * w (x + q.2 • hatBoxUnit (q.1 1) (q.1 2)) * (q.2 + q.1 0) ^ 2)
  have hG_cont : Continuous (Function.uncurry G) := by
    have hθ : Continuous (fun q : Euclid3 × (Euclid3 × ℝ) ↦ hatBoxUnit (q.2.1 1) (q.2.1 2)) :=
      continuous_hatBoxUnit.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
          (continuous_fst.comp continuous_snd)).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
            (continuous_fst.comp continuous_snd)))
    exact ((hφ_grad_cont.comp continuous_fst).inner hθ).mul
      (((hf_smooth.continuous.comp (continuous_fst.sub
          (continuous_hatBoxMap.comp (continuous_fst.comp continuous_snd)))).mul
        (hw_smooth.continuous.comp (continuous_fst.add
          ((continuous_snd.comp continuous_snd).smul hθ)))).mul
        (((continuous_snd.comp continuous_snd).add
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
            (continuous_fst.comp continuous_snd))).pow 2))
  have hG_int : Integrable (Function.uncurry G)
      ((volume : Measure Euclid3).prod ((volume : Measure (Euclid3 × ℝ)).restrict S)) := by
    have hK_comp : IsCompact (tsupport (φ : Euclid3 → ℝ) ×ˢ
        (closedBall (0 : Euclid3) (D + 2 + π) ×ˢ Icc (0 : ℝ) D)) :=
      φ.hasCompactSupport.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG_cont.continuousOn
    have hdom_x : Integrable (fun x : Euclid3 ↦
        (tsupport (φ : Euclid3 → ℝ)).indicator (fun _ ↦ max M 0) x) volume :=
      (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
        (integrableOn_const (C := max M 0) (hs := φ.hasCompactSupport.measure_lt_top.ne))
    refine (hdom_x.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := hS_fin.ne))).mono'
      hG_cont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS_meas)] with ⟨x, q⟩ hqS
    rw [Function.uncurry_apply_pair, mul_one]
    by_cases hx : x ∈ tsupport (φ : Euclid3 → ℝ)
    · rw [Set.indicator_of_mem hx]
      exact (hM (x, q) ⟨hx, ⟨hatBoxDomain_subset_closedBall hD hqS.1,
        Ioo_subset_Icc_self hqS.2⟩⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hx]
      have h0 : (φ : Euclid3 → ℝ) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      have hgrad0 : _root_.gradient (φ : Euclid3 → ℝ) x = 0 := by
        simp [gradient, h0.fderiv_eq]
      simp only [G, hgrad0, inner_zero_left, zero_mul, norm_zero, le_rfl]
  have hlhs1 : (∫ x : Euclid3, ⟪_root_.gradient (φ : Euclid3 → ℝ) x, bogovskiiOp w D f x⟫_ℝ) =
      ∫ x : Euclid3, ∫ q in S, G x q := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [bogovskiiOp_eq_prod_integral hD hw_smooth.continuous hf_smooth.continuous x,
      ← innerSL_apply_apply (𝕜 := ℝ),
      ← (innerSL ℝ (_root_.gradient (φ : Euclid3 → ℝ) x)).integral_comp_comm
        (integrable_hatBox_integrand hD hw_smooth.continuous hf_smooth.continuous x)]
    refine setIntegral_congr_fun hS_meas fun q _ ↦ ?_
    simp only [innerSL_apply_apply, real_inner_smul_right, G]; ring
  rw [hlhs1, integral_integral_swap hG_int]
  let G₂ : Euclid3 → Euclid3 × ℝ → ℝ := fun y q ↦
    f y * (⟪_root_.gradient (φ : Euclid3 → ℝ) (y + hatBoxMap q.1), hatBoxUnit (q.1 1) (q.1 2)⟫_ℝ *
      w (y + (q.1 0 + q.2) • hatBoxUnit (q.1 1) (q.1 2)) * (q.1 0 + q.2) ^ 2)
  have hshift_x : (∫ q in S, ∫ x : Euclid3, G x q) = ∫ q in S, ∫ y : Euclid3, G₂ y q := by
    refine setIntegral_congr_fun hS_meas fun q _ ↦ ?_
    rw [← MeasureTheory.integral_add_right_eq_self (fun x ↦ G x q) (hatBoxMap q.1)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hvec : y + hatBoxMap q.1 + q.2 • hatBoxUnit (q.1 1) (q.1 2) =
        y + (q.1 0 + q.2) • hatBoxUnit (q.1 1) (q.1 2) := by
      rw [hatBoxMap_eq, add_smul, add_assoc]
    simp only [G, G₂, add_sub_cancel_right, hvec]; ring
  rw [hshift_x]
  have hG₂_cont : Continuous (Function.uncurry G₂) := by
    have hθ : Continuous (fun q : Euclid3 × (Euclid3 × ℝ) ↦ hatBoxUnit (q.2.1 1) (q.2.1 2)) :=
      continuous_hatBoxUnit.comp
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp
          (continuous_fst.comp continuous_snd)).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
            (continuous_fst.comp continuous_snd)))
    have hrsum : Continuous (fun q : Euclid3 × (Euclid3 × ℝ) ↦ q.2.1 0 + q.2.2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_snd)).add (continuous_snd.comp continuous_snd)
    exact (hf_smooth.continuous.comp continuous_fst).mul
      ((((hφ_grad_cont.comp (continuous_fst.add
          (continuous_hatBoxMap.comp (continuous_fst.comp continuous_snd)))).inner hθ).mul
        (hw_smooth.continuous.comp (continuous_fst.add (hrsum.smul hθ)))).mul (hrsum.pow 2))
  have hG₂_int : Integrable (Function.uncurry G₂)
      ((volume : Measure Euclid3).prod ((volume : Measure (Euclid3 × ℝ)).restrict S)) := by
    have hK_comp : IsCompact (tsupport f ×ˢ
        (closedBall (0 : Euclid3) (D + 2 + π) ×ˢ Icc (0 : ℝ) D)) :=
      hf_supp.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hG₂_cont.continuousOn
    have hdom_y : Integrable (fun y : Euclid3 ↦
        (tsupport f).indicator (fun _ ↦ max M 0) y) volume :=
      (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
        (integrableOn_const (C := max M 0) (hs := hf_supp.measure_lt_top.ne))
    refine (hdom_y.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := hS_fin.ne))).mono'
      hG₂_cont.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hS_meas)] with ⟨y, q⟩ hqS
    rw [Function.uncurry_apply_pair, mul_one]
    by_cases hy : y ∈ tsupport f
    · rw [Set.indicator_of_mem hy]
      exact (hM (y, q) ⟨hy, ⟨hatBoxDomain_subset_closedBall hD hqS.1,
        Ioo_subset_Icc_self hqS.2⟩⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy]
      simp [G₂, image_eq_zero_of_notMem_tsupport hy]
  rw [← integral_integral_swap hG₂_int]
  have hinner_y : ∀ y : Euclid3,
      (∫ q in S, G₂ y q) = f y * ((∫ z : Euclid3, w z * (φ : Euclid3 → ℝ) z) -
        (φ : Euclid3 → ℝ) y) := by
    intro y
    by_cases hy : y ∈ ball x₀ R₁
    · let Kq : Euclid3 × ℝ → ℝ := fun q ↦
        ⟪_root_.gradient (φ : Euclid3 → ℝ) (y + hatBoxMap q.1), hatBoxUnit (q.1 1) (q.1 2)⟫_ℝ *
          w (y + (q.1 0 + q.2) • hatBoxUnit (q.1 1) (q.1 2)) * (q.1 0 + q.2) ^ 2
      have hKq_cont : Continuous Kq := by
        have hθ : Continuous (fun q : Euclid3 × ℝ ↦ hatBoxUnit (q.1 1) (q.1 2)) :=
          continuous_hatBoxUnit.comp
            (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_fst).prodMk
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_fst))
        have hrsum : Continuous (fun q : Euclid3 × ℝ ↦ q.1 0 + q.2) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst).add continuous_snd
        exact (((hφ_grad_cont.comp (continuous_const.add
            (continuous_hatBoxMap.comp continuous_fst))).inner hθ).mul
          (hw_smooth.continuous.comp (continuous_const.add (hrsum.smul hθ)))).mul (hrsum.pow 2)
      have hKq_int : Integrable Kq ((volume : Measure (Euclid3 × ℝ)).restrict S) :=
        (hKq_cont.continuousOn.integrableOn_compact
          ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
          (Set.prod_mono (hatBoxDomain_subset_closedBall hD) Ioo_subset_Icc_self)
      rw [show (∫ q in S, G₂ y q) = f y * ∫ q in S, Kq q from integral_const_mul (f y) Kq]
      congr 1
      rw [hprodS, integral_prod _ (by rwa [← hprodS])]
      have hp_int : IntegrableOn (fun p : Euclid3 ↦ ∫ r in Ioo (0 : ℝ) D, Kq (p, r))
          (hatBoxDomain D) volume := (by rwa [← hprodS] : Integrable Kq _).integral_prod_left
      rw [hatBoxDomain_eq, integral_euclid3_box measurableSet_Ioo measurableSet_Ioo
        measurableSet_Ioo (by rwa [← hatBoxDomain_eq])]
      let M3 : ℝ × (ℝ × ℝ) → ℝ := fun t ↦
        ∫ r in Ioo (0 : ℝ) D, Kq (WithLp.toLp 2 ![t.1, t.2.1, t.2.2], r)
      have hM3_cont : Continuous M3 := by
        have hK4_cont : Continuous (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦
            Kq (WithLp.toLp 2 ![q.1.1, q.1.2.1, q.1.2.2], q.2)) := by
          refine hKq_cont.comp (Continuous.prodMk ?_ continuous_snd)
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
          fin_cases k
          · exact continuous_fst.comp continuous_fst
          · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
          · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
        rw [continuous_iff_continuousAt]
        intro t₀
        have hcb : IsCompact (closedBall t₀ 1 ×ˢ Icc (0 : ℝ) D) :=
          (isCompact_closedBall t₀ 1).prod isCompact_Icc
        obtain ⟨M, hM⟩ := hcb.exists_bound_of_continuousOn hK4_cont.continuousOn
        refine MeasureTheory.continuousAt_of_dominated
          (bound := fun _ ↦ max M 0)
          (Eventually.of_forall fun t ↦
            (hK4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.mem_of_superset (closedBall_mem_nhds t₀ zero_lt_one) fun t ht ↦
            (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
              (hM (t, r) ⟨ht, Ioo_subset_Icc_self hr⟩).trans (le_max_left _ _))
          (integrableOn_const (C := max M 0) (hs := (measure_Ioo_lt_top (μ := volume)).ne))
          (Eventually.of_forall fun r ↦
            (hK4_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
      change (∫ ρ in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π, M3 (ρ, (z, α))) = _
      rw [swap_first_of_three_Ioo hM3_cont]
      let N3 : ℝ × (ℝ × ℝ) → ℝ := fun t ↦
        t.1 ^ 2 * (w (y + t.1 • hatBoxUnit t.2.1 t.2.2) *
          ((φ : Euclid3 → ℝ) (y + t.1 • hatBoxUnit t.2.1 t.2.2) - (φ : Euclid3 → ℝ) y))
      have hrad_eq : (∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π, ∫ ρ in Ioo (0 : ℝ) D,
            M3 (ρ, (z, α))) =
          ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π, ∫ R in Ioo (0 : ℝ) D, N3 (R, (z, α)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
        have hrew := bogovskii_inner_radial_identity hR₁ hy
          (norm_hatBoxUnit ⟨hz.1.le, hz.2.le⟩ α) hw_smooth.continuous hw_sub φ.contDiff
        refine (setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_).trans hrew
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        simp only [Kq, hatBoxMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hrad_eq]
      have hN3_cont : Continuous N3 := by
        have hpos : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
            y + p.1 • hatBoxUnit p.2.1 p.2.2) :=
          continuous_const.add
            (continuous_fst.smul (continuous_hatBoxUnit.comp continuous_snd))
        exact (continuous_fst.pow 2).mul
          ((hw_smooth.continuous.comp hpos).mul
            ((φ.contDiff.continuous.comp hpos).sub continuous_const))
      rw [← swap_first_of_three_Ioo hN3_cont]
      let g_ball : Euclid3 → ℝ := fun h ↦
        w (y + h) * ((φ : Euclid3 → ℝ) (y + h) - (φ : Euclid3 → ℝ) y)
      have hg_int_ball : IntegrableOn g_ball (ball (0 : Euclid3) D) volume :=
        (((hw_smooth.continuous.comp (continuous_const.add continuous_id)).mul
          ((φ.contDiff.continuous.comp (continuous_const.add continuous_id)).sub
            continuous_const)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 D)).mono_set ball_subset_closedBall
      have hpack : (∫ R in Ioo (0 : ℝ) D, ∫ z in Ioo (-1 : ℝ) 1, ∫ α in Ioo (-π) π,
            N3 (R, (z, α))) =
          ∫ p in hatBoxDomain D, (p 0 ^ 2) • g_ball (hatBoxMap p) := by
        have hint_hat := integrableOn_ball_iff_hatBox.mp hg_int_ball
        rw [hatBoxDomain_eq, integral_euclid3_box measurableSet_Ioo measurableSet_Ioo
          measurableSet_Ioo (by rwa [← hatBoxDomain_eq])]
        refine setIntegral_congr_fun measurableSet_Ioo fun R _ ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
        refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
        simp [N3, g_ball, hatBoxMap_eq]
      rw [hpack, ← integral_ball_eq_hatBox hg_int_ball]
      have hball_eq_univ : (∫ h in ball (0 : Euclid3) D, g_ball h) = ∫ h : Euclid3, g_ball h := by
        rw [← integral_indicator measurableSet_ball]
        congr 1; ext h
        by_cases hh : h ∈ ball (0 : Euclid3) D
        · rw [Set.indicator_of_mem hh]
        · rw [Set.indicator_of_notMem hh]
          have hw0 : w (y + h) = 0 := by
            by_contra hne
            have hmem := hw_sub (subset_tsupport w hne)
            rw [mem_ball, dist_eq_norm] at hy hmem
            rw [mem_ball_zero_iff, not_lt] at hh
            have htri : ‖h‖ ≤ ‖y + h - x₀‖ + ‖y - x₀‖ :=
              calc ‖h‖ = ‖(y + h - x₀) - (y - x₀)‖ := by congr 1; abel
                _ ≤ ‖y + h - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
            linarith
          simp [g_ball, hw0]
      rw [hball_eq_univ]
      have hint1 : Integrable (fun h : Euclid3 ↦ w (y + h) * (φ : Euclid3 → ℝ) (y + h)) volume :=
        ((hw_smooth.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          hw_supp.mul_right).comp_add_left y
      have hint2 : Integrable (fun h : Euclid3 ↦ w (y + h) * (φ : Euclid3 → ℝ) y) volume :=
        ((hw_smooth.continuous.integrable_of_hasCompactSupport hw_supp).comp_add_left y).mul_const _
      have hsplit : (∫ h : Euclid3, g_ball h) =
          (∫ h : Euclid3, w (y + h) * (φ : Euclid3 → ℝ) (y + h)) -
            (∫ h : Euclid3, w (y + h) * (φ : Euclid3 → ℝ) y) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun h ↦ by simp only [g_ball]; ring)
      rw [hsplit, MeasureTheory.integral_add_left_eq_self (fun z ↦ w z * (φ : Euclid3 → ℝ) z) y,
        integral_mul_const, MeasureTheory.integral_add_left_eq_self w y, hw_int, one_mul]
    · have hf0 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf_sub h))
      simp [G₂, hf0]
  simp_rw [hinner_y]
  have hint_f : Integrable f volume := hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp
  have hint_fφ : Integrable (fun y : Euclid3 ↦ f y * (φ : Euclid3 → ℝ) y) volume :=
    (hf_smooth.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
      hf_supp.mul_right
  have hint_φf : Integrable (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x * f x) volume :=
    (φ.contDiff.continuous.mul hf_smooth.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have hint_φw :
      Integrable (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x * ((∫ y, f y) * w x)) volume := by
    have h1 : Integrable (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x * w x) volume :=
      (φ.contDiff.continuous.mul hw_smooth.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_right
    simpa only [mul_left_comm] using h1.const_mul (∫ y, f y)
  have h1 : (∫ y : Euclid3, f y * ((∫ z : Euclid3, w z * (φ : Euclid3 → ℝ) z) -
        (φ : Euclid3 → ℝ) y)) =
      (∫ y : Euclid3, f y) * (∫ z : Euclid3, w z * (φ : Euclid3 → ℝ) z) -
        ∫ y : Euclid3, f y * (φ : Euclid3 → ℝ) y := by
    have hrew : (fun y : Euclid3 ↦ f y * ((∫ z : Euclid3, w z * (φ : Euclid3 → ℝ) z) -
          (φ : Euclid3 → ℝ) y)) =
        (fun y : Euclid3 ↦ f y * (∫ z : Euclid3, w z * (φ : Euclid3 → ℝ) z) -
          f y * (φ : Euclid3 → ℝ) y) := funext fun y ↦ by ring
    rw [hrew, integral_sub (hint_f.mul_const _) hint_fφ, integral_mul_const]
  have h2 : (∫ x : Euclid3, (φ : Euclid3 → ℝ) x * (f x - (∫ y, f y) * w x)) =
      (∫ x : Euclid3, (φ : Euclid3 → ℝ) x * f x) -
        (∫ y : Euclid3, f y) * (∫ x : Euclid3, (φ : Euclid3 → ℝ) x * w x) := by
    have hrew : (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x * (f x - (∫ y, f y) * w x)) =
        (fun x : Euclid3 ↦ (φ : Euclid3 → ℝ) x * f x -
          (φ : Euclid3 → ℝ) x * ((∫ y, f y) * w x)) := funext fun x ↦ by ring
    rw [hrew, integral_sub hint_φf hint_φw]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [h1, h2,
    show (∫ z : Euclid3, w z * (φ : Euclid3 → ℝ) z) = ∫ x : Euclid3, (φ : Euclid3 → ℝ) x * w x from
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _),
    show (∫ y : Euclid3, f y * (φ : Euclid3 → ℝ) y) = ∫ x : Euclid3, (φ : Euclid3 → ℝ) x * f x from
      integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)]
  ring

/-- **Exact pointwise divergence identity** for `bogovskiiOp w D f`:
when `tsupport w ⊆ ball x₀ R₁`, `∫ w = 1`, `tsupport f ⊆ ball x₀ R₁`, and `D = 2 * R₁`,
$$\sum_{j=0}^2 \partial_j (B_{w, D} f)_j(x) = f(x) - \Bigl(\int f\Bigr)w(x)$$
for every $x \in \mathbb{R}^3$. -/
theorem div_bogovskiiOp_eq {x₀ : Euclid3} {R₁ : ℝ} (hR₁ : 0 < R₁)
    {w f : Euclid3 → ℝ}
    (hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w) (hw_supp : HasCompactSupport w)
    (hw_sub : tsupport w ⊆ ball x₀ R₁) (hw_int : ∫ z, w z = 1)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ ball x₀ R₁) (x : Euclid3) :
    let D := 2 * R₁
    ∑ j : Fin 3,
        fderiv ℝ (fun y ↦ bogovskiiOp w D f y j) x (EuclideanSpace.single j (1 : ℝ)) =
      f x - (∫ y, f y) * w x := by
  intro D
  have hD : 0 < D := by positivity
  have hB_smooth : ContDiff ℝ (⊤ : ℕ∞) (bogovskiiOp w D f) :=
    contDiff_bogovskiiOp hD hw_smooth hf_smooth
  have hweak : HasWeakFDerivOn (volume : Measure Euclid3) (⊤ : Opens Euclid3)
      (bogovskiiOp w D f) (fderiv ℝ (bogovskiiOp w D f)) :=
    hasWeakFDerivOn_of_differentiableOn
      ((hB_smooth.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      fun y _ ↦ hB_smooth.differentiable (by simp) y
  let trB : Euclid3 → ℝ := fun y ↦ LinearMap.trace ℝ Euclid3 (fderiv ℝ (bogovskiiOp w D f) y)
  have hbasis : ∀ j : Fin 3,
      EuclideanSpace.basisFun (Fin 3) ℝ j = EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
    ext k; simp [EuclideanSpace.basisFun_apply]
  have htr_eq : ∀ y : Euclid3, trB y =
      ∑ j : Fin 3,
        fderiv ℝ (fun z ↦ bogovskiiOp w D f z j) y (EuclideanSpace.single j (1 : ℝ)) := by
    intro y
    rw [show trB y = LinearMap.trace ℝ Euclid3 (fderiv ℝ (bogovskiiOp w D f) y) from rfl,
      LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbasis j, ContinuousLinearMap.coe_coe, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    have hproj := ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp y
      (hB_smooth.differentiable (by simp) y).hasFDerivAt).fderiv
    have heval := congrArg (fun L : Euclid3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ))) hproj
    simpa [Function.comp_def] using heval.symm
  have htr_cont : Continuous trB := by
    have hterm : ∀ j : Fin 3, Continuous (fun y : Euclid3 ↦
        ⟪EuclideanSpace.single j (1 : ℝ),
          fderiv ℝ (bogovskiiOp w D f) y (EuclideanSpace.single j (1 : ℝ))⟫_ℝ) := fun j ↦
      continuous_const.inner ((ContinuousLinearMap.apply ℝ Euclid3 _).continuous.comp
        (hB_smooth.continuous_fderiv (by simp)))
    have : trB = fun y ↦
        ⟪EuclideanSpace.single 0 (1 : ℝ),
          fderiv ℝ (bogovskiiOp w D f) y (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ +
        ⟪EuclideanSpace.single 1 (1 : ℝ),
          fderiv ℝ (bogovskiiOp w D f) y (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ +
        ⟪EuclideanSpace.single 2 (1 : ℝ),
          fderiv ℝ (bogovskiiOp w D f) y (EuclideanSpace.single 2 (1 : ℝ))⟫_ℝ := by
      ext y
      rw [show trB y = LinearMap.trace ℝ Euclid3 (fderiv ℝ (bogovskiiOp w D f) y) from rfl,
        LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three]
      simp [hbasis]
    rw [this]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  let err : Euclid3 → ℝ := fun y ↦ trB y - (f y - (∫ z, f z) * w y)
  have herr_cont : Continuous err :=
    htr_cont.sub (hf_smooth.continuous.sub (continuous_const.mul hw_smooth.continuous))
  have hae : err =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    have h1 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (μ := (volume : Measure Euclid3))
      (herr_cont.locallyIntegrable.locallyIntegrableOn univ) fun φ hφ_sm hφ_comp _ ↦ ?_
    · exact h1.mono fun y hy ↦ hy (Set.mem_univ y)
    · let ψ : 𝓓((⊤ : Opens Euclid3), ℝ) := ⟨φ, hφ_sm, hφ_comp, by simp⟩
      have hibp := hweak.integral_inner_gradient_eq_neg_integral_smul_trace ψ
      have hbog := bogovskii_weak_divergence hR₁ hw_smooth hw_supp hw_sub hw_int
        hf_smooth hf_supp hf_sub ψ
      have heq_int : ∫ y, φ y * trB y = ∫ y, φ y * (f y - (∫ z, f z) * w y) := by
        have h1' : -∫ y, φ y * trB y = -∫ y, φ y * (f y - (∫ z, f z) * w y) :=
          hibp.symm.trans hbog
        linarith
      have hint1 : Integrable (fun y ↦ φ y * trB y) volume :=
        (hφ_sm.continuous.mul htr_cont).integrable_of_hasCompactSupport hφ_comp.mul_right
      have hint2 : Integrable (fun y ↦ φ y * (f y - (∫ z, f z) * w y)) volume :=
        (hφ_sm.continuous.mul (hf_smooth.continuous.sub
          (continuous_const.mul hw_smooth.continuous))).integrable_of_hasCompactSupport
          hφ_comp.mul_right
      calc ∫ y, φ y • err y
          = ∫ y, (φ y * trB y - φ y * (f y - (∫ z, f z) * w y)) :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [err, smul_eq_mul]; ring)
        _ = (∫ y, φ y * trB y) - ∫ y, φ y * (f y - (∫ z, f z) * w y) := integral_sub hint1 hint2
        _ = 0 := sub_eq_zero.mpr heq_int
  have hzero : err x = 0 :=
    congrFun ((herr_cont.ae_eq_iff_eq (μ := volume) continuous_const).mp hae) x
  rw [← htr_eq x]
  linarith [show trB x - (f x - (∫ y, f y) * w x) = 0 from hzero]

end ExactDivergence

end TauCeti.PDE
