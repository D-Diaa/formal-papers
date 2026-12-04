module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Convection
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatModulus
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.HeatTest
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.Pressure

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Localized Heat Forcing Bounds and Duhamel Pairing

Defines the localized inhomogeneous heat forcing $F$ associated to
$w(x, s) = \eta(s) \chi(x) u(x, s)$ for any locally suitable weak solution $(u, \pi)$ on
$B_{2a} \times (t_1, 0)$ ($t_1 \le -4a^2$), proves the heat-semigroup pairing identity on
$L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$, and establishes the uniform quantitative
$L^{3/2}_t L^{9/8}_x$ bound on $F$.

## Main declarations
* `IncompressibleNavierStokes.sliceToLp`
* `IncompressibleNavierStokes.cutoffForcing`
* `IncompressibleNavierStokes.testPairingLp_heatDuhamelLp_eq`
* `IncompressibleNavierStokes.exists_forcing_bound_const`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient Laplacian RealInnerProductSpace Topology

/-! ### Elementary `rpow` and $L^{9/8}$ helpers -/

private lemma rpow_three_div_four_le {y : ℝ} (hy : 0 ≤ y) :
    y ^ (3 / 4 : ℝ) ≤ 1 + y := by
  by_cases h1 : y ≤ 1
  · have := Real.rpow_le_one hy h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  · push Not at h1
    have h := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    linarith

private lemma add_four_rpow_le {a₁ a₂ a₃ a₄ p : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) (hp : 0 ≤ p) :
    (a₁ + a₂ + a₃ + a₄) ^ p ≤ 4 ^ p * (a₁ ^ p + a₂ ^ p + a₃ ^ p + a₄ ^ p) := by
  let m := max (max a₁ a₂) (max a₃ a₄)
  have hm1 : a₁ ≤ m := (le_max_left a₁ a₂).trans (le_max_left _ _)
  have hm2 : a₂ ≤ m := (le_max_right a₁ a₂).trans (le_max_left _ _)
  have hm3 : a₃ ≤ m := (le_max_left a₃ a₄).trans (le_max_right _ _)
  have hm4 : a₄ ≤ m := (le_max_right a₃ a₄).trans (le_max_right _ _)
  have hm_nn : 0 ≤ m := h1.trans hm1
  have hsum : a₁ + a₂ + a₃ + a₄ ≤ 4 * m := by linarith
  have hmp : m ^ p ≤ a₁ ^ p + a₂ ^ p + a₃ ^ p + a₄ ^ p := by
    have hnn1 : 0 ≤ a₁ ^ p := Real.rpow_nonneg h1 p
    have hnn2 : 0 ≤ a₂ ^ p := Real.rpow_nonneg h2 p
    have hnn3 : 0 ≤ a₃ ^ p := Real.rpow_nonneg h3 p
    have hnn4 : 0 ≤ a₄ ^ p := Real.rpow_nonneg h4 p
    rcases le_total (max a₁ a₂) (max a₃ a₄) with h | h
    · rw [show m = max a₃ a₄ from max_eq_right h]
      rcases le_total a₃ a₄ with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
    · rw [show m = max a₁ a₂ from max_eq_left h]
      rcases le_total a₁ a₂ with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']; linarith
  calc (a₁ + a₂ + a₃ + a₄) ^ p
      ≤ (4 * m) ^ p := Real.rpow_le_rpow (by linarith) hsum hp
    _ = 4 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 4 ^ p * (a₁ ^ p + a₂ ^ p + a₃ ^ p + a₄ ^ p) :=
        mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by norm_num) p)

private lemma add_two_rpow_le {a₁ a₂ p : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂)
    (hp : 0 ≤ p) :
    (a₁ + a₂) ^ p ≤ 2 ^ p * (a₁ ^ p + a₂ ^ p) := by
  let m := max a₁ a₂
  have hm_nn : 0 ≤ m := h1.trans (le_max_left _ _)
  have hmp : m ^ p ≤ a₁ ^ p + a₂ ^ p := by
    have hnn1 : 0 ≤ a₁ ^ p := Real.rpow_nonneg h1 p
    have hnn2 : 0 ≤ a₂ ^ p := Real.rpow_nonneg h2 p
    rcases le_total a₁ a₂ with h | h
    · rw [show m = a₂ from max_eq_right h]; linarith
    · rw [show m = a₁ from max_eq_left h]; linarith
  calc (a₁ + a₂) ^ p
      ≤ (2 * m) ^ p := Real.rpow_le_rpow (by linarith)
        (by linarith [le_max_left a₁ a₂, le_max_right a₁ a₂]) hp
    _ = 2 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm_nn
    _ ≤ 2 ^ p * (a₁ ^ p + a₂ ^ p) :=
        mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by norm_num) p)

lemma norm_p98_rpow_eq (g : Lp Vec3 p98 (volume : Measure Vec3)) :
    ‖g‖ ^ (9 / 8 : ℝ) = ∫ x, ‖(g : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) := by
  have hnorm : ‖g‖ = (∫ x, ‖(g : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) ^ (8 / 9 : ℝ) := by
    rw [Lp.norm_def, toReal_eLpNorm]
    have h := lpNorm_eq_integral_norm_rpow_toReal (μ := (volume : Measure Vec3))
      p98_ne_zero p98_ne_top (Lp.aestronglyMeasurable g)
    rw [p98_toReal] at h
    norm_num at h
    exact h
  have hnn : 0 ≤ ∫ x, ‖(g : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hnorm, ← Real.rpow_mul hnn]
  norm_num

lemma norm_p98_rpow_three_div_two_eq (g : Lp Vec3 p98 (volume : Measure Vec3)) :
    ‖g‖ ^ (3 / 2 : ℝ) =
      (∫ x, ‖(g : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
  rw [← norm_p98_rpow_eq g, ← Real.rpow_mul (norm_nonneg g)]
  norm_num

lemma memLp_p98_iff_integrable {μ : Measure Vec3} {f : Vec3 → Vec3}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f p98 μ ↔ Integrable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) μ := by
  have h := integrable_norm_rpow_iff hf p98_ne_zero p98_ne_top
  rw [p98_toReal] at h
  exact h.symm

lemma integrable_of_memLp_p98_ball {B : Set Vec3} (hB : volume B ≠ ⊤)
    {f : Vec3 → Vec3} (hf : MemLp f p98 (volume.restrict B)) :
    IntegrableOn f B volume := by
  have _ : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hB⟩
  exact hf.integrable one_le_p98

lemma ae_aestronglyMeasurable_slice {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x ↦ f (x, t)) μ := by
  obtain ⟨g, hgm, hgae⟩ := hf.prod_swap
  refine (Measure.ae_ae_of_ae_prod hgae).mono fun t ht ↦ ?_
  exact ⟨fun x ↦ g (t, x), hgm.comp_measurable measurable_prodMk_left, ht⟩

lemma aestronglyMeasurable_of_eq_zero_compl {B : Set Vec3} (hB : MeasurableSet B)
    {f : Vec3 → Vec3} (hf : AEStronglyMeasurable f (volume.restrict B))
    (hzero : ∀ x ∉ B, f x = 0) : AEStronglyMeasurable f volume := by
  have heq : f = B.indicator f := funext fun x ↦ by
    by_cases hx : x ∈ B
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [heq]
  exact (aestronglyMeasurable_indicator_iff hB).mpr hf

private lemma aestronglyMeasurable_prod_of_eq_zero_compl {B : Set Vec3} {I : Set ℝ}
    (hB : MeasurableSet B) {f : Spacetime3 → Vec3}
    (hf : AEStronglyMeasurable f (volume.restrict (B ×ˢ I)))
    (hzero : ∀ z : Spacetime3, z.1 ∉ B → f z = 0) :
    AEStronglyMeasurable f ((volume : Measure Vec3).prod (volume.restrict I)) := by
  have hprod : (volume : Measure Spacetime3).restrict (B ×ˢ I) =
      ((volume : Measure Vec3).prod (volume.restrict I)).restrict (B ×ˢ univ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_univ]
  have hfb : AEStronglyMeasurable f
      (((volume : Measure Vec3).prod (volume.restrict I)).restrict (B ×ˢ univ)) := by
    rwa [← hprod]
  have heq : f = (B ×ˢ univ).indicator f := funext fun z ↦ by
    by_cases hz : z.1 ∈ B
    · simp [hz]
    · simp [hz, hzero z hz]
  rw [heq]
  exact (aestronglyMeasurable_indicator_iff (hB.prod MeasurableSet.univ)).mpr hfb

lemma memLp_p98_of_eq_zero_compl {B : Set Vec3} (hB : MeasurableSet B)
    (hB_fin : volume B ≠ ⊤) {f : Vec3 → Vec3}
    (hf_m : AEStronglyMeasurable f (volume.restrict B))
    (hf_int : IntegrableOn (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) B volume)
    (hzero : ∀ x ∉ B, f x = 0) :
    MemLp f p98 volume ∧ Integrable f volume ∧
      ∫ x, ‖f x‖ ^ (9 / 8 : ℝ) = ∫ x in B, ‖f x‖ ^ (9 / 8 : ℝ) := by
  have hm : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_eq_zero_compl hB hf_m hzero
  have hint_all : Integrable (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) volume := by
    have heq : (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) =
        B.indicator (fun x ↦ ‖f x‖ ^ (9 / 8 : ℝ)) :=
      funext fun x ↦ by
        by_cases hx : x ∈ B
        · simp [hx]
        · simp [hx, hzero x hx, Real.zero_rpow (by norm_num : (9 / 8 : ℝ) ≠ 0)]
    rw [heq]
    exact hf_int.integrable_indicator hB
  have hmem : MemLp f p98 volume := (memLp_p98_iff_integrable hm).mpr hint_all
  have hint_B : IntegrableOn f B volume :=
    integrable_of_memLp_p98_ball hB_fin (hmem.restrict B)
  have hint_f : Integrable f volume := by
    have heq : f = B.indicator f := funext fun x ↦ by
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx, hzero x hx]
    rw [heq]
    exact hint_B.integrable_indicator hB
  have heq_int : ∫ x, ‖f x‖ ^ (9 / 8 : ℝ) = ∫ x in B, ‖f x‖ ^ (9 / 8 : ℝ) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hzero x hx, Real.zero_rpow (by norm_num : (9 / 8 : ℝ) ≠ 0)]).symm
  exact ⟨hmem, hint_f, heq_int⟩

lemma l98_rpow_le_l2_ball {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {g : Vec3 → ℝ} (hg_m : AEStronglyMeasurable g (volume.restrict B))
    (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn (fun x ↦ g x ^ 2) B volume) :
    IntegrableOn (fun x ↦ g x ^ (9 / 8 : ℝ)) B volume ∧
      (∫ x in B, g x ^ (9 / 8 : ℝ)) ≤
        (volume.real B) ^ (7 / 16 : ℝ) * (∫ x in B, g x ^ 2) ^ (9 / 16 : ℝ) ∧
      (∫ x in B, g x ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        (volume.real B) ^ (7 / 12 : ℝ) * (∫ x in B, g x ^ 2) ^ (3 / 4 : ℝ) := by
  let μ := (volume : Measure Vec3).restrict B
  have hfin : IsFiniteMeasure μ :=
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hB_fin⟩
  have hq_m : AEStronglyMeasurable (fun x ↦ g x ^ (9 / 8 : ℝ)) μ :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable hg_m
  have hq_mem : MemLp (fun x ↦ g x ^ (9 / 8 : ℝ)) (ENNReal.ofReal (16 / 9)) μ := by
    refine (integrable_norm_rpow_iff hq_m (by simp) ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 16 / 9)]
    refine hg_int.integrable.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg_nn x) _), ← Real.rpow_mul (hg_nn x)]
    norm_num
  have h1_mem : MemLp (fun _ : Vec3 ↦ (1 : ℝ)) (ENNReal.ofReal (16 / 7)) μ := memLp_const 1
  have hpq : Real.HolderConjugate (16 / 7 : ℝ) (16 / 9 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) _) h1_mem hq_mem
  have h1_int : ∫ _ in B, (1 : ℝ) ^ (16 / 7 : ℝ) = volume.real B := by
    simp [measureReal_def]
  have h2_int : ∫ x in B, (g x ^ (9 / 8 : ℝ)) ^ (16 / 9 : ℝ) = ∫ x in B, g x ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (hg_nn x)]; norm_num
  simp only [one_mul] at hhold
  change (∫ x in B, g x ^ (9 / 8 : ℝ)) ≤
      (∫ _ in B, (1 : ℝ) ^ (16 / 7 : ℝ)) ^ (1 / (16 / 7 : ℝ)) *
        (∫ x in B, (g x ^ (9 / 8 : ℝ)) ^ (16 / 9 : ℝ)) ^ (1 / (16 / 9 : ℝ)) at hhold
  rw [h1_int, h2_int, show (1 : ℝ) / (16 / 7 : ℝ) = 7 / 16 by norm_num,
    show (1 : ℝ) / (16 / 9 : ℝ) = 9 / 16 by norm_num] at hhold
  have h_one_le : (1 : ENNReal) ≤ ENNReal.ofReal (16 / 9) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hint_g : IntegrableOn (fun x ↦ g x ^ (9 / 8 : ℝ)) B volume := hq_mem.integrable h_one_le
  have hnn_int : 0 ≤ ∫ x in B, g x ^ (9 / 8 : ℝ) :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn x) _
  have hnn_sq : 0 ≤ ∫ x in B, g x ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  have h43 : (∫ x in B, g x ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
      (volume.real B) ^ (7 / 12 : ℝ) * (∫ x in B, g x ^ 2) ^ (3 / 4 : ℝ) := by
    calc (∫ x in B, g x ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
        ≤ ((volume.real B) ^ (7 / 16 : ℝ) *
            (∫ x in B, g x ^ 2) ^ (9 / 16 : ℝ)) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow hnn_int hhold (by norm_num)
      _ = ((volume.real B) ^ (7 / 16 : ℝ)) ^ (4 / 3 : ℝ) *
            ((∫ x in B, g x ^ 2) ^ (9 / 16 : ℝ)) ^ (4 / 3 : ℝ) :=
          Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _)
            (Real.rpow_nonneg hnn_sq _)
      _ = (volume.real B) ^ (7 / 12 : ℝ) * (∫ x in B, g x ^ 2) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_mul measureReal_nonneg, ← Real.rpow_mul hnn_sq]; norm_num
  exact ⟨hint_g, hhold, h43⟩

/-- Classical $L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$ slice selector, returning `0` on non-`MemLp`
time slices. -/
def sliceToLp (f : Spacetime3 → Vec3) (s : ℝ) : Lp Vec3 p98 (volume : Measure Vec3) :=
  @dite _ (MemLp (fun x ↦ f (x, s)) p98 volume) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun x ↦ f (x, s))) (fun _ ↦ 0)

lemma sliceToLp_of_memLp {f : Spacetime3 → Vec3} {s : ℝ}
    (h : MemLp (fun x ↦ f (x, s)) p98 volume) :
    sliceToLp f s = h.toLp (fun x ↦ f (x, s)) := by
  simp [sliceToLp, h]

lemma sliceToLp_ae_eq {f : Spacetime3 → Vec3} {s : ℝ}
    (h : MemLp (fun x ↦ f (x, s)) p98 volume) :
    (sliceToLp f s : Vec3 → Vec3) =ᵐ[volume] fun x ↦ f (x, s) := by
  rw [sliceToLp_of_memLp h]; exact h.coeFn_toLp

/-! ### Localized heat forcing and quantitative $L^{3/2}_t L^{9/8}_x$ bound -/

/-- The localized inhomogeneous heat forcing
$F = (\eta' \chi) u - 2 \eta (G \nabla\chi) - (\eta \Delta\chi) u - (\eta\chi) (u\cdot\nabla)u
- (\eta\chi) P$ corresponding to $\partial_t (\eta\chi u) - \Delta (\eta\chi u) = F$. -/
def cutoffForcing (a : ℝ) (ha : 0 < a) (u : Spacetime3 → Vec3)
    (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3) (z : Spacetime3) : Vec3 :=
  (deriv (timeCutoffBump a ha) z.2 * spatialCutoffBump a ha z.1) • u z -
    (2 * timeCutoffBump a ha z.2) •
      velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) -
    (timeCutoffBump a ha z.2 * Δ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) • u z -
    (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • convectiveForce u G z -
    (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • P z

lemma cutoffForcing_def (a : ℝ) (ha : 0 < a) (u : Spacetime3 → Vec3)
    (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3) (z : Spacetime3) :
    cutoffForcing a ha u G P z =
      (deriv (timeCutoffBump a ha) z.2 * spatialCutoffBump a ha z.1) • u z -
        (2 * timeCutoffBump a ha z.2) •
          velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) -
        (timeCutoffBump a ha z.2 * Δ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) • u z -
        (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • convectiveForce u G z -
        (timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • P z := rfl

lemma cutoffForcing_eq_zero_of_notMem_ball {a : ℝ} (ha : 0 < a)
    (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3)
    {z : Spacetime3} (hz : z.1 ∉ unitBall (3 * a / 2)) :
    cutoffForcing a ha u G P z = 0 := by
  have hχ0 : spatialCutoffBump a ha z.1 = 0 := spatialCutoffBump_eq_zero_of_notMem ha hz
  have hnot : z.1 ∉ tsupport (spatialCutoffBump a ha : Vec3 → ℝ) :=
    fun hm ↦ hz (tsupport_spatialCutoffBump_subset ha hm)
  have hgrad0 : ∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1 = 0 :=
    TauCeti.gradient_of_notMem_tsupport hnot
  have hΔ0 : Δ (spatialCutoffBump a ha : Vec3 → ℝ) z.1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_laplacian_subset _ hm)
  have hvel0 : velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) = 0 := by
    rw [hgrad0]; ext i; simp [velGradMul_apply]
  simp [cutoffForcing, hχ0, hΔ0, hvel0]

lemma aestronglyMeasurable_cutoffForcing {a : ℝ} (ha : 0 < a) {I : Set ℝ}
    (_hI : MeasurableSet I) {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3}
    {P : Spacetime3 → Vec3}
    (hu : AEStronglyMeasurable u (volume.restrict (unitBall (3 * a / 2) ×ˢ I)))
    (hG : AEStronglyMeasurable G (volume.restrict (unitBall (3 * a / 2) ×ˢ I)))
    (hP : AEStronglyMeasurable P (volume.restrict (unitBall (3 * a / 2) ×ˢ I))) :
    AEStronglyMeasurable (cutoffForcing a ha u G P)
      ((volume : Measure Vec3).prod (volume.restrict I)) := by
  let μ := (volume : Measure Spacetime3).restrict (unitBall (3 * a / 2) ×ˢ I)
  have hη_cd : ContDiff ℝ ∞ (timeCutoffBump a ha : ℝ → ℝ) :=
    (timeCutoffBump a ha).contDiff
  have hη_c : Continuous (fun z : Spacetime3 ↦ timeCutoffBump a ha z.2) :=
    (timeCutoffBump a ha).continuous.comp continuous_snd
  have hη'_c : Continuous (fun z : Spacetime3 ↦ deriv (timeCutoffBump a ha) z.2) :=
    (hη_cd.continuous_deriv (by simp)).comp continuous_snd
  have hχ_c : Continuous (fun z : Spacetime3 ↦ spatialCutoffBump a ha z.1) :=
    (spatialCutoffBump a ha).continuous.comp continuous_fst
  have hχ_cd : ContDiff ℝ ∞ (spatialCutoffBump a ha : Vec3 → ℝ) :=
    (spatialCutoffBump a ha).contDiff
  have hgχ_c : Continuous
      (fun z : Spacetime3 ↦ ∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) := by
    have hgrad_c : Continuous (∇ (spatialCutoffBump a ha : Vec3 → ℝ)) := by
      have : ∇ (spatialCutoffBump a ha : Vec3 → ℝ) =
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
            (fun x j ↦ ∇ (spatialCutoffBump a ha : Vec3 → ℝ) x j) := by
        ext x j; rfl
      rw [this]
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun j ↦ (contDiff_gradient_coord hχ_cd j).continuous)
    exact hgrad_c.comp continuous_fst
  have hΔχ_c : Continuous
      (fun z : Spacetime3 ↦ Δ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) :=
    ((hχ_cd.of_le (by simp)).continuous_laplacian).comp continuous_fst
  have hvel_m : AEStronglyMeasurable
      (fun z ↦ velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1)) μ := by
    have hcoord (i : Fin 3) : AEStronglyMeasurable
        (fun z ↦ ∑ j : Fin 3, G z i j * ∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1 j) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (continuous_apply j |>.comp (continuous_apply i) |>.comp_aestronglyMeasurable hG).mul
          ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp hgχ_c).aestronglyMeasurable
    have heq : (fun z ↦ velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1)) =
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
          (fun z i ↦
            ∑ j : Fin 3, G z i j * ∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1 j) := by
      ext z i; rfl
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
      |>.comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.mpr
          (aemeasurable_pi_iff.mpr fun i ↦ (hcoord i).aemeasurable))
  have hb_m : AEStronglyMeasurable (convectiveForce u G) μ :=
    aestronglyMeasurable_convectiveForce hu hG
  have hm_sub : AEStronglyMeasurable (cutoffForcing a ha u G P) μ :=
    (((((hη'_c.mul hχ_c).aestronglyMeasurable.smul hu).sub
      (((continuous_const.mul hη_c).aestronglyMeasurable).smul hvel_m)).sub
      ((hη_c.mul hΔχ_c).aestronglyMeasurable.smul hu)).sub
      ((hη_c.mul hχ_c).aestronglyMeasurable.smul hb_m)).sub
      ((hη_c.mul hχ_c).aestronglyMeasurable.smul hP)
  exact aestronglyMeasurable_prod_of_eq_zero_compl isOpen_ball.measurableSet hm_sub
    fun z hz ↦ cutoffForcing_eq_zero_of_notMem_ball ha u G P hz

lemma exists_cutoffForcing_pointwise_bounds {a : ℝ} (ha : 0 < a) :
    ∃ K_u K_G : ℝ, 0 ≤ K_u ∧ 0 ≤ K_G ∧
      ∀ (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3)
        (z : Spacetime3),
        ‖cutoffForcing a ha u G P z‖ ≤
          K_u * ‖u z‖ + K_G * Real.sqrt (velGradNormSq (G z)) +
            ‖convectiveForce u G z‖ + ‖P z‖ := by
  have hη_cd : ContDiff ℝ ∞ (timeCutoffBump a ha : ℝ → ℝ) :=
    (timeCutoffBump a ha).contDiff
  have hη'_c : Continuous (deriv (timeCutoffBump a ha)) :=
    hη_cd.continuous_deriv (by simp)
  have hη'_cs : HasCompactSupport (deriv (timeCutoffBump a ha)) :=
    (timeCutoffBump a ha).hasCompactSupport.deriv
  obtain ⟨Cη', hCη'⟩ := hη'_c.bounded_above_of_compact_support hη'_cs
  have hχ_cd : ContDiff ℝ ∞ (spatialCutoffBump a ha : Vec3 → ℝ) :=
    (spatialCutoffBump a ha).contDiff
  have hχ_cs : HasCompactSupport (spatialCutoffBump a ha : Vec3 → ℝ) :=
    (spatialCutoffBump a ha).hasCompactSupport
  have hΔχ_c : Continuous (Δ (spatialCutoffBump a ha : Vec3 → ℝ)) :=
    (hχ_cd.of_le (by simp)).continuous_laplacian
  have hΔχ_cs : HasCompactSupport (Δ (spatialCutoffBump a ha : Vec3 → ℝ)) :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_laplacian_subset _)
  obtain ⟨CΔ, hCΔ⟩ := hΔχ_c.bounded_above_of_compact_support hΔχ_cs
  have hgrad_c : Continuous (∇ (spatialCutoffBump a ha : Vec3 → ℝ)) := by
    have : ∇ (spatialCutoffBump a ha : Vec3 → ℝ) =
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
          (fun x j ↦ ∇ (spatialCutoffBump a ha : Vec3 → ℝ) x j) := by ext x j; rfl
    rw [this]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
      (continuous_pi fun j ↦ (contDiff_gradient_coord hχ_cd j).continuous)
  have hgrad_cs : HasCompactSupport (∇ (spatialCutoffBump a ha : Vec3 → ℝ)) :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset _)
  obtain ⟨Cg, hCg⟩ := hgrad_c.bounded_above_of_compact_support hgrad_cs
  have hCη'_nn : 0 ≤ Cη' := (norm_nonneg _).trans (hCη' 0)
  have hCΔ_nn : 0 ≤ CΔ := (norm_nonneg _).trans (hCΔ 0)
  have hCg_nn : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  refine ⟨Cη' + CΔ, 2 * Cg, by linarith, by linarith, fun u G P z ↦ ?_⟩
  have hη := timeCutoffBump_mem_Icc ha z.2
  have hχ := spatialCutoffBump_mem_Icc ha z.1
  have h1 : ‖(deriv (timeCutoffBump a ha) z.2 * spatialCutoffBump a ha z.1) • u z‖ ≤
      Cη' * ‖u z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1]
    have hη'z : |deriv (timeCutoffBump a ha) z.2| ≤ Cη' := by
      simpa [Real.norm_eq_abs] using hCη' z.2
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hχ.2 (abs_nonneg _)).trans (by linarith)) (norm_nonneg _)
  have h2 : ‖(2 * timeCutoffBump a ha z.2) •
      velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1)‖ ≤
      2 * Cg * Real.sqrt (velGradNormSq (G z)) := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hη.1])]
    calc 2 * timeCutoffBump a ha z.2 *
          ‖velGradMul (G z) (∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1)‖
        ≤ 2 * 1 * (‖∇ (spatialCutoffBump a ha : Vec3 → ℝ) z.1‖ *
            Real.sqrt (velGradNormSq (G z))) :=
          mul_le_mul (by linarith [hη.2]) (norm_velGradMul_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ 2 * (Cg * Real.sqrt (velGradNormSq (G z))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hCg z.1) (Real.sqrt_nonneg _)) (by norm_num)
      _ = 2 * Cg * Real.sqrt (velGradNormSq (G z)) := by ring
  have h3 : ‖(timeCutoffBump a ha z.2 *
      Δ (spatialCutoffBump a ha : Vec3 → ℝ) z.1) • u z‖ ≤ CΔ * ‖u z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hη.1]
    have hΔz : |Δ (spatialCutoffBump a ha : Vec3 → ℝ) z.1| ≤ CΔ := by
      simpa [Real.norm_eq_abs] using hCΔ z.1
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hη.2 (abs_nonneg _)).trans (by linarith)) (norm_nonneg _)
  have h4 : ‖(timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) •
      convectiveForce u G z‖ ≤ ‖convectiveForce u G z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hη.1 hχ.1)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_mul hη.2 hχ.2 hχ.1 zero_le_one).trans (by norm_num))
  have h5 : ‖(timeCutoffBump a ha z.2 * spatialCutoffBump a ha z.1) • P z‖ ≤ ‖P z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hη.1 hχ.1)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_mul hη.2 hχ.2 hχ.1 zero_le_one).trans (by norm_num))
  dsimp only [cutoffForcing]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ : Vec3,
      ‖x₁ - x₂ - x₃ - x₄ - x₅‖ ≤
        ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ :=
    fun x₁ x₂ x₃ x₄ x₅ ↦ by
      linarith [norm_sub_le (x₁ - x₂ - x₃ - x₄) x₅, norm_sub_le (x₁ - x₂ - x₃) x₄,
        norm_sub_le (x₁ - x₂) x₃, norm_sub_le x₁ x₂]
  exact (htri _ _ _ _ _).trans (by linarith)

/-! ### Bounded pairing functional on $L^{9/8}$ and heat-kernel Fubini -/

private lemma memLp_p9_of_continuous_hasCompactSupport {φ : Vec3 → Vec3}
    (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    MemLp φ (ENNReal.ofReal 9) volume := by
  obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hφ_cs
  refine (integrable_norm_rpow_iff hφ_cont.aestronglyMeasurable
    (by simp) ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9)]
  have hcont9 : Continuous (fun x ↦ ‖φ x‖ ^ (9 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9)).comp hφ_cont.norm
  have hcs9 : HasCompactSupport (fun x ↦ ‖φ x‖ ^ (9 : ℝ)) :=
    hφ_cs.comp_left (g := fun v : Vec3 ↦ ‖v‖ ^ (9 : ℝ))
      (by simp [Real.zero_rpow (by norm_num : (9 : ℝ) ≠ 0)])
  exact hcont9.integrable_of_hasCompactSupport hcs9

lemma integrable_inner_of_memLp_p98 {f φ : Vec3 → Vec3}
    (hf : MemLp f p98 volume) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    Integrable (fun x ↦ ⟪f x, φ x⟫) volume ∧
      |∫ x, ⟪f x, φ x⟫| ≤
        (eLpNorm f p98 volume).toReal * (eLpNorm φ (ENNReal.ofReal 9) volume).toReal := by
  have hφ9 : MemLp φ (ENNReal.ofReal 9) volume :=
    memLp_p9_of_continuous_hasCompactSupport hφ_cont hφ_cs
  have htriple : ENNReal.HolderTriple p98 (ENNReal.ofReal 9) 1 := ⟨by
    rw [p98_def]
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hprod_int : Integrable (fun x ↦ ‖f x‖ * ‖φ x‖) volume :=
    hf.norm.integrable_mul hφ9.norm
  have hinner_m : AEStronglyMeasurable (fun x ↦ ⟪f x, φ x⟫) volume :=
    hf.aestronglyMeasurable.inner hφ_cont.aestronglyMeasurable
  have hint : Integrable (fun x ↦ ⟪f x, φ x⟫) volume :=
    hprod_int.mono' hinner_m (Eventually.of_forall fun x ↦
      (Real.norm_eq_abs _).le.trans_eq rfl |>.trans (abs_real_inner_le_norm (f x) (φ x)))
  have hhpq : Real.HolderConjugate (9 / 8 : ℝ) 9 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hbd_int := integral_mul_le_Lp_mul_Lq_of_nonneg hhpq
    (Eventually.of_forall fun x ↦ norm_nonneg (f x))
    (Eventually.of_forall fun x ↦ norm_nonneg (φ x))
    hf.norm hφ9.norm
  have hf_lp : (∫ x, ‖f x‖ ^ (9 / 8 : ℝ)) ^ (1 / (9 / 8 : ℝ)) =
      (eLpNorm f p98 volume).toReal := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal p98_ne_zero p98_ne_top
      hf.aestronglyMeasurable, p98_toReal, one_div]
  have hφ_lp : (∫ x, ‖φ x‖ ^ (9 : ℝ)) ^ (1 / (9 : ℝ)) =
      (eLpNorm φ (ENNReal.ofReal 9) volume).toReal := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
      (by simp) ENNReal.ofReal_ne_top hφ_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9), one_div]
  refine ⟨hint, ?_⟩
  calc |∫ x, ⟪f x, φ x⟫|
      = ‖∫ x, ⟪f x, φ x⟫‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖⟪f x, φ x⟫‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x‖ * ‖φ x‖ := integral_mono hint.norm hprod_int fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (φ x)
    _ ≤ (∫ x, ‖f x‖ ^ (9 / 8 : ℝ)) ^ (1 / (9 / 8 : ℝ)) *
          (∫ x, ‖φ x‖ ^ (9 : ℝ)) ^ (1 / (9 : ℝ)) := hbd_int
    _ = (eLpNorm f p98 volume).toReal * (eLpNorm φ (ENNReal.ofReal 9) volume).toReal := by
        rw [hf_lp, hφ_lp]

/-- Continuous linear functional
$g \mapsto \int_{\mathbb{R}^3} \langle g(x), \varphi(x) \rangle\,dx$
on $L^{9/8}(\mathbb{R}^3; \mathbb{R}^3)$ for continuous compactly supported $\varphi$. -/
def testPairingLp {φ : Vec3 → Vec3} (hφ_cont : Continuous φ)
    (hφ_cs : HasCompactSupport φ) : Lp Vec3 p98 (volume : Measure Vec3) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, ⟪(g : Vec3 → Vec3) x, φ x⟫
      map_add' := fun g₁ g₂ ↦ by
        have h1 := (integrable_inner_of_memLp_p98 (Lp.memLp g₁) hφ_cont hφ_cs).1
        have h2 := (integrable_inner_of_memLp_p98 (Lp.memLp g₂) hφ_cont hφ_cs).1
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        rw [hx, Pi.smul_apply, real_inner_smul_left] }
    (eLpNorm φ (ENNReal.ofReal 9) volume).toReal
    fun g ↦ by
      have h := (integrable_inner_of_memLp_p98 (Lp.memLp g) hφ_cont hφ_cs).2
      rw [Real.norm_eq_abs, mul_comm]
      simpa [Lp.norm_def] using h

@[simp] lemma testPairingLp_apply {φ : Vec3 → Vec3} (hφ_cont : Continuous φ)
    (hφ_cs : HasCompactSupport φ) (g : Lp Vec3 p98 (volume : Measure Vec3)) :
    testPairingLp hφ_cont hφ_cs g = ∫ x, ⟪(g : Vec3 → Vec3) x, φ x⟫ := rfl

lemma testPairingLp_heatSG_eq {τ : ℝ} (hτ : 0 < τ)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    {f : Vec3 → Vec3} (hf_int : Integrable f volume)
    (g : Lp Vec3 p98 (volume : Measure Vec3))
    (hg : (g : Vec3 → Vec3) =ᵐ[volume] f) :
    testPairingLp hφ_cont hφ_cs (heatSG.toStronglyContinuousSemigroup.realOperator τ g) =
      ∫ x, ⟪f x, (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
  obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hφ_cs
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hconv_ae :
      (heatSG.toStronglyContinuousSemigroup.realOperator τ g : Vec3 → Vec3) =ᵐ[volume]
        TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] (g : Vec3 → Vec3) := by
    have hne : τ.toNNReal ≠ 0 := by
      intro h; linarith [Real.toNNReal_eq_zero.mp h]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    have h := TauCeti.heatSemigroup_ae_eq_convolution_coeFn (E := Vec3) (F := Vec3) p98_ne_top hne g
    rwa [Real.coe_toNNReal τ hτ.le] at h
  have hconv_f : ∀ x, (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] (g : Vec3 → Vec3)) x =
      (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] f) x := fun x ↦ by
    simp only [convolution_def, lsmul_apply]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
      hg] with y hy
    dsimp only [Function.comp_apply] at hy
    rw [hy]
  have hL : testPairingLp hφ_cont hφ_cs (heatSG.toStronglyContinuousSemigroup.realOperator τ g) =
      ∫ x, ⟪(TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] f) x, φ x⟫ := by
    change ∫ x,
      ⟪(heatSG.toStronglyContinuousSemigroup.realOperator τ g : Vec3 → Vec3) x, φ x⟫ = _
    refine integral_congr_ae ?_
    filter_upwards [hconv_ae] with x hx
    rw [hx, hconv_f x]
  rw [hL]
  -- Fubini on `(x, y) ↦ heatKernel τ (x - y) * ⟪f y, φ x⟫`.
  have hK_cont : Continuous (TauCeti.heatKernel (E := Vec3) τ) :=
    (TauCeti.contDiff_heatKernel (k := 0) τ).continuous
  have hF_meas : AEStronglyMeasurable
      (fun p : Vec3 × Vec3 ↦ TauCeti.heatKernel τ (p.1 - p.2) * ⟪f p.2, φ p.1⟫)
      (volume.prod volume) :=
    (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      ((hf_int.aestronglyMeasurable.comp_snd).inner
        (hφ_cont.comp continuous_fst).aestronglyMeasurable)
  have hK_nn (z : Vec3) : 0 ≤ TauCeti.heatKernel τ z := (TauCeti.heatKernel_pos hτ z).le
  have hF_dom : Integrable (fun p : Vec3 × Vec3 ↦
      TauCeti.heatKernel τ (p.1 - p.2) * (C * ‖f p.2‖)) (volume.prod volume) := by
    have hdom_m : AEStronglyMeasurable
        (fun p : Vec3 × Vec3 ↦ TauCeti.heatKernel τ (p.1 - p.2) * (C * ‖f p.2‖))
        (volume.prod volume) :=
      (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        ((continuous_const.aestronglyMeasurable).mul
          hf_int.norm.aestronglyMeasurable.comp_snd)
    refine (integrable_prod_iff' hdom_m).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have h1 : Integrable (fun x ↦ TauCeti.heatKernel τ (x - y)) volume :=
        (TauCeti.integrable_heatKernel hτ).comp_sub_right y
      exact h1.mul_const (C * ‖f y‖)
    · have heq : (fun y ↦ ∫ x, ‖TauCeti.heatKernel τ (x - y) * (C * ‖f y‖)‖) =
          fun y ↦ C * ‖f y‖ := funext fun y ↦ by
        simp_rw [Real.norm_of_nonneg
          (mul_nonneg (hK_nn _) (mul_nonneg hC_nn (norm_nonneg _))),
          integral_mul_const, integral_sub_right_eq_self, TauCeti.integral_heatKernel hτ, one_mul]
      rw [heq]
      exact hf_int.norm.const_mul C
  have hF_int : Integrable
      (fun p : Vec3 × Vec3 ↦ TauCeti.heatKernel τ (p.1 - p.2) * ⟪f p.2, φ p.1⟫)
      (volume.prod volume) := by
    refine hF_dom.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn _)]
    exact mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC p.1) (norm_nonneg _)))
      (hK_nn _)
  have hinner_x (x : Vec3) :
      ⟪(TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] f) x, φ x⟫ =
        ∫ y, TauCeti.heatKernel τ (x - y) * ⟪f y, φ x⟫ := by
    have hint_y : Integrable (fun y ↦ TauCeti.heatKernel τ (x - y) • f y) volume := by
      obtain ⟨MK, hMK⟩ : ∃ MK : ℝ, ∀ z : Vec3, ‖TauCeti.heatKernel τ z‖ ≤ MK := by
        refine ⟨(4 * Real.pi * τ) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2), fun z ↦ ?_⟩
        rw [Real.norm_of_nonneg (hK_nn z), TauCeti.heatKernel_apply]
        have hexp : Real.exp (-‖z‖ ^ 2 / (4 * τ)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hpos : 0 ≤ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2) :=
          Real.rpow_nonneg (by positivity) _
        simpa using mul_le_mul_of_nonneg_left hexp hpos
      refine (hf_int.norm.const_mul MK).mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
          hf_int.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hMK (x - y)) (norm_nonneg _)
    have hconv_eq : (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] f) x =
        ∫ y, TauCeti.heatKernel τ (x - y) • f y := by
      rw [convolution_def]
      simpa only [lsmul_apply, sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel τ y • f (x - y)) volume x).symm
    rw [hconv_eq]
    have hcomm := (innerSL ℝ (φ x)).integral_comp_comm hint_y
    calc ⟪∫ y, TauCeti.heatKernel τ (x - y) • f y, φ x⟫
        = (innerSL ℝ (φ x)) (∫ y, TauCeti.heatKernel τ (x - y) • f y) := by
            rw [innerSL_apply_apply, real_inner_comm]
      _ = ∫ y, (innerSL ℝ (φ x)) (TauCeti.heatKernel τ (x - y) • f y) := hcomm.symm
      _ = ∫ y, TauCeti.heatKernel τ (x - y) * ⟪f y, φ x⟫ := by
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            dsimp only
            rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm]
  have hinner_y (y : Vec3) :
      ∫ x, TauCeti.heatKernel τ (x - y) * ⟪f y, φ x⟫ =
        ⟪f y, (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] φ) y⟫ := by
    have hint_x : Integrable (fun x ↦ TauCeti.heatKernel τ (y - x) • φ x) volume := by
      have h1 : Integrable (fun x ↦ TauCeti.heatKernel τ (y - x)) volume :=
        (TauCeti.integrable_heatKernel hτ).comp_sub_left y
      exact h1.smul_bdd C hφ_cont.aestronglyMeasurable (Eventually.of_forall hC)
    have hconv_eq : (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] φ) y =
        ∫ x, TauCeti.heatKernel τ (y - x) • φ x := by
      rw [convolution_def]
      simpa only [lsmul_apply, sub_sub_cancel] using
        (integral_sub_left_eq_self (fun x ↦ TauCeti.heatKernel τ x • φ (y - x)) volume y).symm
    rw [hconv_eq]
    have hcomm := (innerSL ℝ (f y)).integral_comp_comm hint_x
    calc ∫ x, TauCeti.heatKernel τ (x - y) * ⟪f y, φ x⟫
        = ∫ x, (innerSL ℝ (f y)) (TauCeti.heatKernel τ (y - x) • φ x) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [innerSL_apply_apply, real_inner_smul_right]
            congr 1
            have : x - y = -(y - x) := by abel
            rw [this, TauCeti.heatKernel_neg]
      _ = (innerSL ℝ (f y)) (∫ x, TauCeti.heatKernel τ (y - x) • φ x) := hcomm
      _ = ⟪f y, ∫ x, TauCeti.heatKernel τ (y - x) • φ x⟫ := by
            rw [innerSL_apply_apply]
  calc ∫ x, ⟪(TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] f) x, φ x⟫
      = ∫ x, ∫ y, TauCeti.heatKernel τ (x - y) * ⟪f y, φ x⟫ := by simp_rw [hinner_x]
    _ = ∫ y, ∫ x, TauCeti.heatKernel τ (x - y) * ⟪f y, φ x⟫ :=
        integral_integral_swap hF_int
    _ = ∫ y, ⟪f y, (TauCeti.heatKernel τ ⋆[lsmul ℝ ℝ, volume] φ) y⟫ := by
        simp_rw [hinner_y]

lemma testPairingLp_heatDuhamelLp_eq {t₀ : ℝ}
    {F : Spacetime3 → Vec3} {F_Lp : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F_Lp (volume.restrict (Ioo t₀ 0)))
    (hF_int : IntegrableOn (fun s ↦ ‖F_Lp s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ 0) volume)
    (hF_ae : ∀ᵐ s ∂volume.restrict (Ioo t₀ 0),
      Integrable (fun x ↦ F (x, s)) volume ∧
      (F_Lp s : Vec3 → Vec3) =ᵐ[volume] fun x ↦ F (x, s))
    {t : ℝ} (ht : t ∈ Icc t₀ 0)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ∫ x, ⟪(heatDuhamelLp t₀ F_Lp t : Vec3 → Vec3) x, φ x⟫ =
      ∫ s in Ioo t₀ t,
        ∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫ := by
  have hint := integrableOn_heatDuhamel_integrand hF_m hF_int ht
  have hcomm := (testPairingLp hφ_cont hφ_cs).integral_comp_comm hint
  change testPairingLp hφ_cont hφ_cs (heatDuhamelLp t₀ F_Lp t) = _
  rw [heatDuhamelLp_def, ← hcomm]
  have hsub : Ioo t₀ t ⊆ Ioo t₀ 0 := Ioo_subset_Ioo_right ht.2
  refine integral_congr_ae ?_
  have hF_ae' := ae_restrict_of_ae_restrict_of_subset hsub hF_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_ae'] with s hs ⟨hs_int, hs_eq⟩
  exact testPairingLp_heatSG_eq (sub_pos.mpr hs.2) hφ_cont hφ_cs hs_int (F_Lp s) hs_eq

lemma integrableOn_heatDuhamel_pairing {t₀ : ℝ}
    {F : Spacetime3 → Vec3} {F_Lp : ℝ → Lp Vec3 p98 (volume : Measure Vec3)}
    (hF_m : AEStronglyMeasurable F_Lp (volume.restrict (Ioo t₀ 0)))
    (hF_int : IntegrableOn (fun s ↦ ‖F_Lp s‖ ^ (3 / 2 : ℝ)) (Ioo t₀ 0) volume)
    (hF_ae : ∀ᵐ s ∂volume.restrict (Ioo t₀ 0),
      Integrable (fun x ↦ F (x, s)) volume ∧
      (F_Lp s : Vec3 → Vec3) =ᵐ[volume] fun x ↦ F (x, s))
    {t : ℝ} (ht : t ∈ Icc t₀ 0)
    {φ : Vec3 → Vec3} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    IntegrableOn
      (fun s ↦ ∫ x, ⟪F (x, s), (TauCeti.heatKernel (t - s) ⋆[lsmul ℝ ℝ, volume] φ) x⟫)
      (Ioo t₀ t) volume := by
  have hint := (testPairingLp hφ_cont hφ_cs).integrable_comp
    (integrableOn_heatDuhamel_integrand hF_m hF_int ht)
  have hsub : Ioo t₀ t ⊆ Ioo t₀ 0 := Ioo_subset_Ioo_right ht.2
  have hF_ae' := ae_restrict_of_ae_restrict_of_subset hsub hF_ae
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_ae'] with s hs ⟨hs_int, hs_eq⟩
  exact testPairingLp_heatSG_eq (sub_pos.mpr hs.2) hφ_cont hφ_cs hs_int (F_Lp s) hs_eq

/-! ### Quantitative $L^{3/2}_t L^{9/8}_x$ bound for `cutoffForcing` -/

theorem exists_forcing_bound_const {a : ℝ} (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M) :
    ∃ M_F : ℝ, 0 ≤ M_F ∧
      ∀ {t₁ : ℝ} {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ},
      t₁ ≤ -(4 * a ^ 2) →
      IsSuitableWeakSolutionOn (unitBall (2 * a)) t₁ 0 u π →
      HasSliceL2BoundOn u (0, 0) (2 * a) →
      scaledEnergyA u (0, 0) (2 * a) + scaledL3VelC u (0, 0) (2 * a) +
        scaledPressureD π (0, 0) (2 * a) + scaledDirichletE u (0, 0) (2 * a) ≤ M →
      ∃ (G : Spacetime3 → VelGrad3) (P : Spacetime3 → Vec3),
        AEStronglyMeasurable G (volume.restrict (unitBall (2 * a) ×ˢ Ioo (-(4 * a ^ 2)) 0)) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G z))
          (unitBall (2 * a) ×ˢ Ioo (-(4 * a ^ 2)) 0) volume ∧
        (∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
          IsDistributionalDivFreeOn (unitBall (2 * a)) (fun x ↦ u (x, s)) ∧
          MemLp (fun x ↦ u (x, s)) 2 (volume.restrict (unitBall (2 * a))) ∧
          (∫ x in unitBall (2 * a), ‖u (x, s)‖ ^ 2) ≤ 2 * a * M ∧
          HasWeakVelGradOn (unitBall (2 * a)) (fun x ↦ u (x, s)) (fun x ↦ G (x, s))) ∧
        IsDistributionalMomentumOn (unitBall (2 * a)) (-(4 * a ^ 2)) 0 u G π ∧
        AEStronglyMeasurable P
          (volume.restrict (unitBall (3 * a / 2) ×ˢ Ioo (-(4 * a ^ 2)) 0)) ∧
        (∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
          IntegrableOn (fun x ↦ ‖P (x, s)‖ ^ (9 / 8 : ℝ)) (unitBall (3 * a / 2)) volume ∧
          ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
            tsupport θ ⊆ unitBall (3 * a / 2) →
              ∫ x in unitBall (3 * a / 2), π (x, s) • ∇ θ x =
                -∫ x in unitBall (3 * a / 2), θ x • P (x, s)) ∧
        AEStronglyMeasurable (sliceToLp (cutoffForcing a ha u G P))
          (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) ∧
        (∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) 0),
          MemLp (fun x ↦ cutoffForcing a ha u G P (x, s)) p98 volume ∧
          Integrable (fun x ↦ cutoffForcing a ha u G P (x, s)) volume) ∧
        IntegrableOn (fun s ↦ ‖sliceToLp (cutoffForcing a ha u G P) s‖ ^ (3 / 2 : ℝ))
          (Ioo (-(2 * a ^ 2)) 0) volume ∧
        (∫ s in Ioo (-(2 * a ^ 2)) 0,
          ‖sliceToLp (cutoffForcing a ha u G P) s‖ ^ (3 / 2 : ℝ)) ≤ M_F := by
  obtain ⟨K_u, K_G, hKu_nn, hKG_nn, hpt⟩ := exists_cutoffForcing_pointwise_bounds ha
  obtain ⟨C_P, hCP_pos, hPress⟩ := exists_weakPressureGrad_l32_l98 ha
  let B₃ : Set Vec3 := unitBall (3 * a / 2)
  let B₂ : Set Vec3 := unitBall (2 * a)
  let V₃ : ℝ := volume.real B₃
  have hB₃_sub : B₃ ⊆ B₂ := by
    dsimp [B₃, B₂]; rw [unitBall_def, unitBall_def, euclidBall_def, euclidBall_def]
    exact ball_subset_ball (by linarith)
  have hB₃_fin : volume B₃ ≠ ⊤ := by
    dsimp [B₃]; rw [unitBall_def, euclidBall_def]; exact measure_ball_lt_top.ne
  have hV₃_nn : 0 ≤ V₃ := measureReal_nonneg
  have hball_pos : 0 < ballH1L6Const := ballH1L6Const_pos
  let C_b : ℝ := (ballH1L6Const * (2 * a) ^ 3 * M ^ 2 * (M + M)) ^ (1 / 4 : ℝ) *
    (2 * a * M) ^ (3 / 4 : ℝ)
  have hCb_nn : 0 ≤ C_b := by positivity
  let C_fac : ℝ := (4 : ℝ) ^ (4 / 3 : ℝ) * (4 : ℝ) ^ (3 / 2 : ℝ)
  let M_F : ℝ := C_fac *
    ((K_u ^ (3 / 2 : ℝ)) * (2 * a ^ 2 * (V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ))) +
      (K_G ^ (3 / 2 : ℝ)) * (V₃ ^ (7 / 12 : ℝ) * (2 * a ^ 2 + 2 * a * M)) +
      C_b + C_P * (C_b + (2 * a) ^ 2 * M))
  refine ⟨M_F, by positivity, fun {t₁ u π} ht₁ hsol hbddA hsum ↦ ?_⟩
  rcases hsol with ⟨_, _, hu_meas, hπ_meas, hπ_int, _, _, hdiv, E₀, G, hE₀_nn,
    hslice, hG_meas, hG_int, hmom, _⟩
  have hI4_sub : Ioo (-(4 * a ^ 2)) 0 ⊆ Ioo t₁ 0 := Ioo_subset_Ioo_left ht₁
  have hI2_sub : Ioo (-(2 * a ^ 2)) 0 ⊆ Ioo (-(4 * a ^ 2)) 0 :=
    Ioo_subset_Ioo_left (by nlinarith [sq_pos_of_pos ha])
  have hQ_eq : parabolicCyl (0, 0) (2 * a) = B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0 := by
    dsimp [B₂]; rw [parabolicCyl_def, unitBall_def, euclidBall_def]
    congr 1; congr 1; ring
  have hQ_sub : B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0 ⊆ B₂ ×ˢ Ioo t₁ 0 :=
    prod_mono Subset.rfl hI4_sub
  have hA_nn : 0 ≤ scaledEnergyA u (0, 0) (2 * a) := scaledEnergyA_nonneg u (0, 0) (by linarith)
  have hC_nn : 0 ≤ scaledL3VelC u (0, 0) (2 * a) := by
    rw [scaledL3VelC_apply]
    exact mul_nonneg (by positivity) (setIntegral_nonneg (isOpen_ball.measurableSet.prod
      measurableSet_Ioo) fun _ _ ↦ by positivity)
  have hD_nn : 0 ≤ scaledPressureD π (0, 0) (2 * a) := by
    rw [scaledPressureD_apply]
    exact mul_nonneg (by positivity) (setIntegral_nonneg (isOpen_ball.measurableSet.prod
      measurableSet_Ioo) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hhw4 : ∀ᵐ t ∂volume.restrict (Ioo (((0 : Vec3), (0 : ℝ)).2 - (2 * a) ^ 2)
        ((0 : Vec3), (0 : ℝ)).2),
      HasWeakVelGradOn (euclidBall ((0 : Vec3), (0 : ℝ)).1 (2 * a))
        (fun x ↦ u (x, t)) (fun x ↦ G (x, t)) := by
    have h := (ae_restrict_of_ae_restrict_of_subset hI4_sub hslice).mono fun _ ht ↦ ht.2.2
    simpa [unitBall_def, show (0 : ℝ) - (2 * a) ^ 2 = -(4 * a ^ 2) by ring] using h
  have hE_eq : scaledDirichletE u (0, 0) (2 * a) =
      (2 * a)⁻¹ * ∫ z in B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0, velGradNormSq (G z) := by
    have hE := scaledDirichletE_eq_of_hasWeakVelGradOn (z₀ := ((0 : Vec3), (0 : ℝ)))
      (r := 2 * a) (hQ_eq ▸ hG_int.mono_set hQ_sub) hhw4
    rwa [hQ_eq] at hE
  have hE_nn : 0 ≤ scaledDirichletE u (0, 0) (2 * a) := by
    rw [hE_eq]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ velGradNormSq_nonneg _)
  have hA_le : scaledEnergyA u (0, 0) (2 * a) ≤ M := by linarith
  have hD_le : scaledPressureD π (0, 0) (2 * a) ≤ M := by linarith
  have hE_le : scaledDirichletE u (0, 0) (2 * a) ≤ M := by linarith
  have hπ_bd : (∫ z in B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0, |π z| ^ (3 / 2 : ℝ)) ≤
      (2 * a) ^ 2 * M := by
    have hD_eq : scaledPressureD π (0, 0) (2 * a) =
        ((2 * a) ^ 2)⁻¹ * ∫ z in B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0, |π z| ^ (3 / 2 : ℝ) := by
      rw [scaledPressureD_apply, hQ_eq]
    rw [hD_eq] at hD_le
    exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 * a) ^ 2)).mp hD_le
  have hG_bd : (∫ z in B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0, velGradNormSq (G z)) ≤ 2 * a * M := by
    rw [hE_eq] at hE_le
    exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * a)).mp hE_le
  have hu2_ae4 : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      MemLp (fun x ↦ u (x, s)) 2 (volume.restrict B₂) ∧
      (∫ x in B₂, ‖u (x, s)‖ ^ 2) ≤ 2 * a * M := by
    have h := ae_setIntegral_ball_norm_sq_le_scaledEnergyA (by positivity : 0 < 2 * a) hbddA
    have h' : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
        MemLp (fun x ↦ u (x, s)) 2 (volume.restrict B₂) ∧
        (∫ x in B₂, ‖u (x, s)‖ ^ 2) ≤ 2 * a * scaledEnergyA u (0, 0) (2 * a) := by
      simpa [B₂, unitBall_def, show (0 : ℝ) - (2 * a) ^ 2 = -(4 * a ^ 2) by ring] using h
    refine h'.mono fun s hs ↦ ⟨hs.1, ?_⟩
    exact hs.2.trans (mul_le_mul_of_nonneg_left hA_le (by positivity))
  have hu_m4 : AEStronglyMeasurable u (volume.restrict (parabolicCyl (0, 0) (2 * a))) :=
    hQ_eq ▸ hu_meas.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
  have hG_m4 : AEStronglyMeasurable G (volume.restrict (parabolicCyl (0, 0) (2 * a))) :=
    hQ_eq ▸ hG_meas.mono_measure (Measure.restrict_mono hQ_sub le_rfl)
  have hG_int4 : IntegrableOn (fun z ↦ velGradNormSq (G z))
      (parabolicCyl (0, 0) (2 * a)) volume := hQ_eq ▸ hG_int.mono_set hQ_sub
  have hb_int4 : IntegrableOn (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ))
      (B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0) volume :=
    hQ_eq ▸ integrableOn_parabolicCyl_convectiveForce_rpow (by positivity : 0 < 2 * a)
      hu_m4 hG_m4 hbddA hG_int4 hhw4
  have hb_l32 : IntegrableOn (fun s ↦ (∫ x in B₂,
      ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))
      (Ioo (-(4 * a ^ 2)) 0) volume := by
    have h := integrableOn_Ioo_convectiveForce_l98_rpow (by positivity : 0 < 2 * a)
      hu_m4 hG_m4 hbddA hG_int4 hhw4
    simpa [B₂, unitBall_def, show (0 : ℝ) - (2 * a) ^ 2 = -(4 * a ^ 2) by ring] using h
  have hb_bd : (∫ s in Ioo (-(4 * a ^ 2)) 0,
      (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
      C_b := by
    have h := setIntegral_Ioo_convectiveForce_l98_rpow_le (by positivity : 0 < 2 * a)
      hu_m4 hG_m4 hbddA hG_int4 hhw4
    have h' : (∫ s in Ioo (-(4 * a ^ 2)) 0,
        (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
        (ballH1L6Const * (2 * a) ^ 3 * scaledEnergyA u (0, 0) (2 * a) ^ 2 *
          (scaledDirichletE u (0, 0) (2 * a) + scaledEnergyA u (0, 0) (2 * a))) ^ (1 / 4 : ℝ) *
          ((2 * a) * scaledDirichletE u (0, 0) (2 * a)) ^ (3 / 4 : ℝ) := by
      simpa [B₂, unitBall_def, show (0 : ℝ) - (2 * a) ^ 2 = -(4 * a ^ 2) by ring] using h
    refine h'.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hsq : scaledEnergyA u (0, 0) (2 * a) ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith) hA_le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity))
        (by linarith) (by linarith) (by positivity)
    · exact Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hE_le (by positivity)) (by norm_num)
  have hprod4 : (volume : Measure Spacetime3).restrict (B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0) =
      (volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hb_slice4 : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      IntegrableOn (fun x ↦ ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) B₂ volume := by
    have hi : Integrable (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ))
        ((volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0))) := by
      rwa [IntegrableOn, hprod4] at hb_int4
    exact ((integrable_prod_iff' hi.aestronglyMeasurable).mp hi).1
  have hmom4 : IsDistributionalMomentumOn B₂ (-(4 * a ^ 2)) 0 u G π := by
    intro ψ hψ hψ_cs hψ_sub
    have hsub_full : tsupport ψ ⊆ B₂ ×ˢ Ioo t₁ 0 := hψ_sub.trans hQ_sub
    obtain ⟨hi, heq⟩ := hmom ψ hψ hψ_cs hsub_full
    refine ⟨hi.mono_set hQ_sub, ?_⟩
    have hEq : ∫ z in B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0,
        (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z) - π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) =
        ∫ z in B₂ ×ˢ Ioo t₁ 0,
        (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z) - π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) := by
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (isOpen_ball.measurableSet.prod measurableSet_Ioo) hQ_sub ?_
      intro z hz
      have hz_not : z ∉ B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0 := hz.2
      have hnot : z ∉ tsupport ψ := fun hm ↦ hz_not (hψ_sub hm)
      have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
      have hev : ψ =ᶠ[𝓝 z] 0 := Filter.mem_of_superset (hopen.mem_nhds hnot)
        fun w hw ↦ image_eq_zero_of_notMem_tsupport hw
      have hdt0 : timeDerivSpacetime ψ z = 0 := by
        rw [timeDerivSpacetime_apply]
        have hev_t : (fun s ↦ ψ (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
          hev.comp_tendsto ((continuous_const.prodMk continuous_id).continuousAt)
        rw [hev_t.deriv_eq]; simp
      have hgrad0 : spatialVelGrad ψ z = 0 := by
        ext i j
        rw [spatialVelGrad_apply]
        have hev_x : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          (hev.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)).mono
            fun x hx ↦ by
              change ψ (x, z.2) = 0 at hx
              simp [hx]
        have hfd : fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 = 0 := by
          rw [hev_x.fderiv_eq]; simp
        rw [gradient_apply_eq_fderiv, hfd]; simp
      have hdiv0 : spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 := by
        rw [spatialDiv_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hev_x : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
          (hev.comp_tendsto ((continuous_id.prodMk continuous_const).continuousAt)).mono
            fun x hx ↦ by
              change ψ (x, z.2) = 0 at hx
              simp [hx]
        have hfd : fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 = 0 := by
          rw [hev_x.fderiv_eq]; simp
        change fderiv ℝ (fun x ↦ ψ (x, z.2) i) z.1 (single i 1) = 0
        rw [hfd]; simp
      rw [hdt0, hgrad0, hdiv0]
      simp [velGradPairing_apply, convPairing_apply]
    exact hEq.trans heq
  have hslice_all4 : ∀ᵐ t ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      IsDistributionalDivFreeOn B₂ (fun x ↦ u (x, t)) ∧
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict B₂) ∧
      (∫ x in B₂, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
      HasWeakVelGradOn B₂ (fun x ↦ u (x, t)) (fun x ↦ G (x, t)) :=
    ((ae_restrict_of_ae_restrict_of_subset hI4_sub hdiv).and
      (ae_restrict_of_ae_restrict_of_subset hI4_sub hslice)).mono fun _ ⟨hd, hl, hbd, hw⟩ ↦
        ⟨hd, hl, hbd, hw⟩
  obtain ⟨P, hP_meas, hP_ae, hP_l32, hP_bd⟩ := hPress
    (hQ_eq ▸ hu_m4) (hQ_eq ▸ hG_m4)
    (hπ_meas.mono_measure (Measure.restrict_mono hQ_sub le_rfl))
    (hπ_int.mono_set hQ_sub) (hQ_eq ▸ hG_int4)
    hb_int4 hb_slice4 hb_l32 hslice_all4 hmom4
  let F := cutoffForcing a ha u G P
  have hB3I_sub : B₃ ×ˢ Ioo (-(2 * a ^ 2)) 0 ⊆ B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0 :=
    prod_mono hB₃_sub hI2_sub
  have hu_m3 : AEStronglyMeasurable u (volume.restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) 0)) :=
    (hQ_eq ▸ hu_m4).mono_measure (Measure.restrict_mono hB3I_sub le_rfl)
  have hG_m3 : AEStronglyMeasurable G (volume.restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) 0)) :=
    (hQ_eq ▸ hG_m4).mono_measure (Measure.restrict_mono hB3I_sub le_rfl)
  have hP_m3 : AEStronglyMeasurable P (volume.restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) 0)) :=
    hP_meas.mono_measure (Measure.restrict_mono (prod_mono Subset.rfl hI2_sub) le_rfl)
  have hF_meas_prod : AEStronglyMeasurable F
      ((volume : Measure Vec3).prod (volume.restrict (Ioo (-(2 * a ^ 2)) 0))) :=
    aestronglyMeasurable_cutoffForcing ha measurableSet_Ioo hu_m3 hG_m3 hP_m3
  have hG_prod4 : Integrable (fun z ↦ velGradNormSq (G z))
      ((volume.restrict B₂).prod (volume.restrict (Ioo (-(4 * a ^ 2)) 0))) := by
    have hi : IntegrableOn (fun z ↦ velGradNormSq (G z))
        (B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0) volume := hQ_eq ▸ hG_int4
    rwa [IntegrableOn, hprod4] at hi
  have hG_slice4 : ∀ᵐ s ∂volume.restrict (Ioo (-(4 * a ^ 2)) 0),
      IntegrableOn (fun x ↦ velGradNormSq (G (x, s))) B₂ volume :=
    ((integrable_prod_iff' hG_prod4.aestronglyMeasurable).mp hG_prod4).1
  have hG_int_s : IntegrableOn (fun s ↦ ∫ x in B₂, velGradNormSq (G (x, s)))
      (Ioo (-(4 * a ^ 2)) 0) volume := by
    have hi := ((integrable_prod_iff' hG_prod4.aestronglyMeasurable).mp hG_prod4).2
    refine hi.congr (Eventually.of_forall fun s ↦ ?_)
    refine setIntegral_congr_ae isOpen_ball.measurableSet (Eventually.of_forall fun x _ ↦ ?_)
    exact Real.norm_of_nonneg (velGradNormSq_nonneg _)
  have hF_slice_m : ∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) 0),
      AEStronglyMeasurable (fun x ↦ F (x, s)) (volume.restrict B₃) := by
    have hFm3 : AEStronglyMeasurable F
        ((volume.restrict B₃).prod (volume.restrict (Ioo (-(2 * a ^ 2)) 0))) :=
      hF_meas_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact ae_aestronglyMeasurable_slice hFm3
  have hG_slice_m : ∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) 0),
      AEStronglyMeasurable (fun x ↦ G (x, s)) (volume.restrict B₃) := by
    have hprod3 : (volume : Measure Spacetime3).restrict (B₃ ×ˢ Ioo (-(2 * a ^ 2)) 0) =
        (volume.restrict B₃).prod (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    exact ae_aestronglyMeasurable_slice (hprod3 ▸ hG_m3)
  have hF_dom_ae : ∀ᵐ s ∂volume.restrict (Ioo (-(2 * a ^ 2)) 0),
      MemLp (fun x ↦ F (x, s)) p98 volume ∧
      Integrable (fun x ↦ F (x, s)) volume ∧
      ‖sliceToLp F s‖ ^ (3 / 2 : ℝ) ≤
        C_fac * (K_u ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ)) +
          K_G ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) *
            (1 + ∫ x in B₂, velGradNormSq (G (x, s)))) +
          (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
          (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) := by
    have hu2' := ae_restrict_of_ae_restrict_of_subset hI2_sub hu2_ae4
    have hGs' := ae_restrict_of_ae_restrict_of_subset hI2_sub hG_slice4
    have hbs' := ae_restrict_of_ae_restrict_of_subset hI2_sub hb_slice4
    have hPs' := ae_restrict_of_ae_restrict_of_subset hI2_sub hP_ae
    filter_upwards [hF_slice_m, hG_slice_m, hu2', hGs', hbs', hPs'] with s
      hFs_m hGs_m ⟨hu2_m, hu2_le⟩ hG_i hb_i ⟨hP_i, _⟩
    have hu_sq_i : IntegrableOn (fun x ↦ ‖u (x, s)‖ ^ 2) B₃ volume :=
      IntegrableOn.mono_set hu2_m.norm.integrable_sq hB₃_sub
    have hu_m3s : AEStronglyMeasurable (fun x ↦ ‖u (x, s)‖) (volume.restrict B₃) :=
      (hu2_m.aestronglyMeasurable.mono_measure (Measure.restrict_mono hB₃_sub le_rfl)).norm
    obtain ⟨hu98_i, _, hu98_43⟩ := l98_rpow_le_l2_ball hB₃_fin hu_m3s
      (fun _ ↦ norm_nonneg _) hu_sq_i
    have hsqrt_m : AEStronglyMeasurable (fun x ↦ Real.sqrt (velGradNormSq (G (x, s))))
        (volume.restrict B₃) := by
      have hc : Continuous (fun H : VelGrad3 ↦ Real.sqrt (velGradNormSq H)) := by
        refine Real.continuous_sqrt.comp ?_
        have heq : velGradNormSq =
            fun H : VelGrad3 ↦ ∑ i : Fin 3, ∑ j : Fin 3, H i j ^ 2 :=
          funext fun H ↦ velGradNormSq_apply H
        rw [heq]
        fun_prop
      exact hc.comp_aestronglyMeasurable hGs_m
    have hG_sq_i : IntegrableOn (fun x ↦ Real.sqrt (velGradNormSq (G (x, s))) ^ 2) B₃ volume :=
      (hG_i.mono_set hB₃_sub).congr_fun (fun x _ ↦
        (Real.sq_sqrt (velGradNormSq_nonneg _)).symm) isOpen_ball.measurableSet
    obtain ⟨hG98_i, _, hG98_43⟩ := l98_rpow_le_l2_ball hB₃_fin hsqrt_m
      (fun _ ↦ Real.sqrt_nonneg _) hG_sq_i
    have hb98_i : IntegrableOn (fun x ↦ ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ))
        B₃ volume := hb_i.mono_set hB₃_sub
    have hpt_rpow (x : Vec3) : ‖F (x, s)‖ ^ (9 / 8 : ℝ) ≤
        (4 : ℝ) ^ (9 / 8 : ℝ) *
          (K_u ^ (9 / 8 : ℝ) * ‖u (x, s)‖ ^ (9 / 8 : ℝ) +
            K_G ^ (9 / 8 : ℝ) * Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ) +
            ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ) + ‖P (x, s)‖ ^ (9 / 8 : ℝ)) := by
      calc ‖F (x, s)‖ ^ (9 / 8 : ℝ)
          ≤ (K_u * ‖u (x, s)‖ + K_G * Real.sqrt (velGradNormSq (G (x, s))) +
              ‖convectiveForce u G (x, s)‖ + ‖P (x, s)‖) ^ (9 / 8 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) (hpt u G P (x, s)) (by norm_num)
        _ ≤ (4 : ℝ) ^ (9 / 8 : ℝ) *
              ((K_u * ‖u (x, s)‖) ^ (9 / 8 : ℝ) +
                (K_G * Real.sqrt (velGradNormSq (G (x, s)))) ^ (9 / 8 : ℝ) +
                ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ) +
                ‖P (x, s)‖ ^ (9 / 8 : ℝ)) :=
            add_four_rpow_le (by positivity) (by positivity) (norm_nonneg _)
              (norm_nonneg _) (by norm_num)
        _ = _ := by
            rw [Real.mul_rpow hKu_nn (norm_nonneg _),
              Real.mul_rpow hKG_nn (Real.sqrt_nonneg _)]
    have hdom_i : IntegrableOn (fun x ↦ (4 : ℝ) ^ (9 / 8 : ℝ) *
        (K_u ^ (9 / 8 : ℝ) * ‖u (x, s)‖ ^ (9 / 8 : ℝ) +
          K_G ^ (9 / 8 : ℝ) * Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ) +
          ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ) +
          ‖P (x, s)‖ ^ (9 / 8 : ℝ))) B₃ volume :=
      (((hu98_i.const_mul _).add (hG98_i.const_mul _)).add hb98_i |>.add hP_i).const_mul _
    have hF98_i : IntegrableOn (fun x ↦ ‖F (x, s)‖ ^ (9 / 8 : ℝ)) B₃ volume :=
      hdom_i.mono'
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
          hFs_m.norm)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact hpt_rpow x)
    obtain ⟨hF_lp, hF_int, hF_eq_int⟩ := memLp_p98_of_eq_zero_compl
      isOpen_ball.measurableSet hB₃_fin hFs_m hF98_i
      fun x hx ↦ cutoffForcing_eq_zero_of_notMem_ball ha u G P hx
    refine ⟨hF_lp, hF_int, ?_⟩
    have hnorm_eq : ‖sliceToLp F s‖ ^ (3 / 2 : ℝ) =
        (∫ x in B₃, ‖F (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
      rw [norm_p98_rpow_three_div_two_eq]
      congr 1
      calc ∫ x, ‖(sliceToLp F s : Vec3 → Vec3) x‖ ^ (9 / 8 : ℝ)
          = ∫ x, ‖F (x, s)‖ ^ (9 / 8 : ℝ) := by
              refine integral_congr_ae ?_
              filter_upwards [sliceToLp_ae_eq hF_lp] with x hx
              rw [hx]
        _ = ∫ x in B₃, ‖F (x, s)‖ ^ (9 / 8 : ℝ) := hF_eq_int
    have hint_le : (∫ x in B₃, ‖F (x, s)‖ ^ (9 / 8 : ℝ)) ≤
        (4 : ℝ) ^ (9 / 8 : ℝ) *
          (K_u ^ (9 / 8 : ℝ) * (∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ)) +
            K_G ^ (9 / 8 : ℝ) *
              (∫ x in B₃, Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ)) +
            (∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) +
            (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ))) := by
      have hmono := setIntegral_mono_on hF98_i hdom_i isOpen_ball.measurableSet
        fun x _ ↦ hpt_rpow x
      refine hmono.trans_eq ?_
      let g₁ : Vec3 → ℝ := fun x ↦ K_u ^ (9 / 8 : ℝ) * ‖u (x, s)‖ ^ (9 / 8 : ℝ)
      let g₂ : Vec3 → ℝ := fun x ↦
        K_G ^ (9 / 8 : ℝ) * Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ)
      let g₃ : Vec3 → ℝ := fun x ↦ ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)
      let g₄ : Vec3 → ℝ := fun x ↦ ‖P (x, s)‖ ^ (9 / 8 : ℝ)
      have hg1 : IntegrableOn g₁ B₃ volume := hu98_i.const_mul _
      have hg2 : IntegrableOn g₂ B₃ volume := hG98_i.const_mul _
      have hg12 : IntegrableOn (fun x ↦ g₁ x + g₂ x) B₃ volume := hg1.add hg2
      have hg123 : IntegrableOn (fun x ↦ g₁ x + g₂ x + g₃ x) B₃ volume := hg12.add hb98_i
      change (∫ x in B₃, (4 : ℝ) ^ (9 / 8 : ℝ) * (g₁ x + g₂ x + g₃ x + g₄ x)) = _
      rw [integral_const_mul,
        integral_add (f := fun x ↦ g₁ x + g₂ x + g₃ x) (g := g₄) hg123 hP_i,
        integral_add (f := fun x ↦ g₁ x + g₂ x) (g := g₃) hg12 hb98_i,
        integral_add (f := g₁) (g := g₂) hg1 hg2]
      dsimp only [g₁, g₂, g₃, g₄]
      rw [integral_const_mul, integral_const_mul]
    have h_u_term : (∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ) := by
      refine hu98_43.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) ?_ (by norm_num)
      exact (setIntegral_mono_set hu2_m.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hB₃_sub.eventuallySubset).trans hu2_le
    have h_G_term : (∫ x in B₃, Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ)) ^
        (4 / 3 : ℝ) ≤
        V₃ ^ (7 / 12 : ℝ) * (1 + ∫ x in B₂, velGradNormSq (G (x, s))) := by
      have heq_sq : ∫ x in B₃, Real.sqrt (velGradNormSq (G (x, s))) ^ 2 =
          ∫ x in B₃, velGradNormSq (G (x, s)) :=
        setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦
          Real.sq_sqrt (velGradNormSq_nonneg _)
      rw [heq_sq] at hG98_43
      refine hG98_43.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hmono : ∫ x in B₃, velGradNormSq (G (x, s)) ≤
          ∫ x in B₂, velGradNormSq (G (x, s)) :=
        setIntegral_mono_set hG_i (Eventually.of_forall fun _ ↦ velGradNormSq_nonneg _)
          hB₃_sub.eventuallySubset
      exact (rpow_three_div_four_le (integral_nonneg fun _ ↦ velGradNormSq_nonneg _)).trans
        (by linarith)
    have h_b_term :
        (∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (setIntegral_mono_set hb_i
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hB₃_sub.eventuallySubset)
        (by norm_num)
    rw [hnorm_eq]
    have h4pow : ((4 : ℝ) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) = (4 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hKupow : (K_u ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) = K_u ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul hKu_nn]; norm_num
    have hKGpow : (K_G ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) = K_G ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul hKG_nn]; norm_num
    have hnn_u : 0 ≤ ∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hnn_G : 0 ≤ ∫ x in B₃, Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hnn_b : 0 ≤ ∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hnn_P : 0 ≤ ∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ x in B₃, ‖F (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
        ≤ ((4 : ℝ) ^ (9 / 8 : ℝ) *
            (K_u ^ (9 / 8 : ℝ) * (∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ)) +
              K_G ^ (9 / 8 : ℝ) *
                (∫ x in B₃, Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ)) +
              (∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) +
              (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)))) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hint_le (by norm_num)
      _ = (4 : ℝ) ^ (3 / 2 : ℝ) *
            (K_u ^ (9 / 8 : ℝ) * (∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ)) +
              K_G ^ (9 / 8 : ℝ) *
                (∫ x in B₃, Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ)) +
              (∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) +
              (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ))) ^ (4 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), h4pow]
      _ ≤ (4 : ℝ) ^ (3 / 2 : ℝ) * ((4 : ℝ) ^ (4 / 3 : ℝ) *
            ((K_u ^ (9 / 8 : ℝ) *
                (∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ))) ^ (4 / 3 : ℝ) +
              (K_G ^ (9 / 8 : ℝ) *
                (∫ x in B₃,
                  Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ))) ^ (4 / 3 : ℝ) +
              (∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
              (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (add_four_rpow_le (by positivity) (by positivity) hnn_b hnn_P (by norm_num))
            (by positivity)
      _ = C_fac *
            (K_u ^ (3 / 2 : ℝ) * (∫ x in B₃, ‖u (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
              K_G ^ (3 / 2 : ℝ) *
                (∫ x in B₃,
                  Real.sqrt (velGradNormSq (G (x, s))) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
              (∫ x in B₃, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
              (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hnn_u, Real.mul_rpow (by positivity) hnn_G,
            hKupow, hKGpow]; dsimp only [C_fac]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left h_u_term (Real.rpow_nonneg hKu_nn (3 / 2 : ℝ))
          have h2 := mul_le_mul_of_nonneg_left h_G_term (Real.rpow_nonneg hKG_nn (3 / 2 : ℝ))
          linarith [h1, h2, h_b_term]
  have hFLp_m : AEStronglyMeasurable (sliceToLp F) (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) :=
    aestronglyMeasurable_toLp_slice hF_meas_prod (hF_dom_ae.mono fun _ h ↦ sliceToLp_ae_eq h.1)
  have hRHS_int : IntegrableOn (fun s ↦
      C_fac * (K_u ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ)) +
        K_G ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) *
          (1 + ∫ x in B₂, velGradNormSq (G (x, s)))) +
        (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
        (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)))
      (Ioo (-(2 * a ^ 2)) 0) volume := by
    have _ : IsFiniteMeasure (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have h2 : IntegrableOn (fun s ↦ K_G ^ (3 / 2 : ℝ) *
        (V₃ ^ (7 / 12 : ℝ) * (1 + ∫ x in B₂, velGradNormSq (G (x, s)))))
        (Ioo (-(2 * a ^ 2)) 0) volume :=
      (((integrable_const (1 : ℝ)).add (hG_int_s.mono_set hI2_sub)).const_mul _).const_mul _
    exact ((((integrable_const _).add h2).add (hb_l32.mono_set hI2_sub)).add
      (hP_l32.mono_set hI2_sub)).const_mul C_fac
  have hFLp_int : IntegrableOn (fun s ↦ ‖sliceToLp F s‖ ^ (3 / 2 : ℝ))
      (Ioo (-(2 * a ^ 2)) 0) volume := by
    refine hRHS_int.mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        hFLp_m.norm)
      (hF_dom_ae.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hs.2.2
  have hI2_len : volume.real (Ioo (-(2 * a ^ 2)) (0 : ℝ)) = 2 * a ^ 2 := by
    rw [Real.volume_real_Ioo_of_le (by nlinarith [sq_pos_of_pos ha])]; ring
  have hFLp_bd : (∫ s in Ioo (-(2 * a ^ 2)) 0, ‖sliceToLp F s‖ ^ (3 / 2 : ℝ)) ≤ M_F := by
    have _ : IsFiniteMeasure (volume.restrict (Ioo (-(2 * a ^ 2)) 0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have h1 := setIntegral_mono_ae_restrict hFLp_int hRHS_int
      (hF_dom_ae.mono fun _ h ↦ h.2.2)
    have hG_i2 : (∫ s in Ioo (-(2 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s))) ≤
        2 * a * M := by
      have hmono : (∫ s in Ioo (-(2 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s))) ≤
          ∫ s in Ioo (-(4 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s)) :=
        setIntegral_mono_set hG_int_s
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ velGradNormSq_nonneg _)
          hI2_sub.eventuallySubset
      have heq_fub : (∫ s in Ioo (-(4 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s))) =
          ∫ z in B₂ ×ˢ Ioo (-(4 * a ^ 2)) 0, velGradNormSq (G z) := by
        rw [hprod4]
        exact (integral_prod_symm (fun z ↦ velGradNormSq (G z)) hG_prod4).symm
      exact hmono.trans (heq_fub.le.trans hG_bd)
    have hb_i2 : (∫ s in Ioo (-(2 * a ^ 2)) 0,
        (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
        C_b := by
      refine (setIntegral_mono_set hb_l32
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        hI2_sub.eventuallySubset).trans hb_bd
    have hP_i2 : (∫ s in Ioo (-(2 * a ^ 2)) 0,
        (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
        C_P * (C_b + (2 * a) ^ 2 * M) := by
      have hmono : (∫ s in Ioo (-(2 * a ^ 2)) 0,
          (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
          ∫ s in Ioo (-(4 * a ^ 2)) 0,
            (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
        setIntegral_mono_set hP_l32
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
          hI2_sub.eventuallySubset
      exact hmono.trans (hP_bd.trans (mul_le_mul_of_nonneg_left (by linarith [hb_bd, hπ_bd])
        hCP_pos.le))
    let f₁ : ℝ → ℝ := fun _ ↦
      K_u ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ))
    let f₂ : ℝ → ℝ := fun s ↦
      K_G ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) *
        (1 + ∫ x in B₂, velGradNormSq (G (x, s))))
    let f₃ : ℝ → ℝ := fun s ↦
      (∫ x in B₂, ‖convectiveForce u G (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
    let f₄ : ℝ → ℝ := fun s ↦
      (∫ x in B₃, ‖P (x, s)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
    have ht1 : IntegrableOn f₁ (Ioo (-(2 * a ^ 2)) 0) volume := integrable_const _
    have ht2 : IntegrableOn f₂ (Ioo (-(2 * a ^ 2)) 0) volume :=
      (((integrable_const (1 : ℝ)).add (hG_int_s.mono_set hI2_sub)).const_mul _).const_mul _
    have ht3 : IntegrableOn f₃ (Ioo (-(2 * a ^ 2)) 0) volume := hb_l32.mono_set hI2_sub
    have ht4 : IntegrableOn f₄ (Ioo (-(2 * a ^ 2)) 0) volume := hP_l32.mono_set hI2_sub
    have hrhs_eq : (∫ s in Ioo (-(2 * a ^ 2)) 0, C_fac * (f₁ s + f₂ s + f₃ s + f₄ s)) =
        C_fac * (K_u ^ (3 / 2 : ℝ) *
            (2 * a ^ 2 * (V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ))) +
          K_G ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) * (2 * a ^ 2 +
            ∫ s in Ioo (-(2 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s)))) +
          (∫ s in Ioo (-(2 * a ^ 2)) 0, f₃ s) +
          (∫ s in Ioo (-(2 * a ^ 2)) 0, f₄ s)) := by
      have h12 : IntegrableOn (fun s ↦ f₁ s + f₂ s)
          (Ioo (-(2 * a ^ 2)) 0) volume := ht1.add ht2
      have h123 : IntegrableOn (fun s ↦ f₁ s + f₂ s + f₃ s)
          (Ioo (-(2 * a ^ 2)) 0) volume := h12.add ht3
      rw [integral_const_mul,
        integral_add (f := fun s ↦ f₁ s + f₂ s + f₃ s) (g := f₄) h123 ht4,
        integral_add (f := fun s ↦ f₁ s + f₂ s) (g := f₃) h12 ht3,
        integral_add (f := f₁) (g := f₂) ht1 ht2]
      have hf1 : (∫ s in Ioo (-(2 * a ^ 2)) 0, f₁ s) =
          K_u ^ (3 / 2 : ℝ) *
            (2 * a ^ 2 * (V₃ ^ (7 / 12 : ℝ) * (2 * a * M) ^ (3 / 4 : ℝ))) := by
        dsimp only [f₁]; rw [setIntegral_const, smul_eq_mul, hI2_len]; ring
      have hf2 : (∫ s in Ioo (-(2 * a ^ 2)) 0, f₂ s) =
          K_G ^ (3 / 2 : ℝ) * (V₃ ^ (7 / 12 : ℝ) * (2 * a ^ 2 +
            ∫ s in Ioo (-(2 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s)))) := by
        dsimp only [f₂]
        rw [integral_const_mul, integral_const_mul,
          integral_add (f := fun _ ↦ (1 : ℝ)) (integrable_const 1)
            (hG_int_s.mono_set hI2_sub),
          setIntegral_const, smul_eq_mul, hI2_len, mul_one]
      rw [hf1, hf2]
    change (∫ s in Ioo (-(2 * a ^ 2)) 0, ‖sliceToLp F s‖ ^ (3 / 2 : ℝ)) ≤
        ∫ s in Ioo (-(2 * a ^ 2)) 0, C_fac * (f₁ s + f₂ s + f₃ s + f₄ s) at h1
    rw [hrhs_eq] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hV3_nn' : 0 ≤ V₃ ^ (7 / 12 : ℝ) := by positivity
    have hG_add : 2 * a ^ 2 +
        (∫ s in Ioo (-(2 * a ^ 2)) 0, ∫ x in B₂, velGradNormSq (G (x, s))) ≤
        2 * a ^ 2 + 2 * a * M := by linarith [hG_i2]
    have hG_term := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hG_add hV3_nn')
      (Real.rpow_nonneg hKG_nn (3 / 2 : ℝ))
    have hb_i2' : (∫ s in Ioo (-(2 * a ^ 2)) 0, f₃ s) ≤ C_b := hb_i2
    have hP_i2' : (∫ s in Ioo (-(2 * a ^ 2)) 0, f₄ s) ≤ C_P * (C_b + (2 * a) ^ 2 * M) := hP_i2
    linarith [hG_term, hb_i2', hP_i2']
  refine ⟨G, P, hQ_eq ▸ hG_m4, hQ_eq ▸ hG_int4, ?_, hmom4, hP_meas, hP_ae, hFLp_m,
    hF_dom_ae.mono fun _ h ↦ ⟨h.1, h.2.1⟩, hFLp_int, hFLp_bd⟩
  exact ((ae_restrict_of_ae_restrict_of_subset hI4_sub hdiv).and
    (hu2_ae4.and (ae_restrict_of_ae_restrict_of_subset hI4_sub hslice))).mono
      fun _ ⟨hd, ⟨hm, hbd⟩, ⟨_, _, hw⟩⟩ ↦ ⟨hd, hm, hbd, hw⟩

end IncompressibleNavierStokes

end
