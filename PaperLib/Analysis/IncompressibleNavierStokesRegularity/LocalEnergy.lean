module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.MollifiedPde
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureMomentum
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.PressureRiesz
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Local energy equality and suitability for $L^4_{t,x}$ Leray–Hopf weak solutions

This file passes to the mollification limit in `mollified_local_energy_identity` to establish the
Caffarelli–Kohn–Nirenberg local energy inequality (in fact equality) for any Leray–Hopf weak
solution $u$ on $\mathbb{R}^3 \times (0, T)$ satisfying $\|u\|^4 \in L^1(\mathbb{R}^3 \times
(0, T))$, and assembles the full proof of `ckn_lerayHopf_l4_suitable`.

## Main results

* `IncompressibleNavierStokes.ckn_lerayHopf_l4_suitable_proof`: pure-proof in Lean with standard
  axioms of
  `IncompressibleNavierStokes.ckn_lerayHopf_l4_suitable`.
-/

noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap EuclideanSpace InnerProductSpace
open scoped Convolution ENNReal Gradient Laplacian NNReal RealInnerProductSpace

namespace IncompressibleNavierStokes

local instance : Measure.IsAddHaarMeasure (volume : Measure Spacetime3) :=
  Measure.prod.instIsAddHaarMeasure volume volume

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := rfl
    have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
    rw [h4, h2, ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
    congr 1; norm_num

private def coordProj (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

private def stdBump (n : ℕ) : ContDiffBump (0 : Spacetime3) :=
  ⟨1 / (n + 2 : ℝ), 1 / (n + 1 : ℝ), by positivity, by gcongr; norm_num⟩

private lemma tendsto_stdBump_rOut :
    Tendsto (fun n : ℕ ↦ (stdBump n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma eLpNorm_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (hr : 0 < r) (f g : α → ℝ) :
    eLpNorm (fun x ↦ f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (μ := μ) (f := f) (g := g) (· * ·) 1
      continuous_mul (Eventually.of_forall fun x ↦ by simp) hr

private lemma exists_bound_of_continuous_hasCompactSupport {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hc : Continuous f) (hcs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (by simpa [Real.norm_eq_abs] using hC x hx : |f x| ≤ C).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

private lemma memLp_mollify_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    (ρ : ContDiffBump (0 : Spacetime3)) {f : Spacetime3 → E}
    (hf : MemLp f p (volume.restrict (univ ×ˢ Ioo 0 T))) :
    MemLp (ρ.normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
      ((univ ×ˢ Ioo 0 T).indicator f)) p (volume : Measure Spacetime3) := by
  have hI : MemLp ((univ ×ˢ Ioo 0 T).indicator f) p (volume : Measure Spacetime3) :=
    (memLp_indicator_iff_restrict (measurableSet_slab T).nullMeasurableSet).mpr hf
  exact (Lp.memLp (TauCeti.normedBumpLp hp ρ volume (hI.toLp _))).ae_eq
    (TauCeti.normedBumpLp_ae_eq_convolution hp ρ hI)

private lemma tendsto_eLpNorm_mollify_sub_full {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T : ℝ}
    {f : Spacetime3 → E} (hf : MemLp f p (volume.restrict (univ ×ˢ Ioo 0 T))) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun z ↦ ((stdBump n).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
          ((univ ×ˢ Ioo 0 T).indicator f)) z - (univ ×ˢ Ioo 0 T).indicator f z)
        p (volume : Measure Spacetime3)) atTop (𝓝 0) := by
  have hI : MemLp ((univ ×ˢ Ioo 0 T).indicator f) p (volume : Measure Spacetime3) :=
    (memLp_indicator_iff_restrict (measurableSet_slab T).nullMeasurableSet).mpr hf
  exact TauCeti.tendsto_eLpNorm_normed_convolution_sub hp tendsto_stdBump_rOut hI

private lemma tendsto_eLpNorm_mollify_sub_slab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {T t : ℝ}
    (ht : t ≤ T) {f : Spacetime3 → E}
    (hf : MemLp f p (volume.restrict (univ ×ˢ Ioo 0 T))) :
    Tendsto (fun n : ℕ ↦ eLpNorm
        (fun z ↦ ((stdBump n).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
          ((univ ×ˢ Ioo 0 T).indicator f)) z - f z)
        p (volume.restrict (univ ×ˢ Ioo 0 t))) atTop (𝓝 0) := by
  have hsub : (univ ×ˢ Ioo 0 t : Set Spacetime3) ⊆ univ ×ˢ Ioo 0 T :=
    prod_mono Subset.rfl (Ioo_subset_Ioo_right ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_mollify_sub_full hp hf) (fun _ ↦ bot_le) fun n ↦ ?_
  have hae : (fun z : Spacetime3 ↦ ((stdBump n).normed (volume : Measure Spacetime3)
      ⋆[lsmul ℝ ℝ, volume] ((univ ×ˢ Ioo 0 T).indicator f)) z - f z) =ᵐ[
        volume.restrict (univ ×ˢ Ioo 0 t)]
      fun z ↦ ((stdBump n).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        ((univ ×ˢ Ioo 0 T).indicator f)) z - (univ ×ˢ Ioo 0 T).indicator f z := by
    filter_upwards [ae_restrict_mem (measurableSet_slab t)] with z hz
    simp only [indicator_of_mem (hsub hz)]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma tendsto_eLpNorm_mul_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p r : ℝ≥0∞} [ENNReal.HolderTriple p p r] (hp1 : 1 ≤ p) (hr1 : 1 ≤ r)
    {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ} (hf₀ : MemLp f₀ p μ) (hg₀ : MemLp g₀ p μ)
    (htf : Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - f₀ x) p μ) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - g₀ x) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x * g n x - f₀ x * g₀ x) r μ)
      atTop (𝓝 0) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hmaj : Tendsto (fun n ↦
      eLpNorm (fun x ↦ f n x - f₀ x) p μ *
        (eLpNorm (fun x ↦ g n x - g₀ x) p μ + eLpNorm g₀ p μ) +
      eLpNorm f₀ p μ * eLpNorm (fun x ↦ g n x - g₀ x) p μ) atTop (𝓝 0) := by
    have hg_sum : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - g₀ x) p μ + eLpNorm g₀ p μ)
        atTop (𝓝 (eLpNorm g₀ p μ)) := by
      simpa only [zero_add] using htg.add tendsto_const_nhds
    have h1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - f₀ x) p μ *
        (eLpNorm (fun x ↦ g n x - g₀ x) p μ + eLpNorm g₀ p μ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul htf (Or.inr hg₀.eLpNorm_lt_top.ne)
        hg_sum (Or.inr ENNReal.zero_ne_top)
    have h2 : Tendsto (fun n ↦ eLpNorm f₀ p μ * eLpNorm (fun x ↦ g n x - g₀ x) p μ)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds
        (Or.inr ENNReal.zero_ne_top) htg (Or.inr hf₀.eLpNorm_lt_top.ne)
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hsplit : (fun x ↦ f n x * g n x - f₀ x * g₀ x) =
      (fun x ↦ (f n x - f₀ x) * g n x) + (fun x ↦ f₀ x * (g n x - g₀ x)) := by
    ext x; dsimp only [Pi.add_apply]; ring
  have hgn_le : eLpNorm (g n) p μ ≤
      eLpNorm (fun x ↦ g n x - g₀ x) p μ + eLpNorm g₀ p μ := by
    have hge : g n = (fun x ↦ g n x - g₀ x) + g₀ := by
      ext x; simp only [Pi.add_apply, sub_add_cancel]
    conv_lhs => rw [hge]
    exact eLpNorm_add_le hp1
  calc eLpNorm (fun x ↦ f n x * g n x - f₀ x * g₀ x) r μ
      ≤ eLpNorm (fun x ↦ (f n x - f₀ x) * g n x) r μ +
          eLpNorm (fun x ↦ f₀ x * (g n x - g₀ x)) r μ := by
        rw [hsplit]; exact eLpNorm_add_le hr1
    _ ≤ eLpNorm (fun x ↦ f n x - f₀ x) p μ * eLpNorm (g n) p μ +
          eLpNorm f₀ p μ * eLpNorm (fun x ↦ g n x - g₀ x) p μ :=
        add_le_add (eLpNorm_mul_le hr_pos _ _) (eLpNorm_mul_le hr_pos _ _)
    _ ≤ eLpNorm (fun x ↦ f n x - f₀ x) p μ *
          (eLpNorm (fun x ↦ g n x - g₀ x) p μ + eLpNorm g₀ p μ) +
        eLpNorm f₀ p μ * eLpNorm (fun x ↦ g n x - g₀ x) p μ :=
        add_le_add (mul_le_mul_right hgn_le _) le_rfl

private lemma integrable_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b w : α → ℝ} {C : ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hw_meas : AEStronglyMeasurable w μ) (hw_bdd : ∀ x, |w x| ≤ C) :
    Integrable (fun x ↦ a x * b x * w x) μ := by
  refine ((ha.integrable_mul hb).norm.const_mul C).mono'
    ((ha.aestronglyMeasurable.mul hb.aestronglyMeasurable).mul hw_meas)
    (Eventually.of_forall fun x ↦ ?_)
  have h1 : |a x * b x * w x| ≤ C * |a x * b x| := by
    rw [abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hw_bdd x) (abs_nonneg _)
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using h1

private lemma tendsto_integral_mul_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : ℕ → α → ℝ} {f₀ g₀ w : α → ℝ} {C : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hw_meas : AEStronglyMeasurable w μ) (hw_bdd : ∀ x, |w x| ≤ C)
    (htf : Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - f₀ x) 2 μ) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ eLpNorm (fun x ↦ g n x - g₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x * g n x * w x ∂μ) atTop
      (𝓝 (∫ x, f₀ x * g₀ x * w x ∂μ)) := by
  have hl1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x * g n x - f₀ x * g₀ x) 1 μ)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_mul_sub one_le_two le_rfl hf₀ hg₀ htf htg
  have hreal : Tendsto (fun n ↦
      C * (eLpNorm (fun x ↦ f n x * g n x - f₀ x * g₀ x) 1 μ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1).const_mul C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm (a := fun n ↦
      C * (eLpNorm (fun x ↦ f n x * g n x - f₀ x * g₀ x) 1 μ).toReal) (fun n ↦ ?_) hreal
  rw [norm_norm]
  have h1 := integrable_mul_bdd (hf n) (hg n) hw_meas hw_bdd
  have h0 := integrable_mul_bdd hf₀ hg₀ hw_meas hw_bdd
  have hsub_eq : (∫ x, f n x * g n x * w x ∂μ) - ∫ x, f₀ x * g₀ x * w x ∂μ =
      ∫ x, (f n x * g n x - f₀ x * g₀ x) * w x ∂μ := by
    rw [← integral_sub h1 h0]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have hdiff_int : Integrable (fun x ↦ f n x * g n x - f₀ x * g₀ x) μ :=
    ((hf n).integrable_mul (hg n)).sub (hf₀.integrable_mul hg₀)
  have hdiff_bdd : Integrable (fun x ↦ (f n x * g n x - f₀ x * g₀ x) * w x) μ := by
    have heq : (fun x ↦ (f n x * g n x - f₀ x * g₀ x) * w x) =
        fun x ↦ f n x * g n x * w x - f₀ x * g₀ x * w x := funext fun x ↦ by ring
    rw [heq]; exact h1.sub h0
  rw [hsub_eq]
  have hbound : ‖∫ x, (f n x * g n x - f₀ x * g₀ x) * w x ∂μ‖ ≤
      C * ∫ x, ‖f n x * g n x - f₀ x * g₀ x‖ ∂μ := by
    calc ‖∫ x, (f n x * g n x - f₀ x * g₀ x) * w x ∂μ‖
        ≤ ∫ x, ‖(f n x * g n x - f₀ x * g₀ x) * w x‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * ‖f n x * g n x - f₀ x * g₀ x‖ ∂μ := by
          refine integral_mono hdiff_bdd.norm (hdiff_int.norm.const_mul C) fun x ↦ ?_
          rw [norm_mul, Real.norm_eq_abs (w x), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hw_bdd x) (norm_nonneg _)
      _ = C * ∫ x, ‖f n x * g n x - f₀ x * g₀ x‖ ∂μ := integral_const_mul _ _
  refine hbound.trans_eq ?_
  congr 1
  have hof : ENNReal.ofReal (∫ x, ‖f n x * g n x - f₀ x * g₀ x‖ ∂μ) =
      eLpNorm (fun x ↦ f n x * g n x - f₀ x * g₀ x) 1 μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hdiff_int.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _),
      eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable]
    exact lintegral_congr fun x ↦ ofReal_norm _
  rw [← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma ae_slice_memLp_of_cont_memLp {f : Spacetime3 → Vec3}
    (hcont : Continuous f) (hf : MemLp f 2 (volume : Measure Spacetime3)) :
    ∀ᵐ t : ℝ ∂volume, MemLp (fun x : Vec3 ↦ f (x, t)) 2 (volume : Measure Vec3) := by
  have hint : Integrable (fun z : Spacetime3 ↦ ‖f z‖ ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hf.norm.integrable_sq
  filter_upwards [hint.prod_left_ae] with t ht
  exact (memLp_two_iff_integrable_sq_norm
    (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mpr ht

private lemma norm_toLp_sq_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private lemma tendsto_eLpNorm_coord_of_tendsto_integral_sq {v : ℕ → Vec3 → Vec3}
    {v₀ : Vec3 → Vec3}
    (hv : ∀ k, MemLp (v k) 2 (volume : Measure Vec3))
    (hv₀ : MemLp v₀ 2 (volume : Measure Vec3))
    (hsq : Tendsto (fun k ↦ ∫ x : Vec3, ‖v k x - v₀ x‖ ^ 2) atTop (𝓝 0)) (i : Fin 3) :
    Tendsto (fun k ↦ eLpNorm (fun x : Vec3 ↦ v k x i - v₀ x i) 2 (volume : Measure Vec3))
      atTop (𝓝 0) := by
  have hmaj : Tendsto (fun k ↦ ENNReal.ofReal (√(∫ x : Vec3, ‖v k x - v₀ x‖ ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hd : MemLp (fun x : Vec3 ↦ v k x i - v₀ x i) 2 (volume : Measure Vec3) :=
    ((coordProj i).comp_memLp' (hv k)).sub ((coordProj i).comp_memLp' hv₀)
  have hnorm_eq : eLpNorm (fun x : Vec3 ↦ v k x i - v₀ x i) 2 (volume : Measure Vec3) =
      ENNReal.ofReal ‖hd.toLp _‖ := by
    rw [ofReal_norm, Lp.eNorm_def]
    exact (eLpNorm_congr_ae hd.coeFn_toLp).symm
  rw [hnorm_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq_le : ‖hd.toLp _‖ ^ 2 ≤ ∫ x : Vec3, ‖v k x - v₀ x‖ ^ 2 := by
    rw [norm_toLp_sq_real hd]
    refine integral_mono hd.norm.integrable_sq ((hv k).sub hv₀).norm.integrable_sq fun x ↦ ?_
    have hpt : ‖v k x i - v₀ x i‖ ≤ ‖v k x - v₀ x‖ := by
      simpa only [PiLp.sub_apply] using PiLp.norm_apply_le (v k x - v₀ x) i
    exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
  calc ‖hd.toLp _‖ = √(‖hd.toLp _‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∫ x : Vec3, ‖v k x - v₀ x‖ ^ 2) := Real.sqrt_le_sqrt hsq_le

private lemma ckn_local_energy_of_lerayHopf_l4 {T : ℝ}
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
    (hu2 : MemLp u 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hu4 : MemLp u 4 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hquad : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hG2 : ∀ i j, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hπ2 : MemLp π 2 (volume.restrict (univ ×ˢ Ioo 0 T)))
    (hdiv : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      IsDistributionalDivFreeOn univ (fun x ↦ u (x, s)))
    (hslice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, s)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, s)) (fun x ↦ G (x, s)))
    (hG_slice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∀ i j, MemLp (fun x ↦ G (x, s) i j) 2 volume)
    (hmom : IsDistributionalMomentumOn univ 0 T u G π)
    {φ : Spacetime3 → ℝ} (hφ : IsLocalEnergyCutoffOn univ 0 φ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫ x in univ, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
        2 * (∫ z in univ ×ˢ Ioo 0 t, velGradNormSq (G z) * φ z) ≤
      ∫ z in univ ×ˢ Ioo 0 t,
        (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
          ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)) := by
  let Q : Set Spacetime3 := univ ×ˢ Ioo 0 T
  let um : ℕ → Spacetime3 → Vec3 := fun n ↦
    (stdBump n).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume] (Q.indicator u)
  have hum_lp : ∀ n, MemLp (um n) 2 (volume : Measure Spacetime3) :=
    fun n ↦ memLp_mollify_slab (by norm_num) (stdBump n) hu2
  have hu_ind : MemLp (Q.indicator u) 2 (volume : Measure Spacetime3) := memLp_indicator_slab hu2
  have hum_tend : Tendsto (fun n ↦ eLpNorm (fun z ↦ um n z - Q.indicator u z) 2
      (volume : Measure Spacetime3)) atTop (𝓝 0) :=
    tendsto_eLpNorm_mollify_sub_full (by norm_num) hu2
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_subseq_ae_slice_tendsto_l2 hum_lp hu_ind hum_tend
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_snd_of_isLocalEnergyCutoffOn hφ
  obtain ⟨Cφ, _, hφ_bdd⟩ :=
    exists_bound_of_continuous_hasCompactSupport hφ.1.continuous hφ.2.1
  have hdt_eq : (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) =
      fun z ↦ fderiv ℝ φ z (0, 1) :=
    funext fun z ↦ deriv_slice_snd (hφ.1.differentiable (by simp) z)
  have hlap_eq : (fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1) =
      fun z ↦ ∑ j : Fin 3,
        fderiv ℝ (fun w ↦ fderiv ℝ φ w (single j 1, 0)) z (single j 1, 0) :=
    funext fun z ↦ spatialLaplacian_eq_sum_fderiv hφ.1 z
  let w₁ : Spacetime3 → ℝ :=
    fun z ↦ deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1
  have hw₁_cont : Continuous w₁ := by
    have h1 : Continuous (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) := by
      rw [hdt_eq]; exact (contDiff_fderiv_apply hφ.1 (0, 1)).continuous
    have h2 : Continuous (fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1) := by
      rw [hlap_eq]
      exact continuous_finsetSum _ fun j _ ↦
        (contDiff_fderiv_apply (contDiff_fderiv_apply hφ.1 (single j 1, 0))
          (single j 1, 0)).continuous
    exact h1.add h2
  have hw₁_cs : HasCompactSupport w₁ := by
    have h1 : HasCompactSupport (fun z : Spacetime3 ↦ deriv (fun s ↦ φ (z.1, s)) z.2) := by
      rw [hdt_eq]; exact hasCompactSupport_fderiv_apply hφ.2.1 (0, 1)
    have h2 : HasCompactSupport (fun z : Spacetime3 ↦ Δ (fun x ↦ φ (x, z.2)) z.1) := by
      rw [hlap_eq]
      exact hasCompactSupport_finset_sum fun j _ ↦
        hasCompactSupport_fderiv_apply
          (hasCompactSupport_fderiv_apply hφ.2.1 (single j 1, 0)) (single j 1, 0)
    exact h1.add h2
  obtain ⟨Cw₁, _, hw₁_bdd⟩ :=
    exists_bound_of_continuous_hasCompactSupport hw₁_cont hw₁_cs
  let w₂ : Fin 3 → Spacetime3 → ℝ :=
    fun j z ↦ fderiv ℝ (fun x ↦ φ (x, z.2)) z.1 (single j 1)
  have hw₂_eq : ∀ j : Fin 3, w₂ j = fun z ↦ fderiv ℝ φ z (single j 1, 0) := fun j ↦
    funext fun z ↦ fderiv_slice_fst (hφ.1.differentiable (by simp) z) (single j 1)
  have hw₂_cont : ∀ j : Fin 3, Continuous (w₂ j) := fun j ↦ by
    rw [hw₂_eq j]; exact (contDiff_fderiv_apply hφ.1 (single j 1, 0)).continuous
  have hw₂_cs : ∀ j : Fin 3, HasCompactSupport (w₂ j) := fun j ↦ by
    rw [hw₂_eq j]; exact hasCompactSupport_fderiv_apply hφ.2.1 (single j 1, 0)
  have hw₂_bdd_ex : ∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |w₂ j z| ≤ C :=
    fun j ↦ exists_bound_of_continuous_hasCompactSupport (hw₂_cont j) (hw₂_cs j)
  choose Cw₂ _ hw₂_bdd using hw₂_bdd_ex
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hum_slice : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ k : ℕ, MemLp (fun x : Vec3 ↦ um (ns k) (x, t)) 2 (volume : Measure Vec3) :=
    ae_restrict_of_ae (ae_all_iff.mpr fun k ↦
      ae_slice_memLp_of_cont_memLp (contDiff_mollify_slab (stdBump (ns k)) hu2).continuous
        (hum_lp (ns k)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hns_ae,
    hslice, hum_slice] with t ht ht_conv ⟨hut_lp, _⟩ hum_t
  rw [Measure.restrict_univ]
  let S : Set Spacetime3 := univ ×ˢ Ioo 0 t
  let μS : Measure Spacetime3 := volume.restrict S
  have hS_le : μS ≤ volume.restrict Q :=
    Measure.restrict_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_right ht.2.le)) le_rfl
  let u_k : ℕ → Spacetime3 → Vec3 := fun k ↦ um (ns k)
  let G_k : ℕ → Fin 3 → Fin 3 → Spacetime3 → ℝ := fun k i j ↦
    (stdBump (ns k)).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
      (Q.indicator (fun w ↦ G w i j))
  let F_k : ℕ → Fin 3 → Fin 3 → Spacetime3 → ℝ := fun k i j ↦
    (stdBump (ns k)).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
      (Q.indicator (fun w ↦ u w i * u w j))
  let π_k : ℕ → Spacetime3 → ℝ := fun k ↦
    (stdBump (ns k)).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
      (Q.indicator π)
  have hu_k_coord : ∀ k i, (fun z ↦ u_k k z i) =
      (stdBump (ns k)).normed (volume : Measure Spacetime3) ⋆[lsmul ℝ ℝ, volume]
        (Q.indicator (fun w ↦ u w i)) :=
    fun k i ↦ funext fun z ↦ mollify_coord_eq (stdBump (ns k)) hu2 i z
  have hui2_Q : ∀ i, MemLp (fun z ↦ u z i) 2 (volume.restrict Q) :=
    fun i ↦ (coordProj i).comp_memLp' hu2
  have hui4_Q : ∀ i, MemLp (fun z ↦ u z i) 4 (volume.restrict Q) :=
    fun i ↦ (coordProj i).comp_memLp' hu4
  have hui2_S : ∀ i, MemLp (fun z ↦ u z i) 2 μS := fun i ↦ (hui2_Q i).mono_measure hS_le
  have hui4_S : ∀ i, MemLp (fun z ↦ u z i) 4 μS := fun i ↦ (hui4_Q i).mono_measure hS_le
  have huk2_S : ∀ k i, MemLp (fun z ↦ u_k k z i) 2 μS := fun k i ↦ by
    rw [hu_k_coord k i]
    exact (memLp_mollify_slab (by norm_num) (stdBump (ns k)) (hui2_Q i)).restrict S
  have huk4_S : ∀ k i, MemLp (fun z ↦ u_k k z i) 4 μS := fun k i ↦ by
    rw [hu_k_coord k i]
    exact (memLp_mollify_slab (by norm_num) (stdBump (ns k)) (hui4_Q i)).restrict S
  have hG2_S : ∀ i j, MemLp (fun z ↦ G z i j) 2 μS := fun i j ↦ (hG2 i j).mono_measure hS_le
  have hGk2_S : ∀ k i j, MemLp (G_k k i j) 2 μS := fun k i j ↦
    (memLp_mollify_slab (by norm_num) (stdBump (ns k)) (hG2 i j)).restrict S
  have hF2_S : ∀ i j, MemLp (fun z ↦ u z i * u z j) 2 μS :=
    fun i j ↦ (hquad i j).mono_measure hS_le
  have hFk2_S : ∀ k i j, MemLp (F_k k i j) 2 μS := fun k i j ↦
    (memLp_mollify_slab (by norm_num) (stdBump (ns k)) (hquad i j)).restrict S
  have hπ2_S : MemLp π 2 μS := hπ2.mono_measure hS_le
  have hπk2_S : ∀ k, MemLp (π_k k) 2 μS := fun k ↦
    (memLp_mollify_slab (by norm_num) (stdBump (ns k)) hπ2).restrict S
  have ht_u2 : ∀ i,
      Tendsto (fun k ↦ eLpNorm (fun z ↦ u_k k z i - u z i) 2 μS) atTop (𝓝 0) :=
    fun i ↦ by
      have h := (tendsto_eLpNorm_mollify_sub_slab (by norm_num) ht.2.le (hui2_Q i)).comp
        hns_mono.tendsto_atTop
      refine h.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      congr 1; ext z; rw [congrFun (hu_k_coord k i) z]
  have ht_u4 : ∀ i,
      Tendsto (fun k ↦ eLpNorm (fun z ↦ u_k k z i - u z i) 4 μS) atTop (𝓝 0) :=
    fun i ↦ by
      have h := (tendsto_eLpNorm_mollify_sub_slab (by norm_num) ht.2.le (hui4_Q i)).comp
        hns_mono.tendsto_atTop
      refine h.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      congr 1; ext z; rw [congrFun (hu_k_coord k i) z]
  have ht_G2 : ∀ i j,
      Tendsto (fun k ↦ eLpNorm (fun z ↦ G_k k i j z - G z i j) 2 μS)
        atTop (𝓝 0) := fun i j ↦
    (tendsto_eLpNorm_mollify_sub_slab (by norm_num) ht.2.le (hG2 i j)).comp
      hns_mono.tendsto_atTop
  have ht_F2 : ∀ i j,
      Tendsto (fun k ↦ eLpNorm (fun z ↦ F_k k i j z - u z i * u z j) 2 μS) atTop (𝓝 0) :=
    fun i j ↦ (tendsto_eLpNorm_mollify_sub_slab (by norm_num) ht.2.le (hquad i j)).comp
      hns_mono.tendsto_atTop
  have ht_π2 : Tendsto (fun k ↦ eLpNorm (fun z ↦ π_k k z - π z) 2 μS) atTop (𝓝 0) :=
    (tendsto_eLpNorm_mollify_sub_slab (by norm_num) ht.2.le hπ2).comp hns_mono.tendsto_atTop
  have ht_uu2 : ∀ i j, Tendsto (fun k ↦
      eLpNorm (fun z ↦ u_k k z i * u_k k z j - u z i * u z j) 2 μS) atTop (𝓝 0) := fun i j ↦
    tendsto_eLpNorm_mul_sub (by norm_num) one_le_two
      (hui4_S i) (hui4_S j) (ht_u4 i) (ht_u4 j)
  have huu2_S : ∀ k i j, MemLp (fun z ↦ u_k k z i * u_k k z j) 2 μS := fun k i j ↦
    (huk4_S k i).fun_mul (huk4_S k j)
  have hcomm_mem : ∀ k i j,
      MemLp (fun z ↦ F_k k i j z - u_k k z i * u_k k z j) 2 μS := fun k i j ↦
    (hFk2_S k i j).sub (huu2_S k i j)
  have hzero_S : MemLp (fun _ : Spacetime3 ↦ (0 : ℝ)) 2 μS := MemLp.zero
  have ht_comm : ∀ i j, Tendsto (fun k ↦
      eLpNorm (fun z ↦ (F_k k i j z - u_k k z i * u_k k z j) - 0) 2 μS) atTop (𝓝 0) :=
    fun i j ↦ by
      have hsum : Tendsto (fun k ↦
          eLpNorm (fun z ↦ F_k k i j z - u z i * u z j) 2 μS +
            eLpNorm (fun z ↦ u_k k z i * u_k k z j - u z i * u z j) 2 μS) atTop (𝓝 0) := by
        simpa only [add_zero] using (ht_F2 i j).add (ht_uu2 i j)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ bot_le) fun k ↦ ?_
      have heq : (fun z ↦ (F_k k i j z - u_k k z i * u_k k z j) - 0) =
          (fun z ↦ F_k k i j z - u z i * u z j) -
            (fun z ↦ u_k k z i * u_k k z j - u z i * u z j) := by
        ext z; dsimp only [Pi.sub_apply]; ring
      rw [heq]
      exact eLpNorm_sub_le one_le_two
  have hLHS1 : Tendsto (fun k ↦ ∫ x : Vec3, ‖u_k k (x, t)‖ ^ 2 * φ (x, t)) atTop
      (𝓝 (∫ x : Vec3, ‖u (x, t)‖ ^ 2 * φ (x, t))) := by
    have hsq_u :
        Tendsto (fun k ↦ ∫ x : Vec3, ‖u_k k (x, t) - u (x, t)‖ ^ 2) atTop (𝓝 0) := by
      refine ht_conv.congr fun k ↦ ?_
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [u_k, Q, indicator_of_mem (mk_mem_prod (mem_univ x) ht)]
    have hφt_meas : AEStronglyMeasurable (fun x : Vec3 ↦ φ (x, t)) volume :=
      (hφ.1.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have hφt_bdd : ∀ x : Vec3, |φ (x, t)| ≤ Cφ := fun x ↦ hφ_bdd (x, t)
    have hcoord_t : ∀ i : Fin 3,
        Tendsto (fun k ↦ ∫ x : Vec3, u_k k (x, t) i * u_k k (x, t) i * φ (x, t)) atTop
          (𝓝 (∫ x : Vec3, u (x, t) i * u (x, t) i * φ (x, t))) := fun i ↦
      tendsto_integral_mul_bdd
        (fun k ↦ (coordProj i).comp_memLp' (hum_t k))
        (fun k ↦ (coordProj i).comp_memLp' (hum_t k))
        ((coordProj i).comp_memLp' hut_lp)
        ((coordProj i).comp_memLp' hut_lp)
        hφt_meas hφt_bdd
        (tendsto_eLpNorm_coord_of_tendsto_integral_sq hum_t hut_lp hsq_u i)
        (tendsto_eLpNorm_coord_of_tendsto_integral_sq hum_t hut_lp hsq_u i)
    have hsum_k : ∀ k, (∫ x : Vec3, ‖u_k k (x, t)‖ ^ 2 * φ (x, t)) =
        ∑ i : Fin 3, ∫ x : Vec3, u_k k (x, t) i * u_k k (x, t) i * φ (x, t) := fun k ↦ by
      have heq : (fun x : Vec3 ↦ ‖u_k k (x, t)‖ ^ 2 * φ (x, t)) =
          fun x ↦ ∑ i : Fin 3, u_k k (x, t) i * u_k k (x, t) i * φ (x, t) := by
        ext x; rw [norm_sq_vec3, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ integrable_mul_bdd
        ((coordProj i).comp_memLp' (hum_t k)) ((coordProj i).comp_memLp' (hum_t k))
        hφt_meas hφt_bdd
    have hsum_0 : (∫ x : Vec3, ‖u (x, t)‖ ^ 2 * φ (x, t)) =
        ∑ i : Fin 3, ∫ x : Vec3, u (x, t) i * u (x, t) i * φ (x, t) := by
      have heq : (fun x : Vec3 ↦ ‖u (x, t)‖ ^ 2 * φ (x, t)) =
          fun x ↦ ∑ i : Fin 3, u (x, t) i * u (x, t) i * φ (x, t) := by
        ext x; rw [norm_sq_vec3, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ integrable_mul_bdd
        ((coordProj i).comp_memLp' hut_lp) ((coordProj i).comp_memLp' hut_lp)
        hφt_meas hφt_bdd
    simp_rw [hsum_k, hsum_0]
    exact tendsto_finsetSum _ fun i _ ↦ hcoord_t i
  have hLHS2 : Tendsto (fun k ↦
      ∫ z in S, (∑ i : Fin 3, ∑ j : Fin 3, (G_k k i j z) ^ 2) * φ z) atTop
      (𝓝 (∫ z in S, velGradNormSq (G z) * φ z)) := by
    have hφ_m : AEStronglyMeasurable φ μS := hφ.1.continuous.aestronglyMeasurable
    have hterm : ∀ i j : Fin 3,
        Tendsto (fun k ↦ ∫ z in S, G_k k i j z * G_k k i j z * φ z) atTop
          (𝓝 (∫ z in S, G z i j * G z i j * φ z)) := fun i j ↦
      tendsto_integral_mul_bdd (fun k ↦ hGk2_S k i j) (fun k ↦ hGk2_S k i j)
        (hG2_S i j) (hG2_S i j) hφ_m hφ_bdd (ht_G2 i j) (ht_G2 i j)
    have hsum_k : ∀ k, (∫ z in S, (∑ i : Fin 3, ∑ j : Fin 3, (G_k k i j z) ^ 2) * φ z) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z in S, G_k k i j z * G_k k i j z * φ z := fun k ↦ by
      have heq : (fun z : Spacetime3 ↦ (∑ i : Fin 3, ∑ j : Fin 3, (G_k k i j z) ^ 2) * φ z) =
          fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, G_k k i j z * G_k k i j z * φ z := by
        ext z; simp only [Finset.sum_mul, sq]
      rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_mul_bdd (hGk2_S k i j) (hGk2_S k i j) hφ_m hφ_bdd]
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hGk2_S k i j) (hGk2_S k i j) hφ_m hφ_bdd
    have hsum_0 : (∫ z in S, velGradNormSq (G z) * φ z) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z in S, G z i j * G z i j * φ z := by
      have heq : (fun z : Spacetime3 ↦ velGradNormSq (G z) * φ z) =
          fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3, G z i j * G z i j * φ z := funext fun z ↦ by
        simp only [velGradNormSq_apply, Finset.sum_mul, sq]
      rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        integrable_mul_bdd (hG2_S i j) (hG2_S i j) hφ_m hφ_bdd]
      exact Finset.sum_congr rfl fun i _ ↦
        integral_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hG2_S i j) (hG2_S i j) hφ_m hφ_bdd
    simp_rw [hsum_k, hsum_0]
    exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ hterm i j
  have hLHS : Tendsto (fun k ↦ (∫ x : Vec3, ‖u_k k (x, t)‖ ^ 2 * φ (x, t)) +
        2 * ∫ z in S, (∑ i : Fin 3, ∑ j : Fin 3, (G_k k i j z) ^ 2) * φ z) atTop
      (𝓝 ((∫ x : Vec3, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
        2 * ∫ z in S, velGradNormSq (G z) * φ z)) :=
    hLHS1.add (hLHS2.const_mul 2)
  have hR1 : Tendsto (fun k ↦ ∫ z in S, ‖u_k k z‖ ^ 2 * w₁ z) atTop
      (𝓝 (∫ z in S, ‖u z‖ ^ 2 * w₁ z)) := by
    have hterm : ∀ i : Fin 3,
        Tendsto (fun k ↦ ∫ z in S, u_k k z i * u_k k z i * w₁ z) atTop
          (𝓝 (∫ z in S, u z i * u z i * w₁ z)) := fun i ↦
      tendsto_integral_mul_bdd (fun k ↦ huk2_S k i) (fun k ↦ huk2_S k i)
        (hui2_S i) (hui2_S i) hw₁_cont.aestronglyMeasurable hw₁_bdd (ht_u2 i) (ht_u2 i)
    have hsum_k : ∀ k, (∫ z in S, ‖u_k k z‖ ^ 2 * w₁ z) =
        ∑ i : Fin 3, ∫ z in S, u_k k z i * u_k k z i * w₁ z := fun k ↦ by
      have heq : (fun z : Spacetime3 ↦ ‖u_k k z‖ ^ 2 * w₁ z) =
          fun z ↦ ∑ i : Fin 3, u_k k z i * u_k k z i * w₁ z := funext fun z ↦ by
        rw [norm_sq_vec3, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ integrable_mul_bdd (huk2_S k i) (huk2_S k i)
        hw₁_cont.aestronglyMeasurable hw₁_bdd
    have hsum_0 : (∫ z in S, ‖u z‖ ^ 2 * w₁ z) =
        ∑ i : Fin 3, ∫ z in S, u z i * u z i * w₁ z := by
      have heq : (fun z : Spacetime3 ↦ ‖u z‖ ^ 2 * w₁ z) =
          fun z ↦ ∑ i : Fin 3, u z i * u z i * w₁ z := funext fun z ↦ by
        rw [norm_sq_vec3, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact integral_finsetSum _ fun i _ ↦ integrable_mul_bdd (hui2_S i) (hui2_S i)
        hw₁_cont.aestronglyMeasurable hw₁_bdd
    simp_rw [hsum_k, hsum_0]
    exact tendsto_finsetSum _ fun i _ ↦ hterm i
  have hR2 : Tendsto (fun k ↦ ∫ z in S,
        ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_k k z‖ ^ 2 + 2 * π_k k z)) atTop
      (𝓝 (∫ z in S,
        ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))) := by
    have hcub : ∀ j i : Fin 3,
        Tendsto (fun k ↦ ∫ z in S, (u_k k z j * u_k k z i) * u_k k z i * w₂ j z) atTop
          (𝓝 (∫ z in S, (u z j * u z i) * u z i * w₂ j z)) := fun j i ↦
      tendsto_integral_mul_bdd (fun k ↦ huu2_S k j i) (fun k ↦ huk2_S k i)
        (hF2_S j i) (hui2_S i) (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)
        (ht_uu2 j i) (ht_u2 i)
    have hpres : ∀ j : Fin 3,
        Tendsto (fun k ↦ ∫ z in S, u_k k z j * π_k k z * w₂ j z) atTop
          (𝓝 (∫ z in S, u z j * π z * w₂ j z)) := fun j ↦
      tendsto_integral_mul_bdd (fun k ↦ huk2_S k j) hπk2_S (hui2_S j) hπ2_S
        (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j) (ht_u2 j) ht_π2
    have hexpand : ∀ (v : Spacetime3 → Vec3) (q : Spacetime3 → ℝ),
        (∀ i, MemLp (fun z ↦ v z i) 2 μS) →
        (∀ j i, MemLp (fun z ↦ v z j * v z i) 2 μS) →
        MemLp q 2 μS →
        (∫ z in S, ⟪v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖v z‖ ^ 2 + 2 * q z)) =
          (∑ j : Fin 3, ∑ i : Fin 3, ∫ z in S, (v z j * v z i) * v z i * w₂ j z) +
            2 * ∑ j : Fin 3, ∫ z in S, v z j * q z * w₂ j z := fun v q hv hv2 hq ↦ by
      have hpw : ∀ z : Spacetime3,
          ⟪v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖v z‖ ^ 2 + 2 * q z) =
            (∑ j : Fin 3, ∑ i : Fin 3, (v z j * v z i) * v z i * w₂ j z) +
              2 * ∑ j : Fin 3, v z j * q z * w₂ j z := fun z ↦ by
        rw [inner_grad_eq_sum_fderiv, norm_sq_vec3, mul_add, Finset.sum_mul, Finset.sum_mul,
          Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w₂]; ring
        · exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w₂]; ring
      have hia : Integrable
          (fun z ↦ ∑ j : Fin 3, ∑ i : Fin 3, (v z j * v z i) * v z i * w₂ j z) μS :=
        integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
          integrable_mul_bdd (hv2 j i) (hv i) (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)
      have hib : Integrable (fun z ↦ ∑ j : Fin 3, v z j * q z * w₂ j z) μS :=
        integrable_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hv j) hq (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)
      simp_rw [hpw]
      rw [integral_add hia (hib.const_mul 2), integral_const_mul,
        integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
          integrable_mul_bdd (hv2 j i) (hv i) (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j),
        integral_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hv j) hq (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦
        integral_finsetSum _ fun i _ ↦
          integrable_mul_bdd (hv2 j i) (hv i) (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)
    have h0 := hexpand u π hui2_S hF2_S hπ2_S
    have hk : ∀ k, (∫ z in S, ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
          (‖u_k k z‖ ^ 2 + 2 * π_k k z)) =
        (∑ j : Fin 3, ∑ i : Fin 3, ∫ z in S, (u_k k z j * u_k k z i) * u_k k z i * w₂ j z) +
          2 * ∑ j : Fin 3, ∫ z in S, u_k k z j * π_k k z * w₂ j z :=
      fun k ↦ hexpand (u_k k) (π_k k) (huk2_S k) (huu2_S k) (hπk2_S k)
    simp_rw [hk, h0]
    exact (tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦ hcub j i).add
      ((tendsto_finsetSum _ fun j _ ↦ hpres j).const_mul 2)
  have hR3 : Tendsto (fun k ↦ ∫ z in S,
      2 * (∑ i : Fin 3, ∑ j : Fin 3,
        (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) atTop (𝓝 0) := by
    have hφ_m : AEStronglyMeasurable φ μS := hφ.1.continuous.aestronglyMeasurable
    have hterm : ∀ i j : Fin 3, Tendsto (fun k ↦
        ∫ z in S, (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z * φ z) atTop (𝓝 0) :=
      fun i j ↦ by
        simpa only [zero_mul, integral_zero] using tendsto_integral_mul_bdd
          (fun k ↦ hcomm_mem k i j) (fun k ↦ hGk2_S k i j)
          hzero_S (hG2_S i j) hφ_m hφ_bdd (ht_comm i j) (ht_G2 i j)
    have hrew : ∀ k, (∫ z in S, 2 * (∑ i : Fin 3, ∑ j : Fin 3,
          (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z in S, (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z * φ z := fun k ↦ by
      have heq : (fun z : Spacetime3 ↦ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) =
          fun z ↦ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z * φ z := funext fun z ↦ by
        simp only [mul_assoc, Finset.sum_mul]
      rw [heq, integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hcomm_mem k i j) (hGk2_S k i j) hφ_m hφ_bdd]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
        integrable_mul_bdd (hcomm_mem k i j) (hGk2_S k i j) hφ_m hφ_bdd
    simp_rw [hrew]
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j).const_mul 2
  have hR4 : Tendsto (fun k ↦ ∫ z in S,
      2 * (∑ i : Fin 3, ∑ j : Fin 3,
        (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z)) atTop (𝓝 0) := by
    have hterm : ∀ i j : Fin 3, Tendsto (fun k ↦
        ∫ z in S, (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z) atTop (𝓝 0) :=
      fun i j ↦ by
        simpa only [zero_mul, integral_zero] using tendsto_integral_mul_bdd
          (fun k ↦ hcomm_mem k i j) (fun k ↦ huk2_S k i)
          hzero_S (hui2_S i) (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)
          (ht_comm i j) (ht_u2 i)
    have hrew : ∀ k, (∫ z in S, 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z) =
        2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z in S, (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z := fun k ↦ by
      rw [integral_const_mul,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hcomm_mem k i j) (huk2_S k i)
            (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
        integrable_mul_bdd (hcomm_mem k i j) (huk2_S k i)
          (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)
    simp_rw [hrew]
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ hterm i j).const_mul 2
  have hi_R1 : ∀ (v : Spacetime3 → Vec3), (∀ i, MemLp (fun z ↦ v z i) 2 μS) →
      Integrable (fun z ↦ ‖v z‖ ^ 2 * w₁ z) μS := fun v hv ↦ by
    have heq : (fun z : Spacetime3 ↦ ‖v z‖ ^ 2 * w₁ z) =
        fun z ↦ ∑ i : Fin 3, v z i * v z i * w₁ z := funext fun z ↦ by
      rw [norm_sq_vec3, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_mul_bdd (hv i) (hv i) hw₁_cont.aestronglyMeasurable hw₁_bdd
  have hi_R2 : ∀ (v : Spacetime3 → Vec3) (q : Spacetime3 → ℝ),
      (∀ i, MemLp (fun z ↦ v z i) 2 μS) →
      (∀ j i, MemLp (fun z ↦ v z j * v z i) 2 μS) → MemLp q 2 μS →
      Integrable
        (fun z ↦ ⟪v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖v z‖ ^ 2 + 2 * q z)) μS :=
    fun v q hv hv2 hq ↦ by
      have heq : (fun z : Spacetime3 ↦
            ⟪v z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖v z‖ ^ 2 + 2 * q z)) =
          fun z ↦ (∑ j : Fin 3, ∑ i : Fin 3, (v z j * v z i) * v z i * w₂ j z) +
            2 * ∑ j : Fin 3, v z j * q z * w₂ j z := funext fun z ↦ by
        rw [inner_grad_eq_sum_fderiv, norm_sq_vec3, mul_add, Finset.sum_mul, Finset.sum_mul,
          Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w₂]; ring
        · exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w₂]; ring
      rw [heq]
      exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
        integrable_mul_bdd (hv2 j i) (hv i) (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)).add
        ((integrable_finsetSum _ fun j _ ↦
          integrable_mul_bdd (hv j) hq (hw₂_cont j).aestronglyMeasurable
            (hw₂_bdd j)).const_mul 2)
  have hi_R3 : ∀ k, Integrable (fun z ↦ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
      (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) μS := fun k ↦ by
    have heq : (fun z : Spacetime3 ↦ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
          (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) =
        fun z ↦ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z * φ z := funext fun z ↦ by
      simp only [mul_assoc, Finset.sum_mul]
    rw [heq]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_mul_bdd (hcomm_mem k i j) (hGk2_S k i j)
        hφ.1.continuous.aestronglyMeasurable hφ_bdd).const_mul 2
  have hi_R4 : ∀ k, Integrable (fun z ↦ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
      (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z) μS := fun k ↦
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_mul_bdd (hcomm_mem k i j) (huk2_S k i)
        (hw₂_cont j).aestronglyMeasurable (hw₂_bdd j)).const_mul 2
  have hRHS : Tendsto (fun k ↦ ∫ z in S,
        (‖u_k k z‖ ^ 2 * w₁ z +
          ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_k k z‖ ^ 2 + 2 * π_k k z) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z))) atTop
      (𝓝 (∫ z in S, (‖u z‖ ^ 2 * w₁ z +
        ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)))) := by
    have hsplit_k : ∀ k, (∫ z in S,
          (‖u_k k z‖ ^ 2 * w₁ z +
            ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_k k z‖ ^ 2 + 2 * π_k k z) +
            2 * (∑ i : Fin 3, ∑ j : Fin 3,
              (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z +
            2 * (∑ i : Fin 3, ∑ j : Fin 3,
              (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z))) =
        (∫ z in S, ‖u_k k z‖ ^ 2 * w₁ z) +
          (∫ z in S, ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
            (‖u_k k z‖ ^ 2 + 2 * π_k k z)) +
          (∫ z in S, 2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) +
          (∫ z in S, 2 * ∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z) := fun k ↦ by
      have ha1 := hi_R1 (u_k k) (huk2_S k)
      have ha2 := hi_R2 (u_k k) (π_k k) (huk2_S k) (huu2_S k) (hπk2_S k)
      have ha12 : Integrable (fun z ↦ ‖u_k k z‖ ^ 2 * w₁ z +
          ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ *
            (‖u_k k z‖ ^ 2 + 2 * π_k k z)) μS :=
        ha1.add ha2
      have ha123 : Integrable (fun z ↦ ‖u_k k z‖ ^ 2 * w₁ z +
          ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_k k z‖ ^ 2 + 2 * π_k k z) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z) μS :=
        ha12.add (hi_R3 k)
      rw [integral_add ha123 (hi_R4 k), integral_add ha12 (hi_R3 k), integral_add ha1 ha2]
    have hsplit_0 : (∫ z in S, (‖u z‖ ^ 2 * w₁ z +
          ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))) =
        (∫ z in S, ‖u z‖ ^ 2 * w₁ z) +
          (∫ z in S, ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)) :=
      integral_add (hi_R1 u hui2_S) (hi_R2 u π hui2_S hF2_S hπ2_S)
    simp_rw [hsplit_k, hsplit_0]
    simpa only [add_zero] using ((hR1.add hR2).add hR3).add hR4
  have hev_eq : (fun k ↦ (∫ x : Vec3, ‖u_k k (x, t)‖ ^ 2 * φ (x, t)) +
        2 * ∫ z in S, (∑ i : Fin 3, ∑ j : Fin 3, (G_k k i j z) ^ 2) * φ z) =ᶠ[atTop]
      fun k ↦ ∫ z in S,
        (‖u_k k z‖ ^ 2 * w₁ z +
          ⟪u_k k z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u_k k z‖ ^ 2 + 2 * π_k k z) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * G_k k i j z) * φ z +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            (F_k k i j z - u_k k z i * u_k k z j) * u_k k z i * w₂ j z)) := by
    have hrOut : Tendsto (fun k ↦ (stdBump (ns k)).rOut) atTop (𝓝 0) :=
      tendsto_stdBump_rOut.comp hns_mono.tendsto_atTop
    have h1 := hrOut.eventually (gt_mem_nhds hδ_pos)
    have h2 := hrOut.eventually (gt_mem_nhds (sub_pos.mpr ht.2))
    filter_upwards [h1, h2] with k hk1 hk2
    exact mollified_local_energy_identity hu2 hquad hG2 hπ2 hdiv hslice hG_slice hmom
      (stdBump (ns k)) hφ hδ_pos hδ ht hk1 hk2
  exact le_of_eq (tendsto_nhds_unique (hLHS.congr' hev_eq) hRHS)

/-- Pure-proof under standard Lean axioms of the Caffarelli–Kohn–Nirenberg / Serrin–Lions
$L^4_{t,x}$ suitability
theorem: every Leray–Hopf weak solution $u$ on $\mathbb{R}^3 \times (0, T)$ satisfying
$\|u\|^4 \in L^1(\mathbb{R}^3 \times (0, T))$ admits an associated Riesz pressure $\pi$ making
$(u, \pi)$ a suitable weak solution on $\mathbb{R}^3 \times (0, T)$. -/
public theorem ckn_lerayHopf_l4_suitable_proof {T : ℝ} {u₀ : Vec3 → Vec3}
    {u : Spacetime3 → Vec3}
    (hu : IsLerayHopfWeakSolution T u₀ u)
    (hl4 : IntegrableOn (fun z ↦ ‖u z‖ ^ 4) (univ ×ˢ Ioo 0 T) volume) :
    ∃ π : Spacetime3 → ℝ, IsSuitableWeakSolutionOn univ 0 T u π := by
  obtain ⟨hu2, hu4, _, hquad⟩ := memLp_slab_of_lerayHopf_l4 hu hl4
  obtain ⟨π, hπ_meas, hπ2, hπ_32, hπ_pair⟩ := exists_rieszPressure_of_lerayHopf_l4 hu hl4
  rw [isLerayHopfWeakSolution_def] at hu
  rcases hu with ⟨hT, _, _, hu_meas, hu_loc, hu_wcont, hdiv,
    E₀, G, hE₀, hslice, hG_meas, hG_int, hmom_sol, _⟩
  have hslice' : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      MemLp (fun x ↦ u (x, s)) 2 volume ∧
        HasWeakVelGradOn univ (fun x ↦ u (x, s)) (fun x ↦ G (x, s)) := by
    filter_upwards [hslice] with s hs using ⟨hs.1, hs.2.2⟩
  have hG2 : ∀ i j : Fin 3, MemLp (fun z ↦ G z i j) 2 (volume.restrict (univ ×ˢ Ioo 0 T)) :=
    fun i j ↦ by
      have hproj : Continuous (fun M : VelGrad3 ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      have hm : AEStronglyMeasurable (fun z ↦ G z i j) (volume.restrict (univ ×ˢ Ioo 0 T)) :=
        hproj.comp_aestronglyMeasurable hG_meas
      refine (memLp_two_iff_integrable_sq hm).mpr (hG_int.mono' (hm.pow 2) ?_)
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hG_slice : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ∀ i j : Fin 3, MemLp (fun x ↦ G (x, s) i j) 2 volume := by
    have hG_prod : Integrable (fun z : Spacetime3 ↦ velGradNormSq (G z))
        ((volume : Measure Vec3).prod ((volume : Measure ℝ).restrict (Ioo 0 T))) := by
      rw [← prod_restrict_slab T]; exact hG_int
    filter_upwards [hslice, hG_prod.prod_left_ae] with s hs hint i j
    have hmem := memLp_velGrad_of_hasWeakVelGradOn hs.2.2
      (by rwa [Measure.restrict_univ]) i j
    rwa [Measure.restrict_univ] at hmem
  have hmom : IsDistributionalMomentumOn univ 0 T u G π :=
    isDistributionalMomentumOn_of_rieszPressure hu2 hquad hG_meas hG_int hπ2 hdiv hslice'
      hmom_sol hπ_pair
  refine ⟨π, isOpen_univ, hT, hu_meas, hπ_meas, hπ_32, ?_, ?_, hdiv,
    E₀, G, hE₀, ?_, hG_meas, hG_int, hmom, fun φ hφ ↦ ?_⟩
  · intro t ht
    exact locallyIntegrableOn_univ.mpr (hu_loc t (Ioc_subset_Icc_self ht))
  · intro ψ hψ hψ_cs _
    simpa only [Measure.restrict_univ] using (hu_wcont ψ hψ hψ_cs).1.mono Ioc_subset_Icc_self
  · filter_upwards [hslice] with t ht
    simpa only [Measure.restrict_univ] using ht
  · exact ckn_local_energy_of_lerayHopf_l4 hu2 hu4 hquad hG2 hπ2 hdiv hslice' hG_slice hmom hφ

end IncompressibleNavierStokes

end
