module

public import PaperLib.Analysis.FourierRestriction.PentagonGeometry
public import Mathlib.Analysis.Convolution

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Dyadic Annulus Convolution Interpolation and Pentagon Bounds

`L^p → L^q` convolution estimates for dyadically localized kernels `K j : E → ℂ` on a
finite-dimensional real inner product space `E` of dimension `N` with curvature parameter
`1 ≤ k < N`, across the interpolation pentagon from `PentagonGeometry`.

## Main declarations

* `MeasureTheory.eLpNorm_dyadic_convolution_young_le`,
  `MeasureTheory.eLpNorm_dyadic_convolution_gammaRegion_le`,
  `MeasureTheory.eLpNorm_dyadic_convolution_gammaRegionDual_le`,
  `MeasureTheory.eLpNorm_dyadic_piece_pentagon_le`,
  `MeasureTheory.dyadic_pentagon_convolution_bound`, `MeasureTheory.dyadic_pentagon_clm`:
  Young, geometric-decay, finite-sum, and bounded limit operator bounds on the full pentagon.
* `MeasureTheory.eLpNorm_dyadic_convolution_selfDual_endpoint_le`,
  `MeasureTheory.eLpNorm_dyadic_convolution_conj_decay_le`,
  `MeasureTheory.exists_dyadic_tail_clm`: quantitative self-dual piece and tail decay estimates.
-/

@[expose] public section

namespace MeasureTheory

open Filter Topology
open scoped Convolution ENNReal NNReal

/-! ### Section 1: Dyadic convolution helpers and Young's inequality -/

private noncomputable def pentagonA (N k : ℕ) : ℝ := (2 * (N : ℝ) + 2 + k) / (2 * N * (k + 2))

private noncomputable def pentagonB (N k : ℕ) : ℝ :=
  3 / 2 - ((k : ℝ) + 1) / (2 * N) - ((k : ℝ) + 4) / (2 * (k + 2))

private lemma holderConjugate_inv_toReal_eq {r r' : ℝ≥0∞} (h : r.HolderConjugate r') :
    (r'⁻¹).toReal = 1 - (r⁻¹).toReal := by
  have hadd := congrArg ENNReal.toReal h.inv_add_inv_eq_one
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 h.ne_zero) (ENNReal.inv_ne_top.2 h.symm.ne_zero),
    ENNReal.toReal_one] at hadd; linarith

section DyadicOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ofReal_div_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ENNReal.ofReal (a / b))⁻¹ = ENNReal.ofReal (b / a) := by
  rw [← ENNReal.ofReal_inv_of_pos (div_pos ha hb), inv_div]

private lemma ofReal_two_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

private lemma norm_conv_le_mul_integral {K f : E → ℂ} {B : ℝ}
    (hK_bdd : ∀ x, ‖K x‖ ≤ B) (hf : Integrable f volume) (x : E) :
    ‖(K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x‖ ≤ B * ∫ t, ‖f t‖ ∂volume := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) ((hf.norm.comp_sub_left x).const_mul B)
    (ae_of_all _ fun t ↦ by
      dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK_bdd t) (norm_nonneg _))
    ).trans_eq ?_)
  rw [integral_const_mul, integral_sub_left_eq_self (fun t ↦ ‖f t‖)]

private lemma eLpNorm_dyadic_kernel_le {N k : ℕ} (hdim : Module.finrank ℝ E = N)
    {K : ℕ → E → ℂ} {C₁ : ℝ} (hK_meas : ∀ j, AEStronglyMeasurable (K j) volume)
    (hK_bound : ∀ j x, ‖K j x‖ ≤ C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2))
    (hK_supp : ∀ j x, (2 : ℝ) ^ (j + 1) < ‖x‖ → K j x = 0)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (j : ℕ) :
    eLpNorm (K j) r volume ≤
      ENNReal.ofReal (max C₁ 1 * max 1 (volume (Metric.closedBall (0 : E) 2)).toReal *
        (2 : ℝ) ^ ((j : ℝ) * (-(k : ℝ) / 2 + (N : ℝ) * (r⁻¹).toReal))) := by
  set C₁' : ℝ := max C₁ 1; set V : ℝ := max 1 (volume (Metric.closedBall (0 : E) 2)).toReal
  set s : Set E := Metric.closedBall (0 : E) ((2 : ℝ) ^ (j + 1))
  have hK_ind : s.indicator (K j) = K j := funext fun x ↦ by
    by_cases hx : x ∈ s
    · simp [hx]
    · rw [Set.indicator_of_notMem hx]
      exact (hK_supp j x (by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx)).symm
  have hvol_eq : volume s =
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * N)) * volume (Metric.closedBall (0 : E) 2) := by
    have hball := Measure.addHaar_closedBall_mul_of_pos (volume : Measure E) (0 : E)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) 2
    rw [hdim] at hball
    simpa [s, pow_succ, show ((2 : ℝ) ^ j) ^ N = (2 : ℝ) ^ ((j : ℝ) * N) by
      rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]] using hball
  have hr_inv_nn : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
  have hV_rpow : (volume (Metric.closedBall (0 : E) 2)) ^ (r⁻¹).toReal ≤ ENNReal.ofReal V := by
    rw [← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr_inv_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases ha : (volume (Metric.closedBall (0 : E) 2)).toReal ≤ 1
    · exact (Real.rpow_le_one ENNReal.toReal_nonneg ha hr_inv_nn).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha)
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ENNReal.inv_le_one.2 hr))).trans
        (by rw [Real.rpow_one]; exact le_max_right _ _)
  have htop_le : eLpNorm (K j) ∞ (volume.restrict s) ≤
      ENNReal.ofReal (C₁' * (2 : ℝ) ^ (-(j : ℝ) * k / 2)) := by
    rw [eLpNorm_exponent_top (hK_meas j).restrict]
    exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦
      (hK_bound j x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hC₁' : 0 < C₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  calc eLpNorm (K j) r volume
      = eLpNorm (K j) r (volume.restrict s) := by
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
            hK_ind]
    _ ≤ eLpNorm (K j) ∞ (volume.restrict s) *
          (volume.restrict s Set.univ) ^ (1 / r.toReal - 1 / (∞ : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top (hK_meas j).restrict
    _ ≤ ENNReal.ofReal (C₁' * (2 : ℝ) ^ (-(j : ℝ) * k / 2)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * N * (r⁻¹).toReal)) * ENNReal.ofReal V) := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_top, div_zero, sub_zero, one_div,
          ← ENNReal.toReal_inv, hvol_eq, ENNReal.mul_rpow_of_nonneg _ _ hr_inv_nn,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_inv_nn, ← Real.rpow_mul two_pos.le]
        gcongr
    _ = ENNReal.ofReal (C₁' * V *
          (2 : ℝ) ^ ((j : ℝ) * (-(k : ℝ) / 2 + (N : ℝ) * (r⁻¹).toReal))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show (j : ℝ) * (-(k : ℝ) / 2 + (N : ℝ) * (r⁻¹).toReal) =
          -(j : ℝ) * k / 2 + (j : ℝ) * N * (r⁻¹).toReal by ring, Real.rpow_add two_pos]; ring

/-- **Young dyadic convolution bound**: for dyadic kernels `K j` with pointwise decay
`C₁ * 2 ^ (-j * k / 2)` supported in the ball of radius `2 ^ (j + 1)`, there exists a constant
`C > 0` (independent of `j`, `p₀`, `q₀`, and `f`) such that for all `1 ≤ p₀ ≤ q₀ ≤ ∞` and all
`AEStronglyMeasurable` `f : E → ℂ`,
`‖K j ⋆ f‖_{q₀} ≤ C * 2 ^ (j * (-k/2 + N + N/q₀ - N/p₀)) * ‖f‖_{p₀}`. -/
theorem eLpNorm_dyadic_convolution_young_le {N k : ℕ} (hdim : Module.finrank ℝ E = N)
    {K : ℕ → E → ℂ} {C₁ : ℝ} (hK_meas : ∀ j, AEStronglyMeasurable (K j) volume)
    (hK_bound : ∀ j x, ‖K j x‖ ≤ C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2))
    (hK_supp : ∀ j x, (2 : ℝ) ^ (j + 1) < ‖x‖ → K j x = 0) :
    ∃ C > 0, ∀ (j : ℕ) {p₀ q₀ : ℝ≥0∞}, 1 ≤ p₀ → p₀ ≤ q₀ →
      ∀ {f : E → ℂ}, AEStronglyMeasurable f volume →
        eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q₀ volume ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) *
            (-(k : ℝ) / 2 + (N : ℝ) + (N : ℝ) * (q₀⁻¹).toReal - (N : ℝ) * (p₀⁻¹).toReal))) *
            eLpNorm f p₀ volume := by
  refine ⟨max C₁ 1 * max 1 (volume (Metric.closedBall (0 : E) 2)).toReal,
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun j p₀ q₀ hp1 hpq f hf ↦ ?_⟩
  have hp_inv_le : p₀⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp1
  have hqp_inv : q₀⁻¹ ≤ p₀⁻¹ := ENNReal.inv_le_inv.2 hpq
  set r : ℝ≥0∞ := (1 - p₀⁻¹ + q₀⁻¹)⁻¹
  have hr1 : 1 ≤ r := ENNReal.inv_le_one.1 (by
    rw [inv_inv]; exact (add_le_add_right hqp_inv _).trans_eq (tsub_add_cancel_of_le hp_inv_le))
  have hrp : r⁻¹ + p₀⁻¹ = 1 + q₀⁻¹ := by
    rw [inv_inv, add_right_comm, tsub_add_cancel_of_le hp_inv_le]
  have hrinv_toReal : (r⁻¹).toReal = 1 + (q₀⁻¹).toReal - (p₀⁻¹).toReal := by
    rw [inv_inv, ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hqp_inv.trans hp_inv_le)),
      ENNReal.toReal_sub_of_le hp_inv_le ENNReal.one_ne_top, ENNReal.toReal_one]; ring
  have hker := eLpNorm_dyadic_kernel_le hdim hK_meas hK_bound hK_supp hr1 j
  rw [hrinv_toReal, show -(k : ℝ) / 2 + (N : ℝ) * (1 + (q₀⁻¹).toReal - (p₀⁻¹).toReal) =
    -(k : ℝ) / 2 + (N : ℝ) + (N : ℝ) * (q₀⁻¹).toReal - (N : ℝ) * (p₀⁻¹).toReal by ring] at hker
  have hmul_le : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  calc eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q₀ volume
      ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (K j) r volume * eLpNorm f p₀ volume :=
        eLpNorm_convolution_le_of_inv_add_inv_eq (μ := (volume : Measure E))
          (ContinuousLinearMap.mul ℂ ℂ) hr1 hp1 hrp (hK_meas j) hf
    _ ≤ 1 * ENNReal.ofReal _ * eLpNorm f p₀ volume := by gcongr
    _ = _ := by rw [one_mul]

private lemma exists_linearMap_conv_of_bdd {K : E → ℂ} {B : ℝ}
    (hK_meas : AEStronglyMeasurable K volume) (hK_bdd : ∀ x, ‖K x‖ ≤ B) :
    ∃ U : SimpleFunc E ℂ →ₗ[ℂ] (E →ₘ[volume] ℂ),
      ∀ f : SimpleFunc E ℂ, Integrable f volume →
        ⇑(U f) =ᵐ[volume] K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let S : Submodule ℂ (SimpleFunc E ℂ) :=
    { carrier := {f | Integrable f volume}, add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := integrable_zero E ℂ volume, smul_mem' := fun c _ hf ↦ hf.smul c }
  have hce : ∀ f : S, ConvolutionExists K f.1 L volume := fun f ↦
    convolutionExists_of_ae_norm_le_of_integrable L hK_meas (ae_of_all _ hK_bdd) f.2
  let T₀ : S →ₗ[ℂ] (E →ₘ[volume] ℂ) :=
    { toFun := fun f ↦ AEEqFun.mk (K ⋆[L, volume] f.1)
        (hK_meas.convolution L f.1.aestronglyMeasurable)
      map_add' := fun a b ↦ AEEqFun.ext <| by
        filter_upwards [AEEqFun.coeFn_mk (K ⋆[L, volume] (a + b : S).1) _,
          AEEqFun.coeFn_add (AEEqFun.mk (K ⋆[L, volume] a.1) _)
            (AEEqFun.mk (K ⋆[L, volume] b.1) _),
          AEEqFun.coeFn_mk (K ⋆[L, volume] a.1) _,
          AEEqFun.coeFn_mk (K ⋆[L, volume] b.1) _] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [convolution_def, L, ContinuousLinearMap.mul_apply',
          show ∀ y, (a + b : S).1 y = a.1 y + b.1 y from fun _ ↦ rfl, mul_add]
        exact integral_add (hce a x) (hce b x)
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply]; apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_mk (K ⋆[L, volume] (c • a : S).1) _,
          AEEqFun.coeFn_smul c (AEEqFun.mk (K ⋆[L, volume] a.1) _),
          AEEqFun.coeFn_mk (K ⋆[L, volume] a.1) _] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        simp only [convolution_def, L, ContinuousLinearMap.mul_apply',
          show ∀ y, (c • a : S).1 y = c * a.1 y from fun _ ↦ rfl, smul_eq_mul,
          mul_left_comm, integral_const_mul] }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun f hf ↦ by
    have hUf : U f = T₀ ⟨f, hf⟩ := LinearMap.congr_fun hU ⟨f, hf⟩
    rw [hUf]; exact AEEqFun.coeFn_mk _ _⟩

private lemma eLpNorm_conv_interp_exp_le {K : E → ℂ} {B : ℝ}
    (hK_meas : AEStronglyMeasurable K volume) (hK_bdd : ∀ x, ‖K x‖ ≤ B)
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hp₀1 : 1 ≤ p₀) (hp₀_top : p₀ ≠ ∞)
    (hp₁1 : 1 ≤ p₁) (hp₁_top : p₁ ≠ ∞) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {C₀ C₁ e₀ e₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (j : ℕ)
    (h₀ : ∀ f : SimpleFunc E ℂ, MemLp f p₀ volume →
      eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q₀ volume ≤
        ENNReal.ofReal (C₀ * (2 : ℝ) ^ ((j : ℝ) * e₀)) * eLpNorm f p₀ volume)
    (h₁ : ∀ f : SimpleFunc E ℂ, MemLp f p₁ volume →
      eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q₁ volume ≤
        ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((j : ℝ) * e₁)) * eLpNorm f p₁ volume)
    (f : SimpleFunc E ℂ) :
    eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤
      ENNReal.ofReal (C₀ ^ (1 - θ) * C₁ ^ θ *
        (2 : ℝ) ^ ((j : ℝ) * ((1 - θ) * e₀ + θ * e₁))) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 :=
    (zero_lt_one.trans_le (TauCeti.one_le_of_inv_eq hp₀1 hp₁1 (Set.Ioo_subset_Icc_self hθ) hp)).ne'
  have hp_top : p ≠ ∞ := fun hptop ↦ hp₀_top ((TauCeti.eq_top_iff_of_inv_eq hθ hp).1 hptop).1
  by_cases hfp : MemLp f p volume
  · obtain ⟨U, hU⟩ := exists_linearMap_conv_of_bdd hK_meas hK_bdd
    have hU_of : ∀ {r s : ℝ≥0∞} (M : ℝ≥0), 1 ≤ r → r ≠ ∞ → 0 < M →
        (∀ g : SimpleFunc E ℂ, MemLp g r volume →
          eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) s volume ≤
            ENNReal.ofReal (M : ℝ) * eLpNorm g r volume) →
        ∀ g : SimpleFunc E ℂ, eLpNorm (U g) s volume ≤ (M : ℝ≥0∞) * eLpNorm g r volume := by
      intro r s M hr1 hr_top hM hb g; have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
      by_cases hg : MemLp g r volume
      · rw [eLpNorm_congr_ae (hU g ((SimpleFunc.memLp_iff_integrable hr0 hr_top).1 hg)),
          ← ENNReal.ofReal_coe_nnreal]; exact hb g hg
      · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp hr0 hr_top hg,
          ENNReal.mul_top (ENNReal.coe_ne_zero.2 hM.ne')]; exact le_top
    let M₀ : ℝ≥0 := ⟨C₀ * (2 : ℝ) ^ ((j : ℝ) * e₀), by positivity⟩
    let M₁ : ℝ≥0 := ⟨C₁ * (2 : ℝ) ^ ((j : ℝ) * e₁), by positivity⟩
    have hRT := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hθ hp hq
      (hU_of M₀ hp₀1 hp₀_top (by exact_mod_cast show (0 : ℝ) < C₀ * _ by positivity) h₀)
      (hU_of M₁ hp₁1 hp₁_top (by exact_mod_cast show (0 : ℝ) < C₁ * _ by positivity) h₁) f
    rw [eLpNorm_congr_ae (hU f ((SimpleFunc.memLp_iff_integrable hp0 hp_top).1 hfp))] at hRT
    refine hRT.trans_eq ?_; congr 1; rw [← ENNReal.ofReal_coe_nnreal]; congr 1
    rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    change (C₀ * (2 : ℝ) ^ ((j : ℝ) * e₀)) ^ (1 - θ) * (C₁ * (2 : ℝ) ^ ((j : ℝ) * e₁)) ^ θ = _
    rw [Real.mul_rpow hC₀.le (by positivity), Real.mul_rpow hC₁.le (by positivity),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
      show (j : ℝ) * ((1 - θ) * e₀ + θ * e₁) =
        (j : ℝ) * e₀ * (1 - θ) + (j : ℝ) * e₁ * θ by ring, Real.rpow_add two_pos]; ring
  · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp hp0 hp_top hfp,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top

private lemma eLpNorm_conv_dual_ofReal_le {K : E → ℂ} {B : ℝ}
    (hK_meas : AEStronglyMeasurable K volume) (hK_bdd : ∀ x, ‖K x‖ ≤ B)
    {p p' q q' : ℝ≥0∞} [hp : p.HolderConjugate p'] [hq : q.HolderConjugate q']
    (hp_top : p ≠ ∞) (hq'_top : q' ≠ ∞) {C : ℝ} (hC : 0 < C)
    (hdual : ∀ g : SimpleFunc E ℂ, MemLp g q' volume →
      eLpNorm ((fun x ↦ star (K (-x))) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) p' volume ≤
        ENNReal.ofReal C * eLpNorm g q' volume)
    (hmem : ∀ f : SimpleFunc E ℂ, MemLp f p volume →
      MemLp (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume)
    (f : SimpleFunc E ℂ) :
    eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤
      ENNReal.ofReal C * eLpNorm f p volume := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  by_cases hfp : MemLp f p volume
  · have hf_int : Integrable f volume := (SimpleFunc.memLp_iff_integrable hp.ne_zero hp_top).1 hfp
    refine (hmem f hfp).eLpNorm_le_of_forall_enorm_integral_mul_le (q' := q') fun g hg ↦ ?_
    have hg_int : Integrable g volume :=
      (SimpleFunc.memLp_iff_integrable hq.symm.ne_zero hq'_top).1 hg
    have hKstar_meas : AEStronglyMeasurable (fun s ↦ star (K (-s))) volume :=
      continuous_star.comp_aestronglyMeasurable
        (hK_meas.comp_measurePreserving (Measure.measurePreserving_neg volume))
    have hmeas_sub : AEStronglyMeasurable (fun z : E × E ↦ f (z.1 - z.2)) (volume.prod volume) :=
      f.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have hprod_int : Integrable (fun z : E × E ↦ K z.2 * f (z.1 - z.2) * g z.1)
        (volume.prod volume) := by
      refine (((integrable_prod_iff (hmeas_sub.norm.mul g.aestronglyMeasurable.norm.comp_fst)).2
        ⟨ae_of_all _ fun x ↦ (hf_int.norm.comp_sub_left x).mul_const ‖g x‖, by
          convert hg_int.norm.const_mul (∫ t, ‖f t‖ ∂volume) using 1; ext x
          simp only [Pi.mul_apply]
          rw [integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (by positivity)),
            integral_mul_const, integral_sub_left_eq_self (fun t ↦ ‖f t‖)]⟩).const_mul B).mono'
        ((hK_meas.comp_snd.mul hmeas_sub).mul g.aestronglyMeasurable.comp_fst)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hK_bdd z.2) (by positivity))
    have hmeas_add : AEStronglyMeasurable (fun z : E × E ↦ g (z.2 + z.1)) (volume.prod volume) :=
      g.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((quasiMeasurePreserving_add volume volume).comp
          Measure.measurePreserving_swap.quasiMeasurePreserving)
    have hprod2 : Integrable (fun z : E × E ↦ K z.1 * f z.2 * g (z.2 + z.1))
        (volume.prod volume) := by
      refine (((integrable_prod_iff' (f.aestronglyMeasurable.norm.comp_snd.mul hmeas_add.norm)).2
        ⟨ae_of_all _ fun u ↦ (hg_int.norm.comp_add_left u).const_mul ‖f u‖, by
          convert hf_int.norm.mul_const (∫ t, ‖g t‖ ∂volume) using 1; ext u
          simp only [Pi.mul_apply]
          rw [integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (by positivity)),
            integral_const_mul, integral_add_left_eq_self (fun t ↦ ‖g t‖)]⟩).const_mul B).mono'
        ((hK_meas.comp_fst.mul f.aestronglyMeasurable.comp_snd).mul hmeas_add)
        (ae_of_all _ fun z ↦ by
          rw [norm_mul, norm_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hK_bdd z.1) (by positivity))
    have hfub : ∫ x, (K ⋆[L, volume] f) x * g x ∂volume =
        ∫ u, f u * star (((fun s ↦ star (K (-s))) ⋆[L, volume] (g.map star)) u) ∂volume := by
      calc ∫ x, (K ⋆[L, volume] f) x * g x ∂volume
          = ∫ x, ∫ t, K t * f (x - t) * g x ∂volume ∂volume :=
              integral_congr_ae (ae_of_all _ fun _ ↦ by
                simp only [convolution_def, L, ContinuousLinearMap.mul_apply', integral_mul_const])
        _ = ∫ t, ∫ x, K t * f (x - t) * g x ∂volume ∂volume := integral_integral_swap hprod_int
        _ = ∫ t, ∫ u, K t * f u * g (u + t) ∂volume ∂volume :=
              integral_congr_ae (ae_of_all _ fun t ↦ by
                simpa [sub_eq_add_neg, add_sub_cancel_right] using
                  (integral_add_right_eq_self (μ := volume)
                    (fun x ↦ K t * f (x - t) * g x) t).symm)
        _ = ∫ u, ∫ t, K t * f u * g (u + t) ∂volume ∂volume := integral_integral_swap hprod2
        _ = _ := integral_congr_ae (ae_of_all _ fun u ↦ by
              dsimp only
              have hneg : ∫ t, K t * f u * g (u + t) ∂volume =
                  f u * ∫ s, K (-s) * g (u - s) ∂volume := by
                rw [← integral_const_mul]
                simpa [sub_eq_add_neg, mul_left_comm, mul_comm] using
                  (integral_neg_eq_self (μ := volume) (fun t ↦ f u * (K t * g (u + t)))).symm
              rw [hneg]; congr 1; rw [convolution_def, Complex.star_def, ← integral_conj]
              exact integral_congr_ae (ae_of_all _ fun _ ↦ by
                simp [L, ContinuousLinearMap.mul_apply', SimpleFunc.map_apply]))
    have hgstar_norm : eLpNorm (g.map star) q' volume = eLpNorm g q' volume :=
      eLpNorm_congr_norm_ae (g.map star).aestronglyMeasurable g.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by simp [SimpleFunc.map_apply])
    have hconv_meas := hKstar_meas.convolution L (g.map star).aestronglyMeasurable
    rw [hfub]
    refine (TauCeti.enorm_integral_mul_le (p := p) (q := p')).trans ?_
    rw [eLpNorm_congr_norm_ae (continuous_star.comp_aestronglyMeasurable hconv_meas) hconv_meas
      (ae_of_all _ fun _ ↦ norm_star _)]
    calc eLpNorm f p volume * eLpNorm ((fun s ↦ star (K (-s))) ⋆[L, volume] (g.map star)) p' volume
        ≤ eLpNorm f p volume * (ENNReal.ofReal C * eLpNorm (g.map star) q' volume) := by
          gcongr; exact hdual (g.map star) (by rw [memLp_iff, hgstar_norm]; exact hg.eLpNorm_lt_top)
      _ = ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q' volume := by rw [hgstar_norm]; ring
  · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp hp.ne_zero hp_top hfp,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']; exact le_top

private lemma exists_conv_clm {K : E → ℂ} {B : ℝ}
    (hK_meas : AEStronglyMeasurable K volume) (hK_bdd : ∀ x, ‖K x‖ ≤ B)
    {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] (hp_top : p ≠ ∞) {M : ℝ≥0}
    (hbound : ∀ f : SimpleFunc E ℂ, MemLp f p volume →
      eLpNorm (K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤ M * eLpNorm f p volume) :
    ∃ T : Lp ℂ p volume →L[ℂ] Lp ℂ q volume,
      ‖T‖ ≤ M ∧
      ∀ (f : E → ℂ) (_ : Integrable f volume) (hfp : MemLp f p volume),
        (T (hfp.toLp f) : E → ℂ) =ᵐ[volume] K ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hce : ∀ {g : E → ℂ}, Integrable g volume → ConvolutionExists K g L volume := fun hg ↦
    convolutionExists_of_ae_norm_le_of_integrable L hK_meas (ae_of_all _ hK_bdd) hg
  have hconv_ae : ∀ {f₁ f₂ : E → ℂ}, f₁ =ᵐ[volume] f₂ →
      ∀ x, (K ⋆[L, volume] f₁) x = (K ⋆[L, volume] f₂) x := fun {f₁ f₂} h x ↦ by
    simp only [convolution_def, L, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp h]
      with t ht; change f₁ (x - t) = f₂ (x - t) at ht; rw [ht]
  let S : Submodule ℂ (Lp ℂ p (volume : Measure E)) :=
    { carrier := {f | f ∈ Lp.simpleFunc ℂ p (volume : Measure E)}
      zero_mem' := (Lp.simpleFunc ℂ p (volume : Measure E)).zero_mem
      add_mem' := fun ha hb ↦ (Lp.simpleFunc ℂ p (volume : Measure E)).add_mem ha hb
      smul_mem' := fun c f ⟨s, hs⟩ ↦ ⟨c • s, by
        change AEEqFun.mk ⇑(c • s) _ = c • (f : E →ₘ[volume] ℂ)
        rw [← hs]; apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_mk (⇑(c • s)) _,
          AEEqFun.coeFn_smul c (AEEqFun.mk (⇑s) s.aestronglyMeasurable),
          AEEqFun.coeFn_mk (⇑s) _] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]; rfl⟩ }
  have ha_int : ∀ a : S, Integrable (a.1 : E → ℂ) volume := fun a ↦
    ((SimpleFunc.memLp_iff_integrable hp0 hp_top).1
      (Lp.simpleFunc.memLp ⟨a.1, a.2⟩)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨a.1, a.2⟩)
  have hbound_S : ∀ a : S,
      eLpNorm (K ⋆[L, volume] (a.1 : E → ℂ)) q volume ≤ M * eLpNorm (a.1 : E → ℂ) p volume :=
    fun a ↦ by
      have hsf := Lp.simpleFunc.toSimpleFunc_eq_toFun (⟨a.1, a.2⟩ : Lp.simpleFunc ℂ p volume)
      rw [eLpNorm_congr_ae (ae_of_all _ (hconv_ae hsf.symm)), eLpNorm_congr_ae hsf.symm]
      exact hbound _ (Lp.simpleFunc.memLp ⟨a.1, a.2⟩)
  have hmemS : ∀ a : S, MemLp (K ⋆[L, volume] (a.1 : E → ℂ)) q volume := fun a ↦
    (hbound_S a).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp a.1).eLpNorm_lt_top)
  let T₀ : S →ₗ[ℂ] Lp ℂ q volume :=
    { toFun := fun a ↦ (hmemS a).toLp (K ⋆[L, volume] (a.1 : E → ℂ))
      map_add' := fun a b ↦ Lp.ext <| by
        filter_upwards [(hmemS (a + b)).coeFn_toLp, (hmemS a).coeFn_toLp, (hmemS b).coeFn_toLp,
          Lp.coeFn_add ((hmemS a).toLp _) ((hmemS b).toLp _)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        change (K ⋆[L, volume] ((a.1 + b.1 : Lp ℂ p volume) : E → ℂ)) x = _
        rw [hconv_ae (Lp.coeFn_add a.1 b.1) x]
        simp only [convolution_def, L, ContinuousLinearMap.mul_apply', Pi.add_apply, mul_add]
        exact integral_add (hce (ha_int a) x) (hce (ha_int b) x)
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply]; apply Lp.ext
        filter_upwards [(hmemS (c • a)).coeFn_toLp, (hmemS a).coeFn_toLp,
          Lp.coeFn_smul c ((hmemS a).toLp _)] with x h1 h2 h3
        rw [h1, h3, Pi.smul_apply, h2]
        change (K ⋆[L, volume] ((c • a.1 : Lp ℂ p volume) : E → ℂ)) x = _
        rw [hconv_ae (Lp.coeFn_smul c a.1) x]
        simp only [convolution_def, L, ContinuousLinearMap.mul_apply', Pi.smul_apply, smul_eq_mul,
          mul_left_comm, integral_const_mul] }
  have hT₀_norm : ∀ a : S, ‖T₀ a‖ ≤ (M : ℝ) * ‖a‖ := fun a ↦ by
    change ‖(hmemS a).toLp _‖ ≤ (M : ℝ) * ‖(a.1 : Lp ℂ p volume)‖
    rw [Lp.norm_toLp, Lp.norm_def]
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp a.1).eLpNorm_ne_top) (hbound_S a)
  have hS_dense : DenseRange S.subtype :=
    denseRange_subtype_val.2 (Lp.simpleFunc.dense (E := ℂ) (p := p) (μ := volume) hp_top)
  set T := T₀.extendOfNorm S.subtype
  refine ⟨T, LinearMap.opNorm_extendOfNorm_le hS_dense M.2 hT₀_norm, fun f hf1 hfp ↦ ?_⟩
  have hfm := hfp.aestronglyMeasurable; set φ := hfm.mk f
  have hφ : Measurable φ := hfm.stronglyMeasurable_mk.measurable
  have := hfm.stronglyMeasurable_mk.separableSpace_range_union_singleton (b := 0)
  have hfφ : f =ᵐ[volume] φ := hfm.ae_eq_mk
  have hφ1 : MemLp φ 1 volume := (memLp_one_iff_integrable.2 hf1).ae_eq hfφ
  have hφp : MemLp φ p volume := hfp.ae_eq hfφ
  set g : ℕ → SimpleFunc E ℂ := fun n ↦ SimpleFunc.approxOn φ hφ (Set.range φ ∪ {0}) 0 (by simp) n
  have hgp : ∀ n, MemLp (g n) p volume := SimpleFunc.memLp_approxOn_range hφ hφp
  have hT_gn : ∀ n, (T ((hgp n).toLp (g n)) : E → ℂ) =ᵐ[volume] K ⋆[L, volume] g n := fun n ↦ by
    have hgnS : (hgp n).toLp (g n) ∈ S := ⟨g n, rfl⟩
    have hEq : T ((hgp n).toLp (g n)) = T₀ ⟨(hgp n).toLp (g n), hgnS⟩ :=
      T₀.extendOfNorm_eq (e := S.subtype) hS_dense ⟨(M : ℝ), hT₀_norm⟩ ⟨(hgp n).toLp (g n), hgnS⟩
    rw [hEq]
    filter_upwards [(hmemS ⟨(hgp n).toLp (g n), hgnS⟩).coeFn_toLp] with x hx
    exact hx.trans (hconv_ae (hgp n).coeFn_toLp x)
  have hTendsto_Lp : Tendsto (fun n ↦ T ((hgp n).toLp (g n))) atTop (𝓝 (T (hfp.toLp f))) := by
    rw [show hfp.toLp f = hφp.toLp φ from
      Lp.ext (hfp.coeFn_toLp.trans (hfφ.trans hφp.coeFn_toLp.symm))]
    exact (T.continuous.tendsto _).comp (SimpleFunc.tendsto_approxOn_range_Lp hp_top hφ hφp)
  obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hTendsto_Lp).exists_seq_tendsto_ae
  have hconv_pt : ∀ x, Tendsto (fun n ↦ (K ⋆[L, volume] g n) x) atTop
      (𝓝 ((K ⋆[L, volume] f) x)) := fun x ↦ by
    rw [hconv_ae hfφ x, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      have h1 := SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm ENNReal.one_ne_top hφ
        hφ1.eLpNorm_lt_top
      simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1).const_mul B)
    have hgn1 : Integrable (g n) volume := (SimpleFunc.memLp_iff_integrable hp0 hp_top).1 (hgp n)
    have hdiff1 : Integrable (⇑(g n) - φ) volume := hgn1.sub (memLp_one_iff_integrable.1 hφ1)
    rw [show (K ⋆[L, volume] g n) x - (K ⋆[L, volume] φ) x = (K ⋆[L, volume] (⇑(g n) - φ)) x by
      rw [convolution_def, convolution_def, convolution_def,
        ← integral_sub (hce hgn1 x) (hce (memLp_one_iff_integrable.1 hφ1) x)]
      congr 1; ext t; simp only [L, ContinuousLinearMap.mul_apply', Pi.sub_apply]; ring]
    refine (norm_conv_le_mul_integral hK_bdd hdiff1 x).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hdiff1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hdiff1.aestronglyMeasurable
  filter_upwards [hae_lim, ae_all_iff.2 hT_gn] with x hx1 hx2
  exact tendsto_nhds_unique (f := fun m ↦ (K ⋆[L, volume] g (ns m)) x)
    (by simpa only [hx2] using hx1) ((hconv_pt x).comp hns.tendsto_atTop)

private lemma exists_dyadic_series_clm {K : ℕ → E → ℂ} {B : ℕ → ℝ}
    (hK_meas : ∀ j, AEStronglyMeasurable (K j) volume)
    (hK_bdd : ∀ j x, ‖K j x‖ ≤ B j) (hB_sum : Summable B)
    {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] (hp_top : p ≠ ∞)
    {M : ℕ → ℝ≥0} (hM_sum : Summable (fun j ↦ (M j : ℝ)))
    (hbound : ∀ j (f : SimpleFunc E ℂ), MemLp f p volume →
      eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤ M j * eLpNorm f p volume) :
    ∃ T : Lp ℂ p volume →L[ℂ] Lp ℂ q volume,
      ‖T‖ ≤ ∑' j, (M j : ℝ) ∧
      ∀ (f : E → ℂ) (_ : Integrable f volume) (hfp : MemLp f p volume),
        (T (hfp.toLp f) : E → ℂ) =ᵐ[volume]
          (fun x ↦ ∑' j, K j x) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  choose Tj hTj_norm hTj_ae using
    fun j ↦ exists_conv_clm (hK_meas j) (hK_bdd j) hp_top (hbound j)
  have hT_norm_sum : Summable (fun j ↦ ‖Tj j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hTj_norm hM_sum
  refine ⟨∑' j, Tj j,
    (norm_tsum_le_tsum_norm hT_norm_sum).trans (hT_norm_sum.tsum_le_tsum hTj_norm hM_sum),
    fun f hf1 hfp ↦ ?_⟩
  have hTendsto_Lp : Tendsto (fun n ↦ (∑ j ∈ Finset.range n, Tj j) (hfp.toLp f))
      atTop (𝓝 ((∑' j, Tj j) (hfp.toLp f))) :=
    ((ContinuousLinearMap.apply ℂ (Lp ℂ q volume) (hfp.toLp f)).continuous.tendsto _).comp
      hT_norm_sum.of_norm.hasSum.tendsto_sum_nat
  obtain ⟨ns, hns, hae_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hTendsto_Lp).exists_seq_tendsto_ae
  have hsum_ae : ∀ n, ((∑ j ∈ Finset.range n, Tj j) (hfp.toLp f) : E → ℂ) =ᵐ[volume]
      fun x ↦ ∑ j ∈ Finset.range n, (K j ⋆[L, volume] f) x := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_apply]; exact Lp.coeFn_zero ℂ q volume
    | succ n ih =>
      rw [Finset.sum_range_succ, add_apply]
      filter_upwards [Lp.coeFn_add ((∑ j ∈ Finset.range n, Tj j) (hfp.toLp f))
        (Tj n (hfp.toLp f)), ih, hTj_ae n f hf1 hfp] with x hx1 hx2 hx3
      rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_range_succ]
  have htsum_eq : ∀ x, HasSum (fun j ↦ (K j ⋆[L, volume] f) x)
      (((fun y ↦ ∑' j, K j y) ⋆[L, volume] f) x) := fun x ↦ by
    have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ (norm_nonneg (K j 0)).trans (hK_bdd j 0)
    have hint_tsum := integral_tsum (μ := volume) (f := fun j t ↦ K j t * f (x - t))
      (fun j ↦ (hK_meas j).mul (hf1.aestronglyMeasurable.comp_measurePreserving
        (volume.measurePreserving_sub_left x))) ?_
    · rw [show (fun t ↦ ∑' j, K j t * f (x - t)) = fun t ↦ (∑' j, K j t) * f (x - t) by
        ext t; exact tsum_mul_right] at hint_tsum
      rw [show ((fun y ↦ ∑' j, K j y) ⋆[L, volume] f) x = ∑' j, (K j ⋆[L, volume] f) x by
        simpa only [convolution_def, L, ContinuousLinearMap.mul_apply'] using hint_tsum]
      exact (Summable.of_norm_bounded (hB_sum.mul_right (∫ t, ‖f t‖ ∂volume))
        fun j ↦ norm_conv_le_mul_integral (hK_bdd j) hf1 x).hasSum
    · have hle : ∑' j, ∫⁻ t, ‖K j t * f (x - t)‖ₑ ∂volume ≤
          (∑' j, ENNReal.ofReal (B j)) * ∫⁻ t, ‖f t‖ₑ ∂volume := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun j ↦ ?_
        rw [← (volume.measurePreserving_sub_left x).lintegral_comp_emb
          (measurableEmbedding_subLeft x) (fun t ↦ ‖f t‖ₑ),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun t ↦ by
          rw [eNorm_mul, ← ofReal_norm]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hK_bdd j t)) bot_le
      refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hf1.2)).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg hB_nn hB_sum]; exact ENNReal.ofReal_lt_top
  filter_upwards [hae_lim, ae_all_iff.2 hsum_ae] with x hx1 hx2
  exact tendsto_nhds_unique (f := fun m ↦ ∑ j ∈ Finset.range (ns m), (K j ⋆[L, volume] f) x)
    (by simpa only [hx2] using hx1) ((htsum_eq x).tendsto_sum_nat.comp hns.tendsto_atTop)

/-! ### Section 2: Geometric decay on `GammaRegion`, `GammaRegionDual`, and the full pentagon -/

/-- **Geometric decay on `GammaRegion`**: for any `(p, q) ∈ [1, ∞]^2` with
`(1/p, 1/q) ∈ GammaRegion N k`, interpolating Young's dyadic bound with the `L^d → L^2` estimate
(`d = 2(k + 2)/(k + 4)`) yields `C > 0` and `δ > 0` such that
`‖K j ⋆ f‖_q ≤ C * 2 ^ (-δ * j) * ‖f‖_p` for all `j : ℕ` and all simple `f ∈ L^p`. -/
theorem eLpNorm_dyadic_convolution_gammaRegion_le {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    (hdim : Module.finrank ℝ E = N) {K : ℕ → E → ℂ} {C₁ C₂ : ℝ}
    (hK_meas : ∀ j, AEStronglyMeasurable (K j) volume)
    (hK_bound : ∀ j x, ‖K j x‖ ≤ C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2))
    (hK_supp : ∀ j x, (2 : ℝ) ^ (j + 1) < ‖x‖ → K j x = 0)
    (hK_L2 : ∀ (j : ℕ) (f : SimpleFunc E ℂ),
      MemLp f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume →
      eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) 2 volume ≤
        ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((j : ℝ) / 2)) *
          eLpNorm f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hG : GammaRegion N k (p⁻¹).toReal (q⁻¹).toReal) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (j : ℕ) (f : SimpleFunc E ℂ), MemLp f p volume →
      eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-δ * (j : ℝ))) * eLpNorm f p volume := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (zero_lt_one.trans (hk1.trans_lt hkN))
  obtain ⟨CY, hCY, hYoung⟩ := eLpNorm_dyadic_convolution_young_le hdim hK_meas hK_bound hK_supp
  set x : ℝ := (p⁻¹).toReal; set y : ℝ := (q⁻¹).toReal
  obtain ⟨hy0, hy2, hxd, hx1, hB1, hB2⟩ := (gammaRegion_iff N k x y).1 hG
  set t₁ : ℝ := 1 - 2 * y
  set t₂ : ℝ := 2 * ((k : ℝ) + 2) / (k : ℝ) * x - ((k : ℝ) + 4) / (k : ℝ)
  set θ : ℝ := max t₁ t₂
  set δ : ℝ := -(N : ℝ) * (pentagonA N k + y - x + θ * pentagonB N k)
  have hδ_neg : pentagonA N k + y - x + θ * pentagonB N k < 0 := by
    dsimp [θ]; rcases max_choice t₁ t₂ with hθ | hθ <;> rw [hθ]; exacts [hB1, hB2]
  have hδ_pos : 0 < δ := by nlinarith
  have hθ_le1 : θ ≤ 1 := max_le (by linarith) (by
    have hmul : 2 * ((k : ℝ) + 2) / (k : ℝ) * (x - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have : t₂ - 1 = 2 * ((k : ℝ) + 2) / (k : ℝ) * (x - 1) := by dsimp [t₂]; field_simp; ring
    linarith)
  have hθ_pos : 0 < θ := by
    rcases (le_trans (by linarith : 0 ≤ t₁) (le_max_left t₁ t₂)).eq_or_lt with h0 | hpos
    · exfalso
      have h1 : t₁ ≤ 0 := h0 ▸ le_max_left t₁ t₂
      have h2 : t₂ ≤ 0 := h0 ▸ le_max_right t₁ t₂
      have hx_le : x ≤ ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg h2 hkpos.le
        have heq : t₂ * (k : ℝ) = 2 * ((k : ℝ) + 2) * x - ((k : ℝ) + 4) := by dsimp [t₂]; field_simp
        rw [le_div_iff₀ (by positivity)]; linarith
      have hy_eq : y = 1 / 2 := by linarith
      have hx_eq : x = ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) := by linarith
      have hposA : 0 < pentagonA N k + y - x + θ * pentagonB N k := by
        dsimp [θ]; rw [← h0, hy_eq, hx_eq, zero_mul, add_zero,
          show pentagonA N k + 1 / 2 - ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) =
            1 / (2 * (N : ℝ)) by dsimp [pentagonA]; field_simp; ring]; positivity
      linarith
    · exact hpos
  have hp_inv_eq : p⁻¹ = ENNReal.ofReal x :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp1))).symm
  have hq_inv_eq : q⁻¹ = ENNReal.ofReal y :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hq1))).symm
  rcases hθ_le1.eq_or_lt with hθ1 | hθ_lt1
  · refine ⟨CY, hCY, δ, hδ_pos, fun j f _ ↦ ?_⟩
    have hpq : p ≤ q := by
      rw [← ENNReal.inv_le_inv, hp_inv_eq, hq_inv_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (1 / 2 : ℝ) < ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    have hexp : -(k : ℝ) / 2 + (N : ℝ) + (N : ℝ) * y - (N : ℝ) * x = -δ := by
      dsimp [δ, pentagonA, pentagonB]; rw [hθ1]; field_simp; ring
    simpa only [x, y, hexp, mul_comm (-δ) (j : ℝ)] using hYoung j hp1 hpq f.aestronglyMeasurable
  · set x₀ : ℝ := ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2))
    set d_real : ℝ := 2 * ((k : ℝ) + 2) / ((k : ℝ) + 4)
    set x₁ : ℝ := (x - (1 - θ) * x₀) / θ; set y₁ : ℝ := (y - (1 - θ) * (1 / 2)) / θ
    have hx₀_pos : 0 < x₀ := by positivity
    have hx₁_ge : x₀ ≤ x₁ := by rw [le_div_iff₀ hθ_pos]; nlinarith
    have hx₁_pos : 0 < x₁ := hx₀_pos.trans_le hx₁_ge
    have hx₁_le1 : x₁ ≤ 1 := by
      rw [div_le_one hθ_pos]
      have hmul := mul_le_mul_of_nonneg_right (le_max_right t₁ t₂)
        (by positivity : 0 ≤ (k : ℝ) / (2 * ((k : ℝ) + 2)))
      have heq : t₂ * ((k : ℝ) / (2 * ((k : ℝ) + 2))) = x - x₀ := by dsimp [t₂, x₀]; field_simp
      have h1mx₀ : 1 - x₀ = (k : ℝ) / (2 * ((k : ℝ) + 2)) := by dsimp [x₀]; field_simp; ring
      rw [heq, ← h1mx₀] at hmul; linarith
    have hy₁_nn : 0 ≤ y₁ :=
      div_nonneg (by have := le_max_left t₁ t₂; dsimp [t₁] at this; linarith) hθ_pos.le
    have hy₁_le : y₁ ≤ x₁ := by
      have hy₁_half : y₁ ≤ 1 / 2 := by rw [div_le_iff₀ hθ_pos]; linarith
      have : (1 / 2 : ℝ) < x₀ := by
        dsimp [x₀]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    set p₀ : ℝ≥0∞ := ENNReal.ofReal d_real
    set p₁ : ℝ≥0∞ := (ENNReal.ofReal x₁)⁻¹; set q₁ : ℝ≥0∞ := (ENNReal.ofReal y₁)⁻¹
    have hp₀1 : 1 ≤ p₀ := ENNReal.one_le_ofReal.2
      (by dsimp [d_real]; rw [one_le_div (by positivity)]; linarith)
    have hp₁1 : 1 ≤ p₁ := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hx₁_le1)
    have hp₁q₁ : p₁ ≤ q₁ := ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hy₁_le)
    have hp_interp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
      rw [hp_inv_eq, ofReal_div_inv (by positivity) (by positivity), inv_inv,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hθ_pos.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [x₁, x₀]; field_simp; ring
    have hq_interp : q⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * q₁⁻¹ := by
      rw [hq_inv_eq, ofReal_two_inv, inv_inv, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul hθ_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [y₁]; field_simp; ring
    set C₂' : ℝ := max C₂ 1
    have hC₂' : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C₂' ^ (1 - θ) * CY ^ θ, by positivity, δ, hδ_pos, fun j f _ ↦ ?_⟩
    set e₁ : ℝ := -(k : ℝ) / 2 + (N : ℝ) + (N : ℝ) * y₁ - (N : ℝ) * x₁
    have hRT := eLpNorm_conv_interp_exp_le (hK_meas j) (hK_bound j) hp₀1 ENNReal.ofReal_ne_top
      hp₁1 (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx₁_pos).ne') (by norm_num)
      (hp₁1.trans hp₁q₁) ⟨hθ_pos, hθ_lt1⟩ hp_interp hq_interp hC₂' hCY j (e₀ := 1 / 2) (e₁ := e₁)
      (fun g hg ↦ (hK_L2 j g hg).trans (by
        rw [show (j : ℝ) / 2 = (j : ℝ) * (1 / 2) by ring]; gcongr; exact le_max_left _ _))
      (fun g _ ↦ by
        have hY := hYoung j hp₁1 hp₁q₁ g.aestronglyMeasurable
        rwa [inv_inv, ENNReal.toReal_ofReal hy₁_nn,
          inv_inv, ENNReal.toReal_ofReal hx₁_pos.le] at hY) f
    refine hRT.trans_eq ?_
    rw [show (j : ℝ) * ((1 - θ) * (1 / 2) + θ * e₁) = -δ * (j : ℝ) by
      dsimp [δ, e₁, x₁, y₁, x₀, pentagonA, pentagonB]; field_simp; ring]

/-- **Geometric decay on `GammaRegionDual`**: by convolution duality applied to the conjugate-
reflected kernel `K^* j x = star (K j (-x))`, every `(p, q) ∈ [1, ∞]^2` with
`(1/p, 1/q) ∈ GammaRegionDual N k` satisfies a geometric decay estimate
`‖K j ⋆ f‖_q ≤ C * 2 ^ (-δ * j) * ‖f‖_p` on simple functions in `L^p`. -/
theorem eLpNorm_dyadic_convolution_gammaRegionDual_le {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N)
    (hdim : Module.finrank ℝ E = N) {K : ℕ → E → ℂ} {C₁ C₂ : ℝ}
    (hK_meas : ∀ j, AEStronglyMeasurable (K j) volume)
    (hK_bound : ∀ j x, ‖K j x‖ ≤ C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2))
    (hK_supp : ∀ j x, (2 : ℝ) ^ (j + 1) < ‖x‖ → K j x = 0)
    (hKstar_L2 : ∀ (j : ℕ) (f : SimpleFunc E ℂ),
      MemLp f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume →
      eLpNorm ((fun x ↦ star (K j (-x))) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) 2 volume ≤
        ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((j : ℝ) / 2)) *
          eLpNorm f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hGD : GammaRegionDual N k (p⁻¹).toReal (q⁻¹).toReal) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (j : ℕ) (f : SimpleFunc E ℂ), MemLp f p volume →
      eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-δ * (j : ℝ))) * eLpNorm f p volume := by
  set p' : ℝ≥0∞ := (1 - p⁻¹)⁻¹; set q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hp_conj : p.HolderConjugate p' := ENNReal.holderConjugate_iff.2
    (by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp1)])
  have hq_conj : q.HolderConjugate q' := ENNReal.holderConjugate_iff.2
    (by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hq1)])
  have hp'_inv : (p'⁻¹).toReal = 1 - (p⁻¹).toReal := holderConjugate_inv_toReal_eq hp_conj
  have hq'_inv : (q'⁻¹).toReal = 1 - (q⁻¹).toReal := holderConjugate_inv_toReal_eq hq_conj
  obtain ⟨C, hC, δ, hδ, hdual⟩ := eLpNorm_dyadic_convolution_gammaRegion_le hk1 hkN hdim
    (K := fun j x ↦ star (K j (-x)))
    (fun j ↦ continuous_star.comp_aestronglyMeasurable
      ((hK_meas j).comp_measurePreserving (Measure.measurePreserving_neg volume)))
    (fun j x ↦ by rw [norm_star]; exact hK_bound j (-x))
    (fun j x hx ↦ by rw [hK_supp j (-x) (by simpa using hx), star_zero])
    hKstar_L2 hq_conj.symm.one_le hp_conj.symm.one_le
    (by rwa [hq'_inv, hp'_inv, ← gammaRegionDual_iff])
  obtain ⟨_, _, hYoung⟩ := eLpNorm_dyadic_convolution_young_le hdim hK_meas hK_bound hK_supp
  obtain ⟨_, hGD_y, hGD_x, _, _, _⟩ :=
    (gammaRegion_iff _ _ _ _).1 ((gammaRegionDual_iff _ _ _ _).1 hGD)
  have hp_top : p ≠ ∞ := by rintro rfl; simp at hGD_y; linarith
  have hq'_top : q' ≠ ∞ := by
    intro htop
    rw [← hq'_inv, htop, ENNReal.inv_top, ENNReal.toReal_zero] at hGD_x
    have : (0 : ℝ) < ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) := by positivity
    linarith
  refine ⟨C, hC, δ, hδ, fun j f _ ↦ @eLpNorm_conv_dual_ofReal_le E _ _ _ _ _ (K j)
    (C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2)) (hK_meas j) (hK_bound j) p p' q q' hp_conj hq_conj
    hp_top hq'_top (C * (2 : ℝ) ^ (-δ * (j : ℝ))) (by positivity) (hdual j)
    (fun g hg ↦ (hYoung j le_rfl hq1 g.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_one_iff_integrable.2
        ((SimpleFunc.memLp_iff_integrable hp_conj.ne_zero hp_top).1 hg)).eLpNorm_lt_top)) f⟩

section DyadicFamily

variable {N k : ℕ} (hk1 : 1 ≤ k) (hdim : Module.finrank ℝ E = N) {K : ℕ → E → ℂ} {C₁ C₂ : ℝ}
  (hK_meas : ∀ j, AEStronglyMeasurable (K j) volume)
  (hK_bound : ∀ j x, ‖K j x‖ ≤ C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2))
  (hK_supp : ∀ j x, (2 : ℝ) ^ (j + 1) < ‖x‖ → K j x = 0)
  (hK_L2 : ∀ (j : ℕ) (f : SimpleFunc E ℂ),
    MemLp f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume →
    eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) 2 volume ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((j : ℝ) / 2)) *
        eLpNorm f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume)
  (hKstar_L2 : ∀ (j : ℕ) (f : SimpleFunc E ℂ),
    MemLp f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume →
    eLpNorm ((fun x ↦ star (K j (-x))) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) 2 volume ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((j : ℝ) / 2)) *
        eLpNorm f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))) volume)

include hk1 hdim hK_meas hK_bound hK_supp hK_L2 hKstar_L2

/-- **Per-piece geometric decay on the full pentagon**: for every `(p, q)` satisfying
`PentagonAdmissibleExp N k p q`, there exist `C > 0` and `δ > 0` such that
`‖K j ⋆ f‖_q ≤ C * 2 ^ (-δ * j) * ‖f‖_p` for all `j : ℕ` and all simple `f ∈ L^p`. -/
theorem eLpNorm_dyadic_piece_pentagon_le (hkN : k < N)
    {p q : ℝ≥0∞} (hP : PentagonAdmissibleExp N k p q) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (j : ℕ) (f : SimpleFunc E ℂ), MemLp f p volume →
      eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) q volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-δ * (j : ℝ))) * eLpNorm f p volume := by
  obtain ⟨hp1, hq1, hPxy⟩ := (pentagonAdmissibleExp_iff N k p q).1 hP
  rcases (pentagonAdmissible_convex_hull_iff hk1 hkN (p⁻¹).toReal (q⁻¹).toReal).1 hPxy with
    hG | hGD | ⟨x₁, y₁, x₂, y₂, θ, hG₁, hGD₂, ⟨hθ0, hθ1⟩, hx_eq, hy_eq⟩
  · exact eLpNorm_dyadic_convolution_gammaRegion_le hk1 hkN hdim hK_meas hK_bound hK_supp hK_L2
      hp1 hq1 hG
  · exact eLpNorm_dyadic_convolution_gammaRegionDual_le hk1 hkN hdim hK_meas hK_bound hK_supp
      hKstar_L2 hp1 hq1 hGD
  · have hd_pos : (0 : ℝ) < ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) := by positivity
    obtain ⟨hy₁_nn, hy₁_half, hx₁_lo, hx₁_le1, _, _⟩ := (gammaRegion_iff N k x₁ y₁).1 hG₁
    obtain ⟨hx₂_le1, hx₂_half, hy₂_lo, hy₂_le1, _, _⟩ :=
      (gammaRegion_iff _ _ _ _).1 ((gammaRegionDual_iff N k x₂ y₂).1 hGD₂)
    set p₁ : ℝ≥0∞ := (ENNReal.ofReal x₁)⁻¹; set q₁ : ℝ≥0∞ := (ENNReal.ofReal y₁)⁻¹
    set p₂ : ℝ≥0∞ := (ENNReal.ofReal x₂)⁻¹; set q₂ : ℝ≥0∞ := (ENNReal.ofReal y₂)⁻¹
    have hx₁_pos : 0 < x₁ := hd_pos.trans_le hx₁_lo
    have hx₂_pos : 0 < x₂ := by linarith
    have hy₂_nn : 0 ≤ y₂ := by linarith
    have hp₁1 : 1 ≤ p₁ := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 hx₁_le1)
    have hq₁1 : 1 ≤ q₁ := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 (by linarith))
    have hp₂1 : 1 ≤ p₂ := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 (by linarith))
    have hq₂1 : 1 ≤ q₂ := ENNReal.one_le_inv.2 (ENNReal.ofReal_le_one.2 (by linarith))
    obtain ⟨C₁', hC₁', δ₁, hδ₁, hB₁⟩ := eLpNorm_dyadic_convolution_gammaRegion_le hk1 hkN hdim
      hK_meas hK_bound hK_supp hK_L2 hp₁1 hq₁1 (by
        simpa only [p₁, q₁, inv_inv, ENNReal.toReal_ofReal hx₁_pos.le,
          ENNReal.toReal_ofReal hy₁_nn] using hG₁)
    obtain ⟨C₂', hC₂', δ₂, hδ₂, hB₂⟩ := eLpNorm_dyadic_convolution_gammaRegionDual_le hk1 hkN hdim
      hK_meas hK_bound hK_supp hKstar_L2 hp₂1 hq₂1 (by
        simpa only [p₂, q₂, inv_inv, ENNReal.toReal_ofReal hx₂_pos.le,
          ENNReal.toReal_ofReal hy₂_nn] using hGD₂)
    have hp_inv : p⁻¹ = ENNReal.ofReal (1 - θ) * p₁⁻¹ + ENNReal.ofReal θ * p₂⁻¹ := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.inv_le_one.2 hp1)), hx_eq, inv_inv, inv_inv, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul hθ0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hq_inv : q⁻¹ = ENNReal.ofReal (1 - θ) * q₁⁻¹ + ENNReal.ofReal θ * q₂⁻¹ := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
        (ENNReal.inv_le_one.2 hq1)), hy_eq, inv_inv, inv_inv, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul hθ0.le,
        ← ENNReal.ofReal_add (mul_nonneg (by linarith) hy₁_nn) (mul_nonneg hθ0.le hy₂_nn)]
    set δ : ℝ := (1 - θ) * δ₁ + θ * δ₂
    refine ⟨C₁' ^ (1 - θ) * C₂' ^ θ, by positivity, δ, by nlinarith, fun j f _ ↦ ?_⟩
    have hRT := eLpNorm_conv_interp_exp_le (hK_meas j) (hK_bound j) hp₁1
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx₁_pos).ne') hp₂1
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx₂_pos).ne') hq₁1 hq₂1 ⟨hθ0, hθ1⟩ hp_inv hq_inv
      hC₁' hC₂' j (e₀ := -δ₁) (e₁ := -δ₂)
      (fun g hg ↦ by simpa only [mul_comm (-δ₁) (j : ℝ)] using hB₁ j g hg)
      (fun g hg ↦ by simpa only [mul_comm (-δ₂) (j : ℝ)] using hB₂ j g hg) f
    rwa [show (j : ℝ) * ((1 - θ) * -δ₁ + θ * -δ₂) = -δ * (j : ℝ) by dsimp [δ]; ring] at hRT

/-- **Full pentagon finite-sum convolution bound**: for every `(p, q)` satisfying
`PentagonAdmissibleExp N k p q`, there exists `C > 0` independent of `N_max` and `f` such that
`‖∑ j < N_max, K j ⋆ f‖_q ≤ C * ‖f‖_p` for all `N_max : ℕ` and all simple `f ∈ L^p`. -/
theorem dyadic_pentagon_convolution_bound (hkN : k < N)
    {p q : ℝ≥0∞} (hP : PentagonAdmissibleExp N k p q) :
    ∃ C > (0 : ℝ), ∀ (N_max : ℕ) (f : SimpleFunc E ℂ), MemLp f p volume →
      eLpNorm (fun x ↦ ∑ j ∈ Finset.range N_max,
          (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x) q volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C₀, hC₀, δ, hδ, hpiece⟩ := eLpNorm_dyadic_piece_pentagon_le hk1 hdim
    hK_meas hK_bound hK_supp hK_L2 hKstar_L2 hkN hP
  set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ)
  refine ⟨C₀ / (1 - r), div_pos hC₀ (sub_pos.2 hr_lt1), fun N_max f hfp ↦ ?_⟩
  have hsum_le : ∀ n, eLpNorm (fun x ↦ ∑ j ∈ Finset.range n,
      (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x) q volume ≤
      ENNReal.ofReal (∑ j ∈ Finset.range n, C₀ * r ^ j) * eLpNorm f p volume := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (fun x ↦ ∑ j ∈ Finset.range (n + 1),
            (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x) =
          (fun x ↦ ∑ j ∈ Finset.range n, (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x) +
            (K n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) by ext x; simp [Finset.sum_range_succ]]
      have hpow : (2 : ℝ) ^ (-δ * (n : ℝ)) = r ^ n := by
        dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      calc eLpNorm _ q volume
          ≤ eLpNorm _ q volume + eLpNorm _ q volume :=
              eLpNorm_add_le ((pentagonAdmissibleExp_iff N k p q).1 hP).2.1
        _ ≤ ENNReal.ofReal (∑ j ∈ Finset.range n, C₀ * r ^ j) * eLpNorm f p volume +
              ENNReal.ofReal (C₀ * r ^ n) * eLpNorm f p volume :=
            add_le_add ih (by simpa only [hpow] using hpiece n f hfp)
        _ = ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), C₀ * r ^ j) * eLpNorm f p volume := by
            rw [← add_mul, ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity), Finset.sum_range_succ]
  refine (hsum_le N_max).trans ?_; gcongr
  rw [← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (((summable_geometric_of_lt_one (by positivity) hr_lt1).sum_le_tsum (Finset.range N_max)
      (fun _ _ ↦ by positivity)).trans_eq (tsum_geometric_of_lt_one (by positivity) hr_lt1)) hC₀.le

/-- **Full pentagon bounded linear operator**: for every `(p, q)` satisfying
`PentagonAdmissibleExp N k p q`, the dyadic sum `∑' j, (K j ⋆ ·)` converges in operator norm to
a bounded `ℂ`-linear operator `T : Lp ℂ p volume →L[ℂ] Lp ℂ q volume` agreeing almost everywhere
with `(∑' j, K j) ⋆ f` for every `f ∈ L^1 ∩ L^p`. -/
theorem dyadic_pentagon_clm (hkN : k < N)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hP : PentagonAdmissibleExp N k p q) :
    ∃ T : Lp ℂ p volume →L[ℂ] Lp ℂ q volume,
      ∀ (f : E → ℂ) (_ : Integrable f volume) (hfp : MemLp f p volume),
        (T (hfp.toLp f) : E → ℂ) =ᵐ[volume]
          (fun x ↦ ∑' j, K j x) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := by
  obtain ⟨C₀, hC₀, δ, hδ, hpiece⟩ := eLpNorm_dyadic_piece_pentagon_le hk1 hdim
    hK_meas hK_bound hK_supp hK_L2 hKstar_L2 hkN hP
  set rB : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2); set rM : ℝ := (2 : ℝ) ^ (-δ)
  have hrB_lt1 : rB < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (by have : (0 : ℝ) < k := Nat.cast_pos.2 hk1; linarith)
  have hrM_lt1 : rM < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ)
  set M : ℕ → ℝ≥0 := fun j ↦ ⟨C₀ * rM ^ j, by positivity⟩
  obtain ⟨T, _, hT_ae⟩ := exists_dyadic_series_clm hK_meas
    (B := fun j ↦ C₁ * rB ^ j) (M := M)
    (fun j x ↦ (hK_bound j x).trans_eq (by
      rw [show (2 : ℝ) ^ (-(j : ℝ) * k / 2) = rB ^ j by
        dsimp [rB]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring]))
    ((summable_geometric_of_lt_one (by positivity) hrB_lt1).mul_left C₁)
    (pentagonAdmissibleExp_ne_top_and_one_lt hP).1
    ((summable_geometric_of_lt_one (by positivity) hrM_lt1).mul_left C₀)
    (fun j f hfp ↦ by
      have hMcoe : (M j : ℝ) = C₀ * rM ^ j := rfl
      rw [← ENNReal.ofReal_coe_nnreal, hMcoe, show rM ^ j = (2 : ℝ) ^ (-δ * (j : ℝ)) by
        dsimp [rM]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]]
      exact hpiece j f hfp)
  exact ⟨T, hT_ae⟩

/-! ### Section 3: Quantitative self-dual tail decay estimates -/

/-- **Self-dual endpoint interpolation**: interpolating the dyadic `L^d → L^2` bound and its dual
`L^2 → L^{d'}` bound at `θ = 1/2` yields an `L^{s'} → L^s` estimate at `s = 2(k + 2)/(k + 1)`
with norm growth `≤ max C₂ 1 * 2 ^ (j / 2)`. -/
theorem eLpNorm_dyadic_convolution_selfDual_endpoint_le (j : ℕ) (f : SimpleFunc E ℂ) :
    eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f)
        (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 1))) volume ≤
      ENNReal.ofReal (max C₂ 1 * (2 : ℝ) ^ ((j : ℝ) / 2)) *
        eLpNorm f (ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 3))) volume := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  set d : ℝ≥0∞ := ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 4))
  set d' : ℝ≥0∞ := ENNReal.ofReal (2 * ((k : ℝ) + 2) / (k : ℝ))
  set s : ℝ≥0∞ := ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 1))
  set s' : ℝ≥0∞ := ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 3))
  have hd_inv : d⁻¹ = ENNReal.ofReal (((k : ℝ) + 4) / (2 * ((k : ℝ) + 2))) :=
    ofReal_div_inv (by positivity) (by positivity)
  have hd'_inv : d'⁻¹ = ENNReal.ofReal ((k : ℝ) / (2 * ((k : ℝ) + 2))) :=
    ofReal_div_inv (by positivity) hkpos
  have hs_inv : s⁻¹ = ENNReal.ofReal (((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))) :=
    ofReal_div_inv (by positivity) (by positivity)
  have hs'_inv : s'⁻¹ = ENNReal.ofReal (((k : ℝ) + 3) / (2 * ((k : ℝ) + 2))) :=
    ofReal_div_inv (by positivity) (by positivity)
  have hd_ge1 : 1 ≤ d := ENNReal.one_le_ofReal.2 (by rw [one_le_div (by positivity)]; linarith)
  have hd'_ge1 : 1 ≤ d' := ENNReal.one_le_ofReal.2 (by rw [one_le_div (by positivity)]; linarith)
  have hd_conj : d'.HolderConjugate d := ENNReal.holderConjugate_iff.2 (by
    rw [hd'_inv, hd_inv, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (k : ℝ) / (2 * ((k : ℝ) + 2)) + ((k : ℝ) + 4) / (2 * ((k : ℝ) + 2)) = 1 by
        field_simp; ring, ENNReal.ofReal_one])
  have h2_conj : (2 : ℝ≥0∞).HolderConjugate 2 := ENNReal.holderConjugate_iff.2
    (by rw [ofReal_two_inv, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  set C₂' : ℝ := max C₂ 1
  have hC₂' : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨_, _, hYoung⟩ := eLpNorm_dyadic_convolution_young_le hdim hK_meas hK_bound hK_supp
  have hjhalf : (j : ℝ) / 2 = (j : ℝ) * (1 / 2) := by ring
  have hp_eq : s'⁻¹ = ENNReal.ofReal (1 - 1 / 2) * d⁻¹ + ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞)⁻¹ := by
    rw [hs'_inv, hd_inv, ofReal_two_inv, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hq_eq : s⁻¹ = ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / 2) * d'⁻¹ := by
    rw [hs_inv, ofReal_two_inv, hd'_inv, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hRT := eLpNorm_conv_interp_exp_le (hK_meas j) (hK_bound j) hd_ge1 ENNReal.ofReal_ne_top
    (by norm_num) ENNReal.ofNat_ne_top (by norm_num) hd'_ge1 (by constructor <;> norm_num)
    hp_eq hq_eq hC₂' hC₂' j (e₀ := 1 / 2) (e₁ := 1 / 2)
    (fun g hg ↦ (hK_L2 j g hg).trans (by rw [hjhalf]; gcongr; exact le_max_left _ _))
    (fun g _ ↦ @eLpNorm_conv_dual_ofReal_le E _ _ _ _ _ (K j) (C₁ * (2 : ℝ) ^ (-(j : ℝ) * k / 2))
      (hK_meas j) (hK_bound j) 2 2 d' d h2_conj hd_conj ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
      (C₂' * (2 : ℝ) ^ ((j : ℝ) * (1 / 2))) (by positivity)
      (fun h hh ↦ (hKstar_L2 j h hh).trans (by rw [hjhalf]; gcongr; exact le_max_left _ _))
      (fun h hh ↦ (hYoung j le_rfl hd'_ge1 h.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_one_iff_integrable.2
          ((SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).1
            hh)).eLpNorm_lt_top))
      g) f
  refine hRT.trans_eq ?_
  rw [← Real.rpow_add hC₂', show (1 - 1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
    show (j : ℝ) * ((1 - 1 / 2) * (1 / 2) + 1 / 2 * (1 / 2)) = (j : ℝ) / 2 by ring]

/-- **Quantitative `L^{p'} → L^p` dyadic decay**: interpolating the `L^{s'} → L^s` endpoint
(`s = 2(k + 2)/(k + 1)`) with `L^1 → L^∞` gives, for every `p ≥ 2(k + 2)/(k + 1)` with Hölder
conjugate `p'`, the uniform bound
`‖K j ⋆ f‖_p ≤ max (max C₁ 1) (max C₂ 1) * 2 ^ (j * ((k + 2)/p - k/2)) * ‖f‖_{p'}`. -/
theorem eLpNorm_dyadic_convolution_conj_decay_le {p p' : ℝ≥0∞} [hp : p.HolderConjugate p']
    (hs_le : ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ p)
    (j : ℕ) (f : SimpleFunc E ℂ) :
    eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) p volume ≤
      ENNReal.ofReal (max (max C₁ 1) (max C₂ 1) *
        (2 : ℝ) ^ ((j : ℝ) * (((k : ℝ) + 2) * (p⁻¹).toReal - (k : ℝ) / 2))) *
        eLpNorm f p' volume := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  set C₁' : ℝ := max C₁ 1; set C₂' : ℝ := max C₂ 1; set C : ℝ := max C₁' C₂'
  have hC₁' : 0 < C₁' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₂' : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL1Linf : ∀ g : SimpleFunc E ℂ, MemLp g 1 volume →
      eLpNorm (K j ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ∞ volume ≤
        ENNReal.ofReal (C₁' * (2 : ℝ) ^ ((j : ℝ) * (-(k : ℝ) / 2))) * eLpNorm g 1 volume := by
    intro g hg; have hg1 : Integrable g volume := memLp_one_iff_integrable.1 hg
    rw [eLpNorm_exponent_top
      ((hK_meas j).convolution (ContinuousLinearMap.mul ℂ ℂ) g.aestronglyMeasurable),
      eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hg1,
      ← ENNReal.ofReal_mul (by positivity)]
    · refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦
        norm_conv_le_mul_integral (fun t ↦ (hK_bound j t).trans ?_) hg1 x)
      rw [show -(j : ℝ) * k / 2 = (j : ℝ) * (-(k : ℝ) / 2) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact hg1.aestronglyMeasurable
  set s_real : ℝ := 2 * ((k : ℝ) + 2) / ((k : ℝ) + 1); set s : ℝ≥0∞ := ENNReal.ofReal s_real
  set s' : ℝ≥0∞ := ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 3))
  have hs_inv : s⁻¹ = ENNReal.ofReal (((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))) :=
    ofReal_div_inv (by positivity) (by positivity)
  have hs'_inv : s'⁻¹ = ENNReal.ofReal (((k : ℝ) + 3) / (2 * ((k : ℝ) + 2))) :=
    ofReal_div_inv (by positivity) (by positivity)
  have hs_ge1 : 1 ≤ s := ENNReal.one_le_ofReal.2
    (by dsimp [s_real]; rw [one_le_div (by positivity)]; linarith)
  have hs'_ge1 : 1 ≤ s' := ENNReal.one_le_ofReal.2 (by rw [one_le_div (by positivity)]; linarith)
  set y : ℝ := (p⁻¹).toReal
  have hy_nn : 0 ≤ y := ENNReal.toReal_nonneg
  have hy_le : y ≤ ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) := ENNReal.toReal_le_of_le_ofReal
    (by positivity) (by rw [← hs_inv]; exact ENNReal.inv_le_inv.2 hs_le)
  have hfin_p : p⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp.one_le)
  rcases hy_nn.eq_or_lt with hy0 | hy_pos
  · have hp_top : p = ∞ :=
      ENNReal.inv_eq_zero.1 ((ENNReal.toReal_eq_zero_iff p⁻¹).1 hy0.symm |>.resolve_right hfin_p)
    have hp'_eq : p' = 1 := by
      have hsum := hp.inv_add_inv_eq_one
      rw [hp_top, ENNReal.inv_top, zero_add] at hsum; exact ENNReal.inv_eq_one.1 hsum
    subst hp_top hp'_eq
    by_cases hf1 : MemLp f 1 volume
    · refine (hL1Linf f hf1).trans ?_
      rw [show (j : ℝ) * (-(k : ℝ) / 2) =
        (j : ℝ) * (((k : ℝ) + 2) * ((∞ : ℝ≥0∞)⁻¹).toReal - (k : ℝ) / 2) by simp; ring]
      gcongr; exact le_max_left _ _
    · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp one_ne_zero ENNReal.one_ne_top hf1,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  · rcases hy_le.eq_or_lt with hys | hy_lt
    · have hp_eq : p = s := by
        rw [← inv_inv p, ← inv_inv s, hs_inv, ← hys, ENNReal.ofReal_toReal hfin_p]
      have hp'_eq : p' = s' := by
        have hsum1 := hp.inv_add_inv_eq_one; rw [hp_eq, hs_inv] at hsum1
        have hsum2 : ENNReal.ofReal (((k : ℝ) + 1) / (2 * ((k : ℝ) + 2))) + s'⁻¹ = 1 := by
          rw [hs'_inv, ← ENNReal.ofReal_add (by positivity) (by positivity),
            show ((k : ℝ) + 1) / (2 * ((k : ℝ) + 2)) + ((k : ℝ) + 3) / (2 * ((k : ℝ) + 2)) = 1 by
              field_simp; ring, ENNReal.ofReal_one]
        exact inv_inj.1 ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (hsum1.trans hsum2.symm))
      subst hp_eq hp'_eq
      refine (eLpNorm_dyadic_convolution_selfDual_endpoint_le hk1 hdim hK_meas hK_bound hK_supp
        hK_L2 hKstar_L2 j f).trans ?_
      rw [show (j : ℝ) / 2 = (j : ℝ) * (((k : ℝ) + 2) * (s⁻¹).toReal - (k : ℝ) / 2) by
        rw [hs_inv, ENNReal.toReal_ofReal (by positivity)]; field_simp; ring]
      gcongr; exact le_max_right _ _
    · set θ : ℝ := 1 - s_real * y
      have hθ0 : 0 < θ := by
        have hmul := mul_lt_mul_of_pos_left hy_lt (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 2))
        rw [mul_div_cancel₀ _ (by positivity)] at hmul
        have : s_real * y < 1 := by
          dsimp [s_real]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
        dsimp [θ]; linarith
      have hθ1 : θ < 1 := by dsimp [θ]; nlinarith [show (0 : ℝ) < s_real by positivity]
      have hp_inv_eq : p⁻¹ = ENNReal.ofReal y := (ENNReal.ofReal_toReal hfin_p).symm
      have hp'_inv_eq : p'⁻¹ = ENNReal.ofReal (1 - y) := by
        have hsub : p'⁻¹ = 1 - p⁻¹ := by
          rw [← hp.inv_add_inv_eq_one, add_comm, ENNReal.add_sub_cancel_right hfin_p]
        rw [hsub, hp_inv_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hy_nn]
      have hp'_interp : p'⁻¹ = ENNReal.ofReal (1 - θ) * s'⁻¹ + ENNReal.ofReal θ * (1 : ℝ≥0∞)⁻¹ := by
        rw [hp'_inv_eq, hs'_inv, inv_one, mul_one, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) hθ0.le]
        congr 1; dsimp [θ, s_real]; field_simp; ring
      have hp_interp : p⁻¹ = ENNReal.ofReal (1 - θ) * s⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
        rw [hp_inv_eq, hs_inv, ENNReal.inv_top, mul_zero, add_zero,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1; dsimp [θ, s_real]; field_simp; ring
      have hRT := eLpNorm_conv_interp_exp_le (hK_meas j) (hK_bound j) hs'_ge1 ENNReal.ofReal_ne_top
        le_rfl ENNReal.one_ne_top hs_ge1 le_top ⟨hθ0, hθ1⟩ hp'_interp hp_interp
        hC₂' hC₁' j (e₀ := 1 / 2) (e₁ := -(k : ℝ) / 2)
        (fun g _ ↦ by
          rw [show (j : ℝ) * (1 / 2) = (j : ℝ) / 2 by ring]
          exact eLpNorm_dyadic_convolution_selfDual_endpoint_le hk1 hdim hK_meas hK_bound hK_supp
            hK_L2 hKstar_L2 j g) hL1Linf f
      refine hRT.trans ?_
      rw [show (j : ℝ) * ((1 - θ) * (1 / 2) + θ * (-(k : ℝ) / 2)) =
        (j : ℝ) * (((k : ℝ) + 2) * y - (k : ℝ) / 2) by dsimp [θ, s_real]; field_simp; ring]
      gcongr
      calc C₂' ^ (1 - θ) * C₁' ^ θ
          ≤ C ^ (1 - θ) * C ^ θ := mul_le_mul
            (Real.rpow_le_rpow hC₂'.le (le_max_right _ _) (by linarith))
            (Real.rpow_le_rpow hC₁'.le (le_max_left _ _) hθ0.le) (by positivity) (by positivity)
        _ = C := by rw [← Real.rpow_add (hC₁'.trans_le (le_max_left _ _)), sub_add_cancel,
            Real.rpow_one]

/-- **Quantitative tail operator decay**: for every `p > 2(k + 2)/k` with Hölder conjugate `p'`,
the dyadic tail operators `tailOp M = ∑_{j > M} (K j ⋆ ·) : Lp ℂ p' volume →L[ℂ] Lp ℂ p volume`
satisfy `‖tailOp M‖ ≤ C' * 2 ^ (M * ((k + 2)/p - k/2))` with `‖tailOp M‖ → 0` as `M → ∞`, and
agree almost everywhere with `(∑' m, K (M + 1 + m)) ⋆ f` on every `f ∈ L^1 ∩ L^{p'}`. -/
theorem exists_dyadic_tail_clm {p p' : ℝ≥0∞} [hp : p.HolderConjugate p']
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] (hp_gt : ENNReal.ofReal (2 * ((k : ℝ) + 2) / (k : ℝ)) < p) :
    ∃ C' > (0 : ℝ), ∃ tailOp : ℕ → (Lp ℂ p' volume →L[ℂ] Lp ℂ p volume),
      (∀ M, ‖tailOp M‖ ≤ C' *
        (2 : ℝ) ^ ((M : ℝ) * (((k : ℝ) + 2) * (p⁻¹).toReal - (k : ℝ) / 2))) ∧
      Tendsto (fun M ↦ ‖tailOp M‖) atTop (𝓝 0) ∧
      ∀ (M : ℕ) (f : E → ℂ) (_ : Integrable f volume) (hfp' : MemLp f p' volume),
        (tailOp M (hfp'.toLp f) : E → ℂ) =ᵐ[volume]
          (fun x ↦ ∑' m, K (M + 1 + m) x) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hs_le : ENNReal.ofReal (2 * ((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ p :=
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hkpos (by linarith))).trans
      hp_gt.le
  have hp_gt1 : 1 < p :=
    lt_of_le_of_lt (ENNReal.one_le_ofReal.2 (by rw [one_le_div hkpos]; linarith)) hp_gt
  have hp'_top : p' ≠ ∞ := fun htop ↦ by
    have hsum := hp.inv_add_inv_eq_one
    rw [htop, ENNReal.inv_top, add_zero] at hsum; exact hp_gt1.ne' (ENNReal.inv_eq_one.1 hsum)
  set α : ℝ := ((k : ℝ) + 2) * (p⁻¹).toReal - (k : ℝ) / 2
  have hα_neg : α < 0 := by
    have hinv_lt : p⁻¹ < ENNReal.ofReal ((k : ℝ) / (2 * ((k : ℝ) + 2))) := by
      have hlt := ENNReal.inv_lt_inv.2 hp_gt
      rwa [ofReal_div_inv (by positivity) hkpos] at hlt
    have hy_lt : (p⁻¹).toReal < (k : ℝ) / (2 * ((k : ℝ) + 2)) :=
      ((ENNReal.toReal_lt_toReal (ne_top_of_lt (hinv_lt.trans ENNReal.ofReal_lt_top))
        ENNReal.ofReal_ne_top).2 hinv_lt).trans_eq (ENNReal.toReal_ofReal (by positivity))
    have hmul := mul_lt_mul_of_pos_left hy_lt (by positivity : (0 : ℝ) < (k : ℝ) + 2)
    have heq : ((k : ℝ) + 2) * ((k : ℝ) / (2 * ((k : ℝ) + 2))) = (k : ℝ) / 2 := by field_simp
    dsimp [α]; linarith
  set r : ℝ := (2 : ℝ) ^ α
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα_neg
  set C : ℝ := max (max C₁ 1) (max C₂ 1)
  have hC : 0 < C :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  have hr_pow : ∀ n : ℕ, r ^ n = (2 : ℝ) ^ ((n : ℝ) * α) := fun n ↦ by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
  have htail : ∀ M : ℕ, ∃ T : Lp ℂ p' volume →L[ℂ] Lp ℂ p volume,
      ‖T‖ ≤ (C * r / (1 - r)) * (2 : ℝ) ^ ((M : ℝ) * α) ∧
      ∀ (f : E → ℂ) (_ : Integrable f volume) (hfp' : MemLp f p' volume),
        (T (hfp'.toLp f) : E → ℂ) =ᵐ[volume]
          (fun x ↦ ∑' m, K (M + 1 + m) x) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f := fun M ↦ by
    set rB : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)
    have hrB_lt1 : rB < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    set Mseq : ℕ → ℝ≥0 := fun m ↦ ⟨C * r ^ (M + 1) * r ^ m, by positivity⟩
    have hpiece : ∀ (m : ℕ) (f : SimpleFunc E ℂ), MemLp f p' volume →
        eLpNorm (K (M + 1 + m) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) p volume ≤
          Mseq m * eLpNorm f p' volume := fun m f _ ↦ by
      have hdec := eLpNorm_dyadic_convolution_conj_decay_le (p := p) (p' := p')
        hk1 hdim hK_meas hK_bound hK_supp hK_L2 hKstar_L2 hs_le (M + 1 + m) f
      have hcoe : (Mseq m : ℝ) = C * r ^ (M + 1) * r ^ m := rfl
      rw [← ENNReal.ofReal_coe_nnreal, hcoe, mul_assoc, ← pow_add, hr_pow]
      exact hdec
    obtain ⟨T, hT_norm, hT_ae⟩ := exists_dyadic_series_clm (fun m ↦ hK_meas (M + 1 + m))
      (B := fun m ↦ C₁ * rB ^ (M + 1) * rB ^ m) (M := Mseq)
      (fun m x ↦ (hK_bound (M + 1 + m) x).trans_eq (by
        rw [show (2 : ℝ) ^ (-((M + 1 + m : ℕ) : ℝ) * k / 2) = rB ^ (M + 1) * rB ^ m by
          dsimp [rB]
          rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring,
          mul_assoc]))
      ((summable_geometric_of_lt_one (by positivity) hrB_lt1).mul_left (C₁ * rB ^ (M + 1))) hp'_top
      ((summable_geometric_of_lt_one (by positivity) hr_lt1).mul_left (C * r ^ (M + 1))) hpiece
    refine ⟨T, hT_norm.trans_eq ?_, hT_ae⟩
    have htsum : ∑' m : ℕ, (Mseq m : ℝ) = C * r ^ (M + 1) * (1 - r)⁻¹ := by
      change ∑' m : ℕ, C * r ^ (M + 1) * r ^ m = _
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
    rw [htsum, pow_succ, hr_pow M]; ring
  choose tailOp hnorm hae using htail
  refine ⟨C * r / (1 - r), div_pos (mul_pos hC hr_pos) (sub_pos.2 hr_lt1), tailOp, hnorm, ?_, hae⟩
  refine squeeze_zero (g := fun M ↦ C * r / (1 - r) * r ^ M)
    (fun _ ↦ norm_nonneg _) (fun M ↦ by rw [hr_pow M]; exact hnorm M)
    (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).const_mul (C * r / (1 - r)))

end DyadicFamily

end DyadicOperators

end MeasureTheory
