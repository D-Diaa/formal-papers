module

public import PaperLib.Geometry.FractionalPerimeter.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Restricted $BV_{\mathrm{loc}}$--$W^{s,1}$ Interpolation on Balls

This module establishes the cross-interaction representation of localized fractional perimeter and
the restricted $BV_{\mathrm{loc}}$--$W^{s,1}$ interpolation inequality on Euclidean balls in any
finite-dimensional real inner product space `E` (`1 ≤ Module.finrank ℝ E`):

1. **Cross-interaction representation
   (`MeasureTheory.setLIntegral_compl_prod_compl_indicator_one`)**:
   for null-measurable sets `E₀, Ω ⊆ E`, integrating
   `‖1_{E₀}(x) - 1_{E₀}(y)‖ₑ ‖x - y‖^{-(dim E + s)}` over `(Ωᶜ ×ˢ Ωᶜ)ᶜ` equals
   `2 * fractionalPerimeter s E₀ Ω`.
2. **Restricted $BV_{\mathrm{loc}}$--$W^{s,1}$ interpolation on balls
   (`MeasureTheory.setLIntegral_compl_prod_compl_ball_le` and
   `MeasureTheory.fractionalPerimeter_ball_le_perimeter_ball`)**: for `0 < s < 1`, `R > 0`, and any
   `ε > 0`, the cross-ball Gagliardo integral of `u ∈ BV_{\mathrm{loc}} ∩ L^∞` is bounded by
   `ε^{-(1 - s)/s} R^{1 - s} / (1 - s)` times the total variation on
   `ball x₀ ((1 + ε^{-1/s}) * R)` plus `ε R^{dim E - s} / s * ‖u‖_{L^∞}`, yielding the localized
   `fractionalPerimeter`--`perimeter` interpolation with an arbitrarily small absorber `ε`.

## Main declarations

* `MeasureTheory.setLIntegral_compl_prod_compl_indicator_one`
* `MeasureTheory.setLIntegral_compl_prod_compl_ball_le`
* `MeasureTheory.fractionalPerimeter_ball_le_perimeter_ball`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Cross-interaction representation of localized fractional perimeter -/

section CrossDomainIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setLIntegral_prod_indicator_one (s : ℝ) {E₀ A B : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) :
    (∫⁻ p in A ×ˢ B,
        ‖E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2‖ₑ *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
        ∂(volume.prod volume)) =
      nonlocalInteraction s (E₀ ∩ A) (E₀ᶜ ∩ B) + nonlocalInteraction s (E₀ ∩ B) (E₀ᶜ ∩ A) := by
  let K : E → E → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  let G : E → E → ℝ≥0∞ := fun x y ↦
    ‖E₀.indicator (1 : E → ℝ) x - E₀.indicator 1 y‖ₑ * K x y
  have hK : Measurable (Function.uncurry K) :=
    (((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).inv
      ).pow_const _
  have hE₀_am : AEMeasurable (E₀.indicator (1 : E → ℝ)) volume :=
    aemeasurable_const.indicator₀ hE₀
  have hG_am :
      AEMeasurable (Function.uncurry G) ((volume.restrict A).prod (volume.restrict B)) := by
    have h1 : AEMeasurable (fun p : E × E ↦ E₀.indicator (1 : E → ℝ) p.1)
        ((volume.restrict A).prod (volume.restrict B)) :=
      (hE₀_am.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have h2 : AEMeasurable (fun p : E × E ↦ E₀.indicator (1 : E → ℝ) p.2)
        ((volume.restrict A).prod (volume.restrict B)) :=
      (hE₀_am.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact (h1.sub h2).eNorm.mul hK.aemeasurable
  rw [← Measure.prod_restrict]
  change ∫⁻ p, Function.uncurry G p ∂((volume.restrict A).prod (volume.restrict B)) = _
  rw [lintegral_prod _ hG_am]
  have hA_split : A = (E₀ ∩ A) ∪ (E₀ᶜ ∩ A) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]
    exact ⟨fun hx ↦ (em (x ∈ E₀)).imp (fun h ↦ ⟨h, hx⟩) (fun h ↦ ⟨h, hx⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hB_split : B = (E₀ ∩ B) ∪ (E₀ᶜ ∩ B) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]
    exact ⟨fun hx ↦ (em (x ∈ E₀)).imp (fun h ↦ ⟨h, hx⟩) (fun h ↦ ⟨h, hx⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hdA : Disjoint (E₀ ∩ A) (E₀ᶜ ∩ A) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hdB : Disjoint (E₀ ∩ B) (E₀ᶜ ∩ B) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have h_in (x : E) (hx : x ∈ E₀) : (∫⁻ y in B, G x y) = ∫⁻ y in E₀ᶜ ∩ B, K y x := by
    conv_lhs => rw [hB_split]
    rw [Measure.restrict_union₀ hdB.aedisjoint (hE₀.compl.inter hB), lintegral_add_measure]
    have hz : ∫⁻ y in E₀ ∩ B, G x y = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_restrict_mem₀ (hE₀.inter hB)] with y hy
      simp [G, hx, hy.1]
    have hnz : ∫⁻ y in E₀ᶜ ∩ B, G x y = ∫⁻ y in E₀ᶜ ∩ B, K y x := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem₀ (hE₀.compl.inter hB)] with y hy
      have hy' : y ∉ E₀ := hy.1
      have hKxy : K x y = K y x := by dsimp only [K]; rw [norm_sub_rev]
      simp [G, hx, hy', hKxy]
    rw [hz, zero_add, hnz]
  have h_out (x : E) (hx : x ∉ E₀) : (∫⁻ y in B, G x y) = ∫⁻ y in E₀ ∩ B, K y x := by
    conv_lhs => rw [hB_split]
    rw [Measure.restrict_union₀ hdB.aedisjoint (hE₀.compl.inter hB), lintegral_add_measure]
    have hnz : ∫⁻ y in E₀ ∩ B, G x y = ∫⁻ y in E₀ ∩ B, K y x := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem₀ (hE₀.inter hB)] with y hy
      have hKxy : K x y = K y x := by dsimp only [K]; rw [norm_sub_rev]
      simp [G, hx, hy.1, hKxy]
    have hz : ∫⁻ y in E₀ᶜ ∩ B, G x y = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_restrict_mem₀ (hE₀.compl.inter hB)] with y hy
      have hy' : y ∉ E₀ := hy.1
      simp [G, hx, hy']
    rw [hnz, hz, add_zero]
  conv_lhs => rw [hA_split]
  rw [Measure.restrict_union₀ hdA.aedisjoint (hE₀.compl.inter hA), lintegral_add_measure]
  have h1 : (∫⁻ x in E₀ ∩ A, ∫⁻ y in B, G x y) = nonlocalInteraction s (E₀ ∩ A) (E₀ᶜ ∩ B) := by
    have hae : ∀ᵐ x ∂(volume.restrict (E₀ ∩ A)),
        (∫⁻ y in B, G x y) = ∫⁻ y in E₀ᶜ ∩ B, K y x := by
      filter_upwards [ae_restrict_mem₀ (hE₀.inter hA)] with x hx using h_in x hx.1
    rw [lintegral_congr_ae hae, nonlocalInteraction_comm, nonlocalInteraction_def]
  have h2 : (∫⁻ x in E₀ᶜ ∩ A, ∫⁻ y in B, G x y) = nonlocalInteraction s (E₀ ∩ B) (E₀ᶜ ∩ A) := by
    have hae : ∀ᵐ x ∂(volume.restrict (E₀ᶜ ∩ A)),
        (∫⁻ y in B, G x y) = ∫⁻ y in E₀ ∩ B, K y x := by
      filter_upwards [ae_restrict_mem₀ (hE₀.compl.inter hA)] with x hx using h_out x hx.1
    rw [lintegral_congr_ae hae, nonlocalInteraction_def]
  dsimp only [Function.uncurry]
  rw [h1, h2]

/-- **Cross-interaction representation of localized fractional perimeter**: for null-measurable
subsets `E₀, Ω ⊆ E`, integrating `‖1_{E₀}(x) - 1_{E₀}(y)‖ₑ ‖x - y‖^{-(dim E + s)}` over the
domain-pair set `(Ωᶜ ×ˢ Ωᶜ)ᶜ` equals `2 * fractionalPerimeter s E₀ Ω`. -/
theorem setLIntegral_compl_prod_compl_indicator_one (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume) :
    (∫⁻ p in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
        ‖E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2‖ₑ *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
        ∂(volume.prod volume)) =
      2 * fractionalPerimeter s E₀ Ω := by
  have hpart : (Ωᶜ ×ˢ Ωᶜ)ᶜ = ((Ω ×ˢ Ω) ∪ (Ω ×ˢ Ωᶜ)) ∪ (Ωᶜ ×ˢ Ω) := by
    ext ⟨x, y⟩
    simp only [mem_compl_iff, mem_prod, mem_union]
    by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω <;> simp [hx, hy]
  have hd1 : Disjoint (Ω ×ˢ Ω) (Ω ×ˢ Ωᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hd2 : Disjoint ((Ω ×ˢ Ω) ∪ (Ω ×ˢ Ωᶜ)) (Ωᶜ ×ˢ Ω) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.elim (fun h ↦ h2.1 h.1) (fun h ↦ h2.1 h.1)
  have hm_prod (A B : Set E) (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume) :
      NullMeasurableSet (A ×ˢ B) (volume.prod volume) :=
    hA.prod hB
  rw [hpart,
    Measure.restrict_union₀ hd2.aedisjoint (hm_prod _ _ hΩ.compl hΩ), lintegral_add_measure,
    Measure.restrict_union₀ hd1.aedisjoint (hm_prod _ _ hΩ hΩ.compl), lintegral_add_measure,
    setLIntegral_prod_indicator_one s hE₀ hΩ hΩ,
    setLIntegral_prod_indicator_one s hE₀ hΩ hΩ.compl,
    setLIntegral_prod_indicator_one s hE₀ hΩ.compl hΩ]
  have hEc_split : E₀ᶜ = (E₀ᶜ ∩ Ω) ∪ (E₀ᶜ ∩ Ωᶜ) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]
    exact ⟨fun hx ↦ (em (x ∈ Ω)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdEc : Disjoint (E₀ᶜ ∩ Ω) (E₀ᶜ ∩ Ωᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have h_in_compl : nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ =
      nonlocalInteraction s (E₀ ∩ Ω) (E₀ᶜ ∩ Ω) +
        nonlocalInteraction s (E₀ ∩ Ω) (E₀ᶜ ∩ Ωᶜ) := by
    conv_lhs => rhs; rw [hEc_split]
    exact nonlocalInteraction_disjoint_union_right s (E₀ ∩ Ω) (hE₀.compl.inter hΩ.compl)
      hdEc.aedisjoint
  rw [fractionalPerimeter_def, h_in_compl, show E₀ ∩ Ωᶜ = E₀ \ Ω from rfl, two_mul]
  abel

end CrossDomainIdentity

/-! ### 2. Restricted $BV_{\mathrm{loc}}$--$W^{s,1}$ interpolation on balls -/

section RestrictedBVInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setLIntegral_ball_norm_mul_nonlocalKernel_eq [Nontrivial E]
    {s r : ℝ} (hs1 : s < 1) (hr : 0 < r) :
    ∫⁻ z in ball (0 : E) r,
        ‖z‖ₑ * (ENNReal.ofReal ‖z‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        (r ^ (1 - s) / (1 - s))) := by
  let d : ℕ := Module.finrank ℝ E
  have hexp : -(d : ℝ) < 1 - (d : ℝ) - s := by linarith
  have h1 := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := (volume : Measure E))
    hexp hr.le (0 : E)
  rw [Measure.restrict_congr_set ((volume : Measure E).addHaar_closedBall_ae_eq_ball 0 r),
    show (d : ℝ) + (1 - (d : ℝ) - s) = 1 - s by ring] at h1
  rw [← h1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with z hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [show ‖(0 : E) - z‖ₑ = ‖z‖ₑ by simp]
  conv_rhs => rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz_pos]
  conv_lhs => rw [← ofReal_norm]
  rw [← ENNReal.ofReal_inv_of_pos hz_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hz_pos),
    ← ENNReal.ofReal_mul hz_pos.le, Real.inv_rpow hz_pos.le, ← Real.rpow_neg hz_pos.le]
  conv_lhs => enter [1, 1]; rw [← Real.rpow_one ‖z‖]
  rw [← Real.rpow_add hz_pos]
  congr 2; dsimp [d]; ring

private lemma setLIntegral_compl_ball_nonlocalKernel_eq [Nontrivial E]
    {s r : ℝ} (hs0 : 0 < s) (hr : 0 < r) :
    ∫⁻ z in (ball (0 : E) r)ᶜ,
        (ENNReal.ofReal ‖z‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        (r ^ (-s) / s)) := by
  let d : ℕ := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hint : IntegrableOn (fun z : E ↦ ‖z‖ ^ (-((d : ℝ) + s))) (closedBall (0 : E) r)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hr).2 (by dsimp [d]; linarith)
  have hball := ((volume : Measure E).addHaar_closedBall_ae_eq_ball (0 : E) r).compl
  let f : ℝ → ℝ := (Ioi r).indicator (fun ρ ↦ ρ ^ (-((d : ℝ) + s)))
  have hnorm : (fun z : E ↦ f ‖z‖) =
      (closedBall (0 : E) r)ᶜ.indicator (fun z ↦ ‖z‖ ^ (-((d : ℝ) + s))) := by
    funext z; simp [f, Set.indicator, mem_closedBall, not_le]
  have hrad_int : ∫ z in (closedBall (0 : E) r)ᶜ, ‖z‖ ^ (-((d : ℝ) + s)) =
      (d : ℝ) * volume.real (ball (0 : E) 1) * (r ^ (-s) / s) := by
    rw [← integral_indicator measurableSet_closedBall.compl, ← hnorm,
      integral_fun_norm_addHaar (volume : Measure E) f]
    have heq : EqOn (fun ρ : ℝ ↦ ρ ^ (d - 1) • f ρ)
        ((Ioi r).indicator (fun ρ ↦ ρ ^ (-1 - s))) (Ioi 0) := fun ρ hρ ↦ by
      have hρ0 : 0 < ρ := hρ
      by_cases h : r < ρ
      · simp only [f, indicator_of_mem (show ρ ∈ Ioi r from h), smul_eq_mul]
        rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hρ0]
        congr 1; ring
      · simp [f, h]
    have h1d : ∫ ρ in Ioi (0 : ℝ), ρ ^ (d - 1) • f ρ = r ^ (-s) / s := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.2 (Ioi_subset_Ioi hr.le), integral_Ioi_rpow_of_lt (by linarith) hr,
        show -1 - s + 1 = -s by ring, neg_div_neg_eq]
    rw [h1d, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rw [← Measure.restrict_congr_set hball, ← hrad_int,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine setLIntegral_congr_fun measurableSet_closedBall.compl fun z hz ↦ ?_
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
  have hz_pos : 0 < ‖z‖ := hr.trans hz
  rw [← ENNReal.ofReal_inv_of_pos hz_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hz_pos),
    Real.inv_rpow hz_pos.le, Real.rpow_neg hz_pos.le]

/-- **Restricted $BV_{\mathrm{loc}}$--$W^{s,1}$ interpolation on balls**: in any finite-dimensional
real inner product space `E` with `1 ≤ Module.finrank ℝ E`, there exists `C > 0` depending only on
`Module.finrank ℝ E` such that for all `0 < s < 1`, `x₀ ∈ E`, `R > 0`, `ε > 0`, `M ≥ 0`, and every
almost-everywhere measurable `u : E → ℝ` satisfying `∀ᵐ x, ‖u x‖ ≤ M` and
`LocallyIntegrableOn u (ball x₀ ((1 + ε ^ (-1 / s)) * R))`, the cross-ball Gagliardo integral of `u`
over `((ball x₀ R)ᶜ ×ˢ (ball x₀ R)ᶜ)ᶜ` is bounded by
`C * (ε^{-(1-s)/s} R^{1-s} / (1-s) * |Du|(B_{(1+ε^{-1/s})R}(x₀)) + ε R^{n-s} / s * M)`. -/
theorem setLIntegral_compl_prod_compl_ball_le (hn : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ (x₀ : E) {R ε M : ℝ}, 0 < R → 0 < ε → 0 ≤ M →
      ∀ {u : E → ℝ}, AEMeasurable u volume → (∀ᵐ x ∂volume, ‖u x‖ ≤ M) →
        LocallyIntegrableOn u (ball x₀ ((1 + ε ^ (-1 / s)) * R)) volume →
        (∫⁻ p in ((ball x₀ R)ᶜ ×ˢ (ball x₀ R)ᶜ)ᶜ,
            ‖u p.1 - u p.2‖ₑ *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
            ∂(volume.prod volume)) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (ε ^ (-(1 - s) / s) * R ^ (1 - s) / (1 - s)) *
              TauCeti.totalVariationOn volume
                ⟨ball x₀ ((1 + ε ^ (-1 / s)) * R), isOpen_ball⟩ u +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s) / s * M)) := by
  have _nt : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set n : ℕ := Module.finrank ℝ E
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let C : ℝ := max ((n : ℝ) * ω) (4 * (n : ℝ) * ω ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hn_pos hω_pos) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {s} hs0 hs1 x₀ {R ε M} hR hε hM {u} hu hbdd hloc ↦ ?_⟩
  set ρ : ℝ := ε ^ (-1 / s)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hε _
  have hρR_pos : 0 < ρ * R := mul_pos hρ_pos hR
  set Q : Set (E × E) := ((ball x₀ R)ᶜ ×ˢ (ball x₀ R)ᶜ)ᶜ
  have hQ_meas : MeasurableSet Q :=
    (measurableSet_ball.compl.prod measurableSet_ball.compl).compl
  let K : E → ℝ≥0∞ := fun z ↦ (ENNReal.ofReal ‖z‖)⁻¹ ^ ((n : ℝ) + s)
  have hK_meas : Measurable K :=
    ((continuous_norm.measurable.ennreal_ofReal).inv).pow_const _
  let F : E → E → ℝ≥0∞ := fun x z ↦
    Q.indicator (fun p ↦ ‖u p.1 - u p.2‖ₑ * K (p.1 - p.2)) (x, x + z)
  have hF_meas : AEMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hu_add : AEMeasurable (fun p : E × E ↦ u (p.1 + p.2)) (volume.prod volume) :=
      hu.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E))
          (ν := (volume : Measure E))).comp
          (measurePreserving_add_prod volume volume).quasiMeasurePreserving)
    have hu1 : AEMeasurable (fun p : E × E ↦ u p.1) (volume.prod volume) :=
      hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hQ_pre : MeasurableSet {p : E × E | (p.1, p.1 + p.2) ∈ Q} :=
      hQ_meas.preimage (continuous_fst.prodMk (continuous_fst.add continuous_snd)).measurable
    have heq : Function.uncurry F =
        {p : E × E | (p.1, p.1 + p.2) ∈ Q}.indicator
          (fun p : E × E ↦ ‖u p.1 - u (p.1 + p.2)‖ₑ * K (p.1 - (p.1 + p.2))) := by
      ext ⟨x, z⟩; by_cases h : (x, x + z) ∈ Q <;> simp [F, h]
    rw [heq]
    exact ((hu1.sub hu_add).eNorm.mul
      (hK_meas.comp (continuous_fst.sub (continuous_fst.add continuous_snd)).measurable
        ).aemeasurable).indicator hQ_pre
  have hlhs :
      (∫⁻ p in Q, ‖u p.1 - u p.2‖ₑ * K (p.1 - p.2) ∂(volume.prod volume)) =
        ∫⁻ z, (∫⁻ x in ball x₀ R ∪ ball (x₀ - z) R, ‖u (x + z) - u x‖ₑ) * K z := by
    rw [← lintegral_indicator hQ_meas]
    have hbase_am : AEMeasurable
        (Q.indicator fun p : E × E ↦ ‖u p.1 - u p.2‖ₑ * K (p.1 - p.2))
        (volume.prod volume) := by
      have hu1 : AEMeasurable (fun p : E × E ↦ u p.1) (volume.prod volume) :=
        hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hu2 : AEMeasurable (fun p : E × E ↦ u p.2) (volume.prod volume) :=
        hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact ((hu1.sub hu2).eNorm.mul
        (hK_meas.comp (continuous_fst.sub continuous_snd).measurable).aemeasurable
        ).indicator hQ_meas
    rw [lintegral_prod _ hbase_am]
    calc (∫⁻ x, ∫⁻ y, Q.indicator (fun p ↦ ‖u p.1 - u p.2‖ₑ * K (p.1 - p.2)) (x, y))
        = ∫⁻ x, ∫⁻ z, F x z := lintegral_congr fun x ↦ by
            rw [← lintegral_add_left_eq_self
              (fun y ↦ Q.indicator (fun p ↦ ‖u p.1 - u p.2‖ₑ * K (p.1 - p.2)) (x, y)) x]
      _ = ∫⁻ z, ∫⁻ x, F x z := lintegral_lintegral_swap hF_meas
      _ = ∫⁻ z, (∫⁻ x in ball x₀ R ∪ ball (x₀ - z) R, ‖u (x + z) - u x‖ₑ) * K z := by
          refine lintegral_congr fun z ↦ ?_
          have hind_eq : (fun x ↦ F x z) =
              (ball x₀ R ∪ ball (x₀ - z) R).indicator
                (fun x ↦ ‖u (x + z) - u x‖ₑ * K z) := by
            ext x
            have hmem : (x, x + z) ∈ Q ↔ x ∈ ball x₀ R ∪ ball (x₀ - z) R := by
              simp only [Q, mem_compl_iff, mem_prod, not_and_or, not_not, mem_union,
                mem_ball, dist_eq_norm]
              exact or_congr Iff.rfl (by rw [show x + z - x₀ = x - (x₀ - z) by abel])
            by_cases hx : x ∈ ball x₀ R ∪ ball (x₀ - z) R
            · dsimp only [F]
              rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx,
                show u x - u (x + z) = -(u (x + z) - u x) by ring, eNorm_neg,
                show x - (x + z) = -z by abel, show K (-z) = K z by simp [K]]
            · dsimp only [F]
              rw [indicator_of_notMem (mt hmem.mp hx), indicator_of_notMem hx]
          have hdiff_am : AEMeasurable (fun x : E ↦ ‖u (x + z) - u x‖ₑ)
              (volume.restrict (ball x₀ R ∪ ball (x₀ - z) R)) :=
            (((hu.comp_quasiMeasurePreserving
              (measurePreserving_add_right volume z).quasiMeasurePreserving).sub hu).eNorm
              ).mono_measure Measure.restrict_le_self
          rw [hind_eq, lintegral_indicator (measurableSet_ball.union measurableSet_ball),
            lintegral_mul_const'' _ hdiff_am]
  rw [hlhs]
  let G : E → ℝ≥0∞ := fun z ↦
    (∫⁻ x in ball x₀ R ∪ ball (x₀ - z) R, ‖u (x + z) - u x‖ₑ) * K z
  have hsplit : (∫⁻ z, G z) = (∫⁻ z in ball 0 (ρ * R), G z) + ∫⁻ z in (ball 0 (ρ * R))ᶜ, G z := by
    calc (∫⁻ z, G z) = ∫⁻ z in Set.univ, G z := by rw [Measure.restrict_univ]
      _ = (∫⁻ z in ball 0 (ρ * R), G z) + ∫⁻ z in (ball 0 (ρ * R))ᶜ, G z := by
          rw [← Set.union_compl_self (ball (0 : E) (ρ * R)),
            lintegral_union measurableSet_ball.compl disjoint_compl_right]
  have hinner :
      (∫⁻ z in ball 0 (ρ * R), G z) ≤
        ENNReal.ofReal ((n : ℝ) * ω * (ε ^ (-(1 - s) / s) * R ^ (1 - s) / (1 - s))) *
          TauCeti.totalVariationOn volume ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩ u := by
    have hpt : ∀ z ∈ ball (0 : E) (ρ * R),
        G z ≤ (‖z‖ₑ * K z) *
          TauCeti.totalVariationOn volume ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩ u := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      let Vz : Opens E := ⟨ball x₀ R ∪ ball (x₀ - z) R, isOpen_ball.union isOpen_ball⟩
      have hmaps : ∀ t ∈ Icc (0 : ℝ) 1,
          MapsTo (· + t • z) (Vz : Set E) (ball x₀ ((1 + ρ) * R)) := by
        intro t ht x hx
        rcases hx with hx1 | hx2
        · rw [mem_ball, dist_eq_norm] at hx1 ⊢
          have htri : ‖x + t • z - x₀‖ ≤ ‖x - x₀‖ + t * ‖z‖ := by
            calc ‖x + t • z - x₀‖ = ‖(x - x₀) + t • z‖ := by congr 1; abel
              _ ≤ ‖x - x₀‖ + ‖t • z‖ := norm_add_le _ _
              _ = ‖x - x₀‖ + t * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
          have htz : t * ‖z‖ ≤ ρ * R := by nlinarith [ht.2, norm_nonneg z]
          linarith
        · rw [mem_ball, dist_eq_norm] at hx2 ⊢
          have htri : ‖x + t • z - x₀‖ ≤ ‖x - (x₀ - z)‖ + (1 - t) * ‖z‖ := by
            calc ‖x + t • z - x₀‖ = ‖(x - (x₀ - z)) - (1 - t) • z‖ := by
                  congr 1; module
              _ ≤ ‖x - (x₀ - z)‖ + ‖(1 - t) • z‖ := norm_sub_le _ _
              _ = ‖x - (x₀ - z)‖ + (1 - t) * ‖z‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
          have htz : (1 - t) * ‖z‖ ≤ ρ * R := by nlinarith [ht.1, norm_nonneg z]
          linarith
      have htv := TauCeti.setLIntegral_enorm_comp_add_sub_le_mul_totalVariationOn
        (V := Vz) (Ω := ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩) hloc hmaps
      dsimp only [G, Vz] at htv ⊢
      exact (mul_le_mul' htv le_rfl).trans_eq (mul_right_comm _ _ _)
    calc (∫⁻ z in ball 0 (ρ * R), G z)
        ≤ ∫⁻ z in ball 0 (ρ * R), (‖z‖ₑ * K z) *
            TauCeti.totalVariationOn volume ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩ u :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = (∫⁻ z in ball 0 (ρ * R), ‖z‖ₑ * K z) *
            TauCeti.totalVariationOn volume ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩ u :=
          lintegral_mul_const _ (measurable_id.eNorm.mul hK_meas)
      _ = ENNReal.ofReal ((n : ℝ) * ω * ((ρ * R) ^ (1 - s) / (1 - s))) *
            TauCeti.totalVariationOn volume ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩ u := by
          rw [setLIntegral_ball_norm_mul_nonlocalKernel_eq hs1 hρR_pos]
      _ = ENNReal.ofReal ((n : ℝ) * ω * (ε ^ (-(1 - s) / s) * R ^ (1 - s) / (1 - s))) *
            TauCeti.totalVariationOn volume ⟨ball x₀ ((1 + ρ) * R), isOpen_ball⟩ u := by
          congr 3
          rw [Real.mul_rpow hρ_pos.le hR.le]
          dsimp only [ρ]
          rw [← Real.rpow_mul hε.le, show -1 / s * (1 - s) = -(1 - s) / s by ring]
  have houter :
      (∫⁻ z in (ball 0 (ρ * R))ᶜ, G z) ≤
        ENNReal.ofReal ((4 * (n : ℝ) * ω ^ 2) * (ε * R ^ ((n : ℝ) - s) / s * M)) := by
    have hvol_ball (c : E) : volume (ball c R) = ENNReal.ofReal (ω * R ^ n) := by
      rw [Measure.addHaar_ball_of_pos volume c hR,
        ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne,
        ← measureReal_def, ← ENNReal.ofReal_mul (pow_nonneg hR.le _), mul_comm]
    have hpt_z (z : E) :
        (∫⁻ x in ball x₀ R ∪ ball (x₀ - z) R, ‖u (x + z) - u x‖ₑ) ≤
          ENNReal.ofReal (4 * ω * R ^ n * M) := by
      have hb_shift : ∀ᵐ x ∂volume, ‖u (x + z)‖ ≤ M :=
        (measurePreserving_add_right volume z).quasiMeasurePreserving.ae hbdd
      have hle_ae : ∀ᵐ x ∂volume.restrict (ball x₀ R ∪ ball (x₀ - z) R),
          ‖u (x + z) - u x‖ₑ ≤ ENNReal.ofReal (2 * M) := by
        filter_upwards [ae_restrict_of_ae hbdd, ae_restrict_of_ae hb_shift] with x hx1 hx2
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
      calc (∫⁻ x in ball x₀ R ∪ ball (x₀ - z) R, ‖u (x + z) - u x‖ₑ)
          ≤ ∫⁻ _ in ball x₀ R ∪ ball (x₀ - z) R, ENNReal.ofReal (2 * M) :=
            lintegral_mono_ae hle_ae
        _ = ENNReal.ofReal (2 * M) * volume (ball x₀ R ∪ ball (x₀ - z) R) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (2 * M) * (volume (ball x₀ R) + volume (ball (x₀ - z) R)) :=
            mul_le_mul' le_rfl (measure_union_le _ _)
        _ = ENNReal.ofReal (4 * ω * R ^ n * M) := by
            rw [hvol_ball x₀, hvol_ball (x₀ - z),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    calc (∫⁻ z in (ball 0 (ρ * R))ᶜ, G z)
        ≤ ∫⁻ z in (ball 0 (ρ * R))ᶜ, ENNReal.ofReal (4 * ω * R ^ n * M) * K z :=
          lintegral_mono fun z ↦ mul_le_mul' (hpt_z z) le_rfl
      _ = ENNReal.ofReal (4 * ω * R ^ n * M) * ∫⁻ z in (ball 0 (ρ * R))ᶜ, K z :=
          lintegral_const_mul _ hK_meas
      _ = ENNReal.ofReal (4 * ω * R ^ n * M) *
            ENNReal.ofReal ((n : ℝ) * ω * ((ρ * R) ^ (-s) / s)) := by
          rw [setLIntegral_compl_ball_nonlocalKernel_eq hs0 hρR_pos]
      _ = ENNReal.ofReal ((4 * (n : ℝ) * ω ^ 2) * (ε * R ^ ((n : ℝ) - s) / s * M)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hρs : (ρ * R) ^ (-s) = ε * R ^ (-s) := by
            rw [Real.mul_rpow hρ_pos.le hR.le]
            dsimp only [ρ]
            rw [← Real.rpow_mul hε.le, show -1 / s * -s = 1 by field_simp [hs0.ne'], Real.rpow_one]
          have hRn : R ^ n * R ^ (-s) = R ^ ((n : ℝ) - s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hR, sub_eq_add_neg]
          rw [hρs]
          calc 4 * ω * R ^ n * M * ((n : ℝ) * ω * (ε * R ^ (-s) / s))
              = (4 * (n : ℝ) * ω ^ 2) * (ε * (R ^ n * R ^ (-s)) / s * M) := by ring
            _ = (4 * (n : ℝ) * ω ^ 2) * (ε * R ^ ((n : ℝ) - s) / s * M) := by rw [hRn]
  rw [hsplit]
  have h1 : ENNReal.ofReal ((n : ℝ) * ω * (ε ^ (-(1 - s) / s) * R ^ (1 - s) / (1 - s))) ≤
      ENNReal.ofReal C * ENNReal.ofReal (ε ^ (-(1 - s) / s) * R ^ (1 - s) / (1 - s)) := by
    rw [← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (div_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hR.le _))
        (sub_pos.mpr hs1).le))
  have h2 : ENNReal.ofReal ((4 * (n : ℝ) * ω ^ 2) * (ε * R ^ ((n : ℝ) - s) / s * M)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (ε * R ^ ((n : ℝ) - s) / s * M) := by
    rw [← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (div_nonneg (mul_nonneg hε.le (Real.rpow_nonneg hR.le _)) hs0.le) hM))
  rw [mul_add]
  exact add_le_add (hinner.trans ((mul_le_mul' h1 le_rfl).trans_eq (mul_assoc _ _ _)))
    (houter.trans h2)

/-- **Localized `fractionalPerimeter`--`perimeter` interpolation on balls**: in any
finite-dimensional real inner product space `E` (`1 ≤ Module.finrank ℝ E`), there exists `C > 0`
depending only on `Module.finrank ℝ E` such that for all `0 < s < 1`, `x₀ ∈ E`, `R > 0`, `ε > 0`,
and every null-measurable set `E₀ ⊆ E`,
`fractionalPerimeter s E₀ (ball x₀ R) ≤ C * (ε^{-(1-s)/s} R^{1-s} / (1-s) *
  perimeter volume ⟨ball x₀ ((1 + ε^{-1/s}) * R), isOpen_ball⟩ E₀ + ε R^{dim E - s} / s)`. -/
theorem fractionalPerimeter_ball_le_perimeter_ball (hn : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ (x₀ : E) {R ε : ℝ}, 0 < R → 0 < ε →
      ∀ {E₀ : Set E}, NullMeasurableSet E₀ volume →
        fractionalPerimeter s E₀ (ball x₀ R) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (ε ^ (-(1 - s) / s) * R ^ (1 - s) / (1 - s)) *
              TauCeti.perimeter volume ⟨ball x₀ ((1 + ε ^ (-1 / s)) * R), isOpen_ball⟩ E₀ +
              ENNReal.ofReal (ε * R ^ ((Module.finrank ℝ E : ℝ) - s) / s)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := setLIntegral_compl_prod_compl_ball_le (E := E) hn
  refine ⟨C₀ / 2, half_pos hC₀_pos, fun {s} hs0 hs1 x₀ {R ε} hR hε {E₀} hE₀ ↦ ?_⟩
  have hu_am : AEMeasurable (E₀.indicator (1 : E → ℝ)) volume :=
    aemeasurable_const.indicator₀ hE₀
  have hbdd : ∀ᵐ x ∂volume, ‖E₀.indicator (1 : E → ℝ) x‖ ≤ 1 :=
    Eventually.of_forall fun x ↦ by by_cases hx : x ∈ E₀ <;> simp [hx]
  have hloc : LocallyIntegrableOn (E₀.indicator (1 : E → ℝ))
      (ball x₀ ((1 + ε ^ (-1 / s)) * R)) volume :=
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _).mono hu_am.aestronglyMeasurable
      (hbdd.mono fun _ hx ↦ by simpa using hx)
  have hbound := hC₀ hs0 hs1 x₀ hR hε zero_le_one hu_am hbdd hloc
  rw [setLIntegral_compl_prod_compl_indicator_one s hE₀ measurableSet_ball.nullMeasurableSet,
    mul_one, ← TauCeti.perimeter_def] at hbound
  have h2 : ENNReal.ofReal C₀ = 2 * ENNReal.ofReal (C₀ / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  rw [h2, mul_assoc] at hbound
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hbound

end RestrictedBVInterpolation

end MeasureTheory

end
