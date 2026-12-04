/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.WeakL1

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Uniform Integrability and Bilinear Continuity of Weak $L^1$ Convergence

This module extends `PaperLib.MeasureTheory.Integral.WeakL1` with two classical real-variable
consequences of Dunford--Pettis compactness and Egorov's theorem on compact real intervals:

1. **Uniform integrability of weakly convergent $L^1$ sequences**: every sequence `u : ℕ → ℝ → ℝ`
   converging weakly in `L¹([a, b])` is `UniformIntegrable` at exponent `1` on `Icc a b` and hence
   norm-bounded in `L¹([a, b])`.
2. **Egorov-assisted mixed convergence and Stewart's bilinear weak-$L^1$ continuity**: if `u k ⇀ f`
   weakly in `L¹([a, b])` and `h k → hStar` almost everywhere on `[a, b]` with uniform essential
   boundedness `|h k x| ≤ M`, then `∫ x in Icc a b, u k x * h k x → ∫ x in Icc a b, f x * hStar x`.
   Applying this slicewise yields Stewart's bilinear weak-$L^1$ continuity theorem: for any
   `Ω ∈ L^∞([a₁, b₁] × [a₂, b₂])`, `u k ⇀ f` in `L¹([a₁, b₁])`, and `v k ⇀ g` in `L¹([a₂, b₂])`,
   one has
   `∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * u k x * v k y →
    ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * f x * g y`,
   together with the corresponding `Ioo 0 a` / `Ioo 0 b` specialization.

## Main declarations

* `MeasureTheory.TendstoWeaklyL1On.uniformIntegrable`: weak $L^1$ convergence on `[a, b]` implies
  `UniformIntegrable u 1 (volume.restrict (Icc a b))`.
* `MeasureTheory.TendstoWeaklyL1On.exists_integral_abs_le`: uniform $L^1$ norm bound for weakly
  convergent sequences on `[a, b]`.
* `MeasureTheory.tendsto_integral_mul_of_tendstoWeaklyL1On_of_ae_tendsto`: Egorov-assisted limit
  of `∫ u k * h k` under `u k ⇀ f` and uniformly bounded a.e. convergence `h k → hStar`.
* `MeasureTheory.tendsto_bilinear_integral_of_tendstoWeaklyL1On`,
  `MeasureTheory.tendsto_bilinear_integral_Ioo_of_tendstoWeaklyL1On`: Stewart's bilinear weak-$L^1$
  continuity theorem on `[a₁, b₁] × [a₂, b₂]` and `(0, a) × (0, b)`.
* Positive and negative sharpness witnesses:
  `MeasureTheory.tendsto_bilinear_integral_const_witness`,
  `MeasureTheory.exists_unbounded_kernel_not_tendsto_bilinear_integral`.
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Uniform integrability of weakly convergent $L^1$ sequences -/

/-- Every sequence converging weakly in `L¹(Icc a b)` is uniformly integrable (and $L^1$-bounded)
on `Icc a b`. -/
theorem TendstoWeaklyL1On.uniformIntegrable {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hu : TendstoWeaklyL1On u f a b) :
    UniformIntegrable u 1 (volume.restrict (Icc a b)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let v : ℕ → Lp ℝ 1 μ := fun k ↦ (memLp_one_iff_integrable.2 (hu.integrableOn_seq k)).toLp (u k)
  let fLp : Lp ℝ 1 μ := (memLp_one_iff_integrable.2 hu.integrableOn_limit).toLp f
  have hlim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (v k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) fLp)) :=
    (tendstoWeaklyL1On_iff_tendsto_toWeakSpace hu.integrableOn_seq hu.integrableOn_limit).1 hu
  let K : Set (WeakSpace ℝ (Lp ℝ 1 μ)) :=
    insert (toWeakSpace ℝ (Lp ℝ 1 μ) fLp) (range fun k ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (v k))
  have hK_comp : IsCompact K := hlim.isCompact_insert_range
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hsub : closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' range v) ⊆ K := by
    refine closure_minimal ?_ hK_closed
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact mem_insert_of_mem _ ⟨k, rfl⟩
  have hcomp_cl : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' range v)) :=
    hK_comp.of_isClosed_subset isClosed_closure hsub
  have hui_range := Lp.uniformIntegrable_of_isCompact_closure_toWeakSpace hcomp_cl
  refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hδu⟩ := unifIntegrable_iff.1 hui_range.1 ε hε
    refine ⟨δ, hδ, fun k s hμs ↦ ?_⟩
    have hae : u k =ᵐ[μ] (v k : ℝ → ℝ) :=
      (memLp_one_iff_integrable.2 (hu.integrableOn_seq k)).coeFn_toLp.symm
    rw [eLpNorm_congr_ae hae.restrict]
    exact hδu ⟨v k, mem_range_self k⟩ s hμs
  · refine (iSup_le fun k ↦ ?_).trans_lt hui_range.iSup_eLpNorm_lt
    have hae : u k =ᵐ[μ] (v k : ℝ → ℝ) :=
      (memLp_one_iff_integrable.2 (hu.integrableOn_seq k)).coeFn_toLp.symm
    rw [eLpNorm_congr_ae hae]
    exact le_iSup (fun f : range v ↦ eLpNorm (f : ℝ → ℝ) 1 μ) ⟨v k, mem_range_self k⟩

/-- Every sequence converging weakly in `L¹(Icc a b)` is uniformly $L^1$-norm-bounded on
`Icc a b`. -/
theorem TendstoWeaklyL1On.exists_integral_abs_le {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hu : TendstoWeaklyL1On u f a b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∫ x in Icc a b, |u k x| ≤ M := by
  have hlt := hu.uniformIntegrable.iSup_eLpNorm_lt
  let C : ℝ≥0 := (⨆ k, eLpNorm (u k) 1 (volume.restrict (Icc a b))).toNNReal
  refine ⟨C, C.coe_nonneg, fun k ↦ ?_⟩
  have hint : Integrable (u k) (volume.restrict (Icc a b)) := hu.integrableOn_seq k
  have h1 : ENNReal.ofReal (∫ x in Icc a b, |u k x|) =
      eLpNorm (u k) 1 (volume.restrict (Icc a b)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    simp only [Real.norm_eq_abs]
  have hCk : eLpNorm (u k) 1 (volume.restrict (Icc a b)) ≤ C :=
    (le_iSup (fun i ↦ eLpNorm (u i) 1 (volume.restrict (Icc a b))) k).trans_eq
      (ENNReal.coe_toNNReal hlt.ne).symm
  have h2 : ENNReal.ofReal (∫ x in Icc a b, |u k x|) ≤ ENNReal.ofReal (C : ℝ) := by
    simpa only [h1, ENNReal.ofReal_coe_nnreal] using hCk
  exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).1 h2

/-! ### Egorov-assisted weak-times-bounded convergence -/

/-- If `u k ⇀ f` weakly in `L¹(Icc a b)` and `h k → hStar` a.e. on `Icc a b` with a uniform
essential bound `|h k x| ≤ M`, then `∫ x in Icc a b, u k x * h k x → ∫ x in Icc a b, f x * hStar x`.
-/
theorem tendsto_integral_mul_of_tendstoWeaklyL1On_of_ae_tendsto
    {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {h : ℕ → ℝ → ℝ} {hStar : ℝ → ℝ} {a b M : ℝ}
    (hu : TendstoWeaklyL1On u f a b)
    (hh_meas : ∀ k, AEStronglyMeasurable (h k) (volume.restrict (Icc a b)))
    (hh_bdd : ∀ k, ∀ᵐ x ∂volume.restrict (Icc a b), |h k x| ≤ M)
    (hh_lim : ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto (fun k ↦ h k x) atTop (𝓝 (hStar x))) :
    Tendsto (fun k ↦ ∫ x in Icc a b, u k x * h k x) atTop
      (𝓝 (∫ x in Icc a b, f x * hStar x)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hh_bdd' : ∀ k, ∀ᵐ x ∂μ, |h k x| ≤ M' :=
    fun k ↦ (hh_bdd k).mono fun x hx ↦ hx.trans (le_max_left M 0)
  have hhStar_meas : AEStronglyMeasurable hStar μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hh_meas hh_lim
  have hhStar_bdd : ∀ᵐ x ∂μ, |hStar x| ≤ M' := by
    have h_all : ∀ᵐ x ∂μ, ∀ k, |h k x| ≤ M' := ae_all_iff.2 hh_bdd'
    filter_upwards [hh_lim, h_all] with x hx_lim hx_bdd
    exact le_of_tendsto (continuous_abs.tendsto (hStar x) |>.comp hx_lim)
      (Eventually.of_forall hx_bdd)
  have hweak_star :
      Tendsto (fun k ↦ ∫ x in Icc a b, u k x * hStar x) atTop
        (𝓝 (∫ x in Icc a b, f x * hStar x)) :=
    hu.tendsto_mul hhStar_meas ⟨M', hhStar_bdd⟩
  have hdiff_zero :
      Tendsto (fun k ↦ ∫ x in Icc a b, u k x * (h k x - hStar x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨Mu, hMu0, hMu⟩ := hu.exists_integral_abs_le
    let hui := hu.uniformIntegrable
    have hδ_spec := unifIntegrable_iff'.1 hui.unifIntegrable
    let ε_ui : ℝ := ε / (4 * (2 * M' + 1))
    have hε_ui : 0 < ε_ui := by positivity
    obtain ⟨δ_enn, hδ_enn, hδ_ui⟩ := hδ_spec (ENNReal.ofReal ε_ui) (ENNReal.ofReal_pos.2 hε_ui)
    obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ δ_enn := by
      rcases eq_or_ne δ_enn ∞ with rfl | htop
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨δ_enn.toReal, ENNReal.toReal_pos hδ_enn.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    obtain ⟨t, htm, ht_meas, ht_unif⟩ :=
      tendstoUniformlyOn_of_ae_tendsto' hh_meas hh_lim (ENNReal.ofReal_pos.2 hδpos)
    have hμ_t : μ t ≤ δ_enn := ht_meas.trans hδle
    have hui_t (k : ℕ) : ∫ x in t, |u k x| ∂μ ≤ ε_ui := by
      have hk := hδ_ui k t htm hμ_t
      have hint : Integrable (u k) (μ.restrict t) := (hu.integrableOn_seq k).integrable.restrict
      have heq : eLpNorm (u k) 1 (μ.restrict t) =
          ENNReal.ofReal (∫ x in t, |u k x| ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint]
        simp only [Real.norm_eq_abs]
      rw [heq] at hk
      exact (ENNReal.ofReal_le_ofReal_iff hε_ui.le).1 hk
    let η : ℝ := ε / (2 * (Mu + 1))
    have hη : 0 < η := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at ht_unif
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht_unif η hη)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h_int_sub : Integrable (fun x ↦ u k x * (h k x - hStar x)) μ := by
      have hdiff_meas : AEStronglyMeasurable (fun x ↦ h k x - hStar x) μ :=
        (hh_meas k).sub hhStar_meas
      have hdiff_bdd : ∀ᵐ x ∂μ, ‖h k x - hStar x‖ ≤ 2 * M' := by
        filter_upwards [hh_bdd' k, hhStar_bdd] with x hx1 hx2
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith)
      exact ((hu.integrableOn_seq k).bdd_mul hdiff_meas hdiff_bdd).congr
        (ae_of_all _ fun x ↦ mul_comm _ _)
    have h_split :
        ∫ x, u k x * (h k x - hStar x) ∂μ =
          (∫ x in t, u k x * (h k x - hStar x) ∂μ) +
            ∫ x in tᶜ, u k x * (h k x - hStar x) ∂μ :=
      (integral_add_compl htm h_int_sub).symm
    have h_on_tc : |∫ x in tᶜ, u k x * (h k x - hStar x) ∂μ| ≤ Mu * η := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h_le_ae : ∀ᵐ x ∂(μ.restrict tᶜ),
          |u k x * (h k x - hStar x)| ≤ η * |u k x| := by
        filter_upwards [ae_restrict_mem htm.compl] with x hx
        rw [abs_mul, mul_comm |u k x| _]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [← Real.dist_eq, dist_comm]
        exact (hN k hk x hx).le
      calc ∫ x in tᶜ, |u k x * (h k x - hStar x)| ∂μ
          ≤ ∫ x in tᶜ, η * |u k x| ∂μ :=
            integral_mono_ae h_int_sub.abs.integrableOn
              ((hu.integrableOn_seq k).abs.const_mul η).integrableOn h_le_ae
        _ = η * ∫ x in tᶜ, |u k x| ∂μ := integral_const_mul _ _
        _ ≤ η * ∫ x, |u k x| ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ hη.le
            exact setIntegral_le_integral (hu.integrableOn_seq k).abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)
        _ ≤ η * Mu := mul_le_mul_of_nonneg_left (hMu k) hη.le
        _ = Mu * η := mul_comm _ _
    have h_on_t : |∫ x in t, u k x * (h k x - hStar x) ∂μ| ≤ (2 * M') * ε_ui := by
      refine (abs_integral_le_integral_abs).trans ?_
      have h_le_ae : ∀ᵐ x ∂(μ.restrict t),
          |u k x * (h k x - hStar x)| ≤ (2 * M') * |u k x| := by
        filter_upwards [ae_restrict_of_ae (hh_bdd' k),
          ae_restrict_of_ae hhStar_bdd] with x hx1 hx2
        rw [abs_mul, mul_comm |u k x| _]
        refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
      calc ∫ x in t, |u k x * (h k x - hStar x)| ∂μ
          ≤ ∫ x in t, (2 * M') * |u k x| ∂μ :=
            integral_mono_ae h_int_sub.abs.integrableOn
              ((hu.integrableOn_seq k).abs.const_mul (2 * M')).integrableOn h_le_ae
        _ = (2 * M') * ∫ x in t, |u k x| ∂μ := integral_const_mul _ _
        _ ≤ (2 * M') * ε_ui := mul_le_mul_of_nonneg_left (hui_t k) (by positivity)
    have h1 : Mu * η < ε / 2 := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h2 : (2 * M') * ε_ui < ε / 2 := by
      dsimp only [ε_ui]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    calc |∫ x, u k x * (h k x - hStar x) ∂μ|
        ≤ |∫ x in t, u k x * (h k x - hStar x) ∂μ| +
            |∫ x in tᶜ, u k x * (h k x - hStar x) ∂μ| := by
          rw [h_split]; exact abs_add_le _ _
      _ ≤ (2 * M') * ε_ui + Mu * η := add_le_add h_on_t h_on_tc
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε
  have hsum :
      Tendsto (fun k ↦ (∫ x in Icc a b, u k x * (h k x - hStar x)) +
          ∫ x in Icc a b, u k x * hStar x) atTop
        (𝓝 (0 + ∫ x in Icc a b, f x * hStar x)) :=
    hdiff_zero.add hweak_star
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  have hi1 : Integrable (fun x ↦ u k x * (h k x - hStar x)) μ := by
    have hdiff_bdd : ∀ᵐ x ∂μ, ‖h k x - hStar x‖ ≤ 2 * M' := by
      filter_upwards [hh_bdd' k, hhStar_bdd] with x hx1 hx2
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
    exact ((hu.integrableOn_seq k).bdd_mul ((hh_meas k).sub hhStar_meas) hdiff_bdd).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
  have hi2 : Integrable (fun x ↦ u k x * hStar x) μ :=
    ((hu.integrableOn_seq k).bdd_mul hhStar_meas
      (hhStar_bdd.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-! ### Stewart's bilinear weak-$L^1$ continuity theorem -/

/-- **Bilinear weak-$L^1$ continuity (Stewart 1989, Lemma 4.1)**: if `Ω` is essentially bounded and
`AEStronglyMeasurable` on `Icc a₁ b₁ ×ˢ Icc a₂ b₂`, `u k ⇀ f` weakly in `L¹(Icc a₁ b₁)`, and
`v k ⇀ g` weakly in `L¹(Icc a₂ b₂)`, then
`∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * u k x * v k y →
 ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * f x * g y`. -/
theorem tendsto_bilinear_integral_of_tendstoWeaklyL1On
    {Ω : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {v : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {a₁ b₁ a₂ b₂ : ℝ}
    (hΩ_meas : AEStronglyMeasurable (uncurry Ω)
      (volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂)))
    (hΩ_bdd : ∃ C : ℝ, ∀ᵐ p ∂volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂), |Ω p.1 p.2| ≤ C)
    (hu : TendstoWeaklyL1On u f a₁ b₁)
    (hv : TendstoWeaklyL1On v g a₂ b₂) :
    Tendsto (fun k ↦ ∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * u k x * v k y) atTop
      (𝓝 (∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * f x * g y)) := by
  let μ₁ : Measure ℝ := volume.restrict (Icc a₁ b₁)
  let μ₂ : Measure ℝ := volume.restrict (Icc a₂ b₂)
  have hprod : volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂) = μ₁.prod μ₂ := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  rw [hprod] at hΩ_meas hΩ_bdd
  obtain ⟨C, hC⟩ := hΩ_bdd
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ᵐ p ∂(μ₁.prod μ₂), |Ω p.1 p.2| ≤ C' :=
    hC.mono fun p hp ↦ hp.trans (le_max_left C 0)
  have hΩ_slice_meas : ∀ᵐ x ∂μ₁, AEStronglyMeasurable (fun y ↦ Ω x y) μ₂ :=
    hΩ_meas.prodMk_left
  have hΩ_slice_bdd : ∀ᵐ x ∂μ₁, ∀ᵐ y ∂μ₂, |Ω x y| ≤ C' :=
    Measure.ae_ae_of_ae_prod hC'
  obtain ⟨Mv, hMv0, hMv⟩ := hv.exists_integral_abs_le
  let h : ℕ → ℝ → ℝ := fun k x ↦ ∫ y in Icc a₂ b₂, Ω x y * v k y
  let hStar : ℝ → ℝ := fun x ↦ ∫ y in Icc a₂ b₂, Ω x y * g y
  have hh_meas : ∀ k, AEStronglyMeasurable (h k) μ₁ := fun k ↦ by
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Ω p.1 p.2 * v k p.2) (μ₁.prod μ₂) :=
      hΩ_meas.mul ((hv.integrableOn_seq k).aestronglyMeasurable.comp_snd)
    exact hprod_meas.integral_prod_right'
  have hh_bdd : ∀ k, ∀ᵐ x ∂μ₁, |h k x| ≤ C' * Mv := fun k ↦ by
    filter_upwards [hΩ_slice_meas, hΩ_slice_bdd] with x hx_meas hx_bdd
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_vk : Integrable (v k) μ₂ := hv.integrableOn_seq k
    have hint_prod : Integrable (fun y ↦ |Ω x y * v k y|) μ₂ :=
      (hint_vk.bdd_mul hx_meas
        (hx_bdd.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hy)).abs
    calc ∫ y, |Ω x y * v k y| ∂μ₂
        ≤ ∫ y, C' * |v k y| ∂μ₂ := by
          refine integral_mono_ae hint_prod (hint_vk.abs.const_mul C') ?_
          filter_upwards [hx_bdd] with y hy
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
      _ = C' * ∫ y, |v k y| ∂μ₂ := integral_const_mul _ _
      _ ≤ C' * Mv := mul_le_mul_of_nonneg_left (hMv k) hC'0
  have hh_lim : ∀ᵐ x ∂μ₁, Tendsto (fun k ↦ h k x) atTop (𝓝 (hStar x)) := by
    filter_upwards [hΩ_slice_meas, hΩ_slice_bdd] with x hx_meas hx_bdd
    have hlim := hv.tendsto_mul hx_meas ⟨C', hx_bdd⟩
    have hswap_seq : ∀ k, ∫ y in Icc a₂ b₂, v k y * Ω x y = h k x := fun k ↦
      integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
    have hswap_lim : ∫ y in Icc a₂ b₂, g y * Ω x y = hStar x :=
      integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
    simpa only [hswap_seq, hswap_lim] using hlim
  have hmain := tendsto_integral_mul_of_tendstoWeaklyL1On_of_ae_tendsto hu hh_meas hh_bdd hh_lim
  have heq_seq (k : ℕ) :
      (∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * u k x * v k y) =
        ∫ x in Icc a₁ b₁, u k x * h k x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    calc (∫ y in Icc a₂ b₂, Ω x y * u k x * v k y)
        = ∫ y in Icc a₂ b₂, u k x * (Ω x y * v k y) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      _ = u k x * h k x := integral_const_mul _ _
  have heq_lim :
      (∫ x in Icc a₁ b₁, ∫ y in Icc a₂ b₂, Ω x y * f x * g y) =
        ∫ x in Icc a₁ b₁, f x * hStar x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    calc (∫ y in Icc a₂ b₂, Ω x y * f x * g y)
        = ∫ y in Icc a₂ b₂, f x * (Ω x y * g y) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      _ = f x * hStar x := integral_const_mul _ _
  simpa only [heq_seq, heq_lim] using hmain

/-- Specialization of `tendsto_bilinear_integral_of_tendstoWeaklyL1On` to open intervals
`(0, a) × (0, b)`. -/
theorem tendsto_bilinear_integral_Ioo_of_tendstoWeaklyL1On
    {Ω : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {v : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {a b : ℝ}
    (hΩ_meas : AEStronglyMeasurable (uncurry Ω)
      (volume.restrict (Ioo 0 a ×ˢ Ioo 0 b)))
    (hΩ_bdd : ∃ C : ℝ, ∀ᵐ p ∂volume.restrict (Ioo 0 a ×ˢ Ioo 0 b), |Ω p.1 p.2| ≤ C)
    (hu : TendstoWeaklyL1On u f 0 a)
    (hv : TendstoWeaklyL1On v g 0 b) :
    Tendsto (fun k ↦ ∫ x in Ioo 0 a, ∫ y in Ioo 0 b, Ω x y * u k x * v k y) atTop
      (𝓝 (∫ x in Ioo 0 a, ∫ y in Ioo 0 b, Ω x y * f x * g y)) := by
  have hIoo_ae (c : ℝ) : (volume.restrict (Icc (0 : ℝ) c) : Measure ℝ) =
      volume.restrict (Ioo (0 : ℝ) c) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hprod_ae :
      volume.restrict (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) b) =
        volume.restrict (Ioo (0 : ℝ) a ×ˢ Ioo (0 : ℝ) b) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← Measure.prod_restrict,
      hIoo_ae a, hIoo_ae b]
  rw [← hprod_ae] at hΩ_meas hΩ_bdd
  have hlim := tendsto_bilinear_integral_of_tendstoWeaklyL1On hΩ_meas hΩ_bdd hu hv
  have hset_eq (φ ψ : ℝ → ℝ) :
      (∫ x in Icc (0 : ℝ) a, ∫ y in Icc (0 : ℝ) b, Ω x y * φ x * ψ y) =
        ∫ x in Ioo (0 : ℝ) a, ∫ y in Ioo (0 : ℝ) b, Ω x y * φ x * ψ y := by
    rw [hIoo_ae a]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [hIoo_ae b]
  simpa only [hset_eq] using hlim

/-! ### Positive and sharpness witnesses -/

/-- Positive witness for `tendsto_bilinear_integral_Ioo_of_tendstoWeaklyL1On` on `(0, 1) × (0, 2)`
with `Ω x y = 1`. -/
theorem tendsto_bilinear_integral_const_witness :
    Tendsto (fun _ : ℕ ↦ ∫ _x in Ioo (0 : ℝ) 1, ∫ _y in Ioo (0 : ℝ) 2, (1 : ℝ) * 1 * 1)
      atTop (𝓝 (2 : ℝ)) := by
  have heval : (∫ _x in Ioo (0 : ℝ) 1, ∫ _y in Ioo (0 : ℝ) 2, (1 : ℝ) * 1 * 1) = 2 := by
    simp
  simp only [heval]
  exact tendsto_const_nhds

/-- Sharpness witness: dropping essential boundedness of `Ω` allows bilinear integrals of weakly
convergent `L¹` sequences (`u_k(x) = √(k+1) 1_{(0, 1/(k+1))}(x) ⇀ 0` in `L¹([0, 1])` against
`Ω(x, y) = x^(-1/2)`) to equal `2` for all `k` rather than converging to `0`. -/
theorem exists_unbounded_kernel_not_tendsto_bilinear_integral :
    ∃ (Ω : ℝ → ℝ → ℝ) (u : ℕ → ℝ → ℝ),
      AEStronglyMeasurable (uncurry Ω) (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ∧
      TendstoWeaklyL1On u (fun _ ↦ 0) 0 1 ∧
      TendstoWeaklyL1On (fun _ _ ↦ 1) (fun _ ↦ 1) 0 1 ∧
      ¬ Tendsto (fun k ↦ ∫ x in Icc (0 : ℝ) 1, ∫ _y in Icc (0 : ℝ) 1, Ω x _y * u k x * 1)
        atTop (𝓝 (∫ x in Icc (0 : ℝ) 1, ∫ _y in Icc (0 : ℝ) 1, Ω x _y * 0 * 1)) := by
  let Ω : ℝ → ℝ → ℝ := fun x _ ↦ x ^ (-(1 / 2 : ℝ))
  let u : ℕ → ℝ → ℝ := fun k x ↦
    if x ∈ Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹) then Real.sqrt (k + 1 : ℝ) else 0
  have hΩ_meas : AEStronglyMeasurable (uncurry Ω)
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (measurable_fst.pow_const _).aestronglyMeasurable
  have hu_int (k : ℕ) : IntegrableOn (u k) (Icc (0 : ℝ) 1) := by
    have hu_eq : u k = (Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
        (fun _ ↦ Real.sqrt (k + 1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)
      · rw [indicator_of_mem hx]
        exact ite_eq_left_iff.2 fun h ↦ False.elim (h hx)
      · rw [indicator_of_notMem hx]
        exact ite_eq_right_iff.2 fun h ↦ False.elim (hx h)
    rw [hu_eq]
    refine Integrable.mono' (integrableOn_const (C := Real.sqrt (k + 1 : ℝ))
      (s := Icc (0 : ℝ) 1) (hs := measure_Icc_lt_top.ne)) ?_ ?_
    · exact ((measurable_const : Measurable fun _ : ℝ ↦ Real.sqrt (k + 1 : ℝ)).indicator
        measurableSet_Ioo).aestronglyMeasurable
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹) <;>
        simp [hx, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hu_weak : TendstoWeaklyL1On u (fun _ ↦ 0) 0 1 := by
    rw [tendstoWeaklyL1On_iff]
    refine ⟨hu_int, integrableOn_zero, fun g hg ⟨C, hC⟩ ↦ ?_⟩
    simp only [zero_mul, integral_zero]
    let C' : ℝ := max C 0
    have hC' : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |g x| ≤ C' :=
      hC.mono fun x hx ↦ hx.trans (le_max_left C 0)
    have hle (k : ℕ) : |∫ x in Icc (0 : ℝ) 1, u k x * g x| ≤ C' / Real.sqrt (k + 1 : ℝ) := by
      refine (abs_integral_le_integral_abs).trans ?_
      have hint_prod : Integrable (fun x ↦ u k x * g x) (volume.restrict (Icc (0 : ℝ) 1)) :=
        ((hu_int k).bdd_mul hg (hC'.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)).congr
          (ae_of_all _ fun x ↦ mul_comm _ _)
      have h_ae : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
          |u k x * g x| ≤ C' * ((Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
            (fun _ ↦ Real.sqrt (k + 1 : ℝ)) x) := by
        filter_upwards [hC'] with x hx
        dsimp only [u]
        rw [abs_mul]
        split_ifs with hmem
        · rw [indicator_of_mem hmem, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm C']
          exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
        · simp [indicator_of_notMem hmem]
      have h_ind_int : Integrable (fun x ↦ C' * ((Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
          (fun _ ↦ Real.sqrt (k + 1 : ℝ)) x)) (volume.restrict (Icc (0 : ℝ) 1)) := by
        have hbase : Integrable ((Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
            (fun _ ↦ Real.sqrt (k + 1 : ℝ))) (volume.restrict (Icc (0 : ℝ) 1)) :=
          (integrableOn_const (C := Real.sqrt (k + 1 : ℝ)) (s := Icc (0 : ℝ) 1)
            (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioo
        exact hbase.const_mul C'
      have h1 : ∫ x in Icc (0 : ℝ) 1, |u k x * g x| ≤
          ∫ x in Icc (0 : ℝ) 1, C' * ((Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
            (fun _ ↦ Real.sqrt (k + 1 : ℝ)) x) :=
        integral_mono_ae hint_prod.abs h_ind_int h_ae
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hsub : Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹) ⊆ Icc 0 1 := fun x hx ↦
        ⟨hx.1.le, hx.2.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩
      have h2 : (∫ x in Icc (0 : ℝ) 1, C' * ((Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
          (fun _ ↦ Real.sqrt (k + 1 : ℝ)) x)) = C' / Real.sqrt (k + 1 : ℝ) := by
        rw [integral_const_mul, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (inv_nonneg.2 hk1.le)]
        have hsq : Real.sqrt (k + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk1).ne'
        calc C' * (((k + 1 : ℝ)⁻¹) * Real.sqrt (k + 1 : ℝ))
            = C' * (Real.sqrt (k + 1 : ℝ) / (k + 1 : ℝ)) := by ring
          _ = C' * (Real.sqrt (k + 1 : ℝ) / (Real.sqrt (k + 1 : ℝ) * Real.sqrt (k + 1 : ℝ))) := by
              rw [Real.mul_self_sqrt hk1.le]
          _ = C' / Real.sqrt (k + 1 : ℝ) := by field_simp [hsq]
      exact h1.trans_eq h2
    have htend : Tendsto (fun k : ℕ ↦ C' / Real.sqrt (k + 1 : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k : ℕ ↦ Real.sqrt (k + 1 : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop hsq
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hle htend
  refine ⟨Ω, u, hΩ_meas, hu_weak, tendstoWeaklyL1On_const 1 0 1, ?_⟩
  have hlim_zero : (∫ x in Icc (0 : ℝ) 1, ∫ _y in Icc (0 : ℝ) 1, Ω x _y * 0 * 1) = 0 := by simp
  rw [hlim_zero]
  have heval (k : ℕ) :
      (∫ x in Icc (0 : ℝ) 1, ∫ _y in Icc (0 : ℝ) 1, Ω x _y * u k x * 1) = 2 := by
    have hinner (x : ℝ) :
        (∫ _y in Icc (0 : ℝ) 1, Ω x _y * u k x * 1) = x ^ (-(1 / 2 : ℝ)) * u k x := by
      simp [Ω]
    simp_rw [hinner]
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hsub : Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹) ⊆ Icc 0 1 := fun x hx ↦
      ⟨hx.1.le, hx.2.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))⟩
    have hind : (fun x ↦ x ^ (-(1 / 2 : ℝ)) * u k x) =
        (Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹)).indicator
          (fun x ↦ Real.sqrt (k + 1 : ℝ) * x ^ (-(1 / 2 : ℝ))) := by
      ext x
      dsimp only [u]
      split_ifs with hx
      · simp [indicator_of_mem hx, mul_comm]
      · simp [indicator_of_notMem hx]
    rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left hsub]
    have hIoc : (∫ x in Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹),
          Real.sqrt (k + 1 : ℝ) * x ^ (-(1 / 2 : ℝ))) =
          Real.sqrt (k + 1 : ℝ) * ∫ x in (0 : ℝ)..(k + 1 : ℝ)⁻¹, x ^ (-(1 / 2 : ℝ)) := by
      rw [integral_const_mul, intervalIntegral.integral_of_le (inv_nonneg.2 hk1.le),
        ← integral_Ioc_eq_integral_Ioo]
    rw [hIoc, _root_.integral_rpow (Or.inl (by norm_num)),
      Real.zero_rpow (by norm_num), sub_zero]
    have hpow : ((k + 1 : ℝ)⁻¹) ^ (-(1 / 2 : ℝ) + 1) = (Real.sqrt (k + 1 : ℝ))⁻¹ := by
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.inv_rpow hk1.le, Real.sqrt_eq_rpow]
    rw [hpow, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have hsq : Real.sqrt (k + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk1).ne'
    field_simp [hsq]
  simp_rw [heval]
  intro htwo
  have : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htwo
  norm_num at this

end MeasureTheory
