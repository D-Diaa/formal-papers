module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Contour Shifts and Dominated Holomorphy Under the Integral Sign

This module provides complex-analytic integral tools used in the meromorphic continuation of
multivariate height zeta functions:

1. **One-dimensional horizontal strip contour shift** (`integral_shift_imag_oneD`): for a
   holomorphic function on the closed horizontal strip `-a ≤ Im(z) ≤ 0` that is integrable along
   both boundary lines and decays uniformly on vertical segments as `|Re(z)| → ∞`, the integral
   along `ℝ` equals the integral along `ℝ - a i`.
2. **Multivariate contour shift along a fixed real direction** (`integral_shift_imag_pi` and
   `integral_shift_imag_pi_of_decay`): shifting the integration contour of an integral over
   `Fin m → ℝ` by `-i η` via a measure-preserving shear decomposition and Fubini's theorem.
3. **Dominated differentiation and holomorphy under the integral sign**
   (`hasDerivAt_integral_of_dominated` and `analyticOnNhd_integral_of_dominated`): a locally
   integrably dominated family of holomorphic functions integrates to a holomorphic function,
   proved via Cauchy's derivative estimate on concentric disks.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open Complex Filter MeasureTheory Metric Set Topology

/-! ### Section 1: One-Dimensional Strip Contour Shift -/

private lemma vertical_segment_tendsto_zero {g : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hdecay : ∀ ε > 0, ∃ R₀ : ℝ, ∀ u : ℝ, R₀ ≤ |u| → ∀ v ∈ Icc (-a) 0,
      ‖g ((u : ℂ) + (v : ℂ) * I)‖ ≤ ε)
    (s : ℝ) (hs : |s| = 1) :
    Tendsto (fun R : ℝ ↦ ∫ v in (-a)..0, g (((s * R : ℝ) : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · filter_upwards with R
    simp [hε]
  · obtain ⟨R₀, hR₀⟩ := hdecay (ε / (2 * a)) (by positivity)
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR0 : R₀ ≤ |s * R| := by
      rw [abs_mul, hs, one_mul, abs_of_nonneg (le_trans (le_max_right _ _) hR)]
      exact le_trans (le_max_left _ _) hR
    rw [dist_zero_right]
    have hbound : ‖∫ v in (-a)..0, g (((s * R : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
        (ε / (2 * a)) * |0 - (-a)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      have hv' : v ∈ Icc (-a) 0 := by
        rw [uIoc_of_le (by linarith)] at hv
        exact ⟨hv.1.le, hv.2⟩
      exact hR₀ (s * R) hR0 v hv'
    have habs : |0 - (-a)| = a := by
      rw [sub_neg_eq_add, zero_add, abs_of_pos ha_pos]
    rw [habs] at hbound
    have hlt : (ε / (2 * a)) * a < ε := by
      have ha0 : a ≠ 0 := ha_pos.ne'
      field_simp
      linarith
    exact lt_of_le_of_lt hbound hlt

/-- **One-dimensional Cauchy contour shift across a horizontal strip.**
If `g : ℂ → ℂ` is holomorphic on the closed strip `{z | -a ≤ z.im ∧ z.im ≤ 0}` (`0 ≤ a`),
integrable on the top and bottom boundary lines, and decays uniformly on vertical segments as
`|Re(z)| → ∞`, then the integrals along `ℝ` and `ℝ - a i` coincide. -/
theorem integral_shift_imag_oneD {g : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hdiff : DifferentiableOn ℂ g {z : ℂ | -a ≤ z.im ∧ z.im ≤ 0})
    (hint₀ : Integrable (fun u : ℝ ↦ g (u : ℂ)))
    (hint₁ : Integrable (fun u : ℝ ↦ g ((u : ℂ) - (a : ℂ) * I)))
    (hdecay : ∀ ε > 0, ∃ R₀ : ℝ, ∀ u : ℝ, R₀ ≤ |u| → ∀ v ∈ Icc (-a) 0,
      ‖g ((u : ℂ) + (v : ℂ) * I)‖ ≤ ε) :
    (∫ u : ℝ, g (u : ℂ)) = ∫ u : ℝ, g ((u : ℂ) - (a : ℂ) * I) := by
  have hrect : ∀ R : ℝ, 0 ≤ R →
      (∫ u in (-R)..R, g ((u : ℂ) - (a : ℂ) * I)) - (∫ u in (-R)..R, g (u : ℂ)) +
      I • (∫ v in (-a)..0, g ((R : ℂ) + (v : ℂ) * I)) -
      I • (∫ v in (-a)..0, g (((-R : ℝ) : ℂ) + (v : ℂ) * I)) = 0 := by
    intro R hR
    let z : ℂ := (-R : ℝ) + (-a : ℝ) * I
    let w : ℂ := (R : ℝ) + (0 : ℝ) * I
    have hzre : z.re = -R := by simp [z]
    have hwre : w.re = R := by simp [w]
    have hzim : z.im = -a := by simp [z]
    have hwim : w.im = 0 := by simp [w]
    have hsub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {ζ : ℂ | -a ≤ ζ.im ∧ ζ.im ≤ 0} := by
      intro ζ hζ
      have him : ζ.im ∈ Set.uIcc (-a) 0 := by
        simpa [hzim, hwim] using hζ.2
      rwa [Set.uIcc_of_le (by linarith)] at him
    have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
      (hdiff.mono hsub)
    simp only [hzre, hwre, hzim, hwim, ofReal_neg, ofReal_zero, zero_mul, add_zero,
      neg_mul, ← sub_eq_add_neg] at hzero
    simpa [ofReal_neg] using hzero
  have htop : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, g (u : ℂ)) atTop
      (𝓝 (∫ u : ℝ, g (u : ℂ))) :=
    intervalIntegral_tendsto_integral hint₀ tendsto_neg_atTop_atBot tendsto_id
  have hbot : Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, g ((u : ℂ) - (a : ℂ) * I)) atTop
      (𝓝 (∫ u : ℝ, g ((u : ℂ) - (a : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint₁ tendsto_neg_atTop_atBot tendsto_id
  have hvpos : Tendsto (fun R : ℝ ↦ ∫ v in (-a)..0, g ((R : ℂ) + (v : ℂ) * I)) atTop (𝓝 0) := by
    simpa using vertical_segment_tendsto_zero ha hdecay 1 (by simp)
  have hvneg : Tendsto (fun R : ℝ ↦ ∫ v in (-a)..0, g (((-R : ℝ) : ℂ) + (v : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using vertical_segment_tendsto_zero ha hdecay (-1) (by simp)
  have hlim : Tendsto
      (fun R : ℝ ↦ (∫ u in (-R)..R, g ((u : ℂ) - (a : ℂ) * I)) - (∫ u in (-R)..R, g (u : ℂ)) +
        I • (∫ v in (-a)..0, g ((R : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-a)..0, g (((-R : ℝ) : ℂ) + (v : ℂ) * I)))
      atTop
      (𝓝 ((∫ u : ℝ, g ((u : ℂ) - (a : ℂ) * I)) - (∫ u : ℝ, g (u : ℂ)) +
        I • (0 : ℂ) - I • (0 : ℂ))) :=
    ((hbot.sub htop).add (hvpos.const_smul I)).sub (hvneg.const_smul I)
  have hzero_lim : Tendsto
      (fun R : ℝ ↦ (∫ u in (-R)..R, g ((u : ℂ) - (a : ℂ) * I)) - (∫ u in (-R)..R, g (u : ℂ)) +
        I • (∫ v in (-a)..0, g ((R : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (-a)..0, g (((-R : ℝ) : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hrect R hR).symm
  have heq := tendsto_nhds_unique hlim hzero_lim
  simp only [smul_zero, add_zero, sub_zero, sub_eq_zero] at heq
  exact heq.symm

/-! ### Section 2: Multivariate Contour Shift Along a Direction -/

private def shearEquiv {n : ℕ} (v : Fin n → ℝ) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) where
  toFun p := (p.1, p.2 + p.1 • v)
  invFun p := (p.1, p.2 - p.1 • v)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    refine Measurable.prodMk measurable_fst ?_
    exact measurable_snd.add (measurable_fst.smul measurable_const)
  measurable_invFun := by
    refine Measurable.prodMk measurable_fst ?_
    exact measurable_snd.sub (measurable_fst.smul measurable_const)

private lemma measurePreserving_shearEquiv {n : ℕ} (v : Fin n → ℝ) :
    MeasurePreserving (shearEquiv v)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  refine ⟨(shearEquiv v).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearEquiv v).measurable hs,
    Measure.prod_apply ((shearEquiv v).measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun u ↦ ?_
  have hpre : Prod.mk u ⁻¹' (shearEquiv v ⁻¹' s) =
      (fun w : Fin n → ℝ ↦ w + u • v) ⁻¹' (Prod.mk u ⁻¹' s) := by
    ext w
    rfl
  rw [hpre, measure_preimage_add_right]

private noncomputable def scaleFstEquiv {n : ℕ} (c : ℝ) (hc : c ≠ 0) :
    (ℝ × (Fin n → ℝ)) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
  (MeasurableEquiv.mulLeft₀ c hc).prodCongr (MeasurableEquiv.refl (Fin n → ℝ))

private lemma map_scaleFstEquiv {n : ℕ} (c : ℝ) (hc : c ≠ 0) :
    Measure.map (scaleFstEquiv c hc)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) =
      ENNReal.ofReal |c|⁻¹ • ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  have h1 : Measure.map (MeasurableEquiv.mulLeft₀ c hc) (volume : Measure ℝ) =
      ENNReal.ofReal |c|⁻¹ • (volume : Measure ℝ) := by
    ext s hs
    rw [Measure.map_apply (MeasurableEquiv.mulLeft₀ c hc).measurable hs,
      smul_apply, smul_eq_mul]
    simpa [MeasurableEquiv.mulLeft₀] using Real.volume_preimage_mul_left hc s
  change Measure.map (Prod.map (MeasurableEquiv.mulLeft₀ c hc) id) _ = _
  rw [← Measure.map_prod_map _ _ (MeasurableEquiv.mulLeft₀ c hc).measurable measurable_id,
    Measure.map_id, h1, Measure.prod_smul_left]

private lemma insertNth_shear_eq {n : ℕ} (k : Fin (n + 1)) (η : Fin (n + 1) → ℝ)
    (hηk : η k ≠ 0) (t : ℝ) (w : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
      (shearEquiv ((η k)⁻¹ • k.removeNth η) (scaleFstEquiv (η k) hηk (t, w))) =
      k.insertNth (α := fun _ ↦ ℝ) 0 w + t • η := by
  have hΨ : scaleFstEquiv (η k) hηk (t, w) = (η k * t, w) := rfl
  rw [hΨ]
  ext j
  refine Fin.succAboveCases k ?_ ?_ j
  · simp [shearEquiv, mul_comm]
  · intro i
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, shearEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.removeNth_apply]
    field_simp

private lemma integrable_and_integral_shear {n : ℕ} (k : Fin (n + 1)) (η : Fin (n + 1) → ℝ)
    (hηk : η k ≠ 0) {f : (Fin (n + 1) → ℝ) → ℂ} (hf : Integrable f) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (k.insertNth (α := fun _ ↦ ℝ) 0 p.2 + p.1 • η))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) ∧
      (∫ x : Fin (n + 1) → ℝ, f x) =
        |η k| • ∫ p : ℝ × (Fin n → ℝ), f (k.insertNth (α := fun _ ↦ ℝ) 0 p.2 + p.1 • η)
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  let Φ := shearEquiv ((η k)⁻¹ • k.removeNth η)
  let eΦ : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) := Φ.trans e.symm
  let Ψ := scaleFstEquiv (n := n) (η k) hηk
  have he : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  have hΦ := measurePreserving_shearEquiv ((η k)⁻¹ • k.removeNth η)
  have hcomp : MeasurePreserving eΦ
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := he.comp hΦ
  have hf1 : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ f (eΦ q))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    hcomp.integrable_comp_of_integrable hf
  have hmap := map_scaleFstEquiv (n := n) (η k) hηk
  have hpos : 0 < |η k| := abs_pos.mpr hηk
  have hctop : ENNReal.ofReal |η k|⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf2 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (eΦ (Ψ p)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    change Integrable ((fun q : ℝ × (Fin n → ℝ) ↦ f (eΦ q)) ∘ Ψ) _
    rw [← integrable_map_equiv Ψ, hmap]
    exact hf1.smul_measure hctop
  have heq_fun : (fun p : ℝ × (Fin n → ℝ) ↦ f (eΦ (Ψ p))) =
      (fun p : ℝ × (Fin n → ℝ) ↦ f (k.insertNth (α := fun _ ↦ ℝ) 0 p.2 + p.1 • η)) := by
    funext ⟨t, w⟩
    exact congrArg f (insertNth_shear_eq k η hηk t w)
  refine ⟨heq_fun ▸ hf2, ?_⟩
  have hint1 : (∫ x : Fin (n + 1) → ℝ, f x) =
      ∫ q : ℝ × (Fin n → ℝ), f (eΦ q)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (hcomp.integral_comp' (g := f)).symm
  have hint2 : (∫ p : ℝ × (Fin n → ℝ), f (eΦ (Ψ p))
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))) =
      |η k|⁻¹ • ∫ q : ℝ × (Fin n → ℝ), f (eΦ q)
        ∂((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    have hme := integral_map_equiv (μ := (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      Ψ (fun q ↦ f (eΦ q))
    rw [← hme, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
  rw [← heq_fun, hint2, hint1, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- **Multivariate horizontal strip contour shift along a fixed real vector `η`.**
If `g : (Fin m → ℂ) → ℂ` is holomorphic along every complex line `z ↦ x + z η` in the strip
`-1 ≤ Im(z) ≤ 0`, integrable on `ℝᵐ` and on `ℝᵐ - i η`, and decays uniformly on vertical
segments along every line parallel to `η` when `η ≠ 0`, then shifting the integration contour
by `-i η` leaves the integral unchanged. -/
theorem integral_shift_imag_pi {m : ℕ} {g : (Fin m → ℂ) → ℂ} (η : Fin m → ℝ)
    (hdiff : ∀ x : Fin m → ℝ, DifferentiableOn ℂ
      (fun z : ℂ ↦ g (fun j ↦ (x j : ℂ) + z * (η j : ℂ)))
      {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0})
    (hint₀ : Integrable (fun x : Fin m → ℝ ↦ g (fun j ↦ (x j : ℂ))))
    (hint₁ : Integrable (fun x : Fin m → ℝ ↦
      g (fun j ↦ (x j : ℂ) - I * (η j : ℂ))))
    (hdecay : η ≠ 0 → ∀ w : Fin m → ℝ, ∀ ε > 0, ∃ R₀ : ℝ, ∀ u : ℝ, R₀ ≤ |u| →
      ∀ v ∈ Icc (-1 : ℝ) 0,
        ‖g (fun j ↦ (w j : ℂ) + ((u : ℂ) + (v : ℂ) * I) * (η j : ℂ))‖ ≤ ε) :
    (∫ x : Fin m → ℝ, g (fun j ↦ (x j : ℂ))) =
      ∫ x : Fin m → ℝ, g (fun j ↦ (x j : ℂ) - I * (η j : ℂ)) := by
  by_cases hη : η = 0
  · subst hη
    simp
  · cases m with
    | zero =>
      exact False.elim (hη (Subsingleton.elim _ _))
    | succ n =>
      have hex : ∃ k : Fin (n + 1), η k ≠ 0 := by
        by_contra h
        push Not at h
        exact hη (funext h)
      obtain ⟨k, hηk⟩ := hex
      obtain ⟨hprod₀, heq₀⟩ := integrable_and_integral_shear k η hηk hint₀
      obtain ⟨hprod₁, heq₁⟩ := integrable_and_integral_shear k η hηk hint₁
      rw [heq₀, heq₁]
      congr 1
      rw [integral_prod_symm _ hprod₀, integral_prod_symm _ hprod₁]
      have hae₀ : ∀ᵐ (w : Fin n → ℝ) ∂volume,
          Integrable (fun u : ℝ ↦
            g (fun j ↦ ((k.insertNth (α := fun _ ↦ ℝ) 0 w + u • η) j : ℂ))) :=
        hprod₀.prod_left_ae
      have hae₁ : ∀ᵐ (w : Fin n → ℝ) ∂volume,
          Integrable (fun u : ℝ ↦
            g (fun j ↦
              ((k.insertNth (α := fun _ ↦ ℝ) 0 w + u • η) j : ℂ) - I * (η j : ℂ))) :=
        hprod₁.prod_left_ae
      refine integral_congr_ae ?_
      filter_upwards [hae₀, hae₁] with w hw₀ hw₁
      let gw : ℂ → ℂ := fun z ↦
        g (fun j ↦ ((k.insertNth (α := fun _ ↦ ℝ) 0 w j : ℝ) : ℂ) + z * (η j : ℂ))
      have hgw_u : (fun u : ℝ ↦ gw (u : ℂ)) =
          (fun u : ℝ ↦ g (fun j ↦ ((k.insertNth (α := fun _ ↦ ℝ) 0 w + u • η) j : ℂ))) := by
        funext u
        simp [gw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hgw_shift : (fun u : ℝ ↦ gw ((u : ℂ) - (1 : ℝ) * I)) =
          (fun u : ℝ ↦
            g (fun j ↦
              ((k.insertNth (α := fun _ ↦ ℝ) 0 w + u • η) j : ℂ) - I * (η j : ℂ))) := by
        funext u
        dsimp only [gw]
        congr 1
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul, ofReal_one,
          one_mul]
        ring
      have h1D := integral_shift_imag_oneD (g := gw) (a := 1) zero_le_one
        (hdiff (k.insertNth (α := fun _ ↦ ℝ) 0 w))
        (hgw_u ▸ hw₀)
        (hgw_shift ▸ hw₁)
        (fun ε hε ↦ hdecay hη (k.insertNth (α := fun _ ↦ ℝ) 0 w) ε hε)
      simpa only [hgw_u, hgw_shift] using h1D

/-- **Multivariate contour shift under polynomial strip decay.**
Convenience corollary of `integral_shift_imag_pi` when `‖g(x + i v η)‖ ≤ C / (1 + ‖x‖₂²) ^ α`
for some exponent `α > 0` uniformly for `v ∈ [-1, 0]`. -/
theorem integral_shift_imag_pi_of_decay {m : ℕ} {g : (Fin m → ℂ) → ℂ} (η : Fin m → ℝ)
    {C α : ℝ} (hα : 0 < α)
    (hdiff : ∀ x : Fin m → ℝ, DifferentiableOn ℂ
      (fun z : ℂ ↦ g (fun j ↦ (x j : ℂ) + z * (η j : ℂ)))
      {z : ℂ | -1 ≤ z.im ∧ z.im ≤ 0})
    (hint₀ : Integrable (fun x : Fin m → ℝ ↦ g (fun j ↦ (x j : ℂ))))
    (hint₁ : Integrable (fun x : Fin m → ℝ ↦
      g (fun j ↦ (x j : ℂ) - I * (η j : ℂ))))
    (hbound : ∀ (x : Fin m → ℝ) (v : ℝ), v ∈ Icc (-1 : ℝ) 0 →
      ‖g (fun j ↦ (x j : ℂ) + (v : ℂ) * I * (η j : ℂ))‖ ≤
        C / (1 + ∑ j : Fin m, (x j) ^ 2) ^ α) :
    (∫ x : Fin m → ℝ, g (fun j ↦ (x j : ℂ))) =
      ∫ x : Fin m → ℝ, g (fun j ↦ (x j : ℂ) - I * (η j : ℂ)) := by
  refine integral_shift_imag_pi η hdiff hint₀ hint₁ ?_
  intro hη w ε hε
  have hex : ∃ k : Fin m, η k ≠ 0 := by
    by_contra h
    push Not at h
    exact hη (funext h)
  obtain ⟨k, hηk⟩ := hex
  have hηk_pos : 0 < |η k| := abs_pos.mpr hηk
  let M : ℝ := max C 0
  let B : ℝ := (M / ε) ^ (1 / α)
  refine ⟨(|w k| + max B 0) / |η k|, fun u hu v hv ↦ ?_⟩
  have hrew : (fun j ↦ (w j : ℂ) + ((u : ℂ) + (v : ℂ) * I) * (η j : ℂ)) =
      (fun j ↦ ((w j + u * η j : ℝ) : ℂ) + (v : ℂ) * I * (η j : ℂ)) := by
    funext j
    push_cast
    ring
  rw [hrew]
  refine (hbound (fun j ↦ w j + u * η j) v hv).trans ?_
  have hsum_nonneg : 0 ≤ ∑ j : Fin m, (w j + u * η j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hbase_pos : 0 < 1 + ∑ j : Fin m, (w j + u * η j) ^ 2 := by linarith
  have hpow_pos : 0 < (1 + ∑ j : Fin m, (w j + u * η j) ^ 2) ^ α :=
    Real.rpow_pos_of_pos hbase_pos α
  by_cases hC : C ≤ 0
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg hC hpow_pos.le) hε.le
  · push Not at hC
    have hM_eq : M = C := max_eq_left hC.le
    have hB_pos : 0 < B := Real.rpow_pos_of_pos (div_pos (hM_eq ▸ hC) hε) (1 / α)
    have hlin : |w k| + B ≤ |u| * |η k| := by
      have h1 : (|w k| + max B 0) / |η k| * |η k| ≤ |u| * |η k| :=
        mul_le_mul_of_nonneg_right hu hηk_pos.le
      rw [div_mul_cancel₀ _ hηk_pos.ne', max_eq_left hB_pos.le] at h1
      exact h1
    have hcoord : B ≤ |w k + u * η k| := by
      have htri : |u * η k| - |w k| ≤ |w k + u * η k| := by
        have := abs_sub_abs_le_abs_sub (u * η k) (-w k)
        simpa [add_comm] using this
      rw [abs_mul] at htri
      linarith
    have hsq : B ^ 2 ≤ (w k + u * η k) ^ 2 := by
      rw [← sq_abs (w k + u * η k)]
      exact pow_le_pow_left₀ hB_pos.le hcoord 2
    have hsingle : (w k + u * η k) ^ 2 ≤ ∑ j : Fin m, (w j + u * η j) ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ (w j + u * η j) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hge_B : B ≤ 1 + ∑ j : Fin m, (w j + u * η j) ^ 2 := by
      have : B ≤ 1 + B ^ 2 := by nlinarith
      linarith
    have hpow_ge : C / ε ≤ (1 + ∑ j : Fin m, (w j + u * η j) ^ 2) ^ α := by
      have hBpow : B ^ α = C / ε := by
        dsimp [B]
        rw [hM_eq, ← Real.rpow_mul (div_pos hC hε).le, one_div_mul_cancel hα.ne',
          Real.rpow_one]
      rw [← hBpow]
      exact Real.rpow_le_rpow hB_pos.le hge_B hα.le
    rw [div_le_iff₀ hpow_pos]
    have hmul := mul_le_mul_of_nonneg_left hpow_ge hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul

/-! ### Section 3: Dominated Differentiation and Holomorphy Under the Integral Sign -/

private lemma norm_deriv_le_of_closedBall {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hdiff : DifferentiableOn ℂ f (closedBall c R))
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hcauchy := hdiff.circleIntegral_one_div_sub_pow_smul 1 hc
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, smul_eq_mul] at hcauchy
  have hnorm_eq : ‖(2 * ↑Real.pi * I : ℂ) * deriv f c‖ =
      ‖∮ z in C(c, R), (1 / (z - c) ^ (1 + 1)) * f z‖ := by
    rw [hcauchy]
  have hcircle : ‖∮ z in C(c, R), (1 / (z - c) ^ (1 + 1)) * f z‖ ≤
      2 * Real.pi * R * (M / R ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun z hz ↦ ?_
    have hzR : ‖z - c‖ = R := by
      simpa [mem_sphere_iff_norm] using hz
    rw [norm_mul, norm_div, norm_one, norm_pow, hzR]
    have hdiv : (1 : ℝ) / R ^ (1 + 1) * ‖f z‖ ≤ 1 / R ^ (1 + 1) * M :=
      mul_le_mul_of_nonneg_left (hM z hz) (by positivity)
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_lhs : ‖(2 * ↑Real.pi * I : ℂ) * deriv f c‖ = (2 * Real.pi) * ‖deriv f c‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [hnorm_lhs] at hnorm_eq
  have hle : (2 * Real.pi) * ‖deriv f c‖ ≤ 2 * Real.pi * R * (M / R ^ 2) :=
    hnorm_eq ▸ hcircle
  have hsimp : 2 * Real.pi * R * (M / R ^ 2) = (2 * Real.pi) * (M / R) := by
    have hR0 : R ≠ 0 := hR.ne'
    field_simp
  rw [hsimp] at hle
  exact le_of_mul_le_mul_left hle h2pi_pos

/-- **Differentiation under the integral sign for a dominated holomorphic family.**
If `F : ℂ → T → ℂ` is measurable in `t` for every `s ∈ Ω`, holomorphic on the open set `Ω` for
every `t`, and locally bounded on a closed disk around `s₀ ∈ Ω` by an integrable function `M`,
then `s ↦ ∫ t, F s t ∂μ` has complex derivative `∫ t, deriv (fun w ↦ F w t) s₀ ∂μ` at `s₀`. -/
theorem hasDerivAt_integral_of_dominated {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → T → ℂ} {s₀ : ℂ} (hs₀ : s₀ ∈ Ω)
    (hmeas : ∀ s ∈ Ω, AEStronglyMeasurable (F s) μ)
    (hholo : ∀ t : T, DifferentiableOn ℂ (fun s ↦ F s t) Ω)
    (hbound : ∃ r > 0, ∃ M : T → ℝ,
      closedBall s₀ r ⊆ Ω ∧ Integrable M μ ∧
      ∀ s ∈ closedBall s₀ r, ∀ t : T, ‖F s t‖ ≤ M t) :
    HasDerivAt (fun s ↦ ∫ t, F s t ∂μ) (∫ t, deriv (fun s ↦ F s t) s₀ ∂μ) s₀ := by
  obtain ⟨r, hr, M, hsub, hMint, hM⟩ := hbound
  have hr2 : 0 < r / 2 := half_pos hr
  have hs_nhds : ball s₀ (r / 2) ∈ 𝓝 s₀ := ball_mem_nhds s₀ hr2
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
    filter_upwards [hΩ.mem_nhds hs₀] with s hs
    exact hmeas s hs
  have hF_int : Integrable (F s₀) μ :=
    hMint.mono' (hmeas s₀ hs₀) (Eventually.of_forall fun t ↦ hM s₀ (mem_closedBall_self hr.le) t)
  have hF'_meas : AEStronglyMeasurable (fun t ↦ deriv (fun s ↦ F s t) s₀) μ := by
    let δ : ℕ → ℂ := fun n ↦ ((r / (n + 2 : ℝ) : ℝ) : ℂ)
    have hδ_pos : ∀ n : ℕ, 0 < r / (n + 2 : ℝ) := fun n ↦ by positivity
    have hδ_le : ∀ n : ℕ, r / (n + 2 : ℝ) ≤ r := fun n ↦
      div_le_self hr.le (by linarith)
    have hmem : ∀ n : ℕ, s₀ + δ n ∈ Ω := fun n ↦ by
      apply hsub
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hδ_pos n).le]
      exact hδ_le n
    have hm_seq : ∀ n : ℕ, AEStronglyMeasurable
        (fun t ↦ (δ n)⁻¹ * (F (s₀ + δ n) t - F s₀ t)) μ := fun n ↦
      ((hmeas _ (hmem n)).sub (hmeas s₀ hs₀)).const_mul (δ n)⁻¹
    have hδ_tendsto : Tendsto δ atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0c : Tendsto (fun n : ℕ ↦ ((r / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          simpa only [Function.comp_def, ofReal_zero] using
            (Complex.continuous_ofReal.tendsto 0).comp h0
        exact h0c
      · simp only [mem_compl_iff, mem_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr (hδ_pos n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop hm_seq (Eventually.of_forall fun t ↦ ?_)
    have hd : HasDerivAt (fun s ↦ F s t) (deriv (fun s ↦ F s t) s₀) s₀ :=
      ((hholo t s₀ hs₀).differentiableAt (hΩ.mem_nhds hs₀)).hasDerivAt
    have hslope := hd.tendsto_slope_zero.comp hδ_tendsto
    simpa [Function.comp_def, smul_eq_mul] using hslope
  have hderiv_bound : ∀ᵐ t ∂μ, ∀ s ∈ ball s₀ (r / 2),
      ‖deriv (fun w ↦ F w t) s‖ ≤ (2 / r) * M t := by
    refine Eventually.of_forall fun t s hs ↦ ?_
    have hball_sub : closedBall s (r / 2) ⊆ closedBall s₀ r := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      rw [mem_ball] at hs
      have htri := dist_triangle w s s₀
      linarith
    have hle := norm_deriv_le_of_closedBall (f := fun w ↦ F w t) hr2
      ((hholo t).mono (hball_sub.trans hsub))
      (fun w hw ↦ hM w (hball_sub (sphere_subset_closedBall hw)) t)
    have hrew : M t / (r / 2) = (2 / r) * M t := by ring
    rwa [hrew] at hle
  have hdiff_on : ∀ᵐ t ∂μ, ∀ s ∈ ball s₀ (r / 2),
      HasDerivAt (fun w ↦ F w t) (deriv (fun w ↦ F w t) s) s := by
    refine Eventually.of_forall fun t s hs ↦ ?_
    have hsΩ : s ∈ Ω := hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hs))
    exact ((hholo t s hsΩ).differentiableAt (hΩ.mem_nhds hsΩ)).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    hderiv_bound (hMint.const_mul (2 / r)) hdiff_on).2

/-- **Dominated holomorphy under the integral sign in one complex variable.**
If `F : ℂ → T → ℂ` is measurable in `t` for every `s ∈ Ω`, holomorphic on the open set `Ω` for
every `t`, and locally bounded on closed disks inside `Ω` by integrable functions, then
`s ↦ ∫ t, F s t ∂μ` is analytic on `Ω`. -/
theorem analyticOnNhd_integral_of_dominated {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {F : ℂ → T → ℂ}
    (hmeas : ∀ s ∈ Ω, AEStronglyMeasurable (F s) μ)
    (hholo : ∀ t : T, DifferentiableOn ℂ (fun s ↦ F s t) Ω)
    (hbound : ∀ s₀ ∈ Ω, ∃ r > 0, ∃ M : T → ℝ,
      closedBall s₀ r ⊆ Ω ∧ Integrable M μ ∧
      ∀ s ∈ closedBall s₀ r, ∀ t : T, ‖F s t‖ ≤ M t) :
    AnalyticOnNhd ℂ (fun s ↦ ∫ t, F s t ∂μ) Ω := by
  have hdiff : DifferentiableOn ℂ (fun s ↦ ∫ t, F s t ∂μ) Ω := fun s₀ hs₀ ↦
    (hasDerivAt_integral_of_dominated hΩ hs₀ hmeas hholo (hbound s₀ hs₀)).differentiableAt
      |>.differentiableWithinAt
  exact hdiff.analyticOnNhd hΩ

end PaperLib.AlgebraicGeometry.Toric
