module

public import PaperLib.NumberTheory.EpsteinZeta.MontgomeryTheta

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Folded Mellin Representation and Bétermin's Planar Lennard–Jones Theorem

This module develops the log-convexity and exponent ladder for Bétermin's spectral function
`ZLattice.beterminH`, horizontal and vertical monotonicity of `epsteinZeta` on
`planarParamLattice`, the folded Mellin difference identity on `(1, ∞)` for unit-covolume planar
lattices, and a complete proof under standard Lean axioms of Bétermin's planar Lennard–Jones
extremal theorem (Bétermin 2016, *SIAM J. Math. Anal.* 48(5), 3236–3269, Theorem 1.2.B):

1. **Log-convexity and exponent bounds for `beterminH`**:
   `ZLattice.convexOn_log_beterminH` and `ZLattice.betermin_exponents_bounds` (`β < 6`, `α < 10`,
   `6 < α → β < 5`, `7 < α → β < 4`, `8 < α → β < 3`).
2. **Directional monotonicity of planar `epsteinZeta`**:
   `ZLattice.strictAntiOn_epsteinZeta_planarParamLattice_fst` and
   `ZLattice.strictMonoOn_epsteinZeta_planarParamLattice_snd`.
3. **Folded Mellin difference formula, vertical row compression, and global optimality**:
   `ZLattice.epsteinZeta_sub_eq_folded_mellin`,
   `ZLattice.epsteinLJRatio_unitTriangularLattice_le_of_beterminH_mul_le`,
   `ZLattice.epsteinLJRatio_unitTriangularLattice_le_of_snd_le_one`, and the global theorem
   `ZLattice.epsteinLJRatio_unitTriangularLattice_le`.

## Main declarations

* `ZLattice.convexOn_log_beterminH`: convexity of `s ↦ Real.log (beterminH s)` on `(0, ∞)`.
* `ZLattice.betermin_exponents_bounds`: quantitative exponent bounds deduced from `2 < β < α` and
  `beterminH α < beterminH β`.
* `ZLattice.strictAntiOn_epsteinZeta_planarParamLattice_fst`: horizontal strict decrease of
  `epsteinZeta (planarParamLattice x y) s` on `[0, 1 / 2]` for `√3 / 2 ≤ y` and `2 < s`.
* `ZLattice.strictMonoOn_epsteinZeta_planarParamLattice_snd`: vertical strict increase of
  `epsteinZeta (planarParamLattice (1 / 2) y) s` on `[√3 / 2, ∞)` for `2 < s`.
* `ZLattice.epsteinZeta_sub_eq_folded_mellin`: folded Mellin difference representation on `(1, ∞)`
  for unit-covolume planar lattices.
* `ZLattice.epsteinLJRatio_unitTriangularLattice_le_of_beterminH_mul_le`: Bétermin's ratio
  inequality and isometric rigidity under `beterminH α * epsteinZeta L α ≤
  beterminH β * epsteinZeta L β`.
* `ZLattice.epsteinLJRatio_unitTriangularLattice_le_of_snd_le_one`: Bétermin's ratio inequality and
  isometric rigidity on the `y ≤ 1` portion of `halfFundamentalDomain`.
* `ZLattice.epsteinLJRatio_unitTriangularLattice_le`: Bétermin's planar Lennard–Jones extremal
  theorem for all unit-covolume planar lattices under `2 < β < α` and `beterminH α < beterminH β`.
-/

public section

open Filter MeasureTheory Module Submodule Topology
open scoped Nat Pointwise Real

namespace ZLattice

open PaperLib.ZLattice

/-! ### Log-convexity and exponent ladder for Bétermin's spectral function -/

section SpectralConvexity

private lemma beterminH_pos {s : ℝ} (hs : 0 < s) : 0 < beterminH s := by
  rw [beterminH_eq_gamma_add_one hs]
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- The logarithm of Bétermin's spectral function `s ↦ Real.log (beterminH s)` is convex on
`(0, ∞)`. -/
theorem convexOn_log_beterminH :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s ↦ Real.log (beterminH s)) := by
  refine convexOn_iff_forall_pos.mpr ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hxy' : 0 < a * x + b * y := by positivity
  have hlog (s : ℝ) (hs : 0 < s) :
      Real.log (beterminH s) = -(s / 2) * Real.log Real.pi + Real.log (Real.Gamma (s / 2 + 1)) := by
    rw [beterminH_eq_gamma_add_one hs,
      Real.log_mul (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        (Real.Gamma_pos_of_pos (by positivity)).ne',
      Real.log_rpow Real.pi_pos, neg_div]
  simp only [smul_eq_mul]
  rw [hlog x hx', hlog y hy', hlog (a * x + b * y) hxy']
  have hgam := convexOn_iff_forall_pos.mp Real.convexOn_log_Gamma |>.2
    (Set.mem_Ioi.mpr (by positivity : 0 < x / 2 + 1))
    (Set.mem_Ioi.mpr (by positivity : 0 < y / 2 + 1)) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul] at hgam
  have harg : a * (x / 2 + 1) + b * (y / 2 + 1) = (a * x + b * y) / 2 + 1 := by
    calc a * (x / 2 + 1) + b * (y / 2 + 1)
        = (a * x + b * y) / 2 + (a + b) := by ring
      _ = (a * x + b * y) / 2 + 1 := by rw [hab]
  rw [harg] at hgam
  linarith

private lemma beterminH_two : beterminH 2 = 1 / Real.pi := by
  rw [beterminH_eq_gamma_add_one two_pos, show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two,
    mul_one, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, one_div]

private lemma beterminH_eight : beterminH 8 = 24 / Real.pi ^ 4 := by
  rw [beterminH_eq_gamma_add_one (by norm_num : (0 : ℝ) < 8),
    show (8 : ℝ) / 2 + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show (4 : ℕ)! = 24 by decide, Nat.cast_ofNat,
    show (-8 : ℝ) / 2 = -(4 : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
    show Real.pi ^ (4 : ℝ) = Real.pi ^ (4 : ℕ) by norm_cast]
  ring

private lemma beterminH_ten : beterminH 10 = 120 / Real.pi ^ 5 := by
  rw [beterminH_eq_gamma_add_one (by norm_num : (0 : ℝ) < 10),
    show (10 : ℝ) / 2 + 1 = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show (5 : ℕ)! = 120 by decide, Nat.cast_ofNat,
    show (-10 : ℝ) / 2 = -(5 : ℝ) by norm_num, Real.rpow_neg Real.pi_pos.le,
    show Real.pi ^ (5 : ℝ) = Real.pi ^ (5 : ℕ) by norm_cast]
  ring

private lemma beterminH_five_lt_six : beterminH 5 < beterminH 6 := by
  rw [beterminH_five, beterminH_six, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  nlinarith [sq_nonneg Real.pi]

private lemma beterminH_four_lt_seven : beterminH 4 < beterminH 7 := by
  rw [beterminH_four, beterminH_seven, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  nlinarith [sq_nonneg Real.pi]

private lemma beterminH_three_lt_eight : beterminH 3 < beterminH 8 := by
  rw [beterminH_three, beterminH_eight, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  have h3 : Real.pi ^ 3 < (3.15 : ℝ) ^ 3 := pow_lt_pow_left₀ hpi hpi_pos.le (by decide)
  nlinarith

private lemma beterminH_two_lt_ten : beterminH 2 < beterminH 10 := by
  rw [beterminH_two, beterminH_ten, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpi := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  have h4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 := pow_lt_pow_left₀ hpi hpi_pos.le (by decide)
  nlinarith

private lemma convex_secant_mono_left {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {u v w : ℝ} (hu : 0 < u) (huv : u < v) (hvw : v ≤ w) (hfu : f u < f v) :
    f v ≤ f w := by
  rcases eq_or_lt_of_le hvw with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    push Not at hgt
    let θ : ℝ := (w - v) / (w - u)
    have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hlt) (sub_pos.mpr (huv.trans hlt))
    have h1θ : 0 < 1 - θ := by
      have : 1 - θ = (w - u)⁻¹ * (v - u) := by
        dsimp [θ]; field_simp [(sub_pos.mpr (huv.trans hlt)).ne']; ring
      rw [this]; exact mul_pos (inv_pos.mpr (sub_pos.mpr (huv.trans hlt))) (sub_pos.mpr huv)
    have hcomb : θ * u + (1 - θ) * w = v := by
      dsimp [θ]; field_simp [(sub_pos.mpr (huv.trans hlt)).ne']; ring
    have hineq := (convexOn_iff_forall_pos.mp hf).2 hu (hu.trans (huv.trans hlt)) hθ₀ h1θ (by ring)
    simp only [smul_eq_mul, hcomb] at hineq
    have hlt_rhs : θ * f u + (1 - θ) * f w < θ * f v + (1 - θ) * f v :=
      add_lt_add (mul_lt_mul_of_pos_left hfu hθ₀) (mul_lt_mul_of_pos_left hgt h1θ)
    linarith

private lemma beterminH_mono_ge_six {v w : ℝ} (hv : 6 ≤ v) (hvw : v ≤ w) :
    beterminH v ≤ beterminH w := by
  have hv_pos : 0 < v := by linarith
  have hw_pos : 0 < w := by linarith
  have h56 : Real.log (beterminH 5) < Real.log (beterminH 6) :=
    Real.log_lt_log (beterminH_pos (by norm_num)) beterminH_five_lt_six
  have h6v : Real.log (beterminH 6) ≤ Real.log (beterminH v) :=
    convex_secant_mono_left convexOn_log_beterminH (by norm_num) (by norm_num) hv h56
  have hvw_log : Real.log (beterminH v) ≤ Real.log (beterminH w) :=
    convex_secant_mono_left convexOn_log_beterminH (by norm_num) (by linarith) hvw
      (lt_of_lt_of_le h56 h6v)
  exact (Real.log_le_log_iff (beterminH_pos hv_pos) (beterminH_pos hw_pos)).mp hvw_log

/-- Quantitative exponent bounds implied by Bétermin's spectral condition `2 < β < α` and
`beterminH α < beterminH β`. -/
theorem betermin_exponents_bounds {α β : ℝ} (hβ : 2 < β) (hβα : β < α)
    (hH : beterminH α < beterminH β) :
    β < 6 ∧ α < 10 ∧ (6 < α → β < 5) ∧ (7 < α → β < 4) ∧ (8 < α → β < 3) := by
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := by linarith
  have hlogH : Real.log (beterminH α) < Real.log (beterminH β) :=
    Real.log_lt_log (beterminH_pos hα_pos) hH
  have hβ6 : β < 6 := by
    by_contra hge; push Not at hge
    exact not_le_of_gt hH (beterminH_mono_ge_six hge hβα.le)
  have hα_lt_H2 : beterminH α < beterminH 2 := by
    by_contra hge; push Not at hge
    have hlog_ge : Real.log (beterminH 2) ≤ Real.log (beterminH α) :=
      (Real.log_le_log_iff (beterminH_pos two_pos) (beterminH_pos hα_pos)).mpr hge
    let θ : ℝ := (α - β) / (α - 2)
    have hden : 0 < α - 2 := by linarith
    have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hβα) hden
    have h1θ : 0 < 1 - θ := by
      have : 1 - θ = (β - 2) / (α - 2) := by dsimp [θ]; field_simp [hden.ne']; ring
      rw [this]; exact div_pos (sub_pos.mpr hβ) hden
    have hcomb : θ * 2 + (1 - θ) * α = β := by dsimp [θ]; field_simp [hden.ne']; ring
    have hineq := (convexOn_iff_forall_pos.mp convexOn_log_beterminH).2
      two_pos hα_pos hθ₀ h1θ (by ring)
    simp only [smul_eq_mul, hcomb] at hineq
    nlinarith
  have hα10 : α < 10 := by
    by_contra hge; push Not at hge
    have h10_le : beterminH 10 ≤ beterminH α := beterminH_mono_ge_six (by norm_num) hge
    linarith [beterminH_two_lt_ten]
  have hladder (u v : ℝ) (hu2 : 2 < u) (huv : u < v) (hv6 : 6 ≤ v)
      (hHuv : beterminH u < beterminH v) (hva : v < α) : β < u := by
    by_contra hge; push Not at hge
    have hva_le : beterminH v ≤ beterminH α := beterminH_mono_ge_six hv6 hva.le
    have hHu_lt_a : beterminH u < beterminH α := lt_of_lt_of_le hHuv hva_le
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · have hlog_ua : Real.log (beterminH u) < Real.log (beterminH α) :=
        Real.log_lt_log (beterminH_pos (by linarith)) hHu_lt_a
      let θ : ℝ := (α - β) / (α - u)
      have hden : 0 < α - u := by linarith
      have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hβα) hden
      have h1θ : 0 < 1 - θ := by
        have : 1 - θ = (β - u) / (α - u) := by dsimp [θ]; field_simp [hden.ne']; ring
        rw [this]; exact div_pos (sub_pos.mpr hlt) hden
      have hcomb : θ * u + (1 - θ) * α = β := by dsimp [θ]; field_simp [hden.ne']; ring
      have hineq := (convexOn_iff_forall_pos.mp convexOn_log_beterminH).2
        (by linarith : (0 : ℝ) < u) hα_pos hθ₀ h1θ (by ring)
      simp only [smul_eq_mul, hcomb] at hineq
      nlinarith
  exact ⟨hβ6, hα10,
    hladder 5 6 (by norm_num) (by norm_num) le_rfl beterminH_five_lt_six,
    hladder 4 7 (by norm_num) (by norm_num) (by norm_num) beterminH_four_lt_seven,
    hladder 3 8 (by norm_num) (by norm_num) (by norm_num) beterminH_three_lt_eight⟩

end SpectralConvexity

/-! ### Directional monotonicity and folded Mellin difference of planar `epsteinZeta` -/

section PlanarEpsteinMellin

private lemma epsteinZeta_lt_of_latticeTheta_lt
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) (hM : IsUnitCovolume M)
    {s : ℝ} (hs : 2 < s) (hth : ∀ t : ℝ, 0 < t → latticeTheta L t < latticeTheta M t) :
    epsteinZeta L s < epsteinZeta M s := by
  have hdL : DiscreteTopology L := hL.discreteTopology
  have hdM : DiscreteTopology M := hM.discreteTopology
  have hs' : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < s := by simpa using hs
  have hc_pos : 0 < Real.pi ^ (-s / 2) * Real.Gamma (s / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hiL := integrableOn_mellin_latticeTheta L hs'
  have hiM := integrableOn_mellin_latticeTheta M hs'
  let Δ : ℝ → ℝ := fun t ↦ t ^ (s / 2 - 1) * (latticeTheta M t - latticeTheta L t)
  have hint_Δ : IntegrableOn Δ (Set.Ioi 0) := by
    have heq : Δ = fun t ↦ t ^ (s / 2 - 1) * (latticeTheta M t - 1) -
        t ^ (s / 2 - 1) * (latticeTheta L t - 1) := by ext t; dsimp [Δ]; ring
    rw [heq]; exact hiM.sub hiL
  have hΔ_int : Real.pi ^ (-s / 2) * Real.Gamma (s / 2) *
      (epsteinZeta M s - epsteinZeta L s) = ∫ t in Set.Ioi (0 : ℝ), Δ t := by
    rw [mul_sub, epsteinZeta_eq_mellin_theta (L := M) hs',
      epsteinZeta_eq_mellin_theta (L := L) hs', ← integral_sub hiM hiL]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [Δ]; ring
  have hΔ_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Δ t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (sub_nonneg.mpr (hth t ht).le)
  have hcont_Δ : ContinuousOn Δ (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      ((continuousOn_latticeTheta M).sub (continuousOn_latticeTheta L))
  have hΔ1_pos : 0 < Δ 1 := by
    dsimp [Δ]; rw [Real.one_rpow, one_mul]; exact sub_pos.mpr (hth 1 one_pos)
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), Δ t := by
    have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), Δ t := setIntegral_nonneg measurableSet_Ioi hΔ_nn
    refine lt_of_le_of_ne hnn fun heq0 ↦ ?_
    have hae_zero : Δ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hΔ_nn) hint_Δ).mp heq0.symm
    have hnhds : {t : ℝ | 0 < Δ t} ∈ 𝓝 (1 : ℝ) :=
      (hcont_Δ.continuousAt (isOpen_Ioi.mem_nhds one_pos)).eventually (lt_mem_nhds hΔ1_pos)
    have hpos_vol : 0 < volume (Set.Ioi (0 : ℝ) ∩ {t : ℝ | Δ t ≠ 0}) :=
      lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume
        (Filter.inter_mem (isOpen_Ioi.mem_nhds one_pos) hnhds))
        (measure_mono fun _ ht ↦ ⟨ht.1, ht.2.ne'⟩)
    exact hpos_vol.ne' (by
      have := ae_iff.mp hae_zero
      rw [Measure.restrict_apply' measurableSet_Ioi] at this
      simpa [Set.inter_comm] using this)
  rw [← hΔ_int] at hint_pos
  have hsub_pos : 0 < epsteinZeta M s - epsteinZeta L s :=
    pos_of_mul_pos_right hint_pos hc_pos.le
  linarith

/-- Horizontal strict antitonicity of `epsteinZeta (planarParamLattice x y) s` across
`x ∈ [0, 1 / 2]` for `√3 / 2 ≤ y` and `2 < s`. -/
theorem strictAntiOn_epsteinZeta_planarParamLattice_fst
    {y s : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) (hs : 2 < s) :
    StrictAntiOn (fun x ↦ epsteinZeta (planarParamLattice x y) s) (Set.Icc 0 (1 / 2)) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  intro x₁ hx₁ x₂ hx₂ hlt
  exact epsteinZeta_lt_of_latticeTheta_lt (isUnitCovolume_planarParamLattice x₂ hy_pos)
    (isUnitCovolume_planarParamLattice x₁ hy_pos) hs fun t ht ↦
      strictAntiOn_latticeTheta_planarParamLattice_fst hy ht hx₁ hx₂ hlt

/-- Vertical strict monotonicity of `epsteinZeta (planarParamLattice (1 / 2) y) s` along
`y ∈ [√3 / 2, ∞)` for `2 < s`. -/
theorem strictMonoOn_epsteinZeta_planarParamLattice_snd {s : ℝ} (hs : 2 < s) :
    StrictMonoOn (fun y ↦ epsteinZeta (planarParamLattice (1 / 2) y) s)
      (Set.Ici (Real.sqrt 3 / 2)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hy₁
  have hy₂_pos : 0 < y₂ := lt_trans hy₁_pos hlt
  exact epsteinZeta_lt_of_latticeTheta_lt (isUnitCovolume_planarParamLattice (1 / 2) hy₁_pos)
    (isUnitCovolume_planarParamLattice (1 / 2) hy₂_pos) hs fun t ht ↦
      strictMonoOn_latticeTheta_planarParamLattice_snd ht hy₁ hy₂ hlt

private lemma image_inv_Ioi_one : (fun u : ℝ ↦ u⁻¹) '' Set.Ioi 1 = Set.Ioo 0 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨?_, fun ⟨ht0, ht1⟩ ↦ ⟨t⁻¹, (one_lt_inv₀ ht0).mpr ht1, inv_inv t⟩⟩
  rintro ⟨u, hu1, rfl⟩
  exact ⟨inv_pos.mpr (zero_lt_one.trans hu1), inv_lt_one_of_one_lt₀ hu1⟩

private lemma integral_Ioo_zero_one_eq_Ioi_one (g : ℝ → ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, g t = ∫ u in Set.Ioi (1 : ℝ), (u ^ 2)⁻¹ * g u⁻¹ := by
  rw [← image_inv_Ioi_one]
  have hderiv : ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹)
      (Set.Ioi 1) u := fun u hu ↦
    (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 1) :=
    fun x _ y _ hxy ↦ inv_injective hxy
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := zero_lt_one.trans hu
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos)), smul_eq_mul]

private lemma integrableOn_Ioo_zero_one_iff_Ioi_one (g : ℝ → ℝ) :
    IntegrableOn g (Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun u ↦ (u ^ 2)⁻¹ * g u⁻¹) (Set.Ioi (1 : ℝ)) := by
  rw [← image_inv_Ioi_one]
  have hderiv : ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹)
      (Set.Ioi 1) u := fun u hu ↦
    (hasDerivAt_inv (zero_lt_one.trans hu).ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 1) :=
    fun x _ y _ hxy ↦ inv_injective hxy
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj g]
  refine integrableOn_congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  have hu_pos : 0 < u := zero_lt_one.trans hu
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos)), smul_eq_mul]

/-- **Folded Mellin difference formula on `(1, ∞)`**: for unit-covolume planar lattices `L, M`
and `2 < s`, `(2 * beterminH s / s) * (epsteinZeta L s - epsteinZeta M s)` equals
`∫ u in Set.Ioi 1, (u ^ (s / 2 - 1) + u ^ (-s / 2)) * (latticeTheta L u - latticeTheta M u)`. -/
theorem epsteinZeta_sub_eq_folded_mellin
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) (hM : IsUnitCovolume M)
    {s : ℝ} (hs : 2 < s) :
    (2 * beterminH s / s) * (epsteinZeta L s - epsteinZeta M s) =
      ∫ u in Set.Ioi (1 : ℝ),
        (u ^ (s / 2 - 1) + u ^ (-s / 2)) * (latticeTheta L u - latticeTheta M u) := by
  have hdL : DiscreteTopology L := hL.discreteTopology
  have hdM : DiscreteTopology M := hM.discreteTopology
  have hs_pos : 0 < s := by linarith
  have hs' : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < s := by simpa using hs
  have hcoef : 2 * beterminH s / s = Real.pi ^ (-s / 2) * Real.Gamma (s / 2) := by
    rw [beterminH_def]; field_simp [hs_pos.ne']
  rw [hcoef]
  have hiL := integrableOn_mellin_latticeTheta L hs'
  have hiM := integrableOn_mellin_latticeTheta M hs'
  let f : ℝ → ℝ := fun t ↦ t ^ (s / 2 - 1) * (latticeTheta L t - latticeTheta M t)
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have heq : f = fun t ↦ t ^ (s / 2 - 1) * (latticeTheta L t - 1) -
        t ^ (s / 2 - 1) * (latticeTheta M t - 1) := by ext t; dsimp [f]; ring
    rw [heq]; exact hiL.sub hiM
  have hmellin : Real.pi ^ (-s / 2) * Real.Gamma (s / 2) *
      (epsteinZeta L s - epsteinZeta M s) = ∫ t in Set.Ioi (0 : ℝ), f t := by
    rw [mul_sub, epsteinZeta_eq_mellin_theta (L := L) hs',
      epsteinZeta_eq_mellin_theta (L := M) hs', ← integral_sub hiL hiM]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [f]; ring
  rw [hmellin]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun ht ↦ lt_or_ge t 1 |>.imp_left (⟨ht, ·⟩),
      fun h ↦ h.elim (·.1) (lt_of_lt_of_le zero_lt_one)⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hf_Ioo : IntegrableOn f (Set.Ioo 0 1) :=
    hf_int.mono_set (by rw [hunion]; exact Set.subset_union_left)
  have hf_Ici : IntegrableOn f (Set.Ici 1) :=
    hf_int.mono_set (by rw [hunion]; exact Set.subset_union_right)
  have hf_Ioi1 : IntegrableOn f (Set.Ioi 1) := hf_Ici.mono_set Set.Ioi_subset_Ici_self
  rw [hunion, setIntegral_union hdisj measurableSet_Ici hf_Ioo hf_Ici,
    MeasureTheory.integral_Ici_eq_integral_Ioi, integral_Ioo_zero_one_eq_Ioi_one]
  have hcongr : ∀ u ∈ Set.Ioi (1 : ℝ),
      (u ^ 2)⁻¹ * f u⁻¹ = u ^ (-s / 2) * (latticeTheta L u - latticeTheta M u) := by
    intro u hu
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have huinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    dsimp [f]
    rw [latticeTheta_planar_inv hL huinv_pos, latticeTheta_planar_inv hM huinv_pos, inv_inv,
      Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le, ← mul_sub]
    calc (u ^ 2)⁻¹ * (u ^ (-(s / 2 - 1)) * (u * (latticeTheta L u - latticeTheta M u)))
        = (u ^ (-(2 : ℝ)) * u ^ (1 - s / 2) * u ^ (1 : ℝ)) *
            (latticeTheta L u - latticeTheta M u) := by
          rw [show (u ^ 2)⁻¹ = u ^ (-(2 : ℝ)) by
                rw [Real.rpow_neg hu_pos.le, show u ^ (2 : ℝ) = u ^ (2 : ℕ) by norm_cast],
              show -(s / 2 - 1) = 1 - s / 2 by ring, Real.rpow_one]
          ring
      _ = u ^ (-s / 2) * (latticeTheta L u - latticeTheta M u) := by
          rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; congr 2; ring
  have hf_inv_int : IntegrableOn (fun u ↦ u ^ (-s / 2) * (latticeTheta L u - latticeTheta M u))
      (Set.Ioi 1) :=
    ((integrableOn_Ioo_zero_one_iff_Ioi_one f).mp hf_Ioo).congr_fun hcongr measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← integral_add hf_inv_int hf_Ioi1]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [f]; ring

end PlanarEpsteinMellin

/-! ### Folded Mellin optimality criterion and the `y ≤ 1` fundamental-domain region -/

section FoldedMellinOptimality

private lemma folded_kernel_mono {α β u : ℝ} (hβ : 2 < β) (hβα : β < α) (hu : 1 ≤ u) :
    u ^ (β / 2 - 1) + u ^ (-β / 2) ≤ u ^ (α / 2 - 1) + u ^ (-α / 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  let a : ℝ := (α - 1) / 2
  let b : ℝ := (β - 1) / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hab : b < a := by dsimp [a, b]; linarith
  have h1 : 1 ≤ u ^ (a + b) := Real.one_le_rpow hu (by linarith)
  have h2 : 1 ≤ u ^ (a - b) := Real.one_le_rpow hu (by linarith)
  have hprod : 0 ≤ u ^ (-1 / 2 : ℝ) * u ^ (-a) * (u ^ (a + b) - 1) * (u ^ (a - b) - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
      (Real.rpow_nonneg hu_pos.le _)) (sub_nonneg.mpr h1)) (sub_nonneg.mpr h2)
  have hid : (u ^ (α / 2 - 1) + u ^ (-α / 2)) - (u ^ (β / 2 - 1) + u ^ (-β / 2)) =
      u ^ (-1 / 2 : ℝ) * u ^ (-a) * (u ^ (a + b) - 1) * (u ^ (a - b) - 1) := by
    have he1 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * u ^ (a - b) = u ^ (α / 2 - 1) := by
      rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a, b]; ring
    have he2 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * 1 = u ^ (β / 2 - 1) := by
      rw [mul_one, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a, b]; ring
    have he3 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * u ^ (a - b) = u ^ (-β / 2) := by
      rw [mul_one, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a, b]; ring
    have he4 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * 1 = u ^ (-α / 2) := by
      rw [mul_one, mul_one, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a]; ring
    calc (u ^ (α / 2 - 1) + u ^ (-α / 2)) - (u ^ (β / 2 - 1) + u ^ (-β / 2))
        = u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * u ^ (a - b) -
          u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * 1 -
          u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * u ^ (a - b) +
          u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * 1 := by rw [he1, he2, he3, he4]; ring
      _ = u ^ (-1 / 2 : ℝ) * u ^ (-a) * (u ^ (a + b) - 1) * (u ^ (a - b) - 1) := by ring
  linarith

private lemma folded_kernel_strict_mono {α β u : ℝ} (hβ : 2 < β) (hβα : β < α) (hu : 1 < u) :
    u ^ (β / 2 - 1) + u ^ (-β / 2) < u ^ (α / 2 - 1) + u ^ (-α / 2) := by
  have hu_pos : 0 < u := zero_lt_one.trans hu
  let a : ℝ := (α - 1) / 2
  let b : ℝ := (β - 1) / 2
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hab : b < a := by dsimp [a, b]; linarith
  have h1 : 1 < u ^ (a + b) := Real.one_lt_rpow hu (by linarith)
  have h2 : 1 < u ^ (a - b) := Real.one_lt_rpow hu (by linarith)
  have hprod : 0 < u ^ (-1 / 2 : ℝ) * u ^ (-a) * (u ^ (a + b) - 1) * (u ^ (a - b) - 1) :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hu_pos _)
      (Real.rpow_pos_of_pos hu_pos _)) (sub_pos.mpr h1)) (sub_pos.mpr h2)
  have hid : (u ^ (α / 2 - 1) + u ^ (-α / 2)) - (u ^ (β / 2 - 1) + u ^ (-β / 2)) =
      u ^ (-1 / 2 : ℝ) * u ^ (-a) * (u ^ (a + b) - 1) * (u ^ (a - b) - 1) := by
    have he1 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * u ^ (a - b) = u ^ (α / 2 - 1) := by
      rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a, b]; ring
    have he2 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * 1 = u ^ (β / 2 - 1) := by
      rw [mul_one, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a, b]; ring
    have he3 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * u ^ (a - b) = u ^ (-β / 2) := by
      rw [mul_one, ← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a, b]; ring
    have he4 : u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * 1 = u ^ (-α / 2) := by
      rw [mul_one, mul_one, ← Real.rpow_add hu_pos]
      congr 1; dsimp [a]; ring
    calc (u ^ (α / 2 - 1) + u ^ (-α / 2)) - (u ^ (β / 2 - 1) + u ^ (-β / 2))
        = u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * u ^ (a - b) -
          u ^ (-1 / 2 : ℝ) * u ^ (-a) * u ^ (a + b) * 1 -
          u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * u ^ (a - b) +
          u ^ (-1 / 2 : ℝ) * u ^ (-a) * 1 * 1 := by rw [he1, he2, he3, he4]; ring
      _ = u ^ (-1 / 2 : ℝ) * u ^ (-a) * (u ^ (a + b) - 1) * (u ^ (a - b) - 1) := by ring
  linarith

private lemma integrableOn_folded_mellin_diff
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) {s : ℝ} (hs : 2 < s) :
    IntegrableOn (fun u ↦ (u ^ (s / 2 - 1) + u ^ (-s / 2)) *
      (latticeTheta L u - latticeTheta unitTriangularLattice u)) (Set.Ioi 1) := by
  have hdL : DiscreteTopology L := hL.discreteTopology
  have hzL : IsZLattice ℝ L := hL.isZLattice
  have hLA : IsUnitCovolume unitTriangularLattice := isUnitCovolume_unitTriangularLattice
  have hs' : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < s := by simpa using hs
  let D : ℝ → ℝ := fun u ↦ latticeTheta L u - latticeTheta unitTriangularLattice u
  have hi1 : IntegrableOn (fun u ↦ u ^ (s / 2 - 1) * D u) (Set.Ioi 1) := by
    have heq : (fun u ↦ u ^ (s / 2 - 1) * D u) =
        fun u ↦ u ^ (s / 2 - 1) * (latticeTheta L u - 1) -
          u ^ (s / 2 - 1) * (latticeTheta unitTriangularLattice u - 1) := by
      ext u; dsimp [D]; ring
    rw [heq]
    exact ((integrableOn_mellin_latticeTheta L hs').sub
      (integrableOn_mellin_latticeTheta unitTriangularLattice hs')).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)
  have hi0 : IntegrableOn (fun t ↦ t ^ (s / 2 - 1) * D t) (Set.Ioo 0 1) := by
    have heq : (fun t ↦ t ^ (s / 2 - 1) * D t) =
        fun t ↦ t ^ (s / 2 - 1) * (latticeTheta L t - 1) -
          t ^ (s / 2 - 1) * (latticeTheta unitTriangularLattice t - 1) := by
      ext t; dsimp [D]; ring
    rw [heq]
    exact ((integrableOn_mellin_latticeTheta L hs').sub
      (integrableOn_mellin_latticeTheta unitTriangularLattice hs')).mono_set
      (fun _ ht ↦ ht.1)
  have hi2 : IntegrableOn (fun u ↦ u ^ (-s / 2) * D u) (Set.Ioi 1) := by
    refine ((integrableOn_Ioo_zero_one_iff_Ioi_one
      (fun t ↦ t ^ (s / 2 - 1) * D t)).mp hi0).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu_pos : 0 < u := zero_lt_one.trans hu
    have huinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
    dsimp [D]
    rw [latticeTheta_planar_inv hL huinv_pos, latticeTheta_planar_inv hLA huinv_pos, inv_inv,
      Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le, ← mul_sub,
      show (u ^ 2)⁻¹ = u ^ (-(2 : ℝ)) by
        rw [Real.rpow_neg hu_pos.le, show u ^ (2 : ℝ) = u ^ (2 : ℕ) by norm_cast],
      show -(s / 2 - 1) = 1 - s / 2 by ring]
    calc u ^ (-(2 : ℝ)) * (u ^ (1 - s / 2) * (u * (latticeTheta L u -
          latticeTheta unitTriangularLattice u)))
        = (u ^ (-(2 : ℝ)) * u ^ (1 - s / 2) * u ^ (1 : ℝ)) * D u := by
          dsimp [D]; rw [Real.rpow_one]; ring
      _ = u ^ (-s / 2) * D u := by
          rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; congr 2; ring
  have hsum : (fun u ↦ (u ^ (s / 2 - 1) + u ^ (-s / 2)) * D u) =
      fun u ↦ u ^ (s / 2 - 1) * D u + u ^ (-s / 2) * D u := by ext u; ring
  rw [hsum]; exact hi1.add hi2

/-- **Folded Mellin Optimality Criterion**: if `2 < β < α`, `L` is a unit-covolume planar lattice,
and `beterminH α * epsteinZeta L α ≤ beterminH β * epsteinZeta L β`, then
`epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L`, with equality implying
`IsIsometric L unitTriangularLattice`. -/
theorem epsteinLJRatio_unitTriangularLattice_le_of_beterminH_mul_le
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L)
    (hF : beterminH α * epsteinZeta L α ≤ beterminH β * epsteinZeta L β) :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice →
        IsIsometric L unitTriangularLattice) := by
  have hdL : DiscreteTopology L := hL.discreteTopology
  have hzL : IsZLattice ℝ L := hL.isZLattice
  have hLA : IsUnitCovolume unitTriangularLattice := isUnitCovolume_unitTriangularLattice
  have hα : 2 < α := hβ.trans hβα
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := by linarith
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hHα_pos : 0 < beterminH α := beterminH_pos hα_pos
  have hHβ_pos : 0 < beterminH β := beterminH_pos hβ_pos
  let A₁ : ℝ := epsteinZeta L α
  let B₁ : ℝ := epsteinZeta L β
  let A₀ : ℝ := epsteinZeta unitTriangularLattice α
  let B₀ : ℝ := epsteinZeta unitTriangularLattice β
  have hA₁ : 0 < A₁ := epsteinZeta_pos (by simp) (by simpa using hα)
  have hB₁ : 0 < B₁ := epsteinZeta_pos (by simp) (by simpa using hβ)
  have hA₀ : 0 < A₀ := epsteinZeta_pos (by simp) (by simpa using hα)
  have hB₀ : 0 < B₀ := epsteinZeta_pos (by simp) (by simpa using hβ)
  let cα : ℝ := (A₁ * beterminH α)⁻¹
  let cβ : ℝ := (B₁ * beterminH β)⁻¹
  have hcα_pos : 0 < cα := inv_pos.mpr (mul_pos hA₁ hHα_pos)
  have hcβ_pos : 0 < cβ := inv_pos.mpr (mul_pos hB₁ hHβ_pos)
  have hc_le : cβ ≤ cα :=
    (inv_le_inv₀ (mul_pos hB₁ hHβ_pos) (mul_pos hA₁ hHα_pos)).mpr
      (by simpa [mul_comm] using hF)
  let K : ℝ → ℝ := fun u ↦
    cα * (u ^ (α / 2 - 1) + u ^ (-α / 2)) - cβ * (u ^ (β / 2 - 1) + u ^ (-β / 2))
  let D : ℝ → ℝ := fun u ↦ latticeTheta L u - latticeTheta unitTriangularLattice u
  have hK_pos : ∀ u : ℝ, 1 < u → 0 < K u := by
    intro u hu
    have hk_lt := folded_kernel_strict_mono hβ hβα hu
    have hkβ_pos : 0 < u ^ (β / 2 - 1) + u ^ (-β / 2) :=
      add_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hu) _)
        (Real.rpow_pos_of_pos (zero_lt_one.trans hu) _)
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_right hc_le hkβ_pos.le,
      mul_lt_mul_of_pos_left hk_lt hcα_pos]
  have hD_nn : ∀ u : ℝ, 0 < u → 0 ≤ D u := fun u hu ↦
    sub_nonneg.mpr (latticeTheta_unitTriangularLattice_le hL hu).1
  have hmα := epsteinZeta_sub_eq_folded_mellin hL hLA hα
  have hmβ := epsteinZeta_sub_eq_folded_mellin hL hLA hβ
  have hint_s (s : ℝ) (hs : 2 < s) :
      IntegrableOn (fun u ↦ (u ^ (s / 2 - 1) + u ^ (-s / 2)) * D u) (Set.Ioi 1) :=
    integrableOn_folded_mellin_diff hL hs
  have hint_KD : IntegrableOn (fun u ↦ K u * D u) (Set.Ioi 1) := by
    have heq : (fun u ↦ K u * D u) =
        fun u ↦ cα * ((u ^ (α / 2 - 1) + u ^ (-α / 2)) * D u) -
          cβ * ((u ^ (β / 2 - 1) + u ^ (-β / 2)) * D u) := by ext u; dsimp [K]; ring
    rw [heq]
    exact ((hint_s α hα).const_mul cα).sub ((hint_s β hβ).const_mul cβ)
  have hKD_id : 2 * ((1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁)) =
      ∫ u in Set.Ioi (1 : ℝ), K u * D u := by
    have h1 : 2 * (1 / α) * (1 - A₀ / A₁) =
        cα * ((2 * beterminH α / α) * (A₁ - A₀)) := by
      dsimp [cα]; field_simp [hA₁.ne', hHα_pos.ne', hα_pos.ne']
    have h2 : 2 * (1 / β) * (1 - B₀ / B₁) =
        cβ * ((2 * beterminH β / β) * (B₁ - B₀)) := by
      dsimp [cβ]; field_simp [hB₁.ne', hHβ_pos.ne', hβ_pos.ne']
    calc 2 * ((1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁))
        = cα * ((2 * beterminH α / α) * (A₁ - A₀)) -
            cβ * ((2 * beterminH β / β) * (B₁ - B₀)) := by linarith
      _ = cα * (∫ u in Set.Ioi (1 : ℝ), (u ^ (α / 2 - 1) + u ^ (-α / 2)) * D u) -
            cβ * (∫ u in Set.Ioi (1 : ℝ), (u ^ (β / 2 - 1) + u ^ (-β / 2)) * D u) := by
          rw [hmα, hmβ]
      _ = ∫ u in Set.Ioi (1 : ℝ), K u * D u := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_sub ((hint_s α hα).const_mul cα) ((hint_s β hβ).const_mul cβ)]
          exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [K]; ring
  have hKD_nn : ∀ u ∈ Set.Ioi (1 : ℝ), 0 ≤ K u * D u := fun u hu ↦
    mul_nonneg (hK_pos u hu).le (hD_nn u (zero_lt_one.trans hu))
  have hint_nn : 0 ≤ ∫ u in Set.Ioi (1 : ℝ), K u * D u :=
    setIntegral_nonneg measurableSet_Ioi hKD_nn
  have hlin_ineq : (α - β) / α ≤ B₀ / B₁ - (β / α) * (A₀ / A₁) := by
    have h0 : 0 ≤ (1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁) := by linarith
    have hmul : 0 ≤ β * ((1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁)) :=
      mul_nonneg hβ_pos.le h0
    have hexp : β * ((1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁)) =
        (B₀ / B₁ - (β / α) * (A₀ / A₁)) - (α - β) / α := by
      field_simp [hα_pos.ne', hβ_pos.ne']; ring
    linarith
  let R₀ : ℝ := epsteinLJRatio α β unitTriangularLattice
  let R₁ : ℝ := epsteinLJRatio α β L
  have hR₀_pos : 0 < R₀ := div_pos (Real.rpow_pos_of_pos hA₀ _) (Real.rpow_pos_of_pos hB₀ _)
  have hR₁_pos : 0 < R₁ := div_pos (Real.rpow_pos_of_pos hA₁ _) (Real.rpow_pos_of_pos hB₁ _)
  let p₁ : ℝ := A₀ / A₁
  let p₂ : ℝ := (R₀ / R₁) ^ (-1 / (α - β))
  have hp₁_pos : 0 < p₁ := div_pos hA₀ hA₁
  have hp₂_pos : 0 < p₂ := Real.rpow_pos_of_pos (div_pos hR₀_pos hR₁_pos) _
  have hw₁ : 0 < β / α := div_pos hβ_pos hα_pos
  have hw₂ : 0 < (α - β) / α := div_pos hsub_pos hα_pos
  have hw : β / α + (α - β) / α = 1 := by field_simp [hα_pos.ne']; ring
  have hgm_eq : p₁ ^ (β / α) * p₂ ^ ((α - β) / α) = B₀ / B₁ := by
    have hR_div : R₀ / R₁ = p₁ ^ β * (B₀ / B₁) ^ (-α) := by
      dsimp [R₀, R₁, p₁]; rw [epsteinLJRatio_def, epsteinLJRatio_def]
      change (A₀ ^ β / B₀ ^ α) / (A₁ ^ β / B₁ ^ α) =
        (A₀ / A₁) ^ β * (B₀ / B₁) ^ (-α)
      rw [Real.div_rpow hA₀.le hA₁.le, Real.rpow_neg (div_pos hB₀ hB₁).le,
        Real.div_rpow hB₀.le hB₁.le]
      field_simp [(Real.rpow_pos_of_pos hA₁ _).ne', (Real.rpow_pos_of_pos hB₀ _).ne',
        (Real.rpow_pos_of_pos hB₁ _).ne']
    dsimp [p₂]
    rw [← Real.rpow_mul (div_pos hR₀_pos hR₁_pos).le,
      show (-1 / (α - β)) * ((α - β) / α) = -(1 / α) by field_simp [hsub_pos.ne', hα_pos.ne'],
      hR_div, Real.mul_rpow (Real.rpow_nonneg hp₁_pos.le _)
        (Real.rpow_nonneg (div_pos hB₀ hB₁).le _),
      ← Real.rpow_mul hp₁_pos.le, ← Real.rpow_mul (div_pos hB₀ hB₁).le,
      show β * -(1 / α) = -(β / α) by ring,
      show (-α) * -(1 / α) = 1 by field_simp [hα_pos.ne'], Real.rpow_one,
      ← mul_assoc, ← Real.rpow_add hp₁_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hamgm : B₀ / B₁ ≤ (β / α) * p₁ + ((α - β) / α) * p₂ := by
    have h := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁_pos.le hp₂_pos.le hw
    rwa [hgm_eq] at h
  have hp₂_ge_one : 1 ≤ p₂ := by
    have : (α - β) / α ≤ ((α - β) / α) * p₂ := by linarith
    nlinarith
  have hR_le : R₀ ≤ R₁ := by
    by_contra hgt; push Not at hgt
    have hgt1 : 1 < R₀ / R₁ := (one_lt_div hR₁_pos).mpr hgt
    have hp₂_lt : p₂ < 1 := by
      dsimp [p₂]
      rw [neg_div, Real.rpow_neg (div_pos hR₀_pos hR₁_pos).le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hgt1 (one_div_pos.mpr hsub_pos))
    linarith
  refine ⟨hR_le, fun heq ↦ ?_⟩
  have hp₂_eq_one : p₂ = 1 := by
    dsimp [p₂, R₀, R₁]; rw [heq, div_self hR₀_pos.ne', Real.one_rpow]
  have hint_zero : ∫ u in Set.Ioi (1 : ℝ), K u * D u = 0 := by
    have hlin_eq : B₀ / B₁ - (β / α) * p₁ = (α - β) / α := by
      rw [hp₂_eq_one, mul_one] at hamgm; linarith
    have h0 : (1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁) = 0 := by
      have hexp : β * ((1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁)) =
          (B₀ / B₁ - (β / α) * p₁) - (α - β) / α := by
        dsimp [p₁]; field_simp [hα_pos.ne', hβ_pos.ne']; ring
      have : β * ((1 / α) * (1 - A₀ / A₁) - (1 / β) * (1 - B₀ / B₁)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hβ_pos.ne'
    linarith [hKD_id]
  have hae_zero : (fun u ↦ K u * D u) =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hKD_nn) hint_KD).mp hint_zero
  have hcont_K : ContinuousOn K (Set.Ioi 1) := by
    dsimp [K]
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul ((continuousOn_id.rpow_const fun _ hu ↦
        Or.inl (zero_lt_one.trans hu).ne').add (continuousOn_id.rpow_const fun _ hu ↦
          Or.inl (zero_lt_one.trans hu).ne'))
    · exact continuousOn_const.mul ((continuousOn_id.rpow_const fun _ hu ↦
        Or.inl (zero_lt_one.trans hu).ne').add (continuousOn_id.rpow_const fun _ hu ↦
          Or.inl (zero_lt_one.trans hu).ne'))
  have hcont_KD : ContinuousOn (fun u ↦ K u * D u) (Set.Ioi 1) :=
    hcont_K.mul (((continuousOn_latticeTheta L).sub
      (continuousOn_latticeTheta unitTriangularLattice)).mono (Set.Ioi_subset_Ioi zero_le_one))
  have hKD2 : K 2 * D 2 = 0 := by
    by_contra hne
    have h2_mem : (2 : ℝ) ∈ Set.Ioi 1 := by norm_num
    have hnhds : {u : ℝ | 0 < K u * D u} ∈ 𝓝 (2 : ℝ) :=
      (hcont_KD.continuousAt (isOpen_Ioi.mem_nhds h2_mem)).eventually
        (lt_mem_nhds (lt_of_le_of_ne (hKD_nn 2 h2_mem) (Ne.symm hne)))
    have hpos_vol : 0 < volume (Set.Ioi (1 : ℝ) ∩ {u : ℝ | K u * D u ≠ 0}) :=
      lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume
        (Filter.inter_mem (isOpen_Ioi.mem_nhds h2_mem) hnhds))
        (measure_mono fun _ hu ↦ ⟨hu.1, hu.2.ne'⟩)
    exact hpos_vol.ne' (by
      have := ae_iff.mp hae_zero
      rw [Measure.restrict_apply' measurableSet_Ioi] at this
      simpa [Set.inter_comm] using this)
  have hD2 : D 2 = 0 := (mul_eq_zero.mp hKD2).resolve_left (hK_pos 2 (by norm_num)).ne'
  exact (latticeTheta_unitTriangularLattice_le hL two_pos).2 (sub_eq_zero.mp hD2)

private lemma inv_sqrt_le_norm_of_mem_planarParamLattice
    {x y : ℝ} (hxy : (x, y) ∈ halfFundamentalDomain)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ planarParamLattice x y) (hv0 : v ≠ 0) :
    (Real.sqrt y)⁻¹ ≤ ‖v‖ := by
  obtain ⟨hx0, hx12, hy_pos, hrad⟩ := mem_halfFundamentalDomain.mp hxy
  have hy_ge : Real.sqrt 3 / 2 ≤ y := sqrt_three_div_two_le_snd_of_mem_halfFundamentalDomain hxy
  rw [planarParamLattice_def] at hv
  have hrange : Set.range ![!₂[(Real.sqrt y)⁻¹, 0],
      !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]] =
      {!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
  rw [hrange, Submodule.mem_span_pair] at hv
  obtain ⟨m, n, rfl⟩ := hv
  have hmn0 : ¬(m = 0 ∧ n = 0) := by
    rintro ⟨rfl, rfl⟩; exact hv0 (by simp)
  have hsq : ‖m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
      n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]‖ ^ 2 =
      ((m : ℝ) + n * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zsmul_eq_mul, mul_zero, zero_add]
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
    calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹)) ^ 2 +
            ((n : ℝ) * Real.sqrt y) ^ 2
        = ((m : ℝ) + n * x) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ + (n : ℝ) ^ 2 * (Real.sqrt y) ^ 2 := by
          ring
      _ = ((m : ℝ) + n * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by rw [hsy, div_eq_mul_inv]
  suffices h1 : 1 ≤ ((m : ℝ) + n * x) ^ 2 + (n : ℝ) ^ 2 * y ^ 2 by
    have hinv : y⁻¹ ≤ ‖m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
        n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]‖ ^ 2 := by
      rw [hsq]
      have heq : ((m : ℝ) + n * x) ^ 2 / y + (n : ℝ) ^ 2 * y =
          (((m : ℝ) + n * x) ^ 2 + (n : ℝ) ^ 2 * y ^ 2) / y := by
        field_simp [hy_pos.ne']
      rw [heq, ← one_div]
      exact div_le_div_of_nonneg_right h1 hy_pos.le
    have hsy_sq : ((Real.sqrt y)⁻¹) ^ 2 = y⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hy_pos.le]
    nlinarith [norm_nonneg (m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
      n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]), inv_nonneg.mpr (Real.sqrt_nonneg y)]
  by_cases hn0 : n = 0
  · have hm0 : m ≠ 0 := fun hm ↦ hmn0 ⟨hm, hn0⟩
    have hm1 : 1 ≤ (m : ℝ) ^ 2 := by
      have : 1 ≤ m ^ 2 := by
        have := Int.one_le_abs hm0
        nlinarith [sq_abs m]
      exact_mod_cast this
    rw [hn0]; simp only [Int.cast_zero, zero_mul, add_zero, sq (0 : ℝ), zero_mul]; exact hm1
  · by_cases hn_abs : 2 ≤ |n|
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : 4 ≤ n ^ 2 := by nlinarith [sq_abs n]
        exact_mod_cast this
      have hy2 : (3 / 4 : ℝ) ≤ y ^ 2 := by
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      nlinarith [sq_nonneg ((m : ℝ) + n * x)]
    · push Not at hn_abs
      have hn1 : |n| = 1 := by
        have := Int.one_le_abs hn0; omega
      have hn_sq : (n : ℝ) ^ 2 = 1 := by
        have : n ^ 2 = 1 := by rw [← sq_abs, hn1]; norm_num
        exact_mod_cast this
      by_cases hm0 : m = 0
      · rw [hm0, Int.cast_zero, zero_add, mul_pow, hn_sq, one_mul, one_mul]; exact hrad
      · have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
          have : 1 ≤ |m| := Int.one_le_abs hm0
          exact_mod_cast this
        have hnx_abs : |(n : ℝ) * x| = x := by
          rw [abs_mul, show |(n : ℝ)| = 1 by exact_mod_cast hn1, one_mul, abs_of_nonneg hx0]
        have hdiff : x ≤ |(m : ℝ) + n * x| := by
          have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-((n : ℝ) * x))
          rw [abs_neg, sub_neg_eq_add, hnx_abs] at htri
          linarith
        have hsq_ge : x ^ 2 ≤ ((m : ℝ) + n * x) ^ 2 := by
          rw [← sq_abs ((m : ℝ) + n * x)]; nlinarith [abs_nonneg ((m : ℝ) + n * x)]
        rw [hn_sq, one_mul]; linarith

private lemma one_le_norm_of_mem_planarParamLattice_of_le_one
    {x y : ℝ} (hxy : (x, y) ∈ halfFundamentalDomain) (hy1 : y ≤ 1)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ planarParamLattice x y) (hv0 : v ≠ 0) :
    1 ≤ ‖v‖ := by
  have hy_pos : 0 < y := (mem_halfFundamentalDomain.mp hxy).2.2.1
  have hsy : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy1
  exact ((one_le_inv₀ (Real.sqrt_pos.mpr hy_pos)).mpr hsy).trans
    (inv_sqrt_le_norm_of_mem_planarParamLattice hxy hv hv0)

/-- **Bétermin's Theorem on the `y ≤ 1` Region of `halfFundamentalDomain`**: for `2 < β < α` with
`beterminH α < beterminH β` and `(x, y) ∈ halfFundamentalDomain` satisfying `y ≤ 1`,
`epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β (planarParamLattice x y)`, with
equality implying `IsIsometric (planarParamLattice x y) unitTriangularLattice`. -/
theorem epsteinLJRatio_unitTriangularLattice_le_of_snd_le_one
    {α β x y : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (hxy : (x, y) ∈ halfFundamentalDomain) (hy1 : y ≤ 1) :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β (planarParamLattice x y) ∧
      (epsteinLJRatio α β (planarParamLattice x y) = epsteinLJRatio α β unitTriangularLattice →
        IsIsometric (planarParamLattice x y) unitTriangularLattice) := by
  have hy_pos : 0 < y := (mem_halfFundamentalDomain.mp hxy).2.2.1
  have hL : IsUnitCovolume (planarParamLattice x y) := isUnitCovolume_planarParamLattice x hy_pos
  have hd : DiscreteTopology (planarParamLattice x y) := hL.discreteTopology
  have hz : IsZLattice ℝ (planarParamLattice x y) := hL.isZLattice
  have hα : 2 < α := hβ.trans hβα
  have hZ_le : epsteinZeta (planarParamLattice x y) α ≤
      epsteinZeta (planarParamLattice x y) β := by
    rw [epsteinZeta_def, epsteinZeta_def, latticeEnergy_def, latticeEnergy_def]
    refine (summable_epsteinZeta (planarParamLattice x y) (by simpa using hα)).tsum_le_tsum
      (fun q ↦ ?_) (summable_epsteinZeta (planarParamLattice x y) (by simpa using hβ))
    have hnorm := one_le_norm_of_mem_planarParamLattice_of_le_one hxy hy1 q.1.2
      (fun h0 ↦ q.2 (Subtype.ext h0))
    exact Real.rpow_le_rpow_of_exponent_le hnorm (neg_le_neg hβα.le)
  have hZβ_pos : 0 < epsteinZeta (planarParamLattice x y) β :=
    epsteinZeta_pos (by simp) (by simpa using hβ)
  have hHα_pos : 0 < beterminH α := beterminH_pos (by linarith)
  have hF : beterminH α * epsteinZeta (planarParamLattice x y) α ≤
      beterminH β * epsteinZeta (planarParamLattice x y) β :=
    (mul_le_mul_of_nonneg_left hZ_le hHα_pos.le).trans
      (mul_le_mul_of_nonneg_right hH.le hZβ_pos.le)
  exact epsteinLJRatio_unitTriangularLattice_le_of_beterminH_mul_le hβ hβα hL hF

/-! ### Vertical row compression and global proof of Bétermin's theorem -/

private lemma beterminLJ_strictMonoOn {α β : ℝ} (hβ : 2 < β) (hβα : β < α) :
    StrictMonoOn
      (fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β))
      (Set.Ici ((beterminH α / beterminH β) ^ (1 / (α - β)))) := by
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hHα_pos : 0 < beterminH α := beterminH_pos hα_pos
  have hHβ_pos : 0 < beterminH β := beterminH_pos hβ_pos
  let r₀ : ℝ := (beterminH α / beterminH β) ^ (1 / (α - β))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hHα_pos hHβ_pos) _
  let f : ℝ → ℝ := fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β)
  have hcont : ContinuousOn f (Set.Ici r₀) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.mul
        (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hr₀_pos.trans_le hr).ne')
    · exact continuousOn_const.mul
        (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hr₀_pos.trans_le hr).ne')
  refine strictMonoOn_of_deriv_pos (convex_Ici r₀) hcont fun r hr ↦ ?_
  rw [interior_Ici] at hr
  have hr_pos : 0 < r := hr₀_pos.trans hr
  have hdα : HasDerivAt (fun t : ℝ ↦ (beterminH α / α) * t ^ (-α))
      ((beterminH α / α) * (-α * r ^ (-α - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')).const_mul (beterminH α / α)
  have hdβ : HasDerivAt (fun t : ℝ ↦ (beterminH β / β) * t ^ (-β))
      ((beterminH β / β) * (-β * r ^ (-β - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')).const_mul (beterminH β / β)
  have hderiv : deriv f r = (beterminH α / α) * (-α * r ^ (-α - 1)) -
      (beterminH β / β) * (-β * r ^ (-β - 1)) := (hdα.sub hdβ).deriv
  rw [show deriv (fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β)) r =
      deriv f r from rfl, hderiv]
  have hsimp : (beterminH α / α) * (-α * r ^ (-α - 1)) -
      (beterminH β / β) * (-β * r ^ (-β - 1)) =
      beterminH β * r ^ (-β - 1) - beterminH α * r ^ (-α - 1) := by
    field_simp [hα_pos.ne', hβ_pos.ne']; ring
  rw [hsimp, sub_pos]
  have hrpow : beterminH α / beterminH β < r ^ (α - β) := by
    have hlt := Real.rpow_lt_rpow hr₀_pos.le hr hsub_pos
    have hr₀_pow : r₀ ^ (α - β) = beterminH α / beterminH β := by
      dsimp [r₀]
      rw [← Real.rpow_mul (div_pos hHα_pos hHβ_pos).le,
        one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
    rwa [hr₀_pow] at hlt
  have hmul : beterminH α < beterminH β * r ^ (α - β) := by
    simpa [mul_comm] using (div_lt_iff₀ hHβ_pos).mp hrpow
  have hpos_pow : 0 < r ^ (-α - 1) := Real.rpow_pos_of_pos hr_pos _
  calc beterminH α * r ^ (-α - 1)
      < (beterminH β * r ^ (α - β)) * r ^ (-α - 1) :=
        mul_lt_mul_of_pos_right hmul hpos_pow
    _ = beterminH β * (r ^ (α - β) * r ^ (-α - 1)) := by ring
    _ = beterminH β * r ^ (-β - 1) := by
        rw [← Real.rpow_add hr_pos]; congr 2; ring

private lemma beterminLJ_unitCovolume_ge {α β : ℝ} (hβ : 2 < β) (hβα : β < α)
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hM : IsUnitCovolume M) :
    latticeEnergy (fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β))
        unitTriangularLattice ≤
      latticeEnergy (fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β)) M := by
  have hdM : DiscreteTopology M := hM.discreteTopology
  have hzM : IsZLattice ℝ M := hM.isZLattice
  have hLA : IsUnitCovolume unitTriangularLattice := isUnitCovolume_unitTriangularLattice
  have hα : 2 < α := hβ.trans hβα
  let f : ℝ → ℝ := fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β)
  have hsum_eval (N : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology N]
      [IsZLattice ℝ N] :
      latticeEnergy f N =
        (beterminH α / α) * epsteinZeta N α - (beterminH β / β) * epsteinZeta N β := by
    have hα_s := (summable_epsteinZeta N (by simpa using hα)).mul_left (beterminH α / α)
    have hβ_s := (summable_epsteinZeta N (by simpa using hβ)).mul_left (beterminH β / β)
    dsimp [f]
    rw [latticeEnergy_sub hα_s hβ_s, latticeEnergy_smul, latticeEnergy_smul,
      ← epsteinZeta_def, ← epsteinZeta_def]
  rw [hsum_eval unitTriangularLattice, hsum_eval M]
  have hmα := epsteinZeta_sub_eq_folded_mellin hM hLA hα
  have hmβ := epsteinZeta_sub_eq_folded_mellin hM hLA hβ
  have hiα := integrableOn_folded_mellin_diff hM hα
  have hiβ := integrableOn_folded_mellin_diff hM hβ
  let D : ℝ → ℝ := fun u ↦ latticeTheta M u - latticeTheta unitTriangularLattice u
  have hdiff : 2 * (((beterminH α / α) * epsteinZeta M α - (beterminH β / β) * epsteinZeta M β) -
      ((beterminH α / α) * epsteinZeta unitTriangularLattice α -
        (beterminH β / β) * epsteinZeta unitTriangularLattice β)) =
      ∫ u in Set.Ioi (1 : ℝ),
        ((u ^ (α / 2 - 1) + u ^ (-α / 2)) - (u ^ (β / 2 - 1) + u ^ (-β / 2))) * D u := by
    have hlin : 2 * (((beterminH α / α) * epsteinZeta M α - (beterminH β / β) * epsteinZeta M β) -
        ((beterminH α / α) * epsteinZeta unitTriangularLattice α -
          (beterminH β / β) * epsteinZeta unitTriangularLattice β)) =
        (2 * beterminH α / α) * (epsteinZeta M α - epsteinZeta unitTriangularLattice α) -
          (2 * beterminH β / β) * (epsteinZeta M β - epsteinZeta unitTriangularLattice β) := by
      ring
    rw [hlin, hmα, hmβ, ← integral_sub hiα hiβ]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [D]; ring
  have hnn : 0 ≤ ∫ u in Set.Ioi (1 : ℝ),
      ((u ^ (α / 2 - 1) + u ^ (-α / 2)) - (u ^ (β / 2 - 1) + u ^ (-β / 2))) * D u := by
    refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg ?_ ?_
    · exact sub_nonneg.mpr (folded_kernel_strict_mono hβ hβα hu).le
    · exact sub_nonneg.mpr (latticeTheta_unitTriangularLattice_le hM (zero_lt_one.trans hu)).1
  linarith

private noncomputable def bmParamLatticeEquiv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ℤ × ℤ ≃ planarParamLattice x y where
  toFun p := ⟨p.1 • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
      p.2 • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y], by
    rw [planarParamLattice_def]
    have hrange : Set.range ![(!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)),
        !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]] =
        {!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
    rw [hrange, Submodule.mem_span_pair]
    exact ⟨p.1, p.2, rfl⟩⟩
  invFun q :=
    let sy : ℝ := Real.sqrt y
    let n : ℤ := ⌊(q.1 : EuclideanSpace ℝ (Fin 2)) 1 / sy⌋
    (⌊((q.1 : EuclideanSpace ℝ (Fin 2)) 0 - n * (x * sy⁻¹)) * sy⌋, n)
  left_inv := fun ⟨m, n⟩ ↦ by
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have h1 : (m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
        n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]) 1 / Real.sqrt y = (n : ℝ) := by
      simp [zsmul_eq_mul, hsy]
    have h0 : ((m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
        n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]) 0 -
        (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y = (m : ℝ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, zsmul_eq_mul]
      calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹) -
            (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y
          = (m : ℝ) * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
        _ = (m : ℝ) := by rw [inv_mul_cancel₀ hsy, mul_one]
    have hn : ⌊(m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
        n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]) 1 / Real.sqrt y⌋ = n := by
      rw [h1, Int.floor_intCast]
    apply Prod.ext <;> dsimp only
    · rw [hn, h0, Int.floor_intCast]
    · exact hn
  right_inv q := by
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hqmem : (q : EuclideanSpace ℝ (Fin 2)) ∈
        Submodule.span ℤ (Set.range ![(!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)),
          !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]]) := by
      simpa only [planarParamLattice_def] using q.2
    have hrange : Set.range ![(!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)),
        !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]] =
        {!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]} := by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
    rw [hrange, Submodule.mem_span_pair] at hqmem
    obtain ⟨m, n, hq⟩ := hqmem
    have h1 : (m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
        n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]) 1 / Real.sqrt y = (n : ℝ) := by
      simp [zsmul_eq_mul, hsy]
    have h0 : ((m • (!₂[(Real.sqrt y)⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) +
        n • !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]) 0 -
        (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y = (m : ℝ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, zsmul_eq_mul]
      calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹) -
            (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y
          = (m : ℝ) * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
        _ = (m : ℝ) := by rw [inv_mul_cancel₀ hsy, mul_one]
    have hn : ⌊(q : EuclideanSpace ℝ (Fin 2)) 1 / Real.sqrt y⌋ = n := by
      rw [← hq, h1, Int.floor_intCast]
    apply Subtype.ext; dsimp only
    rw [hn, ← hq, h0, Int.floor_intCast]

private lemma bmParamLatticeEquiv_zero (x : ℝ) {y : ℝ} (hy : 0 < y) :
    bmParamLatticeEquiv x hy (0, 0) = 0 := by
  ext; simp [bmParamLatticeEquiv]

private lemma bmParamLatticeEquiv_norm_sq (x : ℝ) {y : ℝ} (hy : 0 < y) (m n : ℤ) :
    ‖((bmParamLatticeEquiv x hy (m, n) : planarParamLattice x y) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ((m : ℝ) + (n : ℝ) * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by
  dsimp [bmParamLatticeEquiv]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zsmul_eq_mul, mul_zero, zero_add]
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹)) ^ 2 +
        ((n : ℝ) * Real.sqrt y) ^ 2
      = ((m : ℝ) + (n : ℝ) * x) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ +
          (n : ℝ) ^ 2 * (Real.sqrt y) ^ 2 := by ring
    _ = ((m : ℝ) + (n : ℝ) * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by rw [hsy, div_eq_mul_inv]

private noncomputable def bmParamLatticeEquivNeZero (x : ℝ) {y : ℝ} (hy : 0 < y) :
    {p : ℤ × ℤ // p ≠ (0, 0)} ≃ {q : planarParamLattice x y // q ≠ 0} where
  toFun p := ⟨bmParamLatticeEquiv x hy p.1, fun h0 ↦ p.2 (by
    rw [← bmParamLatticeEquiv_zero x hy] at h0
    exact (bmParamLatticeEquiv x hy).injective h0)⟩
  invFun q := ⟨(bmParamLatticeEquiv x hy).symm q.1, fun h0 ↦ q.2 (by
    have := congr_arg (bmParamLatticeEquiv x hy) h0
    simpa [bmParamLatticeEquiv_zero] using this)⟩
  left_inv p := Subtype.ext ((bmParamLatticeEquiv x hy).left_inv p.1)
  right_inv q := Subtype.ext ((bmParamLatticeEquiv x hy).right_inv q.1)

private lemma beterminLJ_vertical_compress_lt
    {α β x y lam : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (hy : 0 < y) (hlam : 1 < lam)
    (hd1 : lam / Real.sqrt y < (beterminH α / beterminH β) ^ (1 / (α - β))) :
    latticeEnergy (fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β))
        (planarParamLattice x (y / lam ^ 2)) <
      latticeEnergy (fun r ↦ (beterminH α / α) * (lam * r) ^ (-α) -
          (beterminH β / β) * (lam * r) ^ (-β))
        (planarParamLattice x y) := by
  have hα : 2 < α := hβ.trans hβα
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hHα_pos : 0 < beterminH α := beterminH_pos (by linarith)
  have hHβ_pos : 0 < beterminH β := beterminH_pos (by linarith)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hy'_pos : 0 < y / lam ^ 2 := div_pos hy (sq_pos_of_pos hlam_pos)
  let r₀ : ℝ := (beterminH α / beterminH β) ^ (1 / (α - β))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hHα_pos hHβ_pos) _
  have hr₀_lt_one : r₀ < 1 := by
    have hdiv_lt : beterminH α / beterminH β < 1 := (div_lt_one hHβ_pos).mpr hH
    exact Real.rpow_lt_one (div_pos hHα_pos hHβ_pos).le hdiv_lt (one_div_pos.mpr hsub_pos)
  let f : ℝ → ℝ := fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β)
  have hmono := beterminLJ_strictMonoOn hβ hβα
  have hL1 : IsUnitCovolume (planarParamLattice x (y / lam ^ 2)) :=
    isUnitCovolume_planarParamLattice x hy'_pos
  have hL2 : IsUnitCovolume (planarParamLattice x y) := isUnitCovolume_planarParamLattice x hy
  have hd1_top : DiscreteTopology (planarParamLattice x (y / lam ^ 2)) := hL1.discreteTopology
  have hz1 : IsZLattice ℝ (planarParamLattice x (y / lam ^ 2)) := hL1.isZLattice
  have hd2_top : DiscreteTopology (planarParamLattice x y) := hL2.discreteTopology
  have hz2 : IsZLattice ℝ (planarParamLattice x y) := hL2.isZLattice
  let e1 := bmParamLatticeEquivNeZero x hy'_pos
  let e2 := bmParamLatticeEquivNeZero x hy
  have hsum1 : Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦ f ‖((e1 p).1 :
      EuclideanSpace ℝ (Fin 2))‖ := by
    have hs1 : Summable fun q : {q : planarParamLattice x (y / lam ^ 2) // q ≠ 0} ↦
        f ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ :=
      ((summable_epsteinZeta (planarParamLattice x (y / lam ^ 2)) (by simpa using hα)).mul_left
          (beterminH α / α)).sub
        ((summable_epsteinZeta (planarParamLattice x (y / lam ^ 2)) (by simpa using hβ)).mul_left
          (beterminH β / β))
    exact hs1.comp_injective e1.injective
  have hsum2 : Summable fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦ f (lam * ‖((e2 p).1 :
      EuclideanSpace ℝ (Fin 2))‖) := by
    have hs2 : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
        f (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) := by
      have hα_s : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
          (beterminH α / α) * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) := by
        have := (summable_epsteinZeta (planarParamLattice x y) (by simpa using hα)).mul_left
          ((beterminH α / α) * lam ^ (-α))
        refine this.congr fun q ↦ ?_
        rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
      have hβ_s : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
          (beterminH β / β) * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
        have := (summable_epsteinZeta (planarParamLattice x y) (by simpa using hβ)).mul_left
          ((beterminH β / β) * lam ^ (-β))
        refine this.congr fun q ↦ ?_
        rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
      exact hα_s.sub hβ_s
    exact hs2.comp_injective e2.injective
  have hnorm_cmp (p : {p : ℤ × ℤ // p ≠ (0, 0)}) :
      let n1 := ‖((e1 p).1 : EuclideanSpace ℝ (Fin 2))‖
      let n2 := lam * ‖((e2 p).1 : EuclideanSpace ℝ (Fin 2))‖
      (p.1.2 = 0 → n1 = n2) ∧ (p.1.2 ≠ 0 → r₀ < n1 ∧ n1 < n2) := by
    dsimp only
    set n1 := ‖((e1 p).1 : EuclideanSpace ℝ (Fin 2))‖
    set n2 := lam * ‖((e2 p).1 : EuclideanSpace ℝ (Fin 2))‖
    have hn1_sq : n1 ^ 2 = ((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 * (lam ^ 2 / y) +
        (p.1.2 : ℝ) ^ 2 * (y / lam ^ 2) := by
      have h := bmParamLatticeEquiv_norm_sq x hy'_pos p.1.1 p.1.2
      change n1 ^ 2 = ((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 / (y / lam ^ 2) +
        (p.1.2 : ℝ) ^ 2 * (y / lam ^ 2) at h
      rw [h]; congr 1; field_simp [hy.ne', hlam_pos.ne']
    have hn2_sq : n2 ^ 2 = ((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 * (lam ^ 2 / y) +
        (p.1.2 : ℝ) ^ 2 * (lam ^ 2 * y) := by
      rw [mul_pow, show ‖((e2 p).1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 / y + (p.1.2 : ℝ) ^ 2 * y from
        bmParamLatticeEquiv_norm_sq x hy p.1.1 p.1.2]
      field_simp [hy.ne']
    have hn1_nn : 0 ≤ n1 := norm_nonneg _
    have hn2_nn : 0 ≤ n2 := mul_nonneg hlam_pos.le (norm_nonneg _)
    refine ⟨fun hn0 ↦ ?_, fun hn0 ↦ ?_⟩
    · have hsq_eq : n1 ^ 2 = n2 ^ 2 := by rw [hn1_sq, hn2_sq, hn0]; simp
      exact (sq_eq_sq₀ hn1_nn hn2_nn).mp hsq_eq
    · have hn_sq_ge : (1 : ℝ) ≤ (p.1.2 : ℝ) ^ 2 := by
        have : 1 ≤ p.1.2 ^ 2 := by
          have := Int.one_le_abs hn0
          nlinarith [sq_abs p.1.2]
        exact_mod_cast this
      have h1_lt_y' : 1 < y / lam ^ 2 := by
        have hd1_lt_one : lam / Real.sqrt y < 1 := hd1.trans hr₀_lt_one
        have hd1_sq : (lam / Real.sqrt y) ^ 2 < 1 := by
          have hpos : 0 < lam / Real.sqrt y := div_pos hlam_pos (Real.sqrt_pos.mpr hy)
          nlinarith
        rw [div_pow, Real.sq_sqrt hy.le] at hd1_sq
        have hlt : lam ^ 2 < y := (div_lt_one hy).mp hd1_sq
        exact (one_lt_div (sq_pos_of_pos hlam_pos)).mpr hlt
      have hr0_sq_lt : r₀ ^ 2 < n1 ^ 2 := by
        have hr0_sq : r₀ ^ 2 < 1 := by
          rw [sq]; simpa using mul_lt_mul'' hr₀_lt_one hr₀_lt_one hr₀_pos.le hr₀_pos.le
        have hterm1 : 0 ≤ ((p.1.1 : ℝ) + (p.1.2 : ℝ) * x) ^ 2 * (lam ^ 2 / y) := by positivity
        have hterm2 : 1 < (p.1.2 : ℝ) ^ 2 * (y / lam ^ 2) :=
          lt_of_lt_of_le h1_lt_y' (by simpa using mul_le_mul_of_nonneg_right hn_sq_ge hy'_pos.le)
        linarith [hn1_sq]
      have hylt : y / lam ^ 2 < lam ^ 2 * y := by
        have hlam2 : 1 < lam ^ 2 := by nlinarith
        have h1 : y / lam ^ 2 < y := (div_lt_iff₀ (sq_pos_of_pos hlam_pos)).mpr (by nlinarith)
        nlinarith
      have hsq_lt : n1 ^ 2 < n2 ^ 2 := by
        have hterm2 : (p.1.2 : ℝ) ^ 2 * (y / lam ^ 2) < (p.1.2 : ℝ) ^ 2 * (lam ^ 2 * y) :=
          mul_lt_mul_of_pos_left hylt (zero_lt_one.trans_le hn_sq_ge)
        linarith [hn1_sq, hn2_sq]
      exact ⟨lt_of_pow_lt_pow_left₀ 2 hn1_nn hr0_sq_lt, lt_of_pow_lt_pow_left₀ 2 hn2_nn hsq_lt⟩
  rw [latticeEnergy_def, latticeEnergy_def, ← e1.tsum_eq, ← e2.tsum_eq]
  let p0 : {p : ℤ × ℤ // p ≠ (0, 0)} := ⟨(0, 1), by decide⟩
  refine hsum1.tsum_lt_tsum (i := p0) (fun p ↦ ?_) ?_ hsum2
  · by_cases hn0 : p.1.2 = 0
    · rw [(hnorm_cmp p).1 hn0]
    · obtain ⟨hr1, h12⟩ := (hnorm_cmp p).2 hn0
      exact (hmono hr1.le (hr1.trans h12).le h12).le
  · obtain ⟨hr1, h12⟩ := (hnorm_cmp p0).2 (by decide)
    exact hmono hr1.le (hr1.trans h12).le h12

private lemma betermin_scale_div_sqrt_lt_r0
    {α β x y lam : ℝ} (hβ : 2 < β) (hβα : β < α) (hxy : (x, y) ∈ halfFundamentalDomain)
    (hlam_pos : 0 < lam)
    (hbal : beterminH α * lam ^ (-α) * epsteinZeta (planarParamLattice x y) α =
      beterminH β * lam ^ (-β) * epsteinZeta (planarParamLattice x y) β) :
    lam / Real.sqrt y < (beterminH α / beterminH β) ^ (1 / (α - β)) := by
  have hα : 2 < α := hβ.trans hβα
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hHα_pos : 0 < beterminH α := beterminH_pos (by linarith)
  have hHβ_pos : 0 < beterminH β := beterminH_pos (by linarith)
  have hy_pos : 0 < y := (mem_halfFundamentalDomain.mp hxy).2.2.1
  have hLxy : IsUnitCovolume (planarParamLattice x y) := isUnitCovolume_planarParamLattice x hy_pos
  have hdxy : DiscreteTopology (planarParamLattice x y) := hLxy.discreteTopology
  have hzxy : IsZLattice ℝ (planarParamLattice x y) := hLxy.isZLattice
  let r₀ : ℝ := (beterminH α / beterminH β) ^ (1 / (α - β))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos hHα_pos hHβ_pos) _
  have hr₀_pow : r₀ ^ (α - β) = beterminH α / beterminH β := by
    dsimp [r₀]
    rw [← Real.rpow_mul (div_pos hHα_pos hHβ_pos).le,
      one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
  by_contra hge
  push Not at hge
  have hsumα : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
      beterminH α * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) := by
    have := (summable_epsteinZeta (planarParamLattice x y) (by simpa using hα)).mul_left
      (beterminH α * lam ^ (-α))
    refine this.congr fun q ↦ ?_
    rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
  have hsumβ : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
      beterminH β * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
    have := (summable_epsteinZeta (planarParamLattice x y) (by simpa using hβ)).mul_left
      (beterminH β * lam ^ (-β))
    refine this.congr fun q ↦ ?_
    rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
  have hterm_le (q : {q : planarParamLattice x y // q ≠ 0}) :
      beterminH α * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) ≤
        beterminH β * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
    have hq_norm : (Real.sqrt y)⁻¹ ≤ ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ :=
      inv_sqrt_le_norm_of_mem_planarParamLattice hxy q.1.2 (fun h0 ↦ q.2 (Subtype.ext h0))
    have hr_ge : r₀ ≤ lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ := by
      calc r₀ ≤ lam / Real.sqrt y := hge
        _ = lam * (Real.sqrt y)⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ :=
          mul_le_mul_of_nonneg_left hq_norm hlam_pos.le
    have hr_pos : 0 < lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ := hr₀_pos.trans_le hr_ge
    have hpow : beterminH α / beterminH β ≤
        (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β) := by
      rw [← hr₀_pow]; exact Real.rpow_le_rpow hr₀_pos.le hr_ge hsub_pos.le
    have hmul : beterminH α ≤
        beterminH β * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β) := by
      simpa [mul_comm] using (div_le_iff₀ hHβ_pos).mp hpow
    calc beterminH α * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α)
        ≤ (beterminH β * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β)) *
            (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hr_pos _).le
      _ = beterminH β * ((lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β) *
            (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α)) := by ring
      _ = beterminH β * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
          rw [← Real.rpow_add hr_pos]; congr 2; ring
  let q₂ : {q : planarParamLattice x y // q ≠ 0} :=
    bmParamLatticeEquivNeZero x hy_pos ⟨(2, 0), by decide⟩
  have hq₂_norm : ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖ = 2 * (Real.sqrt y)⁻¹ := by
    have hsq : ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (2 : ℝ) ^ 2 / y := by
      simpa [q₂, bmParamLatticeEquivNeZero] using bmParamLatticeEquiv_norm_sq x hy_pos 2 0
    have hsq' : ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (2 * (Real.sqrt y)⁻¹) ^ 2 := by
      rw [hsq, mul_pow, inv_pow, Real.sq_sqrt hy_pos.le, div_eq_mul_inv]
    exact (sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg two_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg y)))).mp hsq'
  have hstrict_q₂ :
      beterminH α * (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) <
        beterminH β * (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
    have hd1_pos : 0 < lam / Real.sqrt y := div_pos hlam_pos (Real.sqrt_pos.mpr hy_pos)
    have hr_gt : r₀ < lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖ := by
      rw [hq₂_norm]
      have heq : lam * (2 * (Real.sqrt y)⁻¹) = 2 * (lam / Real.sqrt y) := by
        rw [div_eq_mul_inv]; ring
      linarith
    have hr_pos : 0 < lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖ := hr₀_pos.trans hr_gt
    have hpow : beterminH α / beterminH β <
        (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β) := by
      rw [← hr₀_pow]; exact Real.rpow_lt_rpow hr₀_pos.le hr_gt hsub_pos
    have hmul : beterminH α <
        beterminH β * (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β) := by
      simpa [mul_comm] using (div_lt_iff₀ hHβ_pos).mp hpow
    calc beterminH α * (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α)
        < (beterminH β * (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β)) *
            (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) :=
          mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hr_pos _)
      _ = beterminH β * ((lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (α - β) *
            (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α)) := by ring
      _ = beterminH β * (lam * ‖(q₂.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
          rw [← Real.rpow_add hr_pos]; congr 2; ring
  have hlt_tsum := hsumα.tsum_lt_tsum (i := q₂) hterm_le hstrict_q₂ hsumβ
  have hlhs : (∑' q : {q : planarParamLattice x y // q ≠ 0},
      beterminH α * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α)) =
      beterminH α * lam ^ (-α) * epsteinZeta (planarParamLattice x y) α := by
    rw [epsteinZeta_def, latticeEnergy_def, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
  have hrhs : (∑' q : {q : planarParamLattice x y // q ≠ 0},
      beterminH β * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β)) =
      beterminH β * lam ^ (-β) * epsteinZeta (planarParamLattice x y) β := by
    rw [epsteinZeta_def, latticeEnergy_def, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
  linarith

private lemma betermin_ratio_lt_of_energy_lt
    {α β A₀ B₀ A₁ B₁ lam : ℝ} (hβ : 2 < β) (hβα : β < α)
    (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (hlam_pos : 0 < lam)
    (hlam_pow : lam ^ (α - β) = beterminH α * A₁ / (beterminH β * B₁))
    (hbal : beterminH α * lam ^ (-α) * A₁ = beterminH β * lam ^ (-β) * B₁)
    (henergy : (beterminH α / α) * A₀ - (beterminH β / β) * B₀ <
      (beterminH α / α) * lam ^ (-α) * A₁ - (beterminH β / β) * lam ^ (-β) * B₁) :
    A₀ ^ β / B₀ ^ α < A₁ ^ β / B₁ ^ α := by
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := by linarith
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hHα_pos : 0 < beterminH α := beterminH_pos hα_pos
  have hHβ_pos : 0 < beterminH β := beterminH_pos hβ_pos
  let V₀ : ℝ := ((beterminH β * B₀) ^ α / (beterminH α * A₀) ^ β) ^ (1 / (α - β))
  let V₁ : ℝ := ((beterminH β * B₁) ^ α / (beterminH α * A₁) ^ β) ^ (1 / (α - β))
  have hV₀_pos : 0 < V₀ := Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos (mul_pos hHβ_pos hB₀) _)
      (Real.rpow_pos_of_pos (mul_pos hHα_pos hA₀) _)) _
  have hV₁_pos : 0 < V₁ := Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos (mul_pos hHβ_pos hB₁) _)
      (Real.rpow_pos_of_pos (mul_pos hHα_pos hA₁) _)) _
  have hV₀_le : -((α - β) / (α * β)) * V₀ ≤ (beterminH α / α) * A₀ - (beterminH β / β) * B₀ := by
    have hw₁ : 0 ≤ β / α := div_nonneg hβ_pos.le hα_pos.le
    have hw₂ : 0 ≤ (α - β) / α := div_nonneg hsub_pos.le hα_pos.le
    have hw : β / α + (α - β) / α = 1 := by field_simp [hα_pos.ne']; ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (mul_pos hHα_pos hA₀).le hV₀_pos.le hw
    have hgm : (beterminH α * A₀) ^ (β / α) * V₀ ^ ((α - β) / α) = beterminH β * B₀ := by
      dsimp [V₀]
      have hposA : 0 < beterminH α * A₀ := mul_pos hHα_pos hA₀
      have hposB : 0 < beterminH β * B₀ := mul_pos hHβ_pos hB₀
      rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos hposB _)
          (Real.rpow_pos_of_pos hposA _)).le,
        show (1 / (α - β)) * ((α - β) / α) = 1 / α by field_simp [hsub_pos.ne', hα_pos.ne'],
        Real.div_rpow (Real.rpow_nonneg hposB.le _) (Real.rpow_nonneg hposA.le _),
        ← Real.rpow_mul hposB.le, ← Real.rpow_mul hposA.le,
        mul_one_div_cancel hα_pos.ne', Real.rpow_one,
        show β * (1 / α) = β / α by ring,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hposA _).ne']
    rw [hgm] at hamgm
    have hdiv := div_le_div_of_nonneg_right hamgm hβ_pos.le
    have hlhs : beterminH β * B₀ / β = (beterminH β / β) * B₀ := by ring
    have hrhs : ((β / α) * (beterminH α * A₀) + ((α - β) / α) * V₀) / β =
        (beterminH α / α) * A₀ + ((α - β) / (α * β)) * V₀ := by
      field_simp [hα_pos.ne', hβ_pos.ne']
    linarith
  have hV₁_eq : beterminH β * lam ^ (-β) * B₁ = V₁ := by
    have hpos_lhs : 0 < beterminH β * lam ^ (-β) * B₁ :=
      mul_pos (mul_pos hHβ_pos (Real.rpow_pos_of_pos hlam_pos _)) hB₁
    have hpow_eq : (beterminH β * lam ^ (-β) * B₁) ^ (α - β) = V₁ ^ (α - β) := by
      have hposA : 0 < beterminH α * A₁ := mul_pos hHα_pos hA₁
      have hposB : 0 < beterminH β * B₁ := mul_pos hHβ_pos hB₁
      rw [show beterminH β * lam ^ (-β) * B₁ = (beterminH β * B₁) * lam ^ (-β) by ring,
        Real.mul_rpow hposB.le (Real.rpow_pos_of_pos hlam_pos _).le,
        ← Real.rpow_mul hlam_pos.le,
        show (-β) * (α - β) = (α - β) * (-β) by ring,
        Real.rpow_mul hlam_pos.le, hlam_pow,
        Real.rpow_neg (div_pos hposA hposB).le,
        Real.div_rpow hposA.le hposB.le, inv_div,
        ← mul_div_assoc, ← Real.rpow_add hposB, sub_add_cancel]
      dsimp [V₁]
      rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos hposB _)
          (Real.rpow_pos_of_pos hposA _)).le,
        one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
    exact (Real.rpow_left_inj hpos_lhs.le hV₁_pos.le hsub_pos.ne').mp hpow_eq
  have henergy_L_eq :
      (beterminH α / α) * lam ^ (-α) * A₁ - (beterminH β / β) * lam ^ (-β) * B₁ =
        -((α - β) / (α * β)) * V₁ := by
    have h1 : (beterminH α / α) * lam ^ (-α) * A₁ = (1 / α) * V₁ := by
      calc (beterminH α / α) * lam ^ (-α) * A₁
          = (1 / α) * (beterminH α * lam ^ (-α) * A₁) := by ring
        _ = (1 / α) * (beterminH β * lam ^ (-β) * B₁) := by rw [hbal]
        _ = (1 / α) * V₁ := by rw [hV₁_eq]
    have h2 : (beterminH β / β) * lam ^ (-β) * B₁ = (1 / β) * V₁ := by
      calc (beterminH β / β) * lam ^ (-β) * B₁
          = (1 / β) * (beterminH β * lam ^ (-β) * B₁) := by ring
        _ = (1 / β) * V₁ := by rw [hV₁_eq]
    rw [h1, h2]
    field_simp [hα_pos.ne', hβ_pos.ne']; ring
  have hV_lt : V₁ < V₀ := by
    have hchain : -((α - β) / (α * β)) * V₀ < -((α - β) / (α * β)) * V₁ := by linarith
    have hcoeff : 0 < (α - β) / (α * β) := div_pos hsub_pos (mul_pos hα_pos hβ_pos)
    nlinarith
  have hV_pow_lt : (beterminH β * B₁) ^ α / (beterminH α * A₁) ^ β <
      (beterminH β * B₀) ^ α / (beterminH α * A₀) ^ β := by
    have hlt := Real.rpow_lt_rpow hV₁_pos.le hV_lt hsub_pos
    have h1 : V₁ ^ (α - β) = (beterminH β * B₁) ^ α / (beterminH α * A₁) ^ β := by
      dsimp [V₁]
      rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos (mul_pos hHβ_pos hB₁) _)
          (Real.rpow_pos_of_pos (mul_pos hHα_pos hA₁) _)).le,
        one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
    have h0 : V₀ ^ (α - β) = (beterminH β * B₀) ^ α / (beterminH α * A₀) ^ β := by
      dsimp [V₀]
      rw [← Real.rpow_mul (div_pos (Real.rpow_pos_of_pos (mul_pos hHβ_pos hB₀) _)
          (Real.rpow_pos_of_pos (mul_pos hHα_pos hA₀) _)).le,
        one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
    rwa [h1, h0] at hlt
  have hH_factor : 0 < beterminH β ^ α / beterminH α ^ β :=
    div_pos (Real.rpow_pos_of_pos hHβ_pos _) (Real.rpow_pos_of_pos hHα_pos _)
  have hrew1 : (beterminH β * B₁) ^ α / (beterminH α * A₁) ^ β =
      (beterminH β ^ α / beterminH α ^ β) * (B₁ ^ α / A₁ ^ β) := by
    rw [Real.mul_rpow hHβ_pos.le hB₁.le, Real.mul_rpow hHα_pos.le hA₁.le]; ring
  have hrew0 : (beterminH β * B₀) ^ α / (beterminH α * A₀) ^ β =
      (beterminH β ^ α / beterminH α ^ β) * (B₀ ^ α / A₀ ^ β) := by
    rw [Real.mul_rpow hHβ_pos.le hB₀.le, Real.mul_rpow hHα_pos.le hA₀.le]; ring
  rw [hrew1, hrew0] at hV_pow_lt
  have hratio_inv : B₁ ^ α / A₁ ^ β < B₀ ^ α / A₀ ^ β :=
    lt_of_mul_lt_mul_left hV_pow_lt hH_factor.le
  have hA₀p : 0 < A₀ ^ β := Real.rpow_pos_of_pos hA₀ _
  have hB₀p : 0 < B₀ ^ α := Real.rpow_pos_of_pos hB₀ _
  have hA₁p : 0 < A₁ ^ β := Real.rpow_pos_of_pos hA₁ _
  have hB₁p : 0 < B₁ ^ α := Real.rpow_pos_of_pos hB₁ _
  have hinv := (inv_lt_inv₀ (div_pos hB₀p hA₀p) (div_pos hB₁p hA₁p)).mpr hratio_inv
  simpa [inv_div] using hinv

/-- **Bétermin's Planar Lennard–Jones Extremal Theorem** (Bétermin 2016, *SIAM J. Math. Anal.*
48(5), 3236–3269, Theorem 1.2.B): for real exponents `2 < β < α` satisfying
`beterminH α < beterminH β` and every unit-covolume planar lattice `L` in
`EuclideanSpace ℝ (Fin 2)`, `unitTriangularLattice` minimizes the scale-invariant Epstein
Lennard–Jones ratio `epsteinLJRatio α β L`, with equality only when `L` is isometric to
`unitTriangularLattice`. -/
theorem epsteinLJRatio_unitTriangularLattice_le
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice →
        IsIsometric L unitTriangularLattice) := by
  by_cases hF : beterminH α * epsteinZeta L α ≤ beterminH β * epsteinZeta L β
  · exact epsteinLJRatio_unitTriangularLattice_le_of_beterminH_mul_le hβ hβα hL hF
  push Not at hF
  suffices hstrict : epsteinLJRatio α β unitTriangularLattice < epsteinLJRatio α β L from
    ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne'⟩
  have hdL : DiscreteTopology L := hL.discreteTopology
  have hzL : IsZLattice ℝ L := hL.isZLattice
  have hα : 2 < α := hβ.trans hβα
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hHα_pos : 0 < beterminH α := beterminH_pos (by linarith)
  have hHβ_pos : 0 < beterminH β := beterminH_pos (by linarith)
  have hA₁ : 0 < epsteinZeta L α := epsteinZeta_pos (by simp) (by simpa using hα)
  have hB₁ : 0 < epsteinZeta L β := epsteinZeta_pos (by simp) (by simpa using hβ)
  have hA₀ : 0 < epsteinZeta unitTriangularLattice α :=
    epsteinZeta_pos (by simp) (by simpa using hα)
  have hB₀ : 0 < epsteinZeta unitTriangularLattice β :=
    epsteinZeta_pos (by simp) (by simpa using hβ)
  let lam : ℝ := (beterminH α * epsteinZeta L α / (beterminH β * epsteinZeta L β)) ^ (1 / (α - β))
  have hlam_gt_one : 1 < lam :=
    Real.one_lt_rpow ((one_lt_div (mul_pos hHβ_pos hB₁)).mpr hF) (one_div_pos.mpr hsub_pos)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt_one
  have hlam_pow : lam ^ (α - β) =
      beterminH α * epsteinZeta L α / (beterminH β * epsteinZeta L β) := by
    dsimp [lam]
    rw [← Real.rpow_mul (div_pos (mul_pos hHα_pos hA₁) (mul_pos hHβ_pos hB₁)).le,
      one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
  have hbal : beterminH α * lam ^ (-α) * epsteinZeta L α =
      beterminH β * lam ^ (-β) * epsteinZeta L β := by
    have h1 : lam ^ (-β) = lam ^ (α - β) * lam ^ (-α) := by
      rw [← Real.rpow_add hlam_pos]; congr 1; ring
    rw [h1, hlam_pow]
    field_simp [hHβ_pos.ne', hB₁.ne']
  obtain ⟨x, y, hxy, hiso⟩ := exists_mem_halfFundamentalDomain_isIsometric L hL
  have hy_pos : 0 < y := (mem_halfFundamentalDomain.mp hxy).2.2.1
  have hLxy : IsUnitCovolume (planarParamLattice x y) := isUnitCovolume_planarParamLattice x hy_pos
  have hdxy : DiscreteTopology (planarParamLattice x y) := hLxy.discreteTopology
  have hzxy : IsZLattice ℝ (planarParamLattice x y) := hLxy.isZLattice
  have hA₁_eq : epsteinZeta L α = epsteinZeta (planarParamLattice x y) α :=
    ZLattice.IsIsometric.epsteinZeta_eq hiso α
  have hB₁_eq : epsteinZeta L β = epsteinZeta (planarParamLattice x y) β :=
    ZLattice.IsIsometric.epsteinZeta_eq hiso β
  have hd1_lt := betermin_scale_div_sqrt_lt_r0 hβ hβα hxy hlam_pos
    (by rwa [← hA₁_eq, ← hB₁_eq])
  have hcomp := beterminLJ_vertical_compress_lt (x := x) hβ hβα hH hy_pos hlam_gt_one hd1_lt
  have hA2_le := beterminLJ_unitCovolume_ge hβ hβα
    (isUnitCovolume_planarParamLattice x (div_pos hy_pos (sq_pos_of_pos hlam_pos)))
  have henergy_A2 :
      latticeEnergy (fun r ↦ (beterminH α / α) * r ^ (-α) - (beterminH β / β) * r ^ (-β))
        unitTriangularLattice =
        (beterminH α / α) * epsteinZeta unitTriangularLattice α -
          (beterminH β / β) * epsteinZeta unitTriangularLattice β := by
    have hα_s := (summable_epsteinZeta unitTriangularLattice (by simpa using hα)).mul_left
      (beterminH α / α)
    have hβ_s := (summable_epsteinZeta unitTriangularLattice (by simpa using hβ)).mul_left
      (beterminH β / β)
    rw [latticeEnergy_def, hα_s.tsum_sub hβ_s, tsum_mul_left, tsum_mul_left,
      epsteinZeta_def, epsteinZeta_def, latticeEnergy_def, latticeEnergy_def]
  have henergy_L :
      latticeEnergy (fun r ↦ (beterminH α / α) * (lam * r) ^ (-α) -
          (beterminH β / β) * (lam * r) ^ (-β)) (planarParamLattice x y) =
        (beterminH α / α) * lam ^ (-α) * epsteinZeta L α -
          (beterminH β / β) * lam ^ (-β) * epsteinZeta L β := by
    have hα_s : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
        (beterminH α / α) * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-α) := by
      have := (summable_epsteinZeta (planarParamLattice x y) (by simpa using hα)).mul_left
        ((beterminH α / α) * lam ^ (-α))
      refine this.congr fun q ↦ ?_
      rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
    have hβ_s : Summable fun q : {q : planarParamLattice x y // q ≠ 0} ↦
        (beterminH β / β) * (lam * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖) ^ (-β) := by
      have := (summable_epsteinZeta (planarParamLattice x y) (by simpa using hβ)).mul_left
        ((beterminH β / β) * lam ^ (-β))
      refine this.congr fun q ↦ ?_
      rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
    rw [latticeEnergy_def, hα_s.tsum_sub hβ_s]
    congr 1
    · rw [hA₁_eq, epsteinZeta_def, latticeEnergy_def, ← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
    · rw [hB₁_eq, epsteinZeta_def, latticeEnergy_def, ← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      rw [Real.mul_rpow hlam_pos.le (norm_nonneg _)]; ring
  rw [epsteinLJRatio_def, epsteinLJRatio_def]
  exact betermin_ratio_lt_of_energy_lt hβ hβα hA₀ hB₀ hA₁ hB₁ hlam_pos hlam_pow hbal
    (by linarith [hA2_le, hcomp, henergy_A2, henergy_L])

end FoldedMellinOptimality

end ZLattice

end
