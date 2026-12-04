module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelLocal

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Sector Parametrization, Half-Disc Structure Lemma, Critical Charts, and Zero Measure

Develops the local sector structure around points of the critical graph `D.critGraph` of a
Jenkins--Strebel quadratic differential on `OnePoint ℂ`:

1. **Sector Parametrization (`sectorMap`)**: holomorphic parametrization of each of the `k + 2`
   canonical sectors around a point of vanishing order `k`, pulling back `ζ^k dζ^{\otimes 2}` to
   `dw^{\otimes 2}` on the upper half-disc and extending continuously to the real boundary.
2. **Half-Disc Structure Lemma (`StrebelAtlas.halfDisc_formula`)**: any holomorphic map from an
   upper half-disc `H_ρ` into `OnePoint ℂ \ P` with `q.pullback f = dw^{\otimes 2}` and
   `f 0 ∈ D.critGraph` maps `H_ρ` into a single ring domain `D.U p` with the exact exponential
   formula `D.ψ p (f w) = exp(i θ + i (2π / L p) w)`.
3. **Critical Charts (`CriticalChart`, `StrebelAtlas.exists_criticalChart`) & Measure Zero**:
   shows that around every `x₀ ∈ D.critGraph` of order `k`, `D.critGraph` is locally the exact
   `(k + 2)`-ray star, and deduces `volume (OnePoint.some ⁻¹' D.critGraph) = 0`.

## Main declarations

* `TauCeti.RiemannSurface.sectorMap`, `TauCeti.RiemannSurface.hasDerivAt_sectorMap`,
  `TauCeti.RiemannSurface.continuousOn_sectorMap`,
  `TauCeti.RiemannSurface.mem_ball_eq_ray_or_sectorMap`.
* `TauCeti.RiemannSurface.StrebelAtlas.halfDisc_formula`.
* `TauCeti.RiemannSurface.CriticalChart`,
  `TauCeti.RiemannSurface.CriticalChart.mem_critGraph_iff`,
  `TauCeti.RiemannSurface.CriticalChart.mem_zeroSet_iff`,
  `TauCeti.RiemannSurface.StrebelAtlas.exists_criticalChart`,
  `TauCeti.RiemannSurface.StrebelAtlas.volume_critGraph_eq_zero`.
-/

@[expose] public noncomputable section

open Complex Metric MeasureTheory Set Filter Topology Function OnePoint IsManifold
open scoped Real Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### 1. Sector Parametrization -/

/-- The `j`-th open sector parametrization sending the upper half-disc to the `j`-th sector of a
canonical coordinate disc of vanishing order `k`, extended continuously by `0` at `0`. -/
def sectorMap (k : ℕ) (j : Fin (k + 2)) (w : ℂ) : ℂ :=
  if w = 0 then 0 else
    Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.log ((((k + 2 : ℕ) : ℝ) / 2 : ℝ) * w))

/-- Value of `sectorMap` at `0`. -/
@[simp] theorem sectorMap_zero (k : ℕ) (j : Fin (k + 2)) : sectorMap k j 0 = 0 := by
  simp [sectorMap]

/-- Radial norm formula for `sectorMap`. -/
theorem norm_sectorMap (k : ℕ) (j : Fin (k + 2)) (w : ℂ) :
    ‖sectorMap k j w‖ = ((((k + 2 : ℕ) : ℝ) / 2) * ‖w‖) ^ (2 / ((k + 2 : ℕ) : ℝ)) := by
  by_cases hw : w = 0
  · subst hw
    have hexp_pos : (0 : ℝ) < 2 / ((k + 2 : ℕ) : ℝ) := by positivity
    rw [sectorMap_zero, norm_zero, mul_zero, Real.zero_rpow hexp_pos.ne']
  · simp only [sectorMap, hw, ↓reduceIte, Complex.norm_exp, Complex.add_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.log_re]
    have hpos : 0 < (((k + 2 : ℕ) : ℝ) / 2) * ‖w‖ := by
      have : 0 < ‖w‖ := norm_pos_iff.mpr hw; positivity
    have hnorm : ‖((((k + 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * w‖ = (((k + 2 : ℕ) : ℝ) / 2) * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm, Real.rpow_def_of_pos hpos]
    congr 1; ring

/-- `sectorMap k j` maps `ball 0 ρ` into `ball 0 R` when
`ρ = (2 / (k + 2)) * R ^ ((k + 2) / 2)`. -/
theorem sectorMap_mapsTo_ball {k : ℕ} (j : Fin (k + 2)) {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ = (2 / ((k + 2 : ℕ) : ℝ)) * R ^ (((k + 2 : ℕ) : ℝ) / 2)) :
    MapsTo (sectorMap k j) (ball (0 : ℂ) ρ) (ball (0 : ℂ) R) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_sectorMap]
  have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hlt : (((k + 2 : ℕ) : ℝ) / 2) * ‖w‖ < R ^ (((k + 2 : ℕ) : ℝ) / 2) := by
    calc (((k + 2 : ℕ) : ℝ) / 2) * ‖w‖
        < (((k + 2 : ℕ) : ℝ) / 2) * ρ := mul_lt_mul_of_pos_left hw (by positivity)
      _ = R ^ (((k + 2 : ℕ) : ℝ) / 2) := by rw [hρ]; field_simp [hn_pos.ne']
  have hpow := Real.rpow_lt_rpow (by positivity) hlt
    (show (0 : ℝ) < 2 / ((k + 2 : ℕ) : ℝ) by positivity)
  rw [← Real.rpow_mul hR.le] at hpow
  have hexp : (((k + 2 : ℕ) : ℝ) / 2) * (2 / ((k + 2 : ℕ) : ℝ)) = 1 := by
    field_simp [hn_pos.ne']
  rw [hexp, Real.rpow_one] at hpow
  exact hpow

/-- `sectorMap k j` is holomorphic on the upper half-plane `{w | 0 < w.im}` and pulls back
`ζ^k dζ^{\otimes 2}` to `dw^{\otimes 2}`. -/
theorem hasDerivAt_sectorMap {k : ℕ} (j : Fin (k + 2)) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (sectorMap k j)
      (sectorMap k j w * ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w⁻¹) w ∧
    (sectorMap k j w) ^ k *
      (sectorMap k j w * ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w⁻¹) ^ 2 = 1 := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  let c : ℝ := ((k + 2 : ℕ) : ℝ) / 2
  have hc_pos : 0 < c := by positivity
  have hslit : (c : ℂ) * w ∈ Complex.slitPlane := Or.inr <| by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact (mul_pos hc_pos hw).ne'
  have hev : sectorMap k j =ᶠ[𝓝 w] fun u ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
        ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.log ((c : ℂ) * u)) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hw0) fun u (hu : u ≠ 0) ↦ by
      simp [sectorMap, hu, c]
  have hd_log : HasDerivAt (fun u ↦ Complex.log ((c : ℂ) * u)) w⁻¹ w := by
    have h1 := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp w
      ((hasDerivAt_id w).const_mul (c : ℂ))
    exact h1.congr_deriv (by field_simp [Complex.ofReal_ne_zero.mpr hc_pos.ne', hw0])
  have hd_exp : HasDerivAt (fun u ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
        ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.log ((c : ℂ) * u)))
      (sectorMap k j w * ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w⁻¹) w := by
    have h1 := ((hd_log.const_mul (((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ))).const_add
      (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ))).cexp
    exact h1.congr_deriv (by simp only [sectorMap, hw0, ↓reduceIte, c]; ring)
  have hd : HasDerivAt (sectorMap k j)
      (sectorMap k j w * ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w⁻¹) w :=
    hd_exp.congr_of_eventuallyEq hev
  have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
  have hpow : (sectorMap k j w) ^ (k + 2) = ((c : ℂ) * w) ^ 2 := by
    simp only [sectorMap, hw0, ↓reduceIte, ← Complex.exp_nat_mul]
    have harg : ((k + 2 : ℕ) : ℂ) *
        (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.log ((c : ℂ) * w)) =
        (j.1 : ℕ) * (2 * Real.pi * Complex.I) + (2 : ℕ) * Complex.log ((c : ℂ) * w) := by
      push_cast; field_simp [hk2]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_nat_mul, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
  refine ⟨hd, ?_⟩
  have h1 : (sectorMap k j w) ^ k *
      (sectorMap k j w * ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * w⁻¹) ^ 2 =
      (sectorMap k j w) ^ (k + 2) * (((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 * (w ^ 2)⁻¹) := by
    rw [pow_add]; ring
  rw [h1, hpow]
  simp only [c]; push_cast
  field_simp [hk2, hw0]

/-- `sectorMap k j` is continuous on the closed upper half-plane `{w : ℂ | 0 ≤ w.im}`. -/
theorem continuousOn_sectorMap (k : ℕ) (j : Fin (k + 2)) :
    ContinuousOn (sectorMap k j) {w : ℂ | 0 ≤ w.im} := by
  intro w hw
  by_cases hw0 : w = 0
  · subst hw0
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, sectorMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun u : ℂ ↦
        ((((k + 2 : ℕ) : ℝ) / 2) * ‖u‖) ^ (2 / ((k + 2 : ℕ) : ℝ))) :=
      (continuous_const.mul continuous_norm).rpow_const (fun _ ↦ Or.inr (by positivity))
    have hexp_pos : (0 : ℝ) < 2 / ((k + 2 : ℕ) : ℝ) := by positivity
    have h0 : ((((k + 2 : ℕ) : ℝ) / 2) * ‖(0 : ℂ)‖) ^ (2 / ((k + 2 : ℕ) : ℝ)) = 0 := by
      rw [norm_zero, mul_zero, Real.zero_rpow hexp_pos.ne']
    have ht := (hcont.continuousAt (x := (0 : ℂ))).tendsto
    rw [h0] at ht
    simpa [norm_sectorMap] using ht
  · let c : ℝ := ((k + 2 : ℕ) : ℝ) / 2
    have hc_pos : 0 < c := by positivity
    have hev : sectorMap k j =ᶠ[𝓝 w] fun u ↦
        Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
          ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.log ((c : ℂ) * u)) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hw0) fun u (hu : u ≠ 0) ↦ by
        simp [sectorMap, hu, c]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (hev.filter_mono nhdsWithin_le_nhds)
      (by simp [sectorMap, hw0, c])
    have hlog_cwa :
        ContinuousWithinAt (fun u ↦ Complex.log ((c : ℂ) * u)) {u : ℂ | 0 ≤ u.im} w := by
      by_cases hslit : (c : ℂ) * w ∈ Complex.slitPlane
      · exact (((Complex.hasStrictDerivAt_log hslit).hasDerivAt.continuousAt).comp
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
      · have him0 : ((c : ℂ) * w).im = 0 := by
          by_contra hne; exact hslit (Or.inr hne)
        have hre_neg : ((c : ℂ) * w).re < 0 := by
          have hre_le : ((c : ℂ) * w).re ≤ 0 := by
            by_contra hgt; push Not at hgt; exact hslit (Or.inl hgt)
          refine lt_of_le_of_ne hre_le fun h0 ↦ ?_
          have hcw0 : (c : ℂ) * w = 0 := Complex.ext h0 him0
          exact hw0 ((mul_eq_zero.mp hcw0).resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne'))
        have hmaps : MapsTo (fun u : ℂ ↦ (c : ℂ) * u) {u : ℂ | 0 ≤ u.im} {u : ℂ | 0 ≤ u.im} :=
          fun u hu ↦ by
            simp only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]
            exact mul_nonneg hc_pos.le hu
        exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre_neg him0).comp
          (continuous_const.mul continuous_id).continuousWithinAt hmaps
    exact (continuousWithinAt_const.add (continuousWithinAt_const.mul hlog_cwa)).cexp

/-- Explicit formula for `sectorMap k j` on positive real numbers. -/
theorem sectorMap_ofReal_pos (k : ℕ) (j : Fin (k + 2)) {x : ℝ} (hx : 0 < x) :
    sectorMap k j (x : ℂ) =
      ((((((k + 2 : ℕ) : ℝ) / 2) * x) ^ (2 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [sectorMap, hx0, ↓reduceIte, ← Complex.ofReal_mul]
  have hpos : 0 < (((k + 2 : ℕ) : ℝ) / 2) * x := by positivity
  rw [← Complex.ofReal_log hpos.le, Complex.exp_add, mul_comm (Complex.exp _),
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm (2 / ((k + 2 : ℕ) : ℝ)),
    ← Real.rpow_def_of_pos hpos]

/-- Explicit formula for `sectorMap k j` on negative real numbers (lands on ray `j + 1`). -/
theorem sectorMap_ofReal_neg (k : ℕ) (j : Fin (k + 2)) {x : ℝ} (hx : x < 0) :
    sectorMap k j (x : ℂ) =
      ((((((k + 2 : ℕ) : ℝ) / 2) * (-x)) ^ (2 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
  simp only [sectorMap, hx0, ↓reduceIte, ← Complex.ofReal_mul]
  have hneg : (((k + 2 : ℕ) : ℝ) / 2) * x < 0 := mul_neg_of_pos_of_neg (by positivity) hx
  have hpos : 0 < (((k + 2 : ℕ) : ℝ) / 2) * (-x) := by linarith
  have hlog : Complex.log ((((((k + 2 : ℕ) : ℝ) / 2) * x : ℝ) : ℂ)) =
      (Real.log ((((k + 2 : ℕ) : ℝ) / 2) * (-x)) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg,
      Complex.arg_ofReal_of_neg hneg]
    have heq : -((((k + 2 : ℕ) : ℝ) / 2) * x) = (((k + 2 : ℕ) : ℝ) / 2) * (-x) := by ring
    rw [heq]
  rw [hlog]
  have hsplit : Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((2 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) *
        ((Real.log ((((k + 2 : ℕ) : ℝ) / 2) * (-x)) : ℂ) + (Real.pi : ℂ) * Complex.I) =
      ((Real.log ((((k + 2 : ℕ) : ℝ) / 2) * (-x)) * (2 / ((k + 2 : ℕ) : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hpos]

/-- For `k = 0`, `sectorMap 0 ⟨0, _⟩` is the identity. -/
theorem sectorMap_zero_idx0 (w : ℂ) : sectorMap 0 ⟨0, by omega⟩ w = w := by
  by_cases hw : w = 0
  · simp [hw]
  · simp only [sectorMap, hw, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, mul_zero, zero_div,
      Complex.ofReal_zero, zero_add]
    norm_num
    exact Complex.exp_log hw

/-- For `k = 0`, `sectorMap 0 ⟨1, _⟩` is negation. -/
theorem sectorMap_zero_idx1 (w : ℂ) : sectorMap 0 ⟨1, by omega⟩ w = -w := by
  by_cases hw : w = 0
  · simp [hw]
  · simp only [sectorMap, hw, ↓reduceIte, Nat.cast_one, mul_one]
    have h2pi : (2 * Real.pi / ((0 + 2 : ℕ) : ℝ) : ℝ) = Real.pi := by push_cast; ring
    have h22 : (2 / ((0 + 2 : ℕ) : ℝ) : ℝ) = 1 := by norm_num
    have h22' : (((0 + 2 : ℕ) : ℝ) / 2 : ℝ) = 1 := by norm_num
    rw [h2pi, h22, h22', Complex.ofReal_one, one_mul, one_mul, Complex.exp_add,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, Complex.exp_log hw, neg_one_mul]

/-- Every point of `ball 0 R` either lies on one of the `k + 2` rays or is the image under
`sectorMap k j` of a point in the upper half-disc `H_ρ`. -/
theorem mem_ball_eq_ray_or_sectorMap {k : ℕ} {R ρ : ℝ} (hR : 0 < R)
    (hρ : ρ = (2 / ((k + 2 : ℕ) : ℝ)) * R ^ (((k + 2 : ℕ) : ℝ) / 2))
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) R) :
    (∃ (j : Fin (k + 2)) (t : ℝ), 0 ≤ t ∧ t < R ∧
        ζ = (t : ℂ) * Complex.exp
          (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ))) ∨
    (∃ (j : Fin (k + 2)) (w : ℂ),
      w ∈ ball (0 : ℂ) ρ ∧ 0 < w.im ∧ sectorMap k j w = ζ) := by
  by_cases hζ0 : ζ = 0
  · exact Or.inl ⟨⟨0, by omega⟩, 0, le_rfl, hR, by simp [hζ0]⟩
  · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hnorm_lt : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ
    let α : ℝ := if 0 ≤ Complex.arg ζ then Complex.arg ζ else Complex.arg ζ + 2 * Real.pi
    have hα_range : 0 ≤ α ∧ α < 2 * Real.pi := by
      have hlo := Complex.neg_pi_lt_arg ζ
      have hhi := Complex.arg_le_pi ζ
      dsimp only [α]
      split_ifs with h0
      · exact ⟨h0, by linarith [Real.pi_pos]⟩
      · push Not at h0; exact ⟨by linarith, by linarith⟩
    have hζ_polar : ζ = (‖ζ‖ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
      have h0 := Complex.norm_mul_exp_arg_mul_I ζ
      dsimp only [α]
      split_ifs with hpos
      · rw [mul_comm Complex.I]; exact h0.symm
      · rw [show Complex.I * ((Complex.arg ζ + 2 * Real.pi : ℝ) : ℂ) =
            (Complex.arg ζ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact h0.symm
    let n : ℕ := k + 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let q_val : ℝ := α * (n : ℝ) / (2 * Real.pi)
    have hq_nn : 0 ≤ q_val := by have := hα_range.1; positivity
    have hq_lt : q_val < (n : ℝ) := by
      have h1 : α * (n : ℝ) < (2 * Real.pi) * (n : ℝ) :=
        mul_lt_mul_of_pos_right hα_range.2 hn_pos
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr (by linarith)
    let j_nat : ℕ := Nat.floor q_val
    have hj_lt : j_nat < n := by
      rw [← Nat.cast_lt (α := ℝ)]
      exact (Nat.floor_le hq_nn).trans_lt hq_lt
    let j : Fin (k + 2) := ⟨j_nat, hj_lt⟩
    have hj_le : 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) ≤ α := by
      have h1 : (j_nat : ℝ) ≤ q_val := Nat.floor_le hq_nn
      rw [div_le_iff₀ hn_pos]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h1
      linarith
    have hj_gt : α < 2 * Real.pi * ((j.1 : ℝ) + 1) / (n : ℝ) := by
      have h1 : q_val < (j_nat : ℝ) + 1 := Nat.lt_floor_add_one q_val
      rw [lt_div_iff₀ hn_pos]
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h1
      linarith
    by_cases heq : α = 2 * Real.pi * (j.1 : ℝ) / (n : ℝ)
    · exact Or.inl ⟨j, ‖ζ‖, hnorm_pos.le, hnorm_lt, by rw [← heq]; exact hζ_polar⟩
    · have hα_gt : 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) < α := lt_of_le_of_ne hj_le (Ne.symm heq)
      let β : ℝ := ((n : ℝ) / 2) * (α - 2 * Real.pi * (j.1 : ℝ) / (n : ℝ))
      have hβ_pos : 0 < β := mul_pos (by positivity) (sub_pos.mpr hα_gt)
      have hβ_lt : β < Real.pi := by
        have h1 : α - 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) < 2 * Real.pi / (n : ℝ) := by
          have : 2 * Real.pi * ((j.1 : ℝ) + 1) / (n : ℝ) -
              2 * Real.pi * (j.1 : ℝ) / (n : ℝ) = 2 * Real.pi / (n : ℝ) := by ring
          linarith
        calc β < ((n : ℝ) / 2) * (2 * Real.pi / (n : ℝ)) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = Real.pi := by field_simp [hn_pos.ne']
      let r : ℝ := (2 / (n : ℝ)) * ‖ζ‖ ^ ((n : ℝ) / 2)
      have hr_pos : 0 < r := by positivity
      have hr_lt : r < ρ := by
        rw [hρ]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hnorm_pos.le hnorm_lt (by positivity))
          (by positivity)
      let w : ℂ := (r : ℂ) * Complex.exp (Complex.I * (β : ℂ))
      have hw_norm : ‖w‖ = r := by
        simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_im : 0 < w.im := by
        have : w.im = r * Real.sin β := by
          simp [w, mul_comm Complex.I, Complex.exp_mul_I, Complex.sin_ofReal_re]
        rw [this]
        exact mul_pos hr_pos (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt)
      have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hw_im; exact lt_irrefl 0 hw_im
      refine Or.inr ⟨j, w, by rwa [mem_ball_zero_iff, hw_norm], hw_im, ?_⟩
      simp only [sectorMap, hw0, ↓reduceIte]
      have hcw : ((((n : ℝ) / 2 : ℝ) : ℂ) * w) =
          ((‖ζ‖ ^ ((n : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
        simp only [w, r, ← mul_assoc, ← Complex.ofReal_mul]
        congr 1
        · congr 1; field_simp [hn_pos.ne']
        · congr 1; ring
      have hlog_cw : Complex.log ((((n : ℝ) / 2 : ℝ) : ℂ) * w) =
          (Real.log (‖ζ‖ ^ ((n : ℝ) / 2)) : ℂ) + (β : ℂ) * Complex.I := by
        rw [hcw,
          Complex.log_ofReal_mul (Real.rpow_pos_of_pos hnorm_pos _) (Complex.exp_ne_zero _),
          Complex.log_exp
            (by
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
                Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
              linarith [Real.pi_pos, hβ_pos])
            (by
              simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
                Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
              exact hβ_lt.le)]
      rw [show ((k + 2 : ℕ) : ℝ) = (n : ℝ) from rfl, hlog_cw, Real.log_rpow hnorm_pos]
      have harg_eq : Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ) +
          ((2 / (n : ℝ) : ℝ) : ℂ) *
            ((((n : ℝ) / 2 * Real.log ‖ζ‖ : ℝ) : ℂ) + (β : ℂ) * Complex.I) =
          (Real.log ‖ζ‖ : ℂ) + Complex.I * (α : ℂ) := by
        have hβ_eq : (2 / (n : ℝ)) * β = α - 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by
          simp only [β]; field_simp [hn_pos.ne']
        have hlog_eq : (2 / (n : ℝ)) * ((n : ℝ) / 2 * Real.log ‖ζ‖) = Real.log ‖ζ‖ := by
          field_simp [hn_pos.ne']
        have harg1 : ((2 / (n : ℝ) : ℝ) : ℂ) * ((((n : ℝ) / 2 * Real.log ‖ζ‖ : ℝ) : ℂ)) =
            (Real.log ‖ζ‖ : ℂ) := by
          rw [← Complex.ofReal_mul, hlog_eq]
        have harg2 : ((2 / (n : ℝ) : ℝ) : ℂ) * ((β : ℂ) * Complex.I) =
            Complex.I * (((α - 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, hβ_eq, mul_comm]
        rw [mul_add, harg1, harg2]
        push_cast; ring
      rw [harg_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos, ← hζ_polar]

/-! ### 2. Half-Disc Structure Lemma -/

private theorem convex_im_gt (a : ℝ) : Convex ℝ {w : ℂ | a < w.im} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  have h1 : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    rw [hv1, zero_mul, zero_add, one_mul]; exact hy
  · linarith [mul_lt_mul_of_pos_left hx hu', mul_le_mul_of_nonneg_left hy.le hv]

private theorem convex_im_lt (a : ℝ) : Convex ℝ {w : ℂ | w.im < a} := by
  intro x hx y hy u v hu hv huv
  simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  have h1 : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    rw [hv1, zero_mul, zero_add, one_mul]; exact hy
  · linarith [mul_lt_mul_of_pos_left hx hu', mul_le_mul_of_nonneg_left hy.le hv]

/-- **Half-Disc Structure Lemma**: if `f : ℂ → OnePoint ℂ` is holomorphic on the upper half-disc
`H_ρ = {w ∈ ball 0 ρ | 0 < w.im}` with image in `OnePoint ℂ \ P`, continuous on `H_ρ ∪ {0}`,
satisfies `f 0 ∈ D.critGraph`, and pulls back `q` to `dw^{\otimes 2}` on `H_ρ`, then all of `H_ρ`
maps into a single ring domain `D.U p` with the exact exponential formula for `D.ψ p`. -/
theorem StrebelAtlas.halfDisc_formula {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → OnePoint ℂ}
    (hf_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f {w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 < w.im})
    (hf_cont0 : ContinuousWithinAt f ({w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 < w.im} ∪ {0}) 0)
    (hf_notP : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → f w ∉ P)
    (hf0_crit : f 0 ∈ D.critGraph)
    (hf_pull : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im →
      (q.pullback f).coeff (OpenPartialHomeomorph.refl ℂ) w = 1) :
    ∃ (p : P) (θ : ℝ), ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im →
      f w ∈ D.U p ∧
      D.ψ p (f w) = Complex.exp (Complex.I * (θ : ℂ) +
        Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w) := by
  let H : Set ℂ := {w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 < w.im}
  have hH_open : IsOpen H := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hf_contH : ContinuousOn f H := hf_mdiff.continuousOn
  -- Step 1: On each component `C` of `H ∩ f⁻¹'(D.U p)`, `D.ψ p ∘ f = a₀ exp(i s (2π/L p) w)`.
  have hcomp_form : ∀ (p : P) (w₀ : ℂ), w₀ ∈ H ∩ f ⁻¹' D.U p →
      ∃ (s : ℝ) (a₀ : ℂ), (s = 1 ∨ s = -1) ∧ a₀ ≠ 0 ∧
        ∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀,
          D.ψ p (f w) =
            a₀ * Complex.exp (Complex.I * ((s * (2 * Real.pi / L p.1) : ℝ) : ℂ) * w) := by
    intro p w₀ hw₀
    let U₀ : Set ℂ := H ∩ f ⁻¹' D.U p
    have hU₀_open : IsOpen U₀ := hf_contH.isOpen_inter_preimage hH_open (D.isOpen_U p)
    let C : Set ℂ := connectedComponentIn U₀ w₀
    have hC_open : IsOpen C := hU₀_open.connectedComponentIn
    have hC_conn : IsPreconnected C := (isConnected_connectedComponentIn_iff.mpr hw₀).isPreconnected
    have hC_sub : C ⊆ U₀ := connectedComponentIn_subset U₀ w₀
    let h : ℂ → ℂ := D.ψ p ∘ f
    have hh_diff : DifferentiableOn ℂ h C := fun w hw ↦ by
      have hwU := hC_sub hw
      have h1 := (D.mdiff_ψ p).mdifferentiableAt ((D.isOpen_U p).mem_nhds hwU.2)
      have h2 := hf_mdiff.mdifferentiableAt (hH_open.mem_nhds hwU.1)
      exact (mdifferentiableAt_iff_differentiableAt.mp (h1.comp w h2)).differentiableWithinAt
    have hh_ne0 : ∀ w ∈ C, h w ≠ 0 := fun w hw h0 ↦
      hf_notP w (hC_sub hw).1.1 (hC_sub hw).1.2 ((D.ψ_eq_zero_iff (hC_sub hw).2).mp h0 ▸ p.2)
    let α_c : ℂ := Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ)
    have hα_ne : α_c ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (by have := D.L_pos p; positivity))
    have hlogderiv_sq : ∀ w ∈ C, (deriv h w / h w) ^ 2 = α_c ^ 2 := fun w hw ↦ by
      have hwU := hC_sub hw
      have hfw : f w = D.φ p (h w) := (D.rightInvOn p hwU.2).symm
      have hh_ball : h w ∈ ball (0 : ℂ) 1 := D.mapsTo_ψ p hwU.2
      have hpb_comp : (q.pullback f) w = ((q.pullback (D.φ p)).pullback h) w := by
        have hev : f =ᶠ[𝓝 w] D.φ p ∘ h :=
          Filter.eventually_of_mem (hU₀_open.mem_nhds hwU) fun u hu ↦ (D.rightInvOn p hu.2).symm
        have hmd_eq : mfderiv 𝓘(ℂ) 𝓘(ℂ) f w = mfderiv 𝓘(ℂ) 𝓘(ℂ) (D.φ p ∘ h) w :=
          hev.mfderiv_eq
        have h1 := q.pullback_comp_apply (φ := h) (ψ := D.φ p)
          (mdifferentiableAt_iff_differentiableAt.mpr
            (hh_diff.differentiableAt (hC_open.mem_nhds hw)))
          ((D.mdiff_φ p).mdifferentiableAt (isOpen_ball.mem_nhds hh_ball))
        rw [← h1]
        have hq_eq : q (f w) = q ((D.φ p ∘ h) w) := by
          change q (f w) = q (D.φ p (h w)); rw [hfw]
        exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun v' ↦ by
          simp only [QuadraticDifferential.pullback_apply]
          rw [hq_eq, hmd_eq]
          rfl
      have hcoeff1 : (q.pullback f).coeff (OpenPartialHomeomorph.refl ℂ) w =
          (q.pullback (D.φ p)).coeff (OpenPartialHomeomorph.refl ℂ) (h w) * (deriv h w) ^ 2 := by
        have hpb := (q.pullback (D.φ p)).coeff_pullback (φ := h)
          (e := OpenPartialHomeomorph.refl ℂ) (d := OpenPartialHomeomorph.refl ℂ)
          (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) w)
          (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (h w)) (mem_univ w) (mem_univ (h w))
          (mdifferentiableAt_iff_differentiableAt.mpr
            (hh_diff.differentiableAt (hC_open.mem_nhds hw)))
        have hleft : (q.pullback f).coeff (OpenPartialHomeomorph.refl ℂ) w =
            ((q.pullback (D.φ p)).pullback h).coeff (OpenPartialHomeomorph.refl ℂ) w := by
          simp only [QuadraticDifferential.coeff_def]
          exact DFunLike.congr_fun (DFunLike.congr_fun hpb_comp _) _
        rw [hleft]
        simpa only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id_eq,
          Function.comp_id, Function.id_comp] using hpb
      rw [hf_pull w hwU.1.1 hwU.1.2, D.coeff_pullback_φ p (h w) ⟨hh_ball, hh_ne0 w hw⟩] at hcoeff1
      have hLp_C : (L p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.L_pos p).ne'
      simp only [α_c, mul_pow, Complex.I_sq, div_pow]
      push_cast
      have h2 := congrArg (· * (((2 * (Real.pi : ℂ)) / (L p.1 : ℂ)) ^ 2)) hcoeff1.symm
      field_simp [hh_ne0 w hw, hLp_C, pi_ne_zero_C] at h2 ⊢
      linear_combination -h2
    have hld_cont : ContinuousOn (fun w ↦ deriv h w / h w) C :=
      ((hh_diff.contDiffOn hC_open).continuousOn_deriv_of_isOpen hC_open le_rfl).div
        hh_diff.continuousOn hh_ne0
    have hld_dich : ∀ w ∈ C, deriv h w / h w = α_c ∨ deriv h w / h w = -α_c := fun w hw ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp (hlogderiv_sq w hw)
    have hconst_ld : (∀ w ∈ C, deriv h w / h w = α_c) ∨ (∀ w ∈ C, deriv h w / h w = -α_c) := by
      let S₁ : Set ℂ := C ∩ (fun w ↦ deriv h w / h w) ⁻¹' {-α_c}ᶜ
      let S₂ : Set ℂ := C ∩ (fun w ↦ deriv h w / h w) ⁻¹' {α_c}ᶜ
      have hS₁ : IsOpen S₁ := hld_cont.isOpen_inter_preimage hC_open isClosed_singleton.isOpen_compl
      have hS₂ : IsOpen S₂ := hld_cont.isOpen_inter_preimage hC_open isClosed_singleton.isOpen_compl
      have hne_neg : α_c ≠ -α_c := fun heq ↦
        mul_ne_zero two_ne_zero hα_ne (by linear_combination heq)
      have hsub : C ⊆ S₁ ∪ S₂ := fun w hw ↦ by
        rcases hld_dich w hw with h1 | h2
        · exact Or.inl ⟨hw, by
            rw [mem_preimage, mem_compl_iff, mem_singleton_iff, h1]
            exact hne_neg⟩
        · exact Or.inr ⟨hw, by
            rw [mem_preimage, mem_compl_iff, mem_singleton_iff, h2]
            exact hne_neg.symm⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]
        intro w ⟨hwC, hne1⟩ ⟨_, hne2⟩
        rcases hld_dich w hwC with h1 | h2
        · exact hne2 h1
        · exact hne1 h2
      rcases hld_dich w₀ (mem_connectedComponentIn hw₀) with h0 | h0
      · left; intro w hw
        have hsub1 : C ⊆ S₁ := hC_conn.subset_left_of_subset_union hS₁ hS₂ hdisj hsub
          ⟨w₀, mem_connectedComponentIn hw₀, mem_connectedComponentIn hw₀, by
            rw [mem_preimage, mem_compl_iff, mem_singleton_iff, h0]; exact hne_neg⟩
        exact (hld_dich w hw).resolve_right (hsub1 hw).2
      · right; intro w hw
        have hsub2 : C ⊆ S₂ := hC_conn.subset_right_of_subset_union hS₁ hS₂ hdisj hsub
          ⟨w₀, mem_connectedComponentIn hw₀, mem_connectedComponentIn hw₀, by
            rw [mem_preimage, mem_compl_iff, mem_singleton_iff, h0]; exact hne_neg.symm⟩
        exact (hld_dich w hw).resolve_left (hsub2 hw).2
    have hintegrate : ∀ (s : ℝ), (∀ w ∈ C, deriv h w = (s : ℂ) * α_c * h w) →
        ∃ a₀ : ℂ, a₀ ≠ 0 ∧ ∀ w ∈ C,
          h w = a₀ * Complex.exp (Complex.I * ((s * (2 * Real.pi / L p.1) : ℝ) : ℂ) * w) := by
      intro s hode
      let g : ℂ → ℂ := fun w ↦ h w * Complex.exp (-((s : ℂ) * α_c * w))
      have hg_diff : DifferentiableOn ℂ g C :=
        hh_diff.mul ((differentiable_id.const_mul _).neg.cexp.differentiableOn)
      have hg_d0 : C.EqOn (deriv g) 0 := fun w hw ↦ by
        have hdh : HasDerivAt h (deriv h w) w :=
          (hh_diff.differentiableAt (hC_open.mem_nhds hw)).hasDerivAt
        have hde : HasDerivAt (fun u ↦ Complex.exp (-((s : ℂ) * α_c * u)))
            (Complex.exp (-((s : ℂ) * α_c * w)) * -((s : ℂ) * α_c)) w := by
          have := ((hasDerivAt_id w).const_mul ((s : ℂ) * α_c)).neg.cexp
          simpa [mul_one] using this
        have hdg : HasDerivAt g
            (deriv h w * Complex.exp (-((s : ℂ) * α_c * w)) +
              h w * (Complex.exp (-((s : ℂ) * α_c * w)) * -((s : ℂ) * α_c))) w := hdh.mul hde
        change deriv g w = 0
        rw [hdg.deriv, hode w hw]; ring
      obtain ⟨a₀, ha₀⟩ := hC_open.exists_is_const_of_deriv_eq_zero hC_conn hg_diff hg_d0
      refine ⟨a₀, ?_, fun w hw ↦ ?_⟩
      · have := ha₀ w₀ (mem_connectedComponentIn hw₀)
        rw [← this]
        exact mul_ne_zero (hh_ne0 w₀ (mem_connectedComponentIn hw₀)) (Complex.exp_ne_zero _)
      · have h1 := ha₀ w hw
        have harg : Complex.I * ((s * (2 * Real.pi / L p.1) : ℝ) : ℂ) * w =
            (s : ℂ) * α_c * w := by simp only [α_c]; push_cast; ring
        rw [harg, ← h1]
        simp only [g, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rcases hconst_ld with hpos | hneg
    · obtain ⟨a₀, ha₀, hform⟩ := hintegrate 1 fun w hw ↦ by
        have := hpos w hw
        rw [div_eq_iff (hh_ne0 w hw)] at this; simpa using this
      exact ⟨1, a₀, Or.inl rfl, ha₀, hform⟩
    · obtain ⟨a₀, ha₀, hform⟩ := hintegrate (-1) fun w hw ↦ by
        have := hneg w hw
        rw [div_eq_iff (hh_ne0 w hw)] at this; simpa [neg_mul] using this
      exact ⟨-1, a₀, Or.inr rfl, ha₀, hform⟩
  -- Step 2: A component `C` absorbs every preconnected slice `S ⊆ H` on which `s * Im w + c > 0`.
  have hslice_absorb : ∀ (p : P) (w₀ : ℂ) (hw₀ : w₀ ∈ H ∩ f ⁻¹' D.U p) (s c : ℝ),
      (∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀, D.height (f w) = s * w.im + c) →
      ∀ (S : Set ℂ), S ⊆ H → IsPreconnected S → w₀ ∈ S →
        (∀ w ∈ S, 0 < s * w.im + c) → S ⊆ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀ := by
    intro p w₀ hw₀ s c hht S hSH hS_conn hw₀S hpos
    let U₀ : Set ℂ := H ∩ f ⁻¹' D.U p
    let C : Set ℂ := connectedComponentIn U₀ w₀
    have hU₀_open : IsOpen U₀ := hf_contH.isOpen_inter_preimage hH_open (D.isOpen_U p)
    have hC_open : IsOpen C := hU₀_open.connectedComponentIn
    have hcl_sub : S ∩ closure C ⊆ C := by
      intro w ⟨hwS, hwcl⟩
      have hwH : w ∈ H := hSH hwS
      have hne : (𝓝[C] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hwcl
      have hht_w : D.height (f w) = s * w.im + c := by
        have hcont1 : ContinuousAt (fun z ↦ D.height (f z)) w :=
          (D.continuousOn_height.continuousAt
            (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (hf_notP w hwH.1 hwH.2))).comp
              (hf_contH.continuousAt (hH_open.mem_nhds hwH))
        have hcont2 : ContinuousAt (fun z : ℂ ↦ s * z.im + c) w := by fun_prop
        have ht1 : Filter.Tendsto (fun z ↦ D.height (f z)) (𝓝[C] w) (𝓝 (D.height (f w))) :=
          hcont1.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Filter.Tendsto (fun z ↦ s * z.im + c) (𝓝[C] w) (𝓝 (s * w.im + c)) :=
          hcont2.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (fun z ↦ D.height (f z)) =ᶠ[𝓝[C] w] fun z ↦ s * z.im + c :=
          Filter.eventually_of_mem self_mem_nhdsWithin hht
        exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
      have hpos_w : 0 < D.height (f w) := hht_w ▸ hpos w hwS
      have hnot_crit : f w ∉ D.critGraph := fun hcr ↦
        hpos_w.ne' ((D.height_eq_zero_iff (hf_notP w hwH.1 hwH.2)).mpr hcr)
      have hmem_union : f w ∈ ⋃ q : P, D.U q := by
        by_contra hnot; exact hnot_crit hnot
      obtain ⟨q, hfq⟩ := mem_iUnion.mp hmem_union
      have hnbhd_q : f ⁻¹' D.U q ∈ 𝓝 w :=
        (hf_contH.continuousAt (hH_open.mem_nhds hwH)).preimage_mem_nhds
          ((D.isOpen_U q).mem_nhds hfq)
      obtain ⟨z, hz_q, hz_C⟩ := (mem_closure_iff_nhds.mp hwcl) _ hnbhd_q
      have hqp : q = p := by
        by_contra hne_qp
        exact Set.disjoint_left.mp (D.pairwise_disjoint hne_qp) hz_q
          (connectedComponentIn_subset U₀ w₀ hz_C).2
      have hwU₀ : w ∈ U₀ := ⟨hwH, hqp ▸ hfq⟩
      have hnbhd_w : connectedComponentIn U₀ w ∈ 𝓝 w :=
        hU₀_open.connectedComponentIn.mem_nhds (mem_connectedComponentIn hwU₀)
      obtain ⟨z', hz'_w, hz'_C⟩ := (mem_closure_iff_nhds.mp hwcl) _ hnbhd_w
      have hcomp_eq : connectedComponentIn U₀ w = C :=
        (connectedComponentIn_eq hz'_w).trans (connectedComponentIn_eq hz'_C).symm
      exact hcomp_eq ▸ mem_connectedComponentIn hwU₀
    have hsub_union : S ⊆ C ∪ (closure C)ᶜ := fun w hwS ↦ by
      by_cases hwcl : w ∈ closure C
      · exact Or.inl (hcl_sub ⟨hwS, hwcl⟩)
      · exact Or.inr hwcl
    have hdisj : Disjoint C (closure C)ᶜ := disjoint_compl_right.mono_left subset_closure
    exact hS_conn.subset_left_of_subset_union hC_open isClosed_closure.isOpen_compl hdisj
      hsub_union ⟨w₀, hw₀S, mem_connectedComponentIn hw₀⟩
  -- Step 3: `f` is locally open on `H`, so every nonempty open `W ⊆ H` meets some `f⁻¹'(D.U p)`.
  have hmeet : ∀ W : Set ℂ, W ⊆ H → IsOpen W → W.Nonempty →
      ∃ (p : P) (w : ℂ), w ∈ W ∧ f w ∈ D.U p := by
    intro W hWH hW_open ⟨w₁, hw₁⟩
    let d := chartAt ℂ (f w₁)
    have hfw₁_src : f w₁ ∈ d.source := mem_chart_source ℂ (f w₁)
    let W' : Set ℂ := W ∩ f ⁻¹' d.source
    have hW'_open : IsOpen W' := (hf_contH.mono hWH).isOpen_inter_preimage hW_open d.open_source
    have hw₁' : w₁ ∈ W' := ⟨hw₁, hfw₁_src⟩
    let g : ℂ → ℂ := d ∘ f
    have hg_diff : DifferentiableOn ℂ g W' := fun w hw ↦ by
      have h1 := hf_mdiff.mdifferentiableAt (hH_open.mem_nhds (hWH hw.1))
      have h2 := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (f w₁)) hw.2
      exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w h1)).differentiableWithinAt
    have hg_an : AnalyticAt ℂ g w₁ := (hg_diff.analyticOnNhd hW'_open) w₁ hw₁'
    have hdg_ne : deriv g w₁ ≠ 0 := by
      have hpb := q.coeff_pullback (φ := f) (e := OpenPartialHomeomorph.refl ℂ) (d := d)
        (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) w₁)
        (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (f w₁))
        (mem_univ w₁) hfw₁_src (hf_mdiff.mdifferentiableAt (hH_open.mem_nhds (hWH hw₁)))
      have hcomp : ((d ∘ f) ∘ (OpenPartialHomeomorph.refl ℂ).symm) = g := by ext z; rfl
      rw [hcomp, OpenPartialHomeomorph.refl_apply, id_eq,
        hf_pull w₁ (hWH hw₁).1 (hWH hw₁).2] at hpb
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hpb
      exact one_ne_zero hpb
    obtain ⟨r₄, hr₄, hlinv⟩ := Metric.mem_nhds_iff.mp
      (hg_an.hasStrictDerivAt.eventually_left_inverse hdg_ne)
    obtain ⟨r₅, hr₅, hball₅⟩ := Metric.isOpen_iff.mp hW'_open w₁ hw₁'
    let r : ℝ := min r₄ r₅
    have hr : 0 < r := lt_min hr₄ hr₅
    have hball_W' : ball w₁ r ⊆ W' := (ball_subset_ball (min_le_right _ _)).trans hball₅
    have hg_inj : InjOn g (ball w₁ r) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h1 := hlinv (ball_subset_ball (min_le_left _ _) hz₁)
      have h2 := hlinv (ball_subset_ball (min_le_left _ _) hz₂)
      rw [← h1, ← h2, heq]
    have hUg_open : IsOpen (g '' ball w₁ r) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (hg_diff.mono hball_W') hg_inj
    have hUg_tgt : g '' ball w₁ r ⊆ d.target := by
      rintro _ ⟨z, hz, rfl⟩
      exact d.map_source (hball_W' hz).2
    let V : Set (OnePoint ℂ) := d.symm '' (g '' ball w₁ r)
    have hV_open : IsOpen V :=
      d.symm.isOpen_image_of_subset_source hUg_open (by rwa [OpenPartialHomeomorph.symm_source])
    have hV_ne : V.Nonempty := ⟨f w₁, g w₁, ⟨w₁, mem_ball_self hr, rfl⟩, d.left_inv hfw₁_src⟩
    obtain ⟨x, hxV, hxU⟩ := dense_iff_inter_open.mp D.dense_iUnion V hV_open hV_ne
    obtain ⟨p, hxp⟩ := mem_iUnion.mp hxU
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hxV
    have hfz : d.symm (g z) = f z := d.left_inv (hball_W' hz).2
    exact ⟨p, z, (hball_W' hz).1, hfz ▸ hxp⟩
  -- Step 4: Height formula on each component and limit `height (f (i t)) → 0` as `t → 0⁺`.
  have hcomp_height : ∀ (p : P) (w₀ : ℂ) (hw₀ : w₀ ∈ H ∩ f ⁻¹' D.U p)
      (s : ℝ) (a₀ : ℂ), a₀ ≠ 0 →
      (∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀,
        D.ψ p (f w) =
          a₀ * Complex.exp (Complex.I * ((s * (2 * Real.pi / L p.1) : ℝ) : ℂ) * w)) →
      ∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀,
        D.height (f w) = s * w.im + (-(L p.1 / (2 * Real.pi)) * Real.log ‖a₀‖) := by
    intro p w₀ hw₀ s a₀ ha₀ hform w hw
    have hwU : f w ∈ D.U p := (connectedComponentIn_subset _ _ hw).2
    have hre : (Complex.I * ((s * (2 * Real.pi / L p.1) : ℝ) : ℂ) * w).re =
        -(s * (2 * Real.pi / L p.1)) * w.im := by
      simp [Complex.mul_re, Complex.mul_im]
    have hnorm : ‖D.ψ p (f w)‖ = ‖a₀‖ * Real.exp (-(s * (2 * Real.pi / L p.1)) * w.im) := by
      rw [hform w hw, norm_mul, Complex.norm_exp, hre]
    rw [D.height_of_mem_U hwU, hnorm,
      Real.log_mul (norm_ne_zero_iff.mpr ha₀) (Real.exp_ne_zero _), Real.log_exp]
    have hLp : L p.1 ≠ 0 := (D.L_pos p).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hLp, hpi]
    ring
  have hht_tendsto0 : Filter.Tendsto (fun t : ℝ ↦ D.height (f (Complex.I * (t : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpath_t : Filter.Tendsto (fun t : ℝ ↦ Complex.I * (t : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝[H ∪ {0}] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) 0 :=
          (continuous_const.mul Complex.continuous_ofReal).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
        left
        refine ⟨?_, by simp [ht.1]⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2
    have hht_c : ContinuousAt D.height (f 0) :=
      D.continuousOn_height.continuousAt
        (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (D.notMem_P_of_mem_critGraph hf0_crit))
    have h0 : D.height (f 0) = 0 :=
      (D.height_eq_zero_iff (D.notMem_P_of_mem_critGraph hf0_crit)).mpr hf0_crit
    have hlim := hht_c.tendsto.comp (hf_cont0.tendsto.comp hpath_t)
    rwa [h0] at hlim
  -- Step 5: Eliminate `s = -1` and `c > 0` for every component.
  have hslope_le : ∀ (p : P) (w₀ : ℂ) (hw₀ : w₀ ∈ H ∩ f ⁻¹' D.U p),
      ∃ a₀ : ℂ, a₀ ≠ 0 ∧ -(L p.1 / (2 * Real.pi)) * Real.log ‖a₀‖ ≤ 0 ∧
        (∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀,
          D.ψ p (f w) = a₀ * Complex.exp (Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w)) ∧
        (∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀,
          D.height (f w) = w.im + (-(L p.1 / (2 * Real.pi)) * Real.log ‖a₀‖)) := by
    intro p w₀ hw₀
    obtain ⟨s, a₀, hs, ha₀, hform⟩ := hcomp_form p w₀ hw₀
    let c : ℝ := -(L p.1 / (2 * Real.pi)) * Real.log ‖a₀‖
    have hht : ∀ w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀,
        D.height (f w) = s * w.im + c := hcomp_height p w₀ hw₀ s a₀ ha₀ hform
    have hht_w₀ : 0 < s * w₀.im + c := by
      rw [← hht w₀ (mem_connectedComponentIn hw₀)]
      exact D.height_pos_of_mem_U hw₀.2 (hf_notP w₀ hw₀.1.1 hw₀.1.2)
    have hs1 : s = 1 := by
      rcases hs with rfl | rfl
      · rfl
      · exfalso
        have hc_pos : 0 < c := by linarith [hw₀.1.2]
        let S : Set ℂ := {w : ℂ | w ∈ H ∧ w.im < c}
        have hS_conv : Convex ℝ S :=
          ((convex_ball (0 : ℂ) ρ).inter (convex_im_gt 0)).inter (convex_im_lt c)
        have hS_sub : S ⊆ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀ :=
          hslice_absorb p w₀ hw₀ (-1) c hht S (fun w hw ↦ hw.1) hS_conv.isPreconnected
            ⟨hw₀.1, by linarith⟩ (fun w hw ↦ by linarith [hw.2])
        have hev : (fun t : ℝ ↦ D.height (f (Complex.I * (t : ℂ)))) =ᶠ[𝓝[>] (0 : ℝ)]
            fun t : ℝ ↦ -t + c := by
          filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hc_pos)] with t ht
          have hmemS : Complex.I * (t : ℂ) ∈ S := by
            refine ⟨⟨?_, by simp [ht.1]⟩, by simp [ht.2.trans_le (min_le_right _ _)]⟩
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg ht.1.le]
            exact ht.2.trans_le (min_le_left _ _)
          simpa using hht _ (hS_sub hmemS)
        have hc_t : Filter.Tendsto (fun t : ℝ ↦ -t + c) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
          have hc : ContinuousAt (fun t : ℝ ↦ -t + c) 0 :=
            (continuous_neg.add continuous_const).continuousAt
          have ht : Filter.Tendsto (fun t : ℝ ↦ -t + c) (𝓝[>] (0 : ℝ)) (𝓝 (-(0 : ℝ) + c)) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          rwa [neg_zero, zero_add] at ht
        have hlim_c : Filter.Tendsto (fun t : ℝ ↦ D.height (f (Complex.I * (t : ℂ))))
            (𝓝[>] (0 : ℝ)) (𝓝 c) := hc_t.congr' hev.symm
        have h0c : (0 : ℝ) = c := tendsto_nhds_unique hht_tendsto0 hlim_c
        linarith
    subst hs1
    have hc_le : c ≤ 0 := by
      by_contra hc_gt
      push Not at hc_gt
      have hH_conv : Convex ℝ H := (convex_ball (0 : ℂ) ρ).inter (convex_im_gt 0)
      have hH_sub : H ⊆ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀ :=
        hslice_absorb p w₀ hw₀ 1 c hht H Subset.rfl hH_conv.isPreconnected
          hw₀.1 (fun w hw ↦ by linarith [hw.2])
      have hev : (fun t : ℝ ↦ D.height (f (Complex.I * (t : ℂ)))) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t : ℝ ↦ t + c := by
        filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
        have hmemH : Complex.I * (t : ℂ) ∈ H := by
          refine ⟨?_, by simp [ht.1]⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le]
          exact ht.2
        simpa using hht _ (hH_sub hmemH)
      have hc_t : Filter.Tendsto (fun t : ℝ ↦ t + c) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
        have hc : ContinuousAt (fun t : ℝ ↦ t + c) 0 :=
          (continuous_id.add continuous_const).continuousAt
        have ht : Filter.Tendsto (fun t : ℝ ↦ t + c) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) + c)) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rwa [zero_add] at ht
      have hlim_c : Filter.Tendsto (fun t : ℝ ↦ D.height (f (Complex.I * (t : ℂ))))
          (𝓝[>] (0 : ℝ)) (𝓝 c) := hc_t.congr' hev.symm
      have h0c : (0 : ℝ) = c := tendsto_nhds_unique hht_tendsto0 hlim_c
      linarith
    refine ⟨a₀, ha₀, hc_le, ?_, ?_⟩
    · intro w hw; simpa using hform w hw
    · intro w hw
      have h1 := hht w hw
      rwa [one_mul] at h1
  -- Step 6: Eliminate `c < 0` via overlapping upper slices and conclude `H ⊆ C`.
  have hH_ne : H.Nonempty := ⟨Complex.I * ((ρ / 2 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith, by
      simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      positivity⟩
  obtain ⟨p, w₀, hw₀H, hfw₀U⟩ := hmeet H Subset.rfl hH_open hH_ne
  have hw₀ : w₀ ∈ H ∩ f ⁻¹' D.U p := ⟨hw₀H, hfw₀U⟩
  obtain ⟨a₀, ha₀, hc_le, hform, hht⟩ := hslope_le p w₀ hw₀
  let c : ℝ := -(L p.1 / (2 * Real.pi)) * Real.log ‖a₀‖
  have hc0 : c = 0 := by
    by_contra hc_ne
    have hc_neg : c < 0 := lt_of_le_of_ne hc_le hc_ne
    have hht_w₀ : 0 < w₀.im + c := by
      rw [← hht w₀ (mem_connectedComponentIn hw₀)]
      exact D.height_pos_of_mem_U hfw₀U (hf_notP w₀ hw₀H.1 hw₀H.2)
    let W : Set ℂ := {w : ℂ | w ∈ H ∧ w.im < -c}
    have hW_open : IsOpen W := hH_open.inter (isOpen_lt Complex.continuous_im continuous_const)
    have hW_ne : W.Nonempty := ⟨Complex.I * ((min ρ (-c) / 2 : ℝ) : ℂ), by
      have hmin_pos : 0 < min ρ (-c) := lt_min hρ (neg_pos.mpr hc_neg)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact (half_lt_self hmin_pos).trans_le (min_le_left _ _)
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add]
        exact half_pos hmin_pos
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add]
        exact (half_lt_self hmin_pos).trans_le (min_le_right _ _)⟩
    obtain ⟨p₁, w₁, hw₁W, hfw₁U⟩ := hmeet W (fun w hw ↦ hw.1) hW_open hW_ne
    have hw₁ : w₁ ∈ H ∩ f ⁻¹' D.U p₁ := ⟨hw₁W.1, hfw₁U⟩
    obtain ⟨a₁, ha₁, hc₁_le, _, hht₁⟩ := hslope_le p₁ w₁ hw₁
    let c₁ : ℝ := -(L p₁.1 / (2 * Real.pi)) * Real.log ‖a₁‖
    have hht_w₁ : 0 < w₁.im + c₁ := by
      rw [← hht₁ w₁ (mem_connectedComponentIn hw₁)]
      exact D.height_pos_of_mem_U hfw₁U (hf_notP w₁ hw₁W.1.1 hw₁W.1.2)
    let S₁ : Set ℂ := {w : ℂ | w ∈ H ∧ -c₁ < w.im}
    have hS₁_conv : Convex ℝ S₁ :=
      ((convex_ball (0 : ℂ) ρ).inter (convex_im_gt 0)).inter (convex_im_gt (-c₁))
    have hS₁_sub : S₁ ⊆ connectedComponentIn (H ∩ f ⁻¹' D.U p₁) w₁ :=
      hslice_absorb p₁ w₁ hw₁ 1 c₁ (fun w hw ↦ by rw [one_mul]; exact hht₁ w hw) S₁
        (fun w hw ↦ hw.1) hS₁_conv.isPreconnected ⟨hw₁W.1, by linarith⟩
        (fun w hw ↦ by linarith [hw.2])
    have hw₀_S₁ : w₀ ∈ S₁ := ⟨hw₀H, by linarith [hw₁W.2]⟩
    have hht_eq1 : D.height (f w₀) = w₀.im + c₁ := hht₁ w₀ (hS₁_sub hw₀_S₁)
    have hht_eq0 : D.height (f w₀) = w₀.im + c := hht w₀ (mem_connectedComponentIn hw₀)
    linarith [hw₁W.2]
  have hH_conv : Convex ℝ H := (convex_ball (0 : ℂ) ρ).inter (convex_im_gt 0)
  have hH_sub : H ⊆ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀ :=
    hslice_absorb p w₀ hw₀ 1 c (fun w hw ↦ by rw [one_mul]; exact hht w hw) H
      Subset.rfl hH_conv.isPreconnected hw₀H (fun w hw ↦ by rw [hc0]; linarith [hw.2])
  have hlog_a₀ : Real.log ‖a₀‖ = 0 := by
    have hne : -(L p.1 / (2 * Real.pi)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (D.L_pos p).ne' (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    exact (mul_eq_zero.mp hc0).resolve_left hne
  have hnorm_a₀ : ‖a₀‖ = 1 := by
    have hpos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
    rw [← Real.exp_log hpos, hlog_a₀, Real.exp_zero]
  refine ⟨p, Complex.arg a₀, fun w hw_ball hw_im ↦ ?_⟩
  have hwC : w ∈ connectedComponentIn (H ∩ f ⁻¹' D.U p) w₀ := hH_sub ⟨hw_ball, hw_im⟩
  refine ⟨(connectedComponentIn_subset _ _ hwC).2, ?_⟩
  rw [hform w hwC]
  have ha₀_exp : a₀ = Complex.exp (Complex.I * (Complex.arg a₀ : ℂ)) := by
    have := Complex.norm_mul_exp_arg_mul_I a₀
    rw [hnorm_a₀, Complex.ofReal_one, one_mul, mul_comm (Complex.arg a₀ : ℂ)] at this
    exact this.symm
  conv_lhs => rw [ha₀_exp]
  rw [← Complex.exp_add]

/-! ### 3. Critical Charts and Measure Zero of the Critical Graph -/

/-- A canonical local coordinate chart around a point `x₀ ∈ D.critGraph` of vanishing order `k`,
together with the `k + 2` sector identifications into ring domains `D.U (pole j)`. -/
structure CriticalChart {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) (x₀ : OnePoint ℂ) where
  /-- Vanishing order of `q` at `x₀`. -/
  k : ℕ
  /-- Canonical coordinate radius `R > 0`. -/
  R : ℝ
  /-- Positivity of `R`. -/
  hR : 0 < R
  /-- Half-disc radius `ρ = (2 / (k + 2)) * R ^ ((k + 2) / 2)`. -/
  ρ : ℝ
  /-- Exact formula for `ρ`. -/
  hρ : ρ = (2 / ((k + 2 : ℕ) : ℝ)) * R ^ (((k + 2 : ℕ) : ℝ) / 2)
  /-- Holomorphic coordinate parametrization `γ : ball 0 R → V`. -/
  γ : ℂ → OnePoint ℂ
  /-- Inverse holomorphic coordinate `ζInv : V → ball 0 R`. -/
  ζInv : OnePoint ℂ → ℂ
  /-- Open neighborhood `V` of `x₀` disjoint from `P`. -/
  V : Set (OnePoint ℂ)
  /-- `V` is open. -/
  isOpen_V : IsOpen V
  /-- `x₀ ∈ V`. -/
  mem_V : x₀ ∈ V
  /-- `V` is disjoint from the pole set `P`. -/
  V_disj_P : ∀ x ∈ V, x ∉ P
  /-- `γ 0 = x₀`. -/
  γ_zero : γ 0 = x₀
  /-- `γ` maps `ball 0 R` into `V`. -/
  mapsTo_γ : MapsTo γ (ball (0 : ℂ) R) V
  /-- `ζInv` maps `V` into `ball 0 R`. -/
  mapsTo_inv : MapsTo ζInv V (ball (0 : ℂ) R)
  /-- `ζInv` is a left inverse of `γ` on `ball 0 R`. -/
  leftInvOn : LeftInvOn ζInv γ (ball (0 : ℂ) R)
  /-- `γ` is a left inverse of `ζInv` on `V`. -/
  rightInvOn : RightInvOn ζInv γ V
  /-- `γ` is holomorphic on `ball 0 R`. -/
  mdiff_γ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ (ball (0 : ℂ) R)
  /-- `ζInv` is holomorphic on `V`. -/
  mdiff_inv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζInv V
  /-- `q` pulls back along `γ` to `ζ ^ k dζ^{\otimes 2}`. -/
  coeff_pullback_γ : ∀ ζ ∈ ball (0 : ℂ) R,
    (q.pullback γ).coeff (OpenPartialHomeomorph.refl ℂ) ζ = ζ ^ k
  /-- The pole whose ring domain contains sector `j`. -/
  pole : Fin (k + 2) → P
  /-- Boundary angle of sector `j` at `x₀`. -/
  angle : Fin (k + 2) → ℝ
  /-- Sector identification into `D.U (pole j)`. -/
  sector_formula : ∀ (j : Fin (k + 2)) (w : ℂ), w ∈ ball (0 : ℂ) ρ → 0 < w.im →
    γ (sectorMap k j w) ∈ D.U (pole j) ∧
    D.ψ (pole j) (γ (sectorMap k j w)) =
      Complex.exp (Complex.I * (angle j : ℂ) +
        Complex.I * ((2 * Real.pi / L (pole j).1 : ℝ) : ℂ) * w)

namespace CriticalChart

/-- The `j`-th canonical ray `t ↦ t * exp(2π i j / (k + 2))` in a `CriticalChart`. -/
def ray {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L} {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) (t : ℝ) : ℂ :=
  (t : ℂ) * Complex.exp
    (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) : ℂ))

/-- Definitional formula for `CriticalChart.ray`. -/
theorem ray_def {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L} {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) (t : ℝ) :
    C.ray j t = (t : ℂ) * Complex.exp
      (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) : ℂ)) := rfl

/-- Value of `CriticalChart.ray` at `0`. -/
@[simp] theorem ray_zero {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L} {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) (j : Fin (C.k + 2)) : C.ray j 0 = 0 := by
  simp [ray]

/-- Positivity of `C.ρ`. -/
theorem hρ_pos {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L} {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) : 0 < C.ρ := by
  rw [C.hρ]
  have := C.hR
  positivity

/-- A point `C.γ ζ` (`ζ ∈ ball 0 C.R`) lies in `D.critGraph` iff `ζ` lies on one of the `k + 2`
canonical rays. -/
theorem mem_critGraph_iff {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L} {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) (hx₀ : x₀ ∈ D.critGraph)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) C.R) :
    C.γ ζ ∈ D.critGraph ↔ ∃ (j : Fin (C.k + 2)) (t : ℝ), 0 ≤ t ∧ t < C.R ∧ ζ = C.ray j t := by
  constructor
  · intro hcrit
    rcases mem_ball_eq_ray_or_sectorMap C.hR C.hρ hζ with hray | ⟨j, w, hw_ball, hw_im, rfl⟩
    · exact hray
    · exfalso
      exact hcrit (mem_iUnion.mpr ⟨C.pole j, (C.sector_formula j w hw_ball hw_im).1⟩)
  · rintro ⟨j, t, ht0, htR, rfl⟩
    by_cases ht : t = 0
    · subst ht; rw [ray_zero, C.γ_zero]; exact hx₀
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      let x : ℝ := (2 / ((C.k + 2 : ℕ) : ℝ)) * t ^ (((C.k + 2 : ℕ) : ℝ) / 2)
      have hx_pos : 0 < x := by positivity
      have hx_lt : x < C.ρ := by
        rw [C.hρ]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht0 htR (by positivity)) (by positivity)
      have hsec_x : sectorMap C.k j (x : ℂ) = C.ray j t := by
        rw [sectorMap_ofReal_pos C.k j hx_pos]
        simp only [ray, x]
        congr 1
        have hn_pos : (0 : ℝ) < ((C.k + 2 : ℕ) : ℝ) := by positivity
        have hmul : (((C.k + 2 : ℕ) : ℝ) / 2) *
            ((2 / ((C.k + 2 : ℕ) : ℝ)) * t ^ (((C.k + 2 : ℕ) : ℝ) / 2)) =
            t ^ (((C.k + 2 : ℕ) : ℝ) / 2) := by field_simp [hn_pos.ne']
        rw [hmul, ← Real.rpow_mul ht0]
        have hexp : (((C.k + 2 : ℕ) : ℝ) / 2) * (2 / ((C.k + 2 : ℕ) : ℝ)) = 1 := by
          field_simp [hn_pos.ne']
        rw [hexp, Real.rpow_one]
      have hδ : 0 < C.ρ - x := sub_pos.mpr hx_lt
      have hlim_val : Filter.Tendsto
          (fun y : ℝ ↦ D.height (C.γ (sectorMap C.k j ((x : ℂ) + Complex.I * (y : ℂ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 (D.height (C.γ (C.ray j t)))) := by
        have hpath : Filter.Tendsto (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝[{w : ℂ | 0 ≤ w.im}] (x : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : ContinuousAt (fun y : ℝ ↦ (x : ℂ) + Complex.I * (y : ℂ)) 0 :=
              (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with y hy
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
            exact le_of_lt hy
        have hsec_t := ((continuousOn_sectorMap C.k j (x : ℂ) (by simp)).tendsto.comp hpath)
        rw [hsec_x] at hsec_t
        have hγ_c : ContinuousAt C.γ (C.ray j t) :=
          (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds hζ)).continuousAt
        have hht_c : ContinuousAt D.height (C.γ (C.ray j t)) :=
          D.continuousOn_height.continuousAt
            (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (C.V_disj_P _ (C.mapsTo_γ hζ)))
        exact hht_c.tendsto.comp (hγ_c.tendsto.comp hsec_t)
      have hev_id : (fun y : ℝ ↦ D.height (C.γ (sectorMap C.k j ((x : ℂ) + Complex.I * (y : ℂ)))))
          =ᶠ[𝓝[>] (0 : ℝ)] fun y : ℝ ↦ y := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
        let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
        have hw_ball : w ∈ ball (0 : ℂ) C.ρ := by
          rw [mem_ball_zero_iff]
          calc ‖w‖ ≤ ‖(x : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ := norm_add_le _ _
            _ = x + y := by
              rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le, norm_mul, Complex.norm_I,
                one_mul, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
            _ < C.ρ := by linarith [hy.2]
        have hw_im : 0 < w.im := by simp [w, hy.1]
        obtain ⟨hU, hψ⟩ := C.sector_formula j w hw_ball hw_im
        rw [D.height_of_mem_U hU, hψ, Complex.norm_exp, Real.log_exp]
        have hre : (Complex.I * (C.angle j : ℂ) +
            Complex.I * ((2 * Real.pi / L (C.pole j).1 : ℝ) : ℂ) * w).re =
            -(2 * Real.pi / L (C.pole j).1) * y := by
          simp [w, Complex.mul_re, Complex.mul_im]
        rw [hre]
        have hLp : L (C.pole j).1 ≠ 0 := (D.L_pos (C.pole j)).ne'
        field_simp [hLp, Real.pi_ne_zero]
      have hlim0 : Filter.Tendsto
          (fun y : ℝ ↦ D.height (C.γ (sectorMap C.k j ((x : ℂ) + Complex.I * (y : ℂ)))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_id.symm
      have hht0 : D.height (C.γ (C.ray j t)) = 0 := tendsto_nhds_unique hlim_val hlim0
      exact (D.height_eq_zero_iff (C.V_disj_P _ (C.mapsTo_γ hζ))).mp hht0

/-- A point `C.γ ζ` (`ζ ∈ ball 0 C.R`) belongs to `D.zeroSet` iff `0 < C.k` and `ζ = 0`. -/
theorem mem_zeroSet_iff {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
    {L : OnePoint ℂ → ℝ} {D : StrebelAtlas q P L} {x₀ : OnePoint ℂ}
    (C : CriticalChart D x₀) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) C.R) :
    C.γ ζ ∈ D.zeroSet ↔ 0 < C.k ∧ ζ = 0 := by
  let x : OnePoint ℂ := C.γ ζ
  have hxV : x ∈ C.V := C.mapsTo_γ hζ
  have hxP : x ∉ P := C.V_disj_P x hxV
  let d := chartAt ℂ x
  have hxd : x ∈ d.source := mem_chart_source ℂ x
  let U_ζ : Set ℂ := ball (0 : ℂ) C.R ∩ C.γ ⁻¹' d.source
  have hU_open : IsOpen U_ζ :=
    C.mdiff_γ.continuousOn.isOpen_inter_preimage isOpen_ball d.open_source
  have hζU : ζ ∈ U_ζ := ⟨hζ, hxd⟩
  let g : ℂ → ℂ := d ∘ C.γ
  let gInv : ℂ → ℂ := C.ζInv ∘ d.symm
  have hg_da : DifferentiableAt ℂ g ζ := by
    have h1 := C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds hζ)
    have h2 := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) hxd
    exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp ζ h1)
  have hgInv_da : DifferentiableAt ℂ gInv (g ζ) := by
    have h1 := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x) (d.map_source hxd)
    have hdg : d.symm (g ζ) = x := d.left_inv hxd
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.ζInv (d.symm (g ζ)) := by
      rw [hdg]; exact C.mdiff_inv.mdifferentiableAt (C.isOpen_V.mem_nhds hxV)
    exact mdifferentiableAt_iff_differentiableAt.mp (h2.comp (g ζ) h1)
  have hdg_ne : deriv g ζ ≠ 0 := by
    have hcomp_ev : (gInv ∘ g) =ᶠ[𝓝 ζ] id :=
      Filter.eventually_of_mem (hU_open.mem_nhds hζU) fun u hu ↦ by
        simp only [comp_apply, gInv, g, d.left_inv hu.2, C.leftInvOn hu.1, id_eq]
    have hmul : deriv gInv (g ζ) * deriv g ζ = 1 := by
      have h1 := (hgInv_da.hasDerivAt.comp ζ hg_da.hasDerivAt).deriv
      rw [hcomp_ev.deriv_eq, deriv_id] at h1
      exact h1.symm
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hpb := q.coeff_pullback (φ := C.γ) (e := OpenPartialHomeomorph.refl ℂ) (d := d)
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ζ)
    (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x) (mem_univ ζ) hxd
    (C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds hζ))
  have hcomp : ((d ∘ C.γ) ∘ (OpenPartialHomeomorph.refl ℂ).symm) = g := by ext u; rfl
  rw [hcomp, OpenPartialHomeomorph.refl_apply, id_eq, C.coeff_pullback_γ ζ hζ] at hpb
  obtain ⟨m, ha, hord_m, _, hzero_m⟩ := D.exists_analyticOrder_at hxP
  rw [hzero_m]
  have hcoeff0_iff : q.coeff d (d x) = 0 ↔ 0 < m := by
    rw [← ha.analyticOrderAt_ne_zero, hord_m]
    exact ⟨fun h ↦ Nat.pos_of_ne_zero (fun hm ↦ h (by simp [hm])),
      fun h hm ↦ h.ne' (by exact_mod_cast hm)⟩
  have hpow0_iff : ζ ^ C.k = 0 ↔ q.coeff d (d x) = 0 := by
    rw [hpb]
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hdg_ne),
      fun h ↦ by rw [h, zero_mul]⟩
  rw [← hcoeff0_iff, ← hpow0_iff]
  cases hk : C.k with
  | zero => simp
  | succ n => simp [pow_eq_zero_iff (Nat.succ_ne_zero n)]

end CriticalChart

/-- Every point `x₀ ∈ D.critGraph` admits a `CriticalChart`. -/
theorem StrebelAtlas.exists_criticalChart {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L)
    {x₀ : OnePoint ℂ} (hx₀ : x₀ ∈ D.critGraph) :
    Nonempty (CriticalChart D x₀) := by
  have hx₀P : x₀ ∉ P := D.notMem_P_of_mem_critGraph hx₀
  obtain ⟨k, ha, hord, _, _⟩ := D.exists_analyticOrder_at hx₀P
  let e := chartAt ℂ x₀
  have hx₀_src : x₀ ∈ e.source := mem_chart_source ℂ x₀
  obtain ⟨R₀, γ₀, γ₀Inv, V₀, hR₀, hV₀_open, hz₀V₀, hγ₀0, hmaps_γ₀, hmaps_inv₀,
    hlinv₀, hrinv₀, hdiff_γ₀, hdiff_inv₀, hpull₀⟩ := exists_holomorphic_canonical_coord ha hord
  -- Shrink `R₀` so `γ₀ '' ball 0 R ⊆ e.target` and `(e.symm ∘ γ₀) '' ball 0 R ⊆ Pᶜ`.
  have hγ₀_c0 : ContinuousAt γ₀ 0 :=
    (hdiff_γ₀.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR₀))).continuousAt
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    (hγ₀_c0.preimage_mem_nhds (e.open_target.mem_nhds (hγ₀0.symm ▸ e.map_source hx₀_src)))
  have heγ_c0 : ContinuousAt (e.symm ∘ γ₀) 0 :=
    (e.continuousAt_symm (hγ₀0.symm ▸ e.map_source hx₀_src)).comp hγ₀_c0
  have heγ0 : (e.symm ∘ γ₀) 0 = x₀ := by
    simp only [comp_apply, hγ₀0]; exact e.left_inv hx₀_src
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp
    (heγ_c0.preimage_mem_nhds (P.finite_toSet.isClosed.isOpen_compl.mem_nhds (heγ0.symm ▸ hx₀P)))
  let R : ℝ := min R₀ (min r₁ r₂)
  have hR : 0 < R := lt_min hR₀ (lt_min hr₁ hr₂)
  have hR_le0 : R ≤ R₀ := min_le_left _ _
  have hR_le1 : R ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hR_le2 : R ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hγ₀_tgt : ∀ ζ ∈ ball (0 : ℂ) R, γ₀ ζ ∈ e.target := fun ζ hζ ↦
    hball₁ (ball_subset_ball hR_le1 hζ)
  let γ : ℂ → OnePoint ℂ := e.symm ∘ γ₀
  let ζInv : OnePoint ℂ → ℂ := γ₀Inv ∘ e
  let V : Set (OnePoint ℂ) := γ '' ball (0 : ℂ) R
  have hγ₀_diffR : DifferentiableOn ℂ γ₀ (ball (0 : ℂ) R) :=
    hdiff_γ₀.mono (ball_subset_ball hR_le0)
  have hγ₀_injR : InjOn γ₀ (ball (0 : ℂ) R) :=
    hlinv₀.injOn.mono (ball_subset_ball hR_le0)
  have hU₀_open : IsOpen (γ₀ '' ball (0 : ℂ) R) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hγ₀_diffR hγ₀_injR
  have hV_open : IsOpen V := by
    have hVeq : V = e.symm '' (γ₀ '' ball (0 : ℂ) R) := by
      change (e.symm ∘ γ₀) '' ball (0 : ℂ) R = e.symm '' (γ₀ '' ball (0 : ℂ) R)
      rw [image_comp]
    rw [hVeq]
    refine e.symm.isOpen_image_of_subset_source hU₀_open ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    simpa [OpenPartialHomeomorph.symm_source] using hγ₀_tgt ζ hζ
  have hV_disj : ∀ x ∈ V, x ∉ P := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hball₂ (ball_subset_ball hR_le2 hζ)
  have hγ_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) γ (ball (0 : ℂ) R) := fun ζ hζ ↦ by
    have h1 := mdifferentiableAt_iff_differentiableAt.mpr
      (hγ₀_diffR.differentiableAt (isOpen_ball.mem_nhds hζ))
    have h2 := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀) (hγ₀_tgt ζ hζ)
    exact (h2.comp ζ h1).mdifferentiableWithinAt
  have hinv_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ζInv V := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hmem_src : γ ζ ∈ e.source := e.map_target (hγ₀_tgt ζ hζ)
    have h1 := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀) hmem_src
    have heγ : e (γ ζ) = γ₀ ζ := e.right_inv (hγ₀_tgt ζ hζ)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) γ₀Inv (e (γ ζ)) := by
      rw [heγ]
      exact mdifferentiableAt_iff_differentiableAt.mpr
        (hdiff_inv₀.differentiableAt
          (hV₀_open.mem_nhds (hmaps_γ₀ (ball_subset_ball hR_le0 hζ))))
    exact (h2.comp (γ ζ) h1).mdifferentiableWithinAt
  have hpull_γ : ∀ ζ ∈ ball (0 : ℂ) R,
      (q.pullback γ).coeff (OpenPartialHomeomorph.refl ℂ) ζ = ζ ^ k := fun ζ hζ ↦ by
    have hmem_src : γ ζ ∈ e.source := e.map_target (hγ₀_tgt ζ hζ)
    have hpb := q.coeff_pullback (φ := γ) (e := OpenPartialHomeomorph.refl ℂ) (d := e)
      (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) ζ)
      (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x₀) (mem_univ ζ) hmem_src
      (hγ_mdiff.mdifferentiableAt (isOpen_ball.mem_nhds hζ))
    have hev : ((e ∘ γ) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 ζ] γ₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun u hu ↦ by
        simp only [comp_apply, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
          id_eq, γ, e.right_inv (hγ₀_tgt u hu)]
    rw [OpenPartialHomeomorph.refl_apply, id_eq, hev.deriv_eq,
      show e (γ ζ) = γ₀ ζ from e.right_inv (hγ₀_tgt ζ hζ)] at hpb
    rw [hpb, hpull₀ ζ (ball_subset_ball hR_le0 hζ)]
  let ρ : ℝ := (2 / ((k + 2 : ℕ) : ℝ)) * R ^ (((k + 2 : ℕ) : ℝ) / 2)
  have hρ : 0 < ρ := by positivity
  -- Apply `D.halfDisc_formula` to each sector `j : Fin (k + 2)`.
  have hsec : ∀ j : Fin (k + 2), ∃ (p : P) (θ : ℝ), ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im →
      γ (sectorMap k j w) ∈ D.U p ∧
      D.ψ p (γ (sectorMap k j w)) =
        Complex.exp (Complex.I * (θ : ℂ) +
          Complex.I * ((2 * Real.pi / L p.1 : ℝ) : ℂ) * w) := fun j ↦ by
    let H : Set ℂ := {w : ℂ | w ∈ ball (0 : ℂ) ρ ∧ 0 < w.im}
    have hH_open : IsOpen H := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hmaps_s : MapsTo (sectorMap k j) (ball (0 : ℂ) ρ) (ball (0 : ℂ) R) :=
      sectorMap_mapsTo_ball j hR rfl
    have hf_mdiff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (γ ∘ sectorMap k j) H := fun w hw ↦ by
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (sectorMap k j) w :=
        mdifferentiableAt_iff_differentiableAt.mpr (hasDerivAt_sectorMap j hw.2).1.differentiableAt
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) γ (sectorMap k j w) :=
        hγ_mdiff.mdifferentiableAt (isOpen_ball.mem_nhds (hmaps_s hw.1))
      exact (h2.comp w h1).mdifferentiableWithinAt
    have hf_cont0 : ContinuousWithinAt (γ ∘ sectorMap k j) (H ∪ {0}) 0 := by
      have hsub : H ∪ {0} ⊆ {w : ℂ | 0 ≤ w.im} := by
        rintro w (hw | rfl)
        · exact hw.2.le
        · simp
      have hsec_c : ContinuousWithinAt (sectorMap k j) (H ∪ {0}) 0 :=
        (continuousOn_sectorMap k j 0 (by simp)).mono hsub
      have hγ_c : ContinuousAt γ (sectorMap k j 0) := by
        rw [sectorMap_zero]
        exact (hγ_mdiff.mdifferentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
      exact hγ_c.continuousWithinAt.comp hsec_c (mapsTo_univ _ _)
    have hf_notP : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → (γ ∘ sectorMap k j) w ∉ P :=
      fun w hw _ ↦ hV_disj _ ⟨sectorMap k j w, hmaps_s hw, rfl⟩
    have hf0_crit : (γ ∘ sectorMap k j) 0 ∈ D.critGraph := by
      change γ (sectorMap k j 0) ∈ D.critGraph
      rw [sectorMap_zero]
      change (e.symm ∘ γ₀) 0 ∈ D.critGraph
      rw [heγ0]
      exact hx₀
    have hf_pull : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im →
        (q.pullback (γ ∘ sectorMap k j)).coeff (OpenPartialHomeomorph.refl ℂ) w = 1 := by
      intro w hw hw_im
      have hda_s := hasDerivAt_sectorMap j hw_im
      have hmd_s : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (sectorMap k j) w :=
        mdifferentiableAt_iff_differentiableAt.mpr hda_s.1.differentiableAt
      have hmd_γ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) γ (sectorMap k j w) :=
        hγ_mdiff.mdifferentiableAt (isOpen_ball.mem_nhds (hmaps_s hw))
      have hpb_comp := q.pullback_comp_apply hmd_s hmd_γ
      have hpb := (q.pullback γ).coeff_pullback (φ := sectorMap k j)
        (e := OpenPartialHomeomorph.refl ℂ) (d := OpenPartialHomeomorph.refl ℂ)
        (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) w)
        (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (sectorMap k j w))
        (mem_univ w) (mem_univ (sectorMap k j w)) hmd_s
      have hleft : (q.pullback (γ ∘ sectorMap k j)).coeff (OpenPartialHomeomorph.refl ℂ) w =
          ((q.pullback γ).pullback (sectorMap k j)).coeff (OpenPartialHomeomorph.refl ℂ) w := by
        simp only [QuadraticDifferential.coeff_def]
        exact DFunLike.congr_fun (DFunLike.congr_fun hpb_comp _) _
      rw [hleft]
      simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, id_eq,
        Function.comp_id, Function.id_comp] at hpb
      rw [hpb, hpull_γ (sectorMap k j w) (hmaps_s hw), hda_s.1.deriv, hda_s.2]
    exact D.halfDisc_formula hρ hf_mdiff hf_cont0 hf_notP hf0_crit hf_pull
  let pole : Fin (k + 2) → P := fun j ↦ (hsec j).choose
  let angle : Fin (k + 2) → ℝ := fun j ↦ (hsec j).choose_spec.choose
  refine ⟨⟨k, R, hR, ρ, rfl, γ, ζInv, V, hV_open, ⟨0, mem_ball_self hR, heγ0⟩,
    hV_disj, heγ0, mapsTo_image _ _, ?_, ?_, ?_, hγ_mdiff, hinv_mdiff, hpull_γ,
    pole, angle, fun j ↦ (hsec j).choose_spec.choose_spec⟩⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    simp only [ζInv, γ, comp_apply, e.right_inv (hγ₀_tgt ζ hζ),
      hlinv₀ (ball_subset_ball hR_le0 hζ)]
    exact hζ
  · intro ζ hζ
    simp only [ζInv, γ, comp_apply, e.right_inv (hγ₀_tgt ζ hζ),
      hlinv₀ (ball_subset_ball hR_le0 hζ)]
  · rintro _ ⟨ζ, hζ, rfl⟩
    simp only [ζInv, γ, comp_apply, e.right_inv (hγ₀_tgt ζ hζ),
      hlinv₀ (ball_subset_ball hR_le0 hζ)]

/-- The finite part of the critical graph `OnePoint.some ⁻¹' D.critGraph` has Lebesgue measure
zero in `ℂ`. -/
theorem StrebelAtlas.volume_critGraph_eq_zero {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (D : StrebelAtlas q P L) :
    volume (OnePoint.some ⁻¹' D.critGraph) = 0 := by
  let S : Set ℂ := OnePoint.some ⁻¹' D.critGraph
  -- Show every `z₀ ∈ S` has an open neighborhood `W` in `ℂ` with `volume (W ∩ S) = 0`.
  have hloc : ∀ z₀ ∈ S, ∃ W : Set ℂ, IsOpen W ∧ z₀ ∈ W ∧ volume (W ∩ S) = 0 := by
    intro z₀ hz₀
    obtain ⟨C⟩ := D.exists_criticalChart hz₀
    let W : Set ℂ := OnePoint.some ⁻¹' C.V
    have hW_open : IsOpen W := C.isOpen_V.preimage OnePoint.continuous_coe
    have hz₀W : z₀ ∈ W := C.mem_V
    refine ⟨W, hW_open, hz₀W, ?_⟩
    let U_aff : Set ℂ := ball (0 : ℂ) C.R ∩ C.γ ⁻¹' affineChart.source
    have hU_aff_open : IsOpen U_aff :=
      C.mdiff_γ.continuousOn.isOpen_inter_preimage isOpen_ball affineChart.open_source
    let g : ℂ → ℂ := affineChart ∘ C.γ
    have hg_diff_C : DifferentiableOn ℂ g U_aff := fun ζ hζ ↦ by
      have h1 := C.mdiff_γ.mdifferentiableAt (isOpen_ball.mem_nhds hζ.1)
      have h2 := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (Or.inl rfl) hζ.2
      exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp ζ h1)).differentiableWithinAt
    have hg_diff_R : DifferentiableOn ℝ g U_aff := hg_diff_C.restrictScalars ℝ
    let rayLine : Fin (C.k + 2) → Submodule ℝ ℂ := fun j ↦
      Submodule.span ℝ
        {Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) : ℂ))}
    have hray_null : ∀ j : Fin (C.k + 2), volume (rayLine j : Set ℂ) = 0 := fun j ↦ by
      refine MeasureTheory.Measure.addHaar_submodule volume (rayLine j) ?_
      intro htop
      let v : ℂ := Complex.exp
        (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / ((C.k + 2 : ℕ) : ℝ) : ℝ) : ℂ))
      have hv_ne : v ≠ 0 := Complex.exp_ne_zero _
      have hmem : Complex.I * v ∈ rayLine j := htop.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      rw [Complex.real_smul] at ht
      have hI : (t : ℂ) = Complex.I := mul_right_cancel₀ hv_ne ht
      have := congrArg Complex.im hI
      simp at this
    have hcover : W ∩ S ⊆ ⋃ j : Fin (C.k + 2), g '' (U_aff ∩ (rayLine j : Set ℂ)) := by
      intro z ⟨hzW, hzS⟩
      let ζ : ℂ := C.ζInv (z : OnePoint ℂ)
      have hζ_ball : ζ ∈ ball (0 : ℂ) C.R := C.mapsTo_inv hzW
      have hγζ : C.γ ζ = (z : OnePoint ℂ) := C.rightInvOn hzW
      have hζ_crit : C.γ ζ ∈ D.critGraph := hγζ.symm ▸ hzS
      obtain ⟨j, t, _, _, hζ_ray⟩ := (C.mem_critGraph_iff hz₀ hζ_ball).mp hζ_crit
      refine mem_iUnion.mpr ⟨j, ζ, ⟨⟨hζ_ball, by rw [mem_preimage, hγζ]; simp⟩, ?_⟩, ?_⟩
      · rw [hζ_ray, CriticalChart.ray]
        exact Submodule.mem_span_singleton.mpr ⟨t, by simp [Complex.real_smul]⟩
      · simp [g, hγζ]
    refine measure_mono_null hcover (measure_iUnion_null fun j ↦ ?_)
    have hnull_sub : volume (U_aff ∩ (rayLine j : Set ℂ)) = 0 :=
      measure_mono_null inter_subset_right (hray_null j)
    exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg_diff_R.mono inter_subset_left) hnull_sub
  choose W hW_open hzW hW_null using hloc
  have hS_sub : S ⊆ ⋃ x : S, W x.1 x.2 := fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hzW z hz⟩
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : S ↦ W x.1 x.2) (fun x ↦ hW_open x.1 x.2)
  have hS_cover : S ⊆ ⋃ x ∈ T, W x.1 x.2 ∩ S := by
    intro z hz
    have hz' : z ∈ ⋃ x ∈ T, W x.1 x.2 := hT_eq ▸ hS_sub hz
    obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp hz'
    exact mem_iUnion₂.mpr ⟨x, hxT, hzx, hz⟩
  exact measure_mono_null hS_cover
    ((measure_biUnion_null_iff hT_count).mpr fun x _ ↦ hW_null x.1 x.2)

end TauCeti.RiemannSurface
