module

public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg
import PaperLib.Analysis.Sobolev.CubeMorrey
import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Whole-Space Gagliardo--Nirenberg Inequalities on `W^{1,p}`

Whole-space first-order Gagliardo--Nirenberg interpolation inequalities on arbitrary positive-
dimensional finite-dimensional real inner product spaces `(E, volume)` across all exponents
`1 < p < q ≤ ∞` and all three regimes of `p` relative to the ambient dimension `d = finrank ℝ E`:

* **Subcritical (`p < d`)**: derived from the whole-space `L^p`-Sobolev embedding and `L^q`
  interpolation (`MeasureTheory.eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg`).
* **Critical (`p = d`, `2 ≤ d`)**: derived on compactly supported `C¹` maps by inductive power
  iteration of the `L¹`-Sobolev embedding (`r = 1 < d`, `r* = d / (d - 1)`) applied to
  `x ↦ ‖φ x‖ ^ α_k` with `s_k = d + k * (d / (d - 1))`, followed by `L^d`–`L^{s_k}`
  interpolation (`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`).
* **Supercritical (`p > d`, including `q = ∞`)**: the `L^∞` endpoint is established via the
  supercritical closed-ball Morrey inequality
  (`TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_closedBall`) applied to rescaled
  maps `y ↦ u (x₀ + s • y)` with optimization over `s > 0`, and finite `q > p` follows by
  `L^p`–`L^∞` interpolation.

Density of test functions in `W^{1,p}(E)` (`TauCeti.W1p.denseRange_ofTestFunctionₗ_top`) and
Fatou's lemma along an almost-everywhere convergent subsequence pass the resulting bounds from
smooth compactly supported maps to every `u : W1p volume ⊤ p`.

## Main declarations

* `PaperLib.Sobolev.exists_pos_eLpNorm_top_le_of_contDiff`: supercritical
  (`finrank ℝ E < p.toReal`) `L^∞` Gagliardo--Nirenberg endpoint for `C¹` maps in `L^p(μ)`.
* `PaperLib.Sobolev.exists_pos_eLpNorm_le_gagliardoNirenberg_of_hasCompactSupport`: unified
  whole-space Gagliardo--Nirenberg inequality on compactly supported `C¹` maps across all
  `1 < p < q ≤ ∞` and all dimensions `0 < finrank ℝ E`.
* `PaperLib.Sobolev.W1p.exists_pos_eLpNorm_le_gagliardoNirenberg`: unified whole-space `eLpNorm`
  Gagliardo--Nirenberg inequality and `MemLp _ q volume` membership on `W1p volume ⊤ p` for all
  `1 < p < q ≤ ∞`.
* `PaperLib.Sobolev.W1p.exists_pos_toReal_eLpNorm_le_gagliardoNirenberg`: `.toReal` norm version
  on `W1p volume ⊤ p`.
* `PaperLib.Sobolev.W1p.exists_pos_eLpNorm_le_gagliardoNirenberg_real` and
  `PaperLib.Sobolev.W1p.exists_pos_toReal_eLpNorm_le_gagliardoNirenberg_real`: finite-`q`
  specializations (`1 < p < q < ∞`, `q.toReal⁻¹ = p.toReal⁻¹ - θ / finrank ℝ E`).
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-! ### Exponent and Interpolation Helpers -/

section ExponentHelpers

private lemma q_ne_top_of_toReal_le_dim {d : ℕ} (hd : 0 < d) {p q : ℝ≥0∞} {θ : ℝ}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hθ1 : θ < 1)
    (hrel : q⁻¹.toReal = p.toReal⁻¹ - θ / d) (hpd : p.toReal ≤ d) : q ≠ ∞ := by
  intro hq
  rw [hq, ENNReal.inv_top, ENNReal.toReal_zero, eq_comm, sub_eq_zero] at hrel
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hθ_eq : θ = d / p.toReal := by
    field_simp [hp_pos.ne', hd_pos.ne'] at hrel ⊢
    linarith
  have h1θ : 1 ≤ θ := hθ_eq ▸ (one_le_div hp_pos).mpr hpd
  linarith

private lemma inv_nnreal_interp_ennreal {q r s : ℝ≥0} {β : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hs : 0 < s) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hrel : (q : ℝ)⁻¹ = (1 - β) * (r : ℝ)⁻¹ + β * (s : ℝ)⁻¹) :
    (q : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - β) * (r : ℝ≥0∞)⁻¹ + ENNReal.ofReal β * (s : ℝ≥0∞)⁻¹ := by
  have hq0 : (0 : ℝ) < q := mod_cast hq
  have hr0 : (0 : ℝ) < r := mod_cast hr
  have hs0 : (0 : ℝ) < s := mod_cast hs
  rw [← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_inv_of_pos hq0, hrel,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hβ1) (by positivity))
      (mul_nonneg hβ0 (by positivity)),
    ENNReal.ofReal_mul (sub_nonneg.mpr hβ1), ENNReal.ofReal_mul hβ0,
    ENNReal.ofReal_inv_of_pos hr0, ENNReal.ofReal_inv_of_pos hs0,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

private lemma gagliardoNirenbergExponent_self_eq_theta {d : ℕ} (hd : 0 < d) {p q θ : ℝ}
    (hp1 : 1 < p) (hq0 : q ≠ 0) (hrel : q⁻¹ = p⁻¹ - θ / d) :
    gagliardoNirenbergExponent d q p p = θ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hden : (d : ℝ) * p - p * ((d : ℝ) - p) = p ^ 2 := by ring
  have hden_ne : (d : ℝ) * p - p * ((d : ℝ) - p) ≠ 0 := by
    rw [hden]
    exact pow_ne_zero 2 hp0.ne'
  rw [gagliardoNirenbergExponent_of_ne hq0 hp0.ne' hden_ne, hden]
  have hqp : 1 - p / q = p * (p⁻¹ - q⁻¹) := by
    field_simp [hp0.ne', hq0]
  rw [hqp, hrel]
  field_simp [hp0.ne', hd0.ne']
  ring

private lemma ennreal_interp_combine {C β a b θ₁ θ₂ : ℝ} (hC : 0 ≤ C) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (ha : 0 ≤ a) (h1 : 1 - β + a * β = θ₁) (h2 : b * β = θ₂) (A B : ℝ≥0∞) :
    A ^ (1 - β) * (ENNReal.ofReal C * A ^ a * B ^ b) ^ β =
      ENNReal.ofReal (C ^ β) * A ^ θ₁ * B ^ θ₂ := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hβ0, ENNReal.mul_rpow_of_nonneg _ _ hβ0,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hC hβ0,
    show A ^ (1 - β) * (ENNReal.ofReal (C ^ β) * A ^ (a * β) * B ^ (b * β)) =
      ENNReal.ofReal (C ^ β) * (A ^ (1 - β) * A ^ (a * β)) * B ^ (b * β) by ring,
    ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hβ1) (mul_nonneg ha hβ0), h1, h2]

end ExponentHelpers

/-! ### Critical Regime (`p = finrank ℝ E`, `2 ≤ finrank ℝ E`) -/

section CriticalRegime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
private lemma eLpNorm_norm_rpow_mul_fderiv_le {d : ℕ} (hd2 : 2 ≤ d) (hdim : finrank ℝ E = d)
    {s : ℝ≥0} (hs : 0 < s) {g : E → ℝ} (hg : ContDiff ℝ 1 g) :
    let rStar : ℝ≥0 := (d : ℝ≥0) / ((d : ℝ≥0) - 1)
    eLpNorm (fun x ↦ ‖g x‖ ^ ((s : ℝ) / (rStar : ℝ)) * ‖fderiv ℝ g x‖) 1 μ ≤
      eLpNorm g s μ ^ ((s : ℝ) / (rStar : ℝ)) * eLpNorm (fderiv ℝ g) d μ := by
  intro rStar
  have hd_gt : (1 : ℝ≥0) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_sub : 0 < (d : ℝ≥0) - 1 := tsub_pos_of_lt hd_gt
  have hrStar_pos : 0 < rStar := div_pos (by positivity) hd_sub
  have hrStar_real : (rStar : ℝ) = (d : ℝ) / ((d : ℝ) - 1) := by
    simp only [rStar, NNReal.coe_div, NNReal.coe_sub hd_gt.le, NNReal.coe_natCast, NNReal.coe_one]
  have hs0 : (0 : ℝ) < s := mod_cast hs
  have hrStar0 : (0 : ℝ) < rStar := mod_cast hrStar_pos
  have hsr : 0 < (s : ℝ) / (rStar : ℝ) := div_pos hs0 hrStar0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_sub_real : (d : ℝ) - 1 ≠ 0 := by
    have hd2_real : (2 : ℝ) ≤ d := mod_cast hd2
    linarith
  have htr : ENNReal.HolderTriple (rStar : ℝ≥0∞) (d : ℝ≥0∞) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_coe_nnreal (p := rStar),
      ← ENNReal.ofReal_inv_of_pos hrStar0,
      show (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) by simp,
      ← ENNReal.ofReal_inv_of_pos hd0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), hrStar_real,
      show ((d : ℝ) / ((d : ℝ) - 1))⁻¹ + (d : ℝ)⁻¹ = 1 by
        field_simp [hd0.ne', hd_sub_real]; ring,
      ENNReal.ofReal_one]⟩
  have hgm : AEStronglyMeasurable g μ := hg.continuous.aestronglyMeasurable
  have hdgm : AEStronglyMeasurable (fderiv ℝ g) μ :=
    (hg.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hpm : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ ((s : ℝ) / (rStar : ℝ)) * ‖fderiv ℝ g x‖) μ :=
    ((hg.continuous.norm.rpow_const fun _ ↦ Or.inr hsr.le).mul
      (hg.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable
  rw [← eLpNorm_eNorm _ hpm,
    show (fun x ↦ ‖‖g x‖ ^ ((s : ℝ) / (rStar : ℝ)) * ‖fderiv ℝ g x‖‖ₑ) =
      (fun x ↦ ‖g x‖ₑ ^ ((s : ℝ) / (rStar : ℝ)) * ‖fderiv ℝ g x‖ₑ) by
        ext x
        rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hsr.le, ofReal_norm, ofReal_norm]]
  exact (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (hgm.eNorm.pow_const _).aestronglyMeasurable
    hdgm.eNorm.aestronglyMeasurable).trans_eq (by
      rw [eLpNorm_eNorm_rpow g hgm hsr, eLpNorm_eNorm _ hdgm,
        show (rStar : ℝ≥0∞) * ENNReal.ofReal ((s : ℝ) / (rStar : ℝ)) = (s : ℝ≥0∞) by
          rw [← ENNReal.ofReal_coe_nnreal (p := rStar), ← ENNReal.ofReal_mul hrStar0.le,
            mul_div_cancel₀ _ hrStar0.ne', ENNReal.ofReal_coe_nnreal]])

private lemma eLpNorm_add_rStar_le_of_hasCompactSupport_critical {d : ℕ} (hd2 : 2 ≤ d)
    (hdim : finrank ℝ E = d) {s : ℝ≥0} (hs : 0 < s) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    let rStar : ℝ≥0 := (d : ℝ≥0) / ((d : ℝ≥0) - 1)
    let α : ℝ := (s : ℝ) / (rStar : ℝ) + 1
    eLpNorm g ((s + rStar : ℝ≥0) : ℝ≥0∞) μ ≤
      ENNReal.ofReal (((eLpNormLESNormFDerivOfEqInnerConst μ 1 : ℝ) * α) ^ α⁻¹) *
        eLpNorm g s μ ^ ((s : ℝ) / ((s : ℝ) + (rStar : ℝ))) *
        eLpNorm (fderiv ℝ g) d μ ^ ((rStar : ℝ) / ((s : ℝ) + (rStar : ℝ))) := by
  intro rStar α
  have hd_gt : (1 : ℝ≥0) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_sub : 0 < (d : ℝ≥0) - 1 := tsub_pos_of_lt hd_gt
  have hrStar_pos : 0 < rStar := div_pos (by positivity) hd_sub
  have hs0 : (0 : ℝ) < s := mod_cast hs
  have hrStar0 : (0 : ℝ) < rStar := mod_cast hrStar_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hα : 1 < α := by
    dsimp [α]
    linarith [div_pos hs0 hrStar0]
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hrStar_real : (rStar : ℝ) = (d : ℝ) / ((d : ℝ) - 1) := by
    simp only [rStar, NNReal.coe_div, NNReal.coe_sub hd_gt.le, NNReal.coe_natCast, NNReal.coe_one]
  have hd_sub_real : (d : ℝ) - 1 ≠ 0 := by
    have hd2_real : (2 : ℝ) ≤ d := mod_cast hd2
    linarith
  have hrStar_inv : (rStar : ℝ)⁻¹ = ((1 : ℝ≥0) : ℝ)⁻¹ - (finrank ℝ E : ℝ)⁻¹ := by
    rw [hdim, hrStar_real, NNReal.coe_one, inv_one]
    field_simp [hd0.ne', hd_sub_real]
  let w : E → ℝ := fun x ↦ ‖g x‖ ^ α
  have hw_cd : ContDiff ℝ 1 w := (contDiff_norm_rpow hα).comp hg
  have hsob := eLpNorm_le_eLpNorm_fderiv_of_eq_inner μ hw_cd
    (hgc.comp_left (g := fun y : ℝ ↦ ‖y‖ ^ α) (by simp [Real.zero_rpow hα0.ne']))
    (p := 1) (p' := rStar) le_rfl (by omega) hrStar_inv
  rw [ENNReal.coe_one, NNReal.coe_one] at hsob
  have hlhs : eLpNorm w rStar μ = eLpNorm g ((s + rStar : ℝ≥0) : ℝ≥0∞) μ ^ α := by
    rw [← eLpNorm_eNorm _ hw_cd.continuous.aestronglyMeasurable,
      show (fun x ↦ ‖w x‖ₑ) = (fun x ↦ ‖g x‖ₑ ^ α) by
        ext x
        dsimp [w]
        rw [Real.eNorm_eq_ofReal (by positivity), ← Real.norm_eq_abs (g x),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hα0.le, ofReal_norm],
      eLpNorm_eNorm_rpow g hg.continuous.aestronglyMeasurable hα0,
      show (rStar : ℝ≥0∞) * ENNReal.ofReal α = ((s + rStar : ℝ≥0) : ℝ≥0∞) by
        rw [← ENNReal.ofReal_coe_nnreal (p := rStar), ← ENNReal.ofReal_mul hrStar0.le,
          show (rStar : ℝ) * α = ((s + rStar : ℝ≥0) : ℝ) by
            dsimp [α]; field_simp [hrStar0.ne'],
          ENNReal.ofReal_coe_nnreal]]
  have hdw : eLpNorm (fderiv ℝ w) 1 μ ≤
      ENNReal.ofReal α * (eLpNorm g s μ ^ ((s : ℝ) / (rStar : ℝ)) * eLpNorm (fderiv ℝ g) d μ) := by
    have h1 : eLpNorm (fderiv ℝ w) 1 μ ≤
        eLpNorm (α • fun x ↦ ‖g x‖ ^ ((s : ℝ) / (rStar : ℝ)) * ‖fderiv ℝ g x‖) 1 μ :=
      eLpNorm_mono_real (hw_cd.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x ↦ by
        simpa [w, α, mul_assoc] using
          norm_fderiv_norm_rpow_le (hg.differentiable one_ne_zero) hα (x := x)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hα0.le] at h1
    exact h1.trans (mul_le_mul_right (eLpNorm_norm_rpow_mul_fderiv_le μ hd2 hdim hs hg) _)
  rw [hlhs] at hsob
  have hpow := ENNReal.rpow_le_rpow (hsob.trans (mul_le_mul_right hdw _)) (inv_nonneg.mpr hα0.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα0.ne', ENNReal.rpow_one] at hpow
  refine hpow.trans_eq ?_
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ← ENNReal.rpow_mul (eLpNorm g s μ), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hα0.le),
    ← ENNReal.ofReal_mul NNReal.zero_le_coe,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hα0.le),
    show (s : ℝ) / (rStar : ℝ) * α⁻¹ = (s : ℝ) / ((s : ℝ) + (rStar : ℝ)) by
      dsimp [α]; field_simp [hrStar0.ne'],
    show α⁻¹ = (rStar : ℝ) / ((s : ℝ) + (rStar : ℝ)) by
      dsimp [α]; field_simp [hrStar0.ne'],
    ← mul_assoc]

private lemma exists_pos_eLpNorm_add_rStar_mul_le_of_hasCompactSupport_critical {d : ℕ}
    (hd2 : 2 ≤ d) (hdim : finrank ℝ E = d) :
    let rStar : ℝ≥0 := (d : ℝ≥0) / ((d : ℝ≥0) - 1)
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g (((d : ℝ≥0) + (k : ℝ≥0) * rStar : ℝ≥0) : ℝ≥0∞) μ ≤
        ENNReal.ofReal C *
          eLpNorm g d μ ^ ((d : ℝ) / ((d : ℝ) + (k : ℝ) * (rStar : ℝ))) *
          eLpNorm (fderiv ℝ g) d μ ^ (1 - (d : ℝ) / ((d : ℝ) + (k : ℝ) * (rStar : ℝ)))
  | 0 => ⟨1, one_pos, fun _ _ ↦ by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [div_self hd0]⟩
  | k + 1 => by
      set rStar : ℝ≥0 := (d : ℝ≥0) / ((d : ℝ≥0) - 1)
      have hd_gt : (1 : ℝ≥0) < d := by exact_mod_cast (by omega : 1 < d)
      have hrStar_pos : 0 < rStar := div_pos (by positivity) (tsub_pos_of_lt hd_gt)
      obtain ⟨Ck, hCk, hk⟩ :=
        exists_pos_eLpNorm_add_rStar_mul_le_of_hasCompactSupport_critical hd2 hdim k
      set s : ℝ≥0 := (d : ℝ≥0) + (k : ℝ≥0) * rStar
      have hs : 0 < s := add_pos_of_pos_of_nonneg (by exact_mod_cast (by omega : 0 < d)) zero_le
      have hs0 : (0 : ℝ) < s := mod_cast hs
      have hrStar0 : (0 : ℝ) < rStar := mod_cast hrStar_pos
      set α : ℝ := (s : ℝ) / (rStar : ℝ) + 1
      have hC1 : 0 < (eLpNormLESNormFDerivOfEqInnerConst μ 1 : ℝ) :=
        mod_cast eLpNormLESNormFDerivOfEqInnerConst_pos μ le_rfl (by rw [hdim]; exact_mod_cast hd2)
      set Cstep : ℝ := ((eLpNormLESNormFDerivOfEqInnerConst μ 1 : ℝ) * α) ^ α⁻¹
      have hCstep : 0 < Cstep := Real.rpow_pos_of_pos (mul_pos hC1 (by dsimp [α]; positivity)) _
      refine ⟨Cstep * Ck ^ ((s : ℝ) / ((s : ℝ) + (rStar : ℝ))),
        mul_pos hCstep (Real.rpow_pos_of_pos hCk _), fun {g} hg hgc ↦ ?_⟩
      rw [show (d : ℝ≥0) + ((k + 1 : ℕ) : ℝ≥0) * rStar = s + rStar by
          dsimp [s]; push_cast; ring,
        show (d : ℝ) + ((k + 1 : ℕ) : ℝ) * (rStar : ℝ) = (s : ℝ) + (rStar : ℝ) by
          dsimp [s]; push_cast; ring]
      have he1 : 0 ≤ (s : ℝ) / ((s : ℝ) + (rStar : ℝ)) := by positivity
      have he2 : 0 ≤ 1 - (d : ℝ) / (s : ℝ) := by
        rw [sub_nonneg, div_le_one hs0]
        dsimp [s]
        push_cast
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hrStar0.le]
      calc eLpNorm g ((s + rStar : ℝ≥0) : ℝ≥0∞) μ
          ≤ ENNReal.ofReal Cstep * eLpNorm g s μ ^ ((s : ℝ) / ((s : ℝ) + (rStar : ℝ))) *
              eLpNorm (fderiv ℝ g) d μ ^ ((rStar : ℝ) / ((s : ℝ) + (rStar : ℝ))) :=
            eLpNorm_add_rStar_le_of_hasCompactSupport_critical μ hd2 hdim hs hg hgc
        _ ≤ ENNReal.ofReal Cstep *
              (ENNReal.ofReal Ck * eLpNorm g d μ ^ ((d : ℝ) / (s : ℝ)) *
                eLpNorm (fderiv ℝ g) d μ ^ (1 - (d : ℝ) / (s : ℝ))) ^
                  ((s : ℝ) / ((s : ℝ) + (rStar : ℝ))) *
              eLpNorm (fderiv ℝ g) d μ ^ ((rStar : ℝ) / ((s : ℝ) + (rStar : ℝ))) := by
            gcongr
            simpa [s, rStar] using hk hg hgc
        _ = ENNReal.ofReal (Cstep * Ck ^ ((s : ℝ) / ((s : ℝ) + (rStar : ℝ)))) *
              eLpNorm g d μ ^ ((d : ℝ) / ((s : ℝ) + (rStar : ℝ))) *
              eLpNorm (fderiv ℝ g) d μ ^ (1 - (d : ℝ) / ((s : ℝ) + (rStar : ℝ))) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ he1, ENNReal.mul_rpow_of_nonneg _ _ he1,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg hCk.le he1]
            set γ : ℝ := (s : ℝ) / ((s : ℝ) + (rStar : ℝ))
            rw [show ENNReal.ofReal Cstep * (ENNReal.ofReal (Ck ^ γ) *
                  eLpNorm g d μ ^ ((d : ℝ) / (s : ℝ) * γ) *
                  eLpNorm (fderiv ℝ g) d μ ^ ((1 - (d : ℝ) / (s : ℝ)) * γ)) *
                  eLpNorm (fderiv ℝ g) d μ ^ ((rStar : ℝ) / ((s : ℝ) + (rStar : ℝ))) =
                (ENNReal.ofReal Cstep * ENNReal.ofReal (Ck ^ γ)) *
                  eLpNorm g d μ ^ ((d : ℝ) / (s : ℝ) * γ) *
                  (eLpNorm (fderiv ℝ g) d μ ^ ((1 - (d : ℝ) / (s : ℝ)) * γ) *
                    eLpNorm (fderiv ℝ g) d μ ^ ((rStar : ℝ) / ((s : ℝ) + (rStar : ℝ)))) by ring,
              ← ENNReal.ofReal_mul hCstep.le,
              ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg he2 he1) (by positivity),
              show (d : ℝ) / (s : ℝ) * γ = (d : ℝ) / ((s : ℝ) + (rStar : ℝ)) by
                dsimp [γ]; field_simp,
              show (1 - (d : ℝ) / (s : ℝ)) * γ + (rStar : ℝ) / ((s : ℝ) + (rStar : ℝ)) =
                1 - (d : ℝ) / ((s : ℝ) + (rStar : ℝ)) by dsimp [γ]; field_simp; ring]

private lemma exists_pos_eLpNorm_le_of_hasCompactSupport_critical {d : ℕ} (hd2 : 2 ≤ d)
    (hdim : finrank ℝ E = d) {q : ℝ≥0} (hdq : (d : ℝ≥0) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, ContDiff ℝ 1 g → HasCompactSupport g →
      eLpNorm g q μ ≤
        ENNReal.ofReal C *
          eLpNorm g d μ ^ ((d : ℝ) / (q : ℝ)) *
          eLpNorm (fderiv ℝ g) d μ ^ (1 - (d : ℝ) / (q : ℝ)) := by
  set rStar : ℝ≥0 := (d : ℝ≥0) / ((d : ℝ≥0) - 1)
  have hd_gt : (1 : ℝ≥0) < d := by exact_mod_cast (by omega : 1 < d)
  have hrStar_pos : 0 < rStar := div_pos (by positivity) (tsub_pos_of_lt hd_gt)
  have hrStar0 : (0 : ℝ) < rStar := mod_cast hrStar_pos
  have hd_pos : (0 : ℝ≥0) < d := by exact_mod_cast (by omega : 0 < d)
  have hd0 : (0 : ℝ) < d := mod_cast hd_pos
  have hq0 : (0 : ℝ) < q := hd0.trans (mod_cast hdq)
  let k : ℕ := Nat.ceil (((q : ℝ) - (d : ℝ)) / (rStar : ℝ))
  set s : ℝ≥0 := (d : ℝ≥0) + (k : ℝ≥0) * rStar
  have hs_pos : 0 < s := add_pos_of_pos_of_nonneg hd_pos zero_le
  have hs0 : (0 : ℝ) < s := mod_cast hs_pos
  have hqs : (q : ℝ) ≤ (s : ℝ) := by
    have hceil := Nat.le_ceil (((q : ℝ) - (d : ℝ)) / (rStar : ℝ))
    have hmul := (div_le_iff₀ hrStar0).mp hceil
    dsimp [s, k]
    push_cast
    linarith
  have hds : (d : ℝ) < (s : ℝ) := (NNReal.coe_lt_coe.mpr hdq).trans_le hqs
  obtain ⟨Ck, hCk, hk⟩ :=
    exists_pos_eLpNorm_add_rStar_mul_le_of_hasCompactSupport_critical μ hd2 hdim k
  set β : ℝ := ((d : ℝ)⁻¹ - (q : ℝ)⁻¹) / ((d : ℝ)⁻¹ - (s : ℝ)⁻¹)
  have hden : 0 < (d : ℝ)⁻¹ - (s : ℝ)⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hs0 hd0).mpr hds)
  have hβ0 : 0 ≤ β :=
    div_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hq0 hd0).mpr (mod_cast hdq.le))) hden.le
  have hβ1 : β ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left ((inv_le_inv₀ hs0 hq0).mpr hqs) _)
  have hrel : (q : ℝ)⁻¹ = (1 - β) * (d : ℝ)⁻¹ + β * (s : ℝ)⁻¹ := by
    dsimp [β]; field_simp [hden.ne']; ring
  refine ⟨Ck ^ β, Real.rpow_pos_of_pos hCk β, fun {g} hg hgc ↦ ?_⟩
  have hβ_id : (1 - (d : ℝ) / (s : ℝ)) * β = 1 - (d : ℝ) / (q : ℝ) := by
    dsimp [β]; field_simp [hden.ne', hd0.ne', hq0.ne', hs0.ne']
  calc eLpNorm g q μ
      ≤ eLpNorm g d μ ^ (1 - β) * eLpNorm g s μ ^ β :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hβ0, hβ1⟩
          (inv_nnreal_interp_ennreal (hd_pos.trans hdq) hd_pos hs_pos hβ0 hβ1 hrel)
    _ ≤ eLpNorm g d μ ^ (1 - β) *
          (ENNReal.ofReal Ck * eLpNorm g d μ ^ ((d : ℝ) / (s : ℝ)) *
            eLpNorm (fderiv ℝ g) d μ ^ (1 - (d : ℝ) / (s : ℝ))) ^ β := by
        gcongr
        simpa [s, rStar] using hk hg hgc
    _ = ENNReal.ofReal (Ck ^ β) * eLpNorm g d μ ^ ((d : ℝ) / (q : ℝ)) *
          eLpNorm (fderiv ℝ g) d μ ^ (1 - (d : ℝ) / (q : ℝ)) :=
        ennreal_interp_combine hCk.le hβ0 hβ1 (by positivity)
          (by linarith) hβ_id (eLpNorm g d μ) (eLpNorm (fderiv ℝ g) d μ)

end CriticalRegime

/-! ### Supercritical Regime (`finrank ℝ E < p`, including `q = ∞`) -/

section SupercriticalRegime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma norm_fderiv_comp_add_smul {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x₀ : E) {s : ℝ}
    (hs : 0 < s) (y : E) :
    ‖fderiv ℝ (fun z ↦ u (x₀ + s • z)) y‖ = s * ‖fderiv ℝ u (x₀ + s • y)‖ := by
  have haff : HasFDerivAt (fun z : E ↦ x₀ + s • z) (s • ContinuousLinearMap.id ℝ E) y := by
    simpa using ((hasFDerivAt_id y).const_smul s).const_add x₀
  have hcomp := (hu.differentiable one_ne_zero (x₀ + s • y)).hasFDerivAt.comp y haff
  rw [show (fun z ↦ u (x₀ + s • z)) = u ∘ (fun z ↦ x₀ + s • z) from rfl, hcomp.fderiv,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
    Real.norm_of_nonneg hs.le]

private lemma setIntegral_closedBall_comp_add_smul_le {f : E → ℝ} (hf : Integrable f μ)
    (hf_nn : ∀ z, 0 ≤ f z) (x₀ : E) {s : ℝ} (hs : 0 < s) :
    ∫ y in closedBall (0 : E) 1, f (x₀ + s • y) ∂μ ≤
      s ^ (-(finrank ℝ E : ℝ)) * ∫ z, f z ∂μ := by
  have hfit : Integrable (fun y ↦ f (x₀ + s • y)) μ := (hf.comp_add_left x₀).comp_smul hs.ne'
  calc ∫ y in closedBall (0 : E) 1, f (x₀ + s • y) ∂μ
      ≤ ∫ y, f (x₀ + s • y) ∂μ :=
        setIntegral_le_integral hfit (Eventually.of_forall fun y ↦ hf_nn (x₀ + s • y))
    _ = (s ^ finrank ℝ E)⁻¹ * ∫ y, f (x₀ + y) ∂μ := by
        simpa [smul_eq_mul] using
          Measure.integral_comp_smul_of_nonneg μ (fun z ↦ f (x₀ + z)) s (hR := hs.le)
    _ = s ^ (-(finrank ℝ E : ℝ)) * ∫ z, f z ∂μ := by
        rw [integral_add_left_eq_self f x₀, ← Real.rpow_natCast s (finrank ℝ E),
          ← Real.rpow_neg hs.le]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma eLpNorm_nnreal_toReal_rpow {G : Type*} [NormedAddCommGroup G]
    {f : E → G} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    ∫ z, ‖f z‖ ^ p.toReal ∂μ = (eLpNorm f p μ).toReal ^ p.toReal := by
  have hp_nn : p.toNNReal ≠ 0 := (ENNReal.toNNReal_pos hp0 hp_top).ne'
  have hcoe : (p.toNNReal : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hcoe_r : (p.toNNReal : ℝ) = p.toReal := by
    conv_rhs => rw [← hcoe, ENNReal.coe_toReal]
  have h := integral_norm_rpow_eq_toReal_eLpNorm μ hp_nn hf
  rwa [hcoe, hcoe_r] at h

/-- **Supercritical whole-space `L^∞` Gagliardo--Nirenberg endpoint.** For `0 < finrank ℝ E`,
`finrank ℝ E < p < ∞`, and any additive Haar measure `μ` on `E`, there exists `C > 0` such that
every `C¹` function `u : E → ℝ` in `L^p(μ)` satisfies
`‖u‖_{L^∞} ≤ C * ‖u‖_{L^p}^{1 - d/p} * ‖Du‖_{L^p}^{d/p}`. -/
theorem exists_pos_eLpNorm_top_le_of_contDiff
    (hdim : 0 < Module.finrank ℝ E) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (hdp : (Module.finrank ℝ E : ℝ) < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, ContDiff ℝ 1 u → MemLp u p μ →
      eLpNorm u ∞ μ ≤
        ENNReal.ofReal C *
          eLpNorm u p μ ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) *
          eLpNorm (fderiv ℝ u) p μ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) := by
  set d := finrank ℝ E
  set pr : ℝ := p.toReal
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr1 : 1 < pr := by simpa [pr] using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < pr := zero_lt_one.trans hpr1
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hdim
  have hθ0 : 0 < (d : ℝ) / pr := div_pos hd0 hpr0
  have hθ1 : (d : ℝ) / pr < 1 := (div_lt_one hpr0).mpr hdp
  obtain ⟨C₀, hC₀_pos, hmorrey⟩ :=
    exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_closedBall (E := E) (F := ℝ) (μ := μ)
      (0 : E) one_pos (l := 1) (p := pr) hpr1.le (by simpa [pr, d] using hdp)
  set C : ℝ := (2 * C₀) ^ pr⁻¹
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (mul_pos two_pos hC₀_pos) _
  refine ⟨C, hC_pos, fun {u} hu hmem ↦ ?_⟩
  by_cases hu0 : eLpNorm u p μ = 0
  · have hae0 : u =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).mp hu0
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero]
    exact zero_le
  by_cases hdu_top : eLpNorm (fderiv ℝ u) p μ = ∞
  · have hu_rpow0 : eLpNorm u p μ ^ (1 - (d : ℝ) / pr) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hu0) hmem.eLpNorm_ne_top).ne'
    have hpre0 : ENNReal.ofReal C * eLpNorm u p μ ^ (1 - (d : ℝ) / pr) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' hu_rpow0
    rw [hdu_top, ENNReal.top_rpow_of_pos hθ0, ENNReal.mul_top hpre0]
    exact le_top
  have hmem_du : MemLp (fderiv ℝ u) p μ := memLp_iff.mpr (lt_top_iff_ne_top.mpr hdu_top)
  set A : ℝ := (eLpNorm u p μ).toReal
  set B : ℝ := (eLpNorm (fderiv ℝ u) p μ).toReal
  have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have hint_u : Integrable (fun z ↦ ‖u z‖ ^ pr) μ :=
    hmem.integrable_norm_rpow hp0 hp_top
  have hint_du : Integrable (fun z ↦ ‖fderiv ℝ u z‖ ^ pr) μ :=
    hmem_du.integrable_norm_rpow hp0 hp_top
  have hIu : ∫ z, ‖u z‖ ^ pr ∂μ = A ^ pr :=
    eLpNorm_nnreal_toReal_rpow μ hp0 hp_top hu.continuous.aestronglyMeasurable
  have hIdu : ∫ z, ‖fderiv ℝ u z‖ ^ pr ∂μ = B ^ pr :=
    eLpNorm_nnreal_toReal_rpow μ hp0 hp_top (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hpt (x₀ : E) : ‖u x₀‖ ≤ C * A ^ (1 - (d : ℝ) / pr) * B ^ ((d : ℝ) / pr) := by
    have hscale (s : ℝ) (hs : 0 < s) :
        ‖u x₀‖ ^ pr ≤ C₀ * (s ^ (-(d : ℝ)) * A ^ pr + s ^ (pr - (d : ℝ)) * B ^ pr) := by
      let v : E → ℝ := fun y ↦ u (x₀ + s • y)
      have hv : ContDiff ℝ 1 v :=
        hu.comp (contDiff_const.add (contDiff_const.smul contDiff_id))
      have hm := hmorrey v hv.contDiffOn 0 (mem_closedBall_self zero_le_one)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hm
      have hv0 : v 0 = u x₀ := by simp [v]
      have h0 : ∫ y in closedBall (0 : E) 1, ‖iteratedFDeriv ℝ 0 v y‖ ^ pr ∂μ ≤
          s ^ (-(d : ℝ)) * A ^ pr := by
        simp_rw [norm_iteratedFDeriv_zero]
        exact (setIntegral_closedBall_comp_add_smul_le μ hint_u
          (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x₀ hs).trans_eq (by rw [hIu])
      have h1 : ∫ y in closedBall (0 : E) 1, ‖iteratedFDeriv ℝ 1 v y‖ ^ pr ∂μ ≤
          s ^ (pr - (d : ℝ)) * B ^ pr := by
        have hcongr : (fun y ↦ ‖iteratedFDeriv ℝ 1 v y‖ ^ pr) =
            fun y ↦ s ^ pr * ‖fderiv ℝ u (x₀ + s • y)‖ ^ pr := by
          ext y
          rw [norm_iteratedFDeriv_one, norm_fderiv_comp_add_smul hu x₀ hs y,
            Real.mul_rpow hs.le (norm_nonneg _)]
        rw [hcongr, integral_const_mul]
        have hstep := setIntegral_closedBall_comp_add_smul_le μ hint_du
          (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x₀ hs
        refine (mul_le_mul_of_nonneg_left (hstep.trans_eq (by rw [hIdu]))
          (Real.rpow_nonneg hs.le pr)).trans_eq ?_
        rw [← mul_assoc, ← Real.rpow_add hs, ← sub_eq_add_neg]
      rw [hv0] at hm
      exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add h0 h1) hC₀_pos.le)
    have hrhs_pow : ‖u x₀‖ ^ pr ≤ 2 * C₀ * (A ^ (pr - (d : ℝ)) * B ^ (d : ℝ)) := by
      rcases hB_nn.eq_or_lt with hB0 | hBpos
      · have hBzero : B ^ pr = 0 := by rw [← hB0, Real.zero_rpow hpr0.ne']
        have hlim : Tendsto (fun s : ℝ ↦ C₀ * A ^ pr * s ^ (-(d : ℝ))) atTop
            (𝓝 (C₀ * A ^ pr * 0)) :=
          (tendsto_rpow_neg_atTop hd0).const_mul (C₀ * A ^ pr)
        have hle0 : ‖u x₀‖ ^ pr ≤ 0 := by
          refine (ge_of_tendsto hlim ?_).trans_eq (mul_zero _)
          exact (eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦
            (hscale s hs).trans_eq (by rw [hBzero, mul_zero, add_zero]; ring)
        have hux0 : ‖u x₀‖ = 0 := by
          have hpos_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle0
            (inv_nonneg.mpr hpr0.le)
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpr0.ne', Real.rpow_one,
            Real.zero_rpow (inv_ne_zero hpr0.ne')] at hpos_rpow
          exact le_antisymm hpos_rpow (norm_nonneg _)
        rw [hux0, Real.zero_rpow hpr0.ne', ← hB0, Real.zero_rpow hd0.ne', mul_zero, mul_zero]
      · have hApos : 0 < A := ENNReal.toReal_pos hu0 hmem.eLpNorm_ne_top
        set s : ℝ := A / B
        have hs : 0 < s := div_pos hApos hBpos
        have hterm1 : s ^ (-(d : ℝ)) * A ^ pr = A ^ (pr - (d : ℝ)) * B ^ (d : ℝ) := by
          dsimp [s]
          rw [Real.div_rpow hApos.le hBpos.le, Real.rpow_neg hApos.le,
            Real.rpow_neg hBpos.le, inv_div_inv, div_eq_mul_inv, Real.rpow_sub hApos]
          field_simp
        have hterm2 : s ^ (pr - (d : ℝ)) * B ^ pr = A ^ (pr - (d : ℝ)) * B ^ (d : ℝ) := by
          dsimp [s]
          rw [Real.div_rpow hApos.le hBpos.le, Real.rpow_sub hApos, Real.rpow_sub hBpos]
          field_simp
        refine (hscale s hs).trans_eq ?_
        rw [hterm1, hterm2, ← two_mul]
        ring
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrhs_pow
      (inv_nonneg.mpr hpr0.le)
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpr0.ne', Real.rpow_one] at hpow
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
      ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn, ← mul_assoc,
      show (pr - (d : ℝ)) * pr⁻¹ = 1 - (d : ℝ) / pr by field_simp [hpr0.ne'],
      show (d : ℝ) * pr⁻¹ = (d : ℝ) / pr by ring]
  have hbound := eLpNorm_le_of_ae_bound (p := ∞) (μ := μ)
    hu.continuous.aestronglyMeasurable (Eventually.of_forall hpt)
  rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul,
    ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg hA_nn _)),
    ENNReal.ofReal_mul hC_pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg hA_nn (sub_nonneg.mpr hθ1.le),
    ← ENNReal.ofReal_rpow_of_nonneg hB_nn hθ0.le,
    ENNReal.ofReal_toReal hmem.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hdu_top] at hbound
  exact hbound

end SupercriticalRegime

/-! ### Unified Compact-Support Gagliardo--Nirenberg Inequality -/

section CompactSupportUnified

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Unified compact-support whole-space Gagliardo--Nirenberg inequality.** On any finite-
dimensional real inner product space `E` of positive dimension `d = finrank ℝ E` with an additive
Haar measure `μ`, for all `1 < p < q ≤ ∞` and `0 < θ < 1` satisfying
`q⁻¹.toReal = p.toReal⁻¹ - θ / d`, there exists `C > 0` such that every `u ∈ C¹_c(E; ℝ)` satisfies
`eLpNorm u q μ ≤ ENNReal.ofReal C * eLpNorm u p μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) p μ ^ θ`. -/
theorem exists_pos_eLpNorm_le_gagliardoNirenberg_of_hasCompactSupport
    (hdim : 0 < Module.finrank ℝ E) {p q : ℝ≥0∞} {θ : ℝ}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpq : p < q) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : q⁻¹.toReal = p.toReal⁻¹ - θ / Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
      eLpNorm u q μ ≤
        ENNReal.ofReal C * eLpNorm u p μ ^ (1 - θ) * eLpNorm (fderiv ℝ u) p μ ^ θ := by
  set d := finrank ℝ E
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hdim
  have hpr1 : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  set pnn : ℝ≥0 := p.toNNReal
  have hp_coe : (pnn : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hpnn_real : (pnn : ℝ) = p.toReal := by rw [← hp_coe, ENNReal.coe_toReal]
  have hp1_nn : 1 ≤ pnn := by exact_mod_cast hpr1.le
  have hp0_nn : 0 < pnn := by exact_mod_cast hpr0
  rcases lt_trichotomy p.toReal (d : ℝ) with hsub | hcrit | hsup
  · have hq_top : q ≠ ∞ := q_ne_top_of_toReal_le_dim hdim hp1 hp_top hθ1 hrel hsub.le
    set qnn : ℝ≥0 := q.toNNReal
    have hq_coe : (qnn : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
    have hqnn_real : (qnn : ℝ) = q.toReal := by rw [← hq_coe, ENNReal.coe_toReal]
    have hq_inv : q.toReal⁻¹ = p.toReal⁻¹ - θ / d := by
      rwa [← ENNReal.toReal_inv]
    have hpq_nn : pnn ≤ qnn := by
      rw [← ENNReal.coe_le_coe, hp_coe, hq_coe]
      exact hpq.le
    have hqr_crit : (qnn : ℝ) ≤ sobolevCriticalExponent d pnn := by
      rw [sobolevCriticalExponent_of_ne (by simpa [hpnn_real] using hsub.ne), hqnn_real, hpnn_real]
      have hdiff_pos : 0 < (d : ℝ) - p.toReal := sub_pos.mpr hsub
      have hq_pos : 0 < q.toReal := hpr0.trans (ENNReal.toReal_strict_mono hq_top hpq)
      have hq_inv_gt : ((d : ℝ) - p.toReal) / ((d : ℝ) * p.toReal) < q.toReal⁻¹ := by
        rw [hq_inv]
        have h1 : θ / d < 1 / d := div_lt_div_of_pos_right hθ1 hd0
        have h2 : p.toReal⁻¹ - 1 / d = ((d : ℝ) - p.toReal) / ((d : ℝ) * p.toReal) := by
          field_simp [hd0.ne', hpr0.ne']
        linarith
      have hmul : q.toReal * ((d : ℝ) - p.toReal) ≤ (d : ℝ) * p.toReal := by
        have h1 := mul_le_mul_of_nonneg_right hq_inv_gt.le hq_pos.le
        rw [inv_mul_cancel₀ hq_pos.ne', div_mul_eq_mul_div, div_le_one (mul_pos hd0 hpr0)] at h1
        linarith
      exact (le_div_iff₀ hdiff_pos).mpr hmul
    have hgn_exp : gagliardoNirenbergExponent d qnn pnn pnn = θ := by
      rw [hqnn_real, hpnn_real]
      exact gagliardoNirenbergExponent_self_eq_theta hdim hpr1
        (hpr0.trans (ENNReal.toReal_strict_mono hq_top hpq)).ne' hq_inv
    have hCpos : 0 < (eLpNormLESNormFDerivOfEqInnerConst μ pnn : ℝ) :=
      mod_cast eLpNormLESNormFDerivOfEqInnerConst_pos μ hp1_nn (by simpa [hpnn_real] using hsub)
    refine ⟨(eLpNormLESNormFDerivOfEqInnerConst μ pnn : ℝ) ^ θ,
      Real.rpow_pos_of_pos hCpos θ, fun {u} hu huc ↦ ?_⟩
    have hmem : MemLp u pnn μ := hu.continuous.memLp_of_hasCompactSupport huc
    have hgn := eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg μ hu hmem hp1_nn
      (by simpa [hpnn_real] using hsub) hp0_nn hpq_nn hqr_crit
    rw [hgn_exp, hp_coe, hq_coe] at hgn
    refine hgn.trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_pos hCpos, ENNReal.ofReal_coe_nnreal]
  · have hq_top : q ≠ ∞ := q_ne_top_of_toReal_le_dim hdim hp1 hp_top hθ1 hrel hcrit.le
    set qnn : ℝ≥0 := q.toNNReal
    have hq_coe : (qnn : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
    have hqnn_real : (qnn : ℝ) = q.toReal := by rw [← hq_coe, ENNReal.coe_toReal]
    have hd2 : 2 ≤ d := by
      have h1d : (1 : ℝ) < d := hcrit ▸ hpr1
      exact_mod_cast h1d
    have hp_nn_eq : pnn = (d : ℝ≥0) := NNReal.eq (by simpa [hpnn_real] using hcrit)
    have hp_eq_d : p = d := by rw [← hp_coe, hp_nn_eq, ENNReal.coe_natCast]
    have hdq : (d : ℝ≥0) < qnn := by
      rw [← hp_nn_eq, ← ENNReal.coe_lt_coe, hp_coe, hq_coe]
      exact hpq
    have hq_inv : q.toReal⁻¹ = (d : ℝ)⁻¹ - θ / d := by
      rwa [ENNReal.toReal_inv, hcrit] at hrel
    have hθ_eq : 1 - (d : ℝ) / (qnn : ℝ) = θ := by
      rw [hqnn_real]
      have hq_pos : 0 < q.toReal := hpr0.trans (ENNReal.toReal_strict_mono hq_top hpq)
      field_simp [hd0.ne', hq_pos.ne'] at hq_inv ⊢
      linarith
    have h1θ_eq : (d : ℝ) / (qnn : ℝ) = 1 - θ := by linarith
    obtain ⟨C, hC, hcrit_bnd⟩ :=
      exists_pos_eLpNorm_le_of_hasCompactSupport_critical μ hd2 rfl hdq
    refine ⟨C, hC, fun {u} hu huc ↦ ?_⟩
    have hbnd := hcrit_bnd hu huc
    rw [hq_coe, ← hp_eq_d, hθ_eq, h1θ_eq] at hbnd
    exact hbnd
  · obtain ⟨C_top, hC_top_pos, htop⟩ :=
      exists_pos_eLpNorm_top_le_of_contDiff μ hdim hp1 hp_top hsup
    set θ_top : ℝ := (d : ℝ) / p.toReal
    have hθ_top0 : 0 < θ_top := div_pos hd0 hpr0
    have hθ_top1 : θ_top < 1 := (div_lt_one hpr0).mpr hsup
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [ENNReal.inv_top, ENNReal.toReal_zero, eq_comm, sub_eq_zero] at hrel
      have hθ_eq : θ = θ_top := by
        dsimp [θ_top]
        field_simp [hd0.ne', hpr0.ne'] at hrel ⊢
        linarith
      subst hθ_eq
      exact ⟨C_top, hC_top_pos, fun {u} hu huc ↦
        htop hu ((hu.continuous.memLp_of_hasCompactSupport huc))⟩
    · have hq_inv : q.toReal⁻¹ = p.toReal⁻¹ - θ / d := by
        rwa [← ENNReal.toReal_inv]
      have hq_pos : 0 < q.toReal := hpr0.trans (ENNReal.toReal_strict_mono hq_top hpq)
      set β : ℝ := θ / θ_top
      have hβ0 : 0 ≤ β := (div_pos hθ0 hθ_top0).le
      have hβ1 : β ≤ 1 := by
        have hθ_lt : θ < θ_top := by
          have h1 : θ / d < p.toReal⁻¹ := by linarith [inv_pos.mpr hq_pos]
          calc θ = (θ / d) * d := (div_mul_cancel₀ _ hd0.ne').symm
            _ < p.toReal⁻¹ * d := mul_lt_mul_of_pos_right h1 hd0
            _ = θ_top := inv_mul_eq_div _ _
        exact (div_le_one hθ_top0).mpr hθ_lt.le
      have hq_interp : q⁻¹ = ENNReal.ofReal (1 - β) * p⁻¹ + ENNReal.ofReal β * ∞⁻¹ := by
        rw [ENNReal.inv_top, mul_zero, add_zero]
        have h1β : (1 - β) * p.toReal⁻¹ = q.toReal⁻¹ := by
          dsimp [β, θ_top]
          rw [hq_inv]
          field_simp [hd0.ne', hpr0.ne']
        have hq0 : q ≠ 0 := (zero_lt_one.trans (lt_trans hp1 hpq)).ne'
        have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq0),
          ENNReal.toReal_inv, ← h1β, ENNReal.ofReal_mul (sub_nonneg.mpr hβ1),
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0), ENNReal.toReal_inv]
      have hβ_id : β * θ_top = θ := div_mul_cancel₀ θ hθ_top0.ne'
      have h1β_id : 1 - β + β * (1 - θ_top) = 1 - θ := by linarith
      refine ⟨C_top ^ β, Real.rpow_pos_of_pos hC_top_pos β, fun {u} hu huc ↦ ?_⟩
      have hmem : MemLp u p μ := hu.continuous.memLp_of_hasCompactSupport huc
      calc eLpNorm u q μ
          ≤ eLpNorm u p μ ^ (1 - β) * eLpNorm u ∞ μ ^ β :=
            eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hβ0, hβ1⟩ hq_interp
        _ ≤ eLpNorm u p μ ^ (1 - β) *
              (ENNReal.ofReal C_top * eLpNorm u p μ ^ (1 - θ_top) *
                eLpNorm (fderiv ℝ u) p μ ^ θ_top) ^ β := by
            gcongr
            exact htop hu hmem
        _ = ENNReal.ofReal (C_top ^ β) * eLpNorm u p μ ^ (1 - θ) *
              eLpNorm (fderiv ℝ u) p μ ^ θ :=
            ennreal_interp_combine hC_top_pos.le hβ0 hβ1 (sub_nonneg.mpr hθ_top1.le)
              (by linarith) (by linarith) (eLpNorm u p μ) (eLpNorm (fderiv ℝ u) p μ)

end CompactSupportUnified

/-! ### Extension to `W^{1,p}(E)` via Test Function Density -/

section SobolevSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma eLpNorm_lp_top_lt_top {G : Type*} [NormedAddCommGroup G] {μ : Measure E}
    {p : ℝ≥0∞} (f : Lp G p (μ.restrict ((⊤ : Opens E) : Set E))) :
    eLpNorm (f : E → G) p μ < ∞ := by
  have htop : μ.restrict ((⊤ : Opens E) : Set E) = μ := by simp [Opens.coe_top]
  exact (congrArg (fun ν : Measure E ↦ eLpNorm (f : E → G) p ν) htop).symm.trans_lt
    (Lp.eLpNorm_lt_top f)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma enorm_lp_top_eq {G : Type*} [NormedAddCommGroup G] {μ : Measure E}
    {p : ℝ≥0∞} (f : Lp G p (μ.restrict ((⊤ : Opens E) : Set E))) :
    ‖f‖ₑ = eLpNorm (f : E → G) p μ := by
  have htop : μ.restrict ((⊤ : Opens E) : Set E) = μ := by simp [Opens.coe_top]
  exact (Lp.eNorm_def f).trans
    (congrArg (fun ν : Measure E ↦ eLpNorm (f : E → G) p ν) htop)

private lemma eLpNorm_fderiv_testFunction_eq_enorm_gradient {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓((⊤ : Opens E), ℝ)) :
    eLpNorm (fderiv ℝ (φ : E → ℝ)) p μ = ‖W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ p φ)‖ₑ := by
  rw [W1p.gradient_ofTestFunctionₗ, enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]

private lemma eLpNorm_testFunction_eq_enorm_value {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : 𝓓((⊤ : Opens E), ℝ)) :
    eLpNorm (φ : E → ℝ) p μ = ‖W1p.value (W1p.ofTestFunctionₗ μ ⊤ p φ)‖ₑ := by
  rw [W1p.value_ofTestFunctionₗ, enorm_testFunctionLp_eq_eLpNorm]

private lemma W1p.exists_pos_eLpNorm_le_gagliardoNirenberg_of_isAddHaarMeasure
    (μ : Measure E) [μ.IsAddHaarMeasure] (hdim : 0 < Module.finrank ℝ E)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] {θ : ℝ}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpq : p < q) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : q⁻¹.toReal = p.toReal⁻¹ - θ / Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p μ ⊤ p,
      MemLp (W1p.value u : E → ℝ) q μ ∧
      eLpNorm (W1p.value u : E → ℝ) q μ ≤
        ENNReal.ofReal C * eLpNorm (W1p.value u : E → ℝ) p μ ^ (1 - θ) *
          eLpNorm (W1p.gradient u : E → E) p μ ^ θ := by
  obtain ⟨C, hC, hcpt⟩ := exists_pos_eLpNorm_le_gagliardoNirenberg_of_hasCompactSupport μ
    hdim hp1 hp_top hpq hθ0 hθ1 hrel
  refine ⟨C, hC, fun u ↦ ?_⟩
  set T := W1p.ofTestFunctionₗ μ ⊤ p
  obtain ⟨v, hvmem, hvlim⟩ := mem_closure_iff_seq_limit.1
    (W1p.denseRange_ofTestFunctionₗ_top (mu := μ) hp_top u)
  choose φ hφ using hvmem
  have hlim : Tendsto (fun k ↦ T (φ k)) atTop (𝓝 u) :=
    hvlim.congr fun k ↦ (hφ k).symm
  have hval_lim : Tendsto (fun k ↦ W1p.value (T (φ k))) atTop (𝓝 (W1p.value u)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto u).comp hlim
  have hgrad_lim : Tendsto (fun k ↦ W1p.gradient (T (φ k))) atTop (𝓝 (W1p.gradient u)) := by
    simpa only [Function.comp_def, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.tendsto u).comp hlim
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  have htop : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
    simp only [Opens.coe_top, Measure.restrict_univ]
  have hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (φ (ns k) : E → ℝ) x) atTop (𝓝 (W1p.value u x)) := by
    have hns' : ∀ᵐ x ∂μ, Tendsto (fun k ↦ W1p.value (T (φ (ns k))) x) atTop (𝓝 (W1p.value u x)) :=
      hns.filter_mono (ae_mono htop.ge)
    have hval_ae : ∀ᵐ x ∂μ, ∀ k, W1p.value (T (φ k)) x = φ k x :=
      ae_all_iff.mpr fun k ↦ W1p.value_ofTestFunctionₗ_top_ae (φ k)
    filter_upwards [hns', hval_ae] with x hx hvx
    simpa only [hvx] using hx
  have hu_meas : AEStronglyMeasurable (W1p.value u : E → ℝ) μ :=
    (Lp.aestronglyMeasurable (W1p.value u)).mono_measure htop.ge
  have hrhs_lim :
      Tendsto (fun k ↦ ENNReal.ofReal C *
          ‖W1p.value (T (φ (ns k)))‖ₑ ^ (1 - θ) *
          ‖W1p.gradient (T (φ (ns k)))‖ₑ ^ θ)
        atTop
        (𝓝 (ENNReal.ofReal C * ‖W1p.value u‖ₑ ^ (1 - θ) * ‖W1p.gradient u‖ₑ ^ θ)) := by
    have h1 : Tendsto (fun k ↦ ‖W1p.value (T (φ (ns k)))‖ₑ ^ (1 - θ)) atTop
        (𝓝 (‖W1p.value u‖ₑ ^ (1 - θ))) :=
      (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        ((continuous_eNorm.tendsto _).comp (hval_lim.comp hmono.tendsto_atTop)))
    have h2 : Tendsto (fun k ↦ ‖W1p.gradient (T (φ (ns k)))‖ₑ ^ θ) atTop
        (𝓝 (‖W1p.gradient u‖ₑ ^ θ)) :=
      (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        ((continuous_eNorm.tendsto _).comp (hgrad_lim.comp hmono.tendsto_atTop)))
    have hpre_nt : ENNReal.ofReal C * ‖W1p.value u‖ₑ ^ (1 - θ) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le) eNorm_ne_top)
    have h2_nt : ‖W1p.gradient u‖ₑ ^ θ ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hθ0.le eNorm_ne_top
    exact ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr h2_nt) h2 (Or.inr hpre_nt)
  have hle_enorm : eLpNorm (W1p.value u : E → ℝ) q μ ≤
      ENNReal.ofReal C * ‖W1p.value u‖ₑ ^ (1 - θ) * ‖W1p.gradient u‖ₑ ^ θ := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (φ (ns k)).continuous.aestronglyMeasurable) _ hu_meas hae).trans ?_
    refine (liminf_le_liminf (.of_forall fun k ↦ ?_)).trans_eq hrhs_lim.liminf_eq
    have hφ_cd : ContDiff ℝ 1 (φ (ns k) : E → ℝ) := (φ (ns k)).contDiff.of_le (by simp)
    refine (hcpt hφ_cd (φ (ns k)).hasCompactSupport).trans_eq ?_
    rw [eLpNorm_testFunction_eq_enorm_value, eLpNorm_fderiv_testFunction_eq_enorm_gradient]
  have hle : eLpNorm (W1p.value u : E → ℝ) q μ ≤
      ENNReal.ofReal C * eLpNorm (W1p.value u : E → ℝ) p μ ^ (1 - θ) *
        eLpNorm (W1p.gradient u : E → E) p μ ^ θ := by
    simpa only [enorm_lp_top_eq] using hle_enorm
  have hrhs_lt : ENNReal.ofReal C * eLpNorm (W1p.value u : E → ℝ) p μ ^ (1 - θ) *
      eLpNorm (W1p.gradient u : E → E) p μ ^ θ < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ1.le)
        (eLpNorm_lp_top_lt_top (W1p.value u)).ne))
      (ENNReal.rpow_lt_top_of_nonneg hθ0.le (eLpNorm_lp_top_lt_top (W1p.gradient u)).ne)
  exact ⟨memLp_iff.mpr (hle.trans_lt hrhs_lt), hle⟩

/-- **Unified whole-space Gagliardo--Nirenberg inequality on `W^{1,p}` (`eLpNorm` form).**
On any finite-dimensional real inner product space `E` of positive dimension `d = finrank ℝ E`,
for all exponents `1 < p < q ≤ ∞` and `0 < θ < 1` satisfying `q⁻¹.toReal = p.toReal⁻¹ - θ / d`,
there exists `C > 0` such that every `u : W1p volume ⊤ p` satisfies `MemLp (W1p.value u) q volume`
and
`eLpNorm (W1p.value u) q volume ≤ ENNReal.ofReal C * eLpNorm (W1p.value u) p volume ^ (1 - θ) *`
`eLpNorm (W1p.gradient u) p volume ^ θ`. -/
theorem W1p.exists_pos_eLpNorm_le_gagliardoNirenberg
    (hdim : 0 < Module.finrank ℝ E) {p q : ℝ≥0∞} [Fact (1 ≤ p)] {θ : ℝ}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpq : p < q) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : q⁻¹.toReal = p.toReal⁻¹ - θ / Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume ⊤ p,
      MemLp (W1p.value u : E → ℝ) q volume ∧
      eLpNorm (W1p.value u : E → ℝ) q volume ≤
        ENNReal.ofReal C * eLpNorm (W1p.value u : E → ℝ) p volume ^ (1 - θ) *
          eLpNorm (W1p.gradient u : E → E) p volume ^ θ :=
  W1p.exists_pos_eLpNorm_le_gagliardoNirenberg_of_isAddHaarMeasure volume
    hdim hp1 hp_top hpq hθ0 hθ1 hrel

/-- **Unified whole-space Gagliardo--Nirenberg inequality on `W^{1,p}` (`.toReal` norm form).**
Under the hypotheses of `PaperLib.Sobolev.W1p.exists_pos_eLpNorm_le_gagliardoNirenberg`, there
exists `C > 0` such that every `u : W1p volume ⊤ p` satisfies `MemLp (W1p.value u) q volume` and
`(eLpNorm (W1p.value u) q volume).toReal ≤ C * ‖W1p.value u‖ ^ (1 - θ) * ‖W1p.gradient u‖ ^ θ`. -/
theorem W1p.exists_pos_toReal_eLpNorm_le_gagliardoNirenberg
    (hdim : 0 < Module.finrank ℝ E) {p q : ℝ≥0∞} [Fact (1 ≤ p)] {θ : ℝ}
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpq : p < q) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : q⁻¹.toReal = p.toReal⁻¹ - θ / Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume ⊤ p,
      MemLp (W1p.value u : E → ℝ) q volume ∧
      (eLpNorm (W1p.value u : E → ℝ) q volume).toReal ≤
        C * ‖W1p.value u‖ ^ (1 - θ) * ‖W1p.gradient u‖ ^ θ := by
  obtain ⟨C, hC, hgn⟩ := W1p.exists_pos_eLpNorm_le_gagliardoNirenberg
    (E := E) hdim hp1 hp_top hpq hθ0 hθ1 hrel
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hgn u
  have hrhs_ne : ENNReal.ofReal C * eLpNorm (W1p.value u : E → ℝ) p volume ^ (1 - θ) *
      eLpNorm (W1p.gradient u : E → E) p volume ^ θ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le)
        (eLpNorm_lp_top_lt_top (W1p.value u)).ne))
      (ENNReal.rpow_ne_top_of_nonneg hθ0.le (eLpNorm_lp_top_lt_top (W1p.gradient u)).ne)
  have hr := ENNReal.toReal_mono hrhs_ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← enorm_lp_top_eq (W1p.value u),
    ← enorm_lp_top_eq (W1p.gradient u), toReal_eNorm, toReal_eNorm] at hr
  exact ⟨hmem, hr⟩

/-- **Finite-`q` specialization of
`PaperLib.Sobolev.W1p.exists_pos_eLpNorm_le_gagliardoNirenberg`** for `1 < p < q < ∞` with real
reciprocal relation `q.toReal⁻¹ = p.toReal⁻¹ - θ / finrank ℝ E`. -/
theorem W1p.exists_pos_eLpNorm_le_gagliardoNirenberg_real
    (hdim : 0 < Module.finrank ℝ E) {p q : ℝ≥0∞} [Fact (1 ≤ p)] {θ : ℝ}
    (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ∞) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : q.toReal⁻¹ = p.toReal⁻¹ - θ / Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume ⊤ p,
      MemLp (W1p.value u : E → ℝ) q volume ∧
      eLpNorm (W1p.value u : E → ℝ) q volume ≤
        ENNReal.ofReal C * eLpNorm (W1p.value u : E → ℝ) p volume ^ (1 - θ) *
          eLpNorm (W1p.gradient u : E → E) p volume ^ θ :=
  W1p.exists_pos_eLpNorm_le_gagliardoNirenberg hdim hp1
    (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne hpq hθ0 hθ1
    (by rwa [ENNReal.toReal_inv])

/-- **Finite-`q` `.toReal` specialization of
`PaperLib.Sobolev.W1p.exists_pos_toReal_eLpNorm_le_gagliardoNirenberg`** for `1 < p < q < ∞` with
real reciprocal relation `q.toReal⁻¹ = p.toReal⁻¹ - θ / finrank ℝ E`. -/
theorem W1p.exists_pos_toReal_eLpNorm_le_gagliardoNirenberg_real
    (hdim : 0 < Module.finrank ℝ E) {p q : ℝ≥0∞} [Fact (1 ≤ p)] {θ : ℝ}
    (hp1 : 1 < p) (hpq : p < q) (hq_top : q ≠ ∞) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrel : q.toReal⁻¹ = p.toReal⁻¹ - θ / Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume ⊤ p,
      MemLp (W1p.value u : E → ℝ) q volume ∧
      (eLpNorm (W1p.value u : E → ℝ) q volume).toReal ≤
        C * ‖W1p.value u‖ ^ (1 - θ) * ‖W1p.gradient u‖ ^ θ :=
  W1p.exists_pos_toReal_eLpNorm_le_gagliardoNirenberg hdim hp1
    (lt_trans hpq (lt_top_iff_ne_top.mpr hq_top)).ne hpq hθ0 hθ1
    (by rwa [ENNReal.toReal_inv])

end SobolevSpace

end PaperLib.Sobolev
