module

public import PaperLib.Analysis.VariableExponent.RoughFractionalIntegral

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Rough Fractional Integral (Rough Riesz Potential) Boundedness on Variable Lebesgue Spaces

This module proves variable-exponent $L^{p_1(\cdot)}(\mathbb{R}^n) \to L^{p_2(\cdot)}(\mathbb{R}^n)$
boundedness of the rough fractional integral operator `MeasureTheory.eRoughRieszPotential`
$$I_{|\Omega|, \theta}(f)(x) = \int_{\mathbb{R}^n}
  \frac{|\Omega(x - y)|}{\lVert x - y \rVert^{n - \theta}} \lVert f(y) \rVert \, dy$$
on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), together with its real Luxemburg-norm, `MemVarLp`,
Bochner-integral, and worked-example corollaries:

1. **Variable-exponent rough Riesz potential boundedness**: if $n \ge 1$, $0 < \theta$, $1 < s$,
   $p_1 \in \mathcal{P}^{\log}(\mathbb{R}^n)$ satisfies $1 < (p_1)_-$, $(p_1)_+ < n / \theta$,
   $(p_1')_+ < s$, and $1 / p_2(x) = 1 / p_1(x) - \theta / n$ everywhere on $\mathbb{R}^n$, then
   there exists a constant $C > 0$ depending only on $(n, \theta, s, p_1, p_2)$ such that for every
   degree-zero homogeneous kernel $\Omega \in L^s(S^{n-1})$ and every function
   $f \colon \mathbb{R}^n \to F$ with $\lVert f(\cdot) \rVert$ Lebesgue-a.e. measurable,
   $$\lVert I_{|\Omega|, \theta}(f) \rVert_{L^{p_2(\cdot)}(\mathbb{R}^n)}
     \le C \, \lVert \Omega \rVert_{L^s(S^{n-1})}
         \lVert f \rVert_{L^{p_1(\cdot)}(\mathbb{R}^n)}$$
   (`exists_enormVarLpNorm_eRoughRieszPotential_le`, `exists_varLpNorm_eRoughRieszPotential_le`,
   `MemVarLp.eRoughRieszPotential`), as well as the corresponding Bochner-integral bound
   (`exists_eVarLpNorm_integral_roughRiesz_le`).
2. **Worked example (coordinate rough kernel and radial log-Hölder exponent)**: explicit
   instantiation on the normalized coordinate rough kernel `coordRoughKernel n i` and the
   non-constant radial log-Hölder exponent `radialLogHolderVarExp c ε` whenever $1 < c$,
   $0 < \varepsilon$, $c + \varepsilon < n / \theta$, and $c / (c - 1) < s$
   (`exists_enormVarLpNorm_eRoughRieszPotential_coordRoughKernel_radialLogHolder`).

## Main declarations

* `MeasureTheory.exists_enormVarLpNorm_eRoughRieszPotential_le`,
  `MeasureTheory.exists_varLpNorm_eRoughRieszPotential_le`,
  `MeasureTheory.MemVarLp.eRoughRieszPotential`,
  `MeasureTheory.exists_eVarLpNorm_integral_roughRiesz_le`: variable-exponent boundedness of
  extended-nonnegative and Bochner rough fractional integral operators on $\mathbb{R}^n$.
* `MeasureTheory.exists_enormVarLpNorm_eRoughRieszPotential_coordRoughKernel_radialLogHolder`:
  worked example for `coordRoughKernel n i` and `radialLogHolderVarExp c ε`.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Auxiliary Sobolev-Exponent and Exterior Rough-Kernel Lemmas -/

section Helpers

private noncomputable def roughTailKernel {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  if 1 ≤ ‖z‖ then ‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ else 0

private lemma nontrivial_euclideanSpace {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)

private lemma enorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]

private lemma rieszKer_le_of_le {E : Type*} [SeminormedAddCommGroup E] {x y : E} {ρ θ d : ℝ}
    (hρ : 0 < ρ) (hθd : θ ≤ d) (hxy : ρ ≤ ‖x - y‖) :
    ‖x - y‖ₑ ^ (θ - d) ≤ ENNReal.ofReal (ρ ^ (θ - d)) := by
  rw [← ENNReal.ofReal_rpow_of_pos hρ, show θ - d = -(d - θ) by ring, enorm_eq_ofReal_norm,
    ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hxy) (sub_nonneg.mpr hθd))

private lemma add_add_rpow_le_three_pow (a b c : ℝ≥0∞) {p pmax : ℝ}
    (hp0 : 0 ≤ p) (hpmax : p ≤ pmax) :
    (a + b + c) ^ p ≤ (3 : ℝ≥0∞) ^ pmax * (a ^ p + b ^ p + c ^ p) := by
  set m : ℝ≥0∞ := max a (max b c)
  have hle : a + b + c ≤ 3 * m := by
    rw [show (3 : ℝ≥0∞) * m = m + m + m by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]]
    exact add_le_add (add_le_add (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hm : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
    rcases le_total a (max b c) with h1 | h1
    · rw [show m = max b c from max_eq_right h1]
      rcases le_total b c with h2 | h2
      · rw [max_eq_right h2]; exact le_add_self
      · rw [max_eq_left h2]; exact le_add_self.trans le_self_add
    · rw [show m = a from max_eq_left h1]; exact le_self_add.trans le_self_add
  calc
    (a + b + c) ^ p ≤ (3 * m) ^ p := ENNReal.rpow_le_rpow hle hp0
    _ = (3 : ℝ≥0∞) ^ p * m ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0
    _ ≤ (3 : ℝ≥0∞) ^ pmax * (a ^ p + b ^ p + c ^ p) :=
        mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hpmax) hm

private lemma rough_sobolev_varExp_props {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    θ < (n : ℝ) ∧
      (θ / (n : ℝ)) * varExpMax volume p₁ < 1 ∧
      IsGlobalLogHolderVarExp volume p₂ ∧
      1 < varExpMin volume p₂ ∧
      1 < s / (s - 1) ∧
      s / (s - 1) < varExpMin volume p₁ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hθn : θ < (n : ℝ) := (one_lt_div hθ).mp
    ((hmin₁.trans_le hp₁.isVariableExponent.varExpMin_le_varExpMax).trans hmax₁)
  have hθ_max : (θ / (n : ℝ)) * varExpMax volume p₁ < 1 := by
    have h1 := (lt_div_iff₀ hθ).mp hmax₁
    rw [div_mul_eq_mul_div, div_lt_one hn_pos]; linarith
  have hp₂ : IsGlobalLogHolderVarExp volume p₂ :=
    hp₁.of_inv_sub_const (by positivity) hθ_max hrel
  have hmin₂ : 1 < varExpMin volume p₂ := by
    refine hmin₁.trans_le ((hp₂.isVariableExponent.le_varExpMin_iff).mpr
      (Eventually.of_forall fun x ↦ ?_))
    have hp₁x : 0 < p₁ x := zero_lt_one.trans_le (hp₁.one_le_apply x)
    have hp₂x : 0 < p₂ x := zero_lt_one.trans_le (hp₂.one_le_apply x)
    have hinv : 1 / p₂ x ≤ 1 / p₁ x := by rw [hrel x]; linarith [div_pos hθ hn_pos]
    exact (hp₁.varExpMin_le_apply x).trans ((one_div_le_one_div hp₂x hp₁x).mp hinv)
  have hs'1 : 1 < s / (s - 1) := (one_lt_div (sub_pos.mpr hs)).mpr (by linarith)
  have hs'_lt : s / (s - 1) < varExpMin volume p₁ := by
    have hconj_max : varExpMin volume p₁ / (varExpMin volume p₁ - 1) < s := by
      rwa [← varExpMax_conjVarExp hp₁.isVariableExponent hmin₁]
    have hm := (div_lt_iff₀ (sub_pos.mpr hmin₁)).mp hconj_max
    exact (div_lt_iff₀ (sub_pos.mpr hs)).mpr (by nlinarith)
  exact ⟨hθn, hθ_max, hp₂, hmin₂, hs'1, hs'_lt⟩

private lemma conj_lt_and_mul_gt_of_between {n : ℕ} [NeZero n] {θ s p : ℝ}
    (hθ : 0 < θ) (hs : 1 < s) (hsp : s / (s - 1) < p) (hp : p < (n : ℝ) / θ) :
    (p / (p - 1)).HolderConjugate p ∧
      0 < p / (p - 1) ∧
      p / (p - 1) < s ∧
      (n : ℝ) < ((n : ℝ) - θ) * (p / (p - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs0 : 0 < s := zero_lt_one.trans hs
  set s' : ℝ := s / (s - 1)
  have hs'1 : 1 < s' := (one_lt_div (sub_pos.mpr hs)).mpr (by linarith)
  have hs'0 : 0 < s' := zero_lt_one.trans hs'1
  have hp1 : 1 < p := hs'1.trans hsp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'_conj : p'.HolderConjugate p := (Real.holderConjugate_iff.mpr
    ⟨hp1, by dsimp only [p']; field_simp [(sub_pos.mpr hp1).ne']; ring⟩).symm
  have hp'0 : 0 < p' := hp'_conj.pos
  have hp_inv : 1 / p' + 1 / p = 1 := by simpa only [one_div] using hp'_conj.inv_add_inv_eq_one
  have hp'_lt_s : p' < s := by
    have h1 : 1 / p < 1 / s' := one_div_lt_one_div_of_lt hs'0 hsp
    have hs_inv : 1 / s + 1 / s' = 1 := by
      dsimp only [s']; field_simp [(sub_pos.mpr hs).ne', hs0.ne']; ring
    exact (one_div_lt_one_div hs0 hp'0).mp (by linarith)
  have hnt_p' : (n : ℝ) < ((n : ℝ) - θ) * p' := by
    have hθp : p * θ < (n : ℝ) := (lt_div_iff₀ hθ).mp hp
    have h1 : θ / (n : ℝ) < 1 / p := (div_lt_div_iff₀ hn_pos hp0).mpr (by linarith)
    have h2 : 1 / p' < ((n : ℝ) - θ) / (n : ℝ) := by rw [sub_div, div_self hn_pos.ne']; linarith
    linarith [(div_lt_div_iff₀ hp'0 hn_pos).mp h2]
  exact ⟨hp'_conj, hp'0, hp'_lt_s, hnt_p'⟩

private lemma roughTailKernel_eq_indicator {n : ℕ} (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    roughTailKernel Ω θ =
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ).indicator
        (fun z ↦ ‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) := by
  ext z
  have hmem : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ↔ 1 ≤ ‖z‖ := by
    simp [Metric.mem_ball, dist_zero_right]
  by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
  · simp [roughTailKernel, hz, hmem.mp hz]
  · simp [roughTailKernel, hz, mt hmem.mpr hz]

private lemma aemeasurable_roughTailKernel {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume) (θ : ℝ) :
    AEMeasurable (roughTailKernel Ω θ) volume := by
  rw [roughTailKernel_eq_indicator]
  exact (((continuous_eNorm.measurable.pow_const _).aemeasurable.mul hΩ).indicator
    measurableSet_ball.compl)

private lemma setLIntegral_compl_ball_eq_roughTailKernel {n : ℕ}
    (Ω : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y =
      ∫⁻ y, roughTailKernel Ω θ (x - y) * u y := by
  rw [← lintegral_indicator measurableSet_ball.compl]
  refine lintegral_congr fun y ↦ ?_
  have hmem : y ∈ (Metric.ball x 1)ᶜ ↔ 1 ≤ ‖x - y‖ := by
    simp [Metric.mem_ball, dist_comm, dist_eq_norm]
  by_cases hy : y ∈ (Metric.ball x 1)ᶜ
  · simp [roughTailKernel, hy, hmem.mp hy]
  · simp [roughTailKernel, hy, mt hmem.mpr hy]

private lemma measurable_conv_roughTailKernel {n : ℕ} {Ω : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume) (θ : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    Measurable (fun x ↦ ∫⁻ y, roughTailKernel Ω θ (x - y) * u y) := by
  have hk := aemeasurable_roughTailKernel hΩ θ
  let k' := hk.mk (roughTailKernel Ω θ)
  have hfun : (fun x ↦ ∫⁻ y, roughTailKernel Ω θ (x - y) * u y) =
      fun x ↦ ∫⁻ y, k' (x - y) * u y := by
    funext x
    have hsub := (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin n)))
      x).quasiMeasurePreserving.ae_eq_comp hk.ae_eq_mk
    exact lintegral_congr_ae (hsub.mono fun y hy ↦ by
      simp only [Function.comp_apply] at hy; dsimp only; rw [hy])
  rw [hfun]
  exact ((hk.measurable_mk.comp continuous_sub.measurable).mul
    (hu.comp measurable_snd)).lintegral_prod_right'

private lemma lintegral_roughTailKernel_rpow_le {n : ℕ} [NeZero n] {θ s t : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hnt : (n : ℝ) < ((n : ℝ) - θ) * t)
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsHomogeneousDegZero Ω)
    (hMem : MemSphereLp s Ω) (hΩ1 : eSphereLpNorm s Ω ≤ 1) :
    ∫⁻ z, (roughTailKernel Ω θ z) ^ t ≤
      ENNReal.ofReal ((((n : ℝ) - θ) * t - (n : ℝ))⁻¹) *
        (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^
          (1 / t - 1 / s)) ^ t := by
  have hind : ∫⁻ z, (roughTailKernel Ω θ z) ^ t =
      ∫⁻ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
        (‖z‖ₑ ^ (θ - (n : ℝ)) * ‖Ω z‖ₑ) ^ t := by
    rw [← lintegral_indicator measurableSet_ball.compl, roughTailKernel_eq_indicator]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ
    · simp [hz]
    · simp [hz, ENNReal.zero_rpow_of_pos ht]
  rw [hind, setLIntegral_compl_ball_roughKernel_rpow_eq one_pos ht hnt hΩ hMem.1,
    Real.one_rpow, one_div]
  have hsph_eq : ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ω u‖ₑ ^ t
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = (eSphereLpNorm t Ω) ^ t := by
    rw [eSphereLpNorm_eq_lintegral_rpow ht hMem.1, ← ENNReal.rpow_mul,
      one_div_mul_cancel ht.ne', ENNReal.rpow_one]
  rw [hsph_eq]
  have hsph_le : eSphereLpNorm t Ω ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ) ^ (1 / t - 1 / s) :=
    (eSphereLpNorm_le_of_le ht hts Ω).trans ((mul_le_mul_right hΩ1 _).trans_eq (mul_one _))
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hsph_le ht.le) _

end Helpers

/-! ### 2. Three-Piece Hedberg–Diening Modular Estimate (`lem:varlp-rough-riesz-local`) -/

section ModularBound

private lemma setLIntegral_ball_roughKernel_mul_le {n : ℕ} [NeZero n] {s : ℝ}
    {p₁ : EuclideanSpace ℝ (Fin n) → ℝ} (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s) :
    ∃ C_ball : ℝ, 0 < C_ball ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
        IsHomogeneousDegZero Ω → MemSphereLp s Ω → eSphereLpNorm s Ω ≤ 1 →
        ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          AEMeasurable u volume → enormVarLpNorm p₁ u volume ≤ 1 →
          ∀ (x : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
            ∫⁻ y in Metric.ball x R, ‖Ω (x - y)‖ₑ * u y ≤
              ENNReal.ofReal C_ball * eVarLpNorm (conjVarExp p₁)
                ((Metric.ball x R).indicator
                  (1 : EuclideanSpace ℝ (Fin n) → ℝ)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hs0 : 0 < s := zero_lt_one.trans hs
  set rp₁ : ℝ := 1 + 1 / varExpMin volume p₁ - 1 / varExpMax volume p₁
  have hrp₁_pos : 0 < rp₁ := by
    have := one_div_le_one_div_of_le (zero_lt_one.trans hmin₁)
      hp₁.isVariableExponent.varExpMin_le_varExpMax
    dsimp only [rp₁]; linarith
  have hp₁' : IsGlobalLogHolderVarExp volume (conjVarExp p₁) := hp₁.conjVarExp hmin₁
  obtain ⟨c₁_ns, c₂_ns, hc₁_ns_pos, hc₁₂_ns, hns⟩ :=
    exists_eVarLpNorm_indicator_ball_nakaiSawano_equiv (μ := (volume : Measure E)) hp₁' hs_gt
  have hc₂_ns_pos : 0 < c₂_ns := hc₁_ns_pos.trans_le hc₁₂_ns
  set ω_n : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set C_ball : ℝ := rp₁ * 2 * c₂_ns * ω_n ^ (-(1 / s)) * ((n : ℝ)⁻¹) ^ (1 / s)
  have hC_pos : 0 < C_ball := by positivity
  refine ⟨C_ball, hC_pos, fun Ω hΩ hMem hΩ1 u hu hu1 x {R} hR ↦ ?_⟩
  set B : Set E := Metric.ball x R
  have hB_m : MeasurableSet B := measurableSet_ball
  set g : E → ℝ := B.indicator fun y ↦ Ω (x - y)
  have hg_m : AEStronglyMeasurable g volume :=
    ((hΩ.aestronglyMeasurable_volume hMem.1).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).indicator hB_m
  have hind_m : AEStronglyMeasurable (B.indicator (1 : E → ℝ)) volume :=
    aestronglyMeasurable_const.indicator hB_m
  have hrew : ∫⁻ y in B, ‖Ω (x - y)‖ₑ * u y = ∫⁻ y, u y * ‖g y‖ₑ := by
    rw [← lintegral_indicator hB_m]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B
    · simp only [g, indicator_of_mem hy, mul_comm]
    · simp only [g, indicator_of_notMem hy, eNorm_zero, mul_zero]
  have hhold : ∫⁻ y in B, ‖Ω (x - y)‖ₑ * u y ≤
      ENNReal.ofReal rp₁ * eVarLpNorm (conjVarExp p₁) g volume := by
    rw [hrew]
    have h := lintegral_mul_le_enormVarLpNorm_mul_conjVarExp hp₁.isVariableExponent hmin₁
      hu hg_m.eNorm
    rw [enormVarLpNorm_enorm, enormVarLpNorm_eq_eVarLpNorm] at h
    exact h.trans ((mul_le_mul_left (mul_le_mul_right hu1 _) _).trans_eq (by rw [mul_one]))
  have hg_prod : eVarLpNorm (conjVarExp p₁) g volume =
      enormVarLpNorm (conjVarExp p₁) (fun y ↦ ‖B.indicator (1 : E → ℝ) y‖ₑ * ‖g y‖ₑ) volume := by
    rw [← enormVarLpNorm_eq_eVarLpNorm]
    exact enormVarLpNorm_congr_enorm_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ B
      · simp [g, indicator_of_mem hy]
      · simp [g, indicator_of_notMem hy])
  have hmix : eVarLpNorm (conjVarExp p₁) g volume ≤
      2 * eVarLpNorm (nakaiSawanoExp (conjVarExp p₁) s) (B.indicator (1 : E → ℝ)) volume *
        eLpNorm g (ENNReal.ofReal s) volume := by
    rw [hg_prod]
    exact enormVarLpNorm_enorm_mul_le_nakaiSawanoExp_mul_eLpNorm hp₁'.isVariableExponent hs_gt
      hind_m g
  have hg_s : eLpNorm g (ENNReal.ofReal s) volume ≤
      ENNReal.ofReal ((R ^ n / (n : ℝ)) ^ (1 / s)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB_m.nullMeasurableSet,
      eLpNorm_ball_sub_eq x hR hs0 hΩ hMem.1]
    exact (mul_le_mul_right hΩ1 _).trans_eq (mul_one _)
  have hvol_B : (volume B) ^ (-(1 / s)) =
      ENNReal.ofReal ((R ^ n) ^ (-(1 / s)) * ω_n ^ (-(1 / s))) := by
    rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.mul_rpow (by positivity) hω_pos.le]
  have hcancel : ENNReal.ofReal ((R ^ n) ^ (-(1 / s)) * ω_n ^ (-(1 / s))) *
      ENNReal.ofReal ((R ^ n / (n : ℝ)) ^ (1 / s)) =
      ENNReal.ofReal (ω_n ^ (-(1 / s)) * ((n : ℝ)⁻¹) ^ (1 / s)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    rw [div_eq_mul_inv (R ^ n), Real.mul_rpow (by positivity) (by positivity)]
    have hRn : (R ^ n) ^ (-(1 / s)) * (R ^ n) ^ (1 / s) = 1 := by
      rw [← Real.rpow_add (pow_pos hR n), neg_add_cancel, Real.rpow_zero]
    calc
      (R ^ n) ^ (-(1 / s)) * ω_n ^ (-(1 / s)) * ((R ^ n) ^ (1 / s) * ((n : ℝ)⁻¹) ^ (1 / s))
        = ((R ^ n) ^ (-(1 / s)) * (R ^ n) ^ (1 / s)) *
            (ω_n ^ (-(1 / s)) * ((n : ℝ)⁻¹) ^ (1 / s)) := by ring
      _ = ω_n ^ (-(1 / s)) * ((n : ℝ)⁻¹) ^ (1 / s) := by rw [hRn, one_mul]
  have hns_B := (hns x hR).2
  calc
    ∫⁻ y in B, ‖Ω (x - y)‖ₑ * u y
      ≤ ENNReal.ofReal rp₁ * (2 * (ENNReal.ofReal c₂_ns * (volume B) ^ (-(1 / s)) *
          eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) volume) *
          ENNReal.ofReal ((R ^ n / (n : ℝ)) ^ (1 / s))) := by
        refine hhold.trans (mul_le_mul_right ?_ _)
        exact hmix.trans (mul_le_mul' (mul_le_mul_right hns_B 2) hg_s)
    _ = (ENNReal.ofReal rp₁ * ENNReal.ofReal 2 * ENNReal.ofReal c₂_ns *
          (ENNReal.ofReal ((R ^ n) ^ (-(1 / s)) * ω_n ^ (-(1 / s))) *
            ENNReal.ofReal ((R ^ n / (n : ℝ)) ^ (1 / s)))) *
          eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) volume := by
        rw [hvol_B, ENNReal.ofReal_ofNat]; ring
    _ = ENNReal.ofReal C_ball *
          eVarLpNorm (conjVarExp p₁) (B.indicator (1 : E → ℝ)) volume := by
        rw [hcancel, ← ENNReal.ofReal_mul hrp₁_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C_ball]; ring

private lemma annulus_shell_rpow_le {n : ℕ} {θ r δ p₁x p₂x q : ℝ} (k : ℕ)
    (hr : 0 < r) (hp₁x_gt1 : 1 < p₁x)
    (hconj_eq : 1 / q = 1 - 1 / p₁x)
    (hexp_eq : θ - (n : ℝ) / p₁x = -(n : ℝ) / p₂x)
    (hexp_le : -(n : ℝ) / p₂x ≤ -δ) :
    ((2 : ℝ) ^ k * r) ^ (θ - (n : ℝ)) * (((2 : ℝ) ^ (k + 1) * r) ^ n) ^ (1 / q) ≤
      (2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂x) * ((2 : ℝ) ^ (-δ)) ^ k := by
  set rk : ℝ := (2 : ℝ) ^ k * r
  set Rk : ℝ := (2 : ℝ) ^ (k + 1) * r
  have hrk_pos : 0 < rk := by positivity
  have hRk_eq : Rk = 2 * rk := by dsimp only [Rk, rk]; rw [pow_succ]; ring
  have h1 : (Rk ^ n) ^ (1 / q) =
      (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁x)) * rk ^ ((n : ℝ) - (n : ℝ) / p₁x) := by
    rw [hRk_eq, mul_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast rk n,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hrk_pos.le, hconj_eq]; congr 2; ring
  have h2pow : (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁x)) ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) n, div_nonneg zero_le_one (zero_lt_one.trans hp₁x_gt1).le]
  have h3 : rk ^ (θ - (n : ℝ)) * rk ^ ((n : ℝ) - (n : ℝ) / p₁x) =
      ((2 : ℝ) ^ k) ^ (-(n : ℝ) / p₂x) * r ^ (-(n : ℝ) / p₂x) := by
    rw [← Real.rpow_add hrk_pos, show θ - (n : ℝ) + ((n : ℝ) - (n : ℝ) / p₁x) =
      -(n : ℝ) / p₂x by linarith [hexp_eq]]
    dsimp only [rk]; rw [Real.mul_rpow (by positivity) hr.le]
  have h4 : ((2 : ℝ) ^ k) ^ (-(n : ℝ) / p₂x) ≤ ((2 : ℝ) ^ (-δ)) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hexp_le).trans_eq (by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul zero_le_two]; congr 1; ring)
  rw [h1]
  calc
    rk ^ (θ - (n : ℝ)) * ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁x)) * rk ^ ((n : ℝ) - (n : ℝ) / p₁x))
      = (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p₁x)) *
          (((2 : ℝ) ^ k) ^ (-(n : ℝ) / p₂x) * r ^ (-(n : ℝ) / p₂x)) := by rw [← h3]; ring
    _ ≤ (2 : ℝ) ^ n * (((2 : ℝ) ^ (-δ)) ^ k * r ^ (-(n : ℝ) / p₂x)) := by gcongr
    _ = (2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂x) * ((2 : ℝ) ^ (-δ)) ^ k := by ring

private lemma setLIntegral_annulus_roughRiesz_le {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ C_out : ℝ≥0∞, C_out ≠ ⊤ ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
        IsHomogeneousDegZero Ω → MemSphereLp s Ω → eSphereLpNorm s Ω ≤ 1 →
        ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          AEMeasurable u volume → enormVarLpNorm p₁ u volume ≤ 1 →
          ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r → r < 1 →
            ∫⁻ y in Metric.ball x 1 \ Metric.ball x r,
                ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
              C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hθn, _, _, _, _, _⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  have hpmax₁_pos : 0 < varExpMax volume p₁ :=
    (zero_lt_one.trans hmin₁).trans_le hp₁.isVariableExponent.varExpMin_le_varExpMax
  set δ : ℝ := (n : ℝ) / varExpMax volume p₁ - θ
  have hδ_pos : 0 < δ := by
    have h1 := (lt_div_iff₀ hθ).mp hmax₁
    dsimp only [δ]; rw [sub_pos, lt_div_iff₀ hpmax₁_pos]; linarith
  set σ : ℝ := (2 : ℝ) ^ (-δ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos two_pos _
  have hσ_lt1 : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hδ_pos)
  obtain ⟨C_ball, _, hball_bd⟩ :=
    setLIntegral_ball_roughKernel_mul_le hs hp₁ hmin₁ hs_gt
  set M₀ : ℝ := max 1 ((2 : ℝ) ^ n * (volume : Measure E).real (Metric.ball (0 : E) 1))
  have hp₁' : IsGlobalLogHolderVarExp volume (conjVarExp p₁) := hp₁.conjVarExp hmin₁
  obtain ⟨_, c₂', _, _, _, hsm⟩ := exists_eVarLpNorm_indicator_ball_equiv_of_le
    (μ := (volume : Measure E)) hp₁'.isVariableExponent hp₁'.isLocalLogHolder (le_max_left 1 M₀)
  set V₁ : ℝ≥0∞ := max 1 (volume (Metric.ball (0 : E) 1))
  set C_out : ℝ≥0∞ := ENNReal.ofReal C_ball * ENNReal.ofReal c₂' *
    ENNReal.ofReal ((2 : ℝ) ^ n) * V₁ * (1 - ENNReal.ofReal σ)⁻¹
  have hC_out_top : C_out ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (max_ne_top ENNReal.one_ne_top measure_ball_lt_top.ne))
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hσ_lt1)).ne')
  refine ⟨C_out, hC_out_top, fun Ω hΩ hMem hΩ1 u hu hu1 x {r} hr _ ↦ ?_⟩
  set A : ℕ → Set E := fun k ↦ if (2 : ℝ) ^ k * r < 1 then
    Metric.ball x ((2 : ℝ) ^ (k + 1) * r) \ Metric.ball x ((2 : ℝ) ^ k * r) else ∅
  have hcover : Metric.ball x 1 \ Metric.ball x r ⊆ ⋃ k : ℕ, A k := fun y hy ↦ by
    have hdy_lt1 : dist y x < 1 := by simpa [Metric.mem_ball] using hy.1
    have hr_le : r ≤ dist y x := not_lt.mp (by simpa [Metric.mem_ball] using hy.2)
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hr).mpr hr_le) one_lt_two
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    dsimp only [A]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (((le_div_iff₀ hr).mp hk1).trans_lt hdy_lt1)).elim]
    exact ⟨by simpa [Metric.mem_ball] using (div_lt_iff₀ hr).mp hk2,
      by simpa [Metric.mem_ball] using (le_div_iff₀ hr).mp hk1⟩
  have hp₁x_gt1 : 1 < p₁ x := hmin₁.trans_le (hp₁.varExpMin_le_apply x)
  have hexp_eq : θ - (n : ℝ) / p₁ x = -(n : ℝ) / p₂ x := by
    have := hrel x; field_simp [hn_pos.ne'] at this ⊢; linarith
  have hexp_le : -(n : ℝ) / p₂ x ≤ -δ := by
    rw [← hexp_eq]
    have := div_le_div_of_nonneg_left hn_pos.le (zero_lt_one.trans hp₁x_gt1)
      (hp₁.apply_le_varExpMax x)
    dsimp only [δ]; linarith
  have hterm : ∀ k : ℕ, ∫⁻ y in A k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
      (ENNReal.ofReal C_ball * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) * V₁ *
        ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x))) * (ENNReal.ofReal σ) ^ k := by
    intro k
    dsimp only [A]
    split_ifs with hk
    · set rk : ℝ := (2 : ℝ) ^ k * r
      set Rk : ℝ := (2 : ℝ) ^ (k + 1) * r
      have hrk_pos : 0 < rk := by positivity
      have hRk_pos : 0 < Rk := by positivity
      have hRk_lt2 : Rk < 2 := by dsimp only [Rk]; rw [pow_succ, mul_assoc]; linarith
      have hμRk_le : volume (Metric.ball x Rk) ≤ ENNReal.ofReal (max 1 M₀) := by
        rw [Measure.addHaar_ball_of_pos volume x hRk_pos, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hRk_pos.le hRk_lt2.le n) ENNReal.toReal_nonneg).trans
            (le_max_right _ _)).trans (le_max_right _ _))
      have hpt : ∀ y ∈ Metric.ball x Rk \ Metric.ball x rk,
          ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y ≤
            ENNReal.ofReal (rk ^ (θ - (n : ℝ))) * (‖Ω (x - y)‖ₑ * u y) := fun y hy ↦ by
        have hnot : ¬ dist y x < rk := by simpa [Metric.mem_ball, rk] using hy.2
        have hle : rk ≤ ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev] at hnot; linarith
        rw [mul_assoc]
        exact mul_le_mul_left (rieszKer_le_of_le hrk_pos hθn.le hle) _
      have hconj_eq : 1 / conjVarExp p₁ x = 1 - 1 / p₁ x := by
        linarith [one_div_add_one_div_conjVarExp hp₁x_gt1]
      have hconj_ge0 : 0 ≤ 1 / conjVarExp p₁ x := by
        rw [hconj_eq, sub_nonneg, div_le_one (zero_lt_one.trans hp₁x_gt1)]; exact hp₁x_gt1.le
      have hconj_le1 : 1 / conjVarExp p₁ x ≤ 1 := by
        rw [hconj_eq]; linarith [div_nonneg zero_le_one (zero_lt_one.trans hp₁x_gt1).le]
      have hvol_bd : (volume (Metric.ball x Rk)) ^ (1 / conjVarExp p₁ x) ≤
          ENNReal.ofReal ((Rk ^ n) ^ (1 / conjVarExp p₁ x)) * V₁ := by
        rw [Measure.addHaar_ball_of_pos volume x hRk_pos, finrank_euclideanSpace_fin,
          ENNReal.mul_rpow_of_nonneg _ _ hconj_ge0, ENNReal.ofReal_rpow_of_pos (by positivity)]
        refine mul_le_mul_right ?_ _
        rcases le_total (volume (Metric.ball (0 : E) 1)) 1 with h1 | h1
        · exact ((ENNReal.rpow_le_rpow h1 hconj_ge0).trans_eq (ENNReal.one_rpow _)).trans
            (le_max_left _ _)
        · exact ((ENNReal.rpow_le_rpow_of_exponent_le h1 hconj_le1).trans_eq
            (ENNReal.rpow_one _)).trans (le_max_right _ _)
      have hreal_bd : rk ^ (θ - (n : ℝ)) * (Rk ^ n) ^ (1 / conjVarExp p₁ x) ≤
          (2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂ x) * σ ^ k :=
        annulus_shell_rpow_le k hr hp₁x_gt1 hconj_eq hexp_eq hexp_le
      have hind_bd := (hsm x hRk_pos hμRk_le x (Metric.mem_closedBall_self hRk_pos.le)).2
      calc
        ∫⁻ y in Metric.ball x Rk \ Metric.ball x rk,
            ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y
          ≤ ENNReal.ofReal (rk ^ (θ - (n : ℝ))) *
              ∫⁻ y in Metric.ball x Rk, ‖Ω (x - y)‖ₑ * u y := by
            refine (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt).trans ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_right (lintegral_mono_set Set.sdiff_subset) _
        _ ≤ ENNReal.ofReal (rk ^ (θ - (n : ℝ))) *
              (ENNReal.ofReal C_ball * (ENNReal.ofReal c₂' *
                (ENNReal.ofReal ((Rk ^ n) ^ (1 / conjVarExp p₁ x)) * V₁))) := by
            gcongr
            exact (hball_bd Ω hΩ hMem hΩ1 u hu hu1 x hRk_pos).trans
              (mul_le_mul_right (hind_bd.trans (mul_le_mul_right hvol_bd _)) _)
        _ = ENNReal.ofReal C_ball * ENNReal.ofReal c₂' *
              ENNReal.ofReal (rk ^ (θ - (n : ℝ)) * (Rk ^ n) ^ (1 / conjVarExp p₁ x)) * V₁ := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ENNReal.ofReal C_ball * ENNReal.ofReal c₂' *
              ENNReal.ofReal ((2 : ℝ) ^ n * r ^ (-(n : ℝ) / p₂ x) * σ ^ k) * V₁ := by gcongr
        _ = (ENNReal.ofReal C_ball * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) * V₁ *
              ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x))) * (ENNReal.ofReal σ) ^ k := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow hσ_pos.le]; ring
    · simp only [Measure.restrict_empty, lintegral_zero_measure, zero_le]
  calc
    ∫⁻ y in Metric.ball x 1 \ Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y
      ≤ ∑' k : ℕ, ∫⁻ y in A k, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u y :=
        (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal C_ball * ENNReal.ofReal c₂' * ENNReal.ofReal ((2 : ℝ) ^ n) *
          V₁ * ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x))) * (ENNReal.ofReal σ) ^ k :=
        tsum_le_tsum hterm
    _ = C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; dsimp only [C_out]; ring

private lemma varLpModular_le_rpow_of_enormVarLpNorm_le {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : IsGlobalLogHolderVarExp volume q)
    {C : ℝ} (hC : 1 ≤ C) {v : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hv : enormVarLpNorm q v volume ≤ ENNReal.ofReal C) :
    ∫⁻ x, (v x) ^ q x ≤ (ENNReal.ofReal C) ^ varExpMax volume q := by
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have hC_q_top : (ENNReal.ofReal C) ^ varExpMax volume q ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq.isVariableExponent.one_le_varExpMax)
      ENNReal.ofReal_ne_top
  have hdiv : ∫⁻ x, (v x / ENNReal.ofReal C) ^ q x ≤ 1 := by
    simpa only [eNorm_eq_self] using (enormVarLpNorm_le_iff hq.isVariableExponent
      (ENNReal.ofReal_pos.mpr hC_pos) ENNReal.ofReal_lt_top).mp hv
  have hpt : ∀ x, (v x) ^ q x ≤
      (ENNReal.ofReal C) ^ varExpMax volume q * (v x / ENNReal.ofReal C) ^ q x := fun x ↦ by
    have hqx : 0 < q x := zero_lt_one.trans_le (hq.one_le_apply x)
    have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    have heq : v x = ENNReal.ofReal C * (v x / ENNReal.ofReal C) := by
      rw [mul_comm, ENNReal.div_mul_cancel hC_ne0 ENNReal.ofReal_ne_top]
    conv_lhs => rw [heq]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hqx.le]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le
      (ENNReal.one_le_ofReal.mpr hC) (hq.apply_le_varExpMax x)) _
  calc
    ∫⁻ x, (v x) ^ q x
      ≤ (ENNReal.ofReal C) ^ varExpMax volume q * ∫⁻ x, (v x / ENNReal.ofReal C) ^ q x := by
        rw [← lintegral_const_mul' _ _ hC_q_top]; exact lintegral_mono hpt
    _ ≤ (ENNReal.ofReal C) ^ varExpMax volume q :=
        (mul_le_mul_right hdiv _).trans_eq (mul_one _)

private lemma exists_local_piece_bound {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ B₁ : ℝ≥0∞, B₁ ≠ ⊤ ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
        IsHomogeneousDegZero Ω → MemSphereLp s Ω → eSphereLpNorm s Ω ≤ 1 →
        ∀ (u' : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          Measurable u' → ∫⁻ y, (u' y) ^ p₁ y ≤ 1 →
          ∃ G₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
            Measurable G₁ ∧ (∫⁻ x, G₁ x ≤ B₁) ∧ ∀ x,
              (∫⁻ y in Metric.ball x 1,
                ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y) ^ p₂ x ≤ G₁ x := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨hθn, _, hp₂, _, hs'1, hs'_lt_min⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  set s' : ℝ := s / (s - 1)
  have hs'0 : 0 < s' := zero_lt_one.trans hs'1
  obtain ⟨C_in_r, hC_in_r_pos, hinner⟩ := setLIntegral_ball_roughRiesz_le (n := n) hθ hθn hs
  set C_in : ℝ≥0∞ := ENNReal.ofReal C_in_r
  have hC_in_pos : 0 < C_in := ENNReal.ofReal_pos.mpr hC_in_r_pos
  obtain ⟨C_out, hC_out_top, hannulus⟩ :=
    setLIntegral_annulus_roughRiesz_le hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  set C_loc : ℝ≥0∞ := C_in + C_out
  set C_loc1 : ℝ≥0∞ := max 1 C_loc
  have hC_loc_pos : 0 < C_loc := hC_in_pos.trans_le le_self_add
  have hC_loc1_top : C_loc1 ≠ ⊤ :=
    max_ne_top ENNReal.one_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hC_out_top⟩)
  set q₁ : E → ℝ := fun x ↦ p₁ x / s'
  have hq₁ : IsGlobalLogHolderVarExp volume q₁ := hp₁.div_const hs'0 hs'_lt_min.le
  have hmin_q₁ : 1 < varExpMin volume q₁ := by
    have hc : 1 < varExpMin volume p₁ / s' := (one_lt_div hs'0).mpr hs'_lt_min
    refine hc.trans_le ((hq₁.isVariableExponent.le_varExpMin_iff).mpr
      (Eventually.of_forall fun x ↦ ?_))
    exact div_le_div_of_nonneg_right (hp₁.varExpMin_le_apply x) hs'0.le
  obtain ⟨C_M, _, hMax_bd⟩ := (isMaximalBoundedVarExp_iff.mp
    (hq₁.isMaximalBoundedVarExp hmin_q₁)).2
  set C_M1 : ℝ := max 1 C_M
  set B₁ : ℝ≥0∞ := C_loc1 ^ varExpMax volume p₂ * (ENNReal.ofReal C_M1) ^ varExpMax volume q₁
  have hC1_p2_top : C_loc1 ^ varExpMax volume p₂ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax)
      hC_loc1_top
  have hCM1_q1_top : (ENNReal.ofReal C_M1) ^ varExpMax volume q₁ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq₁.isVariableExponent.one_le_varExpMax)
      ENNReal.ofReal_ne_top
  refine ⟨B₁, ENNReal.mul_ne_top hC1_p2_top hCM1_q1_top,
    fun Ω hΩ hMem hΩ1 u' hu' hu'_mod ↦ ?_⟩
  have hu'_norm : enormVarLpNorm p₁ u' volume ≤ 1 :=
    (enormVarLpNorm_le_one_iff hp₁.isVariableExponent).mpr
      (by simpa [enormVarLpModular_def, eNorm_eq_self] using hu'_mod)
  set w : E → ℝ≥0∞ := fun y ↦ u' y ^ s'
  have hw_m : Measurable w := hu'.pow_const s'
  have hw_norm : enormVarLpNorm q₁ w volume ≤ 1 := by
    refine (enormVarLpNorm_le_one_iff hq₁.isVariableExponent).mpr ?_
    rw [enormVarLpModular_def]
    have heq : ∀ y : E, ‖w y‖ₑ ^ q₁ y = u' y ^ p₁ y := fun y ↦ by
      simp only [w, q₁, eNorm_eq_self, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs'0.ne']
    simpa only [heq] using hu'_mod
  refine ⟨fun x ↦ C_loc1 ^ varExpMax volume p₂ * (TauCeti.maximalFunction volume w x) ^ q₁ x,
    ((TauCeti.measurable_maximalFunction volume w).pow hq₁.continuous.measurable).const_mul _,
    ?_, fun x ↦ ?_⟩
  · have hM_norm : enormVarLpNorm q₁ (TauCeti.maximalFunction volume w) volume ≤
        ENNReal.ofReal C_M1 :=
      (hMax_bd w hw_m.aemeasurable).trans
        ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hw_norm).trans_eq (mul_one _))
    rw [lintegral_const_mul' _ _ hC1_p2_top]
    exact mul_le_mul_right
      (varLpModular_le_rpow_of_enormVarLpNorm_le hq₁ (le_max_left _ _) hM_norm) _
  · set I_loc : ℝ≥0∞ := ∫⁻ y in Metric.ball x 1, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y
    set Mx : ℝ≥0∞ := (TauCeti.maximalFunction volume w x) ^ (1 / s')
    have hp₁x : 0 < p₁ x := zero_lt_one.trans_le (hp₁.one_le_apply x)
    have hp₂x : 0 < p₂ x := zero_lt_one.trans_le (hp₂.one_le_apply x)
    have hrat_eq : p₁ x / p₂ x = 1 - θ * p₁ x / (n : ℝ) := by
      have h := hrel x; field_simp [hp₁x.ne', hn_pos.ne'] at h ⊢; linarith
    have hrat_pos : 0 < p₁ x / p₂ x := div_pos hp₁x hp₂x
    have hrat_le1 : p₁ x / p₂ x ≤ 1 := by
      rw [hrat_eq]; linarith [div_pos (mul_pos hθ hp₁x) hn_pos]
    have hinner_bd : ∀ {r : ℝ}, 0 < r →
        ∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y ≤
          C_in * ENNReal.ofReal (r ^ θ) * Mx := fun {r} hr ↦
      (hinner Ω hΩ hMem.1 u' hu'.aemeasurable x hr).trans
        (mul_le_mul_left ((mul_le_mul_right hΩ1 _).trans_eq (mul_one _)) Mx)
    have hI_bd : I_loc ≤ C_loc * Mx ^ (p₁ x / p₂ x) := by
      rcases eq_or_ne Mx ⊤ with hMx_top | hMx_ne_top
      · rw [hMx_top, ENNReal.top_rpow_of_pos hrat_pos, ENNReal.mul_top hC_loc_pos.ne']
        exact le_top
      rcases le_or_gt Mx 1 with hMx_le1 | hMx_gt1
      · have h1 := hinner_bd one_pos
        rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h1
        have hpow : Mx ≤ Mx ^ (p₁ x / p₂ x) := by
          simpa only [ENNReal.rpow_one] using
            ENNReal.rpow_le_rpow_of_exponent_ge hMx_le1 hrat_le1
        exact h1.trans (mul_le_mul' le_self_add hpow)
      · have hMx_gt1' : 1 < Mx.toReal := by
          rw [← ENNReal.toReal_one]
          exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hMx_ne_top).mpr hMx_gt1
        have hMx_pos : 0 < Mx.toReal := zero_lt_one.trans hMx_gt1'
        set r : ℝ := Mx.toReal ^ (-p₁ x / (n : ℝ))
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hMx_pos _
        have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hMx_gt1'
          (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp₁x) hn_pos)
        have hsplit : I_loc ≤
            (∫⁻ y in Metric.ball x r, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y) +
              ∫⁻ y in Metric.ball x 1 \ Metric.ball x r,
                ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y :=
          (lintegral_mono_set fun y hy ↦ by
            by_cases h : y ∈ Metric.ball x r <;> [exact Or.inl h; exact Or.inr ⟨hy, h⟩]).trans
            (lintegral_union_le _ _ _)
        have hterm1 : ENNReal.ofReal (r ^ θ) * Mx = Mx ^ (p₁ x / p₂ x) := by
          have hr_eq : r ^ θ * Mx.toReal = Mx.toReal ^ (p₁ x / p₂ x) := by
            dsimp only [r]
            rw [← Real.rpow_mul hMx_pos.le, ← Real.rpow_add_one hMx_pos.ne', hrat_eq]
            congr 1; ring
          rw [← ENNReal.ofReal_toReal hMx_ne_top, ← ENNReal.ofReal_mul (by positivity), hr_eq,
            ← ENNReal.ofReal_rpow_of_pos hMx_pos]
        have hterm2 : ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) = Mx ^ (p₁ x / p₂ x) := by
          have hr_eq : r ^ (-(n : ℝ) / p₂ x) = Mx.toReal ^ (p₁ x / p₂ x) := by
            dsimp only [r]; rw [← Real.rpow_mul hMx_pos.le]
            congr 1; field_simp [hn_pos.ne', hp₂x.ne']
          rw [hr_eq, ← ENNReal.ofReal_rpow_of_pos hMx_pos, ENNReal.ofReal_toReal hMx_ne_top]
        calc
          I_loc ≤ C_in * ENNReal.ofReal (r ^ θ) * Mx +
              C_out * ENNReal.ofReal (r ^ (-(n : ℝ) / p₂ x)) :=
            hsplit.trans (add_le_add (hinner_bd hr_pos)
              (hannulus Ω hΩ hMem hΩ1 u' hu'.aemeasurable hu'_norm x hr_pos hr_lt1))
          _ = C_loc * Mx ^ (p₁ x / p₂ x) := by rw [mul_assoc C_in, hterm1, hterm2, ← add_mul]
    have hMx_p1 : Mx ^ p₁ x = (TauCeti.maximalFunction volume w x) ^ q₁ x := by
      dsimp only [Mx, q₁]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    calc
      I_loc ^ p₂ x ≤ (C_loc * Mx ^ (p₁ x / p₂ x)) ^ p₂ x := ENNReal.rpow_le_rpow hI_bd hp₂x.le
      _ = C_loc ^ p₂ x * Mx ^ p₁ x := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp₂x.le, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hp₂x.ne']
      _ ≤ C_loc1 ^ varExpMax volume p₂ * (TauCeti.maximalFunction volume w x) ^ q₁ x := by
          rw [← hMx_p1]
          gcongr
          exact (ENNReal.rpow_le_rpow (le_max_right 1 C_loc) hp₂x.le).trans
            (ENNReal.rpow_le_rpow_of_exponent_le (le_max_left 1 C_loc)
              (hp₂.apply_le_varExpMax x))

private lemma rpow_le_of_le_and_diening {M T S C D : ℝ≥0∞} {p p_max q : ℝ}
    (hM_ge1 : 1 ≤ M) (hM_top : M ≠ ⊤) (hT_le_M : T ≤ M) (hT_le_S : T ≤ S)
    (hp_ge1 : 1 ≤ p) (hp_le_max : p ≤ p_max) (hq_nonneg : 0 ≤ q)
    (hD : ∀ {a : ℝ≥0∞}, a ≤ 1 → a ^ p ≤ C * a ^ q + D) :
    T ^ p ≤ M ^ p_max * (C * S ^ q + D) := by
  have hdiv_le1 : T / M ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  have hdiv_le_S : T / M ≤ S :=
    (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hM_ge1)).trans hT_le_S
  have hD' : (T / M) ^ p ≤ C * S ^ q + D := (hD hdiv_le1).trans
    (add_le_add_left (mul_le_mul_right (ENNReal.rpow_le_rpow hdiv_le_S hq_nonneg) C) D)
  have hM_ne0 : M ≠ 0 := (zero_lt_one.trans_le hM_ge1).ne'
  have hmul_eq : T = M * (T / M) := by rw [mul_comm, ENNReal.div_mul_cancel hM_ne0 hM_top]
  conv_lhs => rw [hmul_eq]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp_ge1)]
  exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hM_ge1 hp_le_max) hD'

private lemma exists_high_tail_bound {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ B₂ : ℝ≥0∞, B₂ ≠ ⊤ ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
        IsHomogeneousDegZero Ω → MemSphereLp s Ω → eSphereLpNorm s Ω ≤ 1 →
        ∀ (u₁ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          Measurable u₁ → (∀ y, u₁ y = 0 ∨ 1 < u₁ y) → ∫⁻ y, (u₁ y) ^ p₁ y ≤ 1 →
          ∃ G₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
            Measurable G₂ ∧ (∫⁻ x, G₂ x ≤ B₂) ∧ ∀ x,
              (∫⁻ y in (Metric.ball x 1)ᶜ,
                ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₁ y) ^ p₂ x ≤ G₂ x := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨_, hθ_max, hp₂, hmin₂, hs'1, hs'_lt_min⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  set s' : ℝ := s / (s - 1)
  set r₁ : ℝ := (s' + varExpMin volume p₁) / 2
  have hr₁_gt_s' : s' < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt_min : r₁ < varExpMin volume p₁ := by dsimp only [r₁]; linarith
  have hr₁_gt1 : 1 < r₁ := hs'1.trans hr₁_gt_s'
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt1
  have hr₁_lt_nθ : r₁ < (n : ℝ) / θ :=
    (hr₁_lt_min.trans_le hp₁.isVariableExponent.varExpMin_le_varExpMax).trans hmax₁
  set r₁' : ℝ := r₁ / (r₁ - 1)
  obtain ⟨hr₁_conj, hr₁'_pos, hr₁'_lt_s, hnt_r₁'⟩ :=
    conj_lt_and_mul_gt_of_between (n := n) hθ hs hr₁_gt_s' hr₁_lt_nθ
  set p_inf : ℝ := varExpInfty p₁
  set q_inf : ℝ := varExpInfty p₂
  have hp_inf_gt_r₁ : r₁ < p_inf := hr₁_lt_min.trans_le hp₁.varExpMin_le_varExpInfty
  have hp_inf_pos : 0 < p_inf := hr₁_pos.trans hp_inf_gt_r₁
  have hq_inf_gt1 : 1 < q_inf := hmin₂.trans_le hp₂.varExpMin_le_varExpInfty
  have hq_inf_pos : 0 < q_inf := zero_lt_one.trans hq_inf_gt1
  have hinf_rel : 1 / q_inf = 1 / p_inf - θ / (n : ℝ) :=
    one_div_varExpInfty_of_inv_sub_const hp₁ (by positivity) hθ_max hrel
  have hpq_inf : p_inf < q_inf :=
    (one_div_lt_one_div hq_inf_pos hp_inf_pos).mp (by rw [hinf_rel]; linarith [div_pos hθ hn_pos])
  set inv_rY : ℝ := 1 - 1 / r₁ + 1 / q_inf
  have hinv_rY_pos : 0 < inv_rY := by
    dsimp only [inv_rY]
    linarith [(div_lt_one hr₁_pos).mpr hr₁_gt1, one_div_pos.mpr hq_inf_pos]
  have hinv_rY_lt1 : inv_rY < 1 := by
    dsimp only [inv_rY]
    linarith [one_div_lt_one_div_of_lt hr₁_pos (hp_inf_gt_r₁.trans hpq_inf)]
  set rY : ℝ := inv_rY⁻¹
  have hrY_gt1 : 1 < rY := one_lt_inv_iff₀.mpr ⟨hinv_rY_pos, hinv_rY_lt1⟩
  have hrY_pos : 0 < rY := zero_lt_one.trans hrY_gt1
  have hrY_inv : 1 / rY = inv_rY := by dsimp only [rY]; rw [one_div, inv_inv]
  have hY_rel : 1 / rY + 1 / r₁ = 1 + 1 / q_inf := by rw [hrY_inv]; dsimp only [inv_rY]; ring
  have hrY_le_s : rY ≤ s := by
    have hr₁_inv : 1 / r₁' + 1 / r₁ = 1 := by
      simpa only [one_div] using hr₁_conj.inv_add_inv_eq_one
    have hlt : 1 / r₁' < 1 / rY := by
      rw [hrY_inv]; dsimp only [inv_rY]; linarith [one_div_pos.mpr hq_inf_pos]
    exact ((one_div_lt_one_div hr₁'_pos hrY_pos).mp hlt).le.trans hr₁'_lt_s.le
  have hnt_rY : (n : ℝ) < ((n : ℝ) - θ) * rY := by
    have h1 : 1 / p_inf < 1 / r₁ := one_div_lt_one_div_of_lt hr₁_pos hp_inf_gt_r₁
    have h2 : 1 / rY < ((n : ℝ) - θ) / (n : ℝ) := by
      rw [hrY_inv, sub_div, div_self hn_pos.ne']
      dsimp only [inv_rY]; linarith [hinf_rel]
    linarith [(div_lt_div_iff₀ hrY_pos hn_pos).mp h2]
  set S_sph : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hS_sph_top : S_sph ≠ ⊤ := (measure_lt_top _ _).ne
  set J_r1' : ℝ≥0∞ := ENNReal.ofReal ((((n : ℝ) - θ) * r₁' - (n : ℝ))⁻¹) *
    (S_sph ^ (1 / r₁' - 1 / s)) ^ r₁'
  have hJ_r1'_top : J_r1' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr₁'_pos.le (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hr₁'_pos hr₁'_lt_s.le)) hS_sph_top))
  set M₁ : ℝ≥0∞ := max 1 (J_r1' ^ (1 / r₁'))
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM₁_top : M₁ ≠ ⊤ := max_ne_top ENNReal.one_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_r1'_top)
  have hM₁_p2_top : M₁ ^ varExpMax volume p₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax) hM₁_top
  set J_rY : ℝ≥0∞ := ENNReal.ofReal ((((n : ℝ) - θ) * rY - (n : ℝ))⁻¹) *
    (S_sph ^ (1 / rY - 1 / s)) ^ rY
  have hJ_rY_top : J_rY ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hrY_pos.le (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hrY_pos hrY_le_s)) hS_sph_top))
  set γ : ℝ := (n : ℝ) + 1
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_gt : (Module.finrank ℝ E : ℝ) < γ := by
    rw [finrank_euclideanSpace_fin]; dsimp only [γ]; linarith
  set I_γ : ℝ≥0∞ := ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)
  have hI_γ_top : I_γ ≠ ⊤ := (lintegral_exp_one_add_norm_rpow_neg_lt_top hγ_gt).ne
  obtain ⟨c₂_inf, hc₂_pos, hc₂_inf⟩ := exists_abs_sub_varExpInfty_le hp₂.isLogHolderAtInfinity
  obtain ⟨K₂, _, hDiening₂⟩ :=
    rpow_le_const_mul_rpow_add_decay (E := E) hc₂_pos.le one_pos hγ_pos
  set B₂ : ℝ≥0∞ := M₁ ^ varExpMax volume p₂ *
    (ENNReal.ofReal K₂ * J_rY ^ (q_inf / rY) + I_γ)
  have hB₂_top : B₂ ≠ ⊤ := ENNReal.mul_ne_top hM₁_p2_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_rY_top), hI_γ_top⟩)
  refine ⟨B₂, hB₂_top, fun Ω hΩ hMem hΩ1 u₁ hu₁ hu₁_cases hu₁_mod ↦ ?_⟩
  have hu₁_r1 : ∫⁻ y, (u₁ y) ^ r₁ ≤ 1 := (lintegral_mono fun y ↦ by
    rcases hu₁_cases y with h0 | hgt1
    · rw [h0, ENNReal.zero_rpow_of_pos hr₁_pos]; exact zero_le
    · exact ENNReal.rpow_le_rpow_of_exponent_le hgt1.le
        (hr₁_lt_min.le.trans (hp₁.varExpMin_le_apply y))).trans hu₁_mod
  have hΩ_enorm : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume :=
    (hMem.aestronglyMeasurable_volume hΩ).eNorm
  have hconv_m : Measurable (fun x : E ↦ ∫⁻ y, roughTailKernel Ω θ (x - y) * u₁ y) :=
    measurable_conv_roughTailKernel hΩ_enorm θ hu₁
  have hdec_m : Measurable (fun x : E ↦ (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.add continuous_norm).measurable).pow_const _
  refine ⟨fun x ↦ M₁ ^ varExpMax volume p₂ *
      (ENNReal.ofReal K₂ * (∫⁻ y, roughTailKernel Ω θ (x - y) * u₁ y) ^ q_inf +
        (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)),
    (((hconv_m.pow_const q_inf).const_mul _).add hdec_m).const_mul _, ?_, fun x ↦ ?_⟩
  · have hyoung := lintegral_conv_rpow_le (μ := (volume : Measure E))
      hrY_gt1 hr₁_gt1 hq_inf_gt1 hY_rel
      (aemeasurable_roughTailKernel hΩ_enorm θ) hu₁.aemeasurable
    have hK_rY : ∫⁻ z : E, (roughTailKernel Ω θ z) ^ rY ≤ J_rY :=
      lintegral_roughTailKernel_rpow_le hrY_pos hrY_le_s hnt_rY hΩ hMem hΩ1
    have hconv_q : ∫⁻ x : E, (∫⁻ y, roughTailKernel Ω θ (x - y) * u₁ y) ^ q_inf ≤
        J_rY ^ (q_inf / rY) :=
      hyoung.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hK_rY (by positivity))
        ((ENNReal.rpow_le_rpow hu₁_r1 (by positivity)).trans_eq
          (ENNReal.one_rpow _))).trans_eq (mul_one _))
    rw [lintegral_const_mul' _ _ hM₁_p2_top,
      lintegral_add_left ((hconv_m.pow_const q_inf).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (add_le_add_left (mul_le_mul_right hconv_q _) I_γ) _
  · set T₁ : ℝ≥0∞ := ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₁ y
    have hT₁_eq : T₁ = ∫⁻ y, roughTailKernel Ω θ (x - y) * u₁ y :=
      setLIntegral_compl_ball_eq_roughTailKernel Ω θ u₁ x
    have hT₁_le_M₁ : T₁ ≤ M₁ := by
      have hk_sub : AEMeasurable (fun y ↦ roughTailKernel Ω θ (x - y)) volume :=
        (aemeasurable_roughTailKernel hΩ_enorm θ).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hr₁_conj hk_sub hu₁.aemeasurable
      have hK_int : ∫⁻ y, (roughTailKernel Ω θ (x - y)) ^ r₁' ≤ J_r1' := by
        rw [lintegral_sub_left_eq_self (fun z ↦ (roughTailKernel Ω θ z) ^ r₁') x]
        exact lintegral_roughTailKernel_rpow_le hr₁'_pos hr₁'_lt_s.le hnt_r₁' hΩ hMem hΩ1
      rw [hT₁_eq]
      exact (hhold.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hK_int (by positivity))
        ((ENNReal.rpow_le_rpow hu₁_r1 (by positivity)).trans_eq
          (ENNReal.one_rpow _))).trans_eq (mul_one _))).trans (le_max_right _ _)
    exact rpow_le_of_le_and_diening hM₁_ge1 hM₁_top hT₁_le_M₁ hT₁_eq.le
      (hp₂.one_le_apply x) (hp₂.apply_le_varExpMax x) hq_inf_pos.le
      (hDiening₂ x (hp₂.one_le_apply x) (hc₂_inf x))

private lemma exists_low_tail_bound {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ B₃ : ℝ≥0∞, B₃ ≠ ⊤ ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
        IsHomogeneousDegZero Ω → MemSphereLp s Ω → eSphereLpNorm s Ω ≤ 1 →
        ∀ (u₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
          Measurable u₂ → (∀ y, u₂ y ≤ 1) → ∫⁻ y, (u₂ y) ^ p₁ y ≤ 1 →
          ∃ G₃ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
            Measurable G₃ ∧ (∫⁻ x, G₃ x ≤ B₃) ∧ ∀ x,
              (∫⁻ y in (Metric.ball x 1)ᶜ,
                ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₂ y) ^ p₂ x ≤ G₃ x := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  obtain ⟨_, hθ_max, hp₂, hmin₂, _, hs'_lt_min⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  set p_inf : ℝ := varExpInfty p₁
  set q_inf : ℝ := varExpInfty p₂
  have hp_inf_gt1 : 1 < p_inf := hmin₁.trans_le hp₁.varExpMin_le_varExpInfty
  have hp_inf_pos : 0 < p_inf := zero_lt_one.trans hp_inf_gt1
  have hs'_lt_pinf : s / (s - 1) < p_inf := hs'_lt_min.trans_le hp₁.varExpMin_le_varExpInfty
  have hp_inf_lt : p_inf < (n : ℝ) / θ := hp₁.varExpInfty_le_varExpMax.trans_lt hmax₁
  have hq_inf_gt1 : 1 < q_inf := hmin₂.trans_le hp₂.varExpMin_le_varExpInfty
  have hq_inf_pos : 0 < q_inf := zero_lt_one.trans hq_inf_gt1
  have hinf_rel : 1 / q_inf = 1 / p_inf - θ / (n : ℝ) :=
    one_div_varExpInfty_of_inv_sub_const hp₁ (by positivity) hθ_max hrel
  set p_inf' : ℝ := p_inf / (p_inf - 1)
  obtain ⟨hp_conj, hp_inf'_pos, hp_inf'_lt_s, hnt_pinf'⟩ :=
    conj_lt_and_mul_gt_of_between (n := n) hθ hs hs'_lt_pinf hp_inf_lt
  set γ : ℝ := (n : ℝ) + 1
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_gt : (Module.finrank ℝ E : ℝ) < γ := by
    rw [finrank_euclideanSpace_fin]; dsimp only [γ]; linarith
  set I_γ : ℝ≥0∞ := ∫⁻ x : E, (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)
  have hI_γ_top : I_γ ≠ ⊤ := (lintegral_exp_one_add_norm_rpow_neg_lt_top hγ_gt).ne
  obtain ⟨c₁_inf, hc₁_pos, hc₁_inf⟩ := exists_abs_sub_varExpInfty_le hp₁.isLogHolderAtInfinity
  obtain ⟨c₂_inf, hc₂_pos, hc₂_inf⟩ := exists_abs_sub_varExpInfty_le hp₂.isLogHolderAtInfinity
  obtain ⟨K₁, _, hDiening₁⟩ :=
    rpow_le_const_mul_rpow_add_decay (E := E) hc₁_pos.le one_pos hγ_pos
  obtain ⟨K₂, _, hDiening₂⟩ :=
    rpow_le_const_mul_rpow_add_decay (E := E) hc₂_pos.le one_pos hγ_pos
  set S_sph : ℝ≥0∞ := (volume : Measure E).toSphere Set.univ
  have hS_sph_top : S_sph ≠ ⊤ := (measure_lt_top _ _).ne
  set J_p' : ℝ≥0∞ := ENNReal.ofReal ((((n : ℝ) - θ) * p_inf' - (n : ℝ))⁻¹) *
    (S_sph ^ (1 / p_inf' - 1 / s)) ^ p_inf'
  have hJ_p'_top : J_p' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp_inf'_pos.le (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp_inf'_pos hp_inf'_lt_s.le)) hS_sph_top))
  set A_inf : ℝ≥0∞ := ENNReal.ofReal K₁ + I_γ
  have hA_inf_top : A_inf ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hI_γ_top⟩
  set M₀ : ℝ≥0∞ := max 1 (J_p' ^ (1 / p_inf') * A_inf ^ (1 / p_inf))
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_top : M₀ ≠ ⊤ := max_ne_top ENNReal.one_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_p'_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_inf_top))
  have hM₀_p2_top : M₀ ^ varExpMax volume p₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax) hM₀_top
  obtain ⟨C_HLS, _, hHLS⟩ :=
    exists_eLpNorm_eRoughRieszPotential_le (n := n) hθ hs hs'_lt_pinf hp_inf_lt hinf_rel
  set B₃ : ℝ≥0∞ := M₀ ^ varExpMax volume p₂ *
    (ENNReal.ofReal K₂ * (ENNReal.ofReal C_HLS * A_inf ^ (1 / p_inf)) ^ q_inf + I_γ)
  have hB₃_top : B₃ ≠ ⊤ := ENNReal.mul_ne_top hM₀_p2_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq_inf_pos.le
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_inf_top))), hI_γ_top⟩)
  refine ⟨B₃, hB₃_top, fun Ω hΩ hMem hΩ1 u₂ hu₂ hu₂_le1 hu₂_mod ↦ ?_⟩
  have hu₂_pinf : ∫⁻ y, (u₂ y) ^ p_inf ≤ A_inf := by
    have hpt : ∀ y : E, (u₂ y) ^ p_inf ≤
        ENNReal.ofReal K₁ * (u₂ y) ^ p₁ y + (ENNReal.ofReal (Real.exp 1 + ‖y‖)) ^ (-γ) :=
      fun y ↦ hDiening₁ y hp_inf_gt1.le (by rw [abs_sub_comm]; exact hc₁_inf y) (hu₂_le1 y)
    have hleft_m : Measurable (fun y : E ↦ ENNReal.ofReal K₁ * (u₂ y) ^ p₁ y) :=
      (hu₂.pow hp₁.continuous.measurable).const_mul _
    calc
      ∫⁻ y, (u₂ y) ^ p_inf ≤ ∫⁻ y, (ENNReal.ofReal K₁ * (u₂ y) ^ p₁ y +
          (ENNReal.ofReal (Real.exp 1 + ‖y‖)) ^ (-γ)) := lintegral_mono hpt
      _ = ENNReal.ofReal K₁ * (∫⁻ y, (u₂ y) ^ p₁ y) + I_γ := by
          rw [lintegral_add_left hleft_m, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ A_inf := add_le_add_left ((mul_le_mul_right hu₂_mod _).trans_eq (mul_one _)) I_γ
  have hΩ_enorm : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume :=
    (hMem.aestronglyMeasurable_volume hΩ).eNorm
  have hRP_m : Measurable (eRoughRieszPotential Ω θ u₂) :=
    measurable_eRoughRieszPotential hΩ_enorm (by simpa only [eNorm_eq_self] using hu₂.aemeasurable)
  have hdec_m : Measurable (fun x : E ↦ (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.add continuous_norm).measurable).pow_const _
  refine ⟨fun x ↦ M₀ ^ varExpMax volume p₂ *
      (ENNReal.ofReal K₂ * (eRoughRieszPotential Ω θ u₂ x) ^ q_inf +
        (ENNReal.ofReal (Real.exp 1 + ‖x‖)) ^ (-γ)),
    (((hRP_m.pow_const q_inf).const_mul _).add hdec_m).const_mul _, ?_, fun x ↦ ?_⟩
  · have hHLS_u₂ := hHLS Ω hΩ hMem u₂ (by simpa only [eNorm_eq_self] using hu₂.aemeasurable)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_inf_pos).ne'
      ENNReal.ofReal_ne_top hRP_m.aestronglyMeasurable, ENNReal.toReal_ofReal hq_inf_pos.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_inf_pos).ne'
      ENNReal.ofReal_ne_top hu₂.aestronglyMeasurable, ENNReal.toReal_ofReal hp_inf_pos.le]
      at hHLS_u₂
    simp only [eNorm_eq_self] at hHLS_u₂
    have hRP_q : ∫⁻ x, (eRoughRieszPotential Ω θ u₂ x) ^ q_inf ≤
        (ENNReal.ofReal C_HLS * A_inf ^ (1 / p_inf)) ^ q_inf := by
      have h1 : (∫⁻ x, (eRoughRieszPotential Ω θ u₂ x) ^ q_inf) ^ (1 / q_inf) ≤
          ENNReal.ofReal C_HLS * A_inf ^ (1 / p_inf) :=
        hHLS_u₂.trans (mul_le_mul' ((mul_le_mul_right hΩ1 _).trans_eq (mul_one _))
          (ENNReal.rpow_le_rpow hu₂_pinf (by positivity)))
      calc
        ∫⁻ x, (eRoughRieszPotential Ω θ u₂ x) ^ q_inf
          = ((∫⁻ x, (eRoughRieszPotential Ω θ u₂ x) ^ q_inf) ^ (1 / q_inf)) ^ q_inf := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_inf_pos.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal C_HLS * A_inf ^ (1 / p_inf)) ^ q_inf :=
            ENNReal.rpow_le_rpow h1 hq_inf_pos.le
    rw [lintegral_const_mul' _ _ hM₀_p2_top,
      lintegral_add_left ((hRP_m.pow_const q_inf).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (add_le_add_left (mul_le_mul_right hRP_q _) I_γ) _
  · set T₂ : ℝ≥0∞ := ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₂ y
    have hT₂_le_M₀ : T₂ ≤ M₀ := by
      have hk_sub : AEMeasurable (fun y ↦ roughTailKernel Ω θ (x - y)) volume :=
        (aemeasurable_roughTailKernel hΩ_enorm θ).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp_conj hk_sub hu₂.aemeasurable
      have hK_int : ∫⁻ y, (roughTailKernel Ω θ (x - y)) ^ p_inf' ≤ J_p' := by
        rw [lintegral_sub_left_eq_self (fun z ↦ (roughTailKernel Ω θ z) ^ p_inf') x]
        exact lintegral_roughTailKernel_rpow_le hp_inf'_pos hp_inf'_lt_s.le hnt_pinf' hΩ hMem hΩ1
      dsimp only [T₂]
      rw [setLIntegral_compl_ball_eq_roughTailKernel Ω θ u₂ x]
      exact (hhold.trans (mul_le_mul' (ENNReal.rpow_le_rpow hK_int (by positivity))
        (ENNReal.rpow_le_rpow hu₂_pinf (by positivity)))).trans (le_max_right _ _)
    have hT₂_le_RP : T₂ ≤ eRoughRieszPotential Ω θ u₂ x := by
      dsimp only [T₂]; rw [eRoughRieszPotential_def]
      simpa only [eNorm_eq_self] using setLIntegral_le_lintegral (Metric.ball x 1)ᶜ
        (fun y ↦ ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₂ y)
    exact rpow_le_of_le_and_diening hM₀_ge1 hM₀_top hT₂_le_M₀ hT₂_le_RP
      (hp₂.one_le_apply x) (hp₂.apply_le_varExpMax x) hq_inf_pos.le
      (hDiening₂ x (hp₂.one_le_apply x) (hc₂_inf x))

private lemma exists_lintegral_rpow_eRoughRieszPotential_le_of_modular_le_one
    {n : ℕ} [NeZero n] {θ s : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
        IsHomogeneousDegZero Ω → MemSphereLp s Ω → eSphereLpNorm s Ω ≤ 1 →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable u volume →
          ∫⁻ y, (u y) ^ p₁ y ≤ 1 →
          ∫⁻ x, (eRoughRieszPotential Ω θ u x) ^ p₂ x ≤ ENNReal.ofReal M := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, _, hp₂, _, _, _⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨B₁, hB₁_top, hP1⟩ := exists_local_piece_bound hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨B₂, hB₂_top, hP2⟩ := exists_high_tail_bound hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨B₃, hB₃_top, hP3⟩ := exists_low_tail_bound hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  have h3_top : (3 : ℝ≥0∞) ^ varExpMax volume p₂ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (zero_le_one.trans hp₂.isVariableExponent.one_le_varExpMax) (by norm_num)
  set B_tot : ℝ≥0∞ := (3 : ℝ≥0∞) ^ varExpMax volume p₂ * (B₁ + B₂ + B₃)
  have hB_tot_top : B_tot ≠ ⊤ := ENNReal.mul_ne_top h3_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hB₁_top, hB₂_top⟩, hB₃_top⟩)
  refine ⟨max 1 B_tot.toReal, le_max_left _ _, fun Ω hΩ hMem hΩ1 u hu hu_mod ↦ ?_⟩
  set u' : E → ℝ≥0∞ := hu.mk u
  have hu'_m : Measurable u' := hu.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu.ae_eq_mk
  have hRP_eq : ∀ x : E, eRoughRieszPotential Ω θ u x = eRoughRieszPotential Ω θ u' x :=
    fun x ↦ eRoughRieszPotential_congr_ae (hu_ae.mono fun y hy ↦ by simp [hy]) x
  simp_rw [hRP_eq]
  have hu'_mod : ∫⁻ y, (u' y) ^ p₁ y ≤ 1 :=
    (lintegral_congr_ae (hu_ae.symm.mono fun y hy ↦ congr_arg (· ^ p₁ y) hy)).symm ▸ hu_mod
  set u₁ : E → ℝ≥0∞ := fun y ↦ if 1 < u' y then u' y else 0
  set u₂ : E → ℝ≥0∞ := fun y ↦ if u' y ≤ 1 then u' y else 0
  have hu₁_m : Measurable u₁ :=
    Measurable.ite (measurableSet_lt measurable_const hu'_m) hu'_m measurable_const
  have hu₂_m : Measurable u₂ :=
    Measurable.ite (measurableSet_le hu'_m measurable_const) hu'_m measurable_const
  have hu'_split : ∀ y : E, u' y = u₁ y + u₂ y := fun y ↦ by
    by_cases h : 1 < u' y
    · simp [u₁, u₂, h, not_le.mpr h]
    · simp [u₁, u₂, h, le_of_not_gt h]
  have hu₁_cases : ∀ y : E, u₁ y = 0 ∨ 1 < u₁ y := fun y ↦ by
    dsimp only [u₁]; split_ifs with h <;> [exact Or.inr h; exact Or.inl rfl]
  have hu₁_mod : ∫⁻ y, (u₁ y) ^ p₁ y ≤ 1 := (lintegral_mono fun y ↦ by
    have hle : u₁ y ≤ u' y := by dsimp only [u₁]; split_ifs <;> simp
    exact ENNReal.rpow_le_rpow hle (zero_le_one.trans (hp₁.one_le_apply y))).trans hu'_mod
  have hu₂_le1 : ∀ y : E, u₂ y ≤ 1 := fun y ↦ by dsimp only [u₂]; split_ifs with h <;> simp [h]
  have hu₂_mod : ∫⁻ y, (u₂ y) ^ p₁ y ≤ 1 := (lintegral_mono fun y ↦ by
    have hle : u₂ y ≤ u' y := by dsimp only [u₂]; split_ifs <;> simp
    exact ENNReal.rpow_le_rpow hle (zero_le_one.trans (hp₁.one_le_apply y))).trans hu'_mod
  obtain ⟨G₁, hG₁_m, hInt1, hpt1⟩ := hP1 Ω hΩ hMem hΩ1 u' hu'_m hu'_mod
  obtain ⟨G₂, hG₂_m, hInt2, hpt2⟩ := hP2 Ω hΩ hMem hΩ1 u₁ hu₁_m hu₁_cases hu₁_mod
  obtain ⟨G₃, hG₃_m, hInt3, hpt3⟩ := hP3 Ω hΩ hMem hΩ1 u₂ hu₂_m hu₂_le1 hu₂_mod
  have hΩ_enorm : AEMeasurable (fun z ↦ ‖Ω z‖ₑ) volume :=
    (hMem.aestronglyMeasurable_volume hΩ).eNorm
  have hpointwise : ∀ x : E, (eRoughRieszPotential Ω θ u' x) ^ p₂ x ≤
      (3 : ℝ≥0∞) ^ varExpMax volume p₂ * (G₁ x + G₂ x + G₃ x) := fun x ↦ by
    have hker_aem : AEMeasurable
        (fun y : E ↦ ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₁ y)
        (volume.restrict (Metric.ball x 1)ᶜ) :=
      (((continuous_const.sub continuous_id).eNorm.measurable.pow_const _).aemeasurable.mul
        (hΩ_enorm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)).restrict.mul
        hu₁_m.aemeasurable.restrict
    have hsplit_x : eRoughRieszPotential Ω θ u' x =
        (∫⁻ y in Metric.ball x 1, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y) +
        (∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₁ y) +
        ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₂ y := by
      have hcompl_eq : ∫⁻ y in (Metric.ball x 1)ᶜ,
          ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y =
          (∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₁ y) +
          ∫⁻ y in (Metric.ball x 1)ᶜ, ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u₂ y := by
        rw [← lintegral_add_left' hker_aem]
        exact lintegral_congr fun y ↦ by rw [hu'_split y, mul_add]
      rw [eRoughRieszPotential_def]
      simp only [eNorm_eq_self]
      rw [← lintegral_add_compl
        (fun y ↦ ‖x - y‖ₑ ^ (θ - (n : ℝ)) * ‖Ω (x - y)‖ₑ * u' y) measurableSet_ball,
        hcompl_eq, add_assoc]
    rw [hsplit_x]
    exact (add_add_rpow_le_three_pow _ _ _ (zero_le_one.trans (hp₂.one_le_apply x))
      (hp₂.apply_le_varExpMax x)).trans
      (mul_le_mul_right (add_le_add (add_le_add (hpt1 x) (hpt2 x)) (hpt3 x)) _)
  calc
    ∫⁻ x, (eRoughRieszPotential Ω θ u' x) ^ p₂ x
      ≤ ∫⁻ x, (3 : ℝ≥0∞) ^ varExpMax volume p₂ * (G₁ x + G₂ x + G₃ x) :=
        lintegral_mono hpointwise
    _ = (3 : ℝ≥0∞) ^ varExpMax volume p₂ *
          ((∫⁻ x, G₁ x) + (∫⁻ x, G₂ x) + ∫⁻ x, G₃ x) := by
        rw [lintegral_const_mul' _ _ h3_top, lintegral_add_right _ hG₃_m,
          lintegral_add_left hG₁_m]
    _ ≤ B_tot := by dsimp only [B_tot]; gcongr
    _ = ENNReal.ofReal B_tot.toReal := (ENNReal.ofReal_toReal hB_tot_top).symm
    _ ≤ ENNReal.ofReal (max 1 B_tot.toReal) := ENNReal.ofReal_le_ofReal (le_max_right _ _)

end ModularBound

/-! ### 3. Variable-Exponent Rough Riesz Potential Boundedness (`thm:varlp-rough-riesz-bound`) -/

section Boundedness

/-- **Variable-exponent rough Riesz potential boundedness**: if `n ≥ 1`, `0 < θ`, `1 < s`,
`p₁` is globally log-Hölder on `ℝⁿ` with `1 < varExpMin volume p₁`,
`varExpMax volume p₁ < n / θ`, and `varExpMax volume (conjVarExp p₁) < s`, and
`1 / p₂ x = 1 / p₁ x - θ / n` everywhere, then there exists `C > 0` depending only on
`(n, θ, s, p₁, p₂)` such that for every degree-zero homogeneous `Ω ∈ Lˢ(Sⁿ⁻¹)` and every
`f : ℝⁿ → F` into an extended-normed space `F` with `AEMeasurable (fun y ↦ ‖f y‖ₑ) volume`,
`enormVarLpNorm p₂ (eRoughRieszPotential Ω θ f) volume ≤`
`ENNReal.ofReal C * eSphereLpNorm s Ω * enormVarLpNorm p₁ f volume`. -/
theorem exists_enormVarLpNorm_eRoughRieszPotential_le {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
      IsHomogeneousDegZero Ω → MemSphereLp s Ω →
      ∀ {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin n) → F),
        AEMeasurable (fun y ↦ ‖f y‖ₑ) volume →
        enormVarLpNorm p₂ (eRoughRieszPotential Ω θ f) volume ≤
          ENNReal.ofReal C * eSphereLpNorm s Ω * enormVarLpNorm p₁ f volume := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, _, hp₂, _, _, _⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨M, hM1, hmod_bd⟩ :=
    exists_lintegral_rpow_eRoughRieszPotential_le_of_modular_le_one
      hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨M, hM_pos, fun Ω hΩ hMem {F} _ f hf ↦ ?_⟩
  rw [← eRoughRieszPotential_enorm, ← enormVarLpNorm_enorm p₁ f volume]
  set u : E → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ
  rcases eq_or_ne (eSphereLpNorm s Ω) 0 with hΩ0 | hΩ_ne0
  · have hzero : eRoughRieszPotential Ω θ u = 0 := funext fun x ↦ by
      simp only [Pi.zero_apply, eRoughRieszPotential_def]
      have hsub := (Measure.measurePreserving_sub_left (volume : Measure E)
        x).quasiMeasurePreserving.ae
        (ae_zero_of_eSphereLpNorm_eq_zero (zero_lt_one.trans hs) hΩ hMem.1 hΩ0)
      exact (lintegral_congr_ae (hsub.mono fun y hy ↦ by
        simp only [Pi.zero_apply] at hy; simp [hy])).trans lintegral_zero
    rw [hzero, enormVarLpNorm_zero hp₂.isVariableExponent]; exact zero_le
  set κ : ℝ := sphereLpNorm s Ω
  have hκ_pos : 0 < κ := ENNReal.toReal_pos hΩ_ne0 hMem.2.ne
  have hκ_ofReal : ENNReal.ofReal κ = eSphereLpNorm s Ω := hMem.ofReal_sphereLpNorm
  set Ω₁ : E → ℝ := κ⁻¹ • Ω
  have hΩ₁_hom : IsHomogeneousDegZero Ω₁ := fun r hr x ↦ by
    simp only [Ω₁, Pi.smul_apply, smul_eq_mul, hΩ hr x]
  have hΩ₁_norm : eSphereLpNorm s Ω₁ = 1 := by
    rw [eSphereLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hκ_pos.le),
      ENNReal.ofReal_inv_of_pos hκ_pos, hκ_ofReal,
      ENNReal.inv_mul_cancel hΩ_ne0 hMem.2.ne]
  have hΩ₁_mem : MemSphereLp s Ω₁ :=
    ⟨hMem.1.const_smul κ⁻¹, hΩ₁_norm.trans_lt ENNReal.one_lt_top⟩
  have hΩ_scale : Ω = κ • Ω₁ := by
    ext z; dsimp only [Ω₁, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul]
  have hRP_scale : eRoughRieszPotential Ω θ u =
      fun x ↦ eSphereLpNorm s Ω * eRoughRieszPotential Ω₁ θ u x := by
    funext x
    conv_lhs => rw [hΩ_scale]
    rw [eRoughRieszPotential_const_smul_kernel, Real.eNorm_eq_ofReal hκ_pos.le, hκ_ofReal]
  rw [hRP_scale, enormVarLpNorm_const_mul hp₂.isVariableExponent hMem.2.ne]
  set lam : ℝ≥0∞ := enormVarLpNorm p₁ u volume
  rcases eq_or_ne lam 0 with hlam0 | hlam_ne0
  · have hu0 : u =ᵐ[volume] 0 :=
      (enormVarLpNorm_ennreal_eq_zero_iff hp₁.isVariableExponent hf).mp hlam0
    have hRP0 : eRoughRieszPotential Ω₁ θ u = 0 := funext fun x ↦ by
      simpa using eRoughRieszPotential_congr_ae (Ω := Ω₁) (θ := θ) (f := u) (g := (0 : E → ℝ≥0∞))
        (hu0.mono fun y hy ↦ by simp [hy]) x
    rw [hRP0, enormVarLpNorm_zero hp₂.isVariableExponent, mul_zero]; exact zero_le
  rcases eq_or_ne lam ⊤ with hlam_top | hlam_ne_top
  · rw [hlam_top, ENNReal.mul_top
      (mul_ne_zero (ENNReal.ofReal_pos.mpr hM_pos).ne' hΩ_ne0)]
    exact le_top
  have hlam_pos : 0 < lam := pos_iff_ne_zero.mpr hlam_ne0
  have hlam_lt_top : lam < ⊤ := lt_top_iff_ne_top.mpr hlam_ne_top
  have hinv_top : lam⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hlam_ne0
  set v : E → ℝ≥0∞ := fun y ↦ lam⁻¹ * u y
  have hv_mod : ∫⁻ y, (v y) ^ p₁ y ≤ 1 := by
    simpa only [v, eNorm_eq_self, div_eq_mul_inv, mul_comm (u _)] using
      enormVarLpModular_div_enormVarLpNorm_le_one hp₁.isVariableExponent hlam_pos hlam_lt_top
  have hRPv_mod : ∫⁻ x, ‖eRoughRieszPotential Ω₁ θ v x‖ₑ ^ p₂ x ≤ ENNReal.ofReal M := by
    simpa only [eNorm_eq_self] using hmod_bd Ω₁ hΩ₁_hom hΩ₁_mem hΩ₁_norm.le
      v (hf.const_mul lam⁻¹) hv_mod
  have hRPv_norm : enormVarLpNorm p₂ (eRoughRieszPotential Ω₁ θ v) volume ≤ ENNReal.ofReal M :=
    enormVarLpNorm_le_of_modular_le hp₂.isVariableExponent hRPv_mod
      (ENNReal.one_le_ofReal.mpr hM1) ENNReal.ofReal_lt_top
  have hRPv_eq : eRoughRieszPotential Ω₁ θ v =
      fun x ↦ lam⁻¹ * eRoughRieszPotential Ω₁ θ u x :=
    funext fun x ↦ eRoughRieszPotential_const_mul_ennreal Ω₁ θ hinv_top u x
  rw [hRPv_eq, enormVarLpNorm_const_mul hp₂.isVariableExponent hinv_top] at hRPv_norm
  have hmul := mul_le_mul_right hRPv_norm lam
  rw [← mul_assoc, ENNReal.mul_inv_cancel hlam_ne0 hlam_ne_top, one_mul, mul_comm lam] at hmul
  exact (mul_le_mul_right hmul (eSphereLpNorm s Ω)).trans_eq (by ring)

/-- Real Luxemburg-norm boundedness of `fun x ↦ (eRoughRieszPotential Ω θ f x).toReal` for
functions in `MemVarLp p₁ f volume`. -/
theorem exists_varLpNorm_eRoughRieszPotential_le {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
      IsHomogeneousDegZero Ω → MemSphereLp s Ω →
      ∀ {F : Type*} [SeminormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin n) → F),
        MemVarLp p₁ f volume →
        varLpNorm p₂ (fun x ↦ (eRoughRieszPotential Ω θ f x).toReal) volume ≤
          C * sphereLpNorm s Ω * varLpNorm p₁ f volume := by
  obtain ⟨_, _, hp₂, _, _, _⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨C, hC, hbd⟩ :=
    exists_enormVarLpNorm_eRoughRieszPotential_le hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  refine ⟨C, hC, fun Ω hΩ hMem {F} _ f hf ↦ ?_⟩
  have h1 : enormVarLpNorm p₂ (eRoughRieszPotential Ω θ f) volume ≤
      ENNReal.ofReal C * eSphereLpNorm s Ω * eVarLpNorm p₁ f volume := by
    simpa only [enormVarLpNorm_eq_eVarLpNorm] using
      hbd Ω hΩ hMem f hf.aestronglyMeasurable.eNorm
  have htop : ENNReal.ofReal C * eSphereLpNorm s Ω * eVarLpNorm p₁ f volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMem.2.ne)
      hf.eVarLpNorm_lt_top.ne
  have hmeas : AEMeasurable (eRoughRieszPotential Ω θ f) volume :=
    (measurable_eRoughRieszPotential (hMem.aestronglyMeasurable_volume hΩ).eNorm
      hf.aestronglyMeasurable.eNorm).aemeasurable
  have heq := eVarLpNorm_toReal_eq_enormVarLpNorm hp₂.isVariableExponent hmeas
    (h1.trans_lt (lt_top_iff_ne_top.mpr htop))
  rw [varLpNorm_def, varLpNorm_def, sphereLpNorm_def, ← ENNReal.toReal_ofReal hC.le,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono htop (heq.trans_le h1)

/-- Membership preservation under `eRoughRieszPotential Ω θ`: if `Ω` is homogeneous of degree zero
with `MemSphereLp s Ω` and `f ∈ L^{p₁(·)}(ℝⁿ; F)`, then `eRoughRieszPotential Ω θ f` is finite
almost everywhere and its real-valued representative
`fun x ↦ (eRoughRieszPotential Ω θ f x).toReal` belongs to `MemVarLp p₂ · volume`. -/
theorem MemVarLp.eRoughRieszPotential {n : ℕ} [NeZero n] {F : Type*} [SeminormedAddCommGroup F]
    {θ s : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → F}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ))
    (hΩ : IsHomogeneousDegZero Ω) (hMem : MemSphereLp s Ω) (hf : MemVarLp p₁ f volume) :
    MemVarLp p₂ (fun x ↦ (MeasureTheory.eRoughRieszPotential Ω θ f x).toReal) volume := by
  obtain ⟨_, _, hp₂, _, _, _⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨C, _, hbd⟩ :=
    exists_enormVarLpNorm_eRoughRieszPotential_le hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  have hfin : enormVarLpNorm p₂ (MeasureTheory.eRoughRieszPotential Ω θ f) volume < ⊤ :=
    (hbd Ω hΩ hMem f hf.aestronglyMeasurable.eNorm).trans_lt (by
      rw [enormVarLpNorm_eq_eVarLpNorm]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMem.2)
        hf.eVarLpNorm_lt_top)
  exact memVarLp_toReal_of_enormVarLpNorm_lt_top hp₂.isVariableExponent
    (measurable_eRoughRieszPotential (hMem.aestronglyMeasurable_volume hΩ).eNorm
      hf.aestronglyMeasurable.eNorm).aemeasurable hfin

/-- **Bochner-integral rough Riesz potential boundedness on variable Lebesgue spaces**: under the
hypotheses of `exists_enormVarLpNorm_eRoughRieszPotential_le`, the vector-valued rough fractional
integral `x ↦ ∫ y, (‖x - y‖ ^ (θ - n) * Ω (x - y)) • f y` satisfies a uniform
`L^{p₁(·)}(ℝⁿ) → L^{p₂(·)}(ℝⁿ)` extended Luxemburg-norm bound for every real normed space `F`. -/
theorem exists_eVarLpNorm_integral_roughRiesz_le {n : ℕ} [NeZero n] {θ s : ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : 0 < θ) (hs : 1 < s)
    (hp₁ : IsGlobalLogHolderVarExp volume p₁)
    (hmin₁ : 1 < varExpMin volume p₁)
    (hmax₁ : varExpMax volume p₁ < (n : ℝ) / θ)
    (hs_gt : varExpMax volume (conjVarExp p₁) < s)
    (hrel : ∀ x : EuclideanSpace ℝ (Fin n), 1 / p₂ x = 1 / p₁ x - θ / (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : EuclideanSpace ℝ (Fin n) → ℝ),
      IsHomogeneousDegZero Ω → MemSphereLp s Ω →
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : EuclideanSpace ℝ (Fin n) → F),
        AEMeasurable (fun y ↦ ‖f y‖ₑ) volume →
        eVarLpNorm p₂ (fun x ↦ ∫ y, (‖x - y‖ ^ (θ - (n : ℝ)) * Ω (x - y)) • f y) volume ≤
          ENNReal.ofReal C * eSphereLpNorm s Ω * eVarLpNorm p₁ f volume := by
  obtain ⟨_, _, hp₂, _, _, _⟩ :=
    rough_sobolev_varExp_props hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  obtain ⟨C, hC, hbd⟩ :=
    exists_enormVarLpNorm_eRoughRieszPotential_le hθ hs hp₁ hmin₁ hmax₁ hs_gt hrel
  refine ⟨C, hC, fun Ω hΩ hMem {F} _ _ f hf ↦ ?_⟩
  rw [← enormVarLpNorm_eq_eVarLpNorm, ← enormVarLpNorm_eq_eVarLpNorm]
  exact (enormVarLpNorm_mono_ae hp₂.isVariableExponent.ae_nonneg
    (Eventually.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using enorm_integral_roughRiesz_le Ω θ f x)).trans
    (hbd Ω hΩ hMem f hf)

end Boundedness

/-! ### 4. Coordinate Rough Kernel and Radial Log-Hölder Witness (`cor:varlp-rough-riesz-witness`)
-/

section Witness

/-- Non-vacuity witness for `exists_enormVarLpNorm_eRoughRieszPotential_le` on the normalized
coordinate rough kernel `coordRoughKernel n i` (with strictly positive spherical `Lˢ` norm) and
the non-constant radial log-Hölder exponent `radialLogHolderVarExp c ε` whenever `0 < θ`, `1 < s`,
`1 < c`, `0 < ε`, `c + ε < n / θ`, and `c / (c - 1) < s`. -/
theorem exists_enormVarLpNorm_eRoughRieszPotential_coordRoughKernel_radialLogHolder
    {n : ℕ} [NeZero n] (i : Fin n) {θ s c ε : ℝ}
    (hθ : 0 < θ) (hs : 1 < s) (hc : 1 < c) (hε : 0 < ε)
    (hmax : c + ε < (n : ℝ) / θ) (hs_gt : c / (c - 1) < s) :
    ∃ C : ℝ, 0 < C ∧ 0 < eSphereLpNorm s (coordRoughKernel n i) ∧
      ∀ {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin n) → F),
        AEMeasurable (fun y ↦ ‖f y‖ₑ) volume →
        enormVarLpNorm
            (fun x : EuclideanSpace ℝ (Fin n) ↦
              (1 / radialLogHolderVarExp c ε x - θ / (n : ℝ))⁻¹)
            (eRoughRieszPotential (coordRoughKernel n i) θ f) volume ≤
          ENNReal.ofReal C * eSphereLpNorm s (coordRoughKernel n i) *
            enormVarLpNorm (radialLogHolderVarExp c ε) f volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := nontrivial_euclideanSpace
  have hpos_sph : 0 < eSphereLpNorm s (coordRoughKernel n i) := by
    have hreal := sphereLpNorm_coordRoughKernel_pos i (zero_lt_one.trans hs)
    rw [← (memSphereLp_coordRoughKernel n i s).ofReal_sphereLpNorm]
    exact ENNReal.ofReal_pos.mpr hreal
  set p₁ : E → ℝ := radialLogHolderVarExp c ε
  have hp₁ : IsGlobalLogHolderVarExp (volume : Measure E) p₁ :=
    isGlobalLogHolderVarExp_radialLogHolderVarExp volume hc.le hε
  have hmin₁_eq : varExpMin (volume : Measure E) p₁ = c :=
    varExpMin_radialLogHolderVarExp volume hc.le hε
  have hmin₁ : 1 < varExpMin (volume : Measure E) p₁ := hmin₁_eq ▸ hc
  have hmax₁ : varExpMax (volume : Measure E) p₁ < (n : ℝ) / θ := by
    rwa [varExpMax_radialLogHolderVarExp volume hc.le hε]
  have hs_conj : varExpMax (volume : Measure E) (conjVarExp p₁) < s := by
    rwa [varExpMax_conjVarExp hp₁.isVariableExponent hmin₁, hmin₁_eq]
  obtain ⟨C, hC, hbd⟩ := exists_enormVarLpNorm_eRoughRieszPotential_le hθ hs hp₁ hmin₁ hmax₁ hs_conj
    (p₂ := fun x : E ↦ (1 / p₁ x - θ / (n : ℝ))⁻¹) (fun _ ↦ by simp)
  exact ⟨C, hC, hpos_sph, fun {F} _ f hf ↦
    hbd (coordRoughKernel n i) (isHomogeneousDegZero_coordRoughKernel n i)
      (memSphereLp_coordRoughKernel n i s) f hf⟩

end Witness

end MeasureTheory
