/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Analysis.Sobolev.Poincare.Planar
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Exponential
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# Planar Gagliardo–Nirenberg inequalities and Lions' vanishing lemma

Let `E` be a two-dimensional real inner product space equipped with its Borel `σ`-algebra and an
additive Haar measure `μ`. In dimension two, the Sobolev space `W^{1,2}(E)` fails to embed into
`L^∞(E)`, yet embeds continuously into `L^p(E)` for every finite exponent `2 ≤ p < ∞` via the
multiplicative planar Gagliardo–Nirenberg inequality

`∫_E |u(x)|^p dμ(x) ≤ C_p ‖∇u‖_2^{p - 2} ‖u‖_2^2`.

This module establishes the full scale of planar Gagliardo–Nirenberg inequalities on `W^{1,2}(E)`
and applies the `p = 4` case together with a uniform-overlap lattice cutoff partition to prove
Lions' vanishing lemma in dimension two.

## Main declarations

* `Sobolev.memLp_value_even_of_finrank_eq_two` and
  `Sobolev.integral_pow_value_le_of_finrank_eq_two`: even-exponent `L^{2n+2}` membership and moment
  bounds on `W^{1,2}(E)` obtained from compactly supported `C¹` moment estimates by density and
  Fatou's lemma.
* `Sobolev.memLp_value_of_finrank_eq_two`, `Sobolev.exists_planar_gagliardoNirenberg_const`,
  `Sobolev.eLpNorm_value_le_of_integral_rpow_le`,
  `Sobolev.exists_planar_gagliardoNirenberg_eLpNorm`, `Sobolev.exists_planar_sobolev_eLpNorm_le`,
  and `Sobolev.exists_planar_sobolev_norm_toLp_le`: real-exponent `2 ≤ p < ∞` `L^p` membership,
  multiplicative Gagliardo–Nirenberg bounds, and continuous `W^{1,2}(E) ↪ L^p(E)` norm estimates
  via Hölder interpolation.
* `Sobolev.exists_integral_pow_four_le_of_ball_sq_le`: quantitative planar Lions `L^4` estimate
  `∫ |u|^4 ≤ C (sup_y ∫_{B(y, ρ)} u^2) ‖u‖_{W^{1,2}}^2`.
* `Sobolev.tendsto_integral_rpow_zero_of_vanishing_planar` and
  `Sobolev.tendsto_integral_rpow_zero_of_iSup_vanishing_planar`: Lions' vanishing lemma in
  dimension two (`∫ |u_n|^p → 0` for every `2 < p < ∞`).

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
* P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The locally
  compact case, part 2*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 223–283.
* M. Willem, *Minimax Theorems*, Progress in Nonlinear Differential Equations and Their
  Applications 24, Birkhäuser, 1996, Lemma 1.21.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TauCeti Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Nat

namespace Sobolev

/-! ### Even-power planar Gagliardo–Nirenberg bounds -/

section EvenMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem pow_two_mul_add_two_nonneg (n : ℕ) (t : ℝ) : 0 ≤ t ^ (2 * n + 2) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
  positivity

private theorem lintegral_pow_value_ofTestFunctionₗ_le (hE : finrank ℝ E = 2)
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens E), ℝ)) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((W1p.value (W1p.ofTestFunctionₗ μ ⊤ 2 ψ) x) ^ (2 * n + 2)) ∂μ ≤
      ENNReal.ofReal (((lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ) *
        ‖W1p.gradient (W1p.ofTestFunctionₗ μ ⊤ 2 ψ)‖ ^ 2) ^ n *
          ((n + 1)! : ℝ) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ μ ⊤ 2 ψ)‖ ^ 2) := by
  set U := W1p.ofTestFunctionₗ μ ⊤ 2 ψ
  have hv : (W1p.value U : E → ℝ) =ᵐ[μ] ψ := W1p.value_ofTestFunctionₗ_top_ae ψ
  have hint : Integrable (fun x ↦ (ψ x) ^ (2 * n + 2)) μ :=
    (ψ.continuous.pow _).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.comp_left (g := (· ^ (2 * n + 2))) (by simp))
  rw [W1p.norm_gradient_ofTestFunctionₗ_top_sq, W1p.norm_value_ofTestFunctionₗ_top_sq]
  calc ∫⁻ x, ENNReal.ofReal ((W1p.value U x) ^ (2 * n + 2)) ∂μ
      = ∫⁻ x, ENNReal.ofReal ((ψ x) ^ (2 * n + 2)) ∂μ :=
        lintegral_congr_ae (hv.mono fun x hx ↦ by simp only [hx])
    _ = ENNReal.ofReal (∫ x, (ψ x) ^ (2 * n + 2) ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x ↦ pow_two_mul_add_two_nonneg n (ψ x))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (integral_pow_le_mul_factorial_sq_mul μ hE (ψ.contDiff.of_le (by exact_mod_cast le_top))
          ψ.hasCompactSupport n)

private theorem lintegral_pow_value_le_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (u : W1p μ ⊤ 2) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((W1p.value u x) ^ (2 * n + 2)) ∂μ ≤
      ENNReal.ofReal (((lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ) *
        ‖W1p.gradient u‖ ^ 2) ^ n * ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2) := by
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ)
  obtain ⟨U, hU, hlim⟩ := mem_closure_iff_seq_limit.mp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := μ) (p := 2) ENNReal.ofNat_ne_top u)
  choose ψ hψ using hU
  have hval : Tendsto (fun k ↦ W1p.value (U k)) atTop (𝓝 (W1p.value u)) := by
    have h := ((W1p.valueL (mu := μ) (Omega := ⊤) (p := 2)).continuous.tendsto u).comp hlim
    simpa only [Function.comp_def, W1p.valueL_apply] using h
  have hgrad : Tendsto (fun k ↦ W1p.gradient (U k)) atTop (𝓝 (W1p.gradient u)) := by
    have h := ((W1p.gradientL (mu := μ) (Omega := ⊤) (p := 2)).continuous.tendsto u).comp hlim
    simpa only [Function.comp_def, W1p.gradientL_apply] using h
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hns
  set F : ℕ → E → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal ((W1p.value (U (ns i)) x) ^ (2 * n + 2))
  have hF : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) atTop
      (𝓝 (ENNReal.ofReal ((W1p.value u x) ^ (2 * n + 2)))) :=
    hns.mono fun x hx ↦ (ENNReal.continuous_ofReal.tendsto _).comp (hx.pow (2 * n + 2))
  have hFm (i : ℕ) : AEMeasurable (F i) μ :=
    ((W1p.memLp_value (U (ns i))).aestronglyMeasurable.pow (2 * n + 2)).aemeasurable.ennreal_ofReal
  have hbound : ∀ i, ∫⁻ x, F i x ∂μ ≤
      ENNReal.ofReal ((G * ‖W1p.gradient (U (ns i))‖ ^ 2) ^ n *
        ((n + 1)! : ℝ) ^ 2 * ‖W1p.value (U (ns i))‖ ^ 2) := fun i ↦ by
    simp only [F, ← hψ (ns i)]
    exact lintegral_pow_value_ofTestFunctionₗ_le hE (ψ (ns i)) n
  have hlimb : Tendsto
      (fun i ↦ ENNReal.ofReal ((G * ‖W1p.gradient (U (ns i))‖ ^ 2) ^ n *
        ((n + 1)! : ℝ) ^ 2 * ‖W1p.value (U (ns i))‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((G * ‖W1p.gradient u‖ ^ 2) ^ n *
        ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hg := ((hgrad.comp hmono.tendsto_atTop).norm.pow 2).const_mul G
    have hv := (hval.comp hmono.tendsto_atTop).norm.pow 2
    exact ((hg.pow n).mul_const (((n + 1)! : ℝ) ^ 2)).mul hv
  calc ∫⁻ x, ENNReal.ofReal ((W1p.value u x) ^ (2 * n + 2)) ∂μ
      = ∫⁻ x, liminf (fun i ↦ F i x) atTop ∂μ :=
        lintegral_congr_ae (hF.mono fun x hx ↦ hx.liminf_eq.symm)
    _ ≤ liminf (fun i ↦ ∫⁻ x, F i x ∂μ) atTop := lintegral_liminf_le' hFm
    _ ≤ liminf (fun i ↦ ENNReal.ofReal ((G * ‖W1p.gradient (U (ns i))‖ ^ 2) ^ n *
          ((n + 1)! : ℝ) ^ 2 * ‖W1p.value (U (ns i))‖ ^ 2)) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
    _ = ENNReal.ofReal ((G * ‖W1p.gradient u‖ ^ 2) ^ n *
          ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2) := hlimb.liminf_eq

private theorem enorm_rpow_even_eq_ofReal (n : ℕ) (t : ℝ) :
    ‖t‖ₑ ^ (2 * (n : ℝ) + 2) = ENNReal.ofReal (t ^ (2 * n + 2)) := by
  rw [Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg t) (by positivity)]
  congr 1
  rw [show (2 * (n : ℝ) + 2) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    pow_abs, abs_of_nonneg (pow_two_mul_add_two_nonneg n t)]

private theorem integrable_pow_value_even (hE : finrank ℝ E = 2) (u : W1p μ ⊤ 2) (n : ℕ) :
    Integrable (fun x ↦ (W1p.value u x) ^ (2 * n + 2)) μ := by
  refine ⟨(W1p.memLp_value u).aestronglyMeasurable.pow (2 * n + 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun x ↦ pow_two_mul_add_two_nonneg n (W1p.value u x))]
  exact (lintegral_pow_value_le_of_finrank_eq_two hE u n).trans_lt ENNReal.ofReal_lt_top

/-- Every function in the planar Sobolev space `W^{1,2}(E)` belongs to `L^{2n+2}(E)` for all
`n : ℕ`. -/
theorem memLp_value_even_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (u : W1p μ ⊤ 2) (n : ℕ) :
    MemLp (W1p.value u : E → ℝ) (2 * n + 2 : ℝ≥0∞) μ := by
  have hm := (W1p.memLp_value u).aestronglyMeasurable
  have hp0 : (2 * (n : ℝ≥0∞) + 2) ≠ 0 := by positivity
  have hptop : (2 * (n : ℝ≥0∞) + 2) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top n), by simp⟩
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop hm).mpr ?_
  have htoReal : (2 * (n : ℝ≥0∞) + 2).toReal = 2 * (n : ℝ) + 2 := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top n)) (by simp),
      ENNReal.toReal_mul]
    simp
  rw [htoReal, lintegral_congr fun x ↦ enorm_rpow_even_eq_ofReal n (W1p.value u x)]
  exact (lintegral_pow_value_le_of_finrank_eq_two hE u n).trans_lt ENNReal.ofReal_lt_top

/-- **Even-power planar Gagliardo–Nirenberg inequality on `W^{1,2}(E)`.** For every `n : ℕ` and
`u ∈ W^{1,2}(E)` in dimension two,
`∫ u^{2n+2} ≤ (G ‖∇u‖₂²)^n ((n+1)!)² ‖u‖₂²`, where `G` is the planar Gagliardo–Nirenberg–Sobolev
constant `lintegralPowLePowLIntegralFDerivConst μ 2`. -/
theorem integral_pow_value_le_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (u : W1p μ ⊤ 2) (n : ℕ) :
    ∫ x, (W1p.value u x) ^ (2 * n + 2) ∂μ ≤
      ((lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ) * ‖W1p.gradient u‖ ^ 2) ^ n *
        ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2 := by
  have hint := integrable_pow_value_even hE u n
  have hle := lintegral_pow_value_le_of_finrank_eq_two hE u n
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ pow_two_mul_add_two_nonneg n (W1p.value u x))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

end EvenMoments

/-! ### Hölder `L^p` interpolation and real-exponent Gagliardo–Nirenberg -/

section Interpolation

variable {E : Type*} [MeasurableSpace E]

private theorem lintegral_enorm_rpow_le_mul {μ : Measure E} {f : E → ℝ}
    (hf : AEMeasurable f μ) {a b p : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ^ a ∂μ) ^ ((b - p) / (b - a)) *
        (∫⁻ x, ‖f x‖ₑ ^ b ∂μ) ^ ((p - a) / (b - a)) := by
  set θ : ℝ := (p - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hba
  have h1θeq : 1 - θ = (b - p) / (b - a) := by simp only [θ]; field_simp; ring
  have h1θ0 : 0 < 1 - θ := by rw [h1θeq]; exact div_pos (by linarith) hba
  have hconj : (1 - θ)⁻¹.HolderConjugate θ⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_inv_iff₀.mpr ⟨h1θ0, by linarith⟩, ?_⟩
    simp only [inv_inv]
    ring
  have hprod : ∀ x, ‖f x‖ₑ ^ p = ‖f x‖ₑ ^ (a * (1 - θ)) * ‖f x‖ₑ ^ (b * θ) := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg ha.le h1θ0.le)
      (mul_nonneg (by linarith) hθ0.le)]
    congr 1
    simp only [θ]
    field_simp
    ring
  have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    (hf.eNorm.pow_const (a * (1 - θ))) (hf.eNorm.pow_const (b * θ))
  have hpow1 : ∀ x, (‖f x‖ₑ ^ (a * (1 - θ))) ^ (1 - θ)⁻¹ = ‖f x‖ₑ ^ a := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel_right₀ h1θ0.ne']
  have hpow2 : ∀ x, (‖f x‖ₑ ^ (b * θ)) ^ θ⁻¹ = ‖f x‖ₑ ^ b := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel_right₀ hθ0.ne']
  simp only [hpow1, hpow2, one_div, inv_inv] at hmul
  rw [← h1θeq]
  calc ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
      = ∫⁻ x, ‖f x‖ₑ ^ (a * (1 - θ)) * ‖f x‖ₑ ^ (b * θ) ∂μ := lintegral_congr hprod
    _ ≤ _ := hmul

private theorem integral_abs_rpow_le_mul {μ : Measure E} {f : E → ℝ}
    {a b p : ℝ} (ha : 0 < a) (hap : a < p) (hpb : p < b)
    (hfa : MemLp f (ENNReal.ofReal a) μ) (hfb : MemLp f (ENNReal.ofReal b) μ) :
    ∫ x, |f x| ^ p ∂μ ≤
      (∫ x, |f x| ^ a ∂μ) ^ ((b - p) / (b - a)) *
        (∫ x, |f x| ^ b ∂μ) ^ ((p - a) / (b - a)) := by
  have hb : 0 < b := by linarith
  have hp : 0 < p := by linarith
  have hba : 0 < b - a := by linarith
  have h1 : 0 ≤ (b - p) / (b - a) := div_nonneg (by linarith) hba.le
  have h2 : 0 ≤ (p - a) / (b - a) := div_nonneg (by linarith) hba.le
  have hia : Integrable (fun x ↦ |f x| ^ a) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal ha.le] using
      hfa.integrable_norm_rpow (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  have hib : Integrable (fun x ↦ |f x| ^ b) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hb.le] using
      hfb.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top
  have hlin := lintegral_enorm_rpow_le_mul hfa.aestronglyMeasurable.aemeasurable ha hap hpb
  have heq : ∀ (r : ℝ) (hr : 0 < r),
      ∫⁻ x, ‖f x‖ₑ ^ r ∂μ = ∫⁻ x, ENNReal.ofReal (|f x| ^ r) ∂μ := fun r hr ↦
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
  have hlin_fin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ∞ := by
    refine hlin.trans_lt ?_
    rw [heq a ha, heq b hb,
      ← ofReal_integral_eq_lintegral_ofReal hia (Eventually.of_forall fun _ ↦ by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hib (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg h1 ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg h2 ENNReal.ofReal_ne_top)
  have hfp : MemLp f (ENNReal.ofReal p) μ :=
    (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hfa.aestronglyMeasurable).mpr
      (by rwa [ENNReal.toReal_ofReal hp.le])
  have hip : Integrable (fun x ↦ |f x| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hfp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [heq p hp, heq a ha, heq b hb,
    ← ofReal_integral_eq_lintegral_ofReal hip (Eventually.of_forall fun _ ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hia (Eventually.of_forall fun _ ↦ by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hib (Eventually.of_forall fun _ ↦ by positivity)] at hlin
  have ha0 : 0 ≤ ∫ x, |f x| ^ a ∂μ := integral_nonneg fun _ ↦ by positivity
  have hb0 : 0 ≤ ∫ x, |f x| ^ b ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg ha0 h1, ENNReal.ofReal_rpow_of_nonneg hb0 h2,
    ← ENNReal.ofReal_mul (by positivity)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlin

end Interpolation

section RealExponents

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_abs_sq_eq_norm_value_sq {μ : Measure E} [μ.IsAddHaarMeasure]
    (u : W1p μ ⊤ 2) :
    ∫ x, |W1p.value u x| ^ (2 : ℝ) ∂μ = ‖W1p.value u‖ ^ 2 := by
  have h := W1p.integral_value_sq_eq_norm_value_sq u
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])

variable [FiniteDimensional ℝ E]

/-- Every function in the planar Sobolev space `W^{1,2}(E)` belongs to `L^p(E)` for every real
exponent `2 ≤ p`. -/
theorem memLp_value_of_finrank_eq_two {μ : Measure E} [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {p : ℝ} (hp : 2 ≤ p) (u : W1p μ ⊤ 2) :
    MemLp (W1p.value u : E → ℝ) (ENNReal.ofReal p) μ := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · simpa using W1p.memLp_value u
  · set n : ℕ := ⌈p / 2⌉₊
    have hpb : p < 2 * (n : ℝ) + 2 := by linarith [Nat.le_ceil (p / 2)]
    have hm := (W1p.memLp_value u).aestronglyMeasurable
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top hm).mpr ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
    have hlin := lintegral_enorm_rpow_le_mul hm.aemeasurable two_pos hlt hpb
    have h2lt : ∫⁻ x, ‖W1p.value u x‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
      have h2' := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp) (by simp) hm).mp
        (W1p.memLp_value u).eLpNorm_lt_top
      simpa using h2'
    have hblt : ∫⁻ x, ‖W1p.value u x‖ₑ ^ (2 * (n : ℝ) + 2) ∂μ < ∞ := by
      rw [lintegral_congr fun x ↦ enorm_rpow_even_eq_ofReal n (W1p.value u x)]
      exact (lintegral_pow_value_le_of_finrank_eq_two hE u n).trans_lt ENNReal.ofReal_lt_top
    have hba : 0 < 2 * (n : ℝ) + 2 - 2 := by linarith
    exact hlin.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) hba.le) h2lt.ne)
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) hba.le) hblt.ne))

/-- **Planar Gagliardo–Nirenberg inequality (`2 ≤ p < ∞`).** In dimension two, for every real
exponent `2 ≤ p`, there is a constant `C > 0` depending only on `μ` and `p` such that every
`u ∈ W^{1,2}(E)` satisfies
`∫ |u(x)|^p dμ(x) ≤ C ‖∇u‖₂^{p - 2} ‖u‖₂²`. -/
theorem exists_planar_gagliardoNirenberg_const (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > 0, ∀ u : W1p μ ⊤ 2,
      ∫ x, |W1p.value u x| ^ p ∂μ ≤
        C * ‖W1p.gradient u‖ ^ (p - 2) * ‖W1p.value u‖ ^ 2 := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [sub_self, Real.rpow_zero, one_mul, one_mul, integral_abs_sq_eq_norm_value_sq]
  · set n : ℕ := ⌈p / 2⌉₊
    have hn_pos : 0 < (n : ℝ) :=
      lt_of_lt_of_le (by linarith : (0 : ℝ) < p / 2) (Nat.le_ceil (p / 2))
    have hpb : p < 2 * (n : ℝ) + 2 := by linarith [Nat.le_ceil (p / 2)]
    set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ)
    set θ : ℝ := (p - 2) / (2 * (n : ℝ))
    have hθ0 : 0 < θ := div_pos (by linarith) (by positivity)
    have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    set C₀ : ℝ := (G ^ n * ((n + 1)! : ℝ) ^ 2) ^ θ
    refine ⟨C₀ + 1, by positivity, fun u ↦ ?_⟩
    have h2 : MemLp (W1p.value u : E → ℝ) (ENNReal.ofReal 2) μ := by simpa using W1p.memLp_value u
    have hb : MemLp (W1p.value u : E → ℝ) (ENNReal.ofReal (2 * (n : ℝ) + 2)) μ := by
      have hcast : ENNReal.ofReal (2 * (n : ℝ) + 2) = (2 * n + 2 : ℝ≥0∞) := by
        rw [show (2 * (n : ℝ) + 2) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring,
          ENNReal.ofReal_natCast]
        push_cast; rfl
      rw [hcast]
      exact memLp_value_even_of_finrank_eq_two hE u n
    have hinterp := integral_abs_rpow_le_mul two_pos hlt hpb h2 hb
    have hsub : 2 * (n : ℝ) + 2 - 2 = 2 * (n : ℝ) := by ring
    have h1θ : (2 * (n : ℝ) + 2 - p) / (2 * (n : ℝ) + 2 - 2) = 1 - θ := by
      rw [hsub]; simp only [θ]; field_simp; ring
    have hθeq : (p - 2) / (2 * (n : ℝ) + 2 - 2) = θ := by rw [hsub]
    rw [h1θ, hθeq, integral_abs_sq_eq_norm_value_sq] at hinterp
    have hbeven : ∫ x, |W1p.value u x| ^ (2 * (n : ℝ) + 2) ∂μ =
        ∫ x, (W1p.value u x) ^ (2 * n + 2) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only
        rw [show (2 * (n : ℝ) + 2) = ((2 * n + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
          pow_abs, abs_of_nonneg (pow_two_mul_add_two_nonneg n _)])
    have hmom := integral_pow_value_le_of_finrank_eq_two hE u n
    have hnn : 0 ≤ ∫ x, (W1p.value u x) ^ (2 * n + 2) ∂μ :=
      integral_nonneg fun x ↦ pow_two_mul_add_two_nonneg n _
    have hG0 : 0 ≤ G := NNReal.coe_nonneg _
    have hmul_eq :
        ((G * ‖W1p.gradient u‖ ^ 2) ^ n * ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2) ^ θ =
          C₀ * ‖W1p.gradient u‖ ^ (p - 2) * (‖W1p.value u‖ ^ 2) ^ θ := by
      have hre : (G * ‖W1p.gradient u‖ ^ 2) ^ n * ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2 =
          (G ^ n * ((n + 1)! : ℝ) ^ 2) * (‖W1p.gradient u‖ ^ (2 * n)) * ‖W1p.value u‖ ^ 2 := by
        rw [mul_pow, ← pow_mul]; ring
      rw [hre, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      congr 1; congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; simp only [θ, Nat.cast_mul, Nat.cast_ofNat]; field_simp
    have hval_rpow : (‖W1p.value u‖ ^ 2) ^ (1 - θ) * (‖W1p.value u‖ ^ 2) ^ θ =
        ‖W1p.value u‖ ^ 2 := by
      rw [← Real.rpow_add' (sq_nonneg _) (by linarith : (1 - θ) + θ ≠ 0)]; simp
    calc ∫ x, |W1p.value u x| ^ p ∂μ
        ≤ (‖W1p.value u‖ ^ 2) ^ (1 - θ) *
            (∫ x, |W1p.value u x| ^ (2 * (n : ℝ) + 2) ∂μ) ^ θ := hinterp
      _ ≤ (‖W1p.value u‖ ^ 2) ^ (1 - θ) *
            ((G * ‖W1p.gradient u‖ ^ 2) ^ n * ((n + 1)! : ℝ) ^ 2 * ‖W1p.value u‖ ^ 2) ^ θ := by
          rw [hbeven]; gcongr
      _ = C₀ * ‖W1p.gradient u‖ ^ (p - 2) *
            ((‖W1p.value u‖ ^ 2) ^ (1 - θ) * (‖W1p.value u‖ ^ 2) ^ θ) := by rw [hmul_eq]; ring
      _ = C₀ * ‖W1p.gradient u‖ ^ (p - 2) * ‖W1p.value u‖ ^ 2 := by rw [hval_rpow]
      _ ≤ (C₀ + 1) * ‖W1p.gradient u‖ ^ (p - 2) * ‖W1p.value u‖ ^ 2 := by
          nlinarith [show 0 ≤ ‖W1p.gradient u‖ ^ (p - 2) * ‖W1p.value u‖ ^ 2 by positivity]

/-- Transfer from the `p`-th moment planar Gagliardo–Nirenberg inequality to the corresponding
`eLpNorm` estimate. -/
theorem eLpNorm_value_le_of_integral_rpow_le {μ : Measure E} [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {p C : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C) (u : W1p μ ⊤ 2)
    (h : ∫ x, |W1p.value u x| ^ p ∂μ ≤ C * ‖W1p.gradient u‖ ^ (p - 2) * ‖W1p.value u‖ ^ 2) :
    eLpNorm (W1p.value u : E → ℝ) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C ^ (1 / p) * ‖W1p.gradient u‖ ^ (1 - 2 / p) *
        ‖W1p.value u‖ ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hm := (W1p.memLp_value u).aestronglyMeasurable
  have hmem := memLp_value_of_finrank_eq_two hE hp u
  have hint : Integrable (fun x ↦ |W1p.value u x| ^ p) μ := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le]
  have heq : (∫⁻ x, ‖W1p.value u x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, |W1p.value u x| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (∫ x, |W1p.value u x| ^ p ∂μ) ^ (1 / p)
      ≤ (C * ‖W1p.gradient u‖ ^ (p - 2) * ‖W1p.value u‖ ^ 2) ^ (1 / p) := by gcongr
    _ = C ^ (1 / p) * (‖W1p.gradient u‖ ^ (p - 2)) ^ (1 / p) * (‖W1p.value u‖ ^ 2) ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC (by positivity)]
    _ = C ^ (1 / p) * ‖W1p.gradient u‖ ^ (1 - 2 / p) * ‖W1p.value u‖ ^ (2 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        · congr 1; congr 1; field_simp
        · congr 1; push_cast; field_simp

/-- **Planar Gagliardo–Nirenberg inequality in `eLpNorm` form.** In dimension two, for every
`2 ≤ p < ∞`, there exists `C > 0` such that every `u ∈ W^{1,2}(E)` satisfies
`‖u‖_{L^p} ≤ C^{1/p} ‖∇u‖₂^{1 - 2/p} ‖u‖₂^{2/p}`. -/
theorem exists_planar_gagliardoNirenberg_eLpNorm (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > 0, ∀ u : W1p μ ⊤ 2,
      eLpNorm (W1p.value u : E → ℝ) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (C ^ (1 / p) * ‖W1p.gradient u‖ ^ (1 - 2 / p) *
          ‖W1p.value u‖ ^ (2 / p)) := by
  obtain ⟨C, hC, hGN⟩ := exists_planar_gagliardoNirenberg_const μ hE hp
  exact ⟨C, hC, fun u ↦ eLpNorm_value_le_of_integral_rpow_le hE hp hC.le u (hGN u)⟩

/-- **Continuous planar Sobolev embedding `W^{1,2}(E) ↪ L^p(E)` (`2 ≤ p < ∞`) in `eLpNorm` form.**
In dimension two, for every real exponent `2 ≤ p`, there is a constant `C > 0` depending only on
`μ` and `p` such that every `u ∈ W^{1,2}(E)` satisfies
`eLpNorm (W1p.value u) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * ‖u‖)`. -/
theorem exists_planar_sobolev_eLpNorm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > 0, ∀ u : W1p μ ⊤ 2,
      eLpNorm (W1p.value u : E → ℝ) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, hGN⟩ := exists_planar_gagliardoNirenberg_eLpNorm μ hE hp
  have hp0 : 0 < p := by linarith
  have h1 : 0 ≤ 1 - 2 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have h2 : 0 ≤ 2 / p := by positivity
  refine ⟨C ^ (1 / p), Real.rpow_pos_of_pos hC _, fun u ↦ (hGN u).trans ?_⟩
  refine ENNReal.ofReal_le_ofReal ?_
  calc C ^ (1 / p) * ‖W1p.gradient u‖ ^ (1 - 2 / p) * ‖W1p.value u‖ ^ (2 / p)
      ≤ C ^ (1 / p) * ‖u‖ ^ (1 - 2 / p) * ‖u‖ ^ (2 / p) := by
        have hgl := W1p.norm_gradient_le u
        have hvl := W1p.norm_value_le u
        gcongr
    _ = C ^ (1 / p) * (‖u‖ ^ (1 - 2 / p) * ‖u‖ ^ (2 / p)) := by ring
    _ = C ^ (1 / p) * ‖u‖ := by
        rw [← Real.rpow_add' (norm_nonneg u) (by ring_nf; norm_num)]; simp

/-- **Continuous planar Sobolev embedding `W^{1,2}(E) ↪ L^p(E)` (`2 ≤ p < ∞`) in `Lp` norm form.**
In dimension two, for every real exponent `2 ≤ p`, there is a constant `C > 0` depending only on
`μ` and `p` such that every `u ∈ W^{1,2}(E)` has `L^p(μ)` norm at most `C * ‖u‖`. -/
theorem exists_planar_sobolev_norm_toLp_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > 0, ∀ u : W1p μ ⊤ 2,
      ‖(memLp_value_of_finrank_eq_two hE hp u).toLp (W1p.value u : E → ℝ)‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hGN⟩ := exists_planar_sobolev_eLpNorm_le μ hE hp
  refine ⟨C, hC, fun u ↦ ?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGN u)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end RealExponents

/-! ### Lions' vanishing lemma in dimension two -/

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def latticePoint (b : OrthonormalBasis (Fin 2) ℝ E) (ρ : ℝ) (k : Fin 2 → ℤ) : E :=
  (ρ / 2) • ∑ i : Fin 2, (k i : ℝ) • b i

private theorem inner_basis_latticePoint (b : OrthonormalBasis (Fin 2) ℝ E) (ρ : ℝ)
    (k : Fin 2 → ℤ) (i : Fin 2) :
    ⟪b i, latticePoint b ρ k⟫_ℝ = (ρ / 2) * (k i : ℝ) := by
  rw [latticePoint, inner_smul_right, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem exists_latticePoint_mem_closedBall (b : OrthonormalBasis (Fin 2) ℝ E)
    {ρ : ℝ} (hρ : 0 < ρ) (x : E) :
    ∃ k : Fin 2 → ℤ, x ∈ Metric.closedBall (latticePoint b ρ k) (ρ / 2) := by
  set s : ℝ := ρ / 2
  have hs : 0 < s := half_pos hρ
  set k : Fin 2 → ℤ := fun i ↦ round (⟪b i, x⟫_ℝ / s)
  refine ⟨k, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hcoord : ∀ i : Fin 2, |⟪b i, x⟫_ℝ - s * (k i : ℝ)| ≤ s / 2 := fun i ↦ by
    have hr := abs_sub_round (⟪b i, x⟫_ℝ / s)
    calc |⟪b i, x⟫_ℝ - s * (k i : ℝ)|
        = |s * (⟪b i, x⟫_ℝ / s - (k i : ℝ))| := by congr 1; field_simp
      _ = s * |⟪b i, x⟫_ℝ / s - (k i : ℝ)| := by rw [abs_mul, abs_of_pos hs]
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hr hs.le
      _ = s / 2 := by ring
  have hnorm_sq : ‖x - latticePoint b ρ k‖ ^ 2 ≤ s ^ 2 := by
    have hrepr : ∀ i : Fin 2, b.repr (x - latticePoint b ρ k) i = ⟪b i, x⟫_ℝ - s * (k i : ℝ) :=
      fun i ↦ by
        rw [OrthonormalBasis.repr_apply_apply, inner_sub_right, inner_basis_latticePoint]
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, hrepr, Fin.sum_univ_two]
    have h0 : |⟪b 0, x⟫_ℝ - s * (k 0 : ℝ)| ^ 2 ≤ (s / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
    have h1 : |⟪b 1, x⟫_ℝ - s * (k 1 : ℝ)| ^ 2 ≤ (s / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
    nlinarith [sq_nonneg s]
  nlinarith [norm_nonneg (x - latticePoint b ρ k), hs]

private theorem lattice_overlap_bound (b : OrthonormalBasis (Fin 2) ℝ E)
    {ρ : ℝ} (hρ : 0 < ρ) (S : Finset (Fin 2 → ℤ)) (x : E) :
    ∑ k ∈ S, (Metric.ball (latticePoint b ρ k) ρ).indicator (fun _ ↦ (1 : ℝ)) x ≤ 16 := by
  set s : ℝ := ρ / 2
  have hs : 0 < s := half_pos hρ
  set T : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun i : Fin 2 ↦
      Finset.Icc (⌊⟪b i, x⟫_ℝ / s⌋ - 1) (⌊⟪b i, x⟫_ℝ / s⌋ + 2)
  have hsub : ∀ k ∈ S, x ∈ Metric.ball (latticePoint b ρ k) ρ → k ∈ T := fun k _ hk ↦ by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hdist : ‖x - latticePoint b ρ k‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hk
    have hinner : |⟪b i, x⟫_ℝ - s * (k i : ℝ)| < ρ := by
      have heq : ⟪b i, x - latticePoint b ρ k⟫_ℝ = ⟪b i, x⟫_ℝ - s * (k i : ℝ) := by
        rw [inner_sub_right, inner_basis_latticePoint]
      calc |⟪b i, x⟫_ℝ - s * (k i : ℝ)|
          = |⟪b i, x - latticePoint b ρ k⟫_ℝ| := by rw [heq]
        _ ≤ ‖b i‖ * ‖x - latticePoint b ρ k‖ := abs_real_inner_le_norm _ _
        _ = ‖x - latticePoint b ρ k‖ := by rw [b.orthonormal.1 i, one_mul]
        _ < ρ := hdist
    have hdiv : |⟪b i, x⟫_ℝ / s - (k i : ℝ)| < 2 := by
      rw [show ⟪b i, x⟫_ℝ / s - (k i : ℝ) = (⟪b i, x⟫_ℝ - s * (k i : ℝ)) / s by field_simp,
        abs_div, abs_of_pos hs, div_lt_iff₀ hs]
      have h2s : 2 * s = ρ := by simp only [s]; ring
      linarith
    rw [abs_lt] at hdiv
    have hfl1 : (⌊⟪b i, x⟫_ℝ / s⌋ : ℝ) ≤ ⟪b i, x⟫_ℝ / s := Int.floor_le _
    have hfl2 : ⟪b i, x⟫_ℝ / s < (⌊⟪b i, x⟫_ℝ / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : (⌊⟪b i, x⟫_ℝ / s⌋ - 2 : ℤ) < k i := by
      exact_mod_cast (by linarith : ((⌊⟪b i, x⟫_ℝ / s⌋ : ℝ) - 2) < (k i : ℝ))
    have hhi : k i < (⌊⟪b i, x⟫_ℝ / s⌋ + 3 : ℤ) := by
      exact_mod_cast (by linarith : (k i : ℝ) < (⌊⟪b i, x⟫_ℝ / s⌋ : ℝ) + 3)
    omega
  have hcard : T.card = 16 := by
    rw [Fintype.card_piFinset, Fin.prod_univ_two]
    have hIcc : ∀ m : ℤ, (Finset.Icc (m - 1) (m + 2)).card = 4 := fun m ↦ by
      rw [Int.card_Icc]; omega
    rw [hIcc, hIcc]
    norm_num
  calc ∑ k ∈ S, (Metric.ball (latticePoint b ρ k) ρ).indicator (fun _ ↦ (1 : ℝ)) x
      = ∑ k ∈ S ∩ T, (Metric.ball (latticePoint b ρ k) ρ).indicator (fun _ ↦ (1 : ℝ)) x := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun k hkS hkST ↦ ?_
        have hnot : x ∉ Metric.ball (latticePoint b ρ k) ρ := fun hmem ↦
          hkST (Finset.mem_inter.mpr ⟨hkS, hsub k hkS hmem⟩)
        exact Set.indicator_of_notMem hnot _
    _ ≤ ∑ k ∈ T, (1 : ℝ) := by
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ zero_le_one)
        by_cases hx : x ∈ Metric.ball (latticePoint b ρ k) ρ
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
    _ = 16 := by simp [hcard]

end Lattice

section LionsVanishing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem sum_setIntegral_ball_le_sixteen {μ : Measure E}
    (b : OrthonormalBasis (Fin 2) ℝ E) {ρ : ℝ} (hρ : 0 < ρ)
    (S : Finset (Fin 2 → ℤ)) {f : E → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    ∑ k ∈ S, ∫ x in Metric.ball (latticePoint b ρ k) ρ, f x ∂μ ≤
      16 * ∫ x, f x ∂μ := by
  have hint_ind : ∀ k ∈ S,
      Integrable ((Metric.ball (latticePoint b ρ k) ρ).indicator f) μ := fun k _ ↦
    hf.indicator Metric.isOpen_ball.measurableSet
  calc ∑ k ∈ S, ∫ x in Metric.ball (latticePoint b ρ k) ρ, f x ∂μ
      = ∑ k ∈ S, ∫ x, (Metric.ball (latticePoint b ρ k) ρ).indicator f x ∂μ :=
        Finset.sum_congr rfl fun k _ ↦ (integral_indicator Metric.isOpen_ball.measurableSet).symm
    _ = ∫ x, ∑ k ∈ S, (Metric.ball (latticePoint b ρ k) ρ).indicator f x ∂μ :=
        (integral_finsetSum S hint_ind).symm
    _ ≤ ∫ x, (16 : ℝ) * f x ∂μ := by
        refine integral_mono (integrable_finsetSum S hint_ind) (hf.const_mul 16) fun x ↦ ?_
        have hrew : ∑ k ∈ S, (Metric.ball (latticePoint b ρ k) ρ).indicator f x =
            (∑ k ∈ S, (Metric.ball (latticePoint b ρ k) ρ).indicator (fun _ ↦ (1 : ℝ)) x) *
              f x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hx : x ∈ Metric.ball (latticePoint b ρ k) ρ
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (lattice_overlap_bound b hρ S x) (hf0 x)
    _ = 16 * ∫ x, f x ∂μ := integral_const_mul 16 f

variable [FiniteDimensional ℝ E]

private theorem local_pow_four_le_of_ball_sq_le {μ : Measure E} [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {ρ K : ℝ} (hρ : 0 < ρ)
    (bump : ContDiffBump (0 : E)) (hIn : bump.rIn = ρ / 2) (hOut : bump.rOut = 3 * ρ / 4)
    (hK : ∀ x : E, ‖fderiv ℝ bump x‖ ≤ K) (u : W1p μ ⊤ 2) (z : E) {η : ℝ}
    (hηz : ∫ x in Metric.ball z ρ, (W1p.value u x) ^ 2 ∂μ ≤ η) :
    ∫ x in Metric.closedBall z (ρ / 2), (W1p.value u x) ^ 4 ∂μ ≤
      4 * (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ) * η *
        (2 * ∫ x in Metric.ball z ρ, ‖W1p.gradient u x‖ ^ 2 ∂μ +
          2 * K ^ 2 * ∫ x in Metric.ball z ρ, (W1p.value u x) ^ 2 ∂μ) := by
  set M₀ : ℝ := max 1 K
  have hM₀ : 0 ≤ M₀ := le_trans zero_le_one (le_max_left 1 K)
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ)
  let ψ : E → ℝ := fun x ↦ bump (x - z)
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := bump.contDiff.comp (contDiff_id.sub contDiff_const)
  have hψ_le1 : ∀ x, |ψ x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg bump.nonneg]; exact bump.le_one
  have hψ_sq_le1 : ∀ x, ψ x ^ 2 ≤ 1 := fun x ↦ by
    rw [← sq_abs]
    nlinarith [hψ_le1 x, abs_nonneg (ψ x)]
  have hψ_grad : ∀ x, ‖∇ ψ x‖ ≤ K := fun x ↦ by
    rw [norm_gradient_eq_norm_fderiv, show ψ = fun y ↦ bump (y - z) from rfl, fderiv_comp_sub]
    exact hK (x - z)
  have hψ_out : ∀ x, x ∉ Metric.ball z ρ → ψ =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    have hge : ρ ≤ dist x z := by simpa [Metric.mem_ball] using hx
    have hopen : IsOpen {y : E | 3 * ρ / 4 < dist y z} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [hopen.mem_nhds (by linarith : 3 * ρ / 4 < dist x z)] with y hy
    change bump (y - z) = 0
    apply bump.zero_of_le_dist
    simpa [hOut, dist_eq_norm] using le_of_lt hy
  set v : W1p μ ⊤ 2 := W1p.contDiffSMul ψ hψ_smooth hM₀
    (fun x _ ↦ (hψ_le1 x).trans (le_max_left 1 K))
    (fun x _ ↦ (hψ_grad x).trans (le_max_right 1 K)) u
  have hv_val : ∀ᵐ x ∂μ, W1p.value v x = ψ x * W1p.value u x := by
    have h := W1p.value_contDiffSMul_ae hψ_smooth hM₀
      (fun x _ ↦ (hψ_le1 x).trans (le_max_left 1 K))
      (fun x _ ↦ (hψ_grad x).trans (le_max_right 1 K)) u
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ, smul_eq_mul] using h
  have hu2 : Integrable (fun x ↦ (W1p.value u x) ^ 2) μ := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.value u)).integrable_sq
  have hgu2 : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) μ := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.gradient u)).aestronglyMeasurable).1 (Lp.memLp (W1p.gradient u))
  have hv4_lower : ∫ x in Metric.closedBall z (ρ / 2), (W1p.value u x) ^ 4 ∂μ ≤
      ∫ x, (W1p.value v x) ^ 4 ∂μ := by
    calc ∫ x in Metric.closedBall z (ρ / 2), (W1p.value u x) ^ 4 ∂μ
        = ∫ x in Metric.closedBall z (ρ / 2), (W1p.value v x) ^ 4 ∂μ := by
          refine setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet ?_
          filter_upwards [hv_val] with x hx hmem
          have h1 : ψ x = 1 := bump.one_of_mem_closedBall
            (by simpa [hIn, Metric.mem_closedBall, dist_eq_norm] using hmem)
          rw [hx, h1, one_mul]
      _ ≤ ∫ x, (W1p.value v x) ^ 4 ∂μ :=
          setIntegral_le_integral (integrable_pow_value_even hE v 1)
            (Eventually.of_forall fun _ ↦ by positivity)
  have hv_gn : ∫ x, (W1p.value v x) ^ 4 ∂μ ≤
      4 * G * ‖W1p.gradient v‖ ^ 2 * ‖W1p.value v‖ ^ 2 := by
    have h := integral_pow_value_le_of_finrank_eq_two hE v 1
    norm_num [Nat.factorial] at h
    linarith
  have hv_l2 : ‖W1p.value v‖ ^ 2 ≤ ∫ x in Metric.ball z ρ, (W1p.value u x) ^ 2 ∂μ := by
    have hsq := W1p.integral_value_sq_eq_norm_value_sq v
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hsq
    rw [← hsq, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_mono_ae
      (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value v)).integrable_sq)
      (hu2.indicator Metric.isOpen_ball.measurableSet) ?_
    filter_upwards [hv_val] with x hx
    rw [hx, mul_pow]
    by_cases hmem : x ∈ Metric.ball z ρ
    · rw [Set.indicator_of_mem hmem]
      nlinarith [hψ_sq_le1 x, sq_nonneg (W1p.value u x)]
    · rw [Set.indicator_of_notMem hmem, (hψ_out x hmem).eq_of_nhds]; simp
  have hv_grad : ‖W1p.gradient v‖ ^ 2 ≤
      2 * ∫ x in Metric.ball z ρ, ‖W1p.gradient u x‖ ^ 2 ∂μ +
        2 * K ^ 2 * ∫ x in Metric.ball z ρ, (W1p.value u x) ^ 2 ∂μ := by
    have hleib := W1p.norm_gradient_contDiffSMul_sq_le hψ_smooth hM₀
      (fun x _ ↦ (hψ_le1 x).trans (le_max_left 1 K))
      (fun x _ ↦ (hψ_grad x).trans (le_max_right 1 K)) u
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hleib
    have hterm1 : ∫ x, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂μ ≤
        ∫ x in Metric.ball z ρ, ‖W1p.gradient u x‖ ^ 2 ∂μ := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
        (hgu2.indicator Metric.isOpen_ball.measurableSet) (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hmem : x ∈ Metric.ball z ρ
      · rw [Set.indicator_of_mem hmem]
        nlinarith [hψ_sq_le1 x, sq_nonneg ‖W1p.gradient u x‖]
      · rw [Set.indicator_of_notMem hmem, (hψ_out x hmem).eq_of_nhds]; simp
    have hterm2 : ∫ x, ‖∇ ψ x‖ ^ 2 * (W1p.value u x) ^ 2 ∂μ ≤
        K ^ 2 * ∫ x in Metric.ball z ρ, (W1p.value u x) ^ 2 ∂μ := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
        ((hu2.indicator Metric.isOpen_ball.measurableSet).const_mul (K ^ 2))
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hmem : x ∈ Metric.ball z ρ
      · rw [Set.indicator_of_mem hmem]
        have hle : ‖∇ ψ x‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hψ_grad x) 2
        nlinarith [sq_nonneg (W1p.value u x)]
      · have hg0 : ∇ ψ x = 0 := (hψ_out x hmem).gradient_eq.trans (gradient_fun_const _ _)
        rw [Set.indicator_of_notMem hmem, hg0]; simp
    linarith
  have hv_l2_η : ‖W1p.value v‖ ^ 2 ≤ η := hv_l2.trans hηz
  have hG0 : 0 ≤ G := NNReal.coe_nonneg _
  calc ∫ x in Metric.closedBall z (ρ / 2), (W1p.value u x) ^ 4 ∂μ
      ≤ 4 * G * ‖W1p.gradient v‖ ^ 2 * ‖W1p.value v‖ ^ 2 := hv4_lower.trans hv_gn
    _ ≤ 4 * G * (2 * ∫ x in Metric.ball z ρ, ‖W1p.gradient u x‖ ^ 2 ∂μ +
          2 * K ^ 2 * ∫ x in Metric.ball z ρ, (W1p.value u x) ^ 2 ∂μ) * η := by gcongr
    _ = _ := by ring

/-- **Quantitative planar Lions `L^4` estimate.** In dimension two, for every radius `ρ > 0` there
is a constant `C > 0` depending only on `μ` and `ρ` such that every `u ∈ W^{1,2}(E)` satisfying
`∫_{B(y, ρ)} u² ≤ η` for all `y ∈ E` obeys `∫_E u^4 ≤ C η ‖u‖_{W^{1,2}}²`. -/
theorem exists_integral_pow_four_le_of_ball_sq_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ (u : W1p μ ⊤ 2) (η : ℝ),
      (∀ y : E, ∫ x in Metric.ball y ρ, (W1p.value u x) ^ 2 ∂μ ≤ η) →
        ∫ x, (W1p.value u x) ^ 4 ∂μ ≤ C * η * ‖u‖ ^ 2 := by
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  let bump : ContDiffBump (0 : E) := ⟨ρ / 2, 3 * ρ / 4, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := ((bump.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
    |>.bddAbove_range_of_hasCompactSupport (bump.hasCompactSupport.fderiv ℝ).norm
  set G : ℝ := (lintegralPowLePowLIntegralFDerivConst μ 2 : ℝ)
  have hG0 : 0 ≤ G := NNReal.coe_nonneg _
  refine ⟨128 * G * (1 + K ^ 2) + 1, by positivity, fun u η hη ↦ ?_⟩
  have hη0 : 0 ≤ η := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hη 0)
  have hu4 := integrable_pow_value_even hE u 1
  have hu2 : Integrable (fun x ↦ (W1p.value u x) ^ 2) μ := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (W1p.value u)).integrable_sq
  have hgu2 : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) μ := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.gradient u)).aestronglyMeasurable).1 (Lp.memLp (W1p.gradient u))
  let S : ℕ → Finset (Fin 2 → ℤ) := fun N ↦
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  let U : ℕ → Set E := fun N ↦ ⋃ k ∈ S N, Metric.closedBall (latticePoint b ρ k) (ρ / 2)
  have hU_meas (N : ℕ) : MeasurableSet (U N) :=
    Finset.measurableSet_biUnion (S N) fun _ _ ↦ Metric.isClosed_closedBall.measurableSet
  have hU_bound (N : ℕ) : ∫ x in U N, (W1p.value u x) ^ 4 ∂μ ≤
      (128 * G * (1 + K ^ 2) + 1) * η * ‖u‖ ^ 2 := by
    have hint_ind : ∀ k ∈ S N,
        Integrable ((Metric.closedBall (latticePoint b ρ k) (ρ / 2)).indicator
          (fun x ↦ (W1p.value u x) ^ 4)) μ := fun k _ ↦
      hu4.indicator Metric.isClosed_closedBall.measurableSet
    have hsub : ∫ x in U N, (W1p.value u x) ^ 4 ∂μ ≤
        ∑ k ∈ S N, ∫ x in Metric.closedBall (latticePoint b ρ k) (ρ / 2),
          (W1p.value u x) ^ 4 ∂μ := by
      rw [← integral_indicator (hU_meas N)]
      have hsum_eq : ∑ k ∈ S N,
          ∫ x in Metric.closedBall (latticePoint b ρ k) (ρ / 2), (W1p.value u x) ^ 4 ∂μ =
          ∫ x, ∑ k ∈ S N, (Metric.closedBall (latticePoint b ρ k) (ρ / 2)).indicator
            (fun x ↦ (W1p.value u x) ^ 4) x ∂μ := by
        rw [integral_finsetSum (S N) hint_ind]
        exact Finset.sum_congr rfl fun k _ ↦
          (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
      rw [hsum_eq]
      refine integral_mono (hu4.indicator (hU_meas N)) (integrable_finsetSum (S N) hint_ind)
        fun x ↦ ?_
      by_cases hx : x ∈ U N
      · rw [Set.indicator_of_mem hx]
        simp only [U, Set.mem_iUnion] at hx
        obtain ⟨k, hk, hxk⟩ := hx
        have hle := Finset.single_le_sum (f := fun j ↦
          (Metric.closedBall (latticePoint b ρ j) (ρ / 2)).indicator
            (fun y ↦ (W1p.value u y) ^ 4) x)
          (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x) hk
        rwa [Set.indicator_of_mem hxk] at hle
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
    have hsum_grad := sum_setIntegral_ball_le_sixteen b hρ (S N) hgu2 (fun _ ↦ sq_nonneg _)
    have hsum_val := sum_setIntegral_ball_le_sixteen b hρ (S N) hu2 (fun _ ↦ sq_nonneg _)
    have hgrad_sq : ∫ x, ‖W1p.gradient u x‖ ^ 2 ∂μ = ‖W1p.gradient u‖ ^ 2 := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
    have hval_sq : ∫ x, (W1p.value u x) ^ 2 ∂μ = ‖W1p.value u‖ ^ 2 := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        W1p.integral_value_sq_eq_norm_value_sq u
    rw [hgrad_sq] at hsum_grad; rw [hval_sq] at hsum_val
    have hnorm_sq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
    calc ∫ x in U N, (W1p.value u x) ^ 4 ∂μ
        ≤ ∑ k ∈ S N, (4 * G * η *
            (2 * ∫ x in Metric.ball (latticePoint b ρ k) ρ, ‖W1p.gradient u x‖ ^ 2 ∂μ +
              2 * K ^ 2 * ∫ x in Metric.ball (latticePoint b ρ k) ρ, (W1p.value u x) ^ 2 ∂μ)) :=
          hsub.trans (Finset.sum_le_sum fun k _ ↦
            local_pow_four_le_of_ball_sq_le hE hρ bump rfl rfl (fun x ↦ hK ⟨x, rfl⟩) u
              (latticePoint b ρ k) (hη _))
      _ = 4 * G * η * (2 * (∑ k ∈ S N,
              ∫ x in Metric.ball (latticePoint b ρ k) ρ, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
            2 * K ^ 2 * (∑ k ∈ S N,
              ∫ x in Metric.ball (latticePoint b ρ k) ρ, (W1p.value u x) ^ 2 ∂μ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * G * η * (2 * (16 * ‖W1p.gradient u‖ ^ 2) +
            2 * K ^ 2 * (16 * ‖W1p.value u‖ ^ 2)) := by gcongr
      _ = 128 * G * η * (‖W1p.gradient u‖ ^ 2 + K ^ 2 * ‖W1p.value u‖ ^ 2) := by ring
      _ ≤ 128 * G * η * ((1 + K ^ 2) * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2)) := by
          have h1 : ‖W1p.gradient u‖ ^ 2 + K ^ 2 * ‖W1p.value u‖ ^ 2 ≤
              (1 + K ^ 2) * (‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2) := by
            nlinarith [sq_nonneg ‖W1p.value u‖, sq_nonneg ‖W1p.gradient u‖, sq_nonneg K]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 128 * G * (1 + K ^ 2) * η * ‖u‖ ^ 2 := by rw [← hnorm_sq]; ring
      _ ≤ (128 * G * (1 + K ^ 2) + 1) * η * ‖u‖ ^ 2 := by
          nlinarith [mul_nonneg hη0 (sq_nonneg ‖u‖)]
  have htend : Tendsto (fun N ↦ ∫ x in U N, (W1p.value u x) ^ 4 ∂μ) atTop
      (𝓝 (∫ x, (W1p.value u x) ^ 4 ∂μ)) := by
    simp_rw [← integral_indicator (hU_meas _)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (W1p.value u x) ^ 4)
      (fun N ↦ (hu4.indicator (hU_meas N)).aestronglyMeasurable) hu4
      (fun N ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ U N
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
    · obtain ⟨k, hxk⟩ := exists_latticePoint_mem_closedBall b hρ x
      refine tendsto_atTop_of_eventually_const (i₀ := max (k 0).natAbs (k 1).natAbs) fun N hN ↦ ?_
      have hkS : k ∈ S N := by
        rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
        have hle : (k i).natAbs ≤ N := by
          fin_cases i
          · exact (le_max_left _ _).trans hN
          · exact (le_max_right _ _).trans hN
        omega
      exact Set.indicator_of_mem (Set.mem_biUnion hkS hxk) _
  exact le_of_tendsto htend (Eventually.of_forall hU_bound)

/-- **Lions' vanishing lemma in dimension two.** If `(u_n)` is bounded in `W^{1,2}(E)` and
`sup_{y ∈ E} ∫_{B(y, ρ)} u_n² → 0` for some radius `ρ > 0`, then `∫_E |u_n|^p → 0` for every real
exponent `2 < p`. -/
theorem tendsto_integral_rpow_zero_of_vanishing_planar {μ : Measure E} [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {ρ : ℝ} (hρ : 0 < ρ) {u : ℕ → W1p μ ⊤ 2}
    (hbd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hvan : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ y : E, ∫ x in Metric.ball y ρ, (W1p.value (u n) x) ^ 2 ∂μ ≤ ε)
    {p : ℝ} (hp : 2 < p) :
    Tendsto (fun n ↦ ∫ x, |W1p.value (u n) x| ^ p ∂μ) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := hbd
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hM : ∀ n, ‖u n‖ ≤ M := fun n ↦ (hM₀ n).trans (le_max_left M₀ 1)
  obtain ⟨C₄, hC₄, hL4⟩ := exists_integral_pow_four_le_of_ball_sq_le μ hE hρ
  have htend4 : Tendsto (fun n ↦ ∫ x, (W1p.value (u n) x) ^ 4 ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hvan (ε / (2 * C₄ * M ^ 2)) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    calc ∫ x, (W1p.value (u n) x) ^ 4 ∂μ
        ≤ C₄ * (ε / (2 * C₄ * M ^ 2)) * ‖u n‖ ^ 2 := hL4 (u n) _ (hN n hn)
      _ ≤ C₄ * (ε / (2 * C₄ * M ^ 2)) * M ^ 2 := by gcongr; exact hM n
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have h4eq : ∀ n, ∫ x, |W1p.value (u n) x| ^ (4 : ℝ) ∂μ =
      ∫ x, (W1p.value (u n) x) ^ 4 ∂μ := fun n ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
        abs_of_nonneg (by positivity)])
  rcases lt_trichotomy p 4 with hp4 | rfl | hp4
  · set θ : ℝ := (p - 2) / (4 - 2)
    have hθ0 : 0 < θ := div_pos (by linarith) (by norm_num)
    have hbound : ∀ n, ∫ x, |W1p.value (u n) x| ^ p ∂μ ≤
        (M ^ 2) ^ ((4 - p) / (4 - 2)) * (∫ x, (W1p.value (u n) x) ^ 4 ∂μ) ^ θ := fun n ↦ by
      have h2m : MemLp (W1p.value (u n) : E → ℝ) (ENNReal.ofReal 2) μ := by
        simpa using W1p.memLp_value (u n)
      have h4m : MemLp (W1p.value (u n) : E → ℝ) (ENNReal.ofReal 4) μ :=
        memLp_value_of_finrank_eq_two hE (by norm_num) (u n)
      have hi := integral_abs_rpow_le_mul two_pos hp hp4 h2m h4m
      rw [integral_abs_sq_eq_norm_value_sq, h4eq] at hi
      refine hi.trans ?_
      have hv : ‖W1p.value (u n)‖ ≤ M := (W1p.norm_value_le (u n)).trans (hM n)
      have h10 : 0 ≤ (4 - p) / (4 - 2) := div_nonneg (by linarith) (by norm_num)
      gcongr
    have hlim : Tendsto (fun n ↦
        (M ^ 2) ^ ((4 - p) / (4 - 2)) * (∫ x, (W1p.value (u n) x) ^ 4 ∂μ) ^ θ) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ (∫ x, (W1p.value (u n) x) ^ 4 ∂μ) ^ θ) atTop (𝓝 0) := by
        have hc := ((Real.continuousAt_rpow_const 0 θ (Or.inr hθ0.le)).tendsto).comp htend4
        simpa only [Function.comp_def, Real.zero_rpow hθ0.ne'] using hc
      simpa using hpow.const_mul ((M ^ 2) ^ ((4 - p) / (4 - 2)))
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hbound hlim
  · simpa only [h4eq] using htend4
  · obtain ⟨C2p, hC2p, hGN2p⟩ :=
      exists_planar_gagliardoNirenberg_const μ hE (by linarith : 2 ≤ 2 * p)
    set α : ℝ := (2 * p - p) / (2 * p - 4)
    set β : ℝ := (p - 4) / (2 * p - 4)
    have hα0 : 0 < α := div_pos (by linarith) (by linarith)
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
    set B : ℝ := C2p * M ^ (2 * p - 2) * M ^ 2
    have hbound : ∀ n, ∫ x, |W1p.value (u n) x| ^ p ∂μ ≤
        (∫ x, (W1p.value (u n) x) ^ 4 ∂μ) ^ α * B ^ β := fun n ↦ by
      have h4m : MemLp (W1p.value (u n) : E → ℝ) (ENNReal.ofReal 4) μ :=
        memLp_value_of_finrank_eq_two hE (by norm_num) (u n)
      have h2pm : MemLp (W1p.value (u n) : E → ℝ) (ENNReal.ofReal (2 * p)) μ :=
        memLp_value_of_finrank_eq_two hE (by linarith) (u n)
      have hi := integral_abs_rpow_le_mul (by norm_num) hp4 (by linarith : p < 2 * p) h4m h2pm
      rw [h4eq] at hi
      refine hi.trans ?_
      have h2pb : ∫ x, |W1p.value (u n) x| ^ (2 * p) ∂μ ≤ B :=
        (hGN2p (u n)).trans <| by
          have hg : ‖W1p.gradient (u n)‖ ≤ M := (W1p.norm_gradient_le (u n)).trans (hM n)
          have hv : ‖W1p.value (u n)‖ ≤ M := (W1p.norm_value_le (u n)).trans (hM n)
          have hexp : 0 ≤ 2 * p - 2 := by linarith
          simp only [B]
          gcongr
      gcongr
    have hlim : Tendsto (fun n ↦
        (∫ x, (W1p.value (u n) x) ^ 4 ∂μ) ^ α * B ^ β) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ (∫ x, (W1p.value (u n) x) ^ 4 ∂μ) ^ α) atTop (𝓝 0) := by
        have hc := ((Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto).comp htend4
        simpa only [Function.comp_def, Real.zero_rpow hα0.ne'] using hc
      simpa using hpow.mul_const (B ^ β)
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hbound hlim

/-- **Lions' vanishing lemma in dimension two (`iSup` formulation).** Equivalent form of
`Sobolev.tendsto_integral_rpow_zero_of_vanishing_planar` stated directly with
`⨆ y : E, ∫ x in Metric.ball y ρ, (W1p.value (u n) x) ^ 2 ∂μ → 0`. -/
theorem tendsto_integral_rpow_zero_of_iSup_vanishing_planar {μ : Measure E} [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 2) {ρ : ℝ} (hρ : 0 < ρ) {u : ℕ → W1p μ ⊤ 2}
    (hbd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hvan : Tendsto
      (fun n ↦ ⨆ y : E, ∫ x in Metric.ball y ρ, (W1p.value (u n) x) ^ 2 ∂μ) atTop (𝓝 0))
    {p : ℝ} (hp : 2 < p) :
    Tendsto (fun n ↦ ∫ x, |W1p.value (u n) x| ^ p ∂μ) atTop (𝓝 0) := by
  refine tendsto_integral_rpow_zero_of_vanishing_planar hE hρ hbd (fun ε hε ↦ ?_) hp
  filter_upwards [hvan.eventually (Iio_mem_nhds hε)] with n hn y
  have hbdd : BddAbove (Set.range fun z : E ↦
      ∫ x in Metric.ball z ρ, (W1p.value (u n) x) ^ 2 ∂μ) := by
    refine ⟨‖W1p.value (u n)‖ ^ 2, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hu2 : Integrable (fun x ↦ (W1p.value (u n) x) ^ 2) μ := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
        (Lp.memLp (W1p.value (u n))).integrable_sq
    have hsq := W1p.integral_value_sq_eq_norm_value_sq (u n)
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hsq
    rw [← hsq]
    exact setIntegral_le_integral hu2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (le_ciSup hbdd y).trans (le_of_lt hn)

end LionsVanishing

end Sobolev
