module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Tempered Oseen Fourier-Support Engine and Euclidean Schwartz Density Transfer

This module establishes the Fourier-analytic low-frequency removal and smooth symbol inversion
engine on $\mathcal{S}(\mathbb{R}^n; \mathbb{C})$ ($n \ge 1$) together with:

1. **Low-frequency removal in $L^p(\mathbb{R}^n)$ ($1 < p \le \infty$)**: subtracting a rescaled
   smooth low-pass filter produces a Schwartz function vanishing in a ball around $0$ in
   frequency space while converging in $L^p(\mathbb{R}^n)$ for every $1 < p \le \infty$
   (including $p = \infty$), commuting with directional derivatives.
2. **Smooth symbol inversion away from the origin**: for any real-coefficient second-order
   operator $L g = c_\Delta \Delta g + i c_0 g + c_1 \partial_v g$ with $c_\Delta \ne 0$, every
   Schwartz function whose Fourier transform vanishes on $\{\|\xi\| \le \varepsilon\}$ lies in the
   range of $L$ on Schwartz functions with the same low-frequency vanishing.
3. **Tempered Liouville vanishing for $L^{r_1} + L^{r_2}$ ($1 \le r_1, r_2 < \infty$)**: any sum
   of functions in $L^{r_1}(\mathbb{R}^n) + L^{r_2}(\mathbb{R}^n)$ annihilating $L(\mathcal{S})$
   (or $L(\Delta \mathcal{S})$) vanishes almost everywhere.
4. **Euclidean Oseen Schwartz-to-weak density transfer**
   (`TauCeti.PDE.bruhat_tempered_oseen_euclidean`): transfers uniform Schwartz anisotropic Oseen
   gradient and velocity bounds on $\mathbb{R}^n$ ($n \ge 2$) to weak solutions
   $v \in W^{2,q}_{\mathrm{loc}}(\mathbb{R}^n) \cap L^r(\mathbb{R}^n)$ with
   $D^2 v, \partial_{x_0} v \in L^q(\mathbb{R}^n)$.

## Main declarations

* `TauCeti.PDE.oseenEllipticOp`: model second-order operator
  $c_\Delta \Delta + i c_0 + c_1 \partial_v$ on $\mathcal{S}(\mathbb{R}^n; \mathbb{C})$.
* `TauCeti.PDE.ae_eq_zero_of_integral_oseenEllipticOp_eq_zero`: tempered Liouville vanishing for
  $h_1 + h_2 \in L^{r_1} + L^{r_2}$ annihilating `oseenEllipticOp`.
* `TauCeti.PDE.ae_eq_zero_of_integral_oseenEllipticOp_laplacian_eq_zero`: tempered Liouville
  vanishing for $h_1 + h_2 \in L^{r_1} + L^{r_2}$ annihilating `oseenEllipticOp ∘ Δ`.
* `TauCeti.PDE.bruhat_tempered_oseen_euclidean`: Euclidean Schwartz density transfer branch of
  `bruhat_tempered_oseen_liouville`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform Laplacian LineDeriv Real
  RealInnerProductSpace SchwartzMap Topology Convolution

/-! ### Low-Frequency Removal and $L^p$ Convergence ($1 < p \le \infty$) -/

section LowFreqRemoval

private def unitBumpEuc (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

private def unitBumpSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((unitBumpEuc n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (unitBumpEuc n).contDiff)

private def scaledBumpSchwartz (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  ((((unitBumpEuc n).hasCompactSupport.comp_smul (inv_ne_zero hε.ne')).comp_left
    Complex.ofReal_zero)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      ((unitBumpEuc n).contDiff.comp (contDiff_id.const_smul ε⁻¹)))

private lemma scaledBumpSchwartz_apply (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    scaledBumpSchwartz n hε ξ = ((unitBumpEuc n (ε⁻¹ • ξ) : ℝ) : ℂ) := rfl

private def lowFreqPart {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (scaledBumpSchwartz n hε) χ

private def lowFreqRemoved {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  χ - lowFreqPart hε χ

private lemma fourier_sub_schwartz {n : ℕ} (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g := map_sub (SchwartzMap.fourierTransformCLM ℂ) f g

private lemma lineDerivOp_sub_schwartz {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ∂_{v} (f - g) = ∂_{v} f - ∂_{v} g :=
  map_sub (LineDeriv.lineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) v) f g

private lemma laplacian_sub_schwartz {n : ℕ} (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Δ (f - g) = Δ f - Δ g := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
    SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [lineDerivOp_sub_schwartz, lineDerivOp_sub_schwartz]

private lemma fourier_lowFreqPart_apply {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (lowFreqPart hε χ) ξ = ((unitBumpEuc n (ε⁻¹ • ξ) : ℝ) : ℂ) * 𝓕 χ ξ := by
  simp only [lowFreqPart, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (scaledBumpSchwartz n hε).hasTemperateGrowth,
    scaledBumpSchwartz_apply, smul_eq_mul]

private lemma fourier_lowFreqRemoved_eq_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ≤ ε) : 𝓕 (lowFreqRemoved hε χ) ξ = 0 := by
  have hmem : ε⁻¹ • ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n))
      (unitBumpEuc n).rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    exact (inv_mul_le_iff₀ hε).mpr (by simpa [unitBumpEuc] using hξ)
  rw [lowFreqRemoved, fourier_sub_schwartz, sub_apply,
    fourier_lowFreqPart_apply, (unitBumpEuc n).one_of_mem_closedBall hmem, Complex.ofReal_one,
    one_mul, sub_self]

private lemma eq_of_fourier_eq {n : ℕ} {f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (h : ∀ ξ, 𝓕 f ξ = 𝓕 g ξ) : f = g := by
  have hf : 𝓕⁻ (𝓕 f) = f := FourierPair.fourierInv_fourier_eq
    (E := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f
  have hg : 𝓕⁻ (𝓕 g) = g := FourierPair.fourierInv_fourier_eq
    (E := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g
  rw [← hf, ← hg]; congr 1; ext ξ; exact h ξ

private lemma lineDerivOp_lowFreqPart {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin n)) (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∂_{v} (lowFreqPart hε χ) = lowFreqPart hε (∂_{v} χ) := by
  refine eq_of_fourier_eq fun ξ ↦ ?_
  rw [SchwartzMap.fourier_lineDerivOp_apply, fourier_lowFreqPart_apply,
    fourier_lowFreqPart_apply, SchwartzMap.fourier_lineDerivOp_apply]
  simp only [smul_eq_mul]; ring

private lemma lineDerivOp_lowFreqRemoved {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin n)) (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∂_{v} (lowFreqRemoved hε χ) = lowFreqRemoved hε (∂_{v} χ) := by
  rw [lowFreqRemoved, lowFreqRemoved, lineDerivOp_sub_schwartz, lineDerivOp_lowFreqPart]

private lemma eLpNorm_lowFreqPart_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (lowFreqPart hε χ : EuclideanSpace ℝ (Fin n) → ℂ) p volume ≤
      ENNReal.ofReal (ε ^ ((n : ℝ) - (n : ℝ) / p.toReal)) *
        (‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ *
          eLpNorm (𝓕⁻ (unitBumpSchwartz n : EuclideanSpace ℝ (Fin n) → ℂ)) p volume *
          eLpNorm (χ : EuclideanSpace ℝ (Fin n) → ℂ) 1 volume) := by
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ (scaledBumpSchwartz n hε)
  have hconv : (lowFreqPart hε χ : EuclideanSpace ℝ (Fin n) → ℂ) =
      (ψ : EuclideanSpace ℝ (Fin n) → ℂ) ⋆[
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)]
        (χ : EuclideanSpace ℝ (Fin n) → ℂ) := funext fun x ↦ by
    rw [lowFreqPart, SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply]
  have hscale : (ψ : EuclideanSpace ℝ (Fin n) → ℂ) =
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (unitBumpSchwartz n : EuclideanSpace ℝ (Fin n) → ℂ) (ε⁻¹ • ξ)) := by
    dsimp only [ψ]; rw [SchwartzMap.fourierInv_coe]; rfl
  have hpqr : p⁻¹ + (1 : ℝ≥0∞)⁻¹ = 1 + p⁻¹ := by rw [inv_one, add_comm]
  have hyoung := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) hp le_rfl hpqr
    ψ.continuous.aestronglyMeasurable χ.continuous.aestronglyMeasurable
  rw [hconv]
  refine hyoung.trans ?_
  rw [hscale, TauCeti.eLpNorm_fourierInv_comp_inv_smul (unitBumpSchwartz n :
      EuclideanSpace ℝ (Fin n) → ℂ) hε p, finrank_euclideanSpace_fin]
  ring_nf; exact le_rfl

private lemma tendsto_eLpNorm_lowFreqPart_zero {n : ℕ} [NeZero n]
    (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {p : ℝ≥0∞} (hp : 1 < p) :
    Tendsto (fun m : ℕ ↦ eLpNorm
      (lowFreqPart (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ :
        EuclideanSpace ℝ (Fin n) → ℂ) p volume) atTop (𝓝 0) := by
  set α : ℝ := (n : ℝ) - (n : ℝ) / p.toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hα : 0 < α := by
    by_cases htop : p = ⊤
    · subst htop; simp [α, hn_pos]
    · have hp_gt : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hp
      have hdiv : (n : ℝ) / p.toReal < (n : ℝ) :=
        (div_lt_iff₀ (zero_lt_one.trans hp_gt)).mpr (by nlinarith)
      linarith
  set M : ℝ≥0∞ :=
    ‖(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ *
      eLpNorm (𝓕⁻ (unitBumpSchwartz n : EuclideanSpace ℝ (Fin n) → ℂ)) p volume *
      eLpNorm (χ : EuclideanSpace ℝ (Fin n) → ℂ) 1 volume
  have hM_ne_top : M ≠ ⊤ := by
    have h1 : eLpNorm (𝓕⁻ (unitBumpSchwartz n : EuclideanSpace ℝ (Fin n) → ℂ))
        p volume ≠ ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]
      exact ((𝓕⁻ (unitBumpSchwartz n) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).memLp p
        volume).eLpNorm_lt_top.ne
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top h1)
      (χ.memLp 1 volume).eLpNorm_lt_top.ne
  have hseq : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ α) * M)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / ((m : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
        (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hinv
    have hofReal : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ α))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hrpow
    simpa using ENNReal.Tendsto.mul_const hofReal (Or.inr hM_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hseq
    (fun _ ↦ bot_le) (fun m ↦ eLpNorm_lowFreqPart_le _ χ hp.le)

private lemma one_lt_conjExponent_ofReal {r : ℝ} (hr : 1 ≤ r) :
    1 < (ENNReal.ofReal r).conjExponent := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hpq := ENNReal.HolderConjugate.conjExponent hp1
  rcases hr.eq_or_lt with rfl | hr_gt
  · simp [ENNReal.conjExponent]
  · have hpinv_pos : 0 < (ENNReal.ofReal r)⁻¹ :=
      ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
    have hsum : (ENNReal.ofReal r)⁻¹ + (ENNReal.ofReal r).conjExponent⁻¹ = 1 :=
      hpq.inv_add_inv_eq_one
    have hqinv_lt : (ENNReal.ofReal r).conjExponent⁻¹ < 1 := by
      by_contra hge; push Not at hge
      have hgt : 1 < (ENNReal.ofReal r).conjExponent⁻¹ + (ENNReal.ofReal r)⁻¹ :=
        lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.one_ne_top hpinv_pos.ne')
          (add_le_add_left hge _)
      rw [add_comm, hsum] at hgt; exact lt_irrefl _ hgt
    exact ENNReal.inv_lt_one.mp hqinv_lt

private lemma integrable_mul_of_memLp_conj {n : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {h g : EuclideanSpace ℝ (Fin n) → ℂ} (hh : MemLp h (ENNReal.ofReal r) volume)
    (hg : MemLp g (ENNReal.ofReal r).conjExponent volume) :
    Integrable (fun x ↦ h x * g x) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have := ENNReal.HolderConjugate.conjExponent hp1
  exact (memLp_one_iff_integrable.mp (hh.smul hg)).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Continuity of the pairing `g ↦ ∫ h * g` under convergence in the Hölder conjugate $L^{r'}$
norm for `h ∈ L^r(ℝ^n)` ($1 \le r < \infty$). -/
lemma tendsto_integral_mul_of_tendsto_eLpNorm {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℂ}
    {r : ℝ} (hr : 1 ≤ r) (hh : MemLp h (ENNReal.ofReal r) volume)
    {g : ℕ → EuclideanSpace ℝ (Fin n) → ℂ} {g₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : ∀ m, MemLp (g m) (ENNReal.ofReal r).conjExponent volume)
    (hg₀ : MemLp g₀ (ENNReal.ofReal r).conjExponent volume)
    (htend : Tendsto (fun m ↦ eLpNorm (g m - g₀) (ENNReal.ofReal r).conjExponent volume)
      atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, h x * g m x) atTop (𝓝 (∫ x, h x * g₀ x)) := by
  set p : ℝ≥0∞ := ENNReal.ofReal r
  set q : ℝ≥0∞ := p.conjExponent
  have hp1 : 1 ≤ p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp1
  have hnorm_tend :
      Tendsto (fun m ↦ ‖(∫ x, h x * g m x) - ∫ x, h x * g₀ x‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m ↦ eLpNorm h p volume * eLpNorm (g m - g₀) q volume)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htend (Or.inr hh.eLpNorm_lt_top.ne)
    have hrhs : Tendsto (fun m ↦ (eLpNorm h p volume * eLpNorm (g m - g₀) q volume).toReal)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hi_m := integrable_mul_of_memLp_conj hr hh (hg m)
    have hi_0 := integrable_mul_of_memLp_conj hr hh hg₀
    have hdiff : (∫ x, h x * g m x) - ∫ x, h x * g₀ x = ∫ x, h x * (g m - g₀) x := by
      rw [← integral_sub hi_m hi_0]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_sub])
    rw [hdiff]
    have hsub_int := integrable_mul_of_memLp_conj hr hh ((hg m).sub hg₀)
    have hholder : eLpNorm (fun x ↦ h x * (g m - g₀) x) 1 volume ≤
        eLpNorm h p volume * eLpNorm (g m - g₀) q volume :=
      (eLpNorm_congr_ae (Eventually.of_forall fun _ ↦ rfl)).trans_le
        (MeasureTheory.eLpNorm_smul_le_mul_eLpNorm_of_pos
          (φ := h) (f := g m - g₀) (p := p) (q := q) (r := 1) zero_lt_one)
    have hprod_ne_top : eLpNorm h p volume * eLpNorm (g m - g₀) q volume ≠ ⊤ :=
      ENNReal.mul_ne_top hh.eLpNorm_lt_top.ne ((hg m).sub hg₀).eLpNorm_lt_top.ne
    calc ‖∫ x, h x * (g m - g₀) x‖
        ≤ ∫ x, ‖h x * (g m - g₀) x‖ := norm_integral_le_integral_norm _
      _ = (eLpNorm (fun x ↦ h x * (g m - g₀) x) 1 volume).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
      _ ≤ (eLpNorm h p volume * eLpNorm (g m - g₀) q volume).toReal :=
          ENNReal.toReal_mono hprod_ne_top hholder
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

private lemma tendsto_integral_mul_schwartz_of_eLpNorm {n : ℕ} {q : ℝ} (hq : 1 < q)
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℂ} {u₀ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ∀ m, MemLp (u m) (ENNReal.ofReal q) volume)
    (hu₀ : MemLp u₀ (ENNReal.ofReal q) volume)
    (htend : Tendsto (fun m ↦ eLpNorm (u m - u₀) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun m ↦ ∫ x, u m x * ψ x) atTop (𝓝 (∫ x, u₀ x * ψ x)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hq_gt : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq
  have hne : (ENNReal.ofReal q).conjExponent ≠ ⊤ := by
    intro htop
    have hsum := (ENNReal.HolderConjugate.conjExponent hq1).inv_add_inv_eq_one
    rw [htop, ENNReal.inv_top, add_zero] at hsum
    exact hq_gt.ne' (ENNReal.inv_eq_one.mp hsum)
  have hq'_ge : 1 ≤ ((ENNReal.ofReal q).conjExponent).toReal := by
    simpa using ENNReal.toReal_mono hne (one_lt_conjExponent_ofReal hq.le).le
  have hq'_eq : ENNReal.ofReal ((ENNReal.ofReal q).conjExponent).toReal =
      (ENNReal.ofReal q).conjExponent := ENNReal.ofReal_toReal hne
  have hcq : (ENNReal.ofReal q).conjExponent.conjExponent = ENNReal.ofReal q :=
    (ENNReal.HolderConjugate.conjExponent hq1).symm.conjExponent_eq
  have hcomm (m : ℕ) : (∫ x, u m x * ψ x) = ∫ x, ψ x * u m x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have h0_comm : (∫ x, u₀ x * ψ x) = ∫ x, ψ x * u₀ x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  simp_rw [hcomm, h0_comm]
  exact tendsto_integral_mul_of_tendsto_eLpNorm hq'_ge (ψ.memLp _ volume)
    (fun m ↦ by rw [hq'_eq, hcq]; exact hu m)
    (by rw [hq'_eq, hcq]; exact hu₀) (by rw [hq'_eq, hcq]; exact htend)

private lemma tendsto_integral_mul_lowFreqRemoved {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℝ (Fin n) → ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hh : MemLp h (ENNReal.ofReal r) volume) (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun m : ℕ ↦ ∫ x, h x *
      lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ x)
      atTop (𝓝 (∫ x, h x * χ x)) := by
  refine tendsto_integral_mul_of_tendsto_eLpNorm hr hh
    (fun m ↦ (lowFreqRemoved _ χ).memLp _ volume) (χ.memLp _ volume) ?_
  have hcongr : ∀ m : ℕ,
      eLpNorm ((lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ :
        EuclideanSpace ℝ (Fin n) → ℂ) - ⇑χ) (ENNReal.ofReal r).conjExponent volume =
      eLpNorm (lowFreqPart (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ :
        EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal r).conjExponent volume := fun m ↦ by
    have hfun : (lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ :
        EuclideanSpace ℝ (Fin n) → ℂ) - ⇑χ =
        -(lowFreqPart (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ :
          EuclideanSpace ℝ (Fin n) → ℂ) := by
      ext x; simp [lowFreqRemoved]
    rw [hfun, eLpNorm_neg]
  simp_rw [hcongr]
  exact tendsto_eLpNorm_lowFreqPart_zero χ (one_lt_conjExponent_ofReal hr)

/-- Convergence in the Schwartz topology implies convergence in $L^p(\mathbb{R}^n)$ for all
$p \in [0, \infty]$. -/
lemma tendsto_eLpNorm_of_tendsto_schwartz {n : ℕ} {p : ℝ≥0∞}
    {f : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {f₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun m ↦ eLpNorm ((f m : EuclideanSpace ℝ (Fin n) → ℂ) - ⇑f₀) p volume)
      atTop (𝓝 0) := by
  obtain ⟨k, C, hC⟩ := SchwartzMap.eLpNorm_le_seminorm ℝ ℂ p
    (volume : Measure (EuclideanSpace ℝ (Fin n)))
  let sem := schwartzSeminormFamily ℝ (EuclideanSpace ℝ (Fin n)) ℂ
  have hsup : Tendsto (fun m ↦ (Finset.Iic (k, 0)).sup sem (f m - f₀)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun m ↦ f m - f₀) atTop (𝓝 0) := by
      simpa using hf.sub (tendsto_const_nhds (x := f₀))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ i ∈ Finset.Iic (k, 0), ∀ᶠ m in atTop, sem i (f m - f₀) < ε :=
      fun i _ ↦ by
        have ht : Tendsto (fun m ↦ sem i (f m - f₀)) atTop (𝓝 0) := by
          have hws := schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin n)) ℂ
          simpa [Function.comp_def, sem] using ((hws.continuous_seminorm i).tendsto 0).comp hsub
        exact ht.eventually (gt_mem_nhds hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Finset.eventually_all (Finset.Iic (k, 0))).mpr hev)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
    exact Seminorm.finset_sup_apply_lt hε fun i hi ↦ hN m hm i hi
  have hrhs : Tendsto (fun m ↦ (C : ℝ≥0∞) * ENNReal.ofReal ((Finset.Iic (k, 0)).sup sem
      (f m - f₀))) atTop (𝓝 0) := by
    have hofReal : Tendsto (fun m ↦ ENNReal.ofReal ((Finset.Iic (k, 0)).sup sem (f m - f₀)))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsup
    simpa using ENNReal.Tendsto.const_mul hofReal (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ bot_le) fun m ↦ ?_
  simpa [sem] using hC (f m - f₀)

/-- Every Schwartz function on $\mathbb{R}^n$ is the Schwartz-topology limit of a sequence of
compactly supported Schwartz functions. -/
lemma exists_compactly_supported_schwartz_cutoff_seq {n : ℕ}
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ ηseq : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ m, HasCompactSupport (ηseq m)) ∧ Tendsto ηseq atTop (𝓝 η) := by
  let ηseq : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := fun m ↦
    SchwartzMap.smulLeftCLM ℂ (fun y ↦ unitBumpEuc n (((m : ℝ) + 1)⁻¹ • y)) η
  have hbdd : ∀ i, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i (unitBumpEuc n) x‖ ≤ B := fun i ↦
    ((unitBumpEuc n).hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      ((unitBumpEuc n).contDiff.continuous_iteratedFDeriv (mod_cast le_top))
  refine ⟨ηseq, fun m ↦ SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul
      (unitBumpEuc n).hasCompactSupport (by positivity) η,
    (SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop (unitBumpEuc n).contDiff hbdd
      (unitBumpEuc n).eventuallyEq_one η).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩

/-- Continuity of the Laplacian on Schwartz space $\mathcal{S}(\mathbb{R}^n; \mathbb{C})$. -/
lemma continuous_laplacian_schwartz (n : ℕ) :
    Continuous (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ Δ g) := by
  let L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑ k : Fin n,
      (LineDeriv.lineDerivOpCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
          (EuclideanSpace.basisFun (Fin n) ℝ k)).comp
        (LineDeriv.lineDerivOpCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))
          (EuclideanSpace.basisFun (Fin n) ℝ k))
  have hfun : (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ Δ g) = L := by
    ext g x; rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ) g]; simp [L]
  rw [hfun]; exact L.continuous

private lemma ae_eq_zero_of_forall_schwartz_integral_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℂ} (hloc : LocallyIntegrable h volume)
    (hvan : ∀ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ∫ x, h x * χ x = 0) :
    h =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hcd hcs ↦ ?_
  let gc : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (hcs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hcd)
  have hrew : (fun x ↦ g x • h x) = fun x ↦ h x * gc x := by
    ext x; change g x • h x = h x * (g x : ℂ); rw [Complex.real_smul, mul_comm]
  rw [hrew]; exact hvan gc

end LowFreqRemoval

/-! ### Smooth Symbol Inversion Away from the Origin -/

section SymbolInversion

private lemma hasTemperateGrowth_inv_of_lower_bound {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} (hq : q.HasTemperateGrowth) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hlow : ∀ ξ, c₀ ≤ q ξ) :
    (fun ξ ↦ (q ξ)⁻¹).HasTemperateGrowth := by
  refine ⟨hq.1.inv fun ξ ↦ (hc₀.trans_le (hlow ξ)).ne', fun k ↦ ?_⟩
  set ε : ℝ := min c₀ 1
  have hε : 0 < ε := lt_min hc₀ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right c₀ 1
  have hlow_ε : ∀ ξ, ε ≤ q ξ := fun ξ ↦ (min_le_left c₀ 1).trans (hlow ξ)
  choose N C hNC using fun i : ℕ ↦ hq.2 i
  set Nmax : ℕ := (Finset.range (k + 1)).sup N
  set Cmax : ℝ := max 1 (∑ i ∈ Finset.range (k + 1), max 0 (C i))
  have hCmax1 : 1 ≤ Cmax := le_max_left _ _
  refine ⟨Nmax * k, (Nat.factorial k : ℝ) ^ 2 * Cmax ^ k / ε ^ (k + 1), fun ξ ↦ ?_⟩
  have h1norm : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  set Cξ : ℝ := Cmax * (1 + ‖ξ‖) ^ Nmax
  have hCξ1 : 1 ≤ Cξ := one_le_mul_of_one_le_of_one_le hCmax1 (one_le_pow₀ h1norm)
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i q ξ‖ ≤ Cξ :=
    fun i _ hik ↦ by
      have hi_mem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have hCi_le : C i ≤ Cmax := (le_max_right 0 (C i)).trans
        ((Finset.single_le_sum (fun j _ ↦ le_max_left 0 (C j)) hi_mem).trans (le_max_right _ _))
      have hNi_le : N i ≤ Nmax := Finset.le_sup (f := N) hi_mem
      calc ‖iteratedFDeriv ℝ i q ξ‖
          ≤ C i * (1 + ‖ξ‖) ^ N i := hNC i ξ
        _ ≤ Cmax * (1 + ‖ξ‖) ^ N i := mul_le_mul_of_nonneg_right hCi_le (by positivity)
        _ ≤ Cmax * (1 + ‖ξ‖) ^ Nmax :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1norm hNi_le) (by positivity)
  refine (TauCeti.norm_iteratedFDeriv_inv_comp_le (hq.1.of_le (mod_cast le_top))
    hε hε1 ((hlow_ε ξ).trans (Real.le_norm_self _)) hCξ1 hD).trans_eq ?_
  rw [mul_pow, ← pow_mul]; ring

/-- Model second-order real-coefficient differential operator
$L_{c_\Delta, c_0, c_1, v}(g) = c_\Delta \Delta g + i c_0 g + c_1 \partial_v g$ on
$\mathcal{S}(\mathbb{R}^n; \mathbb{C})$. -/
def oseenEllipticOp {n : ℕ} (cΔ c0 c1 : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (cΔ : ℂ) • Δ g + (Complex.I * (c0 : ℂ)) • g + (c1 : ℂ) • ∂_{v} g

/-- Pointwise evaluation formula for `oseenEllipticOp`. -/
@[simp]
lemma oseenEllipticOp_apply {n : ℕ} (cΔ c0 c1 : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    oseenEllipticOp cΔ c0 c1 v g x =
      (cΔ : ℂ) * Δ g x + (Complex.I * (c0 : ℂ)) * g x + (c1 : ℂ) * ∂_{v} g x := rfl

/-- Continuity of `oseenEllipticOp` on Schwartz space $\mathcal{S}(\mathbb{R}^n; \mathbb{C})$. -/
lemma continuous_oseenEllipticOp {n : ℕ} (cΔ c0 c1 : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (oseenEllipticOp cΔ c0 c1 v) :=
  (((continuous_const_smul (cΔ : ℂ)).comp (continuous_laplacian_schwartz n)).add
    (continuous_const_smul (Complex.I * (c0 : ℂ)))).add
    ((continuous_const_smul (c1 : ℂ)).comp
      (LineDeriv.lineDerivOpCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) v).continuous)

private def oseenEllipticSymbol {n : ℕ} (cΔ c0 c1 : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((-(2 * π) ^ 2 * cΔ * ‖ξ‖ ^ 2 : ℝ) : ℂ) +
    Complex.I * ((c0 + 2 * π * c1 * ⟪ξ, v⟫ : ℝ) : ℂ)

private lemma fourier_oseenEllipticOp_apply {n : ℕ} (cΔ c0 c1 : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (oseenEllipticOp cΔ c0 c1 v g) ξ = oseenEllipticSymbol cΔ c0 c1 v ξ * 𝓕 g ξ := by
  simp only [oseenEllipticOp, oseenEllipticSymbol, FourierTransform.fourier_add,
    FourierTransform.fourier_smul, add_apply, smul_apply,
    SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_apply,
    smul_eq_mul, Complex.real_smul]
  push_cast; ring

private lemma oseenEllipticSymbol_hasTemperateGrowth {n : ℕ} (cΔ c0 c1 : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (oseenEllipticSymbol cΔ c0 c1 v).HasTemperateGrowth := by
  unfold oseenEllipticSymbol
  have h1 : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((-(2 * π) ^ 2 * cΔ * ‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.HasTemperateGrowth.const (-(2 * π) ^ 2 * cΔ)).mul
        (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))))
  have h2 : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.I * ((c0 + 2 * π * c1 * ⟪ξ, v⟫ : ℝ) : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul
      (Complex.hasTemperateGrowth_ofReal.comp
        ((Function.HasTemperateGrowth.const c0).add
          ((Function.HasTemperateGrowth.const (2 * π * c1)).mul
            (Function.hasTemperateGrowth_inner_left v))))
  exact h1.add h2

private lemma exists_preimage_oseenEllipticOp_of_fourier_eq_zero {n : ℕ}
    {cΔ c0 c1 : ℝ} (hcΔ : cΔ ≠ 0) (v : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) {φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hφ : ∀ ξ, ‖ξ‖ ≤ ε → 𝓕 φ ξ = 0) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ ξ, ‖ξ‖ ≤ ε → 𝓕 ψ ξ = 0) ∧ oseenEllipticOp cΔ c0 c1 v ψ = φ := by
  set P := oseenEllipticSymbol cΔ c0 c1 v
  have hP : P.HasTemperateGrowth := oseenEllipticSymbol_hasTemperateGrowth cΔ c0 c1 v
  set b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set c₀ : ℝ := (2 * π) ^ 4 * cΔ ^ 2 * (ε / 2) ^ 4
  have hc₀ : 0 < c₀ := by positivity
  set q : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ ↦ (P ξ).re ^ 2 + (P ξ).im ^ 2 + c₀ * b ξ
  have hq_tg : q.HasTemperateGrowth := by
    have hre : (fun ξ ↦ (P ξ).re).HasTemperateGrowth := Complex.hasTemperateGrowth_re.comp hP
    have him : (fun ξ ↦ (P ξ).im).HasTemperateGrowth := Complex.hasTemperateGrowth_im.comp hP
    have hb : (fun ξ ↦ b ξ).HasTemperateGrowth :=
      b.hasCompactSupport.hasTemperateGrowth b.contDiff
    exact ((hre.pow 2).add (him.pow 2)).add ((Function.HasTemperateGrowth.const c₀).mul hb)
  have hq_low : ∀ ξ, c₀ ≤ q ξ := fun ξ ↦ by
    rcases le_or_gt ‖ξ‖ (ε / 2) with hle | hgt
    · have hb1 : b ξ = 1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hle)
      dsimp only [q]; rw [hb1, mul_one]
      nlinarith [sq_nonneg (P ξ).re, sq_nonneg (P ξ).im]
    · have hre_eq : (P ξ).re = -(2 * π) ^ 2 * cΔ * ‖ξ‖ ^ 2 := by
        dsimp only [P, oseenEllipticSymbol]
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have hre_sq : c₀ ≤ (P ξ).re ^ 2 := by
        rw [hre_eq]
        have hpow : (ε / 2) ^ 4 ≤ ‖ξ‖ ^ 4 := pow_le_pow_left₀ (half_pos hε).le hgt.le 4
        have hsq_eq : (-(2 * π) ^ 2 * cΔ * ‖ξ‖ ^ 2) ^ 2 =
            (2 * π) ^ 4 * cΔ ^ 2 * ‖ξ‖ ^ 4 := by ring
        rw [hsq_eq]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
      dsimp only [q]; nlinarith [sq_nonneg (P ξ).im, b.nonneg' ξ]
  have hq_inv : (fun ξ ↦ (q ξ)⁻¹).HasTemperateGrowth :=
    hasTemperateGrowth_inv_of_lower_bound hq_tg hc₀ hq_low
  set m : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦ ((q ξ)⁻¹ : ℂ) * star (P ξ)
  have hm_tg : m.HasTemperateGrowth := by
    have h1 := (Complex.hasTemperateGrowth_ofReal.comp hq_inv).mul
      (Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp hP)
    have hfun : (Complex.ofReal ∘ fun ξ ↦ (q ξ)⁻¹) *
        (⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ P) = m := by
      ext ξ; simp [m]
    rwa [← hfun]
  set ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.fourierMultiplierCLM ℂ m φ
  have hψ_fourier : ∀ ξ, 𝓕 ψ ξ = m ξ * 𝓕 φ ξ := fun ξ ↦ by
    simp only [ψ, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hm_tg, smul_eq_mul]
  refine ⟨ψ, fun ξ hξ ↦ by rw [hψ_fourier, hφ ξ hξ, mul_zero],
    eq_of_fourier_eq fun ξ ↦ ?_⟩
  rw [fourier_oseenEllipticOp_apply, hψ_fourier]
  rcases le_or_gt ‖ξ‖ ε with hle | hgt
  · rw [hφ ξ hle, mul_zero, mul_zero]
  · have hb0 : b ξ = 0 := Function.notMem_support.mp <| by
      rw [b.support_eq, mem_ball_zero_iff]; exact not_lt.mpr hgt.le
    have hq_eq : (q ξ : ℂ) = P ξ * star (P ξ) := by
      dsimp only [q]
      rw [hb0, mul_zero, add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
      push_cast; ring
    have hq_ne : (q ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc₀.trans_le (hq_low ξ)).ne'
    calc P ξ * (m ξ * 𝓕 φ ξ)
        = ((q ξ : ℂ)⁻¹ * (P ξ * star (P ξ))) * 𝓕 φ ξ := by dsimp only [m]; ring
      _ = ((q ξ : ℂ)⁻¹ * (q ξ : ℂ)) * 𝓕 φ ξ := by rw [← hq_eq]
      _ = 𝓕 φ ξ := by rw [inv_mul_cancel₀ hq_ne, one_mul]

private lemma exists_preimage_laplacian_of_fourier_eq_zero {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) {φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hφ : ∀ ξ, ‖ξ‖ ≤ ε → 𝓕 φ ξ = 0) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ ξ, ‖ξ‖ ≤ ε → 𝓕 ψ ξ = 0) ∧ Δ ψ = φ := by
  obtain ⟨ψ, hψ_supp, hψ_eq⟩ := exists_preimage_oseenEllipticOp_of_fourier_eq_zero
    (cΔ := 1) (c0 := 0) (c1 := 0) one_ne_zero 0 hε hφ
  exact ⟨ψ, hψ_supp, by simpa [oseenEllipticOp] using hψ_eq⟩

end SymbolInversion

/-! ### Tempered Liouville Vanishing for $L^{r_1} + L^{r_2}$ ($1 \le r_1, r_2 < \infty$) -/

section TemperedLiouville

private lemma ae_eq_zero_of_forall_lowFreq_vanish {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : MemLp h₁ (ENNReal.ofReal r₁) volume)
    (hh₂ : MemLp h₂ (ENNReal.ofReal r₂) volume)
    (hlow : ∀ (ε : ℝ), 0 < ε → ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      (∀ ξ, ‖ξ‖ ≤ ε → 𝓕 φ ξ = 0) → ∫ x, (h₁ x + h₂ x) * φ x = 0) :
    (fun x ↦ h₁ x + h₂ x) =ᵐ[volume] 0 := by
  have hvan_all (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      ∫ x, (h₁ x + h₂ x) * χ x = 0 := by
    have hseq_zero (m : ℕ) :
        ∫ x, (h₁ x + h₂ x) *
          lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ x = 0 :=
      hlow _ (by positivity) _ (fun ξ hξ ↦ fourier_lowFreqRemoved_eq_zero _ χ hξ)
    have hsplit (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        (∫ x, (h₁ x + h₂ x) * φ x) = (∫ x, h₁ x * φ x) + (∫ x, h₂ x * φ x) := by
      have hi1 := integrable_mul_of_memLp_conj hr₁ hh₁ (φ.memLp _ volume)
      have hi2 := integrable_mul_of_memLp_conj hr₂ hh₂ (φ.memLp _ volume)
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hsum : Tendsto (fun m : ℕ ↦
        ∫ x, (h₁ x + h₂ x) *
          lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) χ x)
        atTop (𝓝 (∫ x, (h₁ x + h₂ x) * χ x)) := by
      simp_rw [hsplit]
      exact (tendsto_integral_mul_lowFreqRemoved hr₁ hh₁ χ).add
        (tendsto_integral_mul_lowFreqRemoved hr₂ hh₂ χ)
    exact tendsto_nhds_unique hsum
      ((tendsto_const_nhds (x := (0 : ℂ))).congr fun m ↦ (hseq_zero m).symm)
  have hloc : LocallyIntegrable (fun x ↦ h₁ x + h₂ x) volume :=
    (hh₁.locallyIntegrable
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr₁)).add
      (hh₂.locallyIntegrable
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr₂))
  exact ae_eq_zero_of_forall_schwartz_integral_zero hloc hvan_all

/-- If $h_1 \in L^{r_1}(\mathbb{R}^n)$ and $h_2 \in L^{r_2}(\mathbb{R}^n)$
($1 \le r_1, r_2 < \infty$) satisfy
$\int (h_1 + h_2) \, L_{c_\Delta, c_0, c_1, v}(\psi) = 0$ for all Schwartz $\psi$
($c_\Delta \ne 0$), then $h_1 + h_2 = 0$ almost everywhere. -/
theorem ae_eq_zero_of_integral_oseenEllipticOp_eq_zero {n : ℕ} [NeZero n]
    {cΔ c0 c1 : ℝ} (hcΔ : cΔ ≠ 0) (v : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : MemLp h₁ (ENNReal.ofReal r₁) volume)
    (hh₂ : MemLp h₂ (ENNReal.ofReal r₂) volume)
    (hzero : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫ x, (h₁ x + h₂ x) * oseenEllipticOp cΔ c0 c1 v ψ x = 0) :
    (fun x ↦ h₁ x + h₂ x) =ᵐ[volume] 0 :=
  ae_eq_zero_of_forall_lowFreq_vanish hr₁ hr₂ hh₁ hh₂ fun ε hε φ hφ ↦ by
    obtain ⟨ψ, -, hψ⟩ := exists_preimage_oseenEllipticOp_of_fourier_eq_zero hcΔ v hε hφ
    rw [← hψ]; exact hzero ψ

/-- If $h_1 \in L^{r_1}(\mathbb{R}^n)$ and $h_2 \in L^{r_2}(\mathbb{R}^n)$
($1 \le r_1, r_2 < \infty$) satisfy
$\int (h_1 + h_2) \, L_{c_\Delta, c_0, c_1, v}(\Delta \psi) = 0$ for all Schwartz $\psi$
($c_\Delta \ne 0$), then $h_1 + h_2 = 0$ almost everywhere. -/
theorem ae_eq_zero_of_integral_oseenEllipticOp_laplacian_eq_zero {n : ℕ} [NeZero n]
    {cΔ c0 c1 : ℝ} (hcΔ : cΔ ≠ 0) (v : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : MemLp h₁ (ENNReal.ofReal r₁) volume)
    (hh₂ : MemLp h₂ (ENNReal.ofReal r₂) volume)
    (hzero : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫ x, (h₁ x + h₂ x) * oseenEllipticOp cΔ c0 c1 v (Δ ψ) x = 0) :
    (fun x ↦ h₁ x + h₂ x) =ᵐ[volume] 0 :=
  ae_eq_zero_of_forall_lowFreq_vanish hr₁ hr₂ hh₁ hh₂ fun ε hε φ hφ ↦ by
    obtain ⟨ψ₁, hψ₁_supp, hψ₁⟩ :=
      exists_preimage_oseenEllipticOp_of_fourier_eq_zero hcΔ v hε hφ
    obtain ⟨ψ, -, hψ⟩ := exists_preimage_laplacian_of_fourier_eq_zero hε hψ₁_supp
    rw [← hψ₁, ← hψ]; exact hzero ψ

private lemma integral_sum_mul_eq_zero_of_cs_op {n : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : MemLp h₁ (ENNReal.ofReal r₁) volume)
    (hh₂ : MemLp h₂ (ENNReal.ofReal r₂) volume)
    {L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hL : Continuous L)
    (hcs : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), HasCompactSupport φ →
      ∫ x, (h₁ x + h₂ x) * L φ x = 0)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, (h₁ x + h₂ x) * L ψ x = 0 := by
  obtain ⟨ψseq, hsupp, htend⟩ := exists_compactly_supported_schwartz_cutoff_seq ψ
  have hL_tend : Tendsto (fun m ↦ L (ψseq m)) atTop (𝓝 (L ψ)) := (hL.tendsto ψ).comp htend
  have hsplit (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      (∫ x, (h₁ x + h₂ x) * L φ x) =
        (∫ x, h₁ x * L φ x) + (∫ x, h₂ x * L φ x) := by
    have hi1 := integrable_mul_of_memLp_conj hr₁ hh₁ ((L φ).memLp _ volume)
    have hi2 := integrable_mul_of_memLp_conj hr₂ hh₂ ((L φ).memLp _ volume)
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have ht1 := tendsto_integral_mul_of_tendsto_eLpNorm hr₁ hh₁
    (fun m ↦ (L (ψseq m)).memLp _ volume) ((L ψ).memLp _ volume)
    (tendsto_eLpNorm_of_tendsto_schwartz hL_tend)
  have ht2 := tendsto_integral_mul_of_tendsto_eLpNorm hr₂ hh₂
    (fun m ↦ (L (ψseq m)).memLp _ volume) ((L ψ).memLp _ volume)
    (tendsto_eLpNorm_of_tendsto_schwartz hL_tend)
  have hsum : Tendsto (fun m ↦ ∫ x, (h₁ x + h₂ x) * L (ψseq m) x)
      atTop (𝓝 (∫ x, (h₁ x + h₂ x) * L ψ x)) := by
    simp_rw [hsplit]; exact ht1.add ht2
  exact tendsto_nhds_unique hsum
    ((tendsto_const_nhds (x := (0 : ℂ))).congr fun m ↦ (hcs (ψseq m) (hsupp m)).symm)

/-- Compactly supported Schwartz version of `ae_eq_zero_of_integral_oseenEllipticOp_eq_zero`. -/
theorem ae_eq_zero_of_integral_oseenEllipticOp_cs_eq_zero {n : ℕ} [NeZero n]
    {cΔ c0 c1 : ℝ} (hcΔ : cΔ ≠ 0) (v : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : MemLp h₁ (ENNReal.ofReal r₁) volume)
    (hh₂ : MemLp h₂ (ENNReal.ofReal r₂) volume)
    (hzero : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), HasCompactSupport ψ →
      ∫ x, (h₁ x + h₂ x) * oseenEllipticOp cΔ c0 c1 v ψ x = 0) :
    (fun x ↦ h₁ x + h₂ x) =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_oseenEllipticOp_eq_zero hcΔ v hr₁ hr₂ hh₁ hh₂
    (integral_sum_mul_eq_zero_of_cs_op hr₁ hr₂ hh₁ hh₂
      (continuous_oseenEllipticOp cΔ c0 c1 v) hzero)

/-- Compactly supported Schwartz version of
`ae_eq_zero_of_integral_oseenEllipticOp_laplacian_eq_zero`. -/
theorem ae_eq_zero_of_integral_oseenEllipticOp_laplacian_cs_eq_zero {n : ℕ} [NeZero n]
    {cΔ c0 c1 : ℝ} (hcΔ : cΔ ≠ 0) (v : EuclideanSpace ℝ (Fin n))
    {r₁ r₂ : ℝ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hh₁ : MemLp h₁ (ENNReal.ofReal r₁) volume)
    (hh₂ : MemLp h₂ (ENNReal.ofReal r₂) volume)
    (hzero : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), HasCompactSupport ψ →
      ∫ x, (h₁ x + h₂ x) * oseenEllipticOp cΔ c0 c1 v (Δ ψ) x = 0) :
    (fun x ↦ h₁ x + h₂ x) =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_oseenEllipticOp_laplacian_eq_zero hcΔ v hr₁ hr₂ hh₁ hh₂
    (integral_sum_mul_eq_zero_of_cs_op hr₁ hr₂ hh₁ hh₂
      ((continuous_oseenEllipticOp cΔ c0 c1 v).comp (continuous_laplacian_schwartz n)) hzero)

end TemperedLiouville

/-! ### Euclidean Oseen Schwartz-to-Weak Density Transfer -/

section EuclideanOseenDensity

private lemma complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp {n : ℕ} (j : Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    complexMultiIndexPartialDeriv (unitMultiIndex j) g x =
      ∂_{EuclideanSpace.single j (1 : ℝ)} g x := by
  have hre : fderiv ℝ (fun y ↦ (g y).re) x (EuclideanSpace.single j 1) =
      (∂_{EuclideanSpace.single j (1 : ℝ)} g x).re := by
    have hfd := (Complex.reCLM.hasFDerivAt.comp x g.differentiableAt.hasFDerivAt).fderiv
    simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j 1)) hfd
  have him : fderiv ℝ (fun y ↦ (g y).im) x (EuclideanSpace.single j 1) =
      (∂_{EuclideanSpace.single j (1 : ℝ)} g x).im := by
    have hfd := (Complex.imCLM.hasFDerivAt.comp x g.differentiableAt.hasFDerivAt).fderiv
    simpa [Function.comp_def, SchwartzMap.lineDerivOp_apply_eq_fderiv] using
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j 1)) hfd
  apply Complex.ext
  · rw [complexMultiIndexPartialDeriv_re, multiIndexPartialDerivEuc_unitMultiIndex]; exact hre
  · rw [complexMultiIndexPartialDeriv_im, multiIndexPartialDerivEuc_unitMultiIndex]; exact him

private lemma complexMultiIndexPartialDeriv_two_unitMultiIndex_eq_lineDerivOp {n : ℕ} (k : Fin n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x =
      ∂_{EuclideanSpace.single k (1 : ℝ)} (∂_{EuclideanSpace.single k (1 : ℝ)} g) x := by
  have hre_cd : ContDiff ℝ ∞ (fun y ↦ (g y).re) := Complex.reCLM.contDiff.comp (g.smooth ⊤)
  have him_cd : ContDiff ℝ ∞ (fun y ↦ (g y).im) := Complex.imCLM.contDiff.comp (g.smooth ⊤)
  have hre1 : (fun y ↦ partialDerivEuc k (fun z ↦ (g z).re) y) =
      fun y ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} g y).re := funext fun y ↦ by
    simpa [complexMultiIndexPartialDeriv_re, multiIndexPartialDerivEuc_unitMultiIndex] using
      congrArg Complex.re (complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp k g y)
  have him1 : (fun y ↦ partialDerivEuc k (fun z ↦ (g z).im) y) =
      fun y ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} g y).im := funext fun y ↦ by
    simpa [complexMultiIndexPartialDeriv_im, multiIndexPartialDerivEuc_unitMultiIndex] using
      congrArg Complex.im (complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp k g y)
  apply Complex.ext
  · rw [complexMultiIndexPartialDeriv_re,
      multiIndexPartialDerivEuc_add (unitMultiIndex k) (unitMultiIndex k) hre_cd,
      multiIndexPartialDerivEuc_unitMultiIndex, multiIndexPartialDerivEuc_unitMultiIndex]
    change partialDerivEuc k (fun y ↦ partialDerivEuc k (fun z ↦ (g z).re) y) x = _
    rw [hre1]
    simpa [complexMultiIndexPartialDeriv_re, multiIndexPartialDerivEuc_unitMultiIndex] using
      congrArg Complex.re (complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp k
        (∂_{EuclideanSpace.single k (1 : ℝ)} g) x)
  · rw [complexMultiIndexPartialDeriv_im,
      multiIndexPartialDerivEuc_add (unitMultiIndex k) (unitMultiIndex k) him_cd,
      multiIndexPartialDerivEuc_unitMultiIndex, multiIndexPartialDerivEuc_unitMultiIndex]
    change partialDerivEuc k (fun y ↦ partialDerivEuc k (fun z ↦ (g z).im) y) x = _
    rw [him1]
    simpa [complexMultiIndexPartialDeriv_im, multiIndexPartialDerivEuc_unitMultiIndex] using
      congrArg Complex.im (complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp k
        (∂_{EuclideanSpace.single k (1 : ℝ)} g) x)

private lemma sum_complexMultiIndexPartialDeriv_eq_laplacian {n : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ k : Fin n, complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) =
      Δ g x := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ) g]
  simp only [sum_apply, EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun k _ ↦
    complexMultiIndexPartialDeriv_two_unitMultiIndex_eq_lineDerivOp k g x

private lemma memLp_piLp_coord {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → PiLp 2 fun _ : ι ↦ ℂ} (hf : MemLp f p μ) (i : ι) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma complex_weakDeriv_integral_eq {n : ℕ} {α : Fin n → ℕ}
    {u w : EuclideanSpace ℝ (Fin n) → ℂ}
    (hre : HasEuclideanMultiIndexWeakDeriv univ α (fun x ↦ (u x).re) (fun x ↦ (w x).re))
    (him : HasEuclideanMultiIndexWeakDeriv univ α (fun x ↦ (u x).im) (fun x ↦ (w x).im))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsSmoothCompactSupportedEucOn univ φ) :
    ∫ x, u x * (multiIndexPartialDerivEuc α φ x : ℂ) =
      (-1 : ℂ) ^ multiIndexAbs α * ∫ x, w x * (φ x : ℂ) := by
  have hdφ := hφ.multiIndexPartialDerivEuc α
  have hint {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
      (hg₁ : LocallyIntegrableOn g₁ univ volume)
      (hg₂ : IsSmoothCompactSupportedEucOn univ g₂) :
      Integrable (fun x ↦ ((g₁ x * g₂ x : ℝ) : ℂ)) volume := by
    simpa [smul_eq_mul] using Complex.ofRealCLM.integrable_comp
      ((locallyIntegrableOn_univ.mp hg₁).integrable_smul_right_of_hasCompactSupport
        hg₂.2.1.continuous hg₂.1)
  have hsplit (g₁ : EuclideanSpace ℝ (Fin n) → ℂ)
      (g₂ : EuclideanSpace ℝ (Fin n) → ℝ) :
      (fun x ↦ g₁ x * (g₂ x : ℂ)) = fun x ↦
        (((g₁ x).re * g₂ x : ℝ) : ℂ) +
          Complex.I * (((g₁ x).im * g₂ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  have hcast (g : EuclideanSpace ℝ (Fin n) → ℝ) :
      (∫ x, (g x : ℂ)) = ((∫ x, g x : ℝ) : ℂ) := integral_ofReal
  rw [hsplit u _, hsplit w _,
    integral_add (hint hre.1 hdφ) ((hint him.1 hdφ).const_mul Complex.I),
    integral_add (hint hre.2.1 hφ) ((hint him.2.1 hφ).const_mul Complex.I),
    integral_const_mul, integral_const_mul, hcast, hcast, hcast, hcast]
  have h1 := hre.2.2 φ hφ
  have h2 := him.2.2 φ hφ
  simp only [Measure.restrict_univ] at h1 h2
  rw [h1, h2]; push_cast; ring

private lemma weak_oseen_real_cs_pairing {n : ℕ} [NeZero n] {q r lam : ℝ} (hq : 1 < q)
    (hr : 1 ≤ r) {v : EuclideanSpace ℝ (Fin n) → ℂ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)}
    (hhess : HasEuclideanWeakHessScalar n v Dv D2v) (hD2v : MemLp D2v (ENNReal.ofReal q) volume)
    (hDv0 : MemLp (fun x ↦ Dv x 0) (ENNReal.ofReal q) volume)
    (hv : MemLp v (ENNReal.ofReal r) volume) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcd : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∫ x, v x *
        (((∑ k : Fin n,
            multiIndexPartialDerivEuc (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) -
          (lam : ℂ) * (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ)) =
      ∫ x, ((∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0) * (φ x : ℂ) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  have hloc_v : LocallyIntegrable v volume := hv.locallyIntegrable hr1
  have hloc_D2v (k : Fin n) : LocallyIntegrable (fun x ↦ D2v x (k, k)) volume :=
    (memLp_piLp_coord hD2v (k, k)).locallyIntegrable hq1
  have hloc_Dv0 : LocallyIntegrable (fun x ↦ Dv x 0) volume := hDv0.locallyIntegrable hq1
  have hint_mul {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : LocallyIntegrable u volume)
      {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : IsSmoothCompactSupportedEucOn univ ψ) :
      Integrable (fun x ↦ u x * (ψ x : ℂ)) volume := by
    simpa only [smul_eq_mul, Function.comp_def] using hu.integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_ofReal.comp hψ.2.1.continuous) (hψ.1.comp_left Complex.ofReal_zero)
  have hφ : IsSmoothCompactSupportedEucOn univ φ := ⟨hcs, hcd, subset_univ _⟩
  have hi_lap : Integrable (fun x ↦ ∑ k : Fin n, v x *
      (multiIndexPartialDerivEuc (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) volume :=
    integrable_finsetSum _ fun k _ ↦ hint_mul hloc_v (hφ.multiIndexPartialDerivEuc _)
  have hi_drv : Integrable (fun x ↦ (lam : ℂ) * (v x *
      (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ))) volume :=
    (hint_mul hloc_v (hφ.multiIndexPartialDerivEuc _)).const_mul _
  have hi_r1 : Integrable (fun x ↦ ∑ k : Fin n, D2v x (k, k) * (φ x : ℂ)) volume :=
    integrable_finsetSum _ fun k _ ↦ hint_mul (hloc_D2v k) hφ
  have hi_r2 : Integrable (fun x ↦ (lam : ℂ) * (Dv x 0 * (φ x : ℂ))) volume :=
    (hint_mul hloc_Dv0 hφ).const_mul _
  have hlap : (∫ x, ∑ k : Fin n, v x *
        (multiIndexPartialDerivEuc (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) =
      ∫ x, ∑ k : Fin n, D2v x (k, k) * (φ x : ℂ) := by
    rw [integral_finsetSum _ fun k _ ↦ hint_mul hloc_v (hφ.multiIndexPartialDerivEuc _),
      integral_finsetSum _ fun k _ ↦ hint_mul (hloc_D2v k) hφ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := complex_weakDeriv_integral_eq (hhess.2 k k).1 (hhess.2 k k).2.1 hφ
    have habs : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
      rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex]
    rw [hk, habs]; norm_num
  have hdrv : (∫ x, (lam : ℂ) *
        (v x * (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ))) =
      -(∫ x, (lam : ℂ) * (Dv x 0 * (φ x : ℂ))) := by
    have h0 := complex_weakDeriv_integral_eq (hhess.1 0).1 (hhess.1 0).2 hφ
    rw [integral_const_mul, integral_const_mul, h0, multiIndexAbs_unitMultiIndex]; ring
  rw [show (fun x ↦ v x * (((∑ k : Fin n,
        multiIndexPartialDerivEuc (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) -
        (lam : ℂ) * (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ))) =
      fun x ↦ (∑ k : Fin n, v x *
        (multiIndexPartialDerivEuc (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) -
        (lam : ℂ) * (v x * (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ)) from
      funext fun _ ↦ by simp [mul_sub, Finset.mul_sum]; ring,
    show (fun x ↦ ((∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0) * (φ x : ℂ)) =
      fun x ↦ (∑ k : Fin n, D2v x (k, k) * (φ x : ℂ)) +
        (lam : ℂ) * (Dv x 0 * (φ x : ℂ)) from
      funext fun _ ↦ by simp [add_mul, Finset.sum_mul, mul_assoc],
    integral_sub hi_lap hi_drv, integral_add hi_r1 hi_r2, hlap, hdrv, sub_neg_eq_add]

private lemma weak_oseen_schwartz_pairing {n : ℕ} [NeZero n] {q r lam : ℝ} (hq : 1 < q)
    (hr : 1 ≤ r) {v : EuclideanSpace ℝ (Fin n) → ℂ}
    {Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)}
    (hhess : HasEuclideanWeakHessScalar n v Dv D2v) (hD2v : MemLp D2v (ENNReal.ofReal q) volume)
    (hDv0 : MemLp (fun x ↦ Dv x 0) (ENNReal.ofReal q) volume)
    (hv : MemLp v (ENNReal.ofReal r) volume)
    (η : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, v x * (Δ η x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} η x) =
      ∫ x, ((∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0) * η x := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  set f : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0
  have hf_mem : MemLp f (ENNReal.ofReal q) volume :=
    (memLp_finsetSum Finset.univ fun k _ ↦ memLp_piLp_coord hD2v (k, k)).add
      (hDv0.const_mul (lam : ℂ))
  have hschwartz_cs (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hcs : HasCompactSupport g) :
      ∫ x, v x * (Δ g x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} g x) =
        ∫ x, f x * g x := by
    have hre_cs : HasCompactSupport (fun x ↦ (g x).re) := hcs.comp_left Complex.zero_re
    have him_cs : HasCompactSupport (fun x ↦ (g x).im) := hcs.comp_left Complex.zero_im
    have hre_cd : ContDiff ℝ ∞ (fun x ↦ (g x).re) :=
      Complex.reCLM.contDiff.comp (g.smooth ⊤)
    have him_cd : ContDiff ℝ ∞ (fun x ↦ (g x).im) :=
      Complex.imCLM.contDiff.comp (g.smooth ⊤)
    have hi_real (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hcd : ContDiff ℝ ∞ φ)
        (hcs' : HasCompactSupport φ) :
        Integrable (fun x ↦ v x *
          (((∑ k : Fin n, multiIndexPartialDerivEuc
              (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) -
            (lam : ℂ) * (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ))) volume := by
      have hi_α (α : Fin n → ℕ) : Integrable
          (fun x ↦ v x * (multiIndexPartialDerivEuc α φ x : ℂ)) volume := by
        simpa only [smul_eq_mul, Function.comp_def] using
          (hv.locallyIntegrable hr1).integrable_smul_right_of_hasCompactSupport
            (Complex.continuous_ofReal.comp (contDiff_multiIndexPartialDerivEuc α hcd).continuous)
            ((hasCompactSupport_multiIndexPartialDerivEuc α hcs').comp_left Complex.ofReal_zero)
      exact ((integrable_finsetSum _ fun k _ ↦ hi_α _).sub
        ((hi_α (unitMultiIndex 0)).const_mul (lam : ℂ))).congr
        (Eventually.of_forall fun _ ↦ by simp [mul_sub, Finset.mul_sum]; ring)
    have hi_f (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hcd : ContDiff ℝ ∞ φ)
        (hcs' : HasCompactSupport φ) : Integrable (fun x ↦ f x * (φ x : ℂ)) volume := by
      simpa only [smul_eq_mul, Function.comp_def] using
        (hf_mem.locallyIntegrable hq1).integrable_smul_right_of_hasCompactSupport
          (Complex.continuous_ofReal.comp hcd.continuous) (hcs'.comp_left Complex.ofReal_zero)
    let opR (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
      ((∑ k : Fin n,
          multiIndexPartialDerivEuc (unitMultiIndex k + unitMultiIndex k) φ x : ℝ) : ℂ) -
        (lam : ℂ) * (multiIndexPartialDerivEuc (unitMultiIndex 0) φ x : ℂ)
    have hsplit_op (x : EuclideanSpace ℝ (Fin n)) :
        Δ g x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} g x =
        opR (fun y ↦ (g y).re) x + Complex.I * opR (fun y ↦ (g y).im) x := by
      rw [← sum_complexMultiIndexPartialDeriv_eq_laplacian g x,
        ← complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp 0 g x]
      simp only [opR, complexMultiIndexPartialDeriv_def, Complex.ofReal_sum,
        Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    calc ∫ x, v x * (Δ g x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} g x)
        = (∫ x, v x * opR (fun y ↦ (g y).re) x) +
          Complex.I * ∫ x, v x * opR (fun y ↦ (g y).im) x := by
          rw [← integral_const_mul, ← integral_add (hi_real _ hre_cd hre_cs)
            ((hi_real _ him_cd him_cs).const_mul Complex.I)]
          congr 1; ext x; rw [hsplit_op x]; ring
      _ = (∫ x, f x * ((g x).re : ℂ)) + Complex.I * ∫ x, f x * ((g x).im : ℂ) := by
          rw [weak_oseen_real_cs_pairing hq hr hhess hD2v hDv0 hv hre_cd hre_cs,
            weak_oseen_real_cs_pairing hq hr hhess hD2v hDv0 hv him_cd him_cs]
      _ = ∫ x, f x * g x := by
          rw [← integral_const_mul, ← integral_add (hi_f _ hre_cd hre_cs)
            ((hi_f _ him_cd him_cs).const_mul Complex.I)]
          congr 1; ext x
          have hgx : g x = ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ) := by
            apply Complex.ext <;> simp
          conv_rhs => rw [hgx]
          ring
  obtain ⟨ηseq, hsupp, hη_tend⟩ := exists_compactly_supported_schwartz_cutoff_seq η
  let L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    oseenEllipticOp 1 0 (-lam) (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
  have hL_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
      L g x = Δ g x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} g x := by
    simp [L, oseenEllipticOp, sub_eq_add_neg]
  have hop_tend : Tendsto (fun m ↦ L (ηseq m)) atTop (𝓝 (L η)) :=
    ((continuous_oseenEllipticOp 1 0 (-lam) _).tendsto η).comp hη_tend
  have hlhs_tend := tendsto_integral_mul_of_tendsto_eLpNorm hr hv
    (fun m ↦ (L (ηseq m)).memLp _ volume) ((L η).memLp _ volume)
    (tendsto_eLpNorm_of_tendsto_schwartz hop_tend)
  have hrhs_tend := tendsto_integral_mul_of_tendsto_eLpNorm hq.le hf_mem
    (fun m ↦ (ηseq m).memLp _ volume) (η.memLp _ volume)
    (tendsto_eLpNorm_of_tendsto_schwartz hη_tend)
  simp_rw [hL_apply] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend
    (hrhs_tend.congr fun m ↦ (hschwartz_cs (ηseq m) (hsupp m)).symm)

private lemma exists_memLp_limit_of_cauchy {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [CompleteSpace G] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → EuclideanSpace ℝ (Fin n) → G} (hu : ∀ m, MemLp (u m) p volume)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, lpNorm (u m - u k) p volume < ε) :
    ∃ w : EuclideanSpace ℝ (Fin n) → G, MemLp w p volume ∧
      Tendsto (fun m ↦ lpNorm (u m - w) p volume) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ lpNorm (u m) p volume) atTop (𝓝 (lpNorm w p volume)) := by
  let U : ℕ → Lp G p volume := fun m ↦ (hu m).toLp (u m)
  have hdist (m k : ℕ) : dist (U m) (U k) = lpNorm (u m - u k) p volume := by
    rw [dist_eq_norm, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (U m) (U k), (hu m).coeFn_toLp, (hu k).coeFn_toLp] with x hs hm hk
    rw [hs, Pi.sub_apply, hm, hk]; rfl
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm k hk ↦ by rw [hdist]; exact hN m hm k hk⟩)
  have hdist_W (m : ℕ) :
      dist (U m) W = lpNorm (u m - (W : EuclideanSpace ℝ (Fin n) → G)) p volume := by
    rw [dist_eq_norm, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [Lp.coeFn_sub (U m) W, (hu m).coeFn_toLp] with x hs hm
    rw [hs, Pi.sub_apply, hm]; rfl
  have hnorm_U (m : ℕ) : ‖U m‖ = lpNorm (u m) p volume :=
    (Lp.norm_def (U m)).trans (congrArg ENNReal.toReal (eLpNorm_congr_ae (hu m).coeFn_toLp))
  have hnorm_W : ‖W‖ = lpNorm (W : EuclideanSpace ℝ (Fin n) → G) p volume := Lp.norm_def W
  exact ⟨(W : EuclideanSpace ℝ (Fin n) → G), Lp.memLp W,
    by simpa [hdist_W] using tendsto_iff_dist_tendsto_zero.mp hW,
    by simpa [hnorm_U, hnorm_W] using hW.norm⟩

private lemma exists_lowFreq_schwartz_approx {n : ℕ} [NeZero n] {q : ℝ} (hq : 1 < q)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∃ (fseq : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (εseq : ℕ → ℝ),
      (∀ m, 0 < εseq m) ∧
      (∀ m ξ, ‖ξ‖ ≤ εseq m → 𝓕 (fseq m) ξ = 0) ∧
      Tendsto (fun m ↦ eLpNorm (f - ⇑(fseq m)) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  have hq_gt : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).mpr hq
  have hex (m : ℕ) : ∃ (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ε : ℝ), 0 < ε ∧
      (∀ ξ, ‖ξ‖ ≤ ε → 𝓕 g ξ = 0) ∧
      eLpNorm (f - ⇑g) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    have hδ : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    obtain ⟨χ, hcs, hcd, hle⟩ := hf.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hq1 hδ
    let h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hcs.toSchwartzMap hcd
    obtain ⟨k, hk⟩ := ((tendsto_eLpNorm_lowFreqPart_zero h hq_gt).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
    refine ⟨lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) h,
      1 / ((k : ℝ) + 1), by positivity,
      fun ξ hξ ↦ fourier_lowFreqRemoved_eq_zero _ h hξ, ?_⟩
    have hsplit : f - ⇑(lowFreqRemoved (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) h) =
        (f - χ) + (lowFreqPart (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) h :
          EuclideanSpace ℝ (Fin n) → ℂ) := by
      ext x; simp only [Pi.sub_apply, Pi.add_apply, lowFreqRemoved, sub_apply]
      change f x - (χ x - (lowFreqPart _ h) x) = f x - χ x + (lowFreqPart _ h) x; ring
    rw [hsplit]
    calc eLpNorm ((f - χ) + (lowFreqPart _ h : EuclideanSpace ℝ (Fin n) → ℂ))
            (ENNReal.ofReal q) volume
        ≤ eLpNorm (f - χ) (ENNReal.ofReal q) volume +
            eLpNorm (lowFreqPart _ h : EuclideanSpace ℝ (Fin n) → ℂ)
              (ENNReal.ofReal q) volume := eLpNorm_add_le hq1
      _ ≤ ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) +
            ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) := add_le_add hle hk.le
      _ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; field_simp; ring
  choose fseq εseq hε hsupp hbound using hex
  refine ⟨fseq, εseq, hε, hsupp, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ bot_le) hbound⟩
  have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hdiv

private lemma cauchy_of_linear_lp_bound {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    {q s a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {u : ℕ → EuclideanSpace ℝ (Fin n) → G}
    {fseq : ℕ → EuclideanSpace ℝ (Fin n) → ℂ}
    (hsub : ∀ m k, a * lpNorm (u m - u k) (ENNReal.ofReal s) volume ≤
      C * lpNorm (fseq m - fseq k) (ENNReal.ofReal q) volume)
    (hf_cauchy : ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      lpNorm (fseq m - fseq k) (ENNReal.ofReal q) volume < δ) :
    ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      lpNorm (u m - u k) (ENNReal.ofReal s) volume < δ := by
  intro δ hδ
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · exact ⟨0, fun m _ k _ ↦
      (nonpos_of_mul_nonpos_right (by simpa using hsub m k) ha).trans_lt hδ⟩
  · obtain ⟨N, hN⟩ := hf_cauchy (a * δ / C) (by positivity)
    refine ⟨N, fun m hm k hk ↦ lt_of_mul_lt_mul_left ?_ ha.le⟩
    calc a * lpNorm (u m - u k) (ENNReal.ofReal s) volume
        ≤ C * lpNorm (fseq m - fseq k) (ENNReal.ofReal q) volume := hsub m k
      _ < C * (a * δ / C) := mul_lt_mul_of_pos_left (hN m hm k hk) hC_pos
      _ = a * δ := mul_div_cancel₀ _ hC_pos.ne'

private lemma tendsto_eLpNorm_of_tendsto_lpNorm {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    {p : ℝ≥0∞} {u : ℕ → EuclideanSpace ℝ (Fin n) → G}
    {w : EuclideanSpace ℝ (Fin n) → G} (hu : ∀ m, MemLp (u m) p volume)
    (hw : MemLp w p volume) (ht : Tendsto (fun m ↦ lpNorm (u m - w) p volume) atTop (𝓝 0)) :
    Tendsto (fun m ↦ eLpNorm (u m - w) p volume) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m ↦ ENNReal.ofReal (lpNorm (u m - w) p volume)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
  exact h0.congr fun m ↦ ENNReal.ofReal_toReal ((hu m).sub hw).eLpNorm_lt_top.ne

private lemma schwartz_ibp_oseen {n : ℕ} [NeZero n] (lam : ℝ)
    (g ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫ x, g x * (Δ ψ x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} ψ x) =
      ∫ x, oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) g x * ψ x := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have h1 := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume) g ψ
  have h2 := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) g ψ e0
  have hi (a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Integrable (fun x ↦ a x * b x) volume :=
    (a.memLp 2 volume).integrable_mul (b.memLp 2 volume)
  rw [show (fun x ↦ g x * (Δ ψ x - (lam : ℂ) * ∂_{e0} ψ x)) =
      fun x ↦ g x * Δ ψ x - (lam : ℂ) * (g x * ∂_{e0} ψ x) from funext fun _ ↦ by ring,
    show (fun x ↦ oseenEllipticOp 1 0 lam e0 g x * ψ x) =
      fun x ↦ Δ g x * ψ x + (lam : ℂ) * (∂_{e0} g x * ψ x) from
      funext fun _ ↦ by simp [oseenEllipticOp]; ring,
    integral_sub (hi g (Δ ψ)) ((hi g (∂_{e0} ψ)).const_mul _),
    integral_add (hi (Δ g) ψ) ((hi (∂_{e0} g) ψ).const_mul _),
    integral_const_mul, integral_const_mul, h1, h2]
  simp

/-- Euclidean Schwartz graph-norm density transfer on $\mathbb{R}^n$ ($n \ge 2$): transfers
uniform Schwartz anisotropic Oseen gradient and velocity bounds to weak solutions
$v \in W^{2,q}_{\mathrm{loc}}(\mathbb{R}^n) \cap L^r(\mathbb{R}^n)$ with
$D^2 v, \partial_{x_0} v \in L^q(\mathbb{R}^n)$. -/
theorem bruhat_tempered_oseen_euclidean :
    ∀ (n : ℕ) [NeZero n] (q r lam : ℝ), 2 ≤ n → 1 < q → 1 ≤ r → 0 < lam →
      ∀ (v : EuclideanSpace ℝ (Fin n) → ℂ)
        (Dv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n))
        (D2v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n × Fin n)),
        HasEuclideanWeakHessScalar n v Dv D2v → MemLp D2v (ENNReal.ofReal q) volume →
        MemLp (fun x ↦ Dv x 0) (ENNReal.ofReal q) volume → MemLp v (ENNReal.ofReal r) volume →
        (∀ C : ℝ, 0 ≤ C → q < (n : ℝ) + 1 →
          (∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            lam ^ (1 / ((n : ℝ) + 1)) *
              lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
                complexMultiIndexPartialDeriv (unitMultiIndex j) g x)
                (ENNReal.ofReal (oseenGradExponentDim n q)) volume ≤
              C * lpNorm (fun x ↦
                (∑ k : Fin n,
                  complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
                (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x)
                (ENNReal.ofReal q) volume) →
          MemLp Dv (ENNReal.ofReal (oseenGradExponentDim n q)) volume ∧
          lam ^ (1 / ((n : ℝ) + 1)) *
            lpNorm Dv (ENNReal.ofReal (oseenGradExponentDim n q)) volume ≤
            C * lpNorm (fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0)
              (ENNReal.ofReal q) volume) ∧
        (∀ C : ℝ, 0 ≤ C → q < ((n : ℝ) + 1) / 2 →
          (∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            lam ^ (2 / ((n : ℝ) + 1)) *
              lpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ)
                (ENNReal.ofReal (oseenFctExponentDim n q)) volume ≤
              C * lpNorm (fun x ↦
                (∑ k : Fin n,
                  complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
                (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x)
                (ENNReal.ofReal q) volume) →
          MemLp v (ENNReal.ofReal (oseenFctExponentDim n q)) volume ∧
          lam ^ (2 / ((n : ℝ) + 1)) *
            lpNorm v (ENNReal.ofReal (oseenFctExponentDim n q)) volume ≤
            C * lpNorm (fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0)
              (ENNReal.ofReal q) volume) := by
  intro n _ q r lam _ hq hr hlam v Dv D2v hhess hD2v hDv0 hv
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq.le
  set f : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ (∑ k : Fin n, D2v x (k, k)) + (lam : ℂ) * Dv x 0
  have hf_mem : MemLp f (ENNReal.ofReal q) volume :=
    (memLp_finsetSum Finset.univ fun k _ ↦ memLp_piLp_coord hD2v (k, k)).add
      (hDv0.const_mul (lam : ℂ))
  obtain ⟨fseq, εseq, hε, hsupp, hfseq_tend⟩ := exists_lowFreq_schwartz_approx hq hf_mem
  have hg_ex (m : ℕ) : ∃ g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) g = fseq m := by
    obtain ⟨g, -, hg⟩ := exists_preimage_oseenEllipticOp_of_fourier_eq_zero
      (cΔ := 1) (c0 := 0) (c1 := lam) one_ne_zero (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
      (hε m) (hsupp m)
    exact ⟨g, hg⟩
  choose gseq hgseq using hg_ex
  have hop_eq (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      (fun x ↦ (∑ k : Fin n,
          complexMultiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) g x) +
        (lam : ℂ) * complexMultiIndexPartialDeriv (unitMultiIndex 0) g x) =
      (oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) g :
        EuclideanSpace ℝ (Fin n) → ℂ) := by
    ext x
    rw [sum_complexMultiIndexPartialDeriv_eq_laplacian,
      complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp]
    simp [oseenEllipticOp]
  have hop_sub (m k : ℕ) :
      (oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
        (gseq m - gseq k) : EuclideanSpace ℝ (Fin n) → ℂ) = ⇑(fseq m) - ⇑(fseq k) := by
    have h1 : oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
        (gseq m - gseq k) = fseq m - fseq k := by
      rw [← hgseq m, ← hgseq k]; ext x
      simp only [oseenEllipticOp, laplacian_sub_schwartz, lineDerivOp_sub_schwartz, add_apply,
        sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [h1]; rfl
  have hfseq_neg_tend :
      Tendsto (fun m ↦ eLpNorm (⇑(fseq m) - f) (ENNReal.ofReal q) volume) atTop (𝓝 0) :=
    hfseq_tend.congr fun m ↦ by
      rw [show (⇑(fseq m) - f : EuclideanSpace ℝ (Fin n) → ℂ) = -(f - ⇑(fseq m)) from
        funext fun _ ↦ by simp, eLpNorm_neg]
  have hfseq_lpNorm_tend :
      Tendsto (fun m ↦ lpNorm (f - ⇑(fseq m)) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hfseq_tend
    simpa [lpNorm, Function.comp_def] using hc
  have hfseq_norm_tend :
      Tendsto (fun m ↦ lpNorm (fseq m : EuclideanSpace ℝ (Fin n) → ℂ)
          (ENNReal.ofReal q) volume)
        atTop (𝓝 (lpNorm f (ENNReal.ofReal q) volume)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hfseq_lpNorm_tend (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    have h1 : lpNorm (fseq m : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q) volume ≤
        lpNorm f (ENNReal.ofReal q) volume +
          lpNorm (f - ⇑(fseq m)) (ENNReal.ofReal q) volume := by
      have hrew : (fseq m : EuclideanSpace ℝ (Fin n) → ℂ) = f + -(f - ⇑(fseq m)) :=
        funext fun _ ↦ by simp
      conv_lhs => rw [hrew]
      exact (lpNorm_add_le (g := -(f - ⇑(fseq m))) hf_mem hq1).trans_eq (by rw [lpNorm_neg])
    have h2 : lpNorm f (ENNReal.ofReal q) volume ≤
        lpNorm (fseq m : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q) volume +
          lpNorm (f - ⇑(fseq m)) (ENNReal.ofReal q) volume := by
      have hrew : f = (fseq m : EuclideanSpace ℝ (Fin n) → ℂ) + (f - ⇑(fseq m)) :=
        funext fun _ ↦ by simp
      conv_lhs => rw [hrew]
      exact lpNorm_add_le (g := f - ⇑(fseq m)) ((fseq m).memLp _ volume) hq1
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hfseq_cauchy : ∀ δ > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      lpNorm (⇑(fseq m) - ⇑(fseq k)) (ENNReal.ofReal q) volume < δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfseq_lpNorm_tend) (δ / 2) (half_pos hδ)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hrew : (⇑(fseq m) - ⇑(fseq k) : EuclideanSpace ℝ (Fin n) → ℂ) =
        -(f - ⇑(fseq m)) + (f - ⇑(fseq k)) := funext fun _ ↦ by simp
    have hm' : lpNorm (f - ⇑(fseq m)) (ENNReal.ofReal q) volume < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg lpNorm_nonneg] using hN m hm
    have hk' : lpNorm (f - ⇑(fseq k)) (ENNReal.ofReal q) volume < δ / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg lpNorm_nonneg] using hN k hk
    rw [hrew]
    calc lpNorm (-(f - ⇑(fseq m)) + (f - ⇑(fseq k))) (ENNReal.ofReal q) volume
        ≤ lpNorm (-(f - ⇑(fseq m))) (ENNReal.ofReal q) volume +
            lpNorm (f - ⇑(fseq k)) (ENNReal.ofReal q) volume :=
          lpNorm_add_le (g := f - ⇑(fseq k)) (hf_mem.sub ((fseq m).memLp _ volume)).neg hq1
      _ = lpNorm (f - ⇑(fseq m)) (ENNReal.ofReal q) volume +
            lpNorm (f - ⇑(fseq k)) (ENNReal.ofReal q) volume := by rw [lpNorm_neg]
      _ < δ / 2 + δ / 2 := add_lt_add hm' hk'
      _ = δ := add_halves δ
  constructor
  · -- Branch 1: Gradient estimate in `L^{s₁}`.
    intro C hC hqn hbound
    set s₁ : ℝ := oseenGradExponentDim n q
    have hs₁_gt : 1 < s₁ := hq.trans (oseenGradExponentDim_gt n hq0 hqn)
    have hs₁_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s₁ := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs₁_gt.le
    set a : ℝ := lam ^ (1 / ((n : ℝ) + 1))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hlam _
    let gradSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n) := fun m x ↦
      WithLp.toLp 2 fun j : Fin n ↦ ∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m) x
    have hgradSeq_mem (m : ℕ) : MemLp (gradSeq m) (ENNReal.ofReal s₁) volume := by
      have hsm : AEStronglyMeasurable (gradSeq m) volume :=
        ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp
          (continuous_pi fun j ↦
            (∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m)).continuous)).aestronglyMeasurable
      have hsum : MemLp (fun x ↦ ∑ j : Fin n,
          ‖∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m) x‖) (ENNReal.ofReal s₁) volume :=
        memLp_finsetSum Finset.univ fun j _ ↦
          ((∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m)).memLp _ volume).norm
      refine hsum.mono' hsm (Eventually.of_forall fun x ↦ ?_)
      have hvec : gradSeq m x = ∑ j : Fin n,
          ∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m) x •
            EuclideanSpace.single j (1 : ℂ) := by
        ext k; simp [gradSeq, EuclideanSpace.single, Pi.single_apply]
      rw [hvec]
      refine (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
    have hgrad_bound (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        a * lpNorm (fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
            ∂_{EuclideanSpace.single j (1 : ℝ)} g x) (ENNReal.ofReal s₁) volume ≤
        C * lpNorm (oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) g :
          EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q) volume := by
      have h1 := hbound g; rw [hop_eq g] at h1
      simpa only [complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp] using h1
    have hcauchy := cauchy_of_linear_lp_bound ha_pos hC (fun m k ↦ by
      have hb := hgrad_bound (gseq m - gseq k)
      have hdiff : gradSeq m - gradSeq k = fun x ↦ WithLp.toLp 2 fun j : Fin n ↦
          ∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m - gseq k) x := by
        ext x j; simp [gradSeq, lineDerivOp_sub_schwartz]
      rwa [← hdiff, hop_sub m k] at hb) hfseq_cauchy
    obtain ⟨W, hW_mem, hW_tend, hW_norm_tend⟩ :=
      @exists_memLp_limit_of_cauchy n (EuclideanSpace ℂ (Fin n)) _ _ (ENNReal.ofReal s₁)
        ⟨hs₁_ge⟩ gradSeq hgradSeq_mem hcauchy
    have hW_bound : a * lpNorm W (ENNReal.ofReal s₁) volume ≤
        C * lpNorm f (ENNReal.ofReal q) volume :=
      le_of_tendsto_of_tendsto (hW_norm_tend.const_mul a) (hfseq_norm_tend.const_mul C)
        (Eventually.of_forall fun m ↦ by simpa only [hgseq m] using hgrad_bound (gseq m))
    have hW_eq_Dv : W =ᵐ[volume] Dv := by
      have hW_eLp := tendsto_eLpNorm_of_tendsto_lpNorm hgradSeq_mem hW_mem hW_tend
      have hcoord_eq (j : Fin n) : (fun x ↦ W x j) =ᵐ[volume] fun x ↦ Dv x j := by
        have hWj_mem : MemLp (fun x ↦ W x j) (ENNReal.ofReal s₁) volume :=
          memLp_piLp_coord hW_mem j
        have hcoord_tend : Tendsto (fun m ↦ eLpNorm
            ((fun x ↦ gradSeq m x j) - (fun x ↦ W x j)) (ENNReal.ofReal s₁) volume)
            atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_eLp
            (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono
              ((memLp_piLp_coord (hgradSeq_mem m) j).sub hWj_mem).aestronglyMeasurable
              fun x ↦ by simpa [Pi.sub_apply] using PiLp.norm_apply_le (gradSeq m x - W x) j
        have hpair_low {ε : ℝ} (hε' : 0 < ε) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
            (hφ : ∀ ξ, ‖ξ‖ ≤ ε → 𝓕 φ ξ = 0) :
            ∫ x, W x j * φ x = -∫ x, v x * ∂_{EuclideanSpace.single j (1 : ℝ)} φ x := by
          obtain ⟨ψ, -, hψ⟩ := exists_preimage_oseenEllipticOp_of_fourier_eq_zero
            (cΔ := 1) (c0 := 0) (c1 := -lam) one_ne_zero
            (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) hε' hφ
          have hψ_op (x : EuclideanSpace ℝ (Fin n)) :
              Δ ψ x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} ψ x =
                φ x := by
            have hx := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ g x) hψ
            simpa [oseenEllipticOp, sub_eq_add_neg] using hx
          have hcomm_op (x : EuclideanSpace ℝ (Fin n)) :
              Δ (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) x -
                (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)}
                  (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) x =
              ∂_{EuclideanSpace.single j (1 : ℝ)} φ x := by
            have hlap_comm : Δ (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) =
                ∂_{EuclideanSpace.single j (1 : ℝ)} (Δ ψ) := by
              rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
                SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin n) ℝ),
                LineDeriv.lineDerivOp_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [SchwartzMap.lineDerivOp_comm ψ (EuclideanSpace.basisFun (Fin n) ℝ k)
                  (EuclideanSpace.single j (1 : ℝ)),
                SchwartzMap.lineDerivOp_comm _ (EuclideanSpace.basisFun (Fin n) ℝ k)
                  (EuclideanSpace.single j (1 : ℝ))]
            have hlin : ∂_{EuclideanSpace.single j (1 : ℝ)}
                (Δ ψ - (lam : ℂ) • ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} ψ) =
                ∂_{EuclideanSpace.single j (1 : ℝ)} φ := by
              congr 1; ext y; simpa [sub_eq_add_neg] using hψ_op y
            rw [lineDerivOp_sub_schwartz, LineDeriv.lineDerivOp_smul, ← hlap_comm,
              SchwartzMap.lineDerivOp_comm ψ (EuclideanSpace.single j (1 : ℝ))
                (EuclideanSpace.single (0 : Fin n) (1 : ℝ))] at hlin
            have hx := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ g x) hlin
            simpa [sub_apply, smul_apply, smul_eq_mul] using hx
          have hseq_eq (m : ℕ) :
              ∫ x, gradSeq m x j * φ x =
                -∫ x, fseq m x * ∂_{EuclideanSpace.single j (1 : ℝ)} ψ x := by
            have h1 := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume)
              (gseq m) φ (EuclideanSpace.single j (1 : ℝ))
            have h2 : ∫ x, gseq m x * ∂_{EuclideanSpace.single j (1 : ℝ)} φ x =
                ∫ x, fseq m x * ∂_{EuclideanSpace.single j (1 : ℝ)} ψ x := by
              have hibp := schwartz_ibp_oseen lam (gseq m)
                (∂_{EuclideanSpace.single j (1 : ℝ)} ψ)
              rw [hgseq m] at hibp; rw [← hibp]; congr 1; ext x; rw [hcomm_op x]
            calc ∫ x, gradSeq m x j * φ x
                = ∫ x, ∂_{EuclideanSpace.single j (1 : ℝ)} (gseq m) x * φ x := rfl
              _ = -∫ x, gseq m x * ∂_{EuclideanSpace.single j (1 : ℝ)} φ x := by
                  rw [h1]; simp
              _ = -∫ x, fseq m x * ∂_{EuclideanSpace.single j (1 : ℝ)} ψ x := by rw [h2]
          have hlhs_tend := tendsto_integral_mul_schwartz_of_eLpNorm hs₁_gt
            (fun m ↦ memLp_piLp_coord (hgradSeq_mem m) j) hWj_mem hcoord_tend φ
          have hrhs_tend := (tendsto_integral_mul_schwartz_of_eLpNorm hq
            (fun m ↦ (fseq m).memLp _ volume) hf_mem hfseq_neg_tend
            (∂_{EuclideanSpace.single j (1 : ℝ)} ψ)).neg
          have hlim := tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun m ↦ (hseq_eq m).symm)
          rw [hlim, ← weak_oseen_schwartz_pairing hq hr hhess hD2v hDv0 hv
            (∂_{EuclideanSpace.single j (1 : ℝ)} ψ)]
          congr 2; ext x; rw [hcomm_op x]
        have hpair_all (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
            ∫ x, W x j * χ x = -∫ x, v x * ∂_{EuclideanSpace.single j (1 : ℝ)} χ x := by
          refine tendsto_nhds_unique (tendsto_integral_mul_lowFreqRemoved hs₁_gt.le hWj_mem χ)
            (((tendsto_integral_mul_lowFreqRemoved hr hv
              (∂_{EuclideanSpace.single j (1 : ℝ)} χ)).neg).congr fun m ↦ ?_)
          rw [← lineDerivOp_lowFreqRemoved]
          exact (hpair_low (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) _
            (fun ξ hξ ↦ fourier_lowFreqRemoved_eq_zero _ χ hξ)).symm
        have hloc_Dvj : LocallyIntegrable (fun x ↦ Dv x j) volume := by
          have hre_loc : LocallyIntegrable (fun x ↦ ((Dv x j).re : ℂ)) volume :=
            (locallyIntegrableOn_univ.mp (hhess.1 j).1.2.1).mono
              (Complex.continuous_ofReal.comp_aestronglyMeasurable
                (locallyIntegrableOn_univ.mp (hhess.1 j).1.2.1).aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ by simp)
          have him_loc : LocallyIntegrable (fun x ↦ ((Dv x j).im : ℂ)) volume :=
            (locallyIntegrableOn_univ.mp (hhess.1 j).2.2.1).mono
              (Complex.continuous_ofReal.comp_aestronglyMeasurable
                (locallyIntegrableOn_univ.mp (hhess.1 j).2.2.1).aestronglyMeasurable)
              (Eventually.of_forall fun x ↦ by simp)
          have hdecomp : (fun x ↦ Dv x j) =
              fun x ↦ ((Dv x j).re : ℂ) + Complex.I • ((Dv x j).im : ℂ) := by
            ext x; apply Complex.ext <;> simp
          rw [hdecomp]; exact hre_loc.add (him_loc.smul Complex.I)
        have hae_sub : (fun x ↦ W x j - Dv x j) =ᵐ[volume] 0 := by
          refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
            ((hWj_mem.locallyIntegrable hs₁_ge).sub hloc_Dvj) fun φ hcd hcs ↦ ?_
          let φc : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
            (hcs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hcd)
          have hφ : IsSmoothCompactSupportedEucOn univ φ := ⟨hcs, hcd, subset_univ _⟩
          have hdφ_eq (x : EuclideanSpace ℝ (Fin n)) :
              ∂_{EuclideanSpace.single j (1 : ℝ)} φc x =
              (multiIndexPartialDerivEuc (unitMultiIndex j) φ x : ℂ) := by
            have hre_eq : (fun y ↦ (φc y).re) = φ :=
              funext fun y ↦ by change ((φ y : ℂ)).re = φ y; exact Complex.ofReal_re _
            have him_eq : (fun y ↦ (φc y).im) = 0 :=
              funext fun y ↦ by change ((φ y : ℂ)).im = 0; exact Complex.ofReal_im _
            rw [← complexMultiIndexPartialDeriv_unitMultiIndex_eq_lineDerivOp j φc x]
            apply Complex.ext
            · simp [complexMultiIndexPartialDeriv_re, hre_eq]
            · simp [complexMultiIndexPartialDeriv_im, him_eq,
                multiIndexPartialDerivEuc_unitMultiIndex, partialDerivEuc]
          have hDv_int : -∫ x, v x * ∂_{EuclideanSpace.single j (1 : ℝ)} φc x =
              ∫ x, Dv x j * (φ x : ℂ) := by
            simp_rw [hdφ_eq]
            have h1 := complex_weakDeriv_integral_eq (hhess.1 j).1 (hhess.1 j).2 hφ
            rw [h1, multiIndexAbs_unitMultiIndex]; ring
          have hiW : Integrable (fun x ↦ W x j * (φ x : ℂ)) volume := by
            simpa only [smul_eq_mul, Function.comp_def] using
              (hWj_mem.locallyIntegrable hs₁_ge).integrable_smul_right_of_hasCompactSupport
                (Complex.continuous_ofReal.comp hcd.continuous) (hcs.comp_left Complex.ofReal_zero)
          have hiDv : Integrable (fun x ↦ Dv x j * (φ x : ℂ)) volume := by
            simpa only [smul_eq_mul, Function.comp_def] using
              hloc_Dvj.integrable_smul_right_of_hasCompactSupport
                (Complex.continuous_ofReal.comp hcd.continuous) (hcs.comp_left Complex.ofReal_zero)
          rw [show (fun x ↦ φ x • (W x j - Dv x j)) =
              fun x ↦ W x j * (φ x : ℂ) - Dv x j * (φ x : ℂ) from
              funext fun _ ↦ by simp [Complex.real_smul]; ring, integral_sub hiW hiDv]
          have hp : ∫ x, W x j * (φ x : ℂ) =
              -∫ x, v x * ∂_{EuclideanSpace.single j (1 : ℝ)} φc x := hpair_all φc
          rw [hp, hDv_int, sub_self]
        exact hae_sub.mono fun x hx ↦ sub_eq_zero.mp hx
      exact (ae_all_iff.mpr hcoord_eq).mono fun x hx ↦ by ext j; exact hx j
    refine ⟨hW_mem.ae_eq hW_eq_Dv, ?_⟩
    have hnorm_eq : lpNorm W (ENNReal.ofReal s₁) volume =
        lpNorm Dv (ENNReal.ofReal s₁) volume :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hW_eq_Dv)
    rwa [← hnorm_eq]
  · -- Branch 2: Function estimate in `L^{s₂}`.
    intro C hC hqn hbound
    set s₂ : ℝ := oseenFctExponentDim n q
    have hs₂_gt : 1 < s₂ := hq.trans (oseenFctExponentDim_gt n hq0 hqn)
    have hs₂_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s₂ := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs₂_gt.le
    set a : ℝ := lam ^ (2 / ((n : ℝ) + 1))
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hlam _
    have hfct_bound (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        a * lpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal s₂) volume ≤
        C * lpNorm (oseenEllipticOp 1 0 lam (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) g :
          EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q) volume := by
      have h1 := hbound g; rwa [hop_eq g] at h1
    have hcauchy := cauchy_of_linear_lp_bound ha_pos hC (fun m k ↦ by
      have hb := hfct_bound (gseq m - gseq k)
      rwa [hop_sub m k] at hb) hfseq_cauchy
    obtain ⟨w, hw_mem, hw_tend, hw_norm_tend⟩ :=
      @exists_memLp_limit_of_cauchy n ℂ _ _ (ENNReal.ofReal s₂)
        ⟨hs₂_ge⟩ (fun m ↦ (gseq m : EuclideanSpace ℝ (Fin n) → ℂ))
        (fun m ↦ (gseq m).memLp _ volume) hcauchy
    have hw_bound : a * lpNorm w (ENNReal.ofReal s₂) volume ≤
        C * lpNorm f (ENNReal.ofReal q) volume :=
      le_of_tendsto_of_tendsto (hw_norm_tend.const_mul a) (hfseq_norm_tend.const_mul C)
        (Eventually.of_forall fun m ↦ by simpa only [hgseq m] using hfct_bound (gseq m))
    have hw_eq_v : w =ᵐ[volume] v := by
      have hw_eLp := tendsto_eLpNorm_of_tendsto_lpNorm
        (fun m ↦ (gseq m).memLp _ volume) hw_mem hw_tend
      have hpair_low {ε : ℝ} (hε' : 0 < ε) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
          (hφ : ∀ ξ, ‖ξ‖ ≤ ε → 𝓕 φ ξ = 0) :
          ∫ x, w x * φ x = ∫ x, v x * φ x := by
        obtain ⟨ψ, -, hψ⟩ := exists_preimage_oseenEllipticOp_of_fourier_eq_zero
          (cΔ := 1) (c0 := 0) (c1 := -lam) one_ne_zero
          (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) hε' hφ
        have hψ_op (x : EuclideanSpace ℝ (Fin n)) :
            Δ ψ x - (lam : ℂ) * ∂_{EuclideanSpace.single (0 : Fin n) (1 : ℝ)} ψ x =
              φ x := by
          have hx := congrArg (fun g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ g x) hψ
          simpa [oseenEllipticOp, sub_eq_add_neg] using hx
        have hseq_eq (m : ℕ) : ∫ x, gseq m x * φ x = ∫ x, fseq m x * ψ x := by
          have hibp := schwartz_ibp_oseen lam (gseq m) ψ
          rw [hgseq m] at hibp; rw [← hibp]; congr 1; ext x; rw [hψ_op x]
        have hlhs_tend := tendsto_integral_mul_schwartz_of_eLpNorm hs₂_gt
          (fun m ↦ (gseq m).memLp _ volume) hw_mem hw_eLp φ
        have hrhs_tend := tendsto_integral_mul_schwartz_of_eLpNorm hq
          (fun m ↦ (fseq m).memLp _ volume) hf_mem hfseq_neg_tend ψ
        have hlim := tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun m ↦ (hseq_eq m).symm)
        rw [hlim, ← weak_oseen_schwartz_pairing hq hr hhess hD2v hDv0 hv ψ]
        congr 1; ext x; rw [hψ_op x]
      have hsub_zero : (fun x ↦ w x + (-v) x) =ᵐ[volume] 0 :=
        ae_eq_zero_of_forall_lowFreq_vanish hs₂_gt.le hr hw_mem hv.neg fun ε hε' φ hφ ↦ by
          have hiw := integrable_mul_of_memLp_conj hs₂_gt.le hw_mem (φ.memLp _ volume)
          have hiv := integrable_mul_of_memLp_conj hr hv (φ.memLp _ volume)
          rw [show (fun x ↦ (w x + (-v) x) * φ x) = fun x ↦ w x * φ x - v x * φ x from
              funext fun _ ↦ by simp; ring,
            integral_sub hiw hiv, hpair_low hε' φ hφ, sub_self]
      exact hsub_zero.mono fun x hx ↦ eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hx)
    refine ⟨hw_mem.ae_eq hw_eq_v, ?_⟩
    have hnorm_eq : lpNorm w (ENNReal.ofReal s₂) volume =
        lpNorm v (ENNReal.ofReal s₂) volume :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hw_eq_v)
    rwa [← hnorm_eq]

end EuclideanOseenDensity

end TauCeti.PDE
