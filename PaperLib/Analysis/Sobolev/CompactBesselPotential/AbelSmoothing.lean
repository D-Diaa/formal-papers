module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# 1D Sobolev Embeddings into Fractional Bessel-Potential Spaces and Abel Smoothing

Develops one-dimensional Bessel-potential regularity estimates complementing
`PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm` and
`PaperLib.Analysis.Sobolev.CompactBesselPotential.CompactEmbedding`:

1. **First-order Sobolev to fractional Bessel-potential embedding (`W^{1, p}(ℝ) ↪ H^{s, p}(ℝ)`
   for `s ≤ 1`, `1 < p < ∞`)**: using the Fourier identity
   `(1 + ξ²)^{s/2} = (1 + ξ²)^{s/2 - 1} + (-i / (2π)) ξ (1 + ξ²)^{s/2 - 1} · (2π i ξ)` and the
   1D Mihlin–Hörmander multiplier theorem, proves quantitative bounds
   `besselPotentialNorm p s u ≤ C * (eLpNorm u p volume + eLpNorm u' p volume)` for weakly
   differentiable (`HasWeakLineDerivOn`) and classically differentiable (`HasDerivAt`) complex and
   real-valued functions.
2. **Localized 1D Abel fractional-integral smoothing (`H^{1/2, p}(ℝ)`)**: for `1 < p < ∞`,
   `φ ∈ C_c^1(ℝ)`, and `g ∈ L^p(ℝ)` supported almost everywhere on `[c, d]`, proves
   `‖r ↦ φ r * ∫_{s < r} g(s) / √(r - s) ds‖_{H^{1/2, p}(ℝ)} ≤ C ‖g‖_{L^p(ℝ)}`. The proof rewrites
   the integral via the exponentially damped Abel kernel `k(t) = 1_{t > 0} e^{-2π t} / √t`,
   identifies `(1 + ξ²)^{1/4} 𝓕 k(ξ) = 2^{-1/2} exp(-i/2 · arctan ξ)` as a 1D Mihlin–Hörmander
   multiplier, and bounds the smooth commutator in `W^{1, p}(ℝ) ↪ H^{1/2, p}(ℝ)`.
3. **Nontriviality example**: exhibits a concrete smooth compactly supported cutoff `φ` and
   `g = 1_{[0, 1]}` whose localized Abel integral has strictly positive finite `H^{1/2, p}(ℝ)`
   norm.

## Main declarations

* `TemperedDistribution.exists_besselPotentialNorm_le_of_weakDeriv`
* `TemperedDistribution.exists_besselPotentialNorm_le_of_hasDerivAt`
* `TemperedDistribution.exists_besselPotentialNorm_ofReal_le_of_hasDerivAt`
* `TemperedDistribution.exists_besselPotentialNorm_half_mul_abelConv_le`
* `TemperedDistribution.exists_pos_lt_top_besselPotentialNorm_half_mul_abelConv`
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution ENNReal LineDeriv NNReal Real SchwartzMap
  Topology

namespace TemperedDistribution

/-! ### 1. Quantitative 1D embedding `W^{1, p}(ℝ) ↪ H^{s, p}(ℝ)` for `s ≤ 1`, `1 < p < ∞` -/

section OneDimSobolevToBessel

private lemma hasLineDerivAt_one_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → F} {u' : F} {x : ℝ} (h : HasDerivAt u u' x) :
    HasLineDerivAt ℝ u u' x (1 : ℝ) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (1 : ℝ)) 1 0 := by
    simpa [smul_eq_mul] using (hasDerivAt_id (0 : ℝ)).const_add x
  have h0 : HasDerivAt u u' (x + (0 : ℝ) • (1 : ℝ)) := by simpa using h
  simpa [HasLineDerivAt, Function.comp_def] using h0.scomp (0 : ℝ) h1

private lemma eLpNorm_ofReal_eq {p : ℝ≥0∞} {u : ℝ → ℝ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun x ↦ (u x : ℂ)) p volume = eLpNorm u p volume :=
  eLpNorm_congr_norm_ae (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hu) hu
    (.of_forall fun _ ↦ by simp)

private lemma lp_pairing_ae_eq {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (v : Lp ℂ p (volume : Measure ℝ)) {f : ℝ → ℂ} (hvf : v =ᵐ[volume] f) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x ↦ φ x • f x) volume ∧ (v : 𝓢'(ℝ, ℂ)) φ = ∫ x, φ x • f x := by
  have : (1 - p⁻¹)⁻¹.HolderConjugate p := (ENNReal.HolderConjugate.inv_one_sub_inv' hp.out).symm
  have hφv : Integrable (fun x ↦ φ x • v x) volume :=
    memLp_one_iff_integrable.1 ((φ.memLp (1 - p⁻¹)⁻¹ (μ := volume)).smul (Lp.memLp v))
  have hae : (fun x ↦ φ x • v x) =ᵐ[volume] fun x ↦ φ x • f x := hvf.mono fun _ h ↦ by simp [h]
  exact ⟨hφv.congr hae, (Lp.toTemperedDistribution_apply v φ).trans (integral_congr_ae hae)⟩

private lemma hasTemperateGrowth_rpow_one_add_sq (r : ℝ) :
    (fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ r : ℝ) : ℂ)).HasTemperateGrowth := by
  have h1 : (fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ r).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ r
  have h2 : (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ r : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp h1
  convert h2 using 1; ext ξ; simp [Real.norm_eq_abs, sq_abs]

private lemma bessel_symbol_zero_mihlin {s : ℝ} (hs : s ≤ 1) :
    let m₀ : ℝ → ℂ := fun ξ ↦ (((1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ)
    m₀.HasTemperateGrowth ∧
      ∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₀ ξ‖ ≤ (2 - s) / ‖ξ‖ ^ k := by
  intro m₀
  refine ⟨hasTemperateGrowth_rpow_one_add_sq (s / 2 - 1), fun k hk ξ hξ ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hr_nonpos : s / 2 - 1 ≤ 0 := by linarith
  have hpow_le : (1 + ξ ^ 2) ^ (s / 2 - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ξ]) hr_nonpos
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · simp only [iteratedDeriv_zero, pow_zero, div_one, m₀, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    linarith
  · have hd_real : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (s / 2 - 1))
        ((2 * (s / 2 - 1)) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ) ξ :=
      (((by simpa using (hasDerivAt_pow 2 ξ).const_add 1 :
        HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ).rpow_const (Or.inl hpos.ne')).congr_deriv
          (by ring_nf))
    have hd : HasDerivAt m₀
        (Complex.ofRealCLM ((2 * (s / 2 - 1)) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)) ξ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ hd_real
    rw [iteratedDeriv_one, hd.deriv, pow_one, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, show |2 * (s / 2 - 1)| = 2 - s by
        rw [show 2 * (s / 2 - 1) = -(2 - s) by ring, abs_neg, abs_of_pos (by linarith)],
      abs_of_pos (Real.rpow_pos_of_pos hpos _), le_div_iff₀ (abs_pos.mpr hξ)]
    have hsq : |ξ| * |ξ| ≤ 1 + ξ ^ 2 := by rw [← sq, sq_abs]; linarith
    have hexp : (1 + ξ ^ 2) ^ (s / 2 - 2) * (1 + ξ ^ 2) = (1 + ξ ^ 2) ^ (s / 2 - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 + ξ ^ 2)]
      rw [← Real.rpow_add hpos]; congr 1; ring
    calc (2 - s) * (1 + ξ ^ 2) ^ (s / 2 - 2) * |ξ| * |ξ|
        = (2 - s) * ((1 + ξ ^ 2) ^ (s / 2 - 2) * (|ξ| * |ξ|)) := by ring
      _ ≤ (2 - s) * ((1 + ξ ^ 2) ^ (s / 2 - 2) * (1 + ξ ^ 2)) := by gcongr; linarith
      _ = (2 - s) * (1 + ξ ^ 2) ^ (s / 2 - 1) := by rw [hexp]
      _ ≤ (2 - s) * 1 := mul_le_mul_of_nonneg_left hpow_le (by linarith)
      _ = 2 - s := mul_one _

private lemma bessel_symbol_one_mihlin {s : ℝ} (hs : s ≤ 1) :
    let m₁ : ℝ → ℂ := fun ξ ↦
      (-(Complex.I / (2 * π))) * ((ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ)
    m₁.HasTemperateGrowth ∧
      ∀ k ≤ 1, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₁ ξ‖ ≤ (3 - s) / ‖ξ‖ ^ k := by
  intro m₁
  have htg : m₁.HasTemperateGrowth := by
    have h1 : (fun ξ : ℝ ↦ (ξ : ℂ) * (((1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ)).HasTemperateGrowth :=
      (Complex.ofRealCLM.hasTemperateGrowth.comp Function.HasTemperateGrowth.id).mul
        (hasTemperateGrowth_rpow_one_add_sq (s / 2 - 1))
    convert (Function.HasTemperateGrowth.const (-(Complex.I / (2 * π)))).mul h1 using 1
    ext ξ; simp [m₁]
  have hconst_le : ‖(-(Complex.I / (2 * π) : ℂ))‖ ≤ 1 := by
    rw [norm_neg, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  refine ⟨htg, fun k hk ξ hξ ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hxi_le : |ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1) ≤ 1 := by
    have hsqrt : |ξ| ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    calc |ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1)
        ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) * (1 + ξ ^ 2) ^ (s / 2 - 1) := by gcongr
      _ = (1 + ξ ^ 2) ^ ((s - 1) / 2) := by rw [← Real.rpow_add hpos]; congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ξ]) (by linarith)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · simp only [iteratedDeriv_zero, pow_zero, div_one, m₁, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc ‖-(Complex.I / (2 * ↑π))‖ * (|ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1))
        ≤ 1 * 1 := mul_le_mul hconst_le hxi_le (by positivity) zero_le_one
      _ ≤ 3 - s := by linarith
  · have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (s / 2 - 1))
        ((2 * (s / 2 - 1)) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ) ξ :=
      (((by simpa using (hasDerivAt_pow 2 ξ).const_add 1 :
        HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ).rpow_const (Or.inl hpos.ne')).congr_deriv
          (by ring_nf))
    have hd : HasDerivAt m₁
        (-(Complex.I / (2 * π)) * Complex.ofRealCLM
          (1 * (1 + ξ ^ 2) ^ (s / 2 - 1) +
            ξ * ((2 * (s / 2 - 1)) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ))) ξ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ
        ((hasDerivAt_id ξ).mul hd_pow)).const_mul (-(Complex.I / (2 * π)))
    rw [iteratedDeriv_one, hd.deriv, pow_one, norm_mul, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr hξ)]
    have hexp : (1 + ξ ^ 2) ^ (s / 2 - 2) * (1 + ξ ^ 2) = (1 + ξ ^ 2) ^ (s / 2 - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one (1 + ξ ^ 2)]
      rw [← Real.rpow_add hpos]; congr 1; ring
    have hterm2 : |ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)| * |ξ| ≤ 2 - s := by
      rw [show ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ) =
          (2 * (s / 2 - 1)) * ((1 + ξ ^ 2) ^ (s / 2 - 2) * ξ ^ 2) by ring,
        abs_mul, show |2 * (s / 2 - 1)| = 2 - s by
          rw [show 2 * (s / 2 - 1) = -(2 - s) by ring, abs_neg, abs_of_pos (by linarith)],
        abs_of_nonneg (by positivity)]
      calc (2 - s) * ((1 + ξ ^ 2) ^ (s / 2 - 2) * ξ ^ 2) * |ξ|
          ≤ (2 - s) * ((1 + ξ ^ 2) ^ (s / 2 - 2) * (1 + ξ ^ 2)) * |ξ| := by
            gcongr
            · linarith
            · linarith
        _ = (2 - s) * (|ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1)) := by rw [hexp]; ring
        _ ≤ (2 - s) * 1 := mul_le_mul_of_nonneg_left hxi_le (by linarith)
        _ = 2 - s := mul_one _
    have htri : |1 * (1 + ξ ^ 2) ^ (s / 2 - 1) +
          ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)| * |ξ| ≤ 3 - s := by
      calc |1 * (1 + ξ ^ 2) ^ (s / 2 - 1) +
              ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)| * |ξ|
          ≤ (|1 * (1 + ξ ^ 2) ^ (s / 2 - 1)| +
              |ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)|) * |ξ| := by
            gcongr; exact abs_add_le _ _
        _ = |ξ| * (1 + ξ ^ 2) ^ (s / 2 - 1) +
              |ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)| * |ξ| := by
            rw [one_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]; ring
        _ ≤ 1 + (2 - s) := add_le_add hxi_le hterm2
        _ = 3 - s := by ring
    calc ‖-(Complex.I / (2 * ↑π))‖ *
            |1 * (1 + ξ ^ 2) ^ (s / 2 - 1) +
              ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)| * |ξ|
        = ‖-(Complex.I / (2 * ↑π))‖ *
            (|1 * (1 + ξ ^ 2) ^ (s / 2 - 1) +
              ξ * (2 * (s / 2 - 1) * (1 + ξ ^ 2) ^ (s / 2 - 2) * ξ)| * |ξ|) := by ring
      _ ≤ 1 * (3 - s) := mul_le_mul hconst_le htri (by positivity) zero_le_one
      _ = 3 - s := one_mul _

/-- **Quantitative 1D Sobolev embedding `W^{1, p}(ℝ) ↪ H^{s, p}(ℝ)` (weak derivative form).**
For `1 < p < ∞` and `s ≤ 1`, there exists `C : ℝ≥0` (depending only on `p` and `s`) such that
every `u ∈ L^p(ℝ; ℂ)` with weak derivative `u' ∈ L^p(ℝ; ℂ)` satisfies
`besselPotentialNorm p s u ≤ C * (eLpNorm u p volume + eLpNorm u' p volume)`. -/
theorem exists_besselPotentialNorm_le_of_weakDeriv
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {s : ℝ} (hs : s ≤ 1) :
    ∃ C : ℝ≥0, ∀ (u u' : ℝ → ℂ), MemLp u p volume → MemLp u' p volume →
      TauCeti.HasWeakLineDerivOn volume ⊤ u u' (1 : ℝ) →
      besselPotentialNorm p s u ≤ C * (eLpNorm u p volume + eLpNorm u' p volume) := by
  have hp1 : 1 ≤ p := hp.le
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le (V := ℝ) (F := ℂ)
      (N := 1) (by norm_num) hp hp_top
  let A : ℝ≥0 := ⟨3 - s, by linarith⟩
  let m₀ : ℝ → ℂ := fun ξ ↦ (((1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ)
  let m₁ : ℝ → ℂ := fun ξ ↦ (-(Complex.I / (2 * π))) * ((ξ * (1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ)
  obtain ⟨hm₀_tg, hm₀_bd⟩ := bessel_symbol_zero_mihlin hs
  obtain ⟨hm₁_tg, hm₁_bd⟩ := bessel_symbol_one_mihlin hs
  refine ⟨C₀ * A, fun u u' hu hu' hweak ↦ ?_⟩
  let v : Lp ℂ p (volume : Measure ℝ) := hu.toLp u
  let v' : Lp ℂ p (volume : Measure ℝ) := hu'.toLp u'
  have hweak_v : TauCeti.HasWeakLineDerivOn volume ⊤ (v : ℝ → ℂ) (v' : ℝ → ℂ) (1 : ℝ) := by
    have hv_eq : (v : ℝ → ℂ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] u := by
      rw [Opens.coe_top, Measure.restrict_univ]; exact hu.coeFn_toLp
    have hv'_eq : (v' : ℝ → ℂ) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] u' := by
      rw [Opens.coe_top, Measure.restrict_univ]; exact hu'.coeFn_toLp
    exact (hweak.congr_ae hv_eq.symm).congr_ae_deriv hv'_eq.symm
  have hderiv : ∂_{(1 : ℝ)} (Lp.toTemperedDistribution v) = Lp.toTemperedDistribution v' :=
    hweak_v.lineDerivOp_toTemperedDistribution_eq
  have hJs : besselPotential ℝ ℂ s (v : 𝓢'(ℝ, ℂ)) =
      fourierMultiplierCLM ℂ m₀ (v : 𝓢'(ℝ, ℂ)) + fourierMultiplierCLM ℂ m₁ (v' : 𝓢'(ℝ, ℂ)) := by
    have hinner_tg : (fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have hprod_tg : ((fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)) * m₁).HasTemperateGrowth :=
      hinner_tg.mul hm₁_tg
    have hsmul_tg : (((2 * π * Complex.I) : ℂ) •
        ((fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)) * m₁)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const ((2 * π * Complex.I) : ℂ)).smul hprod_tg
    have hsmul : ((2 * π * Complex.I) : ℂ) •
        fourierMultiplierCLM ℂ ((fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)) * m₁) (v : 𝓢'(ℝ, ℂ)) =
        fourierMultiplierCLM ℂ (((2 * π * Complex.I) : ℂ) •
          ((fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)) * m₁)) (v : 𝓢'(ℝ, ℂ)) := by
      rw [fourierMultiplierCLM_smul hprod_tg]; rfl
    rw [← hderiv, lineDeriv_eq_fourierMultiplierCLM, map_smul,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hinner_tg hm₁_tg, hsmul,
      ← add_apply, ← fourierMultiplierCLM_add hm₀_tg hsmul_tg, besselPotential]
    congr 2; ext ξ
    have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
    have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, m₁,
      RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, sq_abs]
    have hexp : (((1 + ξ ^ 2) ^ (s / 2) : ℝ) : ℂ) =
        (((1 + ξ ^ 2) ^ (s / 2 - 1) : ℝ) : ℂ) * (1 + (ξ : ℂ) ^ 2) := by
      norm_cast
      conv_rhs => rhs; rw [← Real.rpow_one (1 + ξ ^ 2)]
      rw [← Real.rpow_add hpos]; congr 1; ring
    rw [hexp]; push_cast; field_simp [hpi]; ring_nf; simp [Complex.I_sq]
  obtain ⟨g₀, hg₀, hnorm₀⟩ := hC₀ hm₀_tg (A := A) (fun k hk ξ hξ ↦ (hm₀_bd k hk ξ hξ).trans
    (div_le_div_of_nonneg_right (by change (2 - s : ℝ) ≤ 3 - s; linarith) (by positivity))) v
  obtain ⟨g₁, hg₁, hnorm₁⟩ := hC₀ hm₁_tg (A := A) hm₁_bd v'
  have hJs_eq : besselPotential ℝ ℂ s (v : 𝓢'(ℝ, ℂ)) = ((g₀ + g₁ : Lp ℂ p volume) : 𝓢'(ℝ, ℂ)) := by
    rw [hJs, hg₀, hg₁, ← Lp.toTemperedDistribution_add]
  rw [besselPotentialNorm_eq_of_besselPotential_eq (u := (v : 𝓢'(ℝ, ℂ))) (g := g₀ + g₁)
    (hu.locallyIntegrable hp1) (lp_pairing_ae_eq v hu.coeFn_toLp) hJs_eq]
  have hle_real : ‖g₀ + g₁‖ ≤ ((C₀ * A : ℝ≥0) : ℝ) * (‖v‖ + ‖v'‖) := by
    calc ‖g₀ + g₁‖ ≤ ‖g₀‖ + ‖g₁‖ := norm_add_le g₀ g₁
      _ ≤ C₀ * A * ‖v‖ + C₀ * A * ‖v'‖ := add_le_add hnorm₀ hnorm₁
      _ = ((C₀ * A : ℝ≥0) : ℝ) * (‖v‖ + ‖v'‖) := by push_cast; ring
  have hnorm_sum : eLpNorm ((g₀ + g₁ : Lp ℂ p volume) : ℝ → ℂ) p volume =
      ENNReal.ofReal ‖g₀ + g₁‖ := by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hv_norm : eLpNorm u p volume = ENNReal.ofReal ‖v‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hu.coeFn_toLp]
  have hv'_norm : eLpNorm u' p volume = ENNReal.ofReal ‖v'‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hu'.coeFn_toLp]
  rw [hnorm_sum, hv_norm, hv'_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- **Quantitative 1D Sobolev embedding `W^{1, p}(ℝ) ↪ H^{s, p}(ℝ)` (classical derivative form).**
For `1 < p < ∞` and `s ≤ 1`, there exists `C : ℝ≥0` (depending only on `p` and `s`) such that
every differentiable `u : ℝ → ℂ` with `HasDerivAt u (u' x) x` everywhere and `u, u' ∈ L^p(ℝ; ℂ)`
satisfies `besselPotentialNorm p s u ≤ C * (eLpNorm u p volume + eLpNorm u' p volume)`. -/
theorem exists_besselPotentialNorm_le_of_hasDerivAt
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {s : ℝ} (hs : s ≤ 1) :
    ∃ C : ℝ≥0, ∀ (u u' : ℝ → ℂ), MemLp u p volume → MemLp u' p volume →
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      besselPotentialNorm p s u ≤ C * (eLpNorm u p volume + eLpNorm u' p volume) := by
  obtain ⟨C, hC⟩ := exists_besselPotentialNorm_le_of_weakDeriv hp hp_top hs
  exact ⟨C, fun u u' hu hu' hd ↦ hC u u' hu hu' <|
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu.locallyIntegrable hp.le).locallyIntegrableOn _)
      ((hu'.locallyIntegrable hp.le).locallyIntegrableOn _)
      fun x _ ↦ hasLineDerivAt_one_of_hasDerivAt (hd x)⟩

/-- **Quantitative 1D Sobolev embedding `W^{1, p}(ℝ; ℝ) ↪ H^{s, p}(ℝ)` (real-valued form).** -/
theorem exists_besselPotentialNorm_ofReal_le_of_hasDerivAt
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {s : ℝ} (hs : s ≤ 1) :
    ∃ C : ℝ≥0, ∀ (u u' : ℝ → ℝ), MemLp u p volume → MemLp u' p volume →
      (∀ x : ℝ, HasDerivAt u (u' x) x) →
      besselPotentialNorm p s (fun x ↦ (u x : ℂ)) ≤
        C * (eLpNorm u p volume + eLpNorm u' p volume) := by
  obtain ⟨C, hC⟩ := exists_besselPotentialNorm_le_of_hasDerivAt hp hp_top hs
  refine ⟨C, fun u u' hu hu' hd ↦ ?_⟩
  have h1 := hC (fun x ↦ (u x : ℂ)) (fun x ↦ (u' x : ℂ))
    (Complex.ofRealCLM.comp_memLp' hu) (Complex.ofRealCLM.comp_memLp' hu')
    (fun x ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd x))
  rwa [eLpNorm_ofReal_eq hu.aestronglyMeasurable,
    eLpNorm_ofReal_eq hu'.aestronglyMeasurable] at h1

end OneDimSobolevToBessel

/-! ### 2. Damped Abel kernel, its Fourier multiplier, and `H^{1/2, p}` main-term bound -/

section DampedAbelMultiplier

/-- Exponentially damped Abel kernel `k(t) = 1_{t > 0} e^{-2π t} / √t`. -/
private def dampedAbelKernel (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (-2 * π * t) / Real.sqrt t else 0

/-- Damped square-root kernel `ψ₀(t) = 1_{t > 0} √t e^{-2π t}` bounding the commutator. -/
private def dampedSqrtKernel (t : ℝ) : ℝ :=
  if 0 < t then Real.sqrt t * Real.exp (-2 * π * t) else 0

private lemma measurable_dampedAbelKernel : Measurable dampedAbelKernel :=
  Measurable.ite measurableSet_Ioi
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).div
      Real.continuous_sqrt.measurable)
    measurable_const

private lemma measurable_dampedSqrtKernel : Measurable dampedSqrtKernel :=
  Measurable.ite measurableSet_Ioi
    (Real.continuous_sqrt.measurable.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
    measurable_const

private lemma integrable_dampedAbelKernel : Integrable dampedAbelKernel volume := by
  have hgam : Integrable ((Ioi (0 : ℝ)).indicator fun u ↦ Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1))
      volume :=
    (Real.GammaIntegral_convergent (by norm_num)).integrable_indicator measurableSet_Ioi
  have hsc := (hgam.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).const_mul
    ((2 * π) ^ (1 / 2 : ℝ))
  refine hsc.congr (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · have hpi : (0 : ℝ) < 2 * π := by positivity
    have hmem : 2 * π * t ∈ Ioi (0 : ℝ) := mul_pos hpi ht
    simp only [indicator_of_mem hmem, dampedAbelKernel, ht, ↓reduceIte]
    rw [Real.mul_rpow hpi.le ht.le, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hpi.le, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
    have hne : (2 * π) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    have hsn : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    field_simp [hne, hsn]
  · have hnot : 2 * π * t ∉ Ioi (0 : ℝ) := fun h ↦
      ht (pos_of_mul_pos_right h (by positivity : (0 : ℝ) ≤ 2 * π))
    simp [indicator_of_notMem hnot, dampedAbelKernel, ht]

private lemma integrable_dampedSqrtKernel : Integrable dampedSqrtKernel volume := by
  have hgam : Integrable ((Ioi (0 : ℝ)).indicator fun u ↦ Real.exp (-u) * u ^ ((3 / 2 : ℝ) - 1))
      volume :=
    (Real.GammaIntegral_convergent (by norm_num)).integrable_indicator measurableSet_Ioi
  have hsc := (hgam.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).const_mul
    ((2 * π) ^ (-(1 / 2 : ℝ)))
  refine hsc.congr (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · have hpi : (0 : ℝ) < 2 * π := by positivity
    have hmem : 2 * π * t ∈ Ioi (0 : ℝ) := mul_pos hpi ht
    simp only [indicator_of_mem hmem, dampedSqrtKernel, ht, ↓reduceIte]
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.mul_rpow hpi.le ht.le,
      Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]
    have hne : (2 * π) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    field_simp [hne]
  · have hnot : 2 * π * t ∉ Ioi (0 : ℝ) := fun h ↦
      ht (pos_of_mul_pos_right h (by positivity : (0 : ℝ) ≤ 2 * π))
    simp [indicator_of_notMem hnot, dampedSqrtKernel, ht]

/-- Smooth bounded 1D Mihlin–Hörmander symbol `2^{-1/2} exp(-i/2 · arctan ξ)` equal to
`(1 + ξ²)^{1/4} 𝓕(dampedAbelKernel)(ξ)`. -/
private def dampedAbelSymbol (ξ : ℝ) : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) * Complex.exp (-(Complex.I / 2) * (Real.arctan ξ : ℂ))

private lemma norm_dampedAbelSymbol (ξ : ℝ) : ‖dampedAbelSymbol ξ‖ = (Real.sqrt 2)⁻¹ := by
  rw [dampedAbelSymbol, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), Complex.norm_exp,
    show (-(Complex.I / 2) * (Real.arctan ξ : ℂ)).re = 0 by simp [div_eq_mul_inv],
    Real.exp_zero, mul_one]

private lemma contDiff_dampedAbelSymbol : ContDiff ℝ ∞ dampedAbelSymbol :=
  contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_arctan)))

private lemma deriv_dampedAbelSymbol (ξ : ℝ) :
    deriv dampedAbelSymbol ξ =
      (-(Complex.I / 2)) * (((1 + ξ ^ 2)⁻¹ : ℝ) : ℂ) * dampedAbelSymbol ξ := by
  have hd_arc : HasDerivAt (fun t : ℝ ↦ (Real.arctan t : ℂ)) (((1 + ξ ^ 2)⁻¹ : ℝ) : ℂ) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ξ
      ((Real.hasDerivAt_arctan ξ).congr_deriv (one_div _))
  have hd : HasDerivAt dampedAbelSymbol _ ξ :=
    ((hd_arc.const_mul (-(Complex.I / 2))).cexp).const_mul (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  rw [hd.deriv]; simp only [dampedAbelSymbol]; ring

private lemma hasTemperateGrowth_dampedAbelSymbol : dampedAbelSymbol.HasTemperateGrowth := by
  let gR : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
  have hgR_cd : ContDiff ℝ ∞ gR :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun _ ↦ by positivity
  have hg_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ (gR t : ℂ)) := Complex.ofRealCLM.contDiff.comp hgR_cd
  have hg_bd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : ℝ, ‖iteratedDeriv k (fun t ↦ (gR t : ℂ)) ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := ℝ) (-1) k
    refine ⟨max C 0, le_max_right _ _, fun ξ ↦ ?_⟩
    have hfun : gR = fun t : ℝ ↦ (1 + ‖t‖ ^ 2) ^ (-1 : ℝ) :=
      funext fun t ↦ by simp [gR, Real.norm_eq_abs, sq_abs, Real.rpow_neg_one]
    rw [show (fun t : ℝ ↦ (gR t : ℂ)) = Complex.ofRealLI ∘ gR from rfl,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hgR_cd.contDiffAt (by simp), hfun]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((-1 : ℝ) - (k : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖])
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact (hC ξ).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_of_le_one_right (le_max_right C 0) hpow))
  have hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ ξ : ℝ, ‖iteratedDeriv n dampedAbelSymbol ξ‖ ≤ C := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => exact ⟨(Real.sqrt 2)⁻¹, fun ξ ↦ by simp [norm_dampedAbelSymbol]⟩
      | succ n =>
        rw [iteratedDeriv_succ']
        have hfun : deriv dampedAbelSymbol =
            fun ξ ↦ (-(Complex.I / 2)) * ((gR ξ : ℂ) * dampedAbelSymbol ξ) :=
          funext fun ξ ↦ by rw [deriv_dampedAbelSymbol]; ring
        choose Cg hCg0 hCg using hg_bd; choose Cm hCm using fun i (hi : i < n + 1) ↦ ih i hi
        refine ⟨(1 / 2 : ℝ) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Cg i *
            (if h : n - i < n + 1 then max (Cm (n - i) h) 0 else 0), fun ξ ↦ ?_⟩
        rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul
            (hg_cd.contDiffAt.of_le (by simp))
            (contDiff_dampedAbelSymbol.contDiffAt.of_le (by simp)),
          norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
          (by positivity)
        have hlt : n - i < n + 1 := by omega
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hCg i ξ) (Nat.cast_nonneg _))
          (by simp only [hlt, ↓reduceDIte]; exact (hCm (n - i) hlt ξ).trans (le_max_left _ _))
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCg0 i))
  exact Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le contDiff_dampedAbelSymbol
    fun n ↦ let ⟨C, hC⟩ := hbd n; ⟨C, fun ξ ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC ξ⟩

private lemma mihlin_dampedAbelSymbol :
    ∀ k ≤ 1, ∀ ξ : ℝ, ξ ≠ 0 → ‖iteratedFDeriv ℝ k dampedAbelSymbol ξ‖ ≤ (1 : ℝ≥0) / ‖ξ‖ ^ k := by
  intro k hk ξ hξ
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · simpa [norm_dampedAbelSymbol] using hinv_le
  · rw [iteratedDeriv_one, deriv_dampedAbelSymbol, pow_one, NNReal.coe_one, norm_mul, norm_mul,
      norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), norm_dampedAbelSymbol,
      Real.norm_eq_abs, le_div_iff₀ (abs_pos.mpr hξ)]
    have hfrac : (1 + ξ ^ 2)⁻¹ * |ξ| ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; nlinarith [sq_nonneg (|ξ| - 1), sq_abs ξ]
    calc 1 / 2 * (1 + ξ ^ 2)⁻¹ * (Real.sqrt 2)⁻¹ * |ξ|
        = (1 / 2 * (Real.sqrt 2)⁻¹) * ((1 + ξ ^ 2)⁻¹ * |ξ|) := by ring
      _ ≤ (1 / 2 * 1) * 1 := mul_le_mul (by gcongr) hfrac (by positivity) (by positivity)
      _ ≤ 1 := by norm_num

/-- Exact Fourier transform of the damped Abel kernel:
`𝓕(dampedAbelKernel)(ξ) = (1 + ξ²)^{-1/4} · dampedAbelSymbol(ξ)`. -/
private lemma fourier_dampedAbelKernel (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (dampedAbelKernel t : ℂ)) ξ =
      (((1 + ξ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * dampedAbelSymbol ξ := by
  let b : ℂ := (2 * π : ℂ) * (1 + Complex.I * (ξ : ℂ))
  have hb_re : 0 < b.re := by
    have : b.re = 2 * π := by simp [b, Complex.mul_re, Complex.add_re]
    rw [this]; positivity
  have hF_eq : 𝓕 (fun t : ℝ ↦ (dampedAbelKernel t : ℂ)) ξ =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ)) / ((Real.sqrt t : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    have hsplit : (fun t : ℝ ↦
        Complex.exp (↑(-2 * π * inner ℝ t ξ) * Complex.I) • (dampedAbelKernel t : ℂ)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
          Complex.exp (-b * (t : ℂ)) / ((Real.sqrt t : ℝ) : ℂ)) := by
      ext t
      by_cases ht : 0 < t
      · simp only [dampedAbelKernel, ht, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr ht),
          smul_eq_mul, Complex.ofReal_div, Complex.ofReal_exp, ← mul_div_assoc, ← Complex.exp_add]
        congr 2; simp only [b, RCLike.inner_apply, conj_trivial]; push_cast; ring
      · simp [dampedAbelKernel, ht]
    rw [hsplit, integral_indicator measurableSet_Ioi]
  have himg : (fun u : ℝ ↦ u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ sq_pos_of_pos hu,
      fun ht ↦ ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt ht.le⟩⟩
  have hinj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioi (0 : ℝ)) := fun u hu v hv huv ↦ by
    have := congrArg Real.sqrt huv
    simpa [Real.sqrt_sq (le_of_lt hu), Real.sqrt_sq (le_of_lt hv)] using this
  have hsub : ∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ)) / ((Real.sqrt t : ℝ) : ℂ) =
      (π / b) ^ (1 / 2 : ℂ) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (by simpa using hasDerivAt_pow 2 u :
        HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u).hasDerivWithinAt) hinj]
    have hcongr : ∫ u in Ioi (0 : ℝ),
        |2 * u| • (Complex.exp (-b * ((u ^ 2 : ℝ) : ℂ)) / ((Real.sqrt (u ^ 2) : ℝ) : ℂ)) =
        ∫ u in Ioi (0 : ℝ), (2 : ℂ) * Complex.exp (-b * (u : ℂ) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu' : 0 < u := hu
      rw [abs_of_pos (by positivity), Real.sqrt_sq hu'.le, Complex.real_smul]
      push_cast
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu'.ne'
      field_simp [huC]
    rw [hcongr, integral_const_mul, integral_gaussian_complex_Ioi hb_re]; ring
  rw [hF_eq, hsub, show (π : ℂ) / b = (2 * (1 + Complex.I * (ξ : ℂ)))⁻¹ by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [b]; field_simp [hpi]]
  have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (1 + ξ ^ 2) := Real.sqrt_pos.mpr hpos
  have hpolar : (1 : ℂ) + Complex.I * (ξ : ℂ) =
      ((Real.sqrt (1 + ξ ^ 2) : ℝ) : ℂ) * Complex.exp ((Real.arctan ξ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan, mul_add]
    have hne : ((Real.sqrt (1 + ξ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_pos.ne'
    push_cast; field_simp [hne]
  let w : ℂ := ((-Real.log (2 * Real.sqrt (1 + ξ ^ 2)) : ℝ) : ℂ) - (Real.arctan ξ : ℂ) * Complex.I
  have hexp_w : Complex.exp w = (2 * (1 + Complex.I * (ξ : ℂ)))⁻¹ := by
    rw [show w = ((-Real.log (2 * Real.sqrt (1 + ξ ^ 2)) : ℝ) : ℂ) +
        (-(Real.arctan ξ : ℂ) * Complex.I) by simp [w, sub_eq_add_neg],
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by positivity),
      Complex.ofReal_inv, hpolar, mul_inv, mul_inv, ← Complex.exp_neg]
    push_cast; ring_nf
  have hw_im : -π < w.im ∧ w.im ≤ π := by
    have him : w.im = -Real.arctan ξ := by simp [w]
    rw [him]
    exact ⟨by linarith [Real.arctan_lt_pi_div_two ξ, Real.pi_pos],
      by linarith [Real.neg_pi_div_two_lt_arctan ξ, Real.pi_pos]⟩
  have hlog : Complex.log ((2 * (1 + Complex.I * (ξ : ℂ)))⁻¹) = w := by
    rw [← hexp_w]; exact Complex.log_exp hw_im.1 hw_im.2
  rw [Complex.cpow_def_of_ne_zero (by rw [← hexp_w]; exact Complex.exp_ne_zero _), hlog,
    show w * (1 / 2 : ℂ) =
      ((-(1 / 2 : ℝ) * Real.log (2 * Real.sqrt (1 + ξ ^ 2)) : ℝ) : ℂ) +
        (-(Complex.I / 2) * (Real.arctan ξ : ℂ)) by simp [w]; ring,
    Complex.exp_add, ← Complex.ofReal_exp]
  have hreal_part : Real.exp (-(1 / 2 : ℝ) * Real.log (2 * Real.sqrt (1 + ξ ^ 2))) =
      (1 + ξ ^ 2) ^ (-(1 / 4 : ℝ)) * (Real.sqrt 2)⁻¹ := by
    rw [show -(1 / 2 : ℝ) * Real.log (2 * Real.sqrt (1 + ξ ^ 2)) =
        Real.log (2 * Real.sqrt (1 + ξ ^ 2)) * (-(1 / 2 : ℝ)) by ring,
      ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt (1 + ξ ^ 2)),
      Real.mul_rpow (by norm_num) hsqrt_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le,
      show (1 / 2 : ℝ) * -(1 / 2 : ℝ) = -(1 / 4 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, mul_comm]
  rw [hreal_part, dampedAbelSymbol]; push_cast; ring

/-- Main-term `H^{1/2, p}` bound for convolution with `dampedAbelKernel` on `L¹ ∩ L^p`. -/
private lemma exists_besselPotentialNorm_half_conv_dampedAbelKernel_le
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, Integrable f volume → MemLp f p volume →
      besselPotentialNorm p (1 / 2)
        ((fun t : ℝ ↦ (dampedAbelKernel t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) ≤
          C * eLpNorm f p volume := by
  have hp1 : 1 ≤ p := hp.le
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_fourierMultiplierCLM_eq_and_norm_le_of_norm_iteratedFDeriv_le (V := ℝ) (F := ℂ)
      (N := 1) (by norm_num) hp hp_top
  refine ⟨C, fun f hf1 hfp ↦ ?_⟩
  let kC : ℝ → ℂ := fun t ↦ (dampedAbelKernel t : ℂ)
  have hk1 : Integrable kC volume := Complex.ofRealCLM.integrable_comp integrable_dampedAbelKernel
  let convf : ℝ → ℂ := kC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f
  have hconv1 : Integrable convf volume := memLp_one_iff_integrable.mp <| memLp_iff.mpr <|
    (eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ) hk1.aestronglyMeasurable
      hf1.aestronglyMeasurable le_rfl).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
        (memLp_one_iff_integrable.mpr hk1).eLpNorm_lt_top)
        (memLp_one_iff_integrable.mpr hf1).eLpNorm_lt_top)
  have hconvp : MemLp convf p volume := memLp_iff.mpr <|
    (eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ) hk1.aestronglyMeasurable
      hfp.aestronglyMeasurable hp1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
        (memLp_one_iff_integrable.mpr hk1).eLpNorm_lt_top) hfp.eLpNorm_lt_top)
  let uLp : Lp ℂ p (volume : Measure ℝ) := hconvp.toLp convf
  let vLp : Lp ℂ p (volume : Measure ℝ) := hfp.toLp f
  have hJs_eq : besselPotential ℝ ℂ (1 / 2) (uLp : 𝓢'(ℝ, ℂ)) =
      fourierMultiplierCLM ℂ dampedAbelSymbol (vLp : 𝓢'(ℝ, ℂ)) := by
    have hF : 𝓕 (besselPotential ℝ ℂ (1 / 2) (uLp : 𝓢'(ℝ, ℂ))) =
        𝓕 (fourierMultiplierCLM ℂ dampedAbelSymbol (vLp : 𝓢'(ℝ, ℂ))) := by
      ext ψ
      rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply, fourierMultiplierCLM_apply,
        FourierTransform.fourier_fourierInv_eq, smulLeftCLM_apply_apply, smulLeftCLM_apply_apply,
        Lp.fourier_toTemperedDistribution_apply uLp hconv1 hconvp.coeFn_toLp,
        Lp.fourier_toTemperedDistribution_apply vLp hf1 hfp.coeFn_toLp]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      have htg_b :
          (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
        Complex.ofRealCLM.hasTemperateGrowth.comp
          (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ ((1 / 2 : ℝ) / 2))
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_b,
        SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_dampedAbelSymbol,
        Real.fourier_bilin_convolution_eq (ContinuousLinearMap.mul ℂ ℂ) hk1 hf1 ξ,
        ContinuousLinearMap.mul_apply', fourier_dampedAbelKernel ξ]
      have hcancel : (((1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) *
          (((1 + ξ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
        norm_cast; rw [← Real.rpow_add (by positivity)]; norm_num
      simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
      calc (((1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) * ψ ξ *
              ((((1 + ξ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * dampedAbelSymbol ξ * 𝓕 f ξ)
          = ((((1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) *
              (((1 + ξ ^ 2) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)) *
              (dampedAbelSymbol ξ * ψ ξ * 𝓕 f ξ) := by ring
        _ = dampedAbelSymbol ξ * ψ ξ * 𝓕 f ξ := by rw [hcancel, one_mul]
    have hinv := congrArg 𝓕⁻ hF
    rwa [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_fourier_eq] at hinv
  obtain ⟨w, hw, hnorm_w⟩ := hC hasTemperateGrowth_dampedAbelSymbol mihlin_dampedAbelSymbol vLp
  rw [besselPotentialNorm_eq_of_besselPotential_eq (u := (uLp : 𝓢'(ℝ, ℂ))) (g := w)
    (hconvp.locallyIntegrable hp1) (lp_pairing_ae_eq uLp hconvp.coeFn_toLp) (hJs_eq.trans hw)]
  have hw_eq : eLpNorm (w : ℝ → ℂ) p volume = ENNReal.ofReal ‖w‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hf_eq : eLpNorm f p volume = ENNReal.ofReal ‖vLp‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hfp.coeFn_toLp]
  rw [hw_eq, hf_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa using hnorm_w)

end DampedAbelMultiplier

/-! ### 3. Commutator `W^{1, p}` estimate and localized Abel smoothing -/

section LocalizedAbelSmoothing

private lemma exists_abs_bound_of_compact {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := hf.norm.bounded_above_of_compact_support hfc.norm
  exact ⟨max M 0, le_max_right _ _, fun x ↦ by
    have := hM x; rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)⟩

private lemma convolution_mul_eq_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (f g : ℝ → 𝕜) (r : ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℝ 𝕜, volume] g) r = ∫ s : ℝ, f (r - s) * g s := by
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  simpa [sub_sub_cancel] using (integral_sub_left_eq_self (fun t ↦ f t * g (r - t)) volume r).symm

private lemma integrable_uncurry_sub_mul {K h : ℝ → ℝ} (hK : Integrable K volume)
    (hh : Integrable h volume) :
    Integrable (Function.uncurry fun r s : ℝ ↦ K (r - s) * h s) (volume.prod volume) := by
  have h1 := hh.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hK
  convert h1 using 1; ext ⟨r, s⟩; simp [Function.uncurry, mul_comm]

private def commKernel (ψ : ℝ → ℝ) (r s : ℝ) : ℝ :=
  (ψ r - ψ s) * dampedAbelKernel (r - s)

private def commKernelDeriv (ψ : ℝ → ℝ) (r s : ℝ) : ℝ :=
  if s < r then
    deriv ψ r * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s)) +
      (ψ r - ψ s) * ((-2 * π * Real.exp (-2 * π * (r - s))) / Real.sqrt (r - s) -
        Real.exp (-2 * π * (r - s)) / (2 * (r - s) * Real.sqrt (r - s)))
  else 0

private lemma measurable_commKernel {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    Measurable (Function.uncurry (commKernel ψ)) :=
  ((hψ.measurable.comp measurable_fst).sub (hψ.measurable.comp measurable_snd)).mul
    (measurable_dampedAbelKernel.comp (measurable_fst.sub measurable_snd))

private lemma measurable_commKernelDeriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Measurable (Function.uncurry (commKernelDeriv ψ)) := by
  have hsub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  have hexp : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-2 * π * (p.1 - p.2))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hsub)
  have hsqrt : Measurable (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 - p.2)) :=
    Real.continuous_sqrt.measurable.comp hsub
  exact Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
    ((((hψ.continuous_deriv le_rfl).measurable.comp measurable_fst).mul (hexp.div hsqrt)).add
      (((hψ.continuous.measurable.comp measurable_fst).sub
          (hψ.continuous.measurable.comp measurable_snd)).mul
        (((measurable_const.mul hexp).div hsqrt).sub
          (hexp.div ((measurable_const.mul hsub).mul hsqrt)))))
    measurable_const

private lemma abs_sub_le_of_deriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {M₁ : ℝ}
    (hderiv : ∀ x, |deriv ψ x| ≤ M₁) {r s : ℝ} (hrs : s < r) :
    |ψ r - ψ s| ≤ M₁ * (r - s) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (f' := deriv ψ)
    (fun x _ ↦ (hψ.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt)
    (fun x _ ↦ by simpa using hderiv x) convex_univ (mem_univ s) (mem_univ r)
  simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hrs)] using h

private lemma abs_commKernel_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {M₁ : ℝ}
    (hderiv : ∀ x, |deriv ψ x| ≤ M₁) (r s : ℝ) :
    |commKernel ψ r s| ≤ M₁ * dampedSqrtKernel (r - s) := by
  by_cases hrs : s < r
  · have hpos : 0 < r - s := sub_pos.mpr hrs
    simp only [commKernel, dampedAbelKernel, dampedSqrtKernel, hpos, ↓reduceIte, abs_mul,
      abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr hpos)]
    calc |ψ r - ψ s| * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s))
        ≤ (M₁ * (r - s)) * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s)) := by
          gcongr; exact abs_sub_le_of_deriv_le hψ hderiv hrs
      _ = M₁ * (Real.sqrt (r - s) * Real.exp (-2 * π * (r - s))) := by
          field_simp [(Real.sqrt_pos.mpr hpos).ne']; rw [Real.sq_sqrt hpos.le]
  · simp [commKernel, dampedAbelKernel, dampedSqrtKernel, show ¬ 0 < r - s by linarith]

private lemma abs_commKernelDeriv_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {M₁ : ℝ}
    (hderiv : ∀ x, |deriv ψ x| ≤ M₁) (r s : ℝ) :
    |commKernelDeriv ψ r s| ≤
      (3 / 2 * M₁) * dampedAbelKernel (r - s) + (2 * π * M₁) * dampedSqrtKernel (r - s) := by
  by_cases hrs : s < r
  · have hpos : 0 < r - s := sub_pos.mpr hrs
    have hexp_pos : 0 < Real.exp (-2 * π * (r - s)) := Real.exp_pos _
    have hsqrt_pos : 0 < Real.sqrt (r - s) := Real.sqrt_pos.mpr hpos
    have hmvt := abs_sub_le_of_deriv_le hψ hderiv hrs
    simp only [commKernelDeriv, dampedAbelKernel, dampedSqrtKernel, hrs, hpos, ↓reduceIte]
    have hrew :
        deriv ψ r * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s)) +
          (ψ r - ψ s) * ((-2 * π * Real.exp (-2 * π * (r - s))) / Real.sqrt (r - s) -
            Real.exp (-2 * π * (r - s)) / (2 * (r - s) * Real.sqrt (r - s))) =
        (deriv ψ r - (ψ r - ψ s) / (2 * (r - s))) *
            (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s)) +
          (-2 * π * (ψ r - ψ s)) * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s)) := by
      field_simp [hpos.ne', hsqrt_pos.ne']; ring
    rw [hrew]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (div_pos hexp_pos hsqrt_pos)]
      refine mul_le_mul_of_nonneg_right ?_ (div_pos hexp_pos hsqrt_pos).le
      calc |deriv ψ r - (ψ r - ψ s) / (2 * (r - s))|
          ≤ |deriv ψ r| + |(ψ r - ψ s) / (2 * (r - s))| := abs_sub _ _
        _ ≤ M₁ + (M₁ * (r - s)) / (2 * (r - s)) := by
            gcongr
            · exact hderiv r
            · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (r - s))]; gcongr
        _ = 3 / 2 * M₁ := by field_simp [hpos.ne']; ring
    · rw [abs_mul, abs_mul, show |-2 * π| = 2 * π by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos Real.pi_pos],
        abs_of_pos (div_pos hexp_pos hsqrt_pos)]
      calc 2 * π * |ψ r - ψ s| * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s))
          ≤ 2 * π * (M₁ * (r - s)) * (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s)) := by gcongr
        _ = 2 * π * M₁ * (Real.sqrt (r - s) * Real.exp (-2 * π * (r - s))) := by
            field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hpos.le]
  · simp [commKernelDeriv, dampedAbelKernel, dampedSqrtKernel, hrs, show ¬ 0 < r - s by linarith]

private lemma hasDerivAt_commKernel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {r s : ℝ} (hrs : s < r) :
    HasDerivAt (fun x ↦ commKernel ψ x s) (commKernelDeriv ψ r s) r := by
  have hpos : 0 < r - s := sub_pos.mpr hrs
  have hsub : HasDerivAt (fun x : ℝ ↦ x - s) 1 r := (hasDerivAt_id r).sub_const s
  have hψd : HasDerivAt (fun x : ℝ ↦ ψ x - ψ s) (deriv ψ r) r :=
    (hψ.differentiable one_ne_zero r).hasDerivAt.sub_const (ψ s)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * π * (x - s)))
      (Real.exp (-2 * π * (r - s)) * (-2 * π)) r :=
    (by simpa using hsub.const_mul (-2 * π) :
      HasDerivAt (fun x : ℝ ↦ -2 * π * (x - s)) (-2 * π) r).exp
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x - s)) (1 / (2 * Real.sqrt (r - s))) r := by
    simpa using hsub.sqrt hpos.ne'
  have hprod := hψd.mul (hexp.div hsqrt (Real.sqrt_pos.mpr hpos).ne')
  have hev : (fun x ↦ commKernel ψ x s) =ᶠ[𝓝 r]
      fun x ↦ (ψ x - ψ s) * (Real.exp (-2 * π * (x - s)) / Real.sqrt (x - s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hrs] with x hx
    simp [commKernel, dampedAbelKernel, sub_pos.mpr hx]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [commKernelDeriv, hrs, ↓reduceIte, Pi.div_apply]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']; rw [Real.sq_sqrt hpos.le]

private lemma ibp_commKernel {ψ χ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hderiv : ∀ x, |deriv ψ x| ≤ M₁) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (s : ℝ) :
    ∫ r : ℝ, deriv χ r * commKernel ψ r s = -∫ r : ℝ, χ r * commKernelDeriv ψ r s := by
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set B : ℝ := max (R + 1) (s + 1)
  have hsB : s < B := by simp only [B]; linarith [le_max_right (R + 1) (s + 1)]
  have hχ_gt : ∀ y, R < y → χ y = 0 := fun y hy ↦ by
    by_contra hne
    have hmem : y ∈ closedBall (0 : ℝ) R := hR (subset_tsupport χ hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
    linarith [le_abs_self y]
  have hχ_zero : ∀ r ≥ B, χ r = 0 := fun r hr ↦
    hχ_gt r (by linarith [le_max_left (R + 1) (s + 1)])
  have hdχ_zero : ∀ r ≥ B, deriv χ r = 0 := fun r hr ↦ by
    have hev : χ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show R < r by
        linarith [le_max_left (R + 1) (s + 1)])] with y hy
      exact hχ_gt y hy
    simpa using hev.deriv_eq
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_abs_bound_of_compact hχ.continuous hχc
  obtain ⟨Cdχ, hCdχ0, hCdχ⟩ := exists_abs_bound_of_compact (hχ.continuous_deriv (by simp)) hχc.deriv
  have hint1 : Integrable (fun r : ℝ ↦ deriv χ r * commKernel ψ r s) volume := by
    refine ((integrable_dampedSqrtKernel.comp_sub_right s).const_mul (Cdχ * M₁)).mono'
      ((hχ.continuous_deriv (by simp)).measurable.mul
        ((measurable_commKernel hψ.continuous).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul (hCdχ r) (abs_commKernel_le hψ hderiv r s) (abs_nonneg _) hCdχ0
  have hint2 : Integrable (fun r : ℝ ↦ χ r * commKernelDeriv ψ r s) volume := by
    have hdom : Integrable (fun r : ℝ ↦ Cχ *
        ((3 / 2 * M₁) * dampedAbelKernel (r - s) + (2 * π * M₁) * dampedSqrtKernel (r - s)))
        volume :=
      (((integrable_dampedAbelKernel.comp_sub_right s).const_mul (3 / 2 * M₁)).add
        ((integrable_dampedSqrtKernel.comp_sub_right s).const_mul (2 * π * M₁))).const_mul Cχ
    refine hdom.mono'
      (hχ.continuous.measurable.mul
        ((measurable_commKernelDeriv hψ).comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCχ r) (abs_commKernelDeriv_le hψ hderiv r s) (abs_nonneg _) hCχ0
  have hred1 : ∫ r : ℝ, deriv χ r * commKernel ψ r s =
      ∫ r in Ioc s B, deriv χ r * commKernel ψ r s := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hmem : r ∈ Ioc s B
    · simp [hmem]
    · simp only [indicator_of_notMem hmem]
      rcases le_or_gt r s with hle | hgt
      · simp [commKernel, dampedAbelKernel, show ¬ 0 < r - s by linarith]
      · simp [hdχ_zero r (by by_contra hlt; exact hmem ⟨hgt, le_of_not_ge hlt⟩)]
  have hred2 : ∫ r : ℝ, χ r * commKernelDeriv ψ r s =
      ∫ r in Ioc s B, χ r * commKernelDeriv ψ r s := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hmem : r ∈ Ioc s B
    · simp [hmem]
    · simp only [indicator_of_notMem hmem]
      rcases le_or_gt r s with hle | hgt
      · simp [commKernelDeriv, show ¬ s < r by linarith]
      · simp [hχ_zero r (by by_contra hlt; exact hmem ⟨hgt, le_of_not_ge hlt⟩)]
  let F : ℝ → ℝ := fun r ↦ deriv χ r * commKernel ψ r s + χ r * commKernelDeriv ψ r s
  have hF_int : IntegrableOn F (Ioc s B) volume := (hint1.add hint2).integrableOn
  have hftc : ∀ ε : ℝ, 0 < ε → ε < B - s →
      ∫ r in Ioc (s + ε) B, F r = -χ (s + ε) * commKernel ψ (s + ε) s := by
    intro ε hε hεB
    have hle : s + ε ≤ B := by linarith
    rw [← intervalIntegral.integral_of_le hle]
    have hderiv_all : ∀ r ∈ uIcc (s + ε) B,
        HasDerivAt (fun x ↦ χ x * commKernel ψ x s) (F r) r := fun r hr ↦ by
      rw [uIcc_of_le hle] at hr
      exact ((hχ.differentiable (by simp) r).hasDerivAt).mul
        (hasDerivAt_commKernel hψ (by linarith [hr.1]))
    have hint_ivl : IntervalIntegrable F volume (s + ε) B :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
        (hF_int.mono_set (Ioc_subset_Ioc_left (by linarith)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all hint_ivl, hχ_zero B le_rfl,
      zero_mul, zero_sub, neg_mul]
  have hlhs_tend : Tendsto (fun ε : ℝ ↦ ∫ r in Ioc (s + ε) B, F r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioc s B, F r)) := by
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun ε r ↦ (Ioc (s + ε) B).indicator F r) (fun r ↦ ‖F r‖)
      (.of_forall fun ε ↦ hF_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (.of_forall fun ε ↦ .of_forall fun r ↦ by
        by_cases h : r ∈ Ioc (s + ε) B
        · simp [h]
        · simp [h])
      hF_int.norm ?_).congr' ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr.1)] with ε hε
      simp [show r ∈ Ioc (s + ε) B from ⟨by linarith [hε.2], hr.2⟩]
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hsB)] with ε hε
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_left (by linarith [hε.1]))]
  have hrhs_tend : Tendsto (fun ε : ℝ ↦ -χ (s + ε) * commKernel ψ (s + ε) s) (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun ε : ℝ ↦ Cχ * M₁ * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ Cχ * M₁ * Real.sqrt ε) (𝓝[>] 0)
          (𝓝 (Cχ * M₁ * Real.sqrt 0)) :=
        tendsto_const_nhds.mul
          ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      simpa [Real.sqrt_zero] using h1
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have hck := abs_commKernel_le hψ hderiv (s + ε) s
    simp only [add_sub_cancel_left, dampedSqrtKernel, hε, ↓reduceIte] at hck
    have hexp_le : Real.exp (-2 * π * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    calc |χ (s + ε)| * |commKernel ψ (s + ε) s|
        ≤ Cχ * (M₁ * (Real.sqrt ε * Real.exp (-2 * π * ε))) :=
          mul_le_mul (hCχ _) hck (abs_nonneg _) hCχ0
      _ ≤ Cχ * (M₁ * (Real.sqrt ε * 1)) := by gcongr
      _ = Cχ * M₁ * Real.sqrt ε := by ring
  have hsum_zero : ∫ r in Ioc s B, F r = 0 :=
    tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hsB)] with ε hε
      exact (hftc ε hε.1 hε.2).symm))
  have hadd : ∫ r in Ioc s B, F r =
      (∫ r in Ioc s B, deriv χ r * commKernel ψ r s) +
        ∫ r in Ioc s B, χ r * commKernelDeriv ψ r s :=
    integral_add hint1.integrableOn hint2.integrableOn
  rw [hred1, hred2]; linarith

/-- Commutator `H^{1/2, p}` bound: for `ψ ∈ C_c^1(ℝ)` and `h ∈ L¹(ℝ) ∩ L^p(ℝ)`,
`R(r) = ∫ s, (ψ r - ψ s) k(r - s) h(s)` belongs to `W^{1, p}(ℝ)` with `H^{1/2, p}` norm bounded
by `C ‖h‖_p`. -/
private lemma exists_besselPotentialNorm_half_commutator_le
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ≥0, ∀ h : ℝ → ℝ, Integrable h volume → MemLp h p volume →
      besselPotentialNorm p (1 / 2) (fun r : ℝ ↦ ((∫ s : ℝ, commKernel ψ r s * h s : ℝ) : ℂ)) ≤
        C * eLpNorm h p volume := by
  obtain ⟨Csob, hCsob⟩ :=
    exists_besselPotentialNorm_le_of_weakDeriv hp hp_top (s := 1 / 2) (by norm_num)
  obtain ⟨M₁, hM₁, hderiv⟩ := exists_abs_bound_of_compact (hψ.continuous_deriv le_rfl) hψc.deriv
  let K₀ : ℝ → ℝ := fun t ↦ M₁ * dampedSqrtKernel t
  let K₁ : ℝ → ℝ := fun t ↦ (3 / 2 * M₁) * dampedAbelKernel t + (2 * π * M₁) * dampedSqrtKernel t
  have hK₀_int : Integrable K₀ volume := integrable_dampedSqrtKernel.const_mul _
  have hK₁_int : Integrable K₁ volume :=
    (integrable_dampedAbelKernel.const_mul _).add (integrable_dampedSqrtKernel.const_mul _)
  have hK₀_fin : eLpNorm K₀ 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hK₀_int).eLpNorm_ne_top
  have hK₁_fin : eLpNorm K₁ 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hK₁_int).eLpNorm_ne_top
  let B₀ : ℝ≥0 := (eLpNorm K₀ 1 volume).toNNReal
  let B₁ : ℝ≥0 := (eLpNorm K₁ 1 volume).toNNReal
  refine ⟨Csob * (B₀ + B₁), fun h hh1 hhp ↦ ?_⟩
  let R : ℝ → ℝ := fun r ↦ ∫ s : ℝ, commKernel ψ r s * h s
  let R' : ℝ → ℝ := fun r ↦ ∫ s : ℝ, commKernelDeriv ψ r s * h s
  let hm : ℝ → ℝ := hh1.aestronglyMeasurable.mk h
  have hhm_ae : h =ᵐ[volume] hm := hh1.aestronglyMeasurable.ae_eq_mk
  have hhm_sm : StronglyMeasurable hm := hh1.aestronglyMeasurable.stronglyMeasurable_mk
  have hR_meas : AEStronglyMeasurable R volume := by
    have hEq : R = fun r ↦ ∫ s : ℝ, commKernel ψ r s * hm s := by
      ext r; exact integral_congr_ae (hhm_ae.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [hEq]
    exact ((measurable_commKernel hψ.continuous).stronglyMeasurable.mul
      (hhm_sm.comp_measurable measurable_snd)).integral_prod_right.aestronglyMeasurable
  have hR'_meas : AEStronglyMeasurable R' volume := by
    have hEq : R' = fun r ↦ ∫ s : ℝ, commKernelDeriv ψ r s * hm s := by
      ext r; exact integral_congr_ae (hhm_ae.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [hEq]
    exact ((measurable_commKernelDeriv hψ).stronglyMeasurable.mul
      (hhm_sm.comp_measurable measurable_snd)).integral_prod_right.aestronglyMeasurable
  have hconv0_int := integrable_uncurry_sub_mul hK₀_int hh1.norm
  have hconv1_int := integrable_uncurry_sub_mul hK₁_int hh1.norm
  have hmul_op : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have hR_ae_le : ∀ᵐ r ∂volume,
      ‖R r‖ ≤ ‖(K₀ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun s ↦ |h s|)) r‖ := by
    filter_upwards [hconv0_int.prod_right_ae] with r hr
    rw [convolution_mul_eq_sub, Real.norm_of_nonneg (integral_nonneg fun s ↦ mul_nonneg
      (by dsimp [K₀, dampedSqrtKernel]; split_ifs <;> positivity) (abs_nonneg _))]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hr (.of_forall fun s ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_commKernel_le hψ hderiv r s) (abs_nonneg _)
  have hR'_ae_le : ∀ᵐ r ∂volume,
      ‖R' r‖ ≤ ‖(K₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun s ↦ |h s|)) r‖ := by
    filter_upwards [hconv1_int.prod_right_ae] with r hr
    rw [convolution_mul_eq_sub, Real.norm_of_nonneg (integral_nonneg fun s ↦ mul_nonneg
      (by dsimp [K₁, dampedAbelKernel, dampedSqrtKernel]; split_ifs <;> positivity) (abs_nonneg _))]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hr (.of_forall fun s ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_commKernelDeriv_le hψ hderiv r s) (abs_nonneg _)
  have hR_lp : eLpNorm R p volume ≤ B₀ * eLpNorm h p volume := by
    calc eLpNorm R p volume
        ≤ eLpNorm (K₀ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun s ↦ |h s|)) p volume :=
          eLpNorm_mono_ae hR_meas hR_ae_le
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K₀ 1 volume *
            eLpNorm (fun s ↦ |h s|) p volume :=
          eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hK₀_int.aestronglyMeasurable
            hhp.norm.aestronglyMeasurable hp.le
      _ ≤ 1 * (B₀ : ℝ≥0∞) * eLpNorm h p volume := by
          gcongr
          · exact (ENNReal.coe_toNNReal hK₀_fin).ge
          · exact (eLpNorm_congr_norm_ae hhp.norm.aestronglyMeasurable hhp.aestronglyMeasurable
              (.of_forall fun _ ↦ by simp)).le
      _ = B₀ * eLpNorm h p volume := by rw [one_mul]
  have hR'_lp : eLpNorm R' p volume ≤ B₁ * eLpNorm h p volume := by
    calc eLpNorm R' p volume
        ≤ eLpNorm (K₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun s ↦ |h s|)) p volume :=
          eLpNorm_mono_ae hR'_meas hR'_ae_le
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K₁ 1 volume *
            eLpNorm (fun s ↦ |h s|) p volume :=
          eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hK₁_int.aestronglyMeasurable
            hhp.norm.aestronglyMeasurable hp.le
      _ ≤ 1 * (B₁ : ℝ≥0∞) * eLpNorm h p volume := by
          gcongr
          · exact (ENNReal.coe_toNNReal hK₁_fin).ge
          · exact (eLpNorm_congr_norm_ae hhp.norm.aestronglyMeasurable hhp.aestronglyMeasurable
              (.of_forall fun _ ↦ by simp)).le
      _ = B₁ * eLpNorm h p volume := by rw [one_mul]
  have hR_mem : MemLp R p volume :=
    memLp_iff.mpr (hR_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hhp.eLpNorm_lt_top))
  have hR'_mem : MemLp R' p volume :=
    memLp_iff.mpr (hR'_lp.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hhp.eLpNorm_lt_top))
  have hweak_real : TauCeti.HasWeakLineDerivOn volume ⊤ R R' (1 : ℝ) := by
    rw [TauCeti.hasWeakLineDerivOn_iff
      ((hR_mem.locallyIntegrable hp.le).locallyIntegrableOn _)
      ((hR'_mem.locallyIntegrable hp.le).locallyIntegrableOn _)]
    intro χ hχ hχc _
    have hline : ∀ r : ℝ, lineDeriv ℝ χ r (1 : ℝ) = deriv χ r := fun r ↦
      (hasLineDerivAt_one_of_hasDerivAt (hχ.differentiable (by simp) r).hasDerivAt).lineDeriv
    simp_rw [hline, smul_eq_mul]
    obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_abs_bound_of_compact hχ.continuous hχc
    obtain ⟨Cdχ, hCdχ0, hCdχ⟩ :=
      exists_abs_bound_of_compact (hχ.continuous_deriv (by simp)) hχc.deriv
    have hfub1 : Integrable (Function.uncurry fun r s : ℝ ↦ deriv χ r * (commKernel ψ r s * h s))
        (volume.prod volume) := by
      refine (hconv0_int.const_mul Cdχ).mono'
        (((hχ.continuous_deriv (by simp)).measurable.comp measurable_fst).aestronglyMeasurable.mul
          ((measurable_commKernel hψ.continuous).aestronglyMeasurable.mul
            hh1.aestronglyMeasurable.comp_snd))
        (.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCdχ p.1)
        (mul_le_mul_of_nonneg_right (abs_commKernel_le hψ hderiv p.1 p.2) (abs_nonneg _))
        (by positivity) hCdχ0
    have hfub2 : Integrable (Function.uncurry fun r s : ℝ ↦ χ r * (commKernelDeriv ψ r s * h s))
        (volume.prod volume) := by
      refine (hconv1_int.const_mul Cχ).mono'
        ((hχ.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
          ((measurable_commKernelDeriv hψ).aestronglyMeasurable.mul
            hh1.aestronglyMeasurable.comp_snd))
        (.of_forall fun p ↦ ?_)
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCχ p.1)
        (mul_le_mul_of_nonneg_right (abs_commKernelDeriv_le hψ hderiv p.1 p.2) (abs_nonneg _))
        (by positivity) hCχ0
    calc ∫ r : ℝ, deriv χ r * R r
        = ∫ r : ℝ, ∫ s : ℝ, deriv χ r * (commKernel ψ r s * h s) := by
          refine integral_congr_ae (.of_forall fun r ↦ ?_); simp [R, integral_const_mul]
      _ = ∫ s : ℝ, ∫ r : ℝ, deriv χ r * (commKernel ψ r s * h s) := integral_integral_swap hfub1
      _ = ∫ s : ℝ, (∫ r : ℝ, deriv χ r * commKernel ψ r s) * h s := by
          refine integral_congr_ae (.of_forall fun s ↦ ?_)
          simp_rw [← mul_assoc]; exact integral_mul_const _ _
      _ = ∫ s : ℝ, (-∫ r : ℝ, χ r * commKernelDeriv ψ r s) * h s := by
          refine integral_congr_ae (.of_forall fun s ↦ ?_)
          dsimp only
          rw [ibp_commKernel hψ hM₁ hderiv hχ hχc s]
      _ = -∫ s : ℝ, (∫ r : ℝ, χ r * commKernelDeriv ψ r s) * h s := by
          simp_rw [neg_mul]; exact integral_neg _
      _ = -∫ s : ℝ, ∫ r : ℝ, χ r * (commKernelDeriv ψ r s * h s) := by
          congr 1; refine integral_congr_ae (.of_forall fun s ↦ ?_)
          simp_rw [← mul_assoc]; exact (integral_mul_const _ _).symm
      _ = -∫ r : ℝ, ∫ s : ℝ, χ r * (commKernelDeriv ψ r s * h s) := by
          rw [integral_integral_swap hfub2]
      _ = -∫ r : ℝ, χ r * R' r := by
          congr 1; refine integral_congr_ae (.of_forall fun r ↦ ?_); simp [R', integral_const_mul]
  calc besselPotentialNorm p (1 / 2) (fun r ↦ (R r : ℂ))
      ≤ Csob * (eLpNorm (fun r ↦ (R r : ℂ)) p volume + eLpNorm (fun r ↦ (R' r : ℂ)) p volume) :=
        hCsob _ _ (Complex.ofRealCLM.comp_memLp' hR_mem) (Complex.ofRealCLM.comp_memLp' hR'_mem)
          (hweak_real.clm_comp Complex.ofRealCLM)
    _ = Csob * (eLpNorm R p volume + eLpNorm R' p volume) := by
        rw [eLpNorm_ofReal_eq hR_meas, eLpNorm_ofReal_eq hR'_meas]
    _ ≤ Csob * (B₀ * eLpNorm h p volume + B₁ * eLpNorm h p volume) := by gcongr
    _ = ((Csob * (B₀ + B₁) : ℝ≥0) : ℝ≥0∞) * eLpNorm h p volume := by push_cast; ring

/-- **Localized 1D Abel fractional-integral smoothing into `H^{1/2, p}(ℝ)`.**
For `1 < p < ∞`, any `φ ∈ C_c^1(ℝ; ℝ)`, and any compact interval `[c, d]`, there exists
`C : ℝ≥0` (depending only on `p`, `φ`, `c`, and `d`) such that every `g ∈ L^p(ℝ; ℝ)` vanishing
almost everywhere outside `[c, d]` satisfies
`‖r ↦ φ r * ∫_{s < r} g(s) / √(r - s) ds‖_{H^{1/2, p}(ℝ)} ≤ C * ‖g‖_{L^p(ℝ)}`. -/
theorem exists_besselPotentialNorm_half_mul_abelConv_le
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (c d : ℝ) :
    ∃ C : ℝ≥0, ∀ g : ℝ → ℝ, MemLp g p volume → g =ᵐ[volume.restrict (Icc c d)ᶜ] 0 →
      besselPotentialNorm p (1 / 2)
        (fun r : ℝ ↦ ((φ r * ∫ s in Iio r, g s / Real.sqrt (r - s) : ℝ) : ℂ)) ≤
          C * eLpNorm g p volume := by
  let ψ : ℝ → ℝ := fun r ↦ φ r * Real.exp (2 * π * r)
  have hψ : ContDiff ℝ 1 ψ := hφ.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hψc : HasCompactSupport ψ := hφc.mul_right
  obtain ⟨Mψ₀, hMψ₀_nn, hMψ₀⟩ := exists_abs_bound_of_compact hψ.continuous hψc
  set Mψ : ℝ≥0 := ⟨Mψ₀, hMψ₀_nn⟩
  set E₀ : ℝ≥0 := ⟨Real.exp (-2 * π * c), (Real.exp_pos _).le⟩
  obtain ⟨Cmain, hCmain⟩ := exists_besselPotentialNorm_half_conv_dampedAbelKernel_le hp hp_top
  obtain ⟨Ccomm, hCcomm⟩ := exists_besselPotentialNorm_half_commutator_le hp hp_top hψ hψc
  refine ⟨(Cmain * Mψ + Ccomm) * E₀, fun g hgp hgsupp ↦ ?_⟩
  let g₀ : ℝ → ℝ := (Icc c d).indicator g
  have hg_ae : g =ᵐ[volume] g₀ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc.compl).mp hgsupp] with s hs
    by_cases hmem : s ∈ Icc c d <;> simp [g₀, hmem, hs]
  have hg₀p : MemLp g₀ p volume := hgp.ae_eq hg_ae
  let h : ℝ → ℝ := fun s ↦ Real.exp (-2 * π * s) * g₀ s
  have hh_meas : AEStronglyMeasurable h volume :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable.mul hg₀p.aestronglyMeasurable
  have hh_lp_le : eLpNorm h p volume ≤ E₀ * eLpNorm g p volume := by
    rw [← eLpNorm_congr_ae hg_ae.symm]
    calc eLpNorm h p volume
        ≤ eLpNorm ((E₀ : ℝ) • fun s ↦ ‖g₀ s‖) p volume :=
          eLpNorm_mono_ae hh_meas (.of_forall fun s ↦ by
            by_cases hmem : s ∈ Icc c d
            · simp only [Pi.smul_apply, h, g₀, indicator_of_mem hmem, Real.norm_eq_abs,
                smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ (E₀ : ℝ) * |g s|)]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by nlinarith [hmem.1, Real.pi_pos])) (abs_nonneg _)
            · simp [h, g₀, hmem])
      _ = E₀ * eLpNorm g₀ p volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal E₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          exact congrArg _ (eLpNorm_congr_norm_ae hg₀p.norm.aestronglyMeasurable
            hg₀p.aestronglyMeasurable (.of_forall fun _ ↦ by simp))
  have hhp : MemLp h p volume :=
    memLp_iff.mpr (hh_lp_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgp.eLpNorm_lt_top))
  have hh1 : Integrable h volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc c d)) :=
      isFiniteMeasure_restrict.mpr (isBounded_Icc c d).measure_lt_top.ne
    have hind : h = (Icc c d).indicator h := by
      ext s; by_cases hmem : s ∈ Icc c d <;> simp [h, g₀, hmem]
    have hOn : IntegrableOn h (Icc c d) volume :=
      memLp_one_iff_integrable.mp ((hhp.restrict (Icc c d)).mono_exponent hp.le)
    rw [hind]
    exact hOn.integrable_indicator measurableSet_Icc
  let ψhC : ℝ → ℂ := fun s ↦ ((ψ s * h s : ℝ) : ℂ)
  have hψh1 : Integrable (fun s : ℝ ↦ ψ s * h s) volume :=
    (hh1.norm.const_mul (Mψ : ℝ)).mono'
      (hψ.continuous.aestronglyMeasurable.mul hh1.aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hMψ₀ s) (abs_nonneg _))
  have hψhC_1 : Integrable ψhC volume := Complex.ofRealCLM.integrable_comp hψh1
  have hψhC_lp_le : eLpNorm ψhC p volume ≤ Mψ * eLpNorm h p volume := by
    calc eLpNorm ψhC p volume
        ≤ eLpNorm ((Mψ : ℝ) • fun s ↦ ‖h s‖) p volume :=
          eLpNorm_mono_ae hψhC_1.aestronglyMeasurable (.of_forall fun s ↦ by
            simp only [Pi.smul_apply, ψhC, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul,
              abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Mψ : ℝ) * |h s|)]
            exact mul_le_mul_of_nonneg_right (hMψ₀ s) (abs_nonneg _))
      _ = Mψ * eLpNorm h p volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal Mψ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          exact congrArg _ (eLpNorm_congr_norm_ae hhp.norm.aestronglyMeasurable
            hhp.aestronglyMeasurable (.of_forall fun _ ↦ by simp))
  have hψhC_p : MemLp ψhC p volume :=
    memLp_iff.mpr (hψhC_lp_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hhp.eLpNorm_lt_top))
  let Fmain : ℝ → ℂ :=
    (fun t : ℝ ↦ (dampedAbelKernel t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψhC
  let Fcomm : ℝ → ℂ := fun r ↦ ((∫ s : ℝ, commKernel ψ r s * h s : ℝ) : ℂ)
  have hkh_int := integrable_uncurry_sub_mul integrable_dampedAbelKernel hh1
  have hkψh_int := integrable_uncurry_sub_mul integrable_dampedAbelKernel hψh1
  have hsplit_ae : (fun r : ℝ ↦ ((φ r * ∫ s in Iio r, g s / Real.sqrt (r - s) : ℝ) : ℂ)) =ᵐ[volume]
      Fmain + Fcomm := by
    filter_upwards [hkh_int.prod_right_ae, hkψh_int.prod_right_ae] with r hr1 hr2
    dsimp only [Function.uncurry] at hr1 hr2
    have hIio_eq : ∫ s in Iio r, g s / Real.sqrt (r - s) =
        ∫ s in Iio r, g₀ s / Real.sqrt (r - s) :=
      setIntegral_congr_ae measurableSet_Iio (hg_ae.mono fun s hs _ ↦ by rw [hs])
    have hmul_eq : φ r * ∫ s in Iio r, g₀ s / Real.sqrt (r - s) =
        ∫ s : ℝ, ψ r * (dampedAbelKernel (r - s) * h s) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : s < r
      · have hpos : 0 < r - s := sub_pos.mpr hs
        simp only [indicator_of_mem (mem_Iio.mpr hs), ψ, h, dampedAbelKernel, hpos, ↓reduceIte]
        have hexp :
            Real.exp (2 * π * r) * (Real.exp (-2 * π * (r - s)) * Real.exp (-2 * π * s)) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add,
            show 2 * π * r + (-2 * π * (r - s) + -2 * π * s) = 0 by ring, Real.exp_zero]
        calc φ r * (g₀ s / Real.sqrt (r - s))
            = φ r * (g₀ s / Real.sqrt (r - s)) *
                (Real.exp (2 * π * r) *
                  (Real.exp (-2 * π * (r - s)) * Real.exp (-2 * π * s))) := by
              rw [hexp, mul_one]
          _ = φ r * Real.exp (2 * π * r) *
                (Real.exp (-2 * π * (r - s)) / Real.sqrt (r - s) *
                  (Real.exp (-2 * π * s) * g₀ s)) := by
              ring
      · simp [indicator_of_notMem (show s ∉ Iio r from hs), dampedAbelKernel,
          show ¬ 0 < r - s by linarith]
    have hFmain_r : Fmain r = ((∫ s : ℝ, dampedAbelKernel (r - s) * (ψ s * h s) : ℝ) : ℂ) := by
      have hflip : Fmain r = ∫ s : ℝ, ((dampedAbelKernel (r - s) : ℝ) : ℂ) * ψhC s := by
        dsimp only [Fmain]; simp only [convolution_def, ContinuousLinearMap.mul_apply']
        simpa [sub_sub_cancel] using
          (integral_sub_left_eq_self (fun t ↦ ((dampedAbelKernel t : ℝ) : ℂ) * ψhC (r - t))
            volume r).symm
      rw [hflip, ← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun s ↦ by simp [ψhC])
    have hadd_real : ∫ s : ℝ, ψ r * (dampedAbelKernel (r - s) * h s) =
        (∫ s : ℝ, dampedAbelKernel (r - s) * (ψ s * h s)) +
          ∫ s : ℝ, commKernel ψ r s * h s := by
      have hcomm_int : Integrable (fun s : ℝ ↦ commKernel ψ r s * h s) volume := by
        have hsub_eq : (fun s : ℝ ↦ commKernel ψ r s * h s) =
            fun s ↦ ψ r * (dampedAbelKernel (r - s) * h s) -
              dampedAbelKernel (r - s) * (ψ s * h s) := by ext s; simp only [commKernel]; ring
        rw [hsub_eq]; exact (hr1.const_mul (ψ r)).sub hr2
      rw [← integral_add hr2 hcomm_int]
      exact integral_congr_ae (.of_forall fun s ↦ by simp only [commKernel]; ring)
    simp only [Pi.add_apply, hIio_eq, hmul_eq, hadd_real, Complex.ofReal_add, hFmain_r, Fcomm]
  rw [besselPotentialNorm_congr_ae hsplit_ae]
  calc besselPotentialNorm p (1 / 2) (Fmain + Fcomm)
      ≤ besselPotentialNorm p (1 / 2) Fmain + besselPotentialNorm p (1 / 2) Fcomm :=
        besselPotentialNorm_add_le hp.le (1 / 2) Fmain Fcomm
    _ ≤ Cmain * eLpNorm ψhC p volume + Ccomm * eLpNorm h p volume :=
        add_le_add (hCmain ψhC hψhC_1 hψhC_p) (hCcomm h hh1 hhp)
    _ ≤ Cmain * (Mψ * eLpNorm h p volume) + Ccomm * eLpNorm h p volume := by gcongr
    _ = ((Cmain * Mψ + Ccomm : ℝ≥0) : ℝ≥0∞) * eLpNorm h p volume := by push_cast; ring
    _ ≤ ((Cmain * Mψ + Ccomm : ℝ≥0) : ℝ≥0∞) * (E₀ * eLpNorm g p volume) := by gcongr
    _ = (((Cmain * Mψ + Ccomm) * E₀ : ℝ≥0) : ℝ≥0∞) * eLpNorm g p volume := by push_cast; ring

end LocalizedAbelSmoothing

/-! ### 4. Active non-vacuity witness -/

section NonVacuityWitness

/-- Active non-vacuity witness for `exists_besselPotentialNorm_half_mul_abelConv_le`: on `[0, 1]`,
for `g = 1_{[0, 1]}` and a smooth compactly supported bump `φ` equal to `1` on `[0, 1]`, the
localized Abel integral has strictly positive finite `H^{1/2, p}(ℝ)` norm for every `1 < p < ∞`. -/
theorem exists_pos_lt_top_besselPotentialNorm_half_mul_abelConv
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ (φ g : ℝ → ℝ), ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      MemLp g p volume ∧ g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)ᶜ] 0 ∧
      0 < eLpNorm g p volume ∧
      0 < besselPotentialNorm p (1 / 2)
        (fun r : ℝ ↦ ((φ r * ∫ s in Iio r, g s / Real.sqrt (r - s) : ℝ) : ℂ)) ∧
      besselPotentialNorm p (1 / 2)
        (fun r : ℝ ↦ ((φ r * ∫ s in Iio r, g s / Real.sqrt (r - s) : ℝ) : ℂ)) < ⊤ := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := b
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hφ : ContDiff ℝ 1 φ := b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport
  have hφ_one : ∀ r ∈ Icc (0 : ℝ) 1, φ r = 1 := fun r hr ↦
    b.one_of_mem_closedBall (by
      rw [mem_closedBall_iff_norm, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hgp : MemLp g p volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (isBounded_Icc 0 1).measure_lt_top.ne
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (memLp_const 1)
  have hgsupp : g =ᵐ[volume.restrict (Icc (0 : ℝ) 1)ᶜ] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with s hs
    exact indicator_of_notMem (Set.notMem_of_mem_compl hs) _
  have hg_pos : 0 < eLpNorm g p volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
    have hne : (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
      intro hzero
      have := congrArg (fun μ : Measure ℝ ↦ μ univ) hzero
      simp [Real.volume_Icc] at this
    rw [eLpNorm_const (1 : ℝ) (zero_lt_one.trans hp).ne' hne]
    simp [Real.volume_Icc]
  obtain ⟨C, hC⟩ := exists_besselPotentialNorm_half_mul_abelConv_le hp hp_top hφ hφc 0 1
  let F : ℝ → ℂ := fun r ↦ ((φ r * ∫ s in Iio r, g s / Real.sqrt (r - s) : ℝ) : ℂ)
  have hF_lt_top : besselPotentialNorm p (1 / 2) F < ⊤ :=
    (hC g hgp hgsupp).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgp.eLpNorm_lt_top)
  have hF_pos_on : ∀ r ∈ Ioc (0 : ℝ) 1, 0 < (F r).re := fun r hr ↦ by
    have hφr : φ r = 1 := hφ_one r ⟨hr.1.le, hr.2⟩
    have hIio : ∫ s in Iio r, g s / Real.sqrt (r - s) =
        ∫ s in Ioo (0 : ℝ) r, 1 / Real.sqrt (r - s) := by
      have h1 : ∀ᵐ s ∂volume, s ∈ Iio r →
          g s / Real.sqrt (r - s) =
            (Ioo (0 : ℝ) r).indicator (fun t ↦ 1 / Real.sqrt (r - t)) s := by
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
        by_cases hpos : 0 < s
        · simp [g, show s ∈ Icc (0 : ℝ) 1 from ⟨hpos.le, (le_of_lt hs).trans hr.2⟩,
            mem_Ioo.mpr ⟨hpos, hs⟩]
        · simp [g, show s ∉ Icc (0 : ℝ) 1 from fun h ↦ hpos (lt_of_le_of_ne h.1 (Ne.symm hs0)),
            show s ∉ Ioo (0 : ℝ) r from fun h ↦ hpos h.1]
      rw [setIntegral_congr_ae measurableSet_Iio h1, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Iio_self]
    have hge : 0 < ∫ s in Ioo (0 : ℝ) r, 1 / Real.sqrt (r - s) := by
      have hint : IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (r - s)) (Ioo 0 r) volume := by
        have hcomp : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioo 0 r) volume :=
          (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1.mono_set Ioo_subset_Ioc_self
        have hsub : IntegrableOn
            (fun s : ℝ ↦ (Ioo (0 : ℝ) r).indicator (fun t ↦ t ^ (-(1 / 2 : ℝ))) (r - s))
            (Ioo 0 r) volume :=
          ((hcomp.integrable_indicator measurableSet_Ioo).comp_sub_left r).integrableOn
        refine hsub.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
        have hmem : r - s ∈ Ioo (0 : ℝ) r := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        dsimp only
        rw [indicator_of_mem hmem, Real.rpow_neg (sub_pos.mpr hs.2).le, ← Real.sqrt_eq_rpow,
          one_div]
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by positivity) hint).mpr ?_
      have hsub : Ioo (0 : ℝ) r ⊆ Function.support (fun s ↦ 1 / Real.sqrt (r - s)) ∩ Ioo 0 r :=
        fun s hs ↦ ⟨by
          simp only [Function.mem_support, ne_eq, one_div, inv_eq_zero]
          exact (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)).ne', hs⟩
      exact (by simp [Real.volume_Ioo, hr.1] : (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) r)).trans_le
        (measure_mono hsub)
    simp only [F, Complex.ofReal_re, hφr, one_mul, hIio]; exact hge
  have hF_pos : 0 < besselPotentialNorm p (1 / 2) F := by
    rw [pos_iff_ne_zero]; intro hzero
    obtain ⟨hq, u, v, hloc, hu, hv⟩ := besselPotentialNorm_lt_top_iff.mp hF_lt_top
    have hv_zero : v = 0 := by
      have hn : eLpNorm (v : ℝ → ℂ) p volume = 0 := by
        rw [← besselPotentialNorm_eq_of_besselPotential_eq (hq := hq) hloc hu hv, hzero]
      exact Lp.ext (((eLpNorm_eq_zero_iff (zero_lt_one.trans hp).ne').mp hn).trans
        (Lp.coeFn_zero ℂ p volume).symm)
    have hu_zero : u = 0 := by
      calc u = besselPotential ℝ ℂ (-(1 / 2)) (besselPotential ℝ ℂ (1 / 2) u) := by
              rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
                ContinuousLinearMap.id_apply]
        _ = besselPotential ℝ ℂ (-(1 / 2)) (0 : 𝓢'(ℝ, ℂ)) := by
              rw [hv, hv_zero, Lp.toTemperedDistribution_zero]
        _ = 0 := map_zero _
    have hF_ae_zero : F =ᵐ[volume] 0 :=
      (Lp.ae_eq_of_toTemperedDistribution_apply_eq (0 : Lp ℂ p (volume : Measure ℝ)) hloc
        fun ψ ↦ by rw [Lp.toTemperedDistribution_zero, ← hu_zero, (hu ψ).2]).symm.trans
        (Lp.coeFn_zero ℂ p volume)
    have hsub : Ioc (0 : ℝ) 1 ⊆ {r : ℝ | F r ≠ 0} := fun r hr hEq ↦ by
      have := hF_pos_on r hr; simp [hEq] at this
    have hnull : volume (Ioc (0 : ℝ) 1) = 0 := measure_mono_null hsub hF_ae_zero
    simp [Real.volume_Ioc] at hnull
  exact ⟨φ, g, hφ, hφc, hgp, hgsupp, hg_pos, hF_pos, hF_lt_top⟩

end NonVacuityWitness

end TemperedDistribution
