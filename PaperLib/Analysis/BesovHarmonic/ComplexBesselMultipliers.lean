module

public import PaperLib.Analysis.BesovHarmonic.DistributionsFourierMult
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.RieszTransform.Kernel
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Besov Mikhlin Multipliers, Imaginary Bessel Potentials, and Fractional Operators

This module builds on `PaperLib.Analysis.BesovHarmonic.DistributionsFourierMult` to develop
endpoint Besov Mikhlin multipliers, the complex/imaginary Bessel potential group, and fractional
potential operators and sharpness witnesses under standard Lean axioms:

1. **Endpoint inhomogeneous Mikhlin multipliers on Besov spaces**: uniform boundedness of
   `TauCeti.BesovSpace.inhomMihlinMultiplierCLM` on `B^s_{p, q}(E; F)` across `1 ≤ p, q ≤ ∞`,
   `s : ℝ`, and arbitrary complex Banach codomains `F`.
2. **Complex and imaginary Bessel potential group**: symbol `complexBesselSymbol`, continuous group
   `complexBesselPotential` on `𝓢'(E, F)`, polynomial-in-`|σ|` inhomogeneous Mikhlin bounds for
   `J^{iσ}`, and `L^p` automorphisms `HarmonicAnalysis.imaginaryBesselLpEquiv` with polynomial norm
   growth `C * (1 + |σ|) ^ N`.
3. **Fractional Laplacian, bundled Riesz potential, and sharpness witnesses**: high-frequency
   fractional Laplacian `H^{s, p}(E, F) →L[ℂ] L^p(E; F)`, whole-space Schwartz fractional Laplacian
   bound, bundled Hardy–Littlewood–Sobolev operator `HarmonicAnalysis.rieszPotentialLpCLM`,
   directional Riesz witnesses, and failure of `L¹(ℝ; ℂ)` boundedness of the Hilbert multiplier.

## Main declarations

* `TemperedDistribution.MemBesov.inhomMihlinMultiplier`,
  `TauCeti.BesovSpace.inhomMihlinMultiplierCLM`,
  `TauCeti.BesovSpace.exists_norm_inhomMihlinMultiplierCLM_le`.
* `TemperedDistribution.complexBesselSymbol`, `TemperedDistribution.complexBesselPotential`,
  `HarmonicAnalysis.exists_isInhomMihlinSymbol_complexBesselSymbol_mul_I`,
  `HarmonicAnalysis.imaginaryBesselLpCLM`, `HarmonicAnalysis.imaginaryBesselLpEquiv`,
  `HarmonicAnalysis.exists_norm_imaginaryBesselLpCLM_le`.
* `HarmonicAnalysis.highFreqFracLapSymbol`, `HarmonicAnalysis.highFreqFracLapCLM`,
  `HarmonicAnalysis.exists_norm_fourierInv_fracLap_le`, `HarmonicAnalysis.rieszPotentialLpCLM`,
  `HarmonicAnalysis.coeFn_rieszPotentialLpCLM`,
  `HarmonicAnalysis.exists_isMihlinSymbol_rieszSymbol`,
  `HarmonicAnalysis.not_continuousAt_rieszSymbol_zero`,
  `HarmonicAnalysis.mihlinMultiplierLpCLM_rieszSymbol_ne_zero`,
  `HarmonicAnalysis.rieszSymbol_one_real`,
  `HarmonicAnalysis.exists_schwartz_not_integrable_rieszTransform_real`,
  `HarmonicAnalysis.not_exists_hilbertMultiplierL1CLM`.
-/

public section

noncomputable section

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Module Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Real RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Endpoint Inhomogeneous Mikhlin Multipliers on Besov Spaces -/

namespace TemperedDistribution

section InhomMihlinBesov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exists_inhomMihlin_compL_littlewoodPaleyBlock_eq (φ : ContDiffBump (0 : E))
    {N : ℕ} (hN : finrank ℝ E < 2 * N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : ℝ} {m : E → ℂ},
      m.HasTemperateGrowth → HarmonicAnalysis.IsInhomMihlinSymbol N A m → ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
        fourierMultiplierCLM F m ∘L littlewoodPaleyBlock F φ j =
            fourierMultiplierCLM F σ ∘L littlewoodPaleyBlock F φ j ∧
          ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * A := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  choose B hB0 hB using fun k : ℕ ↦ φ.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le L k
  obtain ⟨a, _, ha, hab⟩ := φ.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley L
  set e := stdOrthonormalBasis ℝ E
  obtain ⟨C₀, _, hK₀⟩ :=
    SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := ℂ) e hN
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  set K : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B i * (√a)⁻¹ ^ (k - i)
  have hK0 : ∀ k, 0 ≤ K k := fun k ↦ Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity
  set R₀ : ℝ := 2 ^ L * φ.rOut
  have hR₀ : 0 < R₀ := mul_pos (by positivity) φ.rOut_pos
  set M : ℝ := (∑ k ∈ Finset.range (N + 1), K k) * max 1 (R₀ ^ N)
  refine ⟨C₀ * M + 1, by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), K k := Finset.sum_nonneg fun k _ ↦ hK0 k
    positivity, fun {F} _ _ {A m} hm_temp hm j ↦ ?_⟩
  have hA : 0 ≤ A := hm.1
  set χ : E → ℝ := φ.enlargedLittlewoodPaley L j
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff_enlargedLittlewoodPaley L j
  set g : E → ℂ := fun ξ ↦ χ ξ • m ξ
  have hg : ContDiff ℝ ∞ g := hχ.smul hm.2.1
  have hcs : HasCompactSupport g := (φ.hasCompactSupport_enlargedLittlewoodPaley L j).smul_right
  set σ : 𝓢(E, ℂ) := hcs.toSchwartzMap hg
  have hσ_coe : (σ : E → ℂ) = g := funext (HasCompactSupport.toSchwartzMap_toFun hcs hg)
  refine ⟨σ, ?_, ?_⟩
  · rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM,
      fourierMultiplierCLM_compL_fourierMultiplierCLM
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hm_temp,
      fourierMultiplierCLM_compL_fourierMultiplierCLM
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) σ.hasTemperateGrowth]
    congr 1; funext ξ
    have hmul := φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL j ξ
    simp only [Pi.mul_apply, hσ_coe, g, Complex.real_smul]
    calc (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * m ξ
        = ((φ.enlargedLittlewoodPaley L j ξ * φ.inhomogeneousLittlewoodPaley j ξ : ℝ) : ℂ) * m ξ :=
          by rw [hmul]
      _ = (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) * (↑(χ ξ) * m ξ) := by push_cast [χ]; ring
  · set t : ℝ := R₀ * 2 ^ j
    have ht : 0 < t := mul_pos hR₀ (by positivity)
    have hsupp : Function.support σ ⊆ closedBall 0 t := fun ξ hξ ↦ by
      have hξ' : ξ ∈ tsupport χ := subset_tsupport _ fun h0 ↦ hξ (by simp [hσ_coe, g, h0])
      refine mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1
        (φ.tsupport_enlargedLittlewoodPaley_subset L j hξ')).trans_eq ?_)
      simp [t, R₀, pow_add]; ring
    have hderiv : ∀ k ≤ N, ∀ ξ : E, ‖iteratedFDeriv ℝ k (σ : E → ℂ) ξ‖ ≤ K k * A / (2 ^ j) ^ k := by
      intro k hk ξ; rw [hσ_coe]
      by_cases hξ : ξ ∈ tsupport χ
      · have hlow : √a * 2 ^ j ≤ 1 + ‖ξ‖ := by
          have hsq := (hab j ξ hξ).1
          have hsq2 : (√a * 2 ^ j) ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt ha.le]; nlinarith [norm_nonneg ξ]
          nlinarith [norm_nonneg ξ, mul_pos hsa (pow_pos two_pos j)]
        refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hχ hm.2.1 ξ (n := k) (mod_cast le_top)).trans
          ?_
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hpos : 0 < √a * 2 ^ j := mul_pos hsa (by positivity)
        have hmξ : ‖iteratedFDeriv ℝ (k - i) m ξ‖ ≤ A * (√a)⁻¹ ^ (k - i) / (2 ^ j) ^ (k - i) :=
          (hm.2.2 (k - i) ((Nat.sub_le k i).trans hk) ξ).trans <|
            (div_le_div_of_nonneg_left hA (pow_pos hpos _)
              (pow_le_pow_left₀ hpos.le hlow _)).trans_eq
              (by rw [mul_pow, inv_pow]; field_simp)
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖
            ≤ (k.choose i : ℝ) * (B i / (2 ^ j) ^ i) *
                (A * (√a)⁻¹ ^ (k - i) / (2 ^ j) ^ (k - i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hB i j ξ) (Nat.cast_nonneg _)) hmξ
                (norm_nonneg _) (by have := hB0 i; positivity)
          _ = (k.choose i : ℝ) * B i * (√a)⁻¹ ^ (k - i) * A / (2 ^ j) ^ k := by
              rw [← Nat.add_sub_cancel' hik, pow_add]
              simp only [Nat.add_sub_cancel_left]; field_simp
      · have hnot : ξ ∉ tsupport g := fun hgξ ↦ hξ (tsupport_smul_subset_left χ m hgξ)
        rw [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hnot (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k h)), norm_zero]
        have := hK0 k; positivity
    have hσ0 : ∀ ξ : E, ‖σ ξ‖ ≤ M * A := fun ξ ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      refine (hderiv 0 (Nat.zero_le _) ξ).trans ?_
      rw [pow_zero, div_one]
      refine mul_le_mul_of_nonneg_right ?_ hA
      simpa using mul_le_mul (Finset.single_le_sum (fun k _ ↦ hK0 k) (by simp))
        (le_max_left 1 (R₀ ^ N)) zero_le_one (Finset.sum_nonneg fun k _ ↦ hK0 k)
    have hσN : ∀ i : Fin (finrank ℝ E), ∀ ξ : E, ‖(∂_{e i})^[N] σ ξ‖ ≤ M * A / t ^ N := fun i ξ ↦ by
      rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
        SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      refine ((iteratedFDeriv ℝ N (σ : E → ℂ) ξ).le_opNorm _).trans ?_
      simp only [e.orthonormal.1 i, Finset.prod_const_one, mul_one]
      refine (hderiv N le_rfl ξ).trans ?_
      have heq : K N * R₀ ^ N * A / t ^ N = K N * A / (2 ^ j) ^ N := by
        simp only [t, mul_pow]; field_simp
      rw [← heq]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA) (by positivity)
      exact mul_le_mul (Finset.single_le_sum (fun k _ ↦ hK0 k) (by simp)) (le_max_right _ _)
        (by positivity) (Finset.sum_nonneg fun k _ ↦ hK0 k)
    have hint := hK₀ σ ht hsupp hσ0 hσN
    rw [SchwartzMap.fourierInv_coe] at hint
    exact hint.trans ((mul_assoc C₀ M A).symm.le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hA))

/-- **Endpoint inhomogeneous Mikhlin membership on Besov spaces.** -/
theorem MemBesov.inhomMihlinMultiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {N : ℕ}
    (hN : finrank ℝ E < 2 * N) {A : ℝ} {m : E → ℂ} (hm_temp : m.HasTemperateGrowth)
    (hm : HarmonicAnalysis.IsInhomMihlinSymbol N A m) {u : 𝓢'(E, F)} (hu : u.MemBesov φ s p q) :
    (fourierMultiplierCLM F m u).MemBesov φ s p q := by
  obtain ⟨C, _, hM⟩ := exists_inhomMihlin_compL_littlewoodPaleyBlock_eq φ hN
  obtain ⟨f, hf, hmem⟩ := memBesov_iff.1 hu
  have hblk : ∀ j : ℕ, ∃ g : Lp F p (volume : Measure E),
      littlewoodPaleyBlock F φ j (fourierMultiplierCLM F m u) = g ∧
        ‖g‖ ≤ C * A * ‖f j‖ := fun j ↦ by
    obtain ⟨σ, hσ, hσC⟩ := hM (F := F) hm_temp hm j
    obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ (f j)
    refine ⟨g, ?_, hgf.trans (mul_le_mul_of_nonneg_right hσC (norm_nonneg _))⟩
    rw [littlewoodPaleyBlock_fourierMultiplierCLM_comm φ hm_temp j u,
      ← ContinuousLinearMap.comp_apply, hσ, ContinuousLinearMap.comp_apply, hf j, hg]
  choose g hg hgf using hblk
  refine memBesov_iff.2 ⟨g, hg, (hmem.const_mul (C * A)).mono fun j ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hgf j) (by positivity)).trans_eq (by ring)

end InhomMihlinBesov

end TemperedDistribution

namespace TauCeti.BesovSpace

open HarmonicAnalysis

section InhomMihlinBesov

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem exists_norm_inhomMihlin_le (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : finrank ℝ E < 2 * N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ} {m : E → ℂ},
      m.HasTemperateGrowth → IsInhomMihlinSymbol N A m →
      ∀ {u v : BesovSpace F φ s p q},
      TemperedDistribution.fourierMultiplierCLM F m u.toDistr = v.toDistr →
        ‖v‖ ≤ C * A * ‖u‖ := by
  obtain ⟨C, hC, hM⟩ := TemperedDistribution.exists_inhomMihlin_compL_littlewoodPaleyBlock_eq φ hN
  refine ⟨C, hC, fun {F} _ _ _ {s p q} _ _ {A m} hm_temp hm {u v} hv ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hCA : 0 ≤ C * A := mul_nonneg hC.le hm.1
  rw [← norm_weightedBlocks, ← norm_weightedBlocks]
  calc ‖v.weightedBlocks‖ ≤ ‖((C * A : ℝ) : ℂ) • u.weightedBlocks‖ := lp.norm_mono hq0 fun j ↦ ?_
    _ = C * A * ‖u.weightedBlocks‖ := by rw [lp.norm_const_smul hq0, Complex.norm_of_nonneg hCA]
  obtain ⟨σ, hσ, hσC⟩ := hM (F := F) hm_temp hm j
  obtain ⟨g, hg, hgf⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ (u.block j)
  have hvg : v.block j = g := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [coe_block, ← hv,
      TemperedDistribution.littlewoodPaleyBlock_fourierMultiplierCLM_comm φ hm_temp,
      ← ContinuousLinearMap.comp_apply, hσ, ContinuousLinearMap.comp_apply, ← coe_block u j, hg]
  rw [norm_weightedBlocks_apply, hvg, lp.coeFn_smul, Pi.smul_apply, norm_smul,
    Complex.norm_of_nonneg hCA, norm_weightedBlocks_apply]
  exact (mul_le_mul_of_nonneg_left
    (hgf.trans (mul_le_mul_of_nonneg_right hσC (norm_nonneg _))) (by positivity)).trans_eq (by ring)

variable (F) in
/-- **Endpoint inhomogeneous Mikhlin multiplier on `BesovSpace F φ s p q`.** -/
def inhomMihlinMultiplierCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {N : ℕ} (hN : finrank ℝ E < 2 * N) {A : ℝ} {m : E → ℂ}
    (hm_temp : m.HasTemperateGrowth) (hm : IsInhomMihlinSymbol N A m) :
    BesovSpace F φ s p q →L[ℂ] BesovSpace F φ s p q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := (u.memBesov_toDistr.inhomMihlinMultiplier hN hm_temp hm).toBesovSpace
      map_add' _ _ := ext (by simp [map_add])
      map_smul' _ _ := ext (by simp [map_smul]) } <| by
    obtain ⟨C, -, hC⟩ := exists_norm_inhomMihlin_le φ hN
    exact ⟨C * A,
      fun u ↦ hC hm_temp hm (TemperedDistribution.MemBesov.toDistr_toBesovSpace _).symm⟩

theorem inhomMihlinMultiplierCLM_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {N : ℕ} (hN : finrank ℝ E < 2 * N) {A : ℝ} {m : E → ℂ}
    (hm_temp : m.HasTemperateGrowth) (hm : IsInhomMihlinSymbol N A m)
    (u : BesovSpace F φ s p q) :
    (inhomMihlinMultiplierCLM F φ s p q hN hm_temp hm u).toDistr =
      TemperedDistribution.fourierMultiplierCLM F m u.toDistr :=
  TemperedDistribution.MemBesov.toDistr_toBesovSpace _

@[simp, grind =]
theorem toDistr_inhomMihlinMultiplierCLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {N : ℕ} (hN : finrank ℝ E < 2 * N) {A : ℝ} {m : E → ℂ}
    (hm_temp : m.HasTemperateGrowth) (hm : IsInhomMihlinSymbol N A m)
    (u : BesovSpace F φ s p q) :
    (inhomMihlinMultiplierCLM F φ s p q hN hm_temp hm u).toDistr =
      TemperedDistribution.fourierMultiplierCLM F m u.toDistr :=
  inhomMihlinMultiplierCLM_def φ s p q hN hm_temp hm u

/-- **Uniform endpoint Besov norm bound for inhomogeneous Mikhlin multipliers** (`C > 0`
independent of `F, s, p, q, m, A`). -/
theorem exists_norm_inhomMihlinMultiplierCLM_le (φ : ContDiffBump (0 : E)) {N : ℕ}
    (hN : finrank ℝ E < 2 * N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ} {m : E → ℂ}
      (hm_temp : m.HasTemperateGrowth) (hm : IsInhomMihlinSymbol N A m),
      ‖inhomMihlinMultiplierCLM F φ s p q hN hm_temp hm‖ ≤ C * A := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inhomMihlin_le φ hN
  refine ⟨C, hC_pos, fun {F} _ _ _ s p q _ _ {A m} hm_temp hm ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pos.le hm.1) fun u ↦ ?_
  exact hC hm_temp hm (toDistr_inhomMihlinMultiplierCLM φ s p q hN hm_temp hm u).symm

end InhomMihlinBesov

end TauCeti.BesovSpace

/-! ### 2. Complex and Imaginary Bessel Potentials and Polynomial $L^p$ Bounds -/

namespace TemperedDistribution

section ComplexBessel

variable {E : Type*} [NormedAddCommGroup E]

/-- The **complex Bessel potential symbol** `b_z(ξ) = exp((z / 2) * log(1 + ‖ξ‖ ^ 2))`. -/
def complexBesselSymbol (z : ℂ) (ξ : E) : ℂ :=
  Complex.exp (z / 2 * Complex.ofReal (Real.log (1 + ‖ξ‖ ^ 2)))

theorem complexBesselSymbol_def (z : ℂ) (ξ : E) :
    complexBesselSymbol z ξ = Complex.exp (z / 2 * Complex.ofReal (Real.log (1 + ‖ξ‖ ^ 2))) := by
  rfl

@[simp, grind =]
theorem complexBesselSymbol_zero (ξ : E) : complexBesselSymbol 0 ξ = 1 := by
  simp [complexBesselSymbol_def]

/-- Expresses `complexBesselSymbol z ξ` as the principal complex power `(1 + ‖ξ‖ ^ 2) ^ (z / 2)`. -/
theorem complexBesselSymbol_eq_cpow (z : ℂ) (ξ : E) :
    complexBesselSymbol z ξ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) := by
  have hpos : 0 < (1 + ‖ξ‖ ^ 2 : ℝ) := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm, complexBesselSymbol_def]

@[simp, grind =]
theorem complexBesselSymbol_ofReal (s : ℝ) (ξ : E) :
    complexBesselSymbol (s : ℂ) ξ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) := by
  have hpos : 0 < (1 + ‖ξ‖ ^ 2 : ℝ) := by positivity
  rw [complexBesselSymbol_def, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hpos, mul_comm]

/-- Multiplicative law `b_{z₁ + z₂}(ξ) = b_{z₁}(ξ) * b_{z₂}(ξ)` for complex Bessel symbols. -/
theorem complexBesselSymbol_add (z₁ z₂ : ℂ) (ξ : E) :
    complexBesselSymbol (z₁ + z₂) ξ = complexBesselSymbol z₁ ξ * complexBesselSymbol z₂ ξ := by
  rw [complexBesselSymbol_def, complexBesselSymbol_def, complexBesselSymbol_def, ← Complex.exp_add]
  congr 1; ring

@[simp]
theorem norm_complexBesselSymbol (z : ℂ) (ξ : E) :
    ‖complexBesselSymbol z ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (z.re / 2) := by
  have hpos : 0 < (1 + ‖ξ‖ ^ 2 : ℝ) := by positivity
  rw [complexBesselSymbol_def, Complex.norm_exp, Real.rpow_def_of_pos hpos]
  congr 1; simp [div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Purely imaginary Bessel symbols have unit modulus everywhere. -/
theorem norm_complexBesselSymbol_mul_I (σ : ℝ) (ξ : E) :
    ‖complexBesselSymbol (Complex.I * σ) ξ‖ = 1 := by simp

section InnerProduct

variable [InnerProductSpace ℝ E]

/-- Smoothness of the complex Bessel symbol `b_z` on an inner product space. -/
@[fun_prop]
theorem contDiff_complexBesselSymbol (z : ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (complexBesselSymbol z : E → ℂ) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun _ ↦ by positivity)))

private theorem hasFDerivAt_complexBesselSymbol (z : ℂ) (ξ : E) :
    HasFDerivAt (complexBesselSymbol z : E → ℂ)
      ((z * complexBesselSymbol (z - 2) ξ) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) ξ := by
  have hu : HasFDerivAt (fun x : E ↦ 1 + ‖x‖ ^ 2) (2 • innerSL ℝ ξ) ξ := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add 1
  have hlog : HasFDerivAt (fun x : E ↦ Complex.ofReal (Real.log (1 + ‖x‖ ^ 2)))
      (Complex.ofRealCLM.comp ((1 + ‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ))) ξ :=
    Complex.ofRealCLM.hasFDerivAt.comp ξ (hu.log (by positivity))
  have harg : HasFDerivAt (fun x : E ↦ (z / 2) • Complex.ofReal (Real.log (1 + ‖x‖ ^ 2)))
      ((z / 2) • (Complex.ofRealCLM.comp ((1 + ‖ξ‖ ^ 2)⁻¹ • (2 • innerSL ℝ ξ)))) ξ :=
    hlog.const_smul (z / 2)
  have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp ξ harg
  have hfn : (complexBesselSymbol z : E → ℂ) =
      Complex.exp ∘ fun x : E ↦ (z / 2) • Complex.ofReal (Real.log (1 + ‖x‖ ^ 2)) := by
    funext x; simp [complexBesselSymbol_def]
  rw [hfn]
  convert hexp using 1
  ext v
  have hneg2 : complexBesselSymbol (-2) ξ = (((1 + ‖ξ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    simpa [div_self (two_ne_zero' ℝ), Real.rpow_neg_one] using complexBesselSymbol_ofReal (-2) ξ
  have hsub : complexBesselSymbol (z - 2) ξ =
      complexBesselSymbol z ξ * (((1 + ‖ξ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, complexBesselSymbol_add, hneg2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, hsub,
    complexBesselSymbol_def]
  push_cast; ring

/-- Derivative bound for `complexBesselSymbol z` with polynomial dependence on `1 + ‖z‖`. -/
theorem exists_norm_iteratedFDeriv_complexBesselSymbol_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (ξ : E),
      ‖iteratedFDeriv ℝ k (complexBesselSymbol z : E → ℂ) ξ‖ ≤
        C * (1 + ‖z‖) ^ k * (1 + ‖ξ‖ ^ 2) ^ ((z.re - k) / 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · exact ⟨1, one_pos, fun z ξ ↦ by simp⟩
  · choose C hC_pos hC using fun (i : ℕ) (hi : i < k + 1) ↦ ih i hi
    let L : E →L[ℝ] (E →L[ℝ] ℂ) :=
      (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)
    let B : ℂ →L[ℝ] (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
    let cTerm : ℕ → ℝ := fun i ↦
      if hi : i < k + 1 then (k.choose i : ℝ) * (3 ^ i * C i hi) * (‖L‖ + 1) else 0
    have hcTerm_nn : ∀ i, 0 ≤ cTerm i := fun i ↦ by
      dsimp [cTerm]; split_ifs with hi
      · have := (hC_pos i hi).le; positivity
      · exact le_rfl
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), cTerm i :=
      Finset.sum_nonneg fun i _ ↦ hcTerm_nn i
    refine ⟨(‖B‖ + 1) * ∑ i ∈ Finset.range (k + 1), cTerm i + 1, by positivity, fun z ξ ↦ ?_⟩
    have hfderiv : fderiv ℝ (complexBesselSymbol z : E → ℂ) =
        fun x ↦ B (z * complexBesselSymbol (z - 2) x) (L x) := by
      ext x v; rw [(hasFDerivAt_complexBesselSymbol z x).fderiv]; rfl
    rw [← norm_iteratedFDeriv_fderiv, hfderiv]
    set g : E → ℂ := fun x ↦ z * complexBesselSymbol (z - 2) x
    have hg_sm : ContDiff ℝ ∞ g := contDiff_const.mul (contDiff_complexBesselSymbol (z - 2))
    refine (B.norm_iteratedFDeriv_le_of_bilinear hg_sm L.contDiff ξ (mod_cast le_top)).trans ?_
    have hsum : ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ * ‖iteratedFDeriv ℝ (k - i) L ξ‖ ≤
        (∑ i ∈ Finset.range (k + 1), cTerm i) * (1 + ‖z‖) ^ (k + 1) *
          (1 + ‖ξ‖ ^ 2) ^ ((z.re - ↑(k + 1)) / 2) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hik' : i < k + 1 := Nat.lt_succ_of_le hik
      simp only [cTerm, hik', ↓reduceDIte]
      have hz2 : 1 + ‖z - 2‖ ≤ 3 * (1 + ‖z‖) := by
        have htri := norm_sub_le z (2 : ℂ); norm_num at htri; linarith [norm_nonneg z]
      have hzpow : ‖z‖ * (1 + ‖z - 2‖) ^ i ≤ 3 ^ i * (1 + ‖z‖) ^ (k + 1) :=
        calc ‖z‖ * (1 + ‖z - 2‖) ^ i
            ≤ (1 + ‖z‖) * (3 * (1 + ‖z‖)) ^ i :=
              mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hz2 i)
                (by positivity) (by positivity)
          _ = 3 ^ i * (1 + ‖z‖) ^ (i + 1) := by rw [mul_pow]; ring
          _ ≤ 3 ^ i * (1 + ‖z‖) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.succ_le_succ hik))
                (by positivity)
      have hg_i : ‖iteratedFDeriv ℝ i g ξ‖ ≤
          3 ^ i * C i hik' * (1 + ‖z‖) ^ (k + 1) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2) := by
        change ‖iteratedFDeriv ℝ i (fun x ↦ z • complexBesselSymbol (z - 2) x) ξ‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply'
          ((contDiff_complexBesselSymbol (z - 2)).contDiffAt.of_le (mod_cast le_top)), norm_smul]
        have hih := hC i hik' (z - 2) ξ; simp only [sub_re, re_ofNat] at hih
        have hC_nn := (hC_pos i hik').le
        calc ‖z‖ * ‖iteratedFDeriv ℝ i (complexBesselSymbol (z - 2) : E → ℂ) ξ‖
            ≤ ‖z‖ * (C i hik' * (1 + ‖z - 2‖) ^ i * (1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2)) :=
              mul_le_mul_of_nonneg_left hih (norm_nonneg z)
          _ = C i hik' * (‖z‖ * (1 + ‖z - 2‖) ^ i) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2) := by
              ring
          _ ≤ C i hik' * (3 ^ i * (1 + ‖z‖) ^ (k + 1)) *
                (1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2) := by gcongr
          _ = _ := by ring
      have hL_i : ‖iteratedFDeriv ℝ (k - i) L ξ‖ ≤
          (‖L‖ + 1) * (1 + ‖ξ‖ ^ 2) ^ ((1 - (k - i : ℕ) : ℝ) / 2) :=
        (L.norm_iteratedFDeriv_le_one_add_norm_sq_rpow (k - i) ξ).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have hexp : (1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2) *
            (1 + ‖ξ‖ ^ 2) ^ ((1 - (k - i : ℕ) : ℝ) / 2) =
          (1 + ‖ξ‖ ^ 2) ^ ((z.re - ↑(k + 1)) / 2) := by
        rw [← Real.rpow_add (by positivity), Nat.cast_sub hik, Nat.cast_succ]; congr 1; ring
      have hposC := (hC_pos i hik').le
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ * ‖iteratedFDeriv ℝ (k - i) L ξ‖
          ≤ (k.choose i : ℝ) *
              (3 ^ i * C i hik' * (1 + ‖z‖) ^ (k + 1) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2)) *
              ((‖L‖ + 1) * (1 + ‖ξ‖ ^ 2) ^ ((1 - (k - i : ℕ) : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg_i (Nat.cast_nonneg _)) hL_i
              (norm_nonneg _) (by positivity)
        _ = (k.choose i : ℝ) * (3 ^ i * C i hik') * (‖L‖ + 1) * (1 + ‖z‖) ^ (k + 1) *
              ((1 + ‖ξ‖ ^ 2) ^ ((z.re - 2 - i) / 2) *
                (1 + ‖ξ‖ ^ 2) ^ ((1 - (k - i : ℕ) : ℝ) / 2)) := by ring
        _ = _ := by rw [hexp]
    have hw1 : 0 ≤ (1 + ‖z‖) ^ (k + 1) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - ↑(k + 1)) / 2) := by positivity
    calc ‖B‖ * ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g ξ‖ * ‖iteratedFDeriv ℝ (k - i) L ξ‖
        ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), cTerm i *
            ((1 + ‖z‖) ^ (k + 1) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - ↑(k + 1)) / 2)) := by
          simpa [Finset.sum_mul, mul_assoc] using mul_le_mul_of_nonneg_left hsum (norm_nonneg B)
      _ = (‖B‖ * ∑ i ∈ Finset.range (k + 1), cTerm i) *
            ((1 + ‖z‖) ^ (k + 1) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - ↑(k + 1)) / 2)) := by
          rw [← Finset.sum_mul, ← mul_assoc]
      _ ≤ ((‖B‖ + 1) * ∑ i ∈ Finset.range (k + 1), cTerm i + 1) *
            ((1 + ‖z‖) ^ (k + 1) * (1 + ‖ξ‖ ^ 2) ^ ((z.re - ↑(k + 1)) / 2)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg B]) hw1
      _ = _ := by ring

/-- Every complex Bessel symbol `b_z` has temperate growth. -/
@[fun_prop]
theorem hasTemperateGrowth_complexBesselSymbol (z : ℂ) :
    (complexBesselSymbol z : E → ℂ).HasTemperateGrowth := by
  refine ⟨contDiff_complexBesselSymbol z, fun k ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedFDeriv_complexBesselSymbol_le (E := E) k
  set m : ℕ := Nat.ceil |z.re|
  refine ⟨m, C * (1 + ‖z‖) ^ k, fun ξ ↦
    (hC z ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hle : (z.re - k) / 2 ≤ (m : ℝ) / 2 := by
    have : z.re ≤ (m : ℝ) := (le_abs_self z.re).trans (Nat.le_ceil _)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) hle).trans
    (TauCeti.one_add_norm_sq_rpow_le_one_add_norm_pow ξ m)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- The **complex Bessel potential** `J^z : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F)`. -/
def complexBesselPotential (z : ℂ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F (complexBesselSymbol z)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem complexBesselPotential_def (z : ℂ) :
    complexBesselPotential (E := E) F z = fourierMultiplierCLM F (complexBesselSymbol z) := by rfl

@[simp, grind =]
theorem complexBesselPotential_zero :
    complexBesselPotential (E := E) F 0 = ContinuousLinearMap.id ℂ 𝓢'(E, F) := by
  ext u; simp [complexBesselPotential_def, funext complexBesselSymbol_zero]

@[simp, grind =]
theorem complexBesselPotential_ofReal (s : ℝ) :
    complexBesselPotential (E := E) F (s : ℂ) = besselPotential E F s := by
  rw [complexBesselPotential_def, besselPotential]
  congr 1; exact funext (complexBesselSymbol_ofReal s)

@[simp, grind =]
theorem complexBesselPotential_apply_complexBesselPotential (z₁ z₂ : ℂ) (u : 𝓢'(E, F)) :
    complexBesselPotential F z₁ (complexBesselPotential F z₂ u) =
      complexBesselPotential F (z₁ + z₂) u := by
  rw [complexBesselPotential_def, complexBesselPotential_def, complexBesselPotential_def,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (hasTemperateGrowth_complexBesselSymbol z₂)
      (hasTemperateGrowth_complexBesselSymbol z₁)]
  congr 2; funext ξ; rw [Pi.mul_apply, mul_comm, ← complexBesselSymbol_add]

/-- Composition law `J^{z₁} ∘ J^{z₂} = J^{z₁ + z₂}` for complex Bessel potentials. -/
theorem complexBesselPotential_comp (z₁ z₂ : ℂ) :
    (complexBesselPotential (E := E) F z₁).comp (complexBesselPotential F z₂) =
      complexBesselPotential F (z₁ + z₂) := by
  ext1 u; exact complexBesselPotential_apply_complexBesselPotential z₁ z₂ u

end InnerProduct

end ComplexBessel

end TemperedDistribution

namespace HarmonicAnalysis

open TauCeti

section ImaginaryBessel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Polynomial-in-`|σ|` inhomogeneous Mikhlin bounds for imaginary Bessel symbols `b_{iσ}`.** -/
theorem exists_isInhomMihlinSymbol_complexBesselSymbol_mul_I (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ,
      IsInhomMihlinSymbol N (C * (1 + |σ|) ^ N)
        (TemperedDistribution.complexBesselSymbol (Complex.I * σ) : E → ℂ) := by
  choose Ck hCk_pos hCk using fun k : ℕ ↦
    TemperedDistribution.exists_norm_iteratedFDeriv_complexBesselSymbol_le (E := E) k
  set C : ℝ := ∑ k ∈ Finset.range (N + 1), Ck k * (√2) ^ k + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), Ck k * (√2) ^ k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCk_pos k).le (by positivity)
    linarith
  refine ⟨C, hC_pos, fun σ ↦ ?_⟩
  have h1σ : 1 ≤ 1 + |σ| := by linarith [abs_nonneg σ]
  refine ⟨by positivity, TemperedDistribution.contDiff_complexBesselSymbol _, fun k hk ξ ↦ ?_⟩
  have h := hCk k (Complex.I * σ) ξ
  simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, one_mul, sub_self, zero_sub,
    norm_mul, norm_I, norm_real, Real.norm_eq_abs] at h
  have hbracket : (1 + ‖ξ‖ ^ 2) ^ (-(k : ℝ) / 2) ≤ (√2) ^ k / (1 + ‖ξ‖) ^ k := by
    have h1 : 1 + ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) * √2 := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 - ‖ξ‖)])
    have hpos1 : 0 < 1 + ‖ξ‖ := by positivity
    have hpos2 : 0 < √(1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_div_two_eq_sqrt _ (by positivity),
      Real.rpow_natCast, inv_le_comm₀ (pow_pos hpos2 k) (div_pos (by positivity) (pow_pos hpos1 k)),
      inv_div, div_le_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ hpos1.le h1 k
  have hσ_pow : (1 + |σ|) ^ k ≤ (1 + |σ|) ^ N := pow_le_pow_right₀ h1σ hk
  have hCk_le : Ck k * (√2) ^ k ≤ C := by
    have := Finset.single_le_sum (f := fun j ↦ Ck j * (√2) ^ j)
      (fun j _ ↦ mul_nonneg (hCk_pos j).le (by positivity))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    linarith
  have hCk_nn := (hCk_pos k).le
  calc ‖iteratedFDeriv ℝ k (TemperedDistribution.complexBesselSymbol (Complex.I * σ) : E → ℂ) ξ‖
      ≤ Ck k * (1 + |σ|) ^ k * ((√2) ^ k / (1 + ‖ξ‖) ^ k) :=
        h.trans (mul_le_mul_of_nonneg_left hbracket (by positivity))
    _ = Ck k * (√2) ^ k * (1 + |σ|) ^ k / (1 + ‖ξ‖) ^ k := by ring
    _ ≤ C * (1 + |σ|) ^ N / (1 + ‖ξ‖) ^ k :=
        div_le_div_of_nonneg_right (mul_le_mul hCk_le hσ_pow (by positivity) hC_pos.le)
          (by positivity)

section ImaginaryBesselLp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Purely imaginary Bessel potential `J^{iσ}` on `L^p(E; F)` (`1 < p < ∞`).** -/
def imaginaryBesselLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  mihlinMultiplierLpCLM (N := finrank ℝ E + 1) (by omega) hp hp_top
    ((exists_isInhomMihlinSymbol_complexBesselSymbol_mul_I
      (E := E) (finrank ℝ E + 1)).choose_spec.2 σ).isMihlinSymbol

theorem imaginaryBesselLpCLM_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (σ : ℝ) :
    imaginaryBesselLpCLM (E := E) (F := F) hp hp_top σ =
      mihlinMultiplierLpCLM (N := finrank ℝ E + 1) (by omega) hp hp_top
        ((exists_isInhomMihlinSymbol_complexBesselSymbol_mul_I
          (E := E) (finrank ℝ E + 1)).choose_spec.2 σ).isMihlinSymbol := by rfl

@[simp, grind =]
theorem toTemperedDistribution_imaginaryBesselLpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (σ : ℝ) (f : Lp F p (volume : Measure E)) :
    (imaginaryBesselLpCLM hp hp_top σ f : 𝓢'(E, F)) =
      TemperedDistribution.complexBesselPotential F (Complex.I * σ) (f : 𝓢'(E, F)) := by
  rw [imaginaryBesselLpCLM_def, toTemperedDistribution_mihlinMultiplierLpCLM _ hp hp_top
    (TemperedDistribution.hasTemperateGrowth_complexBesselSymbol _) _,
    TemperedDistribution.complexBesselPotential_def]

@[simp, grind =]
theorem imaginaryBesselLpCLM_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    imaginaryBesselLpCLM (E := E) (F := F) hp hp_top 0 =
      ContinuousLinearMap.id ℂ (Lp F p (volume : Measure E)) := by
  ext1 f; apply LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot; simp

/-- Group law `J^{iσ₁} ∘ J^{iσ₂} = J^{i(σ₁ + σ₂)}` on `L^p(E; F)`. -/
theorem imaginaryBesselLpCLM_comp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (σ₁ σ₂ : ℝ) :
    (imaginaryBesselLpCLM (E := E) (F := F) hp hp_top σ₁).comp
        (imaginaryBesselLpCLM hp hp_top σ₂) =
      imaginaryBesselLpCLM hp hp_top (σ₁ + σ₂) := by
  ext1 f; apply LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot
  simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
    ContinuousLinearMap.comp_apply, toTemperedDistribution_imaginaryBesselLpCLM,
    TemperedDistribution.complexBesselPotential_apply_complexBesselPotential]
  congr 2; push_cast; ring

/-- **Purely imaginary Bessel potential `J^{iσ}` as a continuous linear automorphism of
`L^p(E; F)` (`1 < p < ∞`), with inverse `J^{-iσ}`.** -/
def imaginaryBesselLpEquiv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (σ : ℝ) :
    Lp F p (volume : Measure E) ≃L[ℂ] Lp F p (volume : Measure E) :=
  ContinuousLinearEquiv.equivOfInverse
    (imaginaryBesselLpCLM hp hp_top σ) (imaginaryBesselLpCLM hp hp_top (-σ))
    (fun f ↦ by
      simpa using congrArg (· f) (imaginaryBesselLpCLM_comp (E := E) (F := F) hp hp_top (-σ) σ))
    (fun f ↦ by
      simpa using congrArg (· f) (imaginaryBesselLpCLM_comp (E := E) (F := F) hp hp_top σ (-σ)))

theorem imaginaryBesselLpEquiv_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (σ : ℝ) (f : Lp F p (volume : Measure E)) :
    imaginaryBesselLpEquiv hp hp_top σ f = imaginaryBesselLpCLM hp hp_top σ f := by rfl

@[simp, grind =]
theorem imaginaryBesselLpEquiv_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (σ : ℝ) (f : Lp F p (volume : Measure E)) :
    imaginaryBesselLpEquiv hp hp_top σ f = imaginaryBesselLpCLM hp hp_top σ f := by rfl

@[simp, grind =]
theorem imaginaryBesselLpEquiv_symm_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    (σ : ℝ) (f : Lp F p (volume : Measure E)) :
    (imaginaryBesselLpEquiv hp hp_top σ).symm f = imaginaryBesselLpCLM hp hp_top (-σ) f := by rfl

/-- Explicit degree-`N` polynomial operator norm bound for `J^{iσ}` on `L^p(E; F)`
(`2N > dim E`). -/
theorem exists_norm_imaginaryBesselLpCLM_le_of_lt {N : ℕ} (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ,
      ‖imaginaryBesselLpCLM (E := E) (F := F) hp hp_top σ‖ ≤ C * (1 + |σ|) ^ N := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_mihlinMultiplierLpCLM_le (E := E) (F := F) hN hp hp_top
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_isInhomMihlinSymbol_complexBesselSymbol_mul_I (E := E) N
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun σ ↦ ?_⟩
  have heq : imaginaryBesselLpCLM (E := E) (F := F) hp hp_top σ =
      mihlinMultiplierLpCLM hN hp hp_top (hC₂ σ).isMihlinSymbol := by
    ext1 f; apply LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      toTemperedDistribution_imaginaryBesselLpCLM,
      toTemperedDistribution_mihlinMultiplierLpCLM hN hp hp_top
        (TemperedDistribution.hasTemperateGrowth_complexBesselSymbol _) _,
      TemperedDistribution.complexBesselPotential_def]
  exact heq ▸ (hC₁ (hC₂ σ).isMihlinSymbol).trans_eq (by ring)

/-- **Polynomial operator norm bound for `J^{iσ}` on `L^p(E; F)` (`1 < p < ∞`).** -/
theorem exists_norm_imaginaryBesselLpCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ σ : ℝ,
      ‖imaginaryBesselLpCLM (E := E) (F := F) hp hp_top σ‖ ≤ C * (1 + |σ|) ^ N := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_imaginaryBesselLpCLM_le_of_lt
    (E := E) (F := F) (N := finrank ℝ E + 1) (by omega) hp hp_top
  exact ⟨C, hC_pos, finrank ℝ E + 1, hC⟩

end ImaginaryBesselLp

end ImaginaryBessel

/-! ### 3. Fractional Laplacian, Bundled Riesz Potential, and Sharpness Witnesses -/

section FractionalAndWitnesses

/-- High-frequency fractional Laplacian symbol `(1 - χ ξ) (2π ‖ξ‖) ^ s`. -/
def highFreqFracLapSymbol {E : Type*} [NormedAddCommGroup E] (χ : E → ℝ) (s : ℝ) (ξ : E) : ℂ :=
  (((1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)

theorem highFreqFracLapSymbol_def {E : Type*} [NormedAddCommGroup E] (χ : E → ℝ) (s : ℝ)
    (ξ : E) :
    highFreqFracLapSymbol χ s ξ = (((1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) := by rfl

section FracLapAndRiesz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_isMihlinSymbol_fracLapRatio {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    ∃ A : ℝ, IsMihlinSymbol N A
      (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · refine ⟨‖(1 : ℂ)‖, ?_⟩
    convert isMihlinSymbol_const (E := E) N (1 : ℂ) using 1
    ext ξ; simp
  set p_s : E → ℝ := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ s
  have hp_sm : ContDiffOn ℝ ∞ p_s {0}ᶜ := fun ξ hξ ↦ ContDiffAt.contDiffWithinAt <|
    (contDiffAt_const.mul (contDiffAt_norm ℝ hξ)).rpow_const_of_ne
      (mul_ne_zero (by positivity) (norm_ne_zero_iff.2 hξ))
  have hp_hom : ∀ t : ℝ, 0 < t → ∀ ξ : E, p_s (t • ξ) = t ^ s • p_s ξ := fun t ht ξ ↦ by
    simp only [p_s, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul]
    rw [show 2 * Real.pi * (t * ‖ξ‖) = t * (2 * Real.pi * ‖ξ‖) by ring,
      Real.mul_rpow ht.le (by positivity)]
  have hp_bd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ j p_s ξ‖ ≤ M * ‖ξ‖ ^ (s - j) := fun j ↦ by
    have hc : ContinuousOn (iteratedFDeriv ℝ j p_s) {0}ᶜ :=
      (hp_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top)
        isOpen_compl_singleton.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton).symm
    obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
      (hc.mono fun ξ hξ ↦ ne_zero_of_mem_unit_sphere ⟨ξ, hξ⟩)
    refine ⟨max M₀ 0, le_max_right _ _, fun ξ hξ ↦ ?_⟩
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hθ : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by simp [norm_smul, hn.ne']
    have hscale := norm_iteratedFDeriv_smul_of_homogeneous (j := j) hp_hom hn (x := ‖ξ‖⁻¹ • ξ)
    rw [smul_inv_smul₀ hn.ne'] at hscale; rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM₀ _ hθ).trans (le_max_left _ _)) (by positivity)
  choose M hM0 hM using hp_bd
  set b_s : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-s / 2)
  have hb_sm : ContDiff ℝ ∞ b_s :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity
  choose B hB using fun i : ℕ ↦
    exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (-s / 2) i
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ by simpa using (norm_nonneg _).trans (hB i 0)
  set cK : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M j * B (k - j)
  have hcK0 : ∀ k, 0 ≤ cK k := fun k ↦ Finset.sum_nonneg fun j _ ↦ by
    have := hM0 j; have := hB0 (k - j); positivity
  refine ⟨∑ k ∈ Finset.range (N + 1), cK k, Finset.sum_nonneg fun k _ ↦ hcK0 k,
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hp_sm.mul hb_sm.contDiffOn), fun k hk ξ hξ ↦ ?_⟩
  have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [show (fun y : E ↦ ((p_s y * b_s y : ℝ) : ℂ)) = ⇑Complex.ofRealLI ∘ fun y ↦ p_s y * b_s y
    from rfl, LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
      ((hp_sm.contDiffAt (hU.mem_nhds hξ)).mul hb_sm.contDiffAt) (mod_cast le_top)]
  have hleib := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) hp_sm hb_sm.contDiffOn hU.uniqueDiffOn
    hξ (n := k) (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hξ, smul_eq_mul] at hleib
  refine hleib.trans ((?_ : _ ≤ cK k / ‖ξ‖ ^ k).trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun m _ ↦ hcK0 m) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
    (by positivity)))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hb_le : ‖iteratedFDeriv ℝ (k - j) b_s ξ‖ ≤ B (k - j) * ‖ξ‖ ^ (-s - ↑(k - j)) := by
    refine (hB (k - j) ξ).trans (mul_le_mul_of_nonneg_left ?_ (hB0 _))
    calc (1 + ‖ξ‖ ^ 2) ^ (-s / 2 - ↑(k - j) / 2)
        ≤ (‖ξ‖ ^ 2) ^ (-s / 2 - ↑(k - j) / 2) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn)
          (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (k - j)])
      _ = ‖ξ‖ ^ (-s - ↑(k - j)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; push_cast; ring
  have hpow : ‖ξ‖ ^ (s - j) * ‖ξ‖ ^ (-s - ↑(k - j)) = 1 / ‖ξ‖ ^ k := by
    rw [← Real.rpow_add hn, Nat.cast_sub hjk,
      show s - ↑j + (-s - (↑k - ↑j)) = -(k : ℝ) by ring, Real.rpow_neg hn.le, Real.rpow_natCast,
      one_div]
  calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j p_s ξ‖ * ‖iteratedFDeriv ℝ (k - j) b_s ξ‖
      ≤ (k.choose j : ℝ) * (M j * ‖ξ‖ ^ (s - j)) * (B (k - j) * ‖ξ‖ ^ (-s - ↑(k - j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM j ξ hξ) (Nat.cast_nonneg _)) hb_le
          (norm_nonneg _) (by have := hM0 j; positivity)
    _ = (k.choose j : ℝ) * M j * B (k - j) * (‖ξ‖ ^ (s - j) * ‖ξ‖ ^ (-s - ↑(k - j))) := by ring
    _ = (k.choose j : ℝ) * M j * B (k - j) / ‖ξ‖ ^ k := by rw [hpow]; ring

/-- The high-frequency ratio `(1 - χ ξ) (2π ‖ξ‖)^s (1 + ‖ξ‖^2)^(-s/2)` is an inhomogeneous
Hörmander–Mikhlin symbol of every order `N`. -/
theorem exists_isInhomMihlinSymbol_highFreqFracLapRatio {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) (hχ_one : ∀ᶠ ξ in 𝓝 (0 : E), χ ξ = 1)
    {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    ∃ A : ℝ, IsInhomMihlinSymbol N A (fun ξ : E ↦
      (((1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) := by
  set m₀ : E → ℂ := fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  obtain ⟨A₀, hm₀⟩ := exists_isMihlinSymbol_fracLapRatio (E := E) hs N
  set ψ : E → ℂ := fun ξ ↦ -(χ ξ : ℂ)
  have hψ_sm : ContDiff ℝ ∞ ψ := (Complex.ofRealCLM.contDiff.comp hχ).neg
  have hψ_supp : HasCompactSupport ψ := (hχ_supp.comp_left Complex.ofReal_zero).neg
  obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : E)
  set R' : ℝ := max R 0
  have hR'0 : 0 ≤ R' := le_max_right R 0
  obtain ⟨M, hM0, hM⟩ := hψ_supp.exists_bound_iteratedFDeriv hψ_sm N
  have hψ_inhom : IsInhomMihlinSymbol N (M * (1 + R') ^ N) ψ := by
    refine ⟨by positivity, hψ_sm, fun k hk ξ ↦ ?_⟩
    by_cases hξ : ξ ∈ tsupport ψ
    · have hξR : ‖ξ‖ ≤ R' := (mem_closedBall_zero_iff.1 (hR hξ)).trans (le_max_left R 0)
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul (hM k hk ξ) (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (by positivity) hM0).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) hk) hM0)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hξ (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k h)), norm_zero]
      positivity
  have h1χ : IsInhomMihlinSymbol N (‖(1 : ℂ)‖ + M * (1 + R') ^ N)
      (fun ξ : E ↦ ((1 - χ ξ : ℝ) : ℂ)) := by
    convert (isInhomMihlinSymbol_const (E := E) N (1 : ℂ)).add hψ_inhom using 1
    ext ξ; simp [ψ, sub_eq_add_neg]
  set A₁ : ℝ := ‖(1 : ℂ)‖ + M * (1 + R') ^ N
  have hprod_mih : IsMihlinSymbol N (2 ^ N * A₁ * A₀)
      (fun ξ : E ↦ ((1 - χ ξ : ℝ) : ℂ) * m₀ ξ) := h1χ.isMihlinSymbol.mul hm₀
  have hsmooth : ContDiff ℝ ∞ (fun ξ : E ↦ ((1 - χ ξ : ℝ) : ℂ) * m₀ ξ) := by
    refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
    rcases eq_or_ne ξ 0 with rfl | hξ
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ_one] with y hy; simp [hy]
    · exact hprod_mih.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)
  choose Cb hCb using fun k : ℕ ↦ (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hsmooth.continuous_iteratedFDeriv (m := k) (by simp)).continuousOn
  set Cmax : ℝ := ∑ k ∈ Finset.range (N + 1), max (Cb k) 0 * 2 ^ N + 2 ^ N * (2 ^ N * A₁ * A₀)
  have hp0 := hprod_mih.1
  refine ⟨Cmax, add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity), ?_⟩
  have hfn_eq : (fun ξ : E ↦ (((1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ s *
      (1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) = fun ξ ↦ ((1 - χ ξ : ℝ) : ℂ) * m₀ ξ := by
    ext ξ; simp [m₀, mul_assoc]
  rw [hfn_eq]
  refine ⟨hsmooth, fun k hk ξ ↦ ?_⟩
  rcases le_or_gt ‖ξ‖ 1 with hξ1 | hξ1
  · rw [le_div_iff₀ (by positivity)]
    calc ‖iteratedFDeriv ℝ k (fun y : E ↦ ((1 - χ y : ℝ) : ℂ) * m₀ y) ξ‖ * (1 + ‖ξ‖) ^ k
        ≤ max (Cb k) 0 * 2 ^ N := mul_le_mul
          ((hCb k ξ (mem_closedBall_zero_iff.2 hξ1)).trans (le_max_left _ _))
          ((pow_le_pow_left₀ (by positivity) (by linarith) k).trans
            (pow_le_pow_right₀ one_le_two hk)) (by positivity) (le_max_right _ _)
      _ ≤ Cmax := by
          have hle := Finset.single_le_sum (f := fun j ↦ max (Cb j) 0 * 2 ^ N)
            (fun j _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
          have h2p : 0 ≤ 2 ^ N * (2 ^ N * A₁ * A₀) := by positivity
          linarith
  · have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hξ1)
    have hpos_ξ : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
    calc ‖iteratedFDeriv ℝ k (fun y : E ↦ ((1 - χ y : ℝ) : ℂ) * m₀ y) ξ‖
        ≤ (2 ^ N * A₁ * A₀) / ‖ξ‖ ^ k := hprod_mih.2.2 k hk ξ hξ0
      _ = 2 ^ k * (2 ^ N * A₁ * A₀) / (2 * ‖ξ‖) ^ k := by rw [mul_pow]; field_simp
      _ ≤ 2 ^ N * (2 ^ N * A₁ * A₀) / (1 + ‖ξ‖) ^ k :=
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hp0)
            (pow_pos (mul_pos two_pos hpos_ξ) k).le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) k))
      _ ≤ Cmax / (1 + ‖ξ‖) ^ k := div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)

variable [MeasurableSpace E] [BorelSpace E]

/-- **High-frequency fractional Laplacian `H^{s, p}(E, F) →L[ℂ] L^p(E; F)`** (`s ≥ 0`,
`1 < p < ∞`) with symbol `(1 - χ ξ) (2π ‖ξ‖) ^ s`. -/
def highFreqFracLapCLM [Nontrivial E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_one : ∀ᶠ ξ in 𝓝 (0 : E), χ ξ = 1) {s : ℝ} (hs : 0 ≤ s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) : H^{s, p}(E, F) →L[ℂ] Lp F p (volume : Measure E) :=
  mihlinMultiplierLpCLM (N := finrank ℝ E + 1) (by omega) hp hp_top
    (exists_isInhomMihlinSymbol_highFreqFracLapRatio hχ hχ_supp hχ_one hs
      (finrank ℝ E + 1)).choose_spec.isMihlinSymbol ∘L
    (BesselPotentialSpace.toLpₗᵢ E F s p).toContinuousLinearEquiv.toContinuousLinearMap

theorem highFreqFracLapCLM_def [Nontrivial E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_one : ∀ᶠ ξ in 𝓝 (0 : E), χ ξ = 1) {s : ℝ} (hs : 0 ≤ s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    highFreqFracLapCLM (F := F) hχ hχ_supp hχ_one hs hp hp_top =
      mihlinMultiplierLpCLM (N := finrank ℝ E + 1) (by omega) hp hp_top
        (exists_isInhomMihlinSymbol_highFreqFracLapRatio hχ hχ_supp hχ_one hs
          (finrank ℝ E + 1)).choose_spec.isMihlinSymbol ∘L
        (BesselPotentialSpace.toLpₗᵢ E F s p).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- `highFreqFracLapCLM` agrees on tempered distributions with the Fourier multiplier of
`highFreqFracLapSymbol χ s`. -/
theorem toTemperedDistribution_highFreqFracLapCLM [Nontrivial E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ_supp : HasCompactSupport χ) (hχ_one : ∀ᶠ ξ in 𝓝 (0 : E), χ ξ = 1) {s : ℝ} (hs : 0 ≤ s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (u : H^{s, p}(E, F)) :
    (highFreqFracLapCLM hχ hχ_supp hχ_one hs hp hp_top u : 𝓢'(E, F)) =
      TemperedDistribution.fourierMultiplierCLM F (highFreqFracLapSymbol χ s) u.toDistr := by
  have htemp := hasTemperateGrowth_of_forall_isInhomMihlinSymbol
    (exists_isInhomMihlinSymbol_highFreqFracLapRatio hχ hχ_supp hχ_one hs)
  rw [highFreqFracLapCLM_def, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    BesselPotentialSpace.toLpₗᵢ_apply]
  rw [toTemperedDistribution_mihlinMultiplierLpCLM _ hp hp_top htemp _,
    ← u.bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) htemp]
  congr 2; funext ξ
  simp only [Pi.mul_apply, highFreqFracLapSymbol_def, ← Complex.ofReal_mul]
  congr 1
  have hcancel : (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, add_neg_cancel, Real.rpow_zero]
  linear_combination (1 - χ ξ) * (2 * Real.pi * ‖ξ‖) ^ s * hcancel

/-- **Whole-space Schwartz fractional Laplacian `L^p` bound** (`s ≥ 0`, `1 < p < ∞`):
`‖𝓕⁻ ((2π ‖·‖)^s 𝓕 f)‖_{L^p} ≤ C ‖f‖_{H^{s, p}}`. -/
theorem exists_norm_fourierInv_fracLap_le [Nontrivial E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {s : ℝ} (hs : 0 ≤ s) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓢(E, F),
      MemLp (𝓕⁻ (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • 𝓕 f ξ)) p volume ∧
        (eLpNorm (𝓕⁻ (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • 𝓕 f ξ))
          p volume).toReal ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖ := by
  set N₀ : ℕ := finrank ℝ E + 1
  obtain ⟨A, hm⟩ := exists_isMihlinSymbol_fracLapRatio (E := E) hs N₀
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_mihlinMultiplierLpCLM_le (E := E) (F := F) (N := N₀) (by omega) hp hp_top
  refine ⟨C₀ * A + 1, by have := hm.1; positivity, fun f ↦ ?_⟩
  set gS : 𝓢(E, F) :=
    SchwartzMap.fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f
  set u₂ : Lp F 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM F (hm.memLp_top.toLp _) (gS.toLp 2 volume)
  set uₚ : Lp F p (volume : Measure E) :=
    mihlinMultiplierLpCLM (N := N₀) (by omega) hp hp_top hm (gS.toLp p volume)
  have hu_eq : (uₚ : E → F) =ᵐ[volume] u₂ :=
    coeFn_mihlinMultiplierLpCLM_toLp (N := N₀) (by omega) hp hp_top hm gS
  set h : E → F := fun ξ ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) • 𝓕 f ξ
  have hh_int : Integrable h volume := by
    have hmeas : AEStronglyMeasurable h volume :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_norm).rpow_const
        fun _ ↦ Or.inr hs)).aestronglyMeasurable.smul (𝓕 f).continuous.aestronglyMeasurable
    refine ((memLp_one_iff_integrable.1
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s f 1)).norm.const_mul
        ((2 * Real.pi) ^ s)).mono' hmeas (.of_forall fun ξ ↦ ?_)
    simp only [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
      0 ≤ (2 * Real.pi * ‖ξ‖) ^ s), Real.norm_of_nonneg (by positivity :
      0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2))]
    rw [Real.mul_rpow (by positivity) (norm_nonneg ξ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (by positivity)
    calc ‖ξ‖ ^ s = (‖ξ‖ ^ 2) ^ (s / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]; congr 1; push_cast; ring
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (div_nonneg hs zero_le_two)
  have hh_mem1 : MemLp h 1 volume := memLp_one_iff_integrable.2 hh_int
  have hfu₂_ae : ((𝓕 u₂ : Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume] h := by
    rw [show u₂ = Lp.fourierMultiplierCLM F (hm.memLp_top.toLp _) (gS.toLp 2 volume) from rfl,
      Lp.fourier_fourierMultiplierCLM]
    have hfgS : 𝓕 (gS.toLp 2 volume) =
        (SchwartzMap.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (𝓕 f)).toLp 2 volume := by
      rw [SchwartzMap.toLp_fourier_eq]
      congr 1
      change 𝓕 (SchwartzMap.fourierMultiplierCLM F _ f) = _
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    rw [hfgS]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.memLp_top.toLp _)
        ((SchwartzMap.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (𝓕 f)).toLp 2 volume),
      hm.memLp_top.coeFn_toLp,
      (SchwartzMap.smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 f)).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃
    rw [h₁, Pi.smul_apply', h₂, h₃, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
      smul_smul, ← Complex.ofReal_mul]
    have hcancel : (1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
    simp only [h]; congr 1; congr 1
    linear_combination (2 * Real.pi * ‖ξ‖) ^ s * hcancel
  have hfu₂_distr : 𝓕 (u₂ : 𝓢'(E, F)) = (hh_mem1.toLp h : 𝓢'(E, F)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    ext ψ; simp only [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae ((hfu₂_ae.trans hh_mem1.coeFn_toLp.symm).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  have hu₂_inv : (u₂ : E → F) =ᵐ[volume] 𝓕⁻ h :=
    (Lp.ae_eq_fourierInv_of_fourier_eq hfu₂_distr).trans <| .of_forall fun x ↦
      Real.fourierInv_congr_ae hh_mem1.coeFn_toLp x
  have huₚ_inv : (uₚ : E → F) =ᵐ[volume] 𝓕⁻ h := hu_eq.trans hu₂_inv
  refine ⟨(Lp.memLp uₚ).ae_eq huₚ_inv, ?_⟩
  rw [← eLpNorm_congr_ae huₚ_inv, ← Lp.norm_def]
  have hgS_norm : ‖gS.toLp p (volume : Measure E)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖ := by
    rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  calc ‖uₚ‖ ≤ ‖mihlinMultiplierLpCLM (E := E) (F := F) (N := N₀) (by omega) hp hp_top hm‖ *
        ‖gS.toLp p (volume : Measure E)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C₀ * A + 1) * ‖SchwartzMap.toBesselPotentialSpaceCLM s p f‖ := by
        rw [hgS_norm]
        exact mul_le_mul_of_nonneg_right ((hC₀ hm).trans (by linarith)) (norm_nonneg _)

/-! #### Bundled Hardy–Littlewood–Sobolev Riesz Potential -/

/-- **Bundled Hardy–Littlewood–Sobolev Riesz potential**
`I_α : Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ q (volume : Measure E)` for `0 < α < dim E`,
`1 < p`, `q < ∞`, and `1 / q = 1 / p - α / dim E`. -/
def rieszPotentialLpCLM {α : ℝ} (hα : 0 < α) (hαd : α < finrank ℝ E) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hq_top : q ≠ ⊤)
    (hpq : 1 / q.toReal = 1 / p.toReal - α / finrank ℝ E) :
    Lp ℂ p (volume : Measure E) →L[ℂ] Lp ℂ q (volume : Measure E) := by
  have hd_pos : 0 < (finrank ℝ E : ℝ) := hα.trans hαd
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact_mod_cast hd_pos)
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq_top
  have hp_inv_pos : 0 < 1 / p.toReal := by
    have : 0 < α / finrank ℝ E := div_pos hα hd_pos
    linarith [one_div_pos.2 hq_pos]
  have hp_top : p ≠ ⊤ := fun h ↦ by simp [h] at hp_inv_pos
  set p₀ : ℝ≥0 := p.toNNReal
  set q₀ : ℝ≥0 := q.toNNReal
  have hp₀_coe : (p₀ : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hq₀_coe : (q₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
  have hp₀ : 1 < p₀ := by exact_mod_cast hp₀_coe.symm ▸ hp
  have hpq₀ : (q₀ : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - α / finrank ℝ E := by
    rw [← hq₀_coe, ← hp₀_coe] at hpq
    simpa [one_div] using hpq
  let rawOp : (E → ℂ) → E → ℂ := fun g x ↦ ∫ y : E, ‖x - y‖ ^ (α - finrank ℝ E) • g y
  have hmem : ∀ f : Lp ℂ p (volume : Measure E), MemLp (rawOp f) q volume := fun f ↦ by
    obtain ⟨C, hC⟩ :=
      exists_eLpNorm_integral_norm_sub_rpow_smul_le (G := ℂ) (volume : Measure E) hα hp₀ hpq₀
    rw [hp₀_coe, hq₀_coe] at hC
    exact (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp f).eLpNorm_lt_top)
  have hfin_ae : ∀ f : Lp ℂ p (volume : Measure E),
      ∀ᵐ x ∂(volume : Measure E), rieszPotential volume α f x ≠ ⊤ := fun f ↦ by
    obtain ⟨CR, hCR⟩ :=
      exists_eLpNorm_rieszPotential_le (F := ℂ) (volume : Measure E) hα hp₀ hpq₀
    rw [hp₀_coe, hq₀_coe] at hCR
    have hne : eLpNorm (rieszPotential volume α f) q volume ≠ ⊤ :=
      ((hCR f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp f).eLpNorm_lt_top)).ne
    exact (ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le Fact.out).ne' hne).mono
      fun _ h ↦ h.ne
  have hint_at : ∀ (f : Lp ℂ p (volume : Measure E)) {x : E},
      rieszPotential volume α f x ≠ ⊤ →
        Integrable (fun y : E ↦ ‖x - y‖ ^ (α - finrank ℝ E) • f y) volume := by
    intro f x hx
    have hkm : Measurable fun y : E ↦ ‖x - y‖ ^ (α - finrank ℝ E) := by fun_prop
    refine ⟨hkm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    rw [rieszPotential_def] at hx
    refine (lintegral_mono fun y ↦ ?_).trans_lt hx.lt_top
    rw [eNorm_smul]
    gcongr
    rw [← eNorm_norm (x - y)]
    rcases (norm_nonneg (x - y)).eq_or_lt with h | h
    · rw [← h, eNorm_zero, ENNReal.zero_rpow_of_neg (by linarith)]
      exact le_top
    · rw [Real.eNorm_of_nonneg (by positivity), Real.eNorm_of_nonneg h.le,
        ENNReal.ofReal_rpow_of_pos h]
  exact LinearMap.mkContinuousOfExistsBound
    { toFun f := (hmem f).toLp (rawOp f)
      map_add' f₁ f₂ := Lp.ext <| by
        filter_upwards [(hmem (f₁ + f₂)).coeFn_toLp, (hmem f₁).coeFn_toLp, (hmem f₂).coeFn_toLp,
          Lp.coeFn_add ((hmem f₁).toLp _) ((hmem f₂).toLp _), hfin_ae f₁, hfin_ae f₂]
          with x h₁₂ h₁ h₂ hadd hx₁ hx₂
        rw [h₁₂, hadd, Pi.add_apply, h₁, h₂]
        have hcongr : rawOp (f₁ + f₂ : Lp ℂ p volume) x =
            ∫ y, (‖x - y‖ ^ (α - finrank ℝ E) • f₁ y + ‖x - y‖ ^ (α - finrank ℝ E) • f₂ y) :=
          integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun y hy ↦ by
            dsimp only; rw [hy, Pi.add_apply, smul_add])
        rw [hcongr, integral_add (hint_at f₁ hx₁) (hint_at f₂ hx₂)]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _)] with x hcf hf hsm
        rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, hf]
        have hcongr : rawOp (c • f : Lp ℂ p volume) x =
            ∫ y, c • (‖x - y‖ ^ (α - finrank ℝ E) • f y) :=
          integral_congr_ae ((Lp.coeFn_smul c f).mono fun y hy ↦ by
            dsimp only; rw [hy, Pi.smul_apply, smul_comm])
        rw [hcongr, integral_smul] } <| by
      obtain ⟨C, hC⟩ :=
        exists_eLpNorm_integral_norm_sub_rpow_smul_le (G := ℂ) (volume : Measure E) hα hp₀ hpq₀
      rw [hp₀_coe, hq₀_coe] at hC
      refine ⟨(C : ℝ), fun f ↦ ?_⟩
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      calc (eLpNorm (rawOp f) q volume).toReal
          ≤ ((C : ℝ≥0∞) * eLpNorm f p volume).toReal := ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp f).eLpNorm_ne_top) (hC f)
        _ = (C : ℝ) * (eLpNorm f p volume).toReal := by simp [ENNReal.toReal_mul]

/-- `rieszPotentialLpCLM` agrees almost everywhere with the spatial Riesz potential integral. -/
theorem coeFn_rieszPotentialLpCLM {α : ℝ} (hα : 0 < α) (hαd : α < finrank ℝ E) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hq_top : q ≠ ⊤)
    (hpq : 1 / q.toReal = 1 / p.toReal - α / finrank ℝ E) (f : Lp ℂ p (volume : Measure E)) :
    (rieszPotentialLpCLM hα hαd hp hq_top hpq f : E → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : E, ‖x - y‖ ^ (α - finrank ℝ E) • f y := by
  unfold rieszPotentialLpCLM
  dsimp only [LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Pointwise extended-norm domination by `TauCeti.rieszPotential`. -/
theorem enorm_rieszPotentialLpCLM_le_rieszPotential {α : ℝ} (hα : 0 < α) (hαd : α < finrank ℝ E)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hq_top : q ≠ ⊤)
    (hpq : 1 / q.toReal = 1 / p.toReal - α / finrank ℝ E) (f : Lp ℂ p (volume : Measure E)) :
    ∀ᵐ x ∂(volume : Measure E),
      ‖rieszPotentialLpCLM hα hαd hp hq_top hpq f x‖ₑ ≤ rieszPotential volume α f x :=
  (coeFn_rieszPotentialLpCLM hα hαd hp hq_top hpq f).mono fun x hx ↦ by
    rw [hx]; exact enorm_integral_norm_sub_rpow_smul_le_rieszPotential volume α f x

/-! #### Directional Riesz Witnesses and $L^1(\mathbb{R})$ Sharpness of the Hilbert Symbol -/

/-- For `v ≠ 0` and `1 < p < ∞`, the `L^p` multiplier of `rieszSymbol v` is nonzero. -/
theorem mihlinMultiplierLpCLM_rieszSymbol_ne_zero [Nontrivial E] {v : E} (hv : v ≠ 0) {N : ℕ}
    (hN : finrank ℝ E < 2 * N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {A : ℝ}
    (hm : IsMihlinSymbol N A (rieszSymbol v)) :
    mihlinMultiplierLpCLM (F := ℂ) hN hp hp_top hm ≠ 0 := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  let b : ContDiffBump v := ⟨‖v‖ / 4, ‖v‖ / 2, by positivity, by linarith⟩
  let g : 𝓢(E, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hg_coe : ∀ ξ, g ξ = (b ξ : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun (b.hasCompactSupport.comp_left Complex.ofReal_zero) _
  let φ : 𝓢(E, ℂ) := 𝓕⁻ g
  intro hzero
  have hφ0 : mihlinMultiplierLpCLM (F := ℂ) hN hp hp_top hm (φ.toLp p volume) = 0 := by
    rw [hzero]; simp
  have hφ0_ae :
      (mihlinMultiplierLpCLM (F := ℂ) hN hp hp_top hm (φ.toLp p volume) : E → ℂ) =ᵐ[volume]
        (0 : Lp ℂ 2 (volume : Measure E)) := by
    rw [hφ0]
    exact (Lp.coeFn_zero ℂ p (volume : Measure E)).trans
      (Lp.coeFn_zero ℂ 2 (volume : Measure E)).symm
  have hu2_zero : Lp.fourierMultiplierCLM ℂ (hm.memLp_top.toLp (rieszSymbol v))
      (φ.toLp 2 volume) = 0 := Lp.ext <|
    (coeFn_mihlinMultiplierLpCLM_toLp hN hp hp_top hm φ).symm.trans hφ0_ae
  have hf_zero : (hm.memLp_top.toLp (rieszSymbol v) • 𝓕 (φ.toLp 2 volume) :
      Lp ℂ 2 (volume : Measure E)) = 0 := by
    simpa [hu2_zero] using (Lp.fourier_fourierMultiplierCLM (F := ℂ)
      (hm.memLp_top.toLp (rieszSymbol v)) (φ.toLp 2 volume)).symm
  have hfg : 𝓕 (φ.toLp 2 volume) = g.toLp 2 volume := by
    rw [SchwartzMap.toLp_fourier_eq]
    congr 1; exact FourierTransform.fourier_fourierInv_eq g
  rw [hfg] at hf_zero
  have hae0 : ∀ᵐ ξ ∂(volume : Measure E), rieszSymbol v ξ * g ξ = 0 := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.memLp_top.toLp (rieszSymbol v)) (g.toLp 2 volume),
      hm.memLp_top.coeFn_toLp, g.coeFn_toLp 2 volume,
      hf_zero ▸ Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ h₁ h₂ h₃ h₄
    simpa [h₁, h₂, h₃] using h₄
  set U : Set E := {ξ ∈ ({0}ᶜ : Set E) | rieszSymbol v ξ * g ξ ≠ 0}
  have hU_open : IsOpen U := ((contDiffOn_rieszSymbol v).continuousOn.mul
    g.continuous.continuousOn).isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hvU : v ∈ U := by
    refine ⟨hv, mul_ne_zero ?_ ?_⟩
    · rw [rieszSymbol_apply, real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hvn.ne']
      exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hvn.ne')
    · rw [hg_coe, b.one_of_mem_closedBall (mem_closedBall_self (by positivity))]; exact one_ne_zero
  exact hU_open.measure_ne_zero volume ⟨v, hvU⟩
    (measure_mono_null (fun ξ hξ ↦ hξ.2) (ae_iff.1 hae0))

end FracLapAndRiesz

section RieszSymbolWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every direction `v : E` on a proper inner product space, `rieszSymbol v` belongs to
`IsMihlinSymbol` of every order `N`. -/
theorem exists_isMihlinSymbol_rieszSymbol [ProperSpace E] (v : E) (N : ℕ) :
    ∃ A : ℝ, IsMihlinSymbol N A (rieszSymbol v) :=
  exists_isMihlinSymbol_of_smul_eq (contDiffOn_rieszSymbol v)
    (fun _ ht ξ _ ↦ rieszSymbol_smul_right ht v ξ) N

/-- For `v ≠ 0`, `rieszSymbol v` is not continuous at `0`, hence not an inhomogeneous Mikhlin
symbol of any order. -/
theorem not_continuousAt_rieszSymbol_zero {v : E} (hv : v ≠ 0) :
    ¬ ContinuousAt (rieszSymbol v) 0 := by
  intro hcont
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ) • v) atTop (𝓝 (0 : E)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  have hlim := (hcont.tendsto.comp htend).congr fun n ↦ by
    simpa [Function.comp_apply] using rieszSymbol_smul_right (by positivity : 0 < (n + 1 : ℝ)⁻¹) v v
  rw [rieszSymbol_zero_right] at hlim
  have hval : rieszSymbol v v = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [rieszSymbol_apply, real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _
    (norm_ne_zero_iff.2 hv)] at hval
  exact hv (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hval).resolve_left
    (neg_ne_zero.2 Complex.I_ne_zero))))

end RieszSymbolWitnesses

/-- On `E = ℝ`, `rieszSymbol 1` is the classical Hilbert symbol `-i sign ξ`. -/
theorem rieszSymbol_one_real (ξ : ℝ) :
    rieszSymbol (1 : ℝ) ξ = -Complex.I * (SignType.sign ξ : ℂ) := by
  rw [rieszSymbol_apply]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
  rcases lt_trichotomy ξ 0 with h | rfl | h
  · rw [sign_neg h, abs_of_neg h, one_mul, div_neg_self h.ne, SignType.coe_neg_one]; push_cast; ring
  · simp
  · rw [sign_pos h, abs_of_pos h, one_mul, div_self h.ne', SignType.coe_one]; push_cast; ring

/-- There exists `φ ∈ 𝓢(ℝ, ℂ)` whose Hilbert multiplier image `rieszTransform ℂ 1 (φ.toLp 2)` is
not integrable on `ℝ`. -/
theorem exists_schwartz_not_integrable_rieszTransform_real :
    ∃ φ : 𝓢(ℝ, ℂ), ¬ Integrable (rieszTransform ℂ (1 : ℝ) (φ.toLp 2 volume)) volume := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hφ_coe : ∀ x, φ x = (b x : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun (b.hasCompactSupport.comp_left Complex.ofReal_zero) _
  refine ⟨φ, fun hint ↦ ?_⟩
  have hsupp : ∀ᵐ y ∂(volume : Measure ℝ), y ∉ Icc (-1 : ℝ) 1 → (φ.toLp 2 volume : ℝ → ℂ) y = 0 :=
    (φ.coeFn_toLp 2 volume).mono fun y hy hnot ↦ by
      rw [hy, hφ_coe, b.zero_of_le_dist]
      · simp
      · rw [Real.dist_0_eq_abs]
        exact le_of_not_gt fun hlt ↦ hnot (abs_le.1 hlt.le)
  have hconst : rieszConst ℝ = 1 / Real.pi := by
    rw [rieszConst_def, Module.finrank_self]; norm_num [Real.Gamma_one]
  have hrep := ae_rieszTransform_eq_integral (E := ℝ) (F := ℂ) (1 : ℝ) (φ.toLp 2 volume)
    isCompact_Icc hsupp
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi (2 : ℝ))),
      ‖(2 * Real.pi)⁻¹ * x ^ (-1 : ℝ)‖ ≤
        ‖(rieszTransform ℂ (1 : ℝ) (φ.toLp 2 volume) : ℝ → ℂ) x‖ := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hrep] with x hx hx2
    have hx_gt2 : 2 < x := hx2
    have hx_not : x ∉ Icc (-1 : ℝ) 1 := fun h ↦ by linarith [h.2]
    rw [hx hx_not, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by linarith) _)), Real.rpow_neg_one]
    have hker_pos : ∀ y ∈ Icc (-1 : ℝ) 1,
        rieszKernel (1 : ℝ) (x - y) = 1 / (Real.pi * (x - y)) := fun y hy ↦ by
      have hxy : 0 < x - y := by linarith [hy.2]
      rw [rieszKernel_apply, hconst, Module.finrank_self]
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_of_pos hxy]
      field_simp
    have hcont_ker : ContinuousOn (fun y : ℝ ↦ rieszKernel (1 : ℝ) (x - y)) (Icc (-1) 1) :=
      ContinuousOn.congr (ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        fun y hy ↦ mul_ne_zero Real.pi_ne_zero (by change x - y ≠ 0; linarith [hy.2]))
        fun y hy ↦ hker_pos y hy
    have hsupp_b : Function.support (fun y : ℝ ↦ rieszKernel (1 : ℝ) (x - y) * b y) ⊆
        Icc (-1) 1 := fun y hy ↦ by
      by_contra hnot
      have hb0 : b y = 0 := b.zero_of_le_dist (by
        rw [Real.dist_0_eq_abs]; exact le_of_not_gt fun hlt ↦ hnot (abs_le.1 hlt.le))
      exact hy (by simp [hb0])
    have hint_real : Integrable (fun y : ℝ ↦ rieszKernel (1 : ℝ) (x - y) * b y) volume :=
      (integrableOn_iff_integrable_of_support_subset hsupp_b).1
        ((hcont_ker.mul b.continuous.continuousOn).integrableOn_compact isCompact_Icc)
    have hreal_int : (∫ y : ℝ, rieszKernel (1 : ℝ) (x - y) • (φ.toLp 2 volume : ℝ → ℂ) y) =
        (((∫ y : ℝ, rieszKernel (1 : ℝ) (x - y) * b y) : ℝ) : ℂ) := by
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_real]
      refine integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun y hy ↦ ?_)
      simp [hy, hφ_coe, Complex.real_smul]
    have hker_nn : ∀ y : ℝ, 0 ≤ rieszKernel (1 : ℝ) (x - y) * b y := fun y ↦ by
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · rw [hker_pos y hy]
        have := b.nonneg' y
        have : 0 < x - y := by linarith [hy.2]
        positivity
      · have hb0 : b y = 0 := b.zero_of_le_dist (by
          rw [Real.dist_0_eq_abs]; exact le_of_not_gt fun hlt ↦ hy (abs_le.1 hlt.le))
        simp [hb0]
    rw [hreal_int, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hker_nn)]
    have hset : (∫ y in Icc (-1 / 2 : ℝ) (1 / 2), rieszKernel (1 : ℝ) (x - y) * b y) ≤
        ∫ y : ℝ, rieszKernel (1 : ℝ) (x - y) * b y :=
      setIntegral_le_integral hint_real (.of_forall hker_nn)
    have hlow : (2 * Real.pi)⁻¹ * x⁻¹ ≤
        ∫ y in Icc (-1 / 2 : ℝ) (1 / 2), rieszKernel (1 : ℝ) (x - y) * b y := by
      have hsub : ∀ᵐ y ∂(volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))),
          (2 * Real.pi)⁻¹ * x⁻¹ ≤ rieszKernel (1 : ℝ) (x - y) * b y := by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine .of_forall fun y hy ↦ ?_
        have hy1 : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hb1 : b y = 1 := b.one_of_mem_closedBall (by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
          exact abs_le.2 ⟨by dsimp [b]; linarith [hy.1], by dsimp [b]; linarith [hy.2]⟩)
        rw [hker_pos y hy1, hb1, mul_one, one_div, ← mul_inv]
        exact inv_anti₀ (mul_pos Real.pi_pos (by linarith [hy.2]))
          (by nlinarith [hy.1, hx_gt2, Real.pi_pos])
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 * Real.pi)⁻¹ * x⁻¹) (Icc (-1 / 2) (1 / 2)) :=
        integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      have hle := setIntegral_mono_ae_restrict hconst_int (hint_real.integrableOn) hsub
      have hval : (∫ _ in Icc (-1 / 2 : ℝ) (1 / 2), (2 * Real.pi)⁻¹ * x⁻¹) =
          (2 * Real.pi)⁻¹ * x⁻¹ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
      linarith
    exact hlow.trans hset
  have hint_ioi : Integrable (rieszTransform ℂ (1 : ℝ) (φ.toLp 2 volume))
      (volume.restrict (Ioi (2 : ℝ))) := hint.integrableOn
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * x ^ (-1 : ℝ)) (Ioi 2) volume :=
    hint_ioi.mono
      ((continuousOn_const.mul (continuousOn_id.rpow_const
        fun x hx ↦ Or.inl (by change x ≠ 0; linarith [mem_Ioi.1 hx]))).aestronglyMeasurable
        measurableSet_Ioi)
      hbound
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 2) (s := -1) le_rfl <|
    (hint_rpow.const_mul (2 * Real.pi)).congr (.of_forall fun x ↦ by
      dsimp only
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul])

/-- At `p = 1` on `ℝ`, the Hilbert symbol `-i sign ξ` does not extend to any bounded operator
`Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ)` agreeing with `rieszTransform`
on Schwartz functions. -/
theorem not_exists_hilbertMultiplierL1CLM :
    ¬ ∃ T : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] Lp ℂ 1 (volume : Measure ℝ),
      ∀ φ : 𝓢(ℝ, ℂ), (T (φ.toLp 1 volume) : ℝ → ℂ) =ᵐ[volume]
        rieszTransform ℂ (1 : ℝ) (φ.toLp 2 volume) := by
  rintro ⟨T, hT⟩
  obtain ⟨φ, hφ⟩ := exists_schwartz_not_integrable_rieszTransform_real
  exact hφ ((L1.integrable_coeFn (T (φ.toLp 1 volume))).congr (hT φ))

end FractionalAndWitnesses

end HarmonicAnalysis
