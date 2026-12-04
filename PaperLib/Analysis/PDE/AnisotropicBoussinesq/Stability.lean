module

public import PaperLib.Analysis.PDE.AnisotropicBoussinesq.BoussinesqSystem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Anisotropic Boussinesq Stratified Shears and Sharpness Counterexamples

This module establishes exact stationary shear solutions and hypothesis-sharpness counterexamples
for the two-dimensional anisotropic Boussinesq perturbation equations on `𝕋² = [0, 2π]²`:

1. **Exact stationary stratified shear flows (under standard Lean axioms)**:
   any real-valued horizontally uniform field `f ∈ H²(𝕋²)` (`horizMean twoPiBox 2 f = f`)
   generates an exact global stationary shear solution `stratifiedShear f = (f(x₂), 0)` with
   `θ ≡ 0` and `p ≡ 0` for arbitrary `ν, η ∈ ℝ`, satisfying all uniform `H²` and dissipation
   bounds whenever `‖f‖ ≤ CStar * ε` (`stratifiedShear_isGlobalSol`,
   `stratifiedShear_hasUniformBounds`), illustrated on the concrete sine shear mode `c * sin x₂`
   (`stratifiedShear_witness_sin_one`).
2. **Unconditional zero-equilibrium uniqueness (under standard Lean axioms)**:
   `zero_init_satisfies_globalStability_unique` verifies directly from energy monotonicity that
   `(0, 0)` admits `(0, 0)` as its unique global perturbation solution for all `ν ≥ 0`, `η ≥ 0`.
3. **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
   * `sharpness_nonzero_mean_oscillating_sol`: without `IsZeroMean θ₀`, arbitrarily small initial
     perturbations `(0, ε / (2π))` produce exact nonlinear solutions rotating with period `2π` that
     do not decay to `0` even when `ν > 0` and `η > 0`.
   * `sharpness_zero_nu_oscillating_sol`: at `ν = 0` and any `η : ℝ` (including `η > 0`), for
     any `δ ≠ 0`, the zero-mean divergence-free mode `u = (0, δ sin t cos x₁)`,
     `θ = δ cos t cos x₁` fails both `u₂, θ → 0` and integrability of `‖∂₁ Q₀ θ‖_{L²}²` on
     `[0, ∞)`.
   * `sharpness_zero_eta_stationary_sol`: at `η = 0` and any `ν : ℝ` (including `ν > 0`), for any
     `δ ≠ 0`, the zero-mean stationary balance `u ≡ 0`, `θ = δ cos x₂`, `p = δ sin x₂` satisfies
     all admissibility conditions yet fails `θ(t) → 0`.

## Main declarations

* Stationary shears & zero uniqueness:
  `PaperLib.AnisotropicBoussinesq.stratifiedShear`,
  `PaperLib.AnisotropicBoussinesq.stratifiedShear_isAdmissible`,
  `PaperLib.AnisotropicBoussinesq.stratifiedShear_isGlobalSol`,
  `PaperLib.AnisotropicBoussinesq.stratifiedShear_hasUniformBounds`,
  `PaperLib.AnisotropicBoussinesq.stratifiedShear_witness_sin_one`,
  `PaperLib.AnisotropicBoussinesq.zero_init_satisfies_globalStability_unique`.
* Sharpness counterexamples:
  `PaperLib.AnisotropicBoussinesq.sharpness_nonzero_mean_oscillating_sol`,
  `PaperLib.AnisotropicBoussinesq.sharpness_zero_nu_oscillating_sol`,
  `PaperLib.AnisotropicBoussinesq.sharpness_zero_eta_stationary_sol`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.AnisotropicBoussinesq

open _root_.PeriodicBox PaperLib.PeriodicBox

/-! ### 1. Exact Stationary Stratified Shear Flows and Zero Uniqueness -/

section StratifiedShears

private lemma memLp_top_const' {E : Type*} [NormedAddCommGroup E] (c : E) :
    MemLp (fun _ : ℝ ↦ c) ∞ (volume.restrict (Ici 0)) :=
  memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (Eventually.of_forall fun _ ↦ le_rfl)

private lemma isReal_pair_single (s : ℝ) (k : Fin 2 → ℤ) (a : ℂ) :
    IsReal (a • single twoPiBox s k 1 + (starRingEnd ℂ a) • single twoPiBox s (-k) 1) := by
  rw [isReal_def]
  ext m
  simp only [conj_coeff, add_coeff, smul_coeff, single_coeff, map_add, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h1 : (-m = k) ↔ (m = -k) := neg_eq_iff_eq_neg
  have h2 : (-m = -k) ↔ (m = k) := neg_inj
  simp only [h1, h2]
  rw [add_comm]
  congr 1
  · by_cases hm : m = -k <;> simp [hm]
  · by_cases hm : m = k <;> simp [hm]

private lemma isZeroMean_pair_single (s : ℝ) {k : Fin 2 → ℤ} (hk : k ≠ 0) (a b : ℂ) :
    IsZeroMean (a • single twoPiBox s k 1 + b • single twoPiBox s (-k) 1) := by
  rw [isZeroMean_iff]
  have h1 : (0 : Fin 2 → ℤ) ≠ k := hk.symm
  have h2 : (0 : Fin 2 → ℤ) ≠ -k := fun h ↦ hk (neg_eq_zero.1 h.symm)
  simp [h1, h2]

private lemma pair_single_ne_zero (s : ℝ) {k : Fin 2 → ℤ} (hk : k ≠ -k) {a : ℂ} (ha : a ≠ 0)
    (b : ℂ) : a • single twoPiBox s k 1 + b • single twoPiBox s (-k) 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun w : PeriodicBoxSobolev twoPiBox s ↦ w.coeff k) h
  simp only [add_coeff, smul_coeff, single_coeff, ↓reduceIte, hk, ↓reduceIte, MulZeroClass.mul_zero,
    add_zero, mul_one, zero_coeff] at hc
  exact ha hc

/-- Stationary stratified horizontal shear velocity field `t ↦ (f(x₂), 0)` on `𝕋²`. -/
def stratifiedShear (f : PeriodicBoxSobolev twoPiBox 2) : ℝ → PeriodicVecField twoPiBox 2 :=
  fun _ ↦ WithLp.toLp 2 ![f, 0]

theorem stratifiedShear_def (f : PeriodicBoxSobolev twoPiBox 2) :
    stratifiedShear f = fun _ ↦ WithLp.toLp 2 ![f, 0] := by rfl

@[simp, grind =] theorem stratifiedShear_apply (f : PeriodicBoxSobolev twoPiBox 2) (t : ℝ) :
    stratifiedShear f t = WithLp.toLp 2 ![f, 0] := by rfl

private lemma coeff_eq_zero_of_horizMean_eq {s : ℝ} {f : PeriodicBoxSobolev twoPiBox s}
    (hf : horizMean twoPiBox s f = f) {k : Fin 2 → ℤ} (hk : k 0 ≠ 0) : f.coeff k = 0 := by
  have hc := congrArg (fun w : PeriodicBoxSobolev twoPiBox s ↦ w.coeff k) hf
  rw [horizMean_coeff] at hc
  simp [hk] at hc
  exact hc.symm

private lemma isDivFree_stratifiedShear {f : PeriodicBoxSobolev twoPiBox 2}
    (hf : horizMean twoPiBox 2 f = f) :
    IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) (WithLp.toLp 2 ![f, 0])) := by
  rw [isDivFree_inclusionVec_two_iff]
  intro k
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_coeff, MulZeroClass.mul_zero, add_zero]
  by_cases hk : k 0 = 0
  · simp [hk]
  · rw [coeff_eq_zero_of_horizMean_eq hf hk, MulZeroClass.mul_zero]

private lemma partialDerivSq_zero_of_horizMean {f : PeriodicBoxSobolev twoPiBox 2}
    (hf : horizMean twoPiBox 2 f = f) : partialDerivSq twoPiBox 0 f = 0 := by
  ext k
  rw [partialDerivSq_coeff, zero_coeff, freq_twoPiBox]
  by_cases hk : k 0 = 0
  · simp [hk]
  · rw [coeff_eq_zero_of_horizMean_eq hf hk, MulZeroClass.mul_zero]

private lemma convectiveDeriv_stratifiedShear {f : PeriodicBoxSobolev twoPiBox 2}
    (hf : horizMean twoPiBox 2 f = f) :
    convectiveDeriv twoPiBox twoPiBox_pos (WithLp.toLp 2 ![f, 0]) f = 0 := by
  ext k
  rw [convectiveDeriv_coeff, zero_coeff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_coeff, MulZeroClass.zero_mul,
    tsum_zero, add_zero]
  have hzero : ∀ m : Fin 2 → ℤ, f.coeff m *
      (Complex.I * (freq twoPiBox (k - m) 0 : ℂ) * f.coeff (k - m)) = 0 := by
    intro m
    by_cases hkm : (k - m) 0 = 0
    · simp [freq_twoPiBox, hkm]
    · rw [coeff_eq_zero_of_horizMean_eq hf hkm, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
  simp_rw [hzero, tsum_zero]

private lemma hasPartialDerivIn_zero_of_horizMean {f : PeriodicBoxSobolev twoPiBox 2}
    (hf : horizMean twoPiBox 2 f = f) : HasPartialDerivIn twoPiBox 0 2 f := by
  rw [hasPartialDerivIn_def]
  convert (0 : PeriodicBoxSobolev twoPiBox 2).memℓp using 1
  ext k
  by_cases hk : k 0 = 0
  · simp [freq_twoPiBox, hk]
  · simp [coeff_eq_zero_of_horizMean_eq hf hk]

private lemma partialDerivInNormSq_zero_of_horizMean {f : PeriodicBoxSobolev twoPiBox 2}
    (hf : horizMean twoPiBox 2 f = f) : partialDerivInNormSq twoPiBox 0 2 f = 0 := by
  rw [partialDerivInNormSq_def]
  have hz : ∀ k : Fin 2 → ℤ,
      (1 + freqSq twoPiBox k) ^ (2 : ℝ) * freq twoPiBox k 0 ^ 2 * ‖f.coeff k‖ ^ 2 = 0 := by
    intro k
    by_cases hk : k 0 = 0
    · simp [freq_twoPiBox, hk]
    · simp [coeff_eq_zero_of_horizMean_eq hf hk]
  simp_rw [hz, tsum_zero, MulZeroClass.mul_zero]

private lemma hasPartialDerivIn_zero_elem (j : Fin 2) (s r : ℝ) :
    HasPartialDerivIn twoPiBox j s (0 : PeriodicBoxSobolev twoPiBox r) := by
  rw [hasPartialDerivIn_def]
  convert (0 : PeriodicBoxSobolev twoPiBox s).memℓp using 1
  ext k
  simp

private lemma partialDerivInNormSq_zero_elem (j : Fin 2) (s r : ℝ) :
    partialDerivInNormSq twoPiBox j s (0 : PeriodicBoxSobolev twoPiBox r) = 0 := by
  rw [partialDerivInNormSq_def]
  simp

private lemma norm_toLp_fst_zero (f : PeriodicBoxSobolev twoPiBox 2) :
    ‖WithLp.toLp 2 ![f, (0 : PeriodicBoxSobolev twoPiBox 2)]‖ = ‖f‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

/-- A real-valued, zero-mean, horizontally uniform `f ∈ H²(𝕋²)` defines `ε`-admissible
initial data `(stratifiedShear f 0, 0)` whenever `‖f‖ ≤ ε`. -/
theorem stratifiedShear_isAdmissible {ε : ℝ} {f : PeriodicBoxSobolev twoPiBox 2}
    (hf_real : IsReal f) (hf_strat : horizMean twoPiBox 2 f = f) (hf_zm : IsZeroMean f)
    (hf_norm : ‖f‖ ≤ ε) :
    IsAdmissibleBoussinesqInit ε (stratifiedShear f 0) 0 := by
  refine ⟨fun i ↦ by fin_cases i <;> [exact hf_real; exact isReal_zero], isReal_zero,
    isDivFree_stratifiedShear hf_strat, hf_zm, isZeroMean_zero, isZeroMean_zero, ?_⟩
  rw [stratifiedShear_apply, norm_toLp_fst_zero, norm_zero, add_zero]
  exact hf_norm

/-- Every real-valued horizontally uniform `f ∈ H²(𝕋²)` defines an exact stationary global
perturbation Boussinesq solution `u(t) = (f(x₂), 0)`, `θ(t) = 0` (with pressure `p ≡ 0`) for any
parameters `ν, η ∈ ℝ`. -/
theorem stratifiedShear_isGlobalSol (ν η : ℝ) {f : PeriodicBoxSobolev twoPiBox 2}
    (hf_real : IsReal f) (hf_strat : horizMean twoPiBox 2 f = f) :
    IsGlobalBoussinesqSol ν η (stratifiedShear f 0) 0 (stratifiedShear f) 0 := by
  have hdiv := isDivFree_stratifiedShear hf_strat
  have hpd := partialDerivSq_zero_of_horizMean hf_strat
  have hcd := convectiveDeriv_stratifiedShear hf_strat
  refine ⟨rfl, rfl, fun t _ ↦ ⟨fun i ↦ by fin_cases i <;> [exact hf_real; exact isReal_zero],
    isReal_zero, hdiv⟩, memLp_top_const' _, memLp_top_const' _,
    fun s _ hs2 ↦ ⟨(continuousOn_const : ContinuousOn
        (fun _ : ℝ ↦ inclusionVec hs2.le (WithLp.toLp 2 ![f, 0])) (Ici 0)),
      by simpa only [Pi.zero_apply, map_zero] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : PeriodicBoxSobolev twoPiBox s)) _)⟩,
    0, 0, 0, memLp_top_const' _, memLp_top_const' _, fun _ _ ↦ isReal_zero,
    fun t₁ t₂ _ _ ↦ ⟨by simp, by simp⟩, Eventually.of_forall fun t ↦ ?_⟩
  simp only [Pi.zero_apply, PiLp.zero_apply, stratifiedShear_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, smul_zero, neg_zero, add_zero,
    convectiveDeriv_zero_right, hcd, hpd]
  exact ⟨trivial, trivial, trivial⟩

/-- Every horizontally uniform `f ∈ H²(𝕋²)` satisfies `HasUniformBoussinesqBounds CStar Cnu ε ν η`
whenever `0 ≤ Cnu` and `‖f‖ ≤ CStar * ε`, with vanishing anisotropic and vertical-mean
dissipation integrals. -/
theorem stratifiedShear_hasUniformBounds {CStar Cnu ε ν η : ℝ} (hCnu : 0 ≤ Cnu)
    {f : PeriodicBoxSobolev twoPiBox 2} (hf_strat : horizMean twoPiBox 2 f = f)
    (hf_norm : ‖f‖ ≤ CStar * ε) :
    HasUniformBoussinesqBounds CStar Cnu ε ν η (stratifiedShear f) 0 := by
  have hpd0 : HasPartialDerivIn twoPiBox 0 2 f := hasPartialDerivIn_zero_of_horizMean hf_strat
  have hn0 : partialDerivInNormSq twoPiBox 0 2 f = 0 :=
    partialDerivInNormSq_zero_of_horizMean hf_strat
  refine ⟨fun t _ ↦ ?_, Eventually.of_forall fun t ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [stratifiedShear_apply, norm_toLp_fst_zero, Pi.zero_apply, norm_zero, add_zero]
    exact hf_norm
  · exact ⟨hpd0, hasPartialDerivIn_zero_elem 0 2 2, hasPartialDerivIn_zero_elem 1 2 2⟩
  · simp [hn0, partialDerivInNormSq_zero_elem]
  · simp only [Pi.zero_apply, stratifiedShear_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hn0, partialDerivInNormSq_zero_elem, add_zero, MulZeroClass.mul_zero,
      integral_zero]
    exact mul_nonneg hCnu (sq_nonneg ε)
  · simp
  · simp only [Pi.zero_apply, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    exact mul_nonneg hCnu (sq_nonneg ε)

/-- Concrete stratified shear witness `u(x₁, x₂, t) = (c * sin x₂, 0)`, `θ ≡ 0` for any `c ≠ 0`:
non-zero, `ε`-admissible for `2 √2 π |c| ≤ ε`, a global perturbation solution for any `ν, η ∈ ℝ`,
and uniformly bounded for any `1 ≤ CStar` and `0 ≤ Cnu`. -/
theorem stratifiedShear_witness_sin_one (c : ℝ) (hc : c ≠ 0) (ν η : ℝ) :
    let f : PeriodicBoxSobolev twoPiBox 2 :=
      ((-Complex.I * (c : ℂ) / 2) • single twoPiBox 2 ![0, 1] 1) +
        ((Complex.I * (c : ℂ) / 2) • single twoPiBox 2 ![0, -1] 1)
    f ≠ 0 ∧ IsReal f ∧ IsZeroMean f ∧ horizMean twoPiBox 2 f = f ∧
      ‖f‖ = 2 * Real.sqrt 2 * Real.pi * |c| ∧
      (∀ ε, ‖f‖ ≤ ε → IsAdmissibleBoussinesqInit ε (stratifiedShear f 0) 0) ∧
      IsGlobalBoussinesqSol ν η (stratifiedShear f 0) 0 (stratifiedShear f) 0 ∧
      (∀ CStar Cnu ε, 1 ≤ CStar → 0 ≤ Cnu → ‖f‖ ≤ ε →
        HasUniformBoussinesqBounds CStar Cnu ε ν η (stratifiedShear f) 0) := by
  intro f
  let k : Fin 2 → ℤ := ![0, 1]
  have hk_ne : k ≠ -k := fun h ↦ by have := congrFun h 1; simp [k] at this
  have hk0 : k ≠ 0 := fun h ↦ by have := congrFun h 1; simp [k] at this
  have hkm : -k = ![0, -1] := by ext j; fin_cases j <;> simp [k]
  have hIc : -Complex.I * (c : ℂ) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hc))
      two_ne_zero
  have hf_ne : f ≠ 0 := by
    simpa only [f, ← hkm] using pair_single_ne_zero 2 hk_ne hIc (Complex.I * (c : ℂ) / 2)
  have hf_real : IsReal f := by
    have hconj : starRingEnd ℂ (-Complex.I * (c : ℂ) / 2) = Complex.I * (c : ℂ) / 2 := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    simpa only [f, ← hkm, hconj] using isReal_pair_single 2 k (-Complex.I * (c : ℂ) / 2)
  have hf_zm : IsZeroMean f := by
    simpa only [f, ← hkm] using isZeroMean_pair_single 2 hk0 _ _
  have hf_strat : horizMean twoPiBox 2 f = f := by
    ext m
    simp only [horizMean_coeff, f, add_coeff, smul_coeff, single_coeff]
    split_ifs with hm h1 h2 h2 <;> simp_all
  have hf_norm : ‖f‖ = 2 * Real.sqrt 2 * Real.pi * |c| := by
    have hhas := hasSum_norm_sq f
    have hsub : (∑' m : Fin 2 → ℤ, boxVol twoPiBox * (1 + freqSq twoPiBox m) ^ (2 : ℝ) *
        ‖f.coeff m‖ ^ 2) =
        ∑ m ∈ ({![0, 1], ![0, -1]} : Finset (Fin 2 → ℤ)),
          boxVol twoPiBox * (1 + freqSq twoPiBox m) ^ (2 : ℝ) * ‖f.coeff m‖ ^ 2 := by
      refine tsum_eq_sum fun m hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      have hcm : f.coeff m = 0 := by simp [f, hm.1, hm.2]
      simp [hcm]
    rw [Finset.sum_pair (by intro h; have := congrFun h 1; simp at this)] at hsub
    have hfq1 : freqSq twoPiBox ![0, 1] = 1 := by simp [freqSq_twoPiBox]
    have hfq2 : freqSq twoPiBox ![0, -1] = 1 := by simp [freqSq_twoPiBox]
    have hc1 : f.coeff ![0, 1] = -Complex.I * (c : ℂ) / 2 := by
      have hnk : (![0, 1] : Fin 2 → ℤ) ≠ ![0, -1] := by simpa [← hkm] using hk_ne
      simp [f, hnk]
    have hc2 : f.coeff ![0, -1] = Complex.I * (c : ℂ) / 2 := by
      have hnk : (![0, -1] : Fin 2 → ℤ) ≠ ![0, 1] := by simpa [← hkm] using hk_ne.symm
      simp [f, hnk]
    have hn1 : ‖-Complex.I * (c : ℂ) / 2‖ = |c| / 2 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_ofNat]
    have hn2 : ‖Complex.I * (c : ℂ) / 2‖ = |c| / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_ofNat]
    have hsum_val : ‖f‖ ^ 2 = (2 * Real.sqrt 2 * Real.pi * |c|) ^ 2 := by
      have hts : ∑' m : Fin 2 → ℤ, boxVol twoPiBox * (1 + freqSq twoPiBox m) ^ (2 : ℝ) *
          ‖f.coeff m‖ ^ 2 = ‖f‖ ^ 2 := by
        simpa using hhas.tsum_eq
      rw [← hts, hsub, boxVol_twoPiBox, hfq1, hfq2, hc1, hc2, hn1, hn2]
      norm_num
      simp only [mul_pow, Real.sq_sqrt zero_le_two]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsum_val
  refine ⟨hf_ne, hf_real, hf_zm, hf_strat, hf_norm,
    fun ε hε ↦ stratifiedShear_isAdmissible hf_real hf_strat hf_zm hε,
    stratifiedShear_isGlobalSol ν η hf_real hf_strat, ?_⟩
  intro CStar Cnu ε hCStar hCnu hε
  have hε0 : 0 ≤ ε := (norm_nonneg f).trans hε
  exact stratifiedShear_hasUniformBounds hCnu hf_strat
    (hε.trans (le_mul_of_one_le_left hε0 hCStar))

/-- **Unconditional zero-equilibrium global stability & uniqueness (under standard Lean axioms)**:
for all `ν ≥ 0`, `η ≥ 0` and any constants `CStar ≥ 0`, `Cnu ≥ 0`, `ε ≥ 0`, `(0, 0)` is
admissible, admits `(0, 0)` as its unique global perturbation Boussinesq solution, and satisfies
`HasUniformBoussinesqBounds CStar Cnu ε ν η 0 0`. -/
theorem zero_init_satisfies_globalStability_unique {ν η CStar Cnu ε : ℝ} (hν : 0 ≤ ν)
    (hη : 0 ≤ η) (hCStar : 0 ≤ CStar) (hCnu : 0 ≤ Cnu) (hε : 0 ≤ ε) :
    IsAdmissibleBoussinesqInit ε 0 0 ∧
      IsGlobalBoussinesqSol ν η 0 0 0 0 ∧
      (∀ u' θ', IsGlobalBoussinesqSol ν η 0 0 u' θ' → ∀ t ≥ 0, u' t = 0 ∧ θ' t = 0) ∧
      HasUniformBoussinesqBounds CStar Cnu ε ν η 0 0 := by
  have hsol : IsGlobalBoussinesqSol ν η (stratifiedShear 0 0) 0 (stratifiedShear 0) 0 :=
    stratifiedShear_isGlobalSol ν η isReal_zero (map_zero _)
  have hzero_sh : stratifiedShear 0 = 0 := by
    ext t i k; fin_cases i <;> simp
  rw [hzero_sh] at hsol
  have hbnd : HasUniformBoussinesqBounds CStar Cnu ε ν η (stratifiedShear 0) 0 :=
    stratifiedShear_hasUniformBounds hCnu (map_zero _) (by simp [mul_nonneg hCStar hε])
  rw [hzero_sh] at hbnd
  exact ⟨isAdmissibleBoussinesqInit_zero hε, hsol,
    fun u' θ' hsol' t ht ↦ boussinesq_zero_equilibrium_unique hν hη hsol' ht, hbnd⟩

end StratifiedShears

/-! ### 2. Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

private lemma continuous_smul_real_cos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (v : E) : Continuous fun t : ℝ ↦ ((c * Real.cos t : ℝ) : ℂ) • v :=
  (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_cos)).smul continuous_const

private lemma continuous_smul_real_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (v : E) : Continuous fun t : ℝ ↦ ((c * Real.sin t : ℝ) : ℂ) • v :=
  (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_sin)).smul continuous_const

private lemma memLp_top_smul_real_cos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (v : E) :
    MemLp (fun t : ℝ ↦ ((c * Real.cos t : ℝ) : ℂ) • v) ∞ (volume.restrict (Ici 0)) := by
  refine memLp_top_of_bound (continuous_smul_real_cos c v).aestronglyMeasurable
    (|c| * ‖v‖) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |c| * |Real.cos t| * ‖v‖
    _ ≤ |c| * 1 * ‖v‖ := by gcongr; exact Real.abs_cos_le_one t
    _ = |c| * ‖v‖ := by ring

private lemma memLp_top_smul_real_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (v : E) :
    MemLp (fun t : ℝ ↦ ((c * Real.sin t : ℝ) : ℂ) • v) ∞ (volume.restrict (Ici 0)) := by
  refine memLp_top_of_bound (continuous_smul_real_sin c v).aestronglyMeasurable
    (|c| * ‖v‖) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |c| * |Real.sin t| * ‖v‖
    _ ≤ |c| * 1 * ‖v‖ := by gcongr; exact Real.abs_sin_le_one t
    _ = |c| * ‖v‖ := by ring

private lemma intervalIntegral_smul_real_cos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℝ) (v : E) (t₁ t₂ : ℝ) :
    ((c * Real.sin t₂ : ℝ) : ℂ) • v - ((c * Real.sin t₁ : ℝ) : ℂ) • v =
      ∫ τ in t₁..t₂, ((c * Real.cos τ : ℝ) : ℂ) • v := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ c * Real.cos τ) volume t₁ t₂ :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable t₁ t₂
  have hderiv : ∀ τ ∈ uIcc t₁ t₂, HasDerivAt (fun s : ℝ ↦ c * Real.sin s) (c * Real.cos τ) τ :=
    fun τ _ ↦ (Real.hasDerivAt_sin τ).const_mul c
  have hftc : ∫ τ in t₁..t₂, c * Real.cos τ = c * Real.sin t₂ - c * Real.sin t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_smul : (∫ τ in t₁..t₂, ((c * Real.cos τ : ℝ) : ℂ) • v) =
      ((∫ τ in t₁..t₂, c * Real.cos τ : ℝ) : ℂ) • v := by
    have hsm : (fun τ : ℝ ↦ ((c * Real.cos τ : ℝ) : ℂ) • v) =
        fun τ ↦ (c * Real.cos τ) • v := by ext τ; rw [Complex.coe_smul]
    rw [hsm, intervalIntegral.integral_smul_const, Complex.coe_smul]
  rw [hint_smul, hftc, Complex.ofReal_sub, sub_smul]

private lemma intervalIntegral_smul_neg_real_sin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (c : ℝ) (v : E) (t₁ t₂ : ℝ) :
    ((c * Real.cos t₂ : ℝ) : ℂ) • v - ((c * Real.cos t₁ : ℝ) : ℂ) • v =
      ∫ τ in t₁..t₂, ((-(c * Real.sin τ) : ℝ) : ℂ) • v := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ -(c * Real.sin τ)) volume t₁ t₂ :=
    (continuous_const.mul Real.continuous_sin).neg.intervalIntegrable t₁ t₂
  have hderiv : ∀ τ ∈ uIcc t₁ t₂,
      HasDerivAt (fun s : ℝ ↦ c * Real.cos s) (-(c * Real.sin τ)) τ := fun τ _ ↦ by
    simpa using (Real.hasDerivAt_cos τ).const_mul c
  have hftc : ∫ τ in t₁..t₂, -(c * Real.sin τ) = c * Real.cos t₂ - c * Real.cos t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_smul : (∫ τ in t₁..t₂, ((-(c * Real.sin τ) : ℝ) : ℂ) • v) =
      ((∫ τ in t₁..t₂, -(c * Real.sin τ) : ℝ) : ℂ) • v := by
    have hsm : (fun τ : ℝ ↦ ((-(c * Real.sin τ) : ℝ) : ℂ) • v) =
        fun τ ↦ (-(c * Real.sin τ)) • v := by ext τ; rw [Complex.coe_smul]
    rw [hsm, intervalIntegral.integral_smul_const, Complex.coe_smul]
  rw [hint_smul, hftc, Complex.ofReal_sub, sub_smul]

private lemma not_tendsto_norm_smul_cos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ} (hc : c ≠ 0) {v : E} (hv : v ≠ 0) :
    ¬ Tendsto (fun t : ℝ ↦ ‖((c * Real.cos t : ℝ) : ℂ) • v‖) atTop (𝓝 0) := by
  intro hlim
  let seq : ℕ → ℝ := fun n ↦ (n : ℝ) * (2 * Real.pi)
  have hseq : Tendsto seq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hconst : (fun n : ℕ ↦ ‖((c * Real.cos (seq n) : ℝ) : ℂ) • v‖) = fun _ ↦ |c| * ‖v‖ := by
    ext n
    simp only [seq, Real.cos_nat_mul_two_pi, mul_one, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
  have hz : |c| * ‖v‖ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (congrFun hconst n).symm) (hlim.comp hseq)
  exact mul_ne_zero (abs_ne_zero.2 hc) (norm_ne_zero_iff.2 hv) hz

private lemma not_tendsto_norm_smul_sin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ℝ} (hc : c ≠ 0) {v : E} (hv : v ≠ 0) :
    ¬ Tendsto (fun t : ℝ ↦ ‖((c * Real.sin t : ℝ) : ℂ) • v‖) atTop (𝓝 0) := by
  intro hlim
  let seq : ℕ → ℝ := fun n ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
  have hseq : Tendsto seq atTop atTop :=
    tendsto_atTop_add_const_left atTop (Real.pi / 2)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  have hconst : (fun n : ℕ ↦ ‖((c * Real.sin (seq n) : ℝ) : ℂ) • v‖) = fun _ ↦ |c| * ‖v‖ := by
    ext n
    simp only [seq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one, norm_smul,
      Complex.norm_real, Real.norm_eq_abs]
  have hz : |c| * ‖v‖ = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ (congrFun hconst n).symm) (hlim.comp hseq)
  exact mul_ne_zero (abs_ne_zero.2 hc) (norm_ne_zero_iff.2 hv) hz

private lemma not_integrableOn_mul_cos_sq {c : ℝ} (hc : 0 < c) :
    ¬ IntegrableOn (fun t : ℝ ↦ c * Real.cos t ^ 2) (Ici 0) volume := by
  intro hint
  let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * t) / 4
  have hbound (n : ℕ) : c * (Real.pi * (n : ℝ)) ≤ ∫ t in Ici (0 : ℝ), c * Real.cos t ^ 2 := by
    have hcos_int : IntervalIntegrable (fun t : ℝ ↦ Real.cos t ^ 2) volume 0 (2 * Real.pi * n) :=
      (Real.continuous_cos.pow 2).intervalIntegrable 0 _
    have hderiv_n : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi * (n : ℝ)),
        HasDerivAt F (Real.cos t ^ 2) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4)
          (Real.cos (2 * t) * 2 / 4) t :=
        ((Real.hasDerivAt_sin (2 * t)).comp t hlin).div_const 4
      have hid : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      convert hid.add hsin using 1
      rw [Real.cos_two_mul]
      ring
    have hint_n : ∫ t in (0 : ℝ)..(2 * Real.pi * n), Real.cos t ^ 2 = Real.pi * n := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_n hcos_int]
      have hs0 : Real.sin (2 * (2 * Real.pi * (n : ℝ))) = 0 := by
        rw [show 2 * (2 * Real.pi * (n : ℝ)) = ((4 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (4 * n)
      simp only [F, hs0, zero_div, add_zero, MulZeroClass.mul_zero, Real.sin_zero, sub_zero]
      ring
    have hsub : Ioc (0 : ℝ) (2 * Real.pi * n) ⊆ Ici 0 := fun _ hx ↦ hx.1.le
    have hmono := setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ by positivity)
      hsub.eventuallySubset
    have hle : ∫ t in (0 : ℝ)..(2 * Real.pi * n), c * Real.cos t ^ 2 =
        c * (Real.pi * n) := by
      rw [intervalIntegral.integral_const_mul, hint_n]
    rw [intervalIntegral.integral_of_le (by positivity)] at hle
    exact hle ▸ hmono
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ t in Ici (0 : ℝ), c * Real.cos t ^ 2) / (c * Real.pi))
  have hpi_c : 0 < c * Real.pi := mul_pos hc Real.pi_pos
  have hlt : ∫ t in Ici (0 : ℝ), c * Real.cos t ^ 2 < c * (Real.pi * (N : ℝ)) := by
    calc ∫ t in Ici (0 : ℝ), c * Real.cos t ^ 2
      _ = (c * Real.pi) * ((∫ t in Ici (0 : ℝ), c * Real.cos t ^ 2) / (c * Real.pi)) := by
        field_simp [hpi_c.ne']
      _ < (c * Real.pi) * (N : ℝ) := mul_lt_mul_of_pos_left hN hpi_c
      _ = c * (Real.pi * (N : ℝ)) := by ring
  linarith [hbound N]

private def sndInclZero : PeriodicBoxSobolev twoPiBox 0 →L[ℂ] PeriodicVecField twoPiBox 0 :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ WithLp.toLp 2 ![0, w]
      map_add' := fun _ _ ↦ by ext i k; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i k; fin_cases i <;> simp }
    1 fun w ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma memLp_snd_osc (c : ℝ) {s : ℝ} (v : PeriodicBoxSobolev twoPiBox s)
    (hcont : Continuous fun t : ℝ ↦ ((c * Real.sin t : ℝ) : ℂ) • v) :
    MemLp (fun t : ℝ ↦ WithLp.toLp 2 ![0, ((c * Real.sin t : ℝ) : ℂ) • v]) ∞
      (volume.restrict (Ici 0)) := by
  have hc : Continuous fun t : ℝ ↦ WithLp.toLp 2 ![0, ((c * Real.sin t : ℝ) : ℂ) • v] :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact hcont)
  refine memLp_top_of_bound hc.aestronglyMeasurable (|c| * ‖v‖) (Eventually.of_forall fun t ↦ ?_)
  have hn : ‖WithLp.toLp 2 ![0, ((c * Real.sin t : ℝ) : ℂ) • v]‖ =
      ‖((c * Real.sin t : ℝ) : ℂ) • v‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  rw [hn, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |c| * |Real.sin t| * ‖v‖ ≤ |c| * 1 * ‖v‖ := by gcongr; exact Real.abs_sin_le_one t
    _ = |c| * ‖v‖ := by ring

private lemma memLp_snd_cos (c : ℝ) {s : ℝ} (v : PeriodicBoxSobolev twoPiBox s)
    (hcont : Continuous fun t : ℝ ↦ ((c * Real.cos t : ℝ) : ℂ) • v) :
    MemLp (fun t : ℝ ↦ WithLp.toLp 2 ![0, ((c * Real.cos t : ℝ) : ℂ) • v]) ∞
      (volume.restrict (Ici 0)) := by
  have hc : Continuous fun t : ℝ ↦ WithLp.toLp 2 ![0, ((c * Real.cos t : ℝ) : ℂ) • v] :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact hcont)
  refine memLp_top_of_bound hc.aestronglyMeasurable (|c| * ‖v‖) (Eventually.of_forall fun t ↦ ?_)
  have hn : ‖WithLp.toLp 2 ![0, ((c * Real.cos t : ℝ) : ℂ) • v]‖ =
      ‖((c * Real.cos t : ℝ) : ℂ) • v‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  rw [hn, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |c| * |Real.cos t| * ‖v‖ ≤ |c| * 1 * ‖v‖ := by gcongr; exact Real.abs_cos_le_one t
    _ = |c| * ‖v‖ := by ring

/-- **Sharpness counterexample 1 (zero-mean hypothesis)**: for any parameters `ν, η` (in
particular `ν > 0, η > 0`) and any amplitude `ε > 0`, dropping `IsZeroMean θ₀` yields an exact
global nonlinear solution `u(t) = (0, c sin t)`, `θ(t) = c cos t` (`c = ε / (2π)`) with
`‖u₀‖ + ‖θ₀‖ ≤ ε`, real-valuedness, and incompressibility, yet failing decay as `t → ∞`. -/
theorem sharpness_nonzero_mean_oscillating_sol (ν η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let c : ℝ := ε / (2 * Real.pi)
    let θ₀ : PeriodicBoxSobolev twoPiBox 2 := single twoPiBox 2 0 (c : ℂ)
    let u : ℝ → PeriodicVecField twoPiBox 2 := fun t ↦
      WithLp.toLp 2 ![0, ((c * Real.sin t : ℝ) : ℂ) • single twoPiBox 2 0 1]
    let θ : ℝ → PeriodicBoxSobolev twoPiBox 2 := fun t ↦
      ((c * Real.cos t : ℝ) : ℂ) • single twoPiBox 2 0 1
    IsRealVec (0 : PeriodicVecField twoPiBox 2) ∧ IsReal θ₀ ∧
      IsDivFree (inclusionVec (by norm_num : (1 : ℝ) + 1 ≤ 2) (0 : PeriodicVecField twoPiBox 2)) ∧
      IsZeroMean ((0 : PeriodicVecField twoPiBox 2) 0) ∧
      IsZeroMean ((0 : PeriodicVecField twoPiBox 2) 1) ∧
      ¬ IsZeroMean θ₀ ∧ ‖(0 : PeriodicVecField twoPiBox 2)‖ + ‖θ₀‖ ≤ ε ∧
      IsGlobalBoussinesqSol ν η 0 θ₀ u θ ∧
      ¬ Tendsto (fun t ↦ ‖u t 1‖) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ ‖θ t‖) atTop (𝓝 0) := by
  intro c θ₀ u θ
  have hc_pos : 0 < c := div_pos hε (by positivity)
  let e2 : PeriodicBoxSobolev twoPiBox 2 := single twoPiBox 2 0 1
  let e0 : PeriodicBoxSobolev twoPiBox 0 := single twoPiBox 0 0 1
  have he2_ne : e2 ≠ 0 := fun h ↦ by
    have := congrArg (fun w : PeriodicBoxSobolev twoPiBox 2 ↦ w.coeff 0) h; simp [e2] at this
  have he2_real : IsReal e2 := by
    rw [isReal_iff_coeff]; intro k; by_cases hk : k = 0 <;> simp [e2, hk]
  have hθ0_real : IsReal θ₀ := by
    rw [isReal_iff_coeff]; intro k; by_cases hk : k = 0 <;> simp [θ₀, hk]
  have hθ0_nzm : ¬ IsZeroMean θ₀ := by
    rw [isZeroMean_iff]; simp [θ₀, hc_pos.ne']
  have hθ0_norm : ‖(0 : PeriodicVecField twoPiBox 2)‖ + ‖θ₀‖ ≤ ε := by
    rw [norm_zero, zero_add]
    have hn : ‖θ₀‖ = ε := by
      simp only [θ₀, norm_single, normWeight_def, sobolevWeight_zero_right, boxVol_twoPiBox,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, c]
      rw [Real.sqrt_sq (by positivity)]
      field_simp [Real.pi_pos.ne']
    exact hn.le
  have hu0 : u 0 = 0 := by ext i k; fin_cases i <;> simp [u, PiLp.zero_apply]
  have hθ0_init : θ 0 = θ₀ := by ext k; simp [θ, θ₀]
  have hconv_zero : ∀ (v : PeriodicVecField twoPiBox 2) (f : PeriodicBoxSobolev twoPiBox 2),
      (∀ m, m ≠ 0 → f.coeff m = 0) → convectiveDeriv twoPiBox twoPiBox_pos v f = 0 := by
    intro v f hf
    ext k
    rw [convectiveDeriv_coeff, zero_coeff, Fin.sum_univ_two]
    have h0 (j : Fin 2) : ∑' m : Fin 2 → ℤ,
        (v j).coeff m * (Complex.I * (freq twoPiBox (k - m) j : ℂ) * f.coeff (k - m)) = 0 := by
      have hterm : ∀ m, (v j).coeff m *
          (Complex.I * (freq twoPiBox (k - m) j : ℂ) * f.coeff (k - m)) = 0 := by
        intro m
        by_cases hkm : k - m = 0
        · simp [hkm]
        · rw [hf (k - m) hkm, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
      simp_rw [hterm, tsum_zero]
    rw [h0 0, h0 1, add_zero]
  have hsol : IsGlobalBoussinesqSol ν η 0 θ₀ u θ := by
    refine ⟨hu0, hθ0_init, fun t _ ↦ ⟨fun i ↦ by
        fin_cases i
        · exact isReal_zero
        · exact he2_real.smul_real (c * Real.sin t),
      he2_real.smul_real (c * Real.cos t), ?_⟩,
      memLp_snd_osc c e2 (continuous_smul_real_sin c e2), memLp_top_smul_real_cos c e2,
      fun s _ hs2 ↦ ?_,
      fun t ↦ WithLp.toLp 2 ![0, ((c * Real.cos t : ℝ) : ℂ) • e0],
      fun t ↦ ((-(c * Real.sin t) : ℝ) : ℂ) • e0, 0,
      memLp_snd_cos c e0 (continuous_smul_real_cos c e0),
      by simpa only [neg_mul] using memLp_top_smul_real_sin (-c) e0,
      fun _ _ ↦ isReal_zero, ?_, ?_⟩
    · rw [isDivFree_inclusionVec_two_iff]; intro k
      by_cases hk : k = 0 <;> simp [u, hk]
    · have hcu : Continuous (fun t ↦ (WithLp.toLp 2
          ![0, ((c * Real.sin t : ℝ) : ℂ) • e2] : PeriodicVecField twoPiBox 2)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact continuous_smul_real_sin c e2)
      have hcθ : Continuous (fun t ↦ ((c * Real.cos t : ℝ) : ℂ) • e2) :=
        continuous_smul_real_cos c e2
      exact ⟨((inclusionVec hs2.le).continuous.comp hcu).continuousOn,
        ((PeriodicBox.inclusion hs2.le).continuous.comp hcθ).continuousOn⟩
    · intro t₁ t₂ _ _
      constructor
      · have hinc : ∀ t, inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t) =
            sndInclZero (((c * Real.sin t : ℝ) : ℂ) • e0) := fun t ↦ by
          ext i k; fin_cases i <;> simp [sndInclZero, u, e0]
        have hdu : ∀ τ, (WithLp.toLp 2 ![0, ((c * Real.cos τ : ℝ) : ℂ) • e0]) =
            sndInclZero (((c * Real.cos τ : ℝ) : ℂ) • e0) := fun τ ↦ rfl
        simp_rw [hinc, hdu, ← map_sub]
        have hint : IntervalIntegrable (fun τ ↦ ((c * Real.cos τ : ℝ) : ℂ) • e0) volume t₁ t₂ :=
          (continuous_smul_real_cos c e0).intervalIntegrable t₁ t₂
        rw [intervalIntegral_smul_real_cos c e0 t₁ t₂, sndInclZero.intervalIntegral_comp_comm hint]
      · have hinc : ∀ t, PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t) =
            ((c * Real.cos t : ℝ) : ℂ) • e0 := fun t ↦ by
          ext k; simp [θ, e0]
        simp_rw [hinc]
        exact intervalIntegral_smul_neg_real_sin c e0 t₁ t₂
    · refine Eventually.of_forall fun t ↦ ?_
      have hcd0 : convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 0) = 0 := by simp [u]
      have hcd1 : convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 1) = 0 :=
        hconv_zero (u t) (u t 1) fun m hm ↦ by simp [u, hm]
      have hcdθ : convectiveDeriv twoPiBox twoPiBox_pos (u t) (θ t) = 0 :=
        hconv_zero (u t) (θ t) fun m hm ↦ by simp [θ, hm]
      have hp0 : partialDerivSq twoPiBox 0 (u t 0) = 0 := by ext k; simp [u]
      have hp1 : partialDerivSq twoPiBox 0 (u t 1) = 0 := by
        ext k; by_cases hk : k = 0 <;> simp [u, hk]
      have hpθ : partialDerivSq twoPiBox 1 (θ t) = 0 := by
        ext k; by_cases hk : k = 0 <;> simp [θ, hk]
      refine ⟨by simp [hcd0, hp0], ?_, ?_⟩
      · simp only [Matrix.cons_val_one, hcd1, add_zero, hp1, smul_zero]
        ext k; simp [θ, e0]
      · simp only [hcdθ, add_zero, hpθ, smul_zero]
        ext k; simp [u, e0]
  exact ⟨isRealVec_zero, hθ0_real, by simp, isZeroMean_zero, isZeroMean_zero, hθ0_nzm,
    hθ0_norm, hsol, not_tendsto_norm_smul_sin hc_pos.ne' he2_ne,
    not_tendsto_norm_smul_cos hc_pos.ne' he2_ne⟩

/-- **Sharpness counterexample 2 (`ν > 0` hypothesis)**: for `ν = 0`, any `η : ℝ` (including
`η > 0`), and any `δ ≠ 0`, the zero-mean divergence-free oscillating mode
`u(t) = (0, δ sin t cos x₁)`, `θ(t) = δ cos t cos x₁` is an exact global perturbation solution,
yet fails both decay `u₂, θ → 0` and integrability of `‖∂₁ Q₀ θ‖_{L²}²` on `[0, ∞)`. -/
theorem sharpness_zero_nu_oscillating_sol (η : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    let θ₀ : PeriodicBoxSobolev twoPiBox 2 :=
      (((δ / 2 : ℝ) : ℂ) • single twoPiBox 2 ![1, 0] 1) +
        (((δ / 2 : ℝ) : ℂ) • single twoPiBox 2 ![-1, 0] 1)
    let u : ℝ → PeriodicVecField twoPiBox 2 := fun t ↦
      WithLp.toLp 2 ![0, (Real.sin t : ℂ) • θ₀]
    let θ : ℝ → PeriodicBoxSobolev twoPiBox 2 := fun t ↦ (Real.cos t : ℂ) • θ₀
    IsAdmissibleBoussinesqInit ‖θ₀‖ 0 θ₀ ∧ 0 < ‖θ₀‖ ∧
      IsGlobalBoussinesqSol 0 η 0 θ₀ u θ ∧
      ¬ Tendsto (fun t ↦ ‖u t 1‖) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ ‖θ t‖) atTop (𝓝 0) ∧
      ¬ IntegrableOn (fun t ↦
        ‖partialDeriv twoPiBox 0 0
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2)
        (Ici 0) volume := by
  intro θ₀ u θ
  let k0 : Fin 2 → ℤ := ![1, 0]
  have hk_ne : k0 ≠ -k0 := fun h ↦ by have := congrFun h 0; simp [k0] at this
  have hk0 : k0 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k0] at this
  have hkm : -k0 = ![-1, 0] := by ext j; fin_cases j <;> simp [k0]
  have hδc : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hδ two_ne_zero)
  let e0 : PeriodicBoxSobolev twoPiBox 0 :=
    (((δ / 2 : ℝ) : ℂ) • single twoPiBox 0 ![1, 0] 1) +
      (((δ / 2 : ℝ) : ℂ) • single twoPiBox 0 ![-1, 0] 1)
  have hθ0_ne : θ₀ ≠ 0 := by
    simpa only [θ₀, ← hkm] using pair_single_ne_zero 2 hk_ne hδc ((δ / 2 : ℝ) : ℂ)
  have hθ0_real : IsReal θ₀ := by
    have hconj : starRingEnd ℂ ((δ / 2 : ℝ) : ℂ) = ((δ / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    simpa only [θ₀, ← hkm, hconj] using isReal_pair_single 2 k0 ((δ / 2 : ℝ) : ℂ)
  have hθ0_zm : IsZeroMean θ₀ := by
    simpa only [θ₀, ← hkm] using isZeroMean_pair_single 2 hk0 _ _
  have hadm : IsAdmissibleBoussinesqInit ‖θ₀‖ 0 θ₀ :=
    ⟨isRealVec_zero, hθ0_real, by simp, isZeroMean_zero, isZeroMean_zero, hθ0_zm, by simp⟩
  have hθ0_k1 (k : Fin 2 → ℤ) (hk : k 1 ≠ 0) : θ₀.coeff k = 0 := by
    have h1 : k ≠ ![1, 0] := fun h ↦ hk (by rw [h]; rfl)
    have h2 : k ≠ ![-1, 0] := fun h ↦ hk (by rw [h]; rfl)
    simp [θ₀, h1, h2]
  have hconv_vanish (v : PeriodicVecField twoPiBox 2) (f : PeriodicBoxSobolev twoPiBox 2)
      (hv : v 0 = 0) (hf : ∀ m, m 1 ≠ 0 → f.coeff m = 0) :
      convectiveDeriv twoPiBox twoPiBox_pos v f = 0 := by
    ext k
    rw [convectiveDeriv_coeff, zero_coeff, Fin.sum_univ_two, hv]
    simp only [zero_coeff, MulZeroClass.zero_mul, tsum_zero, zero_add]
    have ht : ∀ m, (v 1).coeff m *
        (Complex.I * (freq twoPiBox (k - m) 1 : ℂ) * f.coeff (k - m)) = 0 := by
      intro m
      by_cases h1 : (k - m) 1 = 0
      · simp [freq_twoPiBox, h1]
      · simp [hf (k - m) h1]
    simp_rw [ht, tsum_zero]
  have hu0 : u 0 = 0 := by ext i k; fin_cases i <;> simp [u, PiLp.zero_apply]
  have hθ_init : θ 0 = θ₀ := by ext k; simp [θ]
  have hsol : IsGlobalBoussinesqSol 0 η 0 θ₀ u θ := by
    have hu_cont : Continuous (fun t : ℝ ↦ u t) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact (Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const)
    have hθ_cont : Continuous (fun t : ℝ ↦ θ t) :=
      (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const
    refine ⟨hu0, hθ_init, fun t _ ↦ ⟨fun i ↦ by
        fin_cases i
        · exact isReal_zero
        · exact hθ0_real.smul_real (Real.sin t),
      hθ0_real.smul_real (Real.cos t), ?_⟩,
      by simpa only [one_mul] using memLp_snd_osc 1 θ₀ (continuous_smul_real_sin 1 θ₀),
      by simpa only [one_mul] using memLp_top_smul_real_cos 1 θ₀,
      fun s _ hs2 ↦ ⟨((inclusionVec hs2.le).continuous.comp hu_cont).continuousOn,
        ((PeriodicBox.inclusion hs2.le).continuous.comp hθ_cont).continuousOn⟩,
      fun t ↦ WithLp.toLp 2 ![0, (Real.cos t : ℂ) • e0],
      fun t ↦ ((-(1 * Real.sin t) : ℝ) : ℂ) • e0, 0,
      by simpa only [one_mul] using memLp_snd_cos 1 e0 (continuous_smul_real_cos 1 e0),
      by simpa only [neg_mul, one_mul] using memLp_top_smul_real_sin (-1) e0,
      fun _ _ ↦ isReal_zero, ?_, ?_⟩
    · rw [isDivFree_inclusionVec_two_iff]; intro k
      by_cases hk : k 1 = 0
      · simp [hk, u]
      · simp [u, hθ0_k1 k hk]
    · intro t₁ t₂ _ _
      constructor
      · have hinc : ∀ t, inclusionVec (by norm_num : (0 : ℝ) ≤ 2) (u t) =
            sndInclZero (((1 * Real.sin t : ℝ) : ℂ) • e0) := fun t ↦ by
          ext i k; fin_cases i <;> simp [sndInclZero, u, θ₀, e0]
        have hdu : ∀ τ, (WithLp.toLp 2 ![0, (Real.cos τ : ℂ) • e0]) =
            sndInclZero (((1 * Real.cos τ : ℝ) : ℂ) • e0) := fun τ ↦ by
          ext i k; fin_cases i <;> simp [sndInclZero]
        simp_rw [hinc, hdu, ← map_sub]
        have hint : IntervalIntegrable (fun τ ↦ ((1 * Real.cos τ : ℝ) : ℂ) • e0) volume t₁ t₂ :=
          (continuous_smul_real_cos 1 e0).intervalIntegrable t₁ t₂
        rw [intervalIntegral_smul_real_cos 1 e0 t₁ t₂, sndInclZero.intervalIntegral_comp_comm hint]
      · have hinc : ∀ t, PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) (θ t) =
            ((1 * Real.cos t : ℝ) : ℂ) • e0 := fun t ↦ by
          ext k; simp [θ, θ₀, e0]
        simp_rw [hinc]
        exact intervalIntegral_smul_neg_real_sin 1 e0 t₁ t₂
    · refine Eventually.of_forall fun t ↦ ?_
      have hcd0 : convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 0) = 0 := by simp [u]
      have hcd1 : convectiveDeriv twoPiBox twoPiBox_pos (u t) (u t 1) = 0 :=
        hconv_vanish (u t) (u t 1) (by simp [u]) fun m hm ↦ by simp [u, hθ0_k1 m hm]
      have hcdθ : convectiveDeriv twoPiBox twoPiBox_pos (u t) (θ t) = 0 :=
        hconv_vanish (u t) (θ t) (by simp [u]) fun m hm ↦ by simp [θ, hθ0_k1 m hm]
      have hpθ : partialDerivSq twoPiBox 1 (θ t) = 0 := by
        ext k
        by_cases hk : k 1 = 0 <;> simp [θ, hk, hθ0_k1 k]
      refine ⟨by simp [hcd0], ?_, ?_⟩
      · simp only [Matrix.cons_val_one, hcd1, add_zero, Complex.ofReal_zero, zero_smul]
        ext k; simp [θ, θ₀, e0]
      · simp only [hcdθ, add_zero, hpθ, smul_zero]
        ext k; simp [u, θ₀, e0]; ring
  have hnot_u : ¬ Tendsto (fun t ↦ ‖u t 1‖) atTop (𝓝 0) := by
    simpa [u] using not_tendsto_norm_smul_sin (c := 1) one_ne_zero hθ0_ne
  have hnot_θ : ¬ Tendsto (fun t ↦ ‖θ t‖) atTop (𝓝 0) := by
    simpa [θ] using not_tendsto_norm_smul_cos (c := 1) one_ne_zero hθ0_ne
  have hnot_int : ¬ IntegrableOn (fun t ↦
      ‖partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2)
      (Ici 0) volume := by
    let d0 : PeriodicBoxSobolev twoPiBox 0 :=
      partialDeriv twoPiBox 0 0 (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 2) θ₀)
    have hd0_ne : d0 ≠ 0 := by
      intro h
      have hc := congrArg (fun w : PeriodicBoxSobolev twoPiBox 0 ↦ w.coeff ![1, 0]) h
      have hneq : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 0] := by simpa [← hkm] using hk_ne
      simp [d0, θ₀, hneq, hδ] at hc
    have heq_fn : (fun t ↦ ‖partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
          (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t))))‖ ^ 2) =
        fun t ↦ ‖d0‖ ^ 2 * Real.cos t ^ 2 := by
      ext t
      have hterm : partialDeriv twoPiBox 0 0
          (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1)
            (vertMean twoPiBox 1 (PeriodicBox.inclusion (by norm_num : (1 : ℝ) ≤ 2) (θ t)))) =
          (Real.cos t : ℂ) • d0 := by
        ext k
        simp only [partialDeriv_coeff, inclusion_coeff, vertMean_coeff, smul_coeff, d0]
        by_cases hk : k 1 = 0
        · simp [θ, hk]; ring
        · simp [θ, hθ0_k1 k hk]
      rw [hterm, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, _root_.mul_comm]
    rw [heq_fn]
    exact not_integrableOn_mul_cos_sq (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0_ne))
  exact ⟨hadm, norm_pos_iff.2 hθ0_ne, hsol, hnot_u, hnot_θ, hnot_int⟩

/-- **Sharpness counterexample 3 (`η > 0` hypothesis)**: for `η = 0`, any `ν : ℝ` (including
`ν > 0`), and any `δ ≠ 0`, the zero-mean stationary balance `u ≡ 0`, `θ = δ cos x₂`, `p = δ sin x₂`
is an exact global perturbation solution satisfying admissibility, yet failing `θ(t) → 0`. -/
theorem sharpness_zero_eta_stationary_sol (ν : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    let θ₀ : PeriodicBoxSobolev twoPiBox 2 :=
      (((δ / 2 : ℝ) : ℂ) • single twoPiBox 2 ![0, 1] 1) +
        (((δ / 2 : ℝ) : ℂ) • single twoPiBox 2 ![0, -1] 1)
    IsAdmissibleBoussinesqInit ‖θ₀‖ 0 θ₀ ∧ 0 < ‖θ₀‖ ∧
      IsGlobalBoussinesqSol ν 0 0 θ₀ 0 (fun _ ↦ θ₀) ∧
      ¬ Tendsto (fun _ : ℝ ↦ ‖PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) θ₀‖)
        atTop (𝓝 0) := by
  intro θ₀
  let k0 : Fin 2 → ℤ := ![0, 1]
  have hk_ne : k0 ≠ -k0 := fun h ↦ by have := congrFun h 1; simp [k0] at this
  have hk0 : k0 ≠ 0 := fun h ↦ by have := congrFun h 1; simp [k0] at this
  have hkm : -k0 = ![0, -1] := by ext j; fin_cases j <;> simp [k0]
  have hδc : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_ne_zero hδ two_ne_zero)
  have hθ0_ne : θ₀ ≠ 0 := by
    simpa only [θ₀, ← hkm] using pair_single_ne_zero 2 hk_ne hδc ((δ / 2 : ℝ) : ℂ)
  have hθ0_real : IsReal θ₀ := by
    have hconj : starRingEnd ℂ ((δ / 2 : ℝ) : ℂ) = ((δ / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
    simpa only [θ₀, ← hkm, hconj] using isReal_pair_single 2 k0 ((δ / 2 : ℝ) : ℂ)
  have hθ0_zm : IsZeroMean θ₀ := by
    simpa only [θ₀, ← hkm] using isZeroMean_pair_single 2 hk0 _ _
  have hadm : IsAdmissibleBoussinesqInit ‖θ₀‖ 0 θ₀ :=
    ⟨isRealVec_zero, hθ0_real, by simp, isZeroMean_zero, isZeroMean_zero, hθ0_zm, by simp⟩
  let p0 : PeriodicBoxSobolev twoPiBox 1 :=
    ((-Complex.I * (δ : ℂ) / 2) • single twoPiBox 1 ![0, 1] 1) +
      ((Complex.I * (δ : ℂ) / 2) • single twoPiBox 1 ![0, -1] 1)
  have hp0_real : IsReal p0 := by
    have hconj : starRingEnd ℂ (-Complex.I * (δ : ℂ) / 2) = Complex.I * (δ : ℂ) / 2 := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    simpa only [p0, ← hkm, hconj] using isReal_pair_single 1 k0 (-Complex.I * (δ : ℂ) / 2)
  have hsol : IsGlobalBoussinesqSol ν 0 0 θ₀ 0 (fun _ ↦ θ₀) := by
    refine ⟨rfl, rfl, fun t _ ↦ ⟨isRealVec_zero, hθ0_real, by simp⟩,
      memLp_top_const' _, memLp_top_const' _, fun s _ hs2 ↦ ⟨by
        simpa only [Pi.zero_apply, map_zero] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : PeriodicVecField twoPiBox s)) _),
        continuousOn_const⟩,
      0, 0, fun _ ↦ p0, memLp_top_const' _, memLp_top_const' _, fun _ _ ↦ hp0_real,
      fun _ _ _ _ ↦ ⟨by simp, by simp⟩, Eventually.of_forall fun t ↦ ?_⟩
    have hp_dx : partialDeriv twoPiBox 0 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p0) = 0 := by
      ext k; simp only [partialDeriv_coeff, inclusion_coeff, zero_coeff, p0, add_coeff, smul_coeff,
        single_coeff]; split_ifs with h1 h2 h2 <;> simp_all
    have hp_dy : -(partialDeriv twoPiBox 1 0
        (PeriodicBox.inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) p0)) +
        PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) θ₀ = 0 := by
      ext k
      have h10 : (![0, 1] : Fin 2 → ℤ) ≠ ![0, -1] := by simpa [← hkm] using hk_ne
      simp only [add_coeff, neg_coeff, partialDeriv_coeff, inclusion_coeff, zero_coeff, p0, θ₀,
        smul_coeff, single_coeff, freq_twoPiBox]
      by_cases h1 : k = ![0, 1]
      · rw [h1]
        simp only [↓reduceIte, h10, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one,
          Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat, mul_one]
        ring_nf; rw [Complex.I_sq]; ring
      · by_cases h2 : k = ![0, -1]
        · rw [h2]
          simp only [h10.symm, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_neg,
            Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div,
            Complex.ofReal_ofNat, mul_one]
          ring_nf; rw [Complex.I_sq]; ring
        · simp [h1, h2]
    refine ⟨by simp [hp_dx], ?_, by simp [convectiveDeriv_zero_left]⟩
    simp only [Pi.zero_apply, PiLp.zero_apply, convectiveDeriv_zero_left, add_zero, map_zero,
      smul_zero]
    exact hp_dy.symm
  have hinc_ne : PeriodicBox.inclusion (by norm_num : (0 : ℝ) ≤ 2) θ₀ ≠ 0 := fun h ↦
    hθ0_ne (PeriodicBox.inclusion_injective (by norm_num : (0 : ℝ) ≤ 2) (by simpa using h))
  refine ⟨hadm, norm_pos_iff.2 hθ0_ne, hsol, fun hlim ↦ ?_⟩
  exact norm_ne_zero_iff.2 hinc_ne (tendsto_nhds_unique tendsto_const_nhds hlim)

end SharpnessCounterexamples

end PaperLib.AnisotropicBoussinesq
