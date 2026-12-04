module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import PaperLib.Probability.RandomMatrix.RealResolventNecessity
import PaperLib.Probability.RandomMatrix.SampleCovarianceResolvent
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Quadratic-Form Concentration and the General Marchenko–Pastur Law

This module provides the quadratic-form weak concentration condition for high-dimensional random
vectors and proves Yaskov's sufficiency and necessity theorems for the Marchenko–Pastur law of
sample covariance matrices with i.i.d. columns, together with unconditional non-concentration and
non-isotropic sharpness witnesses under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.HasQuadFormConcentration`: weak concentration `(x_Nᵀ A_N x_N - tr A_N)/p_N → 0`
  in probability for every deterministic sequence of real symmetric positive semidefinite matrices
  `A_N` with `ℓ²` operator norm at most `1`.
* `ProbabilityTheory.yaskov_marchenkoPastur_of_quadFormConcentration`: under
  `HasQuadFormConcentration` and `p(N)/N → ρ > 0`, the empirical spectral distribution of the
  sample covariance matrix `N⁻¹ ∑_{k=1}^N x_{Nk} x_{Nk}ᵀ` converges weakly almost surely to the
  Marchenko–Pastur law `μ_ρ`.
* `ProbabilityTheory.yaskov_normSq_tendstoInMeasure_of_marchenkoPastur`: conversely, for isotropic
  columns (`𝔼[x_N x_Nᵀ] = I_{p(N)}`), almost-sure weak convergence of the empirical spectral
  distribution to `μ_ρ` implies `‖x_N‖₂² / p(N) → 1` in probability.
* `ProbabilityTheory.not_hasQuadFormConcentration_zero`,
  `ProbabilityTheory.not_yaskov_normSq_tendstoInMeasure_without_isotropy`: concrete counterexamples
  under standard Lean axioms showing non-degeneracy and necessity of the isotropy condition.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix PaperLib ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

/-- Quadratic-form weak concentration condition (A): for every deterministic sequence of symmetric
positive semidefinite matrices `A N` of size `p N × p N` with `ℓ²` operator norm at most `1`,
`(x N ω ⬝ᵥ (A N *ᵥ x N ω) - (A N).trace) / (p N : ℝ)` converges to `0` in probability as
`N → ∞`. -/
@[expose]
def HasQuadFormConcentration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℕ → ℕ} (x : ∀ N, Ω → Fin (p N) → ℝ) : Prop :=
  open scoped Matrix.Norms.L2Operator in
  ∀ A : ∀ N, Matrix (Fin (p N)) (Fin (p N)) ℝ,
    (∀ N, (A N).PosSemidef) →
    (∀ N, ‖A N‖ ≤ 1) →
    TendstoInMeasure P
      (fun N ω ↦ ((x N ω ⬝ᵥ (A N *ᵥ x N ω)) - (A N).trace) / (p N : ℝ)) atTop 0

/-- **Yaskov's general Marchenko–Pastur sufficiency theorem** (Yaskov 2018, *J. Theor. Probab.* 31,
2032–2055, Theorem 2; Marchenko–Pastur 1967, *Mat. Sb.* 72, 507–536): if `p(N)/N → ρ > 0`, the
columns of `X N` are i.i.d. copies of `x N`, and `x N` satisfies `HasQuadFormConcentration`, then
almost surely the empirical spectral measure of `Matrix.sampleCovariance (X N ω)` converges weakly
to `TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩`. -/
theorem yaskov_marchenkoPastur_of_quadFormConcentration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))] {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → Fin (p N) → ℝ} (hx_meas : ∀ N, Measurable (x N))
    (hA : HasQuadFormConcentration P x)
    {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) P)
    (hX_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) (x N) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω)))
      atTop
      (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩,
        TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩) := by
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  have hconc := ae_tendsto_resolventTransform_sampleCovariance_sub_mean hρ hlim
    (fun N k ↦ (hX_ident N k).aemeasurable_fst) hX_indep hz.ne'
  have hmean := tendsto_integral_resolventTransform_sampleCovariance_marchenkoPastur hρ hlim
    hx_meas hA hX_indep hX_ident hz
  filter_upwards [hconc] with ω hω
  simpa only [sub_add_cancel, zero_add, ProbabilityMeasure.coe_mk] using hω.add hmean

/-- **Yaskov's necessary condition for the Marchenko–Pastur law** (Yaskov 2016, *Electron. Commun.
Probab.* 21, Article no. 73, 1–8, Theorem 1.1): if `p(N)/N → ρ > 0`, the columns of `X N` are i.i.d.
copies of an isotropic random vector `x N` (`𝔼[x_N x_Nᵀ] = I_{p(N)}`), and the empirical spectral
measure of `Matrix.sampleCovariance (X N ω)` converges weakly almost surely to the Marchenko–Pastur
law `μ_ρ`, then `‖x N‖₂² / p(N)` converges to `1` in probability as `N → ∞`. -/
theorem yaskov_normSq_tendstoInMeasure_of_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} [∀ N, Nonempty (Fin (p N))] {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (p N : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → Fin (p N) → ℝ}
    (hx_meas : ∀ N, Measurable (x N))
    (hx_sq_int : ∀ N i, Integrable (fun ω ↦ x N ω i ^ 2) P)
    (hx_cov : ∀ N i j, ∫ ω, x N ω i * x N ω j ∂P = if i = j then 1 else 0)
    {X : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ}
    (hX_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) P)
    (hX_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (i : Fin (p N)) ↦ X N ω i k) (x N) P P)
    (hmp : ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω)))
      atTop
      (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩,
        TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩)) :
    TendstoInMeasure P (fun N ω ↦ (∑ i, x N ω i ^ 2) / (p N : ℝ)) atTop 1 :=
  normSq_tendstoInMeasure_of_marchenkoPastur hρ hlim hx_meas hx_sq_int hx_cov
    hX_indep hX_ident hmp

/-- The identically zero random vector does not satisfy `HasQuadFormConcentration`, as testing with
the identity matrix `A N = 1` leaves `-1` instead of `0`. -/
theorem not_hasQuadFormConcentration_zero :
    ¬ HasQuadFormConcentration (Measure.dirac ())
      (fun (_ : ℕ) (_ : Unit) (_ : Fin 1) ↦ (0 : ℝ)) := by
  intro hA
  have h1 := hA (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.l2_opNorm_one_le)
  rw [tendstoInMeasure_iff_norm] at h1
  have hev := (h1 (1 / 2) (by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨N, hN⟩ := hev.exists
  norm_num at hN

/-- Without the isotropy normalization `𝔼[x_N x_Nᵀ] = I_{p(N)}`, the normalized squared norm
`‖x N‖₂² / p(N)` need not converge to `1` in probability: scaling coordinates by `2` gives `4`. -/
theorem not_yaskov_normSq_tendstoInMeasure_without_isotropy :
    ¬ TendstoInMeasure (Measure.dirac ())
      (fun (N : ℕ) (_ : Unit) ↦ (∑ _ : Fin (N + 1), (2 : ℝ) ^ 2) / ((N + 1 : ℕ) : ℝ)) atTop 1 := by
  rw [tendstoInMeasure_iff_norm]
  intro h
  have hev := (h 1 zero_lt_one).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨N, hN⟩ := hev.exists
  simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Pi.one_apply, Real.norm_eq_abs, Measure.dirac_apply, Set.indicator_apply] at hN
  have h3 : (1 : ℝ) ≤ |((N + 1 : ℕ) : ℝ) * 2 ^ 2 / ((N + 1 : ℕ) : ℝ) - 1| := by
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hpos]
    norm_num
  split_ifs at hN
  · norm_num at hN
  · contradiction

end ProbabilityTheory
