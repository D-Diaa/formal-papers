module

public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quadratic Resolvent Surrogate Algebra and Anisotropic Ridge Regression Risk

Under standard Lean axioms, deterministic quadratic resolvent surrogate identities for the
Silverstein companion
transform, uniform positivity of the quadratic stability denominator `silversteinQuadDenom`,
exact ridge regression bias and variance surrogate formulas, conditional out-of-sample risk
bias–variance decomposition under isotropic independent noise, fluctuation reduction bounds,
and positive/negative Rademacher ridge-noise witnesses.

## Main declarations

* `ProbabilityTheory.silversteinQuadDenom`, `ProbabilityTheory.silversteinQuadDenom_ge`,
  `ProbabilityTheory.silversteinQuadDenom_pos`, `ProbabilityTheory.knowlesYinQuadSurrogate`,
  `ProbabilityTheory.knowlesYinQuadSurrogate_smul`, `ProbabilityTheory.silversteinRidgeDerivFactor`.
* `ProbabilityTheory.mul_knowlesYinQuadSurrogate_popCov_eq`,
  `ProbabilityTheory.anisotropicRidgeSurrogate_sub_mul_knowlesYinQuadSurrogate_one`,
  `ProbabilityTheory.trace_popCov_mul_anisotropicRidgeSurrogate_sub_eq`.
* `ProbabilityTheory.anisotropicRidgeResolvent`, `ProbabilityTheory.anisotropicRidgeResponse`,
  `ProbabilityTheory.anisotropicRidgeEstimator`, `ProbabilityTheory.anisotropicRidgeBias`,
  `ProbabilityTheory.anisotropicRidgeVariance`, `ProbabilityTheory.anisotropicRidgeAsymptoticRisk`,
  `ProbabilityTheory.IsAnisotropicRidgeNoise`, `ProbabilityTheory.anisotropicRidgeCondRisk`,
  `ProbabilityTheory.anisotropicRidgeCondRisk_ae_eq_bias_add_variance`,
  `ProbabilityTheory.abs_anisotropicRidgeBias_sub_le`,
  `ProbabilityTheory.abs_anisotropicRidgeVariance_sub_le`.
* `ProbabilityTheory.rademacherRidgeMeasure`, `ProbabilityTheory.rademacherNoiseVec`,
  `ProbabilityTheory.isAnisotropicRidgeNoise_rademacher`,
  `ProbabilityTheory.not_isAnisotropicRidgeNoise_const_two`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Matrix MatrixOrder NNReal

namespace ProbabilityTheory

private lemma sum_eigenvalues₀_eq_sum_eigenvalues {p : ℕ} {α : Type*} [AddCommMonoid α]
    {S : Matrix (Fin p) (Fin p) ℂ} (hH : S.IsHermitian) (f : ℝ → α) :
    ∑ i, f (hH.eigenvalues₀ i) = ∑ j : Fin p, f (hH.eigenvalues j) :=
  (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun i ↦ f (hH.eigenvalues₀ i))).symm

private lemma integral_comp_of_measurePreserving_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MeasurePreserving f μ TauCeti.Probability.rademacherMeasure)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E}
    (hg : Continuous g) : ∫ ω, g (f ω) ∂μ = (1 / 2 : ℝ) • g (-1) + (1 / 2 : ℝ) • g 1 := by
  rw [← TauCeti.Probability.integral_rademacherMeasure g, ← hf.map_eq,
    integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

/-! ### Quadratic resolvent surrogate and Silverstein derivative algebra -/

section QuadraticSurrogateAlgebra

private lemma master_mul_popCov {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    silversteinMasterResolvent n hS lam * S =
      1 - (silversteinRidgeScale n hS lam : ℂ) • silversteinMasterResolvent n hS lam ∧
    S * silversteinMasterResolvent n hS lam =
      1 - (silversteinRidgeScale n hS lam : ℂ) • silversteinMasterResolvent n hS lam := by
  rw [silversteinMasterResolvent_def]
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (hS.isUnit_add_smul_one (silversteinRidgeScale_pos hn hS hlam))
  have hl := Matrix.nonsing_inv_mul _ hdet
  have hr := Matrix.mul_nonsing_inv _ hdet
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hl
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hr
  exact ⟨eq_sub_iff_add_eq.mpr hl, eq_sub_iff_add_eq.mpr hr⟩

private lemma trace_quad_master_eq_ofReal {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (S * silversteinMasterResolvent n hS lam₁ * S * silversteinMasterResolvent n hS lam₂).trace =
      ((∑ i, hS.isHermitian.eigenvalues₀ i ^ 2 /
        ((hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam₁) *
          (hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam₂)) : ℝ) : ℂ) := by
  set U := hS.isHermitian.eigenvectorUnitary
  set κ₁ := silversteinRidgeScale n hS lam₁; set κ₂ := silversteinRidgeScale n hS lam₂
  have hspec : S = Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues)) :=
    hS.isHermitian.spectral_theorem
  rw [silversteinMasterResolvent_def, silversteinMasterResolvent_def,
    hS.inv_add_smul_one_eq_conj_diagonal (silversteinRidgeScale_pos hn hS hlam₁),
    hS.inv_add_smul_one_eq_conj_diagonal (silversteinRidgeScale_pos hn hS hlam₂)]
  conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [hspec]
  conv_lhs => arg 1; arg 1; arg 2; rw [hspec]
  rw [← map_mul, ← map_mul, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.star_mul_self_of_mem U.2, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hsum : (∑ j : Fin p, (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) j *
      ((hS.isHermitian.eigenvalues j : ℂ) + κ₁)⁻¹ *
      (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) j *
      ((hS.isHermitian.eigenvalues j : ℂ) + κ₂)⁻¹) =
      ∑ j : Fin p, (hS.isHermitian.eigenvalues j : ℂ) ^ 2 /
        (((hS.isHermitian.eigenvalues j : ℂ) + κ₁) *
          ((hS.isHermitian.eigenvalues j : ℂ) + κ₂)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      rw [div_eq_mul_inv, mul_inv]; ring
  rw [hsum, ← sum_eigenvalues₀_eq_sum_eigenvalues hS.isHermitian
    (fun x : ℝ ↦ (x : ℂ) ^ 2 / (((x : ℂ) + κ₁) * ((x : ℂ) + κ₂))), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; rfl

/-- Real Silverstein quadratic stability denominator `1 - n⁻¹ Re Tr(Σ M_n(λ₁) Σ M_n(λ₂))`. -/
def silversteinQuadDenom {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam₁ lam₂ : ℝ) : ℝ :=
  1 - (n : ℝ)⁻¹ * (S * silversteinMasterResolvent n hS lam₁ * S *
    silversteinMasterResolvent n hS lam₂).trace.re

/-- Definitional expansion of `ProbabilityTheory.silversteinQuadDenom`. -/
theorem silversteinQuadDenom_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam₁ lam₂ : ℝ) : silversteinQuadDenom n hS lam₁ lam₂ = 1 - (n : ℝ)⁻¹ *
      (S * silversteinMasterResolvent n hS lam₁ * S *
        silversteinMasterResolvent n hS lam₂).trace.re := (rfl)

private lemma silversteinQuadDenom_coe_eq {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (silversteinQuadDenom n hS lam₁ lam₂ : ℂ) = 1 - ((n : ℝ)⁻¹ : ℂ) *
      (S * silversteinMasterResolvent n hS lam₁ * S *
        silversteinMasterResolvent n hS lam₂).trace := by
  rw [silversteinQuadDenom_def, trace_quad_master_eq_ofReal hn hS hlam₁ hlam₂, Complex.ofReal_re]
  push_cast; rfl

private lemma inv_n_re_trace_popCov_mul_master {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (n : ℝ)⁻¹ * (S * silversteinMasterResolvent n hS lam).trace.re =
      1 - lam / silversteinRidgeScale n hS lam := by
  have hκ := silversteinRidgeScale_pos hn hS hlam
  have hfp := silversteinRidgeScale_fixedPoint hn hS hlam
  apply mul_left_cancel₀ hκ.ne'
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hκ.ne']; rw [div_eq_mul_inv] at hfp; linarith

private lemma inv_n_sum_eig_div_le {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {γMax σMax τ lam : ℝ} (hγ : (p : ℝ) / n ≤ γMax)
    (hσ : ∀ i, hS.isHermitian.eigenvalues₀ i ≤ σMax) (hσ_nn : 0 ≤ σMax)
    (hτ : 0 < τ) (hlam : lam ∈ Icc τ τ⁻¹) :
    (n : ℝ)⁻¹ * ∑ i, hS.isHermitian.eigenvalues₀ i /
        (hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam) ≤
      1 - τ / (τ⁻¹ + γMax * σMax) := by
  set κ := silversteinRidgeScale n hS lam
  have hlam_pos : 0 < lam := hτ.trans_le hlam.1
  have hκ_pos : 0 < κ := silversteinRidgeScale_pos hn hS hlam_pos
  have htr : (S * silversteinMasterResolvent n hS lam).trace.re =
      ∑ i, hS.isHermitian.eigenvalues₀ i / (hS.isHermitian.eigenvalues₀ i + κ) := by
    rw [trace_mul_silversteinMasterResolvent hn hS hlam_pos, Complex.ofReal_re]
  have hsum_eq := htr ▸ inv_n_re_trace_popCov_mul_master hn hS hlam_pos
  have hfp := htr ▸ silversteinRidgeScale_fixedPoint hn hS hlam_pos
  have hκ_le : κ ≤ τ⁻¹ + γMax * σMax := by
    have hsum_le : (κ / n) * ∑ i,
        hS.isHermitian.eigenvalues₀ i / (hS.isHermitian.eigenvalues₀ i + κ) ≤ γMax * σMax := by
      rw [div_eq_mul_inv, mul_comm κ, mul_assoc, Finset.mul_sum]
      calc (n : ℝ)⁻¹ * ∑ i,
            κ * (hS.isHermitian.eigenvalues₀ i / (hS.isHermitian.eigenvalues₀ i + κ))
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin (Fintype.card (Fin p)), σMax :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_trans (by
              have hti := hS.eigenvalues₀_nonneg i
              rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith) (hσ i)) (by positivity)
        _ = ((p : ℝ) / n) * σMax := by simp [div_eq_mul_inv, mul_assoc, mul_comm]
        _ ≤ γMax * σMax := mul_le_mul_of_nonneg_right hγ hσ_nn
    linarith [hlam.2]
  rw [hsum_eq]
  have hdiv : τ / (τ⁻¹ + γMax * σMax) ≤ lam / κ :=
    (div_le_div_of_nonneg_left hτ.le hκ_pos hκ_le).trans
      (div_le_div_of_nonneg_right hlam.1 hκ_pos.le)
  linarith

/-- **Uniform lower bound on the Silverstein quadratic stability denominator:**
for `λ₁, λ₂ ∈ [τ, τ⁻¹]`, `τ / (τ⁻¹ + γMax * σMax) ≤ silversteinQuadDenom n hS λ₁ λ₂`. -/
theorem silversteinQuadDenom_ge {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {γMax σMax τ lam₁ lam₂ : ℝ} (hγ : (p : ℝ) / n ≤ γMax)
    (hσ : ∀ i, hS.isHermitian.eigenvalues₀ i ≤ σMax) (hσ_nn : 0 ≤ σMax)
    (hτ : 0 < τ) (hlam₁ : lam₁ ∈ Icc τ τ⁻¹) (hlam₂ : lam₂ ∈ Icc τ τ⁻¹) :
    τ / (τ⁻¹ + γMax * σMax) ≤ silversteinQuadDenom n hS lam₁ lam₂ := by
  have h1 := inv_n_sum_eig_div_le hn hS hγ hσ hσ_nn hτ hlam₁
  have h2 := inv_n_sum_eig_div_le hn hS hγ hσ hσ_nn hτ hlam₂
  have hl₁ : 0 < lam₁ := hτ.trans_le hlam₁.1; have hl₂ : 0 < lam₂ := hτ.trans_le hlam₂.1
  have hκ₁ := silversteinRidgeScale_pos hn hS hl₁; have hκ₂ := silversteinRidgeScale_pos hn hS hl₂
  rw [silversteinQuadDenom_def, trace_quad_master_eq_ofReal hn hS hl₁ hl₂, Complex.ofReal_re]
  have hpt (i : Fin (Fintype.card (Fin p))) :
      hS.isHermitian.eigenvalues₀ i ^ 2 /
        ((hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam₁) *
          (hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam₂)) ≤
      (1 / 2 : ℝ) * (hS.isHermitian.eigenvalues₀ i /
          (hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam₁)) +
        (1 / 2 : ℝ) * (hS.isHermitian.eigenvalues₀ i /
          (hS.isHermitian.eigenvalues₀ i + silversteinRidgeScale n hS lam₂)) := by
    set ti := hS.isHermitian.eigenvalues₀ i; have hti := hS.eigenvalues₀_nonneg i
    set a := ti / (ti + silversteinRidgeScale n hS lam₁)
    set b := ti / (ti + silversteinRidgeScale n hS lam₂)
    have ha : 0 ≤ a ∧ a ≤ 1 := ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hb : 0 ≤ b ∧ b ≤ 1 := ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    rw [show ti ^ 2 / ((ti + silversteinRidgeScale n hS lam₁) *
        (ti + silversteinRidgeScale n hS lam₂)) = a * b by simp only [a, b, div_mul_div_comm, sq]]
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at hsum; linarith

/-- Strict positivity of `silversteinQuadDenom` for `λ₁, λ₂ > 0`. -/
theorem silversteinQuadDenom_pos {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < silversteinQuadDenom n hS lam₁ lam₂ := by
  let τ := min (min lam₁ lam₁⁻¹) (min lam₂ lam₂⁻¹)
  have hτ : 0 < τ := lt_min (lt_min hlam₁ (inv_pos.mpr hlam₁)) (lt_min hlam₂ (inv_pos.mpr hlam₂))
  have hσ_nn : 0 ≤ ∑ i, hS.isHermitian.eigenvalues₀ i :=
    Finset.sum_nonneg fun i _ ↦ hS.eigenvalues₀_nonneg i
  have hge := silversteinQuadDenom_ge hn hS (γMax := (p : ℝ) / n) le_rfl
    (fun i ↦ Finset.single_le_sum (fun j _ ↦ hS.eigenvalues₀_nonneg j)
      (Finset.mem_univ i)) hσ_nn hτ
    ⟨(min_le_left _ _).trans (min_le_left _ _),
      (le_inv_comm₀ hτ hlam₁).mp ((min_le_left _ _).trans (min_le_right _ _))⟩
    ⟨(min_le_right _ _).trans (min_le_left _ _),
      (le_inv_comm₀ hτ hlam₂).mp ((min_le_right _ _).trans (min_le_right _ _))⟩
  exact lt_of_lt_of_le (div_pos hτ (by positivity)) hge

/-- Knowles–Yin / Ledoit–Péché deterministic quadratic resolvent surrogate `M̄_n(B; λ₁, λ₂)`. -/
def knowlesYinQuadSurrogate {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (B : Matrix (Fin p) (Fin p) ℂ) (lam₁ lam₂ : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  anisotropicRidgeSurrogate n hS lam₁ * B * anisotropicRidgeSurrogate n hS lam₂ +
    ((((n : ℝ)⁻¹ : ℂ) * (S * silversteinMasterResolvent n hS lam₁ * B *
      silversteinMasterResolvent n hS lam₂).trace) / (silversteinQuadDenom n hS lam₁ lam₂ : ℂ)) •
      (anisotropicRidgeSurrogate n hS lam₁ * S * anisotropicRidgeSurrogate n hS lam₂)

/-- Definitional expansion of `ProbabilityTheory.knowlesYinQuadSurrogate`. -/
theorem knowlesYinQuadSurrogate_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (B : Matrix (Fin p) (Fin p) ℂ) (lam₁ lam₂ : ℝ) :
    knowlesYinQuadSurrogate n hS B lam₁ lam₂ =
      anisotropicRidgeSurrogate n hS lam₁ * B * anisotropicRidgeSurrogate n hS lam₂ +
        ((((n : ℝ)⁻¹ : ℂ) * (S * silversteinMasterResolvent n hS lam₁ * B *
          silversteinMasterResolvent n hS lam₂).trace) /
          (silversteinQuadDenom n hS lam₁ lam₂ : ℂ)) •
          (anisotropicRidgeSurrogate n hS lam₁ * S * anisotropicRidgeSurrogate n hS lam₂) := (rfl)

/-- Scalar homogeneity of `knowlesYinQuadSurrogate` in the test matrix `B`. -/
theorem knowlesYinQuadSurrogate_smul {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (c : ℂ) (B : Matrix (Fin p) (Fin p) ℂ) (lam₁ lam₂ : ℝ) :
    knowlesYinQuadSurrogate n hS (c • B) lam₁ lam₂ =
      c • knowlesYinQuadSurrogate n hS B lam₁ lam₂ := by
  simp only [knowlesYinQuadSurrogate_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_add, smul_smul]; congr 2; ring

/-- Derivative factor `κ_n'(λ) = (silversteinQuadDenom n hS λ λ)⁻¹` of the effective ridge scale. -/
def silversteinRidgeDerivFactor {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) : ℝ :=
  (silversteinQuadDenom n hS lam lam)⁻¹

/-- Definitional expansion of `ProbabilityTheory.silversteinRidgeDerivFactor`. -/
theorem silversteinRidgeDerivFactor_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (lam : ℝ) :
    silversteinRidgeDerivFactor n hS lam = (silversteinQuadDenom n hS lam lam)⁻¹ := (rfl)

/-- **Exact ridge bias surrogate identity:**
`λ² M̄_n(Σ; λ, λ) = κ_n'(λ) κ_n(λ)² M_n(λ) Σ M_n(λ)`. -/
theorem mul_knowlesYinQuadSurrogate_popCov_eq {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((lam ^ 2 : ℝ) : ℂ) • knowlesYinQuadSurrogate n hS S lam lam =
      ((silversteinRidgeDerivFactor n hS lam * silversteinRidgeScale n hS lam ^ 2 : ℝ) : ℂ) •
        (silversteinMasterResolvent n hS lam * S * silversteinMasterResolvent n hS lam) := by
  rw [knowlesYinQuadSurrogate_def, silversteinRidgeDerivFactor_def, anisotropicRidgeSurrogate_def]
  have hsc := silversteinQuadDenom_coe_eq hn hS hlam hlam
  set M := silversteinMasterResolvent n hS lam; set D := silversteinQuadDenom n hS lam lam
  have hD_ne : (D : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (silversteinQuadDenom_pos hn hS hlam hlam).ne'
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hnum : (n : ℂ)⁻¹ * (S * M * S * M).trace = 1 - (D : ℂ) := by
    push_cast at hsc; linear_combination hsc
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← add_smul]
  congr 1; push_cast; rw [hnum]; field_simp [hD_ne, hlam_ne]; ring

/-- **Exact ridge variance resolvent surrogate identity:**
`R̄_n(λ) - λ M̄_n(I_p; λ, λ) = κ_n'(λ) Σ M_n(λ) M_n(λ)`. -/
theorem anisotropicRidgeSurrogate_sub_mul_knowlesYinQuadSurrogate_one {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    anisotropicRidgeSurrogate n hS lam - (lam : ℂ) • knowlesYinQuadSurrogate n hS 1 lam lam =
      (silversteinRidgeDerivFactor n hS lam : ℂ) •
        (S * silversteinMasterResolvent n hS lam * silversteinMasterResolvent n hS lam) := by
  rw [knowlesYinQuadSurrogate_def, silversteinRidgeDerivFactor_def, anisotropicRidgeSurrogate_def]
  set κ := silversteinRidgeScale n hS lam; set M := silversteinMasterResolvent n hS lam
  set D := silversteinQuadDenom n hS lam lam
  have hκ_ne : (κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (silversteinRidgeScale_pos hn hS hlam).ne'
  have hD_ne : (D : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (silversteinQuadDenom_pos hn hS hlam hlam).ne'
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have ⟨hMS, hSM⟩ := master_mul_popCov hn hS hlam
  have hT1 : (1 : ℂ) - ((n : ℝ)⁻¹ : ℂ) * (S * M).trace = ((lam / κ : ℝ) : ℂ) := by
    have htr := trace_mul_silversteinMasterResolvent hn hS hlam
    have hre := congrArg Complex.ofReal (inv_n_re_trace_popCov_mul_master hn hS hlam)
    rw [htr, Complex.ofReal_re] at hre; rw [htr]; push_cast at hre ⊢; linear_combination -hre
  have hDeq : (D : ℂ) = ((lam / κ : ℝ) : ℂ) + (κ : ℂ) * ((n : ℝ)⁻¹ : ℂ) * (S * M * M).trace := by
    have hq : S * M * S * M = S * M - (κ : ℂ) • (S * M * M) := by
      rw [Matrix.mul_assoc S M S, hMS, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [silversteinQuadDenom_coe_eq hn hS hlam hlam, hq, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]; linear_combination hT1
  simp only [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
  rw [show M * S * M = S * M * M by rw [hMS, hSM]]
  generalize hT_def : (((n : ℝ)⁻¹ : ℂ) * (S * M * M).trace) = T
  have hT : T = ((D : ℂ) - (lam : ℂ) / (κ : ℂ)) / (κ : ℂ) := by
    rw [eq_div_iff hκ_ne, ← hT_def]; push_cast at hDeq ⊢; linear_combination -hDeq
  rw [hT, show S * M * M = M - (κ : ℂ) • (M * M) by
    rw [hSM, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; field_simp [hlam_ne, hκ_ne, hD_ne]; ring

/-- **Exact ridge variance trace identity:**
`n⁻¹ Re Tr(Σ (R̄_n(λ) - λ M̄_n(I_p; λ, λ))) = κ_n'(λ) - 1`. -/
theorem trace_popCov_mul_anisotropicRidgeSurrogate_sub_eq {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (n : ℝ)⁻¹ * (S * (anisotropicRidgeSurrogate n hS lam -
        (lam : ℂ) • knowlesYinQuadSurrogate n hS 1 lam lam)).trace.re =
      silversteinRidgeDerivFactor n hS lam - 1 := by
  have hc : (((n : ℝ)⁻¹ : ℝ) : ℂ) * (S * (anisotropicRidgeSurrogate n hS lam -
      (lam : ℂ) • knowlesYinQuadSurrogate n hS 1 lam lam)).trace =
      ((silversteinRidgeDerivFactor n hS lam - 1 : ℝ) : ℂ) := by
    rw [anisotropicRidgeSurrogate_sub_mul_knowlesYinQuadSurrogate_one hn hS hlam,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, silversteinRidgeDerivFactor_def]
    have hsc := silversteinQuadDenom_coe_eq hn hS hlam hlam
    set M := silversteinMasterResolvent n hS lam; set D := silversteinQuadDenom n hS lam lam
    have hD_ne : (D : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (silversteinQuadDenom_pos hn hS hlam hlam).ne'
    have ⟨hMS, hSM⟩ := master_mul_popCov hn hS hlam
    have hcomm : S * (S * M * M) = S * M * S * M := by
      conv_lhs => rw [← Matrix.mul_assoc S (S * M) M, hSM, ← hMS, ← Matrix.mul_assoc S M S]
    have htr : (n : ℂ)⁻¹ * (S * M * S * M).trace = 1 - (D : ℂ) := by
      push_cast at hsc; linear_combination hsc
    rw [hcomm]; push_cast
    rw [show (n : ℂ)⁻¹ * ((D : ℂ)⁻¹ * (S * M * S * M).trace) =
      (D : ℂ)⁻¹ * ((n : ℂ)⁻¹ * (S * M * S * M).trace) by ring, htr]; field_simp [hD_ne]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congrArg Complex.re hc

end QuadraticSurrogateAlgebra

/-! ### Anisotropic ridge regression, conditional risk decomposition, and fluctuation bounds -/

section AnisotropicRidgeRisk

/-- Sample ridge resolvent `R_n(λ) = (Q_n + λ I_p)⁻¹`. -/
def anisotropicRidgeResolvent {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  (S.anisotropicSampleCov X + (lam : ℂ) • 1)⁻¹

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeResolvent`. -/
theorem anisotropicRidgeResolvent_def {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) :
    anisotropicRidgeResolvent S X lam = (S.anisotropicSampleCov X + (lam : ℂ) • 1)⁻¹ := (rfl)

/-- Linear-model response vector `y = √n Xᴴ Σ^{1/2} β + ε`. -/
def anisotropicRidgeResponse {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (β : Fin p → ℂ) (ε : Fin n → ℂ) : Fin n → ℂ :=
  ((Real.sqrt n : ℝ) : ℂ) • (Xᴴ * CFC.sqrt S).mulVec β + ε

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeResponse`. -/
theorem anisotropicRidgeResponse_def {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (β : Fin p → ℂ) (ε : Fin n → ℂ) :
    anisotropicRidgeResponse S X β ε =
      ((Real.sqrt n : ℝ) : ℂ) • (Xᴴ * CFC.sqrt S).mulVec β + ε := (rfl)

/-- Ridge regression estimator `β̂_λ = n⁻¹/² R_n(λ) Σ^{1/2} X y`. -/
def anisotropicRidgeEstimator {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) (y : Fin n → ℂ) : Fin p → ℂ :=
  (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • (anisotropicRidgeResolvent S X lam * CFC.sqrt S * X).mulVec y

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeEstimator`. -/
theorem anisotropicRidgeEstimator_def {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) (y : Fin n → ℂ) :
    anisotropicRidgeEstimator S X lam y = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) •
      (anisotropicRidgeResolvent S X lam * CFC.sqrt S * X).mulVec y := (rfl)

/-- Conditional ridge regression squared bias `λ² Re(β* R_n(λ) Σ R_n(λ) β)`. -/
def anisotropicRidgeBias {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) (β : Fin p → ℂ) : ℝ :=
  lam ^ 2 * (star β ⬝ᵥ (anisotropicRidgeResolvent S X lam * S *
    anisotropicRidgeResolvent S X lam).mulVec β).re

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeBias`. -/
theorem anisotropicRidgeBias_def {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) (β : Fin p → ℂ) :
    anisotropicRidgeBias S X lam β = lam ^ 2 * (star β ⬝ᵥ (anisotropicRidgeResolvent S X lam * S *
      anisotropicRidgeResolvent S X lam).mulVec β).re := (rfl)

/-- Conditional ridge regression variance `(σ² / n) Re Tr(Σ R_n(λ) Q_n R_n(λ))`. -/
def anisotropicRidgeVariance {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (σ lam : ℝ) : ℝ :=
  (σ ^ 2 / n) * (S * anisotropicRidgeResolvent S X lam * S.anisotropicSampleCov X *
    anisotropicRidgeResolvent S X lam).trace.re

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeVariance`. -/
theorem anisotropicRidgeVariance_def {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) (σ lam : ℝ) :
    anisotropicRidgeVariance S X σ lam = (σ ^ 2 / n) * (S * anisotropicRidgeResolvent S X lam *
      S.anisotropicSampleCov X * anisotropicRidgeResolvent S X lam).trace.re := (rfl)

/-- Deterministic Silverstein asymptotic excess ridge risk
`κ_n'(λ) κ_n(λ)² Re(β* M_n(λ) Σ M_n(λ) β) + σ² (κ_n'(λ) - 1)`. -/
def anisotropicRidgeAsymptoticRisk {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (σ lam : ℝ) (β : Fin p → ℂ) : ℝ :=
  silversteinRidgeDerivFactor n hS lam * silversteinRidgeScale n hS lam ^ 2 *
    (star β ⬝ᵥ (silversteinMasterResolvent n hS lam * S *
      silversteinMasterResolvent n hS lam).mulVec β).re +
    σ ^ 2 * (silversteinRidgeDerivFactor n hS lam - 1)

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeAsymptoticRisk`. -/
theorem anisotropicRidgeAsymptoticRisk_def {p : ℕ} (n : ℕ) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (σ lam : ℝ) (β : Fin p → ℂ) :
    anisotropicRidgeAsymptoticRisk n hS σ lam β =
      silversteinRidgeDerivFactor n hS lam * silversteinRidgeScale n hS lam ^ 2 *
        (star β ⬝ᵥ (silversteinMasterResolvent n hS lam * S *
          silversteinMasterResolvent n hS lam).mulVec β).re +
        σ ^ 2 * (silversteinRidgeDerivFactor n hS lam - 1) := (rfl)

/-- Isotropic centered observation noise `ε` independent of the design matrix `X` with
covariance `𝔼[ε ε*] = σ² I_n`. -/
def IsAnisotropicRidgeNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (X : Ω → Matrix (Fin p) (Fin n) ℂ) (ε : Ω → Fin n → ℂ) (σ : ℝ) : Prop :=
  (∀ i j, Measurable fun ω ↦ X ω i j) ∧ (∀ j, Measurable fun ω ↦ ε ω j) ∧
  IndepFun ε (fun ω (ij : Fin p × Fin n) ↦ X ω ij.1 ij.2) P ∧
  (∀ j, Integrable (fun ω ↦ ε ω j) P ∧ ∫ ω, ε ω j ∂P = 0) ∧
  (∀ j k, Integrable (fun ω ↦ ε ω j * star (ε ω k)) P ∧
    ∫ ω, ε ω j * star (ε ω k) ∂P = if j = k then ((σ ^ 2 : ℝ) : ℂ) else 0)

/-- Definitional expansion of `ProbabilityTheory.IsAnisotropicRidgeNoise`. -/
theorem isAnisotropicRidgeNoise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (X : Ω → Matrix (Fin p) (Fin n) ℂ) (ε : Ω → Fin n → ℂ) (σ : ℝ) :
    IsAnisotropicRidgeNoise P X ε σ ↔
      (∀ i j, Measurable fun ω ↦ X ω i j) ∧ (∀ j, Measurable fun ω ↦ ε ω j) ∧
      IndepFun ε (fun ω (ij : Fin p × Fin n) ↦ X ω ij.1 ij.2) P ∧
      (∀ j, Integrable (fun ω ↦ ε ω j) P ∧ ∫ ω, ε ω j ∂P = 0) ∧
      (∀ j k, Integrable (fun ω ↦ ε ω j * star (ε ω k)) P ∧
        ∫ ω, ε ω j * star (ε ω k) ∂P = if j = k then ((σ ^ 2 : ℝ) : ℂ) else 0) := Iff.rfl

/-- Conditional out-of-sample excess ridge risk `𝔼[‖Σ^{1/2}(β̂_λ - β)‖₂² | σ(X)]`. -/
def anisotropicRidgeCondRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (S : Matrix (Fin p) (Fin p) ℂ) (X : Ω → Matrix (Fin p) (Fin n) ℂ) (ε : Ω → Fin n → ℂ)
    (lam : ℝ) (β : Fin p → ℂ) : Ω → ℝ :=
  P[fun ω ↦ ∑ i : Fin p, ‖(CFC.sqrt S).mulVec
      (anisotropicRidgeEstimator S (X ω) lam (anisotropicRidgeResponse S (X ω) β (ε ω)) - β) i‖ ^ 2
    | MeasurableSpace.comap (fun ω (ij : Fin p × Fin n) ↦ X ω ij.1 ij.2) inferInstance]

/-- Definitional expansion of `ProbabilityTheory.anisotropicRidgeCondRisk`. -/
theorem anisotropicRidgeCondRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {p n : ℕ}
    (S : Matrix (Fin p) (Fin p) ℂ) (X : Ω → Matrix (Fin p) (Fin n) ℂ) (ε : Ω → Fin n → ℂ)
    (lam : ℝ) (β : Fin p → ℂ) : anisotropicRidgeCondRisk P S X ε lam β =
      P[fun ω ↦ ∑ i : Fin p, ‖(CFC.sqrt S).mulVec
          (anisotropicRidgeEstimator S (X ω) lam (anisotropicRidgeResponse S (X ω) β (ε ω)) - β)
          i‖ ^ 2
        | MeasurableSpace.comap (fun ω (ij : Fin p × Fin n) ↦ X ω ij.1 ij.2) inferInstance] := (rfl)

private lemma anisotropicRidgeResolvent_mul_sampleCov {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    anisotropicRidgeResolvent S X lam * S.anisotropicSampleCov X =
      1 - (lam : ℂ) • anisotropicRidgeResolvent S X lam := by
  rw [anisotropicRidgeResolvent_def]
  have hunit := (Matrix.posSemidef_anisotropicSampleCov S X).isUnit_add_smul_one hlam
  have h := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at h; exact eq_sub_iff_add_eq.mpr h

open Matrix.Norms.L2Operator in
private lemma l2_opNorm_anisotropicRidgeResolvent_le {p n : ℕ} (S : Matrix (Fin p) (Fin p) ℂ)
    (X : Matrix (Fin p) (Fin n) ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ‖anisotropicRidgeResolvent S X lam‖ ≤ lam⁻¹ := by
  have hpos := Matrix.posSemidef_anisotropicSampleCov S X
  rw [anisotropicRidgeResolvent_def,
    show S.anisotropicSampleCov X + (lam : ℂ) • 1 =
      S.anisotropicSampleCov X - (-(lam : ℂ)) • 1 by rw [neg_smul, sub_neg_eq_add],
    hpos.isHermitian.l2_opNorm_inv_sub_smul_one (hpos.neg_ofReal_notMem_spectrum hlam)]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hlam.le)).mpr fun k ↦ ?_
  simp only [sub_neg_eq_add, RCLike.ofReal_eq_complex_ofReal, norm_inv]
  rw [← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hpos.eigenvalues_nonneg k])]
  exact inv_anti₀ hlam (by linarith [hpos.eigenvalues_nonneg k])

private lemma sum_norm_sq_ridgeNoiseOp {p n : ℕ} {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef)
    (X : Matrix (Fin p) (Fin n) ℂ) (lam : ℝ) :
    (∑ i : Fin p, ∑ j : Fin n,
        ‖((((Real.sqrt n)⁻¹ : ℝ) : ℂ) •
          (CFC.sqrt S * anisotropicRidgeResolvent S X lam * CFC.sqrt S * X)) i j‖ ^ 2) =
      (n : ℝ)⁻¹ * (S * anisotropicRidgeResolvent S X lam * S.anisotropicSampleCov X *
        anisotropicRidgeResolvent S X lam).trace.re := by
  let B := (((Real.sqrt n)⁻¹ : ℝ) : ℂ) •
    (CFC.sqrt S * anisotropicRidgeResolvent S X lam * CFC.sqrt S * X)
  have hSq_h : (CFC.sqrt S).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1
  have hSq_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hRh : (anisotropicRidgeResolvent S X lam).IsHermitian := by
    rw [anisotropicRidgeResolvent_def]
    exact (Matrix.posSemidef_anisotropicSampleCov S X).isHermitian_inv_add_smul_one lam
  have htr : (∑ i : Fin p, ∑ j : Fin n, ‖B i j‖ ^ 2) = (B * Bᴴ).trace.re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      ← Complex.sq_norm]
  have hBB : B * Bᴴ = (((n : ℝ)⁻¹ : ℝ) : ℂ) • (CFC.sqrt S * anisotropicRidgeResolvent S X lam *
      S.anisotropicSampleCov X * anisotropicRidgeResolvent S X lam * CFC.sqrt S) := by
    dsimp only [B]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← sq, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    congr 1
    simp only [Matrix.conjTranspose_mul, hSq_h.eq, hRh.eq, Matrix.anisotropicSampleCov_def,
      Matrix.mul_assoc]
  rw [htr, hBB, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace_mul_comm _ (CFC.sqrt S)]
  congr 2; simp only [← Matrix.mul_assoc, hSq_sq]

open Matrix.Norms.L2Operator in
private lemma norm_ridgeNoiseOp_entry_le {p n : ℕ} {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (X : Matrix (Fin p) (Fin n) ℂ) {lam : ℝ} (hlam : 0 < lam)
    (i : Fin p) (j : Fin n) :
    ‖((((Real.sqrt n)⁻¹ : ℝ) : ℂ) •
        (CFC.sqrt S * anisotropicRidgeResolvent S X lam * CFC.sqrt S * X)) i j‖ ≤
      Real.sqrt ((n : ℝ)⁻¹ * ((p : ℝ) * (‖S‖ * (2 * lam⁻¹)))) := by
  let R : Matrix (Fin p) (Fin p) ℂ := anisotropicRidgeResolvent S X lam
  let B : Matrix (Fin p) (Fin n) ℂ :=
    (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • (CFC.sqrt S * R * CFC.sqrt S * X)
  have hR : ‖R‖ ≤ lam⁻¹ := l2_opNorm_anisotropicRidgeResolvent_le S X hlam
  have hsingle : ‖B i j‖ ^ 2 ≤ (n : ℝ)⁻¹ * (S * R * S.anisotropicSampleCov X * R).trace.re := by
    rw [← sum_norm_sq_ridgeNoiseOp hS X lam]
    exact (Finset.single_le_sum (f := fun b : Fin n ↦ ‖B i b‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a : Fin p ↦ ∑ b : Fin n, ‖B a b‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hmat_eq : S * R * S.anisotropicSampleCov X * R = S * (R - (lam : ℂ) • (R * R)) := by
    rw [Matrix.mul_assoc S R, anisotropicRidgeResolvent_mul_sampleCov S X hlam, Matrix.mul_assoc,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hle : (n : ℝ)⁻¹ * (S * R * S.anisotropicSampleCov X * R).trace.re ≤
      (n : ℝ)⁻¹ * ((p : ℝ) * (‖S‖ * (2 * lam⁻¹))) := by
    refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) (by positivity)
    rw [hmat_eq]
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (S * (R - (lam : ℂ) • (R * R)))
    rw [Fintype.card_fin] at htr
    refine htr.trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _))) (by positivity))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have hRR : ‖R * R‖ ≤ lam⁻¹ * lam⁻¹ :=
      (norm_mul_le _ _).trans (mul_le_mul hR hR (norm_nonneg _) (by positivity))
    have hmul : lam * ‖R * R‖ ≤ lam⁻¹ :=
      (mul_le_mul_of_nonneg_left hRR hlam.le).trans_eq (by field_simp [hlam.ne'])
    linarith
  change ‖B i j‖ ≤ _
  rw [← Real.sqrt_sq (norm_nonneg (B i j))]; exact Real.sqrt_le_sqrt (hsingle.trans hle)

private lemma measurable_matrix_mul_entry {Ω : Type*} [MeasurableSpace Ω] {l m n : ℕ}
    {A : Ω → Matrix (Fin l) (Fin m) ℂ} {B : Ω → Matrix (Fin m) (Fin n) ℂ}
    (hA : ∀ i k, Measurable fun ω ↦ A ω i k) (hB : ∀ k j, Measurable fun ω ↦ B ω k j)
    (i : Fin l) (j : Fin n) : Measurable fun ω ↦ (A ω * B ω) i j := by
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hA i k).mul (hB k j)

private lemma measurable_matrix_inv_entry {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {A : Ω → Matrix (Fin p) (Fin p) ℂ} (hA : ∀ i j, Measurable fun ω ↦ A ω i j) (i j : Fin p) :
    Measurable fun ω ↦ (A ω)⁻¹ i j := by
  have hdet (M : Ω → Matrix (Fin p) (Fin p) ℂ) (hM : ∀ a b, Measurable fun ω ↦ M ω a b) :
      Measurable fun ω ↦ (M ω).det := by
    rw [show (fun ω ↦ (M ω).det) = fun ω ↦ ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin p, M ω (σ k) k by ext ω; simp [Matrix.det_apply']]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      measurable_const.mul (Finset.measurable_prod Finset.univ fun k _ ↦ hM (σ k) k)
  rw [show (fun ω ↦ (A ω)⁻¹ i j) =
      fun ω ↦ ((A ω).det)⁻¹ * ((A ω).updateRow j (Pi.single i 1)).det by
    ext ω; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]]
  exact (hdet A hA).inv.mul (hdet _ fun a b ↦ by
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact measurable_const
    · simp only [Matrix.updateRow_ne haj]; exact hA a b)

private lemma integrable_finsetSum_re_mul {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {mX : MeasurableSpace Ω} (hmX : mX ≤ mΩ) {a b : ι → Ω → ℂ}
    (ha_m : ∀ j : ι, Measurable[mX, inferInstance] (a j))
    (ha_b : ∀ j : ι, ∃ C : ℝ, ∀ ω, ‖a j ω‖ ≤ C)
    (hb_int : ∀ j : ι, Integrable (b j) P) :
    Integrable (fun ω ↦ ∑ j : ι, (a j ω * b j ω).re) P :=
  integrable_finsetSum _ fun j _ ↦ by
    obtain ⟨C, hC⟩ := ha_b j
    exact Complex.reCLM.integrable_comp ((hb_int j).bdd_mul
      ((stronglyMeasurable_id.comp_measurable (ha_m j)).mono hmX).aestronglyMeasurable
      (Eventually.of_forall hC))

private lemma condExp_finsetSum_re_mul_of_indep {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {mX mε : MeasurableSpace Ω} (hmX : mX ≤ mΩ)
    (hmε : mε ≤ mΩ) (hind : Indep mε mX P) {a b : ι → Ω → ℂ}
    (ha_m : ∀ j : ι, Measurable[mX, inferInstance] (a j))
    (ha_b : ∀ j : ι, ∃ C : ℝ, ∀ ω, ‖a j ω‖ ≤ C)
    (hb_m : ∀ j : ι, Measurable[mε, inferInstance] (b j))
    (hb_int : ∀ j : ι, Integrable (b j) P) :
    P[fun ω ↦ ∑ j : ι, (a j ω * b j ω).re | mX] =ᵐ[P]
      fun ω ↦ ∑ j : ι, (a j ω * ∫ ω', b j ω' ∂P).re := by
  let : MeasurableSpace Ω := mΩ
  have _ : IsFiniteMeasure (P.trim hmX) := isFiniteMeasure_trim hmX
  have hint_prod (j : ι) : Integrable (fun ω ↦ a j ω * b j ω) P := by
    obtain ⟨C, hC⟩ := ha_b j
    exact (hb_int j).bdd_mul
      ((stronglyMeasurable_id.comp_measurable (ha_m j)).mono hmX).aestronglyMeasurable
      (Eventually.of_forall hC)
  rw [show (fun ω ↦ ∑ j : ι, (a j ω * b j ω).re) =
      ∑ j ∈ Finset.univ, fun ω ↦ (a j ω * b j ω).re by ext ω; simp]
  refine (condExp_finsetSum (fun j _ ↦ Complex.reCLM.integrable_comp (hint_prod j)) mX).trans ?_
  have hae (j : ι) : P[fun ω ↦ (a j ω * b j ω).re | mX] =ᵐ[P]
      fun ω ↦ (a j ω * ∫ ω', b j ω' ∂P).re := by
    obtain ⟨C, hC⟩ := ha_b j
    have ha_sm : StronglyMeasurable[mX] (a j) := stronglyMeasurable_id.comp_measurable (ha_m j)
    have hb_sm : StronglyMeasurable[mε] (b j) := stronglyMeasurable_id.comp_measurable (hb_m j)
    have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).comp_condExp_comm (m := mX) (hint_prod j)
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      hmX ha_sm (hb_int j) C (Eventually.of_forall hC)
    filter_upwards [hcomm.symm, hpull, condExp_indep_eq hmε hmX hb_sm hind] with ω h1 h2 h3
    dsimp only [Function.comp_def, Complex.reCLM_apply] at h1
    dsimp only [ContinuousLinearMap.mul_apply'] at h2
    rw [h1, h2, h3]
  filter_upwards [Filter.eventually_all.mpr hae] with ω hω
  rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- **Exact conditional bias–variance decomposition for anisotropic ridge regression:**
under `IsAnisotropicRidgeNoise P X ε σ`, `anisotropicRidgeCondRisk P S X ε λ β` equals
`anisotropicRidgeBias S (X ω) λ β + anisotropicRidgeVariance S (X ω) σ λ` almost surely. -/
theorem anisotropicRidgeCondRisk_ae_eq_bias_add_variance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) {X : Ω → Matrix (Fin p) (Fin n) ℂ} {ε : Ω → Fin n → ℂ} {σ lam : ℝ}
    (hlam : 0 < lam) (hnoise : IsAnisotropicRidgeNoise P X ε σ) (β : Fin p → ℂ) :
    anisotropicRidgeCondRisk P S X ε lam β =ᵐ[P]
      fun ω ↦ anisotropicRidgeBias S (X ω) lam β + anisotropicRidgeVariance S (X ω) σ lam := by
  obtain ⟨hX_m, hε_m, hind, hε_mean, hε_cov⟩ := hnoise
  let mX := MeasurableSpace.comap (fun ω (ij : Fin p × Fin n) ↦ X ω ij.1 ij.2) inferInstance
  let mε := MeasurableSpace.comap ε inferInstance
  let : MeasurableSpace Ω := mΩ
  have hmX : mX ≤ mΩ := (measurable_pi_iff.mpr fun ij : Fin p × Fin n ↦ hX_m ij.1 ij.2).comap_le
  have hmε : mε ≤ mΩ := (measurable_pi_iff.mpr hε_m).comap_le
  have hind_m : Indep mε mX P := hind
  have _ : IsFiniteMeasure (P.trim hmX) := isFiniteMeasure_trim hmX
  let Sq := CFC.sqrt S
  have hSq_herm : Sq.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).1
  have hSq_sq : Sq * Sq = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  let u : Ω → Fin p → ℂ := fun ω ↦
    (-(lam : ℂ)) • (Sq * anisotropicRidgeResolvent S (X ω) lam).mulVec β
  let B : Ω → Matrix (Fin p) (Fin n) ℂ := fun ω ↦
    (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • (Sq * anisotropicRidgeResolvent S (X ω) lam * Sq * X ω)
  have hdecomp (ω : Ω) : (CFC.sqrt S).mulVec (anisotropicRidgeEstimator S (X ω) lam
      (anisotropicRidgeResponse S (X ω) β (ε ω)) - β) = u ω + (B ω).mulVec (ε ω) := by
    have hsq_ne : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hcan : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hsq_ne]
    have hmat : Sq * (anisotropicRidgeResolvent S (X ω) lam * Sq * X ω) * ((X ω)ᴴ * Sq) =
        Sq - (lam : ℂ) • (Sq * anisotropicRidgeResolvent S (X ω) lam) := by
      rw [show Sq * (anisotropicRidgeResolvent S (X ω) lam * Sq * X ω) * ((X ω)ᴴ * Sq) =
          Sq * (anisotropicRidgeResolvent S (X ω) lam * S.anisotropicSampleCov (X ω)) by
        simp [Sq, Matrix.anisotropicSampleCov_def, Matrix.mul_assoc],
        anisotropicRidgeResolvent_mul_sampleCov S (X ω) hlam, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul]
    dsimp only [u, B]
    rw [anisotropicRidgeEstimator_def, anisotropicRidgeResponse_def, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, smul_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, ← smul_assoc, smul_eq_mul, hcan, one_smul, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.smul_mulVec, neg_smul]
    simp only [Sq, Matrix.mul_assoc, Matrix.smul_mulVec]; abel
  have hbias_eq (ω : Ω) : (∑ i : Fin p, ‖u ω i‖ ^ 2) = anisotropicRidgeBias S (X ω) lam β := by
    have hRh : (anisotropicRidgeResolvent S (X ω) lam).IsHermitian := by
      rw [anisotropicRidgeResolvent_def]
      exact (Matrix.posSemidef_anisotropicSampleCov S (X ω)).isHermitian_inv_add_smul_one lam
    have hdot : (∑ i : Fin p, ‖u ω i‖ ^ 2) = (star (u ω) ⬝ᵥ u ω).re := by
      rw [dotProduct, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Pi.star_apply, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
    have hconj : (Sq * anisotropicRidgeResolvent S (X ω) lam)ᴴ *
        (Sq * anisotropicRidgeResolvent S (X ω) lam) =
        anisotropicRidgeResolvent S (X ω) lam * S * anisotropicRidgeResolvent S (X ω) lam := by
      rw [Matrix.conjTranspose_mul, hRh.eq, hSq_herm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Sq Sq, hSq_sq, ← Matrix.mul_assoc]
    have hprod : star (u ω) ⬝ᵥ u ω = ((lam ^ 2 : ℝ) : ℂ) *
        (star β ⬝ᵥ (anisotropicRidgeResolvent S (X ω) lam * S *
          anisotropicRidgeResolvent S (X ω) lam).mulVec β) := by
      dsimp only [u]
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hconj,
        ← Matrix.dotProduct_mulVec, ← mul_assoc,
        show star (-(lam : ℂ)) * -(lam : ℂ) = ((lam ^ 2 : ℝ) : ℂ) by simp [sq]]
    rw [hdot, hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      anisotropicRidgeBias_def]
  have hvar_eq (ω : Ω) : σ ^ 2 * (∑ i : Fin p, ∑ j : Fin n, ‖B ω i j‖ ^ 2) =
      anisotropicRidgeVariance S (X ω) σ lam := by
    rw [sum_norm_sq_ridgeNoiseOp hS (X ω) lam, anisotropicRidgeVariance_def, div_eq_mul_inv,
      ← mul_assoc]
  have hX_mX (i : Fin p) (j : Fin n) : Measurable[mX, inferInstance] fun ω ↦ X ω i j :=
    (measurable_pi_apply (i, j)).comp
      (Measurable.of_comap_le (f := fun ω (ij : Fin p × Fin n) ↦ X ω ij.1 ij.2) le_rfl)
  have hε_mε (j : Fin n) : Measurable[mε, inferInstance] fun ω ↦ ε ω j :=
    (measurable_pi_apply j).comp (Measurable.of_comap_le (f := ε) le_rfl)
  have hR_mX : ∀ i j, Measurable[mX, inferInstance] fun ω ↦
      anisotropicRidgeResolvent S (X ω) lam i j := by
    let : MeasurableSpace Ω := mX
    have hSX := measurable_matrix_mul_entry (A := fun _ ↦ Sq) (fun _ _ ↦ measurable_const) hX_mX
    have hSXX := measurable_matrix_mul_entry hSX
      (fun b a ↦ continuous_star.measurable.comp (hX_mX a b))
    have hQ := measurable_matrix_mul_entry hSXX (B := fun _ ↦ Sq) (fun _ _ ↦ measurable_const)
    intro i j
    simp_rw [anisotropicRidgeResolvent_def, Matrix.anisotropicSampleCov_def]
    exact measurable_matrix_inv_entry (fun a b ↦ (hQ a b).add measurable_const) i j
  have hSR_mX : ∀ i j, Measurable[mX, inferInstance] fun ω ↦
      (Sq * anisotropicRidgeResolvent S (X ω) lam) i j :=
    @measurable_matrix_mul_entry _ mX _ _ _ (fun _ ↦ Sq) _ (fun _ _ ↦ measurable_const) hR_mX
  have hu_mX (i : Fin p) : Measurable[mX, inferInstance] fun ω ↦ u ω i := by
    let : MeasurableSpace Ω := mX
    simp only [u, Pi.smul_apply, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      (hSR_mX i k).mul measurable_const)
  have hu_bdd (i : Fin p) : ∃ C : ℝ, ∀ ω, ‖u ω i‖ ≤ C := by
    open Matrix.Norms.L2Operator in
    refine ⟨|lam| * ∑ k : Fin p, ‖Sq‖ * lam⁻¹ * ‖β k‖, fun ω ↦ ?_⟩
    simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (abs_nonneg lam)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((Matrix.norm_apply_le_l2_opNorm _ i k).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (l2_opNorm_anisotropicRidgeResolvent_le S (X ω) hlam) (norm_nonneg _)))) (norm_nonneg _)
  have hB_mX (i : Fin p) (j : Fin n) : Measurable[mX, inferInstance] fun ω ↦ B ω i j := by
    let : MeasurableSpace Ω := mX
    exact measurable_const.mul (measurable_matrix_mul_entry
      (measurable_matrix_mul_entry hSR_mX (B := fun _ ↦ Sq) (fun _ _ ↦ measurable_const)) hX_mX i j)
  have hB_bdd (i : Fin p) (j : Fin n) : ∃ C : ℝ, ∀ ω, ‖B ω i j‖ ≤ C :=
    ⟨_, fun ω ↦ norm_ridgeNoiseOp_entry_le hS (X ω) hlam i j⟩
  let ac : Fin p × Fin n → Ω → ℂ := fun ij ω ↦ 2 * star (u ω ij.1) * B ω ij.1 ij.2
  let aq : Fin p × (Fin n × Fin n) → Ω → ℂ := fun t ω ↦ B ω t.1 t.2.1 * star (B ω t.1 t.2.2)
  let bq : Fin p × (Fin n × Fin n) → Ω → ℂ := fun t ω ↦ ε ω t.2.1 * star (ε ω t.2.2)
  have hexpand (ω : Ω) : (∑ i : Fin p, ‖u ω i + (B ω).mulVec (ε ω) i‖ ^ 2) =
      (∑ i : Fin p, ‖u ω i‖ ^ 2) + ((∑ ij : Fin p × Fin n, (ac ij ω * ε ω ij.2).re) +
        ∑ t : Fin p × (Fin n × Fin n), (aq t ω * bq t ω).re) := by
    have hre_sq (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
    simp only [ac, aq, bq, Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set a := u ω i; set v := (B ω).mulVec (ε ω) i
    have hsym : (star v * a).re = (star a * v).re := by
      rw [← Complex.conj_re (star a * v), map_mul, Complex.star_def, starRingEnd_self_apply,
        mul_comm]
    have hadd : ‖a + v‖ ^ 2 = ‖a‖ ^ 2 + ((2 * star a * v).re + ‖v‖ ^ 2) := by
      rw [hre_sq (a + v), hre_sq a, hre_sq v, star_add, add_mul, mul_add, mul_add,
        Complex.add_re, Complex.add_re, Complex.add_re, hsym,
        show (2 : ℂ) * star a * v = star a * v + star a * v by ring, Complex.add_re]; ring
    have hcross : (2 * star a * v).re = ∑ j : Fin n, (2 * star a * B ω i j * ε ω j).re := by
      simp only [v, Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum, mul_assoc]
    have hquad : ‖v‖ ^ 2 = ∑ j : Fin n, ∑ k : Fin n,
        (B ω i j * star (B ω i k) * (ε ω j * star (ε ω k))).re := by
      rw [hre_sq v, mul_comm]
      simp only [v, Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum,
        Complex.re_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring
    rw [hadd, hcross, hquad]
  have hac_m (ij : Fin p × Fin n) : Measurable[mX, inferInstance] (ac ij) :=
    (measurable_const.mul (continuous_star.measurable.comp (hu_mX ij.1))).mul (hB_mX ij.1 ij.2)
  have hac_b (ij : Fin p × Fin n) : ∃ C : ℝ, ∀ ω, ‖ac ij ω‖ ≤ C := by
    obtain ⟨Cu, hCu⟩ := hu_bdd ij.1; obtain ⟨CB, hCB⟩ := hB_bdd ij.1 ij.2
    exact ⟨2 * max Cu 0 * max CB 0, fun ω ↦ by
      simp only [ac, norm_mul, Complex.norm_ofNat, norm_star]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ((hCu ω).trans (le_max_left _ _)) zero_le_two)
        ((hCB ω).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)⟩
  have haq_m (t : Fin p × (Fin n × Fin n)) : Measurable[mX, inferInstance] (aq t) :=
    (hB_mX t.1 t.2.1).mul (continuous_star.measurable.comp (hB_mX t.1 t.2.2))
  have haq_b (t : Fin p × (Fin n × Fin n)) : ∃ C : ℝ, ∀ ω, ‖aq t ω‖ ≤ C := by
    obtain ⟨C1, hC1⟩ := hB_bdd t.1 t.2.1; obtain ⟨C2, hC2⟩ := hB_bdd t.1 t.2.2
    exact ⟨max C1 0 * max C2 0, fun ω ↦ by
      simp only [aq, norm_mul, norm_star]
      exact mul_le_mul ((hC1 ω).trans (le_max_left _ _)) ((hC2 ω).trans (le_max_left _ _))
        (norm_nonneg _) (by positivity)⟩
  have hbq_m (t : Fin p × (Fin n × Fin n)) : Measurable[mε, inferInstance] (bq t) :=
    (hε_mε t.2.1).mul (continuous_star.measurable.comp (hε_mε t.2.2))
  have hu2_sm : StronglyMeasurable[mX] (fun ω ↦ ∑ i : Fin p, ‖u ω i‖ ^ 2) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (continuous_norm.pow 2).stronglyMeasurable.comp_measurable (hu_mX i)
  have hu2_int : Integrable (fun ω ↦ ∑ i : Fin p, ‖u ω i‖ ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ by
      obtain ⟨Ci, hCi⟩ := hu_bdd i
      exact Integrable.of_bound (((continuous_norm.pow 2).stronglyMeasurable.comp_measurable
        (hu_mX i)).mono hmX).aestronglyMeasurable (max Ci 0 ^ 2) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hCi ω).trans (le_max_left _ _)) 2)
  have hc_int := integrable_finsetSum_re_mul hmX hac_m hac_b (fun ij ↦ (hε_mean ij.2).1)
  have hq_int : Integrable (fun ω ↦ ∑ t : Fin p × (Fin n × Fin n), (aq t ω * bq t ω).re) P :=
    integrable_finsetSum_re_mul hmX haq_m haq_b (fun t ↦ (hε_cov t.2.1 t.2.2).1)
  have hfn_eq : (fun ω ↦ ∑ i : Fin p, ‖(CFC.sqrt S).mulVec (anisotropicRidgeEstimator S (X ω) lam
        (anisotropicRidgeResponse S (X ω) β (ε ω)) - β) i‖ ^ 2) =
      (fun ω ↦ ∑ i : Fin p, ‖u ω i‖ ^ 2) + ((fun ω ↦ ∑ ij : Fin p × Fin n, (ac ij ω * ε ω ij.2).re)
        + (fun ω ↦ ∑ t : Fin p × (Fin n × Fin n), (aq t ω * bq t ω).re)) := by
    ext ω; simp_rw [hdecomp ω, Pi.add_apply]; exact hexpand ω
  rw [anisotropicRidgeCondRisk_def, hfn_eq]
  have hterm (z : ℂ) : (z * star z * ((σ ^ 2 : ℝ) : ℂ)).re = σ ^ 2 * ‖z‖ ^ 2 := by
    rw [show z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm],
      ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  filter_upwards [condExp_add hu2_int (hc_int.add hq_int) mX, condExp_add hc_int hq_int mX,
    condExp_finsetSum_re_mul_of_indep hmX hmε hind_m hac_m hac_b (fun ij ↦ hε_mε ij.2)
      (fun ij ↦ (hε_mean ij.2).1),
    condExp_finsetSum_re_mul_of_indep hmX hmε hind_m haq_m haq_b hbq_m
      (fun t ↦ (hε_cov t.2.1 t.2.2).1)] with ω h1 h2 hc hq
  simp only [Pi.add_apply] at h1 h2 hc hq
  rw [h1, condExp_of_stronglyMeasurable hmX hu2_sm hu2_int, h2, hc, hq]
  simp only [(hε_mean _).2, mul_zero, Complex.zero_re, Finset.sum_const_zero, zero_add, bq,
    (hε_cov _ _).2, Fintype.sum_prod_type, mul_ite, apply_ite Complex.re, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, aq, hterm, ← Finset.mul_sum, hbias_eq ω, hvar_eq ω]

/-- **Deterministic ridge bias fluctuation reduction bound:** reduces the bias error to the
Knowles–Yin quadratic resolvent error at unit-rescaled `β` and `σMax⁻¹ Σ`. -/
theorem abs_anisotropicRidgeBias_sub_le {p n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosSemidef) (X : Matrix (Fin p) (Fin n) ℂ) {σMax τ lam : ℝ} (hσ : 0 < σMax)
    (hτ : 0 < τ) (hlam : lam ∈ Icc τ τ⁻¹) {β : Fin p → ℂ} (hβ_le : ∑ i : Fin p, ‖β i‖ ^ 2 ≤ 1)
    (hβ_ne : β ≠ 0) :
    |anisotropicRidgeBias S X lam β -
        silversteinRidgeDerivFactor n hS lam * silversteinRidgeScale n hS lam ^ 2 *
          (star β ⬝ᵥ (silversteinMasterResolvent n hS lam * S *
            silversteinMasterResolvent n hS lam).mulVec β).re| ≤
      (τ⁻¹) ^ 2 * σMax *
        ‖star (((Real.sqrt (∑ i : Fin p, ‖β i‖ ^ 2))⁻¹ : ℂ) • β) ⬝ᵥ
          (anisotropicRidgeResolvent S X lam * ((σMax⁻¹ : ℝ) : ℂ) • S *
              anisotropicRidgeResolvent S X lam -
            knowlesYinQuadSurrogate n hS (((σMax⁻¹ : ℝ) : ℂ) • S) lam lam).mulVec
          (((Real.sqrt (∑ i : Fin p, ‖β i‖ ^ 2))⁻¹ : ℂ) • β)‖ := by
  have hlam_pos : 0 < lam := hτ.trans_le hlam.1
  have hsq_pos : 0 < ∑ i : Fin p, ‖β i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hβ_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  set r := Real.sqrt (∑ i : Fin p, ‖β i‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_sq : r ^ 2 = ∑ i : Fin p, ‖β i‖ ^ 2 := Real.sq_sqrt hsq_pos.le
  set u : Fin p → ℂ := ((r⁻¹ : ℝ) : ℂ) • β
  set B₀ : Matrix (Fin p) (Fin p) ℂ := ((σMax⁻¹ : ℝ) : ℂ) • S
  have hS_eq : S = (σMax : ℂ) • B₀ := by simp [B₀, smul_smul, mul_inv_cancel₀ hσ.ne']
  have hβ_eq : β = (r : ℂ) • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  set R := anisotropicRidgeResolvent S X lam
  have h1 : ((silversteinRidgeDerivFactor n hS lam * silversteinRidgeScale n hS lam ^ 2 : ℝ) : ℂ) •
      (silversteinMasterResolvent n hS lam * S * silversteinMasterResolvent n hS lam) =
      ((lam ^ 2 * σMax : ℝ) : ℂ) • knowlesYinQuadSurrogate n hS B₀ lam lam := by
    rw [← mul_knowlesYinQuadSurrogate_popCov_eq hn hS hlam_pos,
      show knowlesYinQuadSurrogate n hS S lam lam =
        (σMax : ℂ) • knowlesYinQuadSurrogate n hS B₀ lam lam by
        rw [← knowlesYinQuadSurrogate_smul, ← hS_eq], smul_smul]; push_cast; rfl
  have hform := congrArg (fun M ↦ (star β ⬝ᵥ M.mulVec β).re) h1
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hform
  have hR_eq : R * S * R = (σMax : ℂ) • (R * B₀ * R) := by
    conv_lhs => arg 1; arg 2; rw [hS_eq]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hlhs : anisotropicRidgeBias S X lam β -
      silversteinRidgeDerivFactor n hS lam * silversteinRidgeScale n hS lam ^ 2 *
        (star β ⬝ᵥ (silversteinMasterResolvent n hS lam * S *
          silversteinMasterResolvent n hS lam).mulVec β).re =
      (lam ^ 2 * σMax * r ^ 2) *
        (star u ⬝ᵥ (R * B₀ * R - knowlesYinQuadSurrogate n hS B₀ lam lam).mulVec u).re := by
    rw [anisotropicRidgeBias_def, hform, hR_eq]; conv_lhs => rw [hβ_eq]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, star_smul,
      Complex.star_def, Complex.conj_ofReal, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; ring
  rw [hlhs, abs_mul, abs_of_nonneg (by positivity)]
  have hcoef : lam ^ 2 * σMax * r ^ 2 ≤ (τ⁻¹) ^ 2 * σMax := by
    rw [hr_sq]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_pos.le hlam.2 2) hσ.le)
      hβ_le hsq_pos.le (by positivity)).trans_eq (mul_one _)
  simpa only [u, Complex.ofReal_inv] using
    mul_le_mul hcoef (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)

/-- **Deterministic ridge variance fluctuation reduction bound:** reduces the variance error to
averaged linear and quadratic resolvent trace errors with normalized test matrix `σMax⁻¹ Σ`. -/
theorem abs_anisotropicRidgeVariance_sub_le {p n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) (X : Matrix (Fin p) (Fin n) ℂ)
    {γMax σMax σ τ lam : ℝ} (hγ : (p : ℝ) / n ≤ γMax) (hσ : 0 < σMax) (hτ : 0 < τ)
    (hlam : lam ∈ Icc τ τ⁻¹) :
    |anisotropicRidgeVariance S X σ lam - σ ^ 2 * (silversteinRidgeDerivFactor n hS lam - 1)| ≤
      (σ ^ 2 * γMax * σMax) *
        ‖(p : ℂ)⁻¹ * ((((σMax⁻¹ : ℝ) : ℂ) • S) *
          (anisotropicRidgeResolvent S X lam - anisotropicRidgeSurrogate n hS lam)).trace‖ +
      (σ ^ 2 * τ⁻¹ * γMax * σMax) *
        ‖(p : ℂ)⁻¹ * ((((σMax⁻¹ : ℝ) : ℂ) • S) *
          (anisotropicRidgeResolvent S X lam * anisotropicRidgeResolvent S X lam -
            knowlesYinQuadSurrogate n hS 1 lam lam)).trace‖ := by
  have hγ_nn : 0 ≤ γMax := le_trans (by positivity) hγ
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [anisotropicRidgeVariance_def, silversteinRidgeDerivFactor_def, silversteinQuadDenom_def,
      Matrix.trace]
  · have hlam_pos : 0 < lam := hτ.trans_le hlam.1
    set A₀ : Matrix (Fin p) (Fin p) ℂ := ((σMax⁻¹ : ℝ) : ℂ) • S
    have hS_eq : S = (σMax : ℂ) • A₀ := by simp [A₀, smul_smul, mul_inv_cancel₀ hσ.ne']
    set R := anisotropicRidgeResolvent S X lam
    have hRQR : R * S.anisotropicSampleCov X * R = R - (lam : ℂ) • (R * R) := by
      rw [anisotropicRidgeResolvent_mul_sampleCov S X hlam_pos, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul]
    set Δ₁ : ℂ := (p : ℂ)⁻¹ * (A₀ * (R - anisotropicRidgeSurrogate n hS lam)).trace
    set Δ₂ : ℂ := (p : ℂ)⁻¹ * (A₀ * (R * R - knowlesYinQuadSurrogate n hS 1 lam lam)).trace
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    have hdiff : anisotropicRidgeVariance S X σ lam -
        σ ^ 2 * (silversteinRidgeDerivFactor n hS lam - 1) =
        (σ ^ 2 * ((p : ℝ) / n) * σMax) * Δ₁.re - (σ ^ 2 * lam * ((p : ℝ) / n) * σMax) * Δ₂.re := by
      rw [anisotropicRidgeVariance_def, ← trace_popCov_mul_anisotropicRidgeSurrogate_sub_eq hn hS
          hlam_pos, Matrix.mul_assoc S, Matrix.mul_assoc S, hRQR]
      have htr1 : (A₀ * (R - anisotropicRidgeSurrogate n hS lam)).trace = (p : ℂ) * Δ₁ := by
        simp [Δ₁, ← mul_assoc, mul_inv_cancel₀ hpC]
      have htr2 : (A₀ * (R * R - knowlesYinQuadSurrogate n hS 1 lam lam)).trace = (p : ℂ) * Δ₂ := by
        simp [Δ₂, ← mul_assoc, mul_inv_cancel₀ hpC]
      have hlin : S * (R - (lam : ℂ) • (R * R)) - S * (anisotropicRidgeSurrogate n hS lam -
            (lam : ℂ) • knowlesYinQuadSurrogate n hS 1 lam lam) =
          (σMax : ℂ) • (A₀ * (R - anisotropicRidgeSurrogate n hS lam)) -
            ((σMax * lam : ℝ) : ℂ) • (A₀ * (R * R - knowlesYinQuadSurrogate n hS 1 lam lam)) := by
        have hmul (M : Matrix (Fin p) (Fin p) ℂ) : S * M = (σMax : ℂ) • (A₀ * M) := by
          conv_lhs => rw [hS_eq]; rw [Matrix.smul_mul]
        rw [hmul, hmul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
          Matrix.mul_sub, Matrix.mul_sub, smul_sub, smul_sub, smul_smul, Complex.ofReal_mul]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hre := congrArg Complex.re (congrArg Matrix.trace hlin)
      simp only [Matrix.trace_sub, Matrix.trace_smul, htr1, htr2, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero] at hre
      rw [div_eq_mul_inv, div_eq_mul_inv]; linear_combination (σ ^ 2 * (n : ℝ)⁻¹) * hre
    rw [hdiff]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (sq_nonneg σ))
        hσ.le) (Complex.abs_re_le_norm Δ₁) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hlam.2 (sq_nonneg σ)) hγ (by positivity) (by positivity)) hσ.le)
        (Complex.abs_re_le_norm Δ₂) (abs_nonneg _) (by positivity)

/-! ### Ridge noise positive and negative witnesses -/

/-- Joint product Rademacher probability measure for independent design matrix and noise vector. -/
def rademacherRidgeMeasure (n : ℕ) : Measure ((Fin n × Fin n → ℝ) × (Fin n → ℝ)) :=
  (rademacherDataMeasure n).prod (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)

/-- Definitional expansion of `ProbabilityTheory.rademacherRidgeMeasure`. -/
theorem rademacherRidgeMeasure_def (n : ℕ) : rademacherRidgeMeasure n =
    (rademacherDataMeasure n).prod
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := (rfl)

/-- `rademacherRidgeMeasure n` is a probability measure. -/
instance isProbabilityMeasure_rademacherRidgeMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherRidgeMeasure n) := by
  rw [rademacherRidgeMeasure_def]; infer_instance

/-- Rademacher observation noise vector `ε_j(ω) = ω.2 j` embedded in `ℂ`. -/
def rademacherNoiseVec (n : ℕ) (ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ)) (j : Fin n) : ℂ :=
  (ω.2 j : ℂ)

/-- Coordinate evaluation of `ProbabilityTheory.rademacherNoiseVec`. -/
@[simp, grind =] theorem rademacherNoiseVec_apply (n : ℕ)
    (ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ)) (j : Fin n) :
    rademacherNoiseVec n ω j = (ω.2 j : ℂ) := (rfl)

/-- Positive witness: `rademacherNoiseVec n` satisfies `IsAnisotropicRidgeNoise` at unit scale
`σ = 1` against `rademacherDataMatrix n ∘ Prod.fst`. -/
theorem isAnisotropicRidgeNoise_rademacher (n : ℕ) :
    IsAnisotropicRidgeNoise (rademacherRidgeMeasure n)
      (fun ω ↦ rademacherDataMatrix n ω.1) (rademacherNoiseVec n) 1 := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  have hmp_snd : MeasurePreserving Prod.snd (rademacherRidgeMeasure n) ν := by
    rw [rademacherRidgeMeasure_def]; exact measurePreserving_snd
  have hmp_j (j : Fin n) : MeasurePreserving (fun ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ) ↦ ω.2 j)
      (rademacherRidgeMeasure n) TauCeti.Probability.rademacherMeasure :=
    (measurePreserving_eval _ j).comp hmp_snd
  have hae_j (j : Fin n) : ∀ᵐ ω ∂(rademacherRidgeMeasure n), ‖(ω.2 j : ℂ)‖ ≤ 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hmp_j j).map_eq] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  have hind_jk {j k : Fin n} (hjk : j ≠ k) :
      IndepFun (fun ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ) ↦ ω.2 j) (fun ω ↦ ω.2 k)
        (rademacherRidgeMeasure n) := by
    have hpi := (iIndepFun_pi (μ := fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)).indepFun hjk
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
    intro s t hs ht
    have hpre (l : Fin n) (u : Set ℝ) (hu : MeasurableSet u) :
        rademacherRidgeMeasure n ((fun ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ) ↦ ω.2 l) ⁻¹' u) =
          ν ((fun v : Fin n → ℝ ↦ v l) ⁻¹' u) :=
      hmp_snd.measure_preimage (measurable_pi_apply l hu).nullMeasurableSet
    rw [hpre j s hs, hpre k t ht, ← hpi s t hs ht]
    exact hmp_snd.measure_preimage
      (((measurable_pi_apply j hs).inter (measurable_pi_apply k ht)).nullMeasurableSet)
  have hmeas_X (i j : Fin n) :
      Measurable fun ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ) ↦ rademacherDataMatrix n ω.1 i j := by
    simp_rw [rademacherDataMatrix_apply]
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((measurable_pi_apply (i, j)).comp measurable_fst))
  have hmeas_ε (j : Fin n) :
      Measurable fun ω : (Fin n × Fin n → ℝ) × (Fin n → ℝ) ↦ rademacherNoiseVec n ω j := by
    simp_rw [rademacherNoiseVec_apply]
    exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
  have hint_ε (j : Fin n) : Integrable (fun ω ↦ rademacherNoiseVec n ω j)
      (rademacherRidgeMeasure n) :=
    Integrable.of_bound (hmeas_ε j).aestronglyMeasurable 1 (hae_j j)
  have hmean_ε (j : Fin n) : ∫ ω, rademacherNoiseVec n ω j ∂(rademacherRidgeMeasure n) = 0 := by
    simp_rw [rademacherNoiseVec_apply]
    rw [integral_comp_of_measurePreserving_rademacher (hmp_j j)
      (g := fun x : ℝ ↦ (x : ℂ)) Complex.continuous_ofReal]; simp [Complex.real_smul]
  refine ⟨hmeas_X, hmeas_ε, ?_, fun j ↦ ⟨hint_ε j, hmean_ε j⟩, fun j k ↦ ?_⟩
  · rw [rademacherRidgeMeasure_def]
    exact (indepFun_prod (μ := rademacherDataMeasure n) (ν := ν)
      (X := fun u (ij : Fin n × Fin n) ↦ rademacherDataMatrix n u ij.1 ij.2)
      (Y := fun v j ↦ (v j : ℂ))
      (measurable_pi_iff.mpr fun ij ↦ by
        simp_rw [rademacherDataMatrix_apply]
        exact Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_pi_apply ij)))
      (measurable_pi_iff.mpr fun j ↦
        Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j))).symm
  · by_cases hjk : j = k
    · subst hjk
      refine ⟨Integrable.of_bound
        ((hmeas_ε j).mul (continuous_star.measurable.comp (hmeas_ε j))).aestronglyMeasurable 1
        (by filter_upwards [hae_j j] with ω hω; simpa [norm_mul] using
          mul_le_mul hω hω (norm_nonneg _) zero_le_one), ?_⟩
      simp_rw [rademacherNoiseVec_apply]
      rw [integral_comp_of_measurePreserving_rademacher (hmp_j j)
        (g := fun x : ℝ ↦ (x : ℂ) * star (x : ℂ))
        (Complex.continuous_ofReal.mul (continuous_star.comp Complex.continuous_ofReal))]
      simp [Complex.real_smul]; norm_num
    · have hindC : IndepFun (fun ω ↦ rademacherNoiseVec n ω j)
          (fun ω ↦ star (rademacherNoiseVec n ω k)) (rademacherRidgeMeasure n) :=
        (hind_jk hjk).comp Complex.measurable_ofReal
          (continuous_star.measurable.comp Complex.measurable_ofReal)
      have hint_s : Integrable (fun ω ↦ star (rademacherNoiseVec n ω k))
          (rademacherRidgeMeasure n) :=
        Integrable.of_bound (continuous_star.measurable.comp (hmeas_ε k)).aestronglyMeasurable 1
          (by filter_upwards [hae_j k] with ω hω; simpa using hω)
      refine ⟨hindC.integrable_mul (hint_ε j) hint_s, ?_⟩
      simp only [hjk, ↓reduceIte]
      rw [hindC.integral_fun_mul_eq_mul_integral (hint_ε j).aestronglyMeasurable
        hint_s.aestronglyMeasurable, hmean_ε j, zero_mul]

/-- Negative witness: for `n ≥ 1`, constant noise `ε ≡ 2` fails `IsAnisotropicRidgeNoise`. -/
theorem not_isAnisotropicRidgeNoise_const_two {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    ¬ IsAnisotropicRidgeNoise (rademacherRidgeMeasure n)
      (fun ω ↦ rademacherDataMatrix n ω.1) (fun _ _ ↦ (2 : ℂ)) σ := by
  intro h; have h0 := (h.2.2.2.1 ⟨0, hn⟩).2; simp at h0

end AnisotropicRidgeRisk

end ProbabilityTheory
