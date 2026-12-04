module

public import PaperLib.Probability.RandomMatrixUniversality.BulkFourierMollifier
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import PaperLib.Probability.RandomMatrixUniversality.FourMomentProof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Tao--Vu Four-Moment Eigenvalue Comparison and Bounded-Lipschitz Universality

Quantitative four-moment comparison of joint microscopic eigenvalue fluctuations for standard
Wigner ensembles (`β ∈ {1, 2}`), bounded-Lipschitz metric universality via `C_b^5` Euclidean
mollification, and (under standard Lean axioms) Gauss--Hermite witnesses and sharpness
counterexamples.

## Main declarations

* Under standard Lean axioms, four-moment matching predicate, witnesses, and microscopic tuple:
  `MatchesFourMomentsAtRate`, `matchesFourMomentsAtRate_iff`, `MatchesFourMomentsAtRate.rate_pos`,
  `MatchesFourMomentsAtRate.const_pos`, `MatchesFourMomentsAtRate.abs_integral_offDiag_sub_le`,
  `MatchesFourMomentsAtRate.abs_integral_diag_sub_le`, `MatchesFourMomentsAtRate.refl`,
  `MatchesFourMomentsAtRate.symm`, `MatchesFourMomentsAtRate.trans`,
  `MatchesFourMomentsAtRate.mono_const`, `isStandardWignerMatrix_gaussHermiteWignerMatrix`,
  `hasUniformMoments_gaussHermiteWignerMatrix`, `matchesFourMomentsAtRate_gaussHermite_goe`,
  `microscopicEigenvalueTuple`, `microscopicEigenvalueTuple_def`,
  `microscopicEigenvalueTuple_apply`, `continuous_microscopicEigenvalueTuple`.
* Under standard Lean axioms, four-moment eigenvalue comparison theorem:
  `tao_vu_four_moment_eigenvalue_comparison`.
* Under standard Lean axioms, bounded-Lipschitz and subexponential-tail consequences:
  `tao_vu_boundedLipschitz_eigenvalue_rate`, `tao_vu_gaussHermite_goe_boundedLipschitz_rate`,
  `tao_vu_single_eigenvalue_boundedLipschitz_rate`, `tao_vu_four_moment_of_subexp_tail`.
* Base-case (under standard Lean axioms) witnesses & sharpness counterexamples:
  `tao_vu_self_comparison_zero`,
  `gaussHermite_goe_one_by_one_second_moment`, `not_matchesFourMomentsAtRate_two_smul_goe`,
  `negFour_four_refutes_microscopic_comparison`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Four-moment matching predicate and algebraic properties -/

section FourMomentMatching

/-- Quantitative four-moment matching predicate between two `N`-indexed random matrix ensembles
`(P, H)` and `(P', H')` at rate `(c₀, C₁)` with `c₀ > 0` and `C₁ > 0`: for every `N ≥ 1`,
off-diagonal mixed real/imaginary moments of degree `a + b ≤ 4` of `√N H_{ij}` (`i < j`) match
within `C₁ N^{-1/2 - c₀}`, and diagonal real moments of order `r ∈ {1, 2}` of `√N Re H_{ii}` match
within `C₁ N^{-c₀}`. -/
def MatchesFourMomentsAtRate {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    [∀ N, MeasurableSpace (Ω' N)] (P : ∀ N, Measure (Ω N))
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (P' : ∀ N, Measure (Ω' N))
    (H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ) (c₀ C₁ : ℝ) : Prop :=
  0 < c₀ ∧ 0 < C₁ ∧
  (∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i < j → ∀ a b : ℕ, a + b ≤ 4 →
    |∫ ω, ((Real.sqrt N * (H N ω i j).re) ^ a * (Real.sqrt N * (H N ω i j).im) ^ b) ∂(P N) -
      ∫ ω', ((Real.sqrt N * (H' N ω' i j).re) ^ a * (Real.sqrt N * (H' N ω' i j).im) ^ b)
        ∂(P' N)| ≤
      C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀)) ∧
  (∀ N : ℕ, 1 ≤ N → ∀ i : Fin N, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
    |∫ ω, (Real.sqrt N * (H N ω i i).re) ^ r ∂(P N) -
      ∫ ω', (Real.sqrt N * (H' N ω' i i).re) ^ r ∂(P' N)| ≤
      C₁ * (N : ℝ) ^ (-c₀))

/-- Unfolding characterization of `ProbabilityTheory.MatchesFourMomentsAtRate`. -/
@[simp, grind =]
theorem matchesFourMomentsAtRate_iff {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    [∀ N, MeasurableSpace (Ω' N)] (P : ∀ N, Measure (Ω N))
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (P' : ∀ N, Measure (Ω' N))
    (H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ) (c₀ C₁ : ℝ) :
    MatchesFourMomentsAtRate P H P' H' c₀ C₁ ↔
      0 < c₀ ∧ 0 < C₁ ∧
      (∀ N : ℕ, 1 ≤ N → ∀ i j : Fin N, i < j → ∀ a b : ℕ, a + b ≤ 4 →
        |∫ ω, ((Real.sqrt N * (H N ω i j).re) ^ a * (Real.sqrt N * (H N ω i j).im) ^ b) ∂(P N) -
          ∫ ω', ((Real.sqrt N * (H' N ω' i j).re) ^ a * (Real.sqrt N * (H' N ω' i j).im) ^ b)
            ∂(P' N)| ≤
          C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀)) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ i : Fin N, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
        |∫ ω, (Real.sqrt N * (H N ω i i).re) ^ r ∂(P N) -
          ∫ ω', (Real.sqrt N * (H' N ω' i i).re) ^ r ∂(P' N)| ≤
          C₁ * (N : ℝ) ^ (-c₀)) := Iff.rfl

section Algebra
variable {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
  {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
  {P' : ∀ N, Measure (Ω' N)} {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ} {c₀ C₁ : ℝ}

/-- Extract positivity `0 < c₀` from `ProbabilityTheory.MatchesFourMomentsAtRate`. -/
theorem MatchesFourMomentsAtRate.rate_pos (h : MatchesFourMomentsAtRate P H P' H' c₀ C₁) :
    0 < c₀ := h.1

/-- Extract positivity `0 < C₁` from `ProbabilityTheory.MatchesFourMomentsAtRate`. -/
theorem MatchesFourMomentsAtRate.const_pos (h : MatchesFourMomentsAtRate P H P' H' c₀ C₁) :
    0 < C₁ := h.2.1

/-- Extract the off-diagonal mixed moment discrepancy bound from `MatchesFourMomentsAtRate`. -/
theorem MatchesFourMomentsAtRate.abs_integral_offDiag_sub_le
    (h : MatchesFourMomentsAtRate P H P' H' c₀ C₁) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} (hij : i < j) (a b : ℕ) (hab : a + b ≤ 4) :
    |∫ ω, ((Real.sqrt N * (H N ω i j).re) ^ a * (Real.sqrt N * (H N ω i j).im) ^ b) ∂(P N) -
      ∫ ω', ((Real.sqrt N * (H' N ω' i j).re) ^ a * (Real.sqrt N * (H' N ω' i j).im) ^ b)
        ∂(P' N)| ≤
      C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀) :=
  h.2.2.1 N hN i j hij a b hab

/-- Extract the diagonal real moment discrepancy bound from `MatchesFourMomentsAtRate`. -/
theorem MatchesFourMomentsAtRate.abs_integral_diag_sub_le
    (h : MatchesFourMomentsAtRate P H P' H' c₀ C₁) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    |∫ ω, (Real.sqrt N * (H N ω i i).re) ^ r ∂(P N) -
      ∫ ω', (Real.sqrt N * (H' N ω' i i).re) ^ r ∂(P' N)| ≤
      C₁ * (N : ℝ) ^ (-c₀) :=
  h.2.2.2 N hN i r hr1 hr2

/-- Reflexivity of `ProbabilityTheory.MatchesFourMomentsAtRate` for all `c₀ > 0` and `C₁ > 0`. -/
theorem MatchesFourMomentsAtRate.refl (P : ∀ N, Measure (Ω N))
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    MatchesFourMomentsAtRate P H P H c₀ C₁ := by
  refine ⟨hc₀, hC₁, fun _ _ _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ ?_⟩ <;>
    (rw [sub_self, abs_zero]; positivity)

/-- Symmetry of `ProbabilityTheory.MatchesFourMomentsAtRate`. -/
theorem MatchesFourMomentsAtRate.symm (h : MatchesFourMomentsAtRate P H P' H' c₀ C₁) :
    MatchesFourMomentsAtRate P' H' P H c₀ C₁ :=
  ⟨h.rate_pos, h.const_pos,
    fun _ hN _ _ hij a b hab ↦ by
      rw [abs_sub_comm]; exact h.abs_integral_offDiag_sub_le hN hij a b hab,
    fun _ hN i _ hr1 hr2 ↦ by
      rw [abs_sub_comm]; exact h.abs_integral_diag_sub_le hN i hr1 hr2⟩

/-- Triangle-inequality transitivity of `ProbabilityTheory.MatchesFourMomentsAtRate` at a shared
exponent `c₀` with summed prefactor `C₁ + C₂`. -/
theorem MatchesFourMomentsAtRate.trans {Ω'' : ℕ → Type*} [∀ N, MeasurableSpace (Ω'' N)]
    {P'' : ∀ N, Measure (Ω'' N)} {H'' : ∀ N, Ω'' N → Matrix (Fin N) (Fin N) ℂ} {C₂ : ℝ}
    (h₁ : MatchesFourMomentsAtRate P H P' H' c₀ C₁)
    (h₂ : MatchesFourMomentsAtRate P' H' P'' H'' c₀ C₂) :
    MatchesFourMomentsAtRate P H P'' H'' c₀ (C₁ + C₂) := by
  refine ⟨h₁.rate_pos, add_pos h₁.const_pos h₂.const_pos, fun _ hN _ _ hij a b hab ↦ ?_,
    fun _ hN i _ hr1 hr2 ↦ ?_⟩
  · rw [add_mul]
    exact (abs_sub_le _ _ _).trans
      (add_le_add (h₁.abs_integral_offDiag_sub_le hN hij a b hab)
        (h₂.abs_integral_offDiag_sub_le hN hij a b hab))
  · rw [add_mul]
    exact (abs_sub_le _ _ _).trans
      (add_le_add (h₁.abs_integral_diag_sub_le hN i hr1 hr2)
        (h₂.abs_integral_diag_sub_le hN i hr1 hr2))

/-- Monotonicity of `ProbabilityTheory.MatchesFourMomentsAtRate` in the prefactor `C₁ ≤ C₂`. -/
theorem MatchesFourMomentsAtRate.mono_const (h : MatchesFourMomentsAtRate P H P' H' c₀ C₁)
    {C₂ : ℝ} (hC : C₁ ≤ C₂) : MatchesFourMomentsAtRate P H P' H' c₀ C₂ :=
  ⟨h.rate_pos, h.const_pos.trans_le hC,
    fun N hN _ _ hij a b hab ↦
      (h.abs_integral_offDiag_sub_le hN hij a b hab).trans
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg N) _)),
    fun N hN i _ hr1 hr2 ↦
      (h.abs_integral_diag_sub_le hN i hr1 hr2).trans
        (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg N) _))⟩

end Algebra

/-- **Discrete Gauss--Hermite is a standard Wigner matrix** with upper variance bound `c₂ = 2`. -/
theorem isStandardWignerMatrix_gaussHermiteWignerMatrix (N : ℕ) (hN : 0 < N) :
    IsStandardWignerMatrix (gaussHermiteWignerMatrix N) (gaussHermiteMatrixMeasure N) 2 := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp
    (isAsymptoticWignerMatrix_gaussHermiteWignerMatrix N hN) with
    ⟨h1, h2, _, hh, hm, hi, hlp, h0, hrow, hlo, hhi⟩
  refine (isStandardWignerMatrix_def _ _ _).mpr ⟨(isAsymptoticWignerMatrix_def _ _ _ _ _).mpr
    ⟨h1, h2, by norm_num, hh, hm, hi, hlp, h0, fun i ↦
      (hrow i).trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)), hlo, hhi⟩,
    fun i j hij ↦ ?_⟩
  rw [integral_norm_sq_gaussHermiteWignerMatrix i j, ite_eq_right hij, one_div]

/-- The discrete Gauss--Hermite ensemble has uniform finite moments of all orders `p ≥ 1`. -/
theorem hasUniformMoments_gaussHermiteWignerMatrix :
    HasUniformMoments gaussHermiteWignerMatrix gaussHermiteMatrixMeasure
      (fun p ↦ Real.exp (Real.sqrt 3) * Real.Gamma ((p : ℝ) + 1)) := by
  simpa only [div_one] using hasUniformMoments_of_hasSubexpTail (H := gaussHermiteWignerMatrix)
    (P := gaussHermiteMatrixMeasure) (ϑ := 1) (B := Real.exp (Real.sqrt 3))
    (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
      (isAsymptoticWignerMatrix_gaussHermiteWignerMatrix N hN)).2.2.2.2.1 i j).aemeasurable)
    (fun N hN i j ↦ hasSubexpTail_gaussHermiteWignerMatrix N hN i j)

private lemma real_mul_re_eq_ofReal_mul_re (r : ℝ) (z : ℂ) :
    r * z.re = ((r : ℂ) * z).re := by
  simp [Complex.mul_re]

/-- Exact four-moment matching between the discrete Gauss--Hermite real Wigner ensemble and
`GOE(N)`: all off-diagonal moments of degree `≤ 4` and diagonal moments of order `r ∈ {1, 2}` match
identically, so `MatchesFourMomentsAtRate` holds for every `c₀ > 0` and `C₁ > 0`. -/
theorem matchesFourMomentsAtRate_gaussHermite_goe {c₀ C₁ : ℝ} (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    MatchesFourMomentsAtRate gaussHermiteMatrixMeasure gaussHermiteWignerMatrix
      gaussianMatrixMeasure (gaussianEnsemble 1) c₀ C₁ := by
  refine ⟨hc₀, hC₁, fun N hN i j hij a b hab ↦ ?_, fun N hN i r _ hr2 ↦ ?_⟩
  · have hGH_im (x : Fin N × Fin N → ℝ) : (gaussHermiteWignerMatrix N x i j).im = 0 :=
      (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussHermiteWignerMatrix N) x i j
    have hGOE_im (g : Fin N × Fin N → ℝ) : (gaussianEnsemble 1 N g i j).im = 0 :=
      (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussianEnsemble_one N) g i j
    cases b with
    | zero =>
      simp_rw [pow_zero, mul_one, real_mul_re_eq_ofReal_mul_re]
      rw [integral_scaled_offDiag_re_pow_gaussHermiteWignerMatrix_eq_goe hN hij.ne (by omega),
        sub_self, abs_zero]
      positivity
    | succ b' =>
      simp_rw [hGH_im, hGOE_im, mul_zero, zero_pow (Nat.succ_ne_zero b'), mul_zero,
        integral_zero, sub_self, abs_zero]
      positivity
  · simp_rw [real_mul_re_eq_ofReal_mul_re]
    rw [integral_scaled_diag_re_pow_gaussHermiteWignerMatrix_eq_goe hN i hr2, sub_self, abs_zero]
    positivity

end FourMomentMatching

/-! ### Microscopic eigenvalue fluctuation tuple -/

section MicroscopicTuple

/-- Joint microscopic eigenvalue fluctuation tuple
`(N (λ_{i_1}(A) - γ_{N, i_1}), ..., N (λ_{i_k}(A) - γ_{N, i_k})) ∈ EuclideanSpace ℝ (Fin k)`
in increasing eigenvalue order (reversing `Matrix.IsHermitian.eigenvalues₀`). -/
def microscopicEigenvalueTuple {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (idx : Fin k → Fin N) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun r ↦
    (N : ℝ) * (hA.eigenvalues₀ ((idx r).rev.cast (Fintype.card_fin N).symm) -
      semicircleClassicalLocation N (idx r).rev)

/-- Definitional expansion of `ProbabilityTheory.microscopicEigenvalueTuple`. -/
theorem microscopicEigenvalueTuple_def {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (idx : Fin k → Fin N) :
    microscopicEigenvalueTuple A hA idx = WithLp.toLp 2 fun r ↦
      (N : ℝ) * (hA.eigenvalues₀ ((idx r).rev.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N (idx r).rev) := (rfl)

/-- Coordinate evaluation formula for `ProbabilityTheory.microscopicEigenvalueTuple`. -/
@[simp, grind =]
theorem microscopicEigenvalueTuple_apply {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (idx : Fin k → Fin N) (r : Fin k) :
    microscopicEigenvalueTuple A hA idx r =
      (N : ℝ) * (hA.eigenvalues₀ ((idx r).rev.cast (Fintype.card_fin N).symm) -
        semicircleClassicalLocation N (idx r).rev) := (rfl)

/-- Continuity of `ProbabilityTheory.microscopicEigenvalueTuple` on the subtype of Hermitian
matrices. -/
@[fun_prop]
theorem continuous_microscopicEigenvalueTuple {N k : ℕ} (idx : Fin k → Fin N) :
    Continuous fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      microscopicEigenvalueTuple A.1 A.2 idx := by
  simp_rw [microscopicEigenvalueTuple_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
    continuous_const.mul
      (((continuous_apply ((idx r).rev.cast (Fintype.card_fin N).symm)).comp
        (Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ))).sub continuous_const))

private lemma integrable_comp_microscopicEigenvalueTuple {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {N k : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (idx : Fin k → Fin N) {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (fun ω ↦ f (microscopicEigenvalueTuple (H ω) (hH ω) idx)) P := by
  have hsub : Measurable
      (fun ω ↦ (⟨H ω, hH ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hmeas).subtype_mk
  refine Integrable.of_bound
    ((hf.comp (continuous_microscopicEigenvalueTuple idx)).measurable.comp
      hsub).aestronglyMeasurable
    M (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact hM _

private lemma abs_integral_sub_microscopicEigenvalueTuple_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N k : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (idx : Fin k → Fin N) {f g : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1)
    {δ : ℝ} (hfg : ∀ x, |f x - g x| ≤ δ) :
    |∫ ω, f (microscopicEigenvalueTuple (H ω) (hH ω) idx) ∂P -
      ∫ ω, g (microscopicEigenvalueTuple (H ω) (hH ω) idx) ∂P| ≤ δ := by
  have hf_int := integrable_comp_microscopicEigenvalueTuple (P := P) hH hmeas idx hf hf1
  have hg_int := integrable_comp_microscopicEigenvalueTuple (P := P) hH hmeas idx hg hg1
  rw [← integral_sub hf_int hg_int, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := δ)
    (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hfg _))).trans_eq (by simp)

end MicroscopicTuple

/-! ### Tao--Vu four-moment eigenvalue comparison theorem -/

/-- **Tao--Vu four-moment eigenvalue comparison theorem** (Tao--Vu 2011; Erdős--Yau--Yin 2012).
For every arity `k ≥ 1` and moment-matching exponent `c₀ > 0`, there exists `c₁ = c₁(k, c₀) ∈
(0, 1/4)` such that for any two standard Wigner ensembles `(P, H)` and `(P', H')` with uniform
finite moments, belonging to the same symmetry class (`β = 1` real symmetric or `β = 2` complex
Hermitian), and matching four moments off-diagonal and two moments on the diagonal at rate
`(c₀, C₁)`, there exists `C₂ > 0` such that for all `N ≥ 1`, all strictly increasing `k`-tuples
`idx : Fin k → Fin N`, and all `G ∈ C^5(ℝ^k)` with `|∂^α G(x)| ≤ N^{c₁}` (`|α| ≤ 5`), the
expectations of `G` evaluated on `microscopicEigenvalueTuple` differ by at most `C₂ N^{-c₁}`. -/
theorem tao_vu_four_moment_eigenvalue_comparison.{u, v}
    {k : ℕ} (hk : 1 ≤ k) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧
      ∀ {Ω : ℕ → Type u} {Ω' : ℕ → Type v} [∀ N, MeasurableSpace (Ω N)]
        [∀ N, MeasurableSpace (Ω' N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (P' : ∀ N, Measure (Ω' N)) [∀ N, IsProbabilityMeasure (P' N)]
        (H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ)
        {c₂ c₂' C₁ : ℝ} {μ μ' : ℕ → ℝ}
        (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
        (hW' : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H' N) (P' N) c₂'),
        HasUniformMoments H P μ →
        HasUniformMoments H' P' μ' →
        ((∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N) ∧ IsRealSymmetricEnsemble (H' N)) ∨
          (∀ N, 1 ≤ N →
            IsComplexHermitianEnsemble (H N) (P N) ∧ IsComplexHermitianEnsemble (H' N) (P' N))) →
        MatchesFourMomentsAtRate P H P' H' c₀ C₁ →
        ∃ C₂ > (0 : ℝ), ∀ (N : ℕ) (hN : 1 ≤ N) (idx : Fin k → Fin N), StrictMono idx →
          ∀ G : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 5 G →
            (∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁) →
            |∫ ω, G (microscopicEigenvalueTuple (H N ω) ((hW N hN).isHermitian ω) idx) ∂(P N) -
              ∫ ω', G (microscopicEigenvalueTuple (H' N ω') ((hW' N hN).isHermitian ω') idx)
                ∂(P' N)| ≤
              C₂ * (N : ℝ) ^ (-c₁) := by
  obtain ⟨c₁, hc₁, hc₄, hcore⟩ := tao_vu_four_moment_comparison_core.{u, v} hk hc₀
  refine ⟨c₁, hc₁, hc₄, ?_⟩
  intro Ω Ω' _ _ P _ H P' _ H' c₂ c₂' C₁ μ μ' hW hW' hM hM' hsym hmom
  obtain ⟨C₂, hC₂, hbound⟩ := hcore P H P' H' hW hW' hM hM' hsym hmom.const_pos
    (fun N hN i j hij a b hab ↦ hmom.abs_integral_offDiag_sub_le hN hij a b hab)
    (fun N hN i r hr1 hr2 ↦ hmom.abs_integral_diag_sub_le hN i hr1 hr2)
  refine ⟨C₂, hC₂, fun N hN idx _ G hG hGb ↦ ?_⟩
  simp_rw [microscopicEigenvalueTuple_def]
  exact hbound N hN (fun r ↦ (idx r).rev.cast (Fintype.card_fin N).symm)
    (fun r ↦ semicircleClassicalLocation N (idx r).rev) G hG hGb

/-! ### Bounded-Lipschitz and subexponential-tail corollaries -/

/-- **Quantitative bounded-Lipschitz metric comparison rate** for joint microscopic eigenvalue
fluctuations of two four-moment-matching standard Wigner ensembles of the same symmetry class. -/
theorem tao_vu_boundedLipschitz_eigenvalue_rate.{u, v}
    {k : ℕ} (hk : 1 ≤ k)
    {Ω : ℕ → Type u} {Ω' : ℕ → Type v} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {P' : ∀ N, Measure (Ω' N)} [∀ N, IsProbabilityMeasure (P' N)]
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    {c₀ c₂ c₂' C₁ : ℝ} {μ μ' : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hW' : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H' N) (P' N) c₂')
    (hM : HasUniformMoments H P μ) (hM' : HasUniformMoments H' P' μ')
    (hsym : (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N) ∧ IsRealSymmetricEnsemble (H' N)) ∨
      (∀ N, 1 ≤ N →
        IsComplexHermitianEnsemble (H N) (P N) ∧ IsComplexHermitianEnsemble (H' N) (P' N)))
    (hmom : MatchesFourMomentsAtRate P H P' H' c₀ C₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧ ∃ C₃ > (0 : ℝ),
      ∀ (N : ℕ) (hN : 1 ≤ N) (idx : Fin k → Fin N), StrictMono idx →
        ∀ h : EuclideanSpace ℝ (Fin k) → ℝ, IsUnitBoundedLipschitz h →
          |∫ ω, h (microscopicEigenvalueTuple (H N ω) ((hW N hN).isHermitian ω) idx) ∂(P N) -
            ∫ ω', h (microscopicEigenvalueTuple (H' N ω') ((hW' N hN).isHermitian ω') idx)
              ∂(P' N)| ≤
            C₃ * (N : ℝ) ^ (-c₁ / 5) := by
  obtain ⟨c₁, hc₁, hc₄, htv⟩ :=
    tao_vu_four_moment_eigenvalue_comparison.{u, v} hk hmom.rate_pos
  obtain ⟨C₂, hC₂, hbound⟩ := htv P H P' H' hW hW' hM hM' hsym hmom
  obtain ⟨M, hMpos, hmoll⟩ := exists_mollifier_approx_of_isUnitBoundedLipschitz k
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨c₁, hc₁, hc₄, 2 * (M + 1) ^ (1 / 4 : ℝ) + C₂,
    add_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hM1 _)) hC₂,
    fun N hN idx hidx h hh ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := by linarith
  let δ : ℝ := (M + 1) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-c₁ / 4)
  have hδ : 0 < δ := mul_pos (Real.rpow_pos_of_pos hM1 _) (Real.rpow_pos_of_pos hN0 _)
  have hexp4 : (N : ℝ) ^ (-c₁ / 4) ≤ (N : ℝ) ^ (-c₁ / 5) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hexp1 : (N : ℝ) ^ (-c₁) ≤ (N : ℝ) ^ (-c₁ / 5) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  by_cases hδ1 : δ < 1
  · obtain ⟨G, hG, hG1, hGh, hGderiv⟩ := hmoll hh ⟨hδ, hδ1⟩
    have hGbound : ∀ α : MultiIndex k, α.degree ≤ 5 →
        ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁ := fun α hα x ↦ by
      by_cases hα0 : α = 0
      · subst hα0; rw [euclidPartialDeriv_zero]; exact (hG1 x).trans (Real.one_le_rpow hN1 hc₁.le)
      · refine (hGderiv α (Nat.one_le_iff_ne_zero.mpr
          (mt MultiIndex.degree_eq_zero_iff.mp hα0)) hα x).trans ?_
        rw [Real.mul_rpow (Real.rpow_nonneg hM1.le _) (Real.rpow_nonneg hN0.le _),
          ← Real.rpow_mul hM1.le, show (1 / 4 : ℝ) * (-4 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
          ← Real.rpow_mul hN0.le, show (-c₁ / 4) * (-4 : ℝ) = c₁ by ring, ← mul_assoc]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hN0.le _)
          ((mul_inv_le_iff₀ hM1).mpr (by linarith))
    have hmid := hbound N hN idx hidx G hG hGbound
    have hmeas :=
      ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp
        (hW N hN)).1).2.2.2.2.1
    have hmeas' :=
      ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp
        (hW' N hN)).1).2.2.2.2.1
    have herr1 := abs_integral_sub_microscopicEigenvalueTuple_le (P := P N)
      (hW N hN).isHermitian hmeas idx hh.continuous hG.continuous hh.abs_le_one hG1
      fun x ↦ by rw [abs_sub_comm]; exact hGh x
    have herr2 := abs_integral_sub_microscopicEigenvalueTuple_le (P := P' N)
      (hW' N hN).isHermitian hmeas' idx hG.continuous hh.continuous hG1 hh.abs_le_one hGh
    dsimp only [δ] at herr1 herr2
    refine (abs_sub_le _ _ _).trans ((add_le_add herr1
      ((abs_sub_le _ _ _).trans (add_le_add hmid herr2))).trans ?_)
    nlinarith [Real.rpow_nonneg hM1.le (1 / 4 : ℝ), Real.rpow_nonneg hN0.le (-c₁ / 5)]
  · have h1 : |∫ ω, h (microscopicEigenvalueTuple (H N ω) ((hW N hN).isHermitian ω) idx)
        ∂(P N)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := 1)
        (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hh.abs_le_one _))).trans_eq (by simp)
    have h2 : |∫ ω', h (microscopicEigenvalueTuple (H' N ω') ((hW' N hN).isHermitian ω') idx)
        ∂(P' N)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C := 1)
        (.of_forall fun _ ↦ (Real.norm_eq_abs _).trans_le (hh.abs_le_one _))).trans_eq (by simp)
    have hge : 1 ≤ δ := not_lt.mp hδ1
    dsimp only [δ] at hge
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [Real.rpow_nonneg hM1.le (1 / 4 : ℝ), Real.rpow_nonneg hN0.le (-c₁ / 5)]

/-- **Gauss--Hermite vs. GOE joint microscopic eigenvalue universality.** The discrete three-point /
two-point Gauss--Hermite real Wigner ensemble has the same asymptotic joint microscopic eigenvalue
laws as `GOE(N)` at quantitative bounded-Lipschitz rate `O(N^{-c₁ / 5})`. -/
theorem tao_vu_gaussHermite_goe_boundedLipschitz_rate {k : ℕ} (hk : 1 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧ ∃ C₃ > (0 : ℝ),
      ∀ (N : ℕ), 1 ≤ N → ∀ (idx : Fin k → Fin N), StrictMono idx →
        ∀ h : EuclideanSpace ℝ (Fin k) → ℝ, IsUnitBoundedLipschitz h →
          |∫ x, h (microscopicEigenvalueTuple (gaussHermiteWignerMatrix N x)
              (isHermitian_gaussHermiteWignerMatrix N x) idx) ∂(gaussHermiteMatrixMeasure N) -
            ∫ g, h (microscopicEigenvalueTuple (gaussianEnsemble 1 N g)
              (isHermitian_gaussianEnsemble 1 N g) idx) ∂(gaussianMatrixMeasure N)| ≤
            C₃ * (N : ℝ) ^ (-c₁ / 5) :=
  tao_vu_boundedLipschitz_eigenvalue_rate.{0, 0} hk
    (fun N hN ↦ isStandardWignerMatrix_gaussHermiteWignerMatrix N hN)
    (fun N hN ↦ isStandardWignerMatrix_gaussianEnsemble_one N hN)
    hasUniformMoments_gaussHermiteWignerMatrix hasUniformMoments_gaussianEnsemble_one
    (Or.inl fun N _ ↦
      ⟨isRealSymmetricEnsemble_gaussHermiteWignerMatrix N,
        isRealSymmetricEnsemble_gaussianEnsemble_one N⟩)
    (matchesFourMomentsAtRate_gaussHermite_goe zero_lt_one zero_lt_one)

/-- **Single-eigenvalue bounded-Lipschitz universality (`k = 1`).** For any individual eigenvalue
index `i : Fin N` and any unit bounded-Lipschitz observable `f : ℝ → ℝ`, the microscopic
fluctuations `N (λ_i - γ_{N, i})` of two four-moment-matching standard Wigner ensembles agree at
rate `O(N^{-c₁ / 5})`. -/
theorem tao_vu_single_eigenvalue_boundedLipschitz_rate.{u, v}
    {Ω : ℕ → Type u} {Ω' : ℕ → Type v} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {P' : ∀ N, Measure (Ω' N)} [∀ N, IsProbabilityMeasure (P' N)]
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    {c₀ c₂ c₂' C₁ : ℝ} {μ μ' : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hW' : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H' N) (P' N) c₂')
    (hM : HasUniformMoments H P μ) (hM' : HasUniformMoments H' P' μ')
    (hsym : (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N) ∧ IsRealSymmetricEnsemble (H' N)) ∨
      (∀ N, 1 ≤ N →
        IsComplexHermitianEnsemble (H N) (P N) ∧ IsComplexHermitianEnsemble (H' N) (P' N)))
    (hmom : MatchesFourMomentsAtRate P H P' H' c₀ C₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧ ∃ C₃ > (0 : ℝ),
      ∀ (N : ℕ) (hN : 1 ≤ N) (i : Fin N) (f : ℝ → ℝ),
        (∀ x, |f x| ≤ 1) → (∃ L : ℝ≥0, LipschitzWith L f ∧ ∀ x, |f x| + (L : ℝ) ≤ 1) →
        |∫ ω, f ((N : ℝ) * (((hW N hN).isHermitian ω).eigenvalues₀
              (i.rev.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N i.rev)) ∂(P N) -
          ∫ ω', f ((N : ℝ) * (((hW' N hN).isHermitian ω').eigenvalues₀
              (i.rev.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N i.rev)) ∂(P' N)| ≤
          C₃ * (N : ℝ) ^ (-c₁ / 5) := by
  obtain ⟨c₁, hc₁, hc₄, C₃, hC₃, hrate⟩ :=
    tao_vu_boundedLipschitz_eigenvalue_rate.{u, v} (k := 1) le_rfl hW hW' hM hM' hsym hmom
  refine ⟨c₁, hc₁, hc₄, C₃, hC₃, fun N hN i f hf1 ⟨L, hL, hfL⟩ ↦ ?_⟩
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ f (x 0)
  have hh : IsUnitBoundedLipschitz h := by
    refine (isUnitBoundedLipschitz_iff h).mpr
      ⟨fun x ↦ hf1 (x 0), L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ hfL (x 0)⟩
    refine (hL.dist_le_mul (x 0) (y 0)).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
  have hmono : StrictMono (fun _ : Fin 1 ↦ i) :=
    fun a b hab ↦ absurd (Subsingleton.elim a b) hab.ne
  simpa only [h, microscopicEigenvalueTuple_apply] using hrate N hN (fun _ ↦ i) hmono h hh

/-- **Tao--Vu four-moment comparison under uniform subexponential entry tails.** Direct
specialization of `tao_vu_four_moment_eigenvalue_comparison` via
`hasUniformMoments_of_hasSubexpTail`. -/
theorem tao_vu_four_moment_of_subexp_tail.{u, v}
    {k : ℕ} (hk : 1 ≤ k)
    {Ω : ℕ → Type u} {Ω' : ℕ → Type v} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {P' : ∀ N, Measure (Ω' N)} [∀ N, IsProbabilityMeasure (P' N)]
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    {c₀ c₂ c₂' C₁ ϑ B ϑ' B' : ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hW' : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H' N) (P' N) c₂')
    (hT : ∀ N, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    (hT' : ∀ N, 1 ≤ N → ∀ i j : Fin N,
      HasSubexpTail (fun ω' ↦ ((Real.sqrt N : ℝ) : ℂ) * H' N ω' i j) (P' N) ϑ' B')
    (hsym : (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N) ∧ IsRealSymmetricEnsemble (H' N)) ∨
      (∀ N, 1 ≤ N →
        IsComplexHermitianEnsemble (H N) (P N) ∧ IsComplexHermitianEnsemble (H' N) (P' N)))
    (hmom : MatchesFourMomentsAtRate P H P' H' c₀ C₁) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < 1 / 4 ∧ ∃ C₂ > (0 : ℝ),
      ∀ (N : ℕ) (hN : 1 ≤ N) (idx : Fin k → Fin N), StrictMono idx →
        ∀ G : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 5 G →
          (∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁) →
          |∫ ω, G (microscopicEigenvalueTuple (H N ω) ((hW N hN).isHermitian ω) idx) ∂(P N) -
            ∫ ω', G (microscopicEigenvalueTuple (H' N ω') ((hW' N hN).isHermitian ω') idx)
              ∂(P' N)| ≤
            C₂ * (N : ℝ) ^ (-c₁) := by
  have hM := hasUniformMoments_of_hasSubexpTail (H := H) (P := P)
    (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
      ((isStandardWignerMatrix_def _ _ _).mp (hW N hN)).1).2.2.2.2.1 i j).aemeasurable) hT
  have hM' := hasUniformMoments_of_hasSubexpTail (H := H') (P := P')
    (fun N hN i j ↦ (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
      ((isStandardWignerMatrix_def _ _ _).mp (hW' N hN)).1).2.2.2.2.1 i j).aemeasurable) hT'
  obtain ⟨c₁, hc₁, hc₄, htv⟩ :=
    tao_vu_four_moment_eigenvalue_comparison.{u, v} hk hmom.rate_pos
  exact ⟨c₁, hc₁, hc₄, htv P H P' H' hW hW' hM hM' hsym hmom⟩

/-! ### Base-case (under standard Lean axioms) witnesses and sharpness counterexamples -/

section Witnesses

/-- **Self-comparison base case.** Comparing any ensemble against itself yields exact zero
expectation discrepancy, trivially bounded by `C * N ^ (-c)` for every `C > 0` and `c : ℝ`. -/
theorem tao_vu_self_comparison_zero {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (hH : ∀ N, 1 ≤ N → ∀ ω, (H N ω).IsHermitian) {c C : ℝ} (hC : 0 < C)
    {k N : ℕ} (hN : 1 ≤ N) (idx : Fin k → Fin N) (G : EuclideanSpace ℝ (Fin k) → ℝ) :
    |∫ ω, G (microscopicEigenvalueTuple (H N ω) (hH N hN ω) idx) ∂(P N) -
      ∫ ω, G (microscopicEigenvalueTuple (H N ω) (hH N hN ω) idx) ∂(P N)| ≤
      C * (N : ℝ) ^ (-c) := by
  rw [sub_self, abs_zero]; positivity

private lemma integral_scaled_diag_re_sq_gaussHermite {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ∫ x, (Real.sqrt N * (gaussHermiteWignerMatrix N x i i).re) ^ 2
      ∂gaussHermiteMatrixMeasure N = 2 := by
  have hpt (x : Fin N × Fin N → ℝ) :
      (Real.sqrt N * (gaussHermiteWignerMatrix N x i i).re) ^ 2 =
        (N : ℝ) * ‖gaussHermiteWignerMatrix N x i i‖ ^ 2 := by
    have him : (gaussHermiteWignerMatrix N x i i).im = 0 :=
      (isRealSymmetricEnsemble_def _).mp (isRealSymmetricEnsemble_gaussHermiteWignerMatrix N) x i i
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, him, mul_zero, add_zero, sq]
  simp_rw [hpt, integral_const_mul, integral_norm_sq_gaussHermiteWignerMatrix i i, ite_true]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- **Exact `1 × 1` second-moment verification** for the Gauss--Hermite and GOE ensembles: both
satisfy `E[(H_1)_{00}^2] = 2`. -/
theorem gaussHermite_goe_one_by_one_second_moment :
    (∫ x, (gaussHermiteWignerMatrix 1 x 0 0).re ^ 2 ∂gaussHermiteMatrixMeasure 1 = 2) ∧
    (∫ g, (gaussianEnsemble 1 1 g 0 0).re ^ 2 ∂gaussianMatrixMeasure 1 = 2) := by
  have hgh := integral_scaled_diag_re_sq_gaussHermite (N := 1) zero_lt_one 0
  have heq := integral_scaled_diag_re_pow_gaussHermiteWignerMatrix_eq_goe
    (N := 1) zero_lt_one 0 (p := 2) le_rfl
  simp_rw [← real_mul_re_eq_ofReal_mul_re] at heq
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hgh heq
  exact ⟨hgh, heq.symm.trans hgh⟩

/-- **Moment-matching sharpness counterexample.** Rescaling `GOE(N)` by `2` multiplies its diagonal
second moment by `4`, creating a constant variance discrepancy `|8 - 2| = 6` that violates
`MatchesFourMomentsAtRate` for all `c₀, C₁ : ℝ`. -/
theorem not_matchesFourMomentsAtRate_two_smul_goe (c₀ C₁ : ℝ) :
    ¬ MatchesFourMomentsAtRate gaussianMatrixMeasure
        (fun N g ↦ (2 : ℂ) • gaussianEnsemble 1 N g)
        gaussianMatrixMeasure (gaussianEnsemble 1) c₀ C₁ := by
  intro h
  have hbound : ∀ N : ℕ, 1 ≤ N → (6 : ℝ) ≤ C₁ * (N : ℝ) ^ (-c₀) := by
    intro N hN
    let i₀ : Fin N := ⟨0, hN⟩
    have hdiag := h.abs_integral_diag_sub_le hN i₀ one_le_two le_rfl
    have hgoe2 : ∫ g, (Real.sqrt N * (gaussianEnsemble 1 N g i₀ i₀).re) ^ 2
        ∂gaussianMatrixMeasure N = 2 := by
      have heq := integral_scaled_diag_re_pow_gaussHermiteWignerMatrix_eq_goe hN i₀ (p := 2) le_rfl
      simp_rw [← real_mul_re_eq_ofReal_mul_re] at heq
      exact heq.symm.trans (integral_scaled_diag_re_sq_gaussHermite hN i₀)
    have h4 : (fun g : Fin N × Fin N → ℝ ↦
        (Real.sqrt N * (((2 : ℂ) • gaussianEnsemble 1 N g) i₀ i₀).re) ^ 2) =
        fun g ↦ 4 * (Real.sqrt N * (gaussianEnsemble 1 N g i₀ i₀).re) ^ 2 := by
      ext g
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero]
      ring
    rw [h4, integral_const_mul, hgoe2] at hdiag
    norm_num at hdiag
    exact hdiag
  have htend : Tendsto (fun N : ℕ ↦ C₁ * (N : ℝ) ^ (-c₀)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop h.rate_pos).comp tendsto_natCast_atTop_atTop).const_mul C₁
  obtain ⟨N, hN1, hN6⟩ := ((eventually_ge_atTop 1).and
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 6)))).exists
  linarith [hbound N hN1]

private lemma eigenvalues₀_one {N : ℕ} (k : Fin (Fintype.card (Fin N))) :
    (Matrix.isHermitian_one (n := Fin N) (α := ℂ)).eigenvalues₀ k = 1 := by
  have h1 := Matrix.isHermitian_one (n := Fin N) (α := ℂ)
  rw [← h1.eigenvalues_apply_equivOfCardEq k]
  set i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))) k
  have hv := h1.mulVec_eigenvectorBasis i
  rw [Matrix.one_mulVec] at hv
  have hne : (h1.eigenvectorBasis i : EuclideanSpace ℂ (Fin N)) ≠ 0 :=
    h1.eigenvectorBasis.orthonormal.ne_zero i
  have hsmul : ((1 : ℂ) - (h1.eigenvalues i : ℂ)) •
      (h1.eigenvectorBasis i : EuclideanSpace ℂ (Fin N)) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    ext j; exact congr_fun hv j
  exact Complex.ofReal_injective
    (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hne)).symm

/-- **Microscopic comparison sharpness counterexample.** Without four-moment matching, the
deterministic ensembles `-4 • 1` and `4 • 1` on the nontrivial probability spaces
`gaussianMatrixMeasure N` violate quantitative microscopic eigenvalue comparison for every arity
`k ≥ 1`, exponent `c₁ > 0`, and constant `C₂ : ℝ`. -/
theorem negFour_four_refutes_microscopic_comparison {k : ℕ} (hk : 1 ≤ k) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (C₂ : ℝ) :
    ¬ (∀ (N : ℕ), 1 ≤ N → ∀ (idx : Fin k → Fin N), StrictMono idx →
      ∀ G : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 5 G →
        (∀ α : MultiIndex k, α.degree ≤ 5 → ∀ x, |euclidPartialDeriv α G x| ≤ (N : ℝ) ^ c₁) →
        |∫ _ : Fin N × Fin N → ℝ, G (microscopicEigenvalueTuple
            (-(((4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
            ((Matrix.isHermitian_one.smul (Complex.conj_ofReal 4)).neg) idx)
            ∂(gaussianMatrixMeasure N) -
          ∫ _ : Fin N × Fin N → ℝ, G (microscopicEigenvalueTuple
            (((4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
            (Matrix.isHermitian_one.smul (Complex.conj_ofReal 4)) idx)
            ∂(gaussianMatrixMeasure N)| ≤ C₂ * (N : ℝ) ^ (-c₁)) := by
  intro hcmp
  let i₀ : Fin k := ⟨0, hk⟩
  let h : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ max (-2⁻¹) (min 2⁻¹ (2⁻¹ * x i₀))
  have hh : IsUnitBoundedLipschitz h := by
    have habs (x : EuclideanSpace ℝ (Fin k)) : |h x| ≤ 2⁻¹ :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    refine (isUnitBoundedLipschitz_iff h).mpr
      ⟨fun x ↦ (habs x).trans (by norm_num), (2⁻¹ : ℝ≥0),
        ((LipschitzWith.of_dist_le_mul fun x y ↦ ?_).const_min 2⁻¹).const_max (-2⁻¹),
        fun x ↦ by simp only [NNReal.coe_inv, NNReal.coe_ofNat]; linarith [habs x]⟩
    rw [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i₀) (by positivity)
  obtain ⟨M, _, hmoll⟩ := exists_mollifier_approx_of_isUnitBoundedLipschitz k
  obtain ⟨G, hG, hG1, hGh, hGderiv⟩ := hmoll hh (δ := 1 / 4) ⟨by norm_num, by norm_num⟩
  let B : ℝ := max 1 (M * (1 / 4 : ℝ) ^ (-4 : ℝ))
  have ht2 : Tendsto (fun N : ℕ ↦ C₂ * (N : ℝ) ^ (-c₁)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hc₁).comp tendsto_natCast_atTop_atTop).const_mul C₂
  obtain ⟨N, ⟨hNk, hNB⟩, hNC⟩ := (((eventually_ge_atTop k).and
    (((tendsto_rpow_atTop hc₁).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B)).and
    (ht2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  let idx : Fin k → Fin N := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hNk⟩
  have hmid := hcmp N (hk.trans hNk) idx (fun _ _ hab ↦ hab) G hG fun α hα x ↦ by
    by_cases hα0 : α = 0
    · subst hα0; rw [euclidPartialDeriv_zero]; exact (hG1 x).trans ((le_max_left _ _).trans hNB)
    · exact (hGderiv α (Nat.one_le_iff_ne_zero.mpr (mt MultiIndex.degree_eq_zero_iff.mp hα0))
        hα x).trans ((le_max_right _ _).trans hNB)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (hk.trans hNk)
  have hγ := semicircleClassicalLocation_mem_Ioo N (idx i₀).rev
  let h4 : (((4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (Complex.conj_ofReal 4)
  let x₁ := microscopicEigenvalueTuple (-(((4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))
    h4.neg idx
  let x₂ := microscopicEigenvalueTuple (((4 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) h4 idx
  have hx₂_ev : h4.eigenvalues₀ ((idx i₀).rev.cast (Fintype.card_fin N).symm) = 4 := by
    rw [Matrix.IsHermitian.eigenvalues₀_smul_of_pos Matrix.isHermitian_one (by norm_num),
      eigenvalues₀_one, mul_one]
  have hx₁_ev : h4.neg.eigenvalues₀ ((idx i₀).rev.cast (Fintype.card_fin N).symm) = -4 := by
    rw [h4.eigenvalues₀_neg,
      Matrix.IsHermitian.eigenvalues₀_smul_of_pos Matrix.isHermitian_one (by norm_num),
      eigenvalues₀_one, mul_one]
  have hx₁ : x₁ i₀ ≤ -2 := by
    rw [microscopicEigenvalueTuple_apply, hx₁_ev]; nlinarith [hγ.1, hγ.2]
  have hx₂ : 2 ≤ x₂ i₀ := by
    rw [microscopicEigenvalueTuple_apply, hx₂_ev]; nlinarith [hγ.1, hγ.2]
  have hh₁ : h x₁ = -2⁻¹ := by
    simp only [h]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hh₂ : h x₂ = 2⁻¹ := by
    simp only [h]; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  simp only [integral_const, probReal_univ, one_smul] at hmid
  change |G x₁ - G x₂| ≤ C₂ * (N : ℝ) ^ (-c₁) at hmid
  linarith [(abs_le.mp (hGh x₁)).2, (abs_le.mp (hGh x₂)).1, hh₁, hh₂, (abs_le.mp hmid).1, hNC]

end Witnesses

end ProbabilityTheory
