module

public import PaperLib.Probability.RandomMatrixUniversality.AvgResidualGood

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm

/-!
# Averaged High-Moment Local Semicircle Bounds

Under standard Lean axioms, averaged `2p`-th moment estimate for the self-consistent semicircle
residual
`avgResidual M z = m_N(z)² + z m_N(z) + 1` of an interpolated complex Hermitian Wigner--GUE
matrix `M(θ) = cos θ • A + sin θ • G`, via the master Stein--Cumulant expansion of order
`L = 4 p + 4` with pointwise Young absorption (`pow_sub_mul_pow_le`).
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexLSA (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Averaged Moment Weights and Constants -/
section AvgMomConstants

/-- Total absorption weight `W_avg(p, c₂, μ)` for the `2p`-th averaged moment closure. -/
def avgMomWeight (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  1 + 4 * (p : ℝ) + (c₂ + 1) * (1 + 16 * (p : ℝ)) +
    3 * ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
      momentCumulantBound μ (ℓ + 1) * ((16 * p : ℝ) ^ ℓ)

/-- Unfolding equation for `avgMomWeight`. -/
theorem avgMomWeight_def (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) :
    avgMomWeight p c₂ μ =
      1 + 4 * (p : ℝ) + (c₂ + 1) * (1 + 16 * (p : ℝ)) +
        3 * ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
          momentCumulantBound μ (ℓ + 1) * ((16 * p : ℝ) ^ ℓ) := by rfl

/-- The averaged moment absorption weight is always at least `1`. -/
theorem one_le_avgMomWeight (p : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    1 ≤ avgMomWeight p c₂ μ := by
  rw [avgMomWeight_def]
  have hsum : 0 ≤ ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
      momentCumulantBound μ (ℓ + 1) * ((16 * p : ℝ) ^ ℓ) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
      (momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ r) le_rfl) (by positivity)
  have h1 : (0 : ℝ) ≤ (c₂ + 1) * (1 + 16 * (p : ℝ)) := by positivity
  linarith [show (0 : ℝ) ≤ 4 * (p : ℝ) by positivity]

/-- Explicit dimension-free constant in the `2p`-th averaged residual moment bound. -/
def avgMomConst (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  let L := 4 * p + 4
  let W := avgMomWeight p c₂ μ
  2 * (W * (2 * W) ^ (2 * p) +
    3 * (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
      4 ^ (6 * p + 4) * cumulantRemConst L μ +
    6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) +
    3 * 6 ^ (2 * p) * ∑ ℓ ∈ Finset.Ico 2 L,
      momentCumulantBound μ (ℓ + 1) * ((16 * p : ℝ) ^ ℓ))

/-- Unfolding equation for `avgMomConst`. -/
theorem avgMomConst_def (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) :
    avgMomConst p c₂ μ =
      let L := 4 * p + 4
      let W := avgMomWeight p c₂ μ
      2 * (W * (2 * W) ^ (2 * p) +
        3 * (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
          4 ^ (6 * p + 4) * cumulantRemConst L μ +
        6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) +
        3 * 6 ^ (2 * p) * ∑ ℓ ∈ Finset.Ico 2 L,
          momentCumulantBound μ (ℓ + 1) * ((16 * p : ℝ) ^ ℓ)) := by rfl

/-- Nonnegativity of `avgMomConst`. -/
theorem avgMomConst_nonneg (p : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    0 ≤ avgMomConst p c₂ μ := by
  rw [avgMomConst_def]
  have hW : 0 ≤ avgMomWeight p c₂ μ := zero_le_one.trans (one_le_avgMomWeight p hc₂ hμ)
  have hrem := cumulantRemConst_nonneg (4 * p + 4) hμ
  have hsum : 0 ≤ ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
      momentCumulantBound μ (ℓ + 1) * ((16 * p : ℝ) ^ ℓ) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
      (momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ r) le_rfl) (by positivity)
  positivity

end AvgMomConstants

/-! ### Section 2: Measure-Theoretic Split and Integrability Helpers -/
section AvgMomProbHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Measurability of the interpolated matrix `M(ω) = cos θ • A ω + sin θ • G ω`. -/
private lemma measurable_interp_mat {P : Measure Ω} {A G : Ω → Matrix (Fin N) (Fin N) ℂ}
    {θ c₂ R : ℝ} {μ : ℕ → ℝ} (hdata : IsInterpolatedWigner P A G θ c₂ R μ) :
    Measurable (fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω) := by
  have hA_m : Measurable A :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hdata.hA_meas i j
  have hG_m : Measurable G :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hdata.hG_meas i j
  exact (hA_m.const_smul (Real.cos θ)).add (hG_m.const_smul (Real.sin θ))

/-- Indicator-split integral bound for complex-valued integrands. -/
private lemma norm_integral_le_split {P : Measure Ω} [IsProbabilityMeasure P]
    {E_good : Set Ω} (hE : MeasurableSet E_good)
    {g : Ω → ℂ} {h_good : Ω → ℝ} {K_bad : ℝ} (hKb : 0 ≤ K_bad)
    (hh_int : Integrable h_good P) (hh_nn : ∀ ω, 0 ≤ h_good ω)
    (hgood : ∀ ω ∈ E_good, ‖g ω‖ ≤ h_good ω) (hbad : ∀ ω, ‖g ω‖ ≤ K_bad) :
    ‖∫ ω, g ω ∂P‖ ≤ (∫ ω, h_good ω ∂P) + K_bad * P.real E_goodᶜ := by
  by_cases hg : Integrable g P
  · have hpt (ω : Ω) : ‖g ω‖ ≤ h_good ω + E_goodᶜ.indicator (fun _ ↦ K_bad) ω := by
      by_cases hω : ω ∈ E_good
      · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]; exact hgood ω hω
      · rw [Set.indicator_of_mem hω]; linarith [hbad ω, hh_nn ω]
    have h2 := integral_mono hg.norm (hh_int.add ((integrable_const K_bad).indicator hE.compl)) hpt
    simp only [Pi.add_apply] at h2
    rw [integral_add hh_int ((integrable_const K_bad).indicator hE.compl),
      integral_indicator_const _ hE.compl, smul_eq_mul, mul_comm] at h2
    exact (norm_integral_le_integral_norm g).trans h2
  · rw [integral_undef hg, norm_zero]
    exact add_nonneg (integral_nonneg hh_nn) (mul_nonneg hKb measureReal_nonneg)

/-- Indicator-split integral bound for nonnegative real integrands. -/
private lemma integral_nonneg_le_split {P : Measure Ω} [IsProbabilityMeasure P]
    {E_good : Set Ω} (hE : MeasurableSet E_good)
    {g h_good : Ω → ℝ} {K_bad : ℝ}
    (hg_int : Integrable g P) (hh_int : Integrable h_good P) (hh_nn : ∀ ω, 0 ≤ h_good ω)
    (hgood : ∀ ω ∈ E_good, g ω ≤ h_good ω) (hbad : ∀ ω, g ω ≤ K_bad) :
    ∫ ω, g ω ∂P ≤ (∫ ω, h_good ω ∂P) + K_bad * P.real E_goodᶜ := by
  have hpt (ω : Ω) : g ω ≤ h_good ω + E_goodᶜ.indicator (fun _ ↦ K_bad) ω := by
    by_cases hω : ω ∈ E_good
    · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]; exact hgood ω hω
    · rw [Set.indicator_of_mem hω]; linarith [hbad ω, hh_nn ω]
  have h2 := integral_mono hg_int (hh_int.add ((integrable_const K_bad).indicator hE.compl)) hpt
  simp only [Pi.add_apply] at h2
  rw [integral_add hh_int ((integrable_const K_bad).indicator hE.compl),
    integral_indicator_const _ hE.compl, smul_eq_mul, mul_comm] at h2
  exact h2

/-- Integrability of an interpolated Wigner--GUE matrix entry multiplied by a bounded measurable
test function. -/
private lemma integrable_interp_entry_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (a k : Fin N)
    {f : Ω → ℂ} (hf_meas : Measurable f) {K : ℝ} (hf_bdd : ∀ ω, ‖f ω‖ ≤ K) :
    Integrable (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a k * f ω) P := by
  have hX_gauss (X : Ω → ℝ) (v : ℝ≥0) (hXm : Measurable X) (hXlaw : P.map X = gaussianReal 0 v) :
      Integrable (fun ω ↦ |X ω|) P := by
    have h1g : Integrable (fun x : ℝ ↦ |x|) (P.map X) := by
      rw [hXlaw]
      simpa [Real.norm_eq_abs] using
        ((memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)).integrable le_rfl).norm
    exact (integrable_map_measure h1g.aestronglyMeasurable hXm.aemeasurable).mp h1g
  have hG_re_int : Integrable (fun ω ↦ |(G ω a k).re|) P := by
    by_cases hak : a = k
    · subst hak; exact hX_gauss _ _ (Complex.continuous_re.measurable.comp (hdata.hG_meas a a))
        (hdata.hG_re_law_diag a)
    · exact hX_gauss _ _ (Complex.continuous_re.measurable.comp (hdata.hG_meas a k))
        (hdata.hG_re_law_off a k hak)
  have hG_im_int : Integrable (fun ω ↦ |(G ω a k).im|) P := by
    by_cases hak : a = k
    · subst hak
      have h0 : (fun ω ↦ |(G ω a a).im|) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        have hh := congrFun (congrFun (hdata.hG_herm ω).eq a) a
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im] at hh
        rw [hh, abs_zero]
      rw [h0]; exact integrable_const 0
    · exact hX_gauss _ _ (Complex.continuous_im.measurable.comp (hdata.hG_meas a k))
        (hdata.hG_im_law_off a k hak)
  have hM_meas : Measurable (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a k) := by
    have heq : (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) a k) =
        fun ω ↦ (Real.cos θ : ℂ) * A ω a k + (Real.sin θ : ℂ) * G ω a k :=
      funext fun ω ↦ by simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    rw [heq]
    exact (measurable_const.mul (hdata.hA_meas a k)).add (measurable_const.mul (hdata.hG_meas a k))
  have hdom : Integrable (fun ω ↦ (2 * R + |(G ω a k).re| + |(G ω a k).im|) * max 0 K) P :=
    (((integrable_const (2 * R)).add hG_re_int).add hG_im_int).mul_const (max 0 K)
  refine hdom.mono' (hM_meas.mul hf_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hC_bd (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := by
    calc ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |w.re| + |w.im| := by simp
  have hA_bd : ‖A ω a k‖ ≤ 2 * R :=
    (hC_bd (A ω a k)).trans (by linarith [hdata.hA_re_bound ω a k, hdata.hA_im_bound ω a k])
  have hG_bd : ‖G ω a k‖ ≤ |(G ω a k).re| + |(G ω a k).im| := hC_bd (G ω a k)
  have hM_bd : ‖(Real.cos θ • A ω + Real.sin θ • G ω) a k‖ ≤
      2 * R + |(G ω a k).re| + |(G ω a k).im| := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h1 := (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)).trans hA_bd
    have h2 := (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)).trans hG_bd
    linarith
  rw [norm_mul]
  exact mul_le_mul hM_bd ((hf_bdd ω).trans (le_max_right 0 K)) (norm_nonneg _)
    (by linarith [hdata.hR_nonneg, abs_nonneg (G ω a k).re, abs_nonneg (G ω a k).im])

/-- Integrability of `iteratedDeriv ℓ (t ↦ avgMulQ z a k p (M ω + t • B)) 0`. -/
private lemma integrable_avgMulQ_deriv {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    (hM_herm : ∀ ω, (M ω).IsHermitian) (hM_meas : Measurable M) {a k : Fin N}
    {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p ℓ : ℕ} (hp : 1 ≤ p) (hℓL : ℓ ≤ 4 * p + 4) :
    Integrable (fun ω ↦ iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B)) 0) P := by
  have ⟨hBh, _⟩ := elem_rankTwo_props hB
  have hcont := continuous_iteratedDeriv_avgMulQ_zero hBh hz.ne' a k hp ℓ
  have heq : (fun ω ↦ iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B)) 0) =
      (fun y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (hermPart y + t • B)) 0) ∘ M :=
    funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
  rw [heq]
  set M_gl : ℝ := max 1 z.im⁻¹
  exact (integrable_const ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) *
    ((‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)))).mono'
    (hcont.measurable.comp hM_meas).aestronglyMeasurable
    (.of_forall fun ω ↦ norm_iteratedDeriv_avgMulQ_bad_le hz hNη hB hp hℓL (M ω) 0)

end AvgMomProbHelpers

/-! ### Section 3: Modular Term Bounds and Main Averaged Moment Theorem -/
section AvgMomTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Combined off-diagonal and diagonal master Stein--Cumulant remainder bound at `L = 4p + 4`. -/
private lemma avg_master_rem_le {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 B0 I0 Cz : ℝ} (hM0 : 1 ≤ M0) (hCz_ge : ‖z‖ + M0 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (hR_small : 16 * R * M0 ≤ 1) {E_good : Set Ω}
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u v‖ ≤ M0)
    {p : ℕ} (hp : 1 ≤ p) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let L : ℕ := 4 * p + 4
    let M_gl : ℝ := max 1 z.im⁻¹
    let BAD : ℝ := (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)
    let C_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
      4 ^ (6 * p + 4)
    let va (a : Fin N) : ℝ :=
      Real.cos θ ^ 2 * (∫ ω, (A ω a a).re ^ 2 ∂P) + Real.sin θ ^ 2 * (N : ℝ)⁻¹
    let E_off (a k : Fin N) : ℂ :=
      ∫ ω, M ω a k * avgMulQ z a k p (M ω) ∂P -
        ((2 * (N : ℝ))⁻¹ : ℂ) *
          ∫ ω, (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          ((((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
            Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P)
    let E_diag (a : Fin N) : ℂ :=
      ∫ ω, M ω a a * avgMulQ z a a p (M ω) ∂P -
        (va a : ℂ) * ∫ ω,
          deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P -
        ∑ ℓ ∈ Finset.Ico 2 L,
          (((Real.cos θ ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)
    ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, E_off a k‖ +
      ‖((N : ℂ)⁻¹) * ∑ a : Fin N, E_diag a‖ ≤
    3 * cumulantRemConst L μ *
      (C_rem * (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) + C_rem * BAD * P.real E_goodᶜ) := by
  intro M L M_gl BAD C_rem va E_off E_diag
  have hL2 : 2 ≤ L := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_sN_le1 : (Real.sqrt N)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)))
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := measurable_interp_mat hdata
  have hP_bad_le : P.real {ω | M ω ∉ goodHermSet N z M0} ≤ P.real E_goodᶜ :=
    measureReal_mono fun ω hω hgood ↦ hω ((mem_goodHermSet_of_isHermitian (hM_herm ω)).mpr
      (hE_G ω hgood))
  set K_good : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
    (Cz + 4 * M0) ^ (2 * p - 1) * (4 * M0) ^ (L + 2 * p)
  set K_bad : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p - 1) *
    (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (L + 2 * p)
  have hKg_nn : 0 ≤ K_good := by
    have : 0 ≤ Cz := by linarith [norm_nonneg z]
    positivity
  have hKb_nn : 0 ≤ K_bad := by positivity
  have ⟨hKg_abs, hKb_abs⟩ := avg_rem_absorb_le (B0 := B0) (I0 := I0) hN hz hM0 hCz_ge hM0_sq hp
  let F_rem : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun Y ↦ K_good + (goodHermSet N z (2 * M0))ᶜ.indicator (fun _ ↦ K_bad) Y
  have hF_ind (a k : Fin N) {B : Matrix (Fin N) (Fin N) ℂ}
      (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
      {X : Ω → ℝ} (hXm : Measurable X) (hXb : ∀ ω, |X ω| ≤ R) :
      Measurable F_rem ∧ (∀ Y, |F_rem Y| ≤ K_good + K_bad) ∧
        ∫ ω, F_rem (M ω - (Real.cos θ * X ω) • B) ∂P ≤ K_good + K_bad * P.real E_goodᶜ := by
    have hXbd (ω : Ω) : |Real.cos θ * X ω| ≤ R := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
        (hXb ω)
    have ⟨hm, hb, hint⟩ := integral_goodHerm_indicator_le (P := P) (M := M) (X := X) hB hz.ne'
      (c := Real.cos θ) (R := R) (M0 := M0) (K_good := K_good) (K_bad := K_bad)
      (by linarith) hKg_nn hKb_nn hM_herm hM_meas hXm hXbd (by linarith [hdata.hR_nonneg])
    exact ⟨hm, hb, hint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hP_bad_le hKb_nn))⟩
  have hcont0 (a k : Fin N) :
      Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ avgMulQ z a k p (hermPart y)) := by
    simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
      continuous_iteratedDeriv_avgMulQ_zero (Matrix.isHermitian_symmElementary a k) hz.ne' a k hp 0
  have hbdd0 (a k : Fin N) : ∃ K, ∀ y, ‖avgMulQ z a k p (hermPart y)‖ ≤ K := by
    obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv_avgMulQ (Matrix.isHermitian_symmElementary a k)
      hz.ne' a k hp 0
    exact ⟨K, fun y ↦ by simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hK y 0⟩
  have hE_off_le (a k : Fin N) (hak : a ≠ k) :
      ‖E_off a k‖ ≤ 2 * (K_good + K_bad * P.real E_goodᶜ) *
        (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) := by
    have ⟨hFm, hFb, hFre⟩ := hF_ind a k (B := Matrix.symmElementary a k) (Or.inl rfl)
      (Complex.continuous_re.measurable.comp (hdata.hA_meas a k)) (fun ω ↦ hdata.hA_re_bound ω a k)
    have ⟨_, _, hFim⟩ := hF_ind a k (B := Matrix.skewHermitianElementary a k) (Or.inr rfl)
      (Complex.continuous_im.measurable.comp (hdata.hA_meas a k)) (fun ω ↦ hdata.hA_im_bound ω a k)
    have hmaster := norm_integral_mul_offDiag_sub_expansion_le hdata hak
      (f := avgMulQ z a k p) (M_S := F_rem) (M_A := F_rem) hL2
      (fun B hB y ↦ contDiff_avgMulQ hB hz.ne' a k hp y L) (hcont0 a k) (hbdd0 a k)
      (fun B hB ℓ _ ↦ continuous_iteratedDeriv_avgMulQ_zero hB hz.ne' a k hp ℓ)
      (fun B hB ℓ _ ↦ exists_bound_iteratedDeriv_avgMulQ hB hz.ne' a k hp ℓ)
      hFm hFm ⟨K_good + K_bad, hFb⟩ ⟨K_good + K_bad, hFb⟩
      (fun y t ht ↦ norm_iteratedDeriv_avgMulQ_comp_cos_le hz hNη hM0 hCz_ge hR_small
        (Or.inl rfl) hp y ht)
      (fun y t ht ↦ norm_iteratedDeriv_avgMulQ_comp_cos_le hz hNη hM0 hCz_ge hR_small
        (Or.inr rfl) hp y ht)
    have hRre := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg
      (fun r ↦ hdata.hA_re_mom r a k) L
    have hRim := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg
      (fun r ↦ hdata.hA_im_mom r a k) L
    have hnn_re : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P)
        (fun r ↦ ∫ ω, |(A ω a k).re| ^ r ∂P) :=
      cumulantRemainderCoeff_nonneg L _ fun r ↦
        integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (A ω a k).re) r
    have hnn_im : 0 ≤ cumulantRemainderCoeff L (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P)
        (fun r ↦ ∫ ω, |(A ω a k).im| ^ r ∂P) :=
      cumulantRemainderCoeff_nonneg L _ fun r ↦
        integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (A ω a k).im) r
    have hKB_nn : 0 ≤ K_good + K_bad * P.real E_goodᶜ := by
      have : 0 ≤ P.real E_goodᶜ := measureReal_nonneg; positivity
    have h1 := mul_le_mul hFre hRre hnn_re hKB_nn
    have h2 := mul_le_mul hFim hRim hnn_im hKB_nn
    exact (hmaster.trans (add_le_add h1 h2)).trans_eq (by ring)
  have hE_diag_le (a : Fin N) :
      ‖E_diag a‖ ≤ (K_good + K_bad * P.real E_goodᶜ) *
        (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)) := by
    have ⟨hFm, hFb, hFre⟩ := hF_ind a a (B := Matrix.symmElementary a a) (Or.inl rfl)
      (Complex.continuous_re.measurable.comp (hdata.hA_meas a a)) (fun ω ↦ hdata.hA_re_bound ω a a)
    have hmaster := norm_integral_mul_diag_sub_expansion_le hdata a
      (f := avgMulQ z a a p) (M_S := F_rem) hL2
      (fun y ↦ contDiff_avgMulQ (Matrix.isHermitian_symmElementary a a) hz.ne' a a hp y L)
      (hcont0 a a) (hbdd0 a a)
      (fun ℓ _ ↦ continuous_iteratedDeriv_avgMulQ_zero (Matrix.isHermitian_symmElementary a a)
        hz.ne' a a hp ℓ)
      (fun ℓ _ ↦ exists_bound_iteratedDeriv_avgMulQ (Matrix.isHermitian_symmElementary a a)
        hz.ne' a a hp ℓ)
      hFm ⟨K_good + K_bad, hFb⟩
      (fun y t ht ↦ norm_iteratedDeriv_avgMulQ_comp_cos_le hz hNη hM0 hCz_ge hR_small
        (Or.inl rfl) hp y ht)
    have hRre := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg
      (fun r ↦ hdata.hA_re_mom r a a) L
    exact hmaster.trans (mul_le_mul hFre hRre
      (cumulantRemainderCoeff_nonneg L _ fun r ↦
        integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) r)
      (by have : 0 ≤ P.real E_goodᶜ := measureReal_nonneg; positivity))
  have hrem_nn := cumulantRemConst_nonneg L hdata.hμ_nonneg
  have hP_nn : 0 ≤ P.real E_goodᶜ := measureReal_nonneg
  have hN_Lpow := inv_N_mul_sq_mul_inv_sqrtN_pow hN (m := L + 1) (by omega)
  rw [show L + 1 - 2 = L - 1 by omega] at hN_Lpow
  have hoff_bd : ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, E_off a k‖ ≤
      2 * cumulantRemConst L μ *
        (C_rem * (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) + C_rem * BAD * P.real E_goodᶜ) := by
    have h1 : ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, E_off a k‖ ≤
        (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 * (2 * (K_good + K_bad * P.real E_goodᶜ) *
          (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)))) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)).trans
        (sum_sum_erase_le_sq_mul (by positivity) fun a k hk ↦
          hE_off_le a k (Finset.ne_of_mem_erase hk).symm)) (by positivity)
    calc _ ≤ 2 * cumulantRemConst L μ * ((K_good + K_bad * P.real E_goodᶜ) *
            ((N : ℝ)⁻¹ * (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ (L + 1))) := h1.trans_eq (by ring)
      _ = 2 * cumulantRemConst L μ *
            (K_good * (Real.sqrt N)⁻¹ ^ (L - 1) + K_bad * (Real.sqrt N)⁻¹ ^ (L - 1) *
              P.real E_goodᶜ) := by rw [hN_Lpow]; ring
      _ ≤ _ := by gcongr
  have hdiag_bd : ‖((N : ℂ)⁻¹) * ∑ a : Fin N, E_diag a‖ ≤
      cumulantRemConst L μ *
        (C_rem * (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) + C_rem * BAD * P.real E_goodᶜ) := by
    have h1 : ‖((N : ℂ)⁻¹) * ∑ a : Fin N, E_diag a‖ ≤
        (N : ℝ)⁻¹ * ((N : ℝ) * ((K_good + K_bad * P.real E_goodᶜ) *
          (cumulantRemConst L μ * (Real.sqrt N)⁻¹ ^ (L + 1)))) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun a _ ↦ hE_diag_le a).trans_eq (by simp [Finset.sum_const])))
        (by positivity)
    have hpow_le : (Real.sqrt N)⁻¹ ^ (L + 1) ≤ (Real.sqrt N)⁻¹ ^ (L - 1) :=
      pow_le_pow_of_le_one (by positivity) hinv_sN_le1 (by omega)
    calc _ ≤ cumulantRemConst L μ * ((K_good + K_bad * P.real E_goodᶜ) *
            (Real.sqrt N)⁻¹ ^ (L + 1)) := h1.trans_eq (by field_simp [hNpos.ne'])
      _ ≤ cumulantRemConst L μ * ((K_good + K_bad * P.real E_goodᶜ) *
            (Real.sqrt N)⁻¹ ^ (L - 1)) := by gcongr
      _ = cumulantRemConst L μ *
            (K_good * (Real.sqrt N)⁻¹ ^ (L - 1) + K_bad * (Real.sqrt N)⁻¹ ^ (L - 1) *
              P.real E_goodᶜ) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- Bounds on the diagonal cancellation defect `D_cancel` and `ℓ = 1` off-diagonal `Q`-derivative
sum `T_off1Q`. -/
private lemma avg_cancel_and_off1Q_le {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    (hNη : 1 ≤ (N : ℝ) * z.im) (hM_herm : ∀ ω, (M ω).IsHermitian) {M0 B0 I0 Cz δ : ℝ}
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0) (hCz : 1 ≤ Cz) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖(M ω - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u, ((M ω - z • 1)⁻¹ u u).im ≤ I0)
    (hE_B0 : ∀ ω ∈ E_good, ‖2 * normTrace (M ω) z + z‖ ≤ B0)
    {p : ℕ} (hp : 1 ≤ p)
    (hH_int : Integrable (fun ω ↦ δ * ‖avgResidual (M ω) z‖ ^ (2 * p) +
      (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) P) :
    let Ψ := avgMomScale N z.im M0 B0 I0 Cz
    let H := ∫ ω, (δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P
    let M_gl : ℝ := max 1 z.im⁻¹
    let BAD : ℝ := (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)
    ‖∫ ω, (((N : ℂ)⁻¹) ^ 2 * (∑ a : Fin N, (M ω - z • 1)⁻¹ a a * (M ω - z • 1)⁻¹ a a) *
        avgPowQ z p (M ω)) ∂P‖ ≤ H + 6 ^ (2 * p) * BAD * P.real E_goodᶜ ∧
    ‖∫ ω, (((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        (M ω - z • 1)⁻¹ k a *
          (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦
              avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0)) ∂P‖ ≤
      4 * (p : ℝ) * H + (8 * (p : ℝ) + 1) * 6 ^ (2 * p) * BAD * P.real E_goodᶜ := by
  intro Ψ H M_gl BAD
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_N_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by exact_mod_cast hN))
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ ‖z‖ + M_gl := by linarith [norm_nonneg z]
  have hH_nn (ω : Ω) : 0 ≤ δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    positivity
  have hG_gl (ω : Ω) (u v : Fin N) : ‖(M ω - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im (hM_herm ω) hz u v).trans (le_max_right _ _)
  have hQ_bd (ω : Ω) : ‖avgPowQ z p (M ω)‖ ≤ (6 * (‖z‖ + M_gl) * M_gl) ^ (2 * p - 1) := by
    rw [norm_avgPowQ]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_avgResidual_global_le hz (M ω)) _
  have h6 : (6 : ℝ) ^ (2 * p - 1) ≤ 6 ^ (2 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : (‖z‖ + M_gl) ^ (2 * p - 1) ≤ (‖z‖ + M_gl) ^ (2 * p) :=
    pow_le_pow_right₀ hCzgl1 (by omega)
  have hMp : M_gl ^ (2 * p + 1) ≤ M_gl ^ (6 * p + 4) := pow_le_pow_right₀ hMgl1 (by omega)
  constructor
  · have ⟨_, hΨ2, _⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0) (I0 := I0)
      (Cz := Cz) hz (by linarith) (by linarith)
    refine norm_integral_le_split hE_meas (by positivity) hH_int hH_nn (fun ω hω ↦ ?_) (fun ω ↦ ?_)
    · have hM_le : (N : ℝ)⁻¹ * M0 ^ 2 ≤ Ψ := by
        rw [show (N : ℝ)⁻¹ * M0 ^ 2 = M0 ^ 2 / (N : ℝ) by ring]
        exact (div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg M0) hCz) hNpos.le).trans
          ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hM0)).trans hΨ2)
      have hsum : ‖∑ a : Fin N, (M ω - z • 1)⁻¹ a a * (M ω - z • 1)⁻¹ a a‖ ≤ (N : ℝ) * M0 ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ ↦ M0 ^ 2) fun a _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        rw [norm_mul]
        exact (mul_le_mul (hE_G ω hω a a) (hE_G ω hω a a) (norm_nonneg _) (by linarith)).trans_eq
          (sq M0).symm
      have hy := pow_sub_mul_pow_le (u := ‖avgResidual (M ω) z‖) (a := Ψ) (k := 1) (m := 2 * p)
        (norm_nonneg _) hΨ_nn le_rfl (by omega) hδ0 hδ1
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, norm_avgPowQ,
        hermPart_eq_self (hM_herm ω)]
      calc (N : ℝ)⁻¹ ^ 2 * ‖∑ a : Fin N, _‖ * ‖avgResidual (M ω) z‖ ^ (2 * p - 1)
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * M0 ^ 2) * ‖avgResidual (M ω) z‖ ^ (2 * p - 1) := by gcongr
        _ = ‖avgResidual (M ω) z‖ ^ (2 * p - 1) * ((N : ℝ)⁻¹ * M0 ^ 2) := by
            field_simp [hNpos.ne']
        _ ≤ ‖avgResidual (M ω) z‖ ^ (2 * p - 1) * Ψ ^ 1 := by rw [pow_one]; gcongr
        _ ≤ _ := hy
    · have hsum :
          ‖∑ a : Fin N, (M ω - z • 1)⁻¹ a a * (M ω - z • 1)⁻¹ a a‖ ≤ (N : ℝ) * M_gl ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ ↦ M_gl ^ 2) fun a _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        rw [norm_mul]
        exact (mul_le_mul (hG_gl ω a a) (hG_gl ω a a) (norm_nonneg _) (by linarith)).trans_eq
          (sq M_gl).symm
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ ^ 2 * ‖∑ a : Fin N, _‖ * ‖avgPowQ z p (M ω)‖
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * M_gl ^ 2) * (6 * (‖z‖ + M_gl) * M_gl) ^ (2 * p - 1) := by
            gcongr; exact hQ_bd ω
        _ = (N : ℝ)⁻¹ * (6 ^ (2 * p - 1) * (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (2 * p + 1)) := by
            rw [mul_pow, mul_pow, show 2 * p + 1 = 2 + (2 * p - 1) by omega, pow_add M_gl]
            field_simp [hNpos.ne']
        _ ≤ 1 * (6 ^ (2 * p) * (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)) := by gcongr
        _ = 6 ^ (2 * p) * BAD := by dsimp only [BAD]; ring
  · have h1 := norm_integral_le_split hE_meas (K_bad := (8 * (p : ℝ) + 1) * 6 ^ (2 * p) * BAD)
      (by positivity) (hH_int.const_mul (4 * (p : ℝ)))
      (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω))
      (fun ω hω ↦ good_offDiag_l1_Q_le (hM_herm ω) hN hz hM0 hB0 hI0 (by linarith) (hE_I ω hω)
        (hE_B0 ω hω) hp hδ0 hδ1)
      (fun ω ↦ by
        have hterm (a k : Fin N) (hk : k ∈ Finset.univ.erase a) :
            ‖(M ω - z • 1)⁻¹ k a *
                (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
                  Complex.I * deriv (fun t : ℝ ↦
                    avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0)‖ ≤
              2 * (8 * (p : ℝ) + 1) * 6 ^ (2 * p) * BAD := by
          have heq : (M ω - z • 1)⁻¹ k a *
              (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0) =
              (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) +
                2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω) := by
            linear_combination -(avgMulQ_offDiag_l1_split (hM_herm ω) hz.ne'
              (Finset.ne_of_mem_erase hk).symm p)
          have hdB (B : Matrix (Fin N) (Fin N) ℂ)
              (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k) :
              ‖deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B)) 0‖ ≤
                8 * (p : ℝ) * 6 ^ (2 * p) * BAD := by
            rw [← iteratedDeriv_one]
            have h0 := norm_iteratedDeriv_avgMulQ_bad_le hz hNη hB hp (by omega : 1 ≤ 4 * p + 4)
              (M ω) 0
            rw [hermPart_eq_self (hM_herm ω)] at h0
            exact h0.trans_eq (by dsimp only [BAD]; norm_num [Nat.factorial]; ring)
          have hGGQ : ‖2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω)‖ ≤
              2 * 6 ^ (2 * p) * BAD := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
            calc 2 * (‖(M ω - z • 1)⁻¹ k k‖ * ‖(M ω - z • 1)⁻¹ a a‖) * ‖avgPowQ z p (M ω)‖
                ≤ 2 * (M_gl * M_gl) * (6 * (‖z‖ + M_gl) * M_gl) ^ (2 * p - 1) := by
                  gcongr
                  · exact hG_gl ω k k
                  · exact hG_gl ω a a
                  · exact hQ_bd ω
              _ = 2 * (6 ^ (2 * p - 1) * (‖z‖ + M_gl) ^ (2 * p - 1) * M_gl ^ (2 * p + 1)) := by
                  rw [mul_pow, mul_pow, show 2 * p + 1 = 2 + (2 * p - 1) by omega, pow_add M_gl]
                  ring
              _ ≤ 2 * (6 ^ (2 * p) * (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)) := by gcongr
              _ = 2 * 6 ^ (2 * p) * BAD := by dsimp only [BAD]; ring
          have hs1 := hdB _ (Or.inl rfl)
          have hs2 := hdB _ (Or.inr rfl)
          have hadd : ‖deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
              Complex.I * deriv (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0‖ ≤
              16 * (p : ℝ) * 6 ^ (2 * p) * BAD := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_I, one_mul]; linarith
          rw [heq]
          exact ((norm_add_le _ _).trans (add_le_add hadd hGGQ)).trans_eq (by ring)
        rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_mul, Complex.norm_natCast,
          Complex.norm_ofNat]
        exact (mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)).trans
          (sum_sum_erase_le_sq_mul (by positivity) hterm)) (by positivity)).trans_eq
            (by field_simp [hNpos.ne']))
    rw [integral_const_mul (4 * (p : ℝ))] at h1
    exact h1

/-- Bounds on the diagonal `ℓ = 1` and `2 ≤ ℓ < 4p + 4` cumulant sums. -/
private lemma avg_diag_terms_le {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 B0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_B0 : ∀ ω ∈ E_good, ‖2 * normTrace (Real.cos θ • A ω + Real.sin θ • G ω) z + z‖ ≤ B0)
    {p : ℕ} (hp : 1 ≤ p)
    (hH_int : Integrable (fun ω ↦
      δ * ‖avgResidual (Real.cos θ • A ω + Real.sin θ • G ω) z‖ ^ (2 * p) +
        (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) P) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let L : ℕ := 4 * p + 4
    let Ψ := avgMomScale N z.im M0 B0 I0 Cz
    let H := ∫ ω, (δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P
    let M_gl : ℝ := max 1 z.im⁻¹
    let BAD : ℝ := (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)
    let va (a : Fin N) : ℝ :=
      Real.cos θ ^ 2 * (∫ ω, (A ω a a).re ^ 2 ∂P) + Real.sin θ ^ 2 * (N : ℝ)⁻¹
    ‖((N : ℂ)⁻¹) * ∑ a : Fin N, (va a : ℂ) *
        ∫ ω, deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖ ≤
      (c₂ + 1) * (1 + 16 * (p : ℝ)) * H +
        (c₂ + 1) * (8 * (p : ℝ)) * 6 ^ (2 * p) * BAD * P.real E_goodᶜ ∧
    ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ ℓ ∈ Finset.Ico 2 L,
        (((Real.cos θ ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
            avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)‖ ≤
      (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) * H +
        6 ^ (2 * p) * (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) *
          BAD * P.real E_goodᶜ := by
  intro M L Ψ H M_gl BAD va
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hinv_N_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by exact_mod_cast hN))
  have hinv_sN_le1 : (Real.sqrt N)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)))
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  have hH_nn (ω : Ω) : 0 ≤ δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    positivity
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := measurable_interp_mat hdata
  constructor
  · have hva_nn (a : Fin N) : 0 ≤ va a :=
      add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
    have hva_le (a : Fin N) : va a ≤ (c₂ + 1) * (N : ℝ)⁻¹ := by
      have hc1 : Real.cos θ ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ) (n := 2)
      have hs1 : Real.sin θ ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ) (n := 2)
      have hvar : ∫ ω, (A ω a a).re ^ 2 ∂P ≤ c₂ * (N : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]; exact hdata.hA_re_var_diag a
      have h1 := (mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) hc1).trans hvar
      have h2 : Real.sin θ ^ 2 * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := mul_le_of_le_one_left (by positivity) hs1
      dsimp only [va]; linarith
    have hterm (a : Fin N) :
        ‖(va a : ℂ) * ∫ ω,
            deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖ ≤
          (c₂ + 1) * (1 + 16 * (p : ℝ)) * H +
            (c₂ + 1) * (8 * (p : ℝ)) * 6 ^ (2 * p) * BAD * P.real E_goodᶜ := by
      have hsp := norm_integral_le_split hE_meas
        (g := fun ω ↦ ((N : ℂ)⁻¹) *
          deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0)
        (K_bad := 8 * (p : ℝ) * 6 ^ (2 * p) * BAD) (by positivity)
        (hH_int.const_mul (1 + 16 * (p : ℝ))) (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω))
        (fun ω hω ↦ by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          exact good_diag_l1_le (hM_herm ω) hN hz hNη hM0 hB0 hCz (hE_G ω hω) (hE_B0 ω hω)
            hp hδ0 hδ1 a)
        (fun ω ↦ by
          rw [norm_mul, norm_inv, Complex.norm_natCast, ← iteratedDeriv_one]
          have h0 := norm_iteratedDeriv_avgMulQ_bad_le hz hNη (a := a) (k := a)
            (B := Matrix.symmElementary a a) (Or.inl rfl) hp (by omega : 1 ≤ 4 * p + 4) (M ω) 0
          rw [hermPart_eq_self (hM_herm ω)] at h0
          have h2 : ‖iteratedDeriv 1 (fun s : ℝ ↦
              avgMulQ z a a p (M ω + s • Matrix.symmElementary a a)) 0‖ ≤
              8 * (p : ℝ) * 6 ^ (2 * p) * BAD :=
            h0.trans_eq (by dsimp only [BAD]; norm_num [Nat.factorial]; ring)
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
            (mul_le_of_le_one_left (by positivity) hinv_N_le1))
      rw [integral_const_mul ((N : ℂ)⁻¹), integral_const_mul (1 + 16 * (p : ℝ)),
        norm_mul, norm_inv, Complex.norm_natCast] at hsp
      have hc1_nn : 0 ≤ c₂ + 1 := by linarith [hdata.hc₂_nonneg]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hva_nn a)]
      calc va a * ‖∫ ω, deriv (fun t : ℝ ↦
              avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖
          ≤ ((c₂ + 1) * (N : ℝ)⁻¹) * _ := mul_le_mul_of_nonneg_right (hva_le a) (norm_nonneg _)
        _ = (c₂ + 1) * ((N : ℝ)⁻¹ * _) := by ring
        _ ≤ (c₂ + 1) * ((1 + 16 * (p : ℝ)) * H +
              8 * (p : ℝ) * 6 ^ (2 * p) * BAD * P.real E_goodᶜ) :=
            mul_le_mul_of_nonneg_left hsp hc1_nn
        _ = _ := by ring
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
      (by positivity)).trans_eq (by field_simp [hNpos.ne'])
  · have hterm (a : Fin N) (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 2 L) :
        ‖(((Real.cos θ ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
            avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)‖ ≤
          momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ * H +
            6 ^ (2 * p) * (momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) *
              BAD * P.real E_goodᶜ := by
      have ⟨hℓ2, hℓL⟩ := Finset.mem_Ico.mp hℓ
      have hℓL' : ℓ ≤ 4 * p + 4 := by dsimp only [L] at hℓL; omega
      have hκ := abs_momentCumulant_coord_le hN hdata.hμ_nonneg (fun r ↦ hdata.hA_re_mom r a a)
        (ℓ + 1)
      have hK_nn : 0 ≤ momentCumulantBound μ (ℓ + 1) :=
        momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hdata.hμ_nonneg r) le_rfl
      have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
      have hint_sc := (integrable_avgMulQ_deriv (P := P) hz hNη hM_herm hM_meas (a := a) (k := a)
        (B := Matrix.symmElementary a a) (Or.inl rfl) hp hℓL').norm.mul_const
          ((Real.sqrt N)⁻¹ ^ (ℓ + 1))
      have hsp := integral_nonneg_le_split hE_meas hint_sc
        (K_bad := (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * 6 ^ (2 * p) * BAD)
        (hH_int.const_mul ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ))
        (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω))
        (fun ω hω ↦ good_pointwise_higher_le (hM_herm ω) hN hz hNη hM0 hB0 hCz hM0_sq ha_le
          (hE_G ω hω) (hE_B0 ω hω) (Or.inl rfl) hp (m := ℓ + 1) (by omega) (by omega) le_rfl
          hδ0 hδ1)
        (fun ω ↦ by
          have h0 := norm_iteratedDeriv_avgMulQ_bad_le hz hNη (a := a) (k := a)
            (B := Matrix.symmElementary a a) (Or.inl rfl) hp hℓL' (M ω) 0
          rw [hermPart_eq_self (hM_herm ω)] at h0
          have h48 : (4 : ℝ) ^ ℓ ≤ 8 ^ ℓ := pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
          have hp1 : (Real.sqrt N)⁻¹ ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_sN_le1
          calc _ ≤ ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) * BAD) * 1 :=
                mul_le_mul h0 hp1 (by positivity) (by positivity)
            _ ≤ _ := by rw [mul_one]; gcongr)
      rw [integral_mul_const, integral_const_mul] at hsp
      have hcos_le : |Real.cos θ ^ (ℓ + 1)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      have hcoeff : |Real.cos θ ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ)| ≤
          momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
        rw [abs_div, abs_mul, abs_of_pos hfac_pos]
        calc _ ≤ 1 * (momentCumulantBound μ (ℓ + 1) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) /
              (ℓ.factorial : ℝ) := by gcongr
          _ = _ := by ring
      have h16 : (2 * p : ℝ) ^ ℓ * 8 ^ ℓ = (16 * (p : ℝ)) ^ ℓ := by rw [← mul_pow]; congr 1; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) *
            ∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0‖ ∂P :=
            mul_le_mul hcoeff (norm_integral_le_integral_norm _) (norm_nonneg _) (by positivity)
        _ = (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
            ((∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0‖ ∂P) *
              (Real.sqrt N)⁻¹ ^ (ℓ + 1)) := by ring
        _ ≤ (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
            ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * H +
              (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * 6 ^ (2 * p) * BAD *
                P.real E_goodᶜ) := mul_le_mul_of_nonneg_left hsp (by positivity)
        _ = _ := by rw [← h16]; field_simp [hfac_pos.ne']
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)).trans
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ hterm a ℓ hℓ))
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hNpos.ne', one_mul, Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Bounds on the `2 ≤ ℓ < 4p + 4` off-diagonal cumulant sum (both `S_{ak}` and `Sk_{ak}`). -/
private lemma avg_off_hi_le {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 B0 I0 Cz δ : ℝ} (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0) (hCz : 1 ≤ Cz)
    (hM0_sq : M0 ≤ Real.sqrt N) (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u, (((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u u).im ≤ I0)
    (hE_B0 : ∀ ω ∈ E_good, ‖2 * normTrace (Real.cos θ • A ω + Real.sin θ • G ω) z + z‖ ≤ B0)
    {p : ℕ} (hp : 1 ≤ p)
    (hH_int : Integrable (fun ω ↦
      δ * ‖avgResidual (Real.cos θ • A ω + Real.sin θ • G ω) z‖ ^ (2 * p) +
        (δ⁻¹ * avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p)) P) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    let L : ℕ := 4 * p + 4
    let Ψ := avgMomScale N z.im M0 B0 I0 Cz
    let H := ∫ ω, (δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P
    let M_gl : ℝ := max 1 z.im⁻¹
    let BAD : ℝ := (‖z‖ + M_gl) ^ (2 * p) * M_gl ^ (6 * p + 4)
    ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L,
        ((((Real.cos θ) ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
          Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P)‖ ≤
      2 * (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) * H +
        2 * 6 ^ (2 * p) *
          (∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) *
          BAD * P.real E_goodᶜ := by
  intro M L Ψ H M_gl BAD
  have hinv_sN_le1 : (Real.sqrt N)⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N by exact_mod_cast hN)))
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  have hH_nn (ω : Ω) : 0 ≤ δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p) := by
    positivity
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := measurable_interp_mat hdata
  have hfam (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 2 L)
      (B : Fin N → Fin N → Matrix (Fin N) (Fin N) ℂ)
      (hB : ∀ a k, a ≠ k →
        B a k = Matrix.symmElementary a k ∨ B a k = Matrix.skewHermitianElementary a k) :
      (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B a k)) 0‖ ∂P ≤
        (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * H +
          (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * 6 ^ (2 * p) * BAD * P.real E_goodᶜ := by
    have ⟨hℓ2, hℓL⟩ := Finset.mem_Ico.mp hℓ
    have hℓL' : ℓ ≤ 4 * p + 4 := by dsimp only [L] at hℓL; omega
    have hint_in (a k : Fin N) (hk : k ∈ Finset.univ.erase a) :
        Integrable (fun ω ↦
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B a k)) 0‖) P :=
      (integrable_avgMulQ_deriv hz hNη hM_herm hM_meas (hB a k (Finset.ne_of_mem_erase hk).symm)
        hp hℓL').norm
    have hint_sum := (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum (Finset.univ.erase a) fun k hk ↦ hint_in a k hk).const_mul
        ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1))
    have hpull : (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B a k)) 0‖ ∂P =
        ∫ ω, ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B a k)) 0‖) ∂P := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum (Finset.univ.erase a) fun k hk ↦ hint_in a k hk]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦
        (integral_finsetSum (Finset.univ.erase a) fun k hk ↦ hint_in a k hk).symm
    rw [hpull]
    have hsp := integral_nonneg_le_split hE_meas hint_sum
      (hH_int.const_mul ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ))
      (fun ω ↦ mul_nonneg (by positivity) (hH_nn ω))
      (fun ω hω ↦ by
        by_cases h2 : ℓ = 2
        · subst h2
          exact good_offDiag_l2_le (hM_herm ω) hN hz hNη hM0 hB0 hI0 (by linarith) ha_le
            (hE_G ω hω) (hE_I ω hω) (hE_B0 ω hω) hp hδ0 hδ1 B hB
        · exact good_offDiag_ge3_le (hM_herm ω) hN hz hNη hM0 hB0 hCz hM0_sq ha_le
            (hE_G ω hω) (hE_B0 ω hω) hp (by omega) hδ0 hδ1 B hB)
      (fun ω ↦ by
        have hsum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
            ‖iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • B a k)) 0‖ ≤
            (N : ℝ) ^ 2 * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) * BAD) :=
          sum_sum_erase_le_sq_mul (by positivity) fun a k hk ↦ by
            have h0 := norm_iteratedDeriv_avgMulQ_bad_le hz hNη
              (hB a k (Finset.ne_of_mem_erase hk).symm) hp hℓL' (M ω) 0
            rw [hermPart_eq_self (hM_herm ω)] at h0; exact h0
        have hN_pow := inv_N_mul_sq_mul_inv_sqrtN_pow hN (m := ℓ + 1) (by omega)
        rw [show ℓ + 1 - 2 = ℓ - 1 by omega] at hN_pow
        have hp1 : (Real.sqrt N)⁻¹ ^ (ℓ - 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_sN_le1
        have h48 : (4 : ℝ) ^ ℓ ≤ 8 ^ ℓ := pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ
        calc (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, _
            ≤ (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ((N : ℝ) ^ 2 *
                ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) * BAD)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = ((N : ℝ)⁻¹ * (N : ℝ) ^ 2 * (Real.sqrt N)⁻¹ ^ (ℓ + 1)) *
                ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p) * BAD) := by ring
          _ ≤ 1 * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * 6 ^ (2 * p) * BAD) := by
              rw [hN_pow]; gcongr
          _ = _ := one_mul _)
    rw [integral_const_mul ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ)] at hsp
    exact hsp
  have hlevel (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 2 L) :
      (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ‖(((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
            Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
              momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
              (ℓ.factorial : ℝ) : ℝ) : ℂ) *
              ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P‖ ≤
        2 * (momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) * H +
          2 * 6 ^ (2 * p) * (momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ) *
            BAD * P.real E_goodᶜ := by
    have hK_nn : 0 ≤ momentCumulantBound μ (ℓ + 1) :=
      momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hdata.hμ_nonneg r) le_rfl
    have hfac_pos : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
    have hcos_le : |Real.cos θ ^ (ℓ + 1)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    have hpt (a k : Fin N) :
        ‖(((Real.cos θ) ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
          Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P‖ ≤
          (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) *
            ((∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0‖ ∂P) +
              ∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0‖ ∂P) := by
      have hκ_re := abs_momentCumulant_coord_le hN hdata.hμ_nonneg (fun r ↦ hdata.hA_re_mom r a k)
        (ℓ + 1)
      have hκ_im := abs_momentCumulant_coord_le hN hdata.hμ_nonneg (fun r ↦ hdata.hA_im_mom r a k)
        (ℓ + 1)
      have hc1 : |Real.cos θ ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ)| ≤
          momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
        rw [abs_div, abs_mul, abs_of_pos hfac_pos]
        exact (div_le_div_of_nonneg_right (mul_le_mul hcos_le hκ_re (abs_nonneg _) zero_le_one)
          hfac_pos.le).trans_eq (by ring)
      have hc2 : |Real.cos θ ^ (ℓ + 1) *
          momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ)| ≤
          momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ) * (Real.sqrt N)⁻¹ ^ (ℓ + 1) := by
        rw [abs_div, abs_mul, abs_of_pos hfac_pos]
        exact (div_le_div_of_nonneg_right (mul_le_mul hcos_le hκ_im (abs_nonneg _) zero_le_one)
          hfac_pos.le).trans_eq (by ring)
      have hm1 := mul_le_mul hc1
        (norm_integral_le_integral_norm (μ := P)
          (fun ω ↦ iteratedDeriv ℓ (fun t : ℝ ↦
            avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0))
        (norm_nonneg _) (by positivity)
      have hm2 := mul_le_mul hc2
        (norm_integral_le_integral_norm (μ := P)
          (fun ω ↦ iteratedDeriv ℓ (fun t : ℝ ↦
            avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0))
        (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    have hS := hfam ℓ hℓ Matrix.symmElementary (fun _ _ _ ↦ Or.inl rfl)
    have hSk := hfam ℓ hℓ Matrix.skewHermitianElementary (fun _ _ _ ↦ Or.inr rfl)
    have h16 : (2 * p : ℝ) ^ ℓ * 8 ^ ℓ = (16 * (p : ℝ)) ^ ℓ := by rw [← mul_pow]; congr 1; ring
    have hsum : (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ‖(((Real.cos θ) ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
          Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
            momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
            (ℓ.factorial : ℝ) : ℝ) : ℂ) *
            ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P‖ ≤
        (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
          ((N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              ∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0‖ ∂P +
            (N : ℝ)⁻¹ * (Real.sqrt N)⁻¹ ^ (ℓ + 1) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              ∫ ω, ‖iteratedDeriv ℓ (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0‖ ∂P) := by
      refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun k _ ↦ hpt a k)
        (by positivity)).trans_eq ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    calc _ ≤ (momentCumulantBound μ (ℓ + 1) / (ℓ.factorial : ℝ)) *
          (2 * ((2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * H +
            (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 8 ^ ℓ * 6 ^ (2 * p) * BAD * P.real E_goodᶜ)) :=
          hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = 2 * (momentCumulantBound μ (ℓ + 1) * ((2 * p : ℝ) ^ ℓ * 8 ^ ℓ)) * H +
          2 * 6 ^ (2 * p) * (momentCumulantBound μ (ℓ + 1) * ((2 * p : ℝ) ^ ℓ * 8 ^ ℓ)) *
            BAD * P.real E_goodᶜ := by field_simp [hfac_pos.ne']
      _ = _ := by rw [h16]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  let T (a k : Fin N) (ℓ : ℕ) : ℂ :=
    (((Real.cos θ) ^ (ℓ + 1) *
        momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
        (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
          avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
      Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
        momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) /
        (ℓ.factorial : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv ℓ (fun t : ℝ ↦
          avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P
  change (N : ℝ)⁻¹ * ‖∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, T a k ℓ‖ ≤ _
  have hnorm : (N : ℝ)⁻¹ * ‖∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, T a k ℓ‖ ≤
      ∑ ℓ ∈ Finset.Ico 2 L, (N : ℝ)⁻¹ * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖T a k ℓ‖ := by
    have h1 : ‖∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, T a k ℓ‖ ≤
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, ‖T a k ℓ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have hsw : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, ‖T a k ℓ‖ =
        ∑ ℓ ∈ Finset.Ico 2 L, ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ‖T a k ℓ‖ := by
      trans ∑ a : Fin N, ∑ ℓ ∈ Finset.Ico 2 L, ∑ k ∈ Finset.univ.erase a, ‖T a k ℓ‖
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    rw [hsw, Finset.mul_sum]
  refine hnorm.trans ((Finset.sum_le_sum fun ℓ hℓ ↦ hlevel ℓ hℓ).trans_eq ?_)
  rw [Finset.sum_add_distrib]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Averaged `2p`-th moment bound for the self-consistent semicircle residual**:
for any interpolated complex Hermitian Wigner--GUE matrix `M(θ) = cos θ • A + sin θ • G`,
`1 ≤ N`, `0 < z.im`, `1 ≤ N * z.im`, `1 ≤ M0 ≤ √N`, `16 * R * M0 ≤ 1`, `‖z‖ + M0 ≤ Cz`,
`(B0 + M0 / (N * z.im)) / (N * z.im) ≤ 1`, and any good event `E_good` where `‖G_{uv}‖ ≤ M0`,
`Im G_{uu} ≤ I0`, and `‖2 m_N(z) + z‖ ≤ B0`,
`E[‖m_N(z)² + z m_N(z) + 1‖^{2p}] ≤
  C_{p,c₂,μ} (Ψ_avg^{2p} + (‖z‖ + M_gl)^{2p} M_gl^{6p+4} P(Eᶜ))`. -/
theorem integral_norm_avgResidual_pow_le {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 B0 I0 Cz : ℝ} (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hI0 : 0 ≤ I0)
    (hCz_ge : ‖z‖ + M0 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (ha_le : (B0 + M0 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) ≤ 1)
    (hR_small : 16 * R * M0 ≤ 1)
    {E_good : Set Ω} (hE_meas : MeasurableSet E_good)
    (hE_G : ∀ ω ∈ E_good, ∀ u v, ‖((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u v‖ ≤ M0)
    (hE_I : ∀ ω ∈ E_good, ∀ u, (((Real.cos θ • A ω + Real.sin θ • G ω) - z • 1)⁻¹ u u).im ≤ I0)
    (hE_B0 : ∀ ω ∈ E_good, ‖2 * normTrace (Real.cos θ • A ω + Real.sin θ • G ω) z + z‖ ≤ B0)
    (p : ℕ) (hp : 1 ≤ p) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ∫ ω, ‖avgResidual (M ω) z‖ ^ (2 * p) ∂P ≤
      avgMomConst p c₂ μ * (avgMomScale N z.im M0 B0 I0 Cz) ^ (2 * p) +
      avgMomConst p c₂ μ *
        (‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4) * P.real E_goodᶜ := by
  intro M
  set L : ℕ := 4 * p + 4
  set Ψ := avgMomScale N z.im M0 B0 I0 Cz
  set W := avgMomWeight p c₂ μ
  have hW1 : 1 ≤ W := one_le_avgMomWeight p hdata.hc₂_nonneg hdata.hμ_nonneg
  set δ : ℝ := (2 * W)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by linarith))
  have hCz1 : 1 ≤ Cz := by linarith [norm_nonneg z]
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hz.le (by linarith) (by linarith)
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := measurable_interp_mat hdata
  set M_gl : ℝ := max 1 z.im⁻¹
  set Cz_gl : ℝ := ‖z‖ + M_gl
  set BAD : ℝ := Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)
  set C_rem : ℝ := (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 6 ^ (2 * p) * 5 ^ (2 * p) *
    4 ^ (6 * p + 4)
  have hR_int : Integrable (fun ω ↦ ‖avgResidual (M ω) z‖ ^ (2 * p)) P := by
    have hcont : Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
        ‖avgResidual (hermPart Y) z‖ ^ (2 * p)) :=
      (continuous_norm.comp (by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
          continuous_iteratedDeriv_avgResidual_zero (N := N)
            (Matrix.isHermitian_symmElementary ⟨0, hN⟩ ⟨0, hN⟩) hz.ne' 0)).pow (2 * p)
    have heq : (fun ω ↦ ‖avgResidual (M ω) z‖ ^ (2 * p)) =
        (fun Y ↦ ‖avgResidual (hermPart Y) z‖ ^ (2 * p)) ∘ M :=
      funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
    refine (integrable_const ((6 * Cz_gl * M_gl) ^ (2 * p))).mono'
      (by rw [heq]; exact (hcont.measurable.comp hM_meas).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [hermPart_eq_self (hM_herm ω)] using norm_avgResidual_global_le hz (M ω)) _)
  set U : ℝ := ∫ ω, ‖avgResidual (M ω) z‖ ^ (2 * p) ∂P
  have hU_nn : 0 ≤ U := integral_nonneg fun _ ↦ by positivity
  have hH_int : Integrable (fun ω ↦ δ * ‖avgResidual (M ω) z‖ ^ (2 * p) +
      (δ⁻¹ * Ψ) ^ (2 * p)) P := (hR_int.const_mul δ).add (integrable_const _)
  set H : ℝ := ∫ ω, (δ * ‖avgResidual (M ω) z‖ ^ (2 * p) + (δ⁻¹ * Ψ) ^ (2 * p)) ∂P
  have hH_eq : H = δ * U + (δ⁻¹ * Ψ) ^ (2 * p) := by
    dsimp only [H]
    rw [integral_add (hR_int.const_mul δ) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  -- Collect the 4 modular bounds
  have hRem_tot := avg_master_rem_le (B0 := B0) (I0 := I0) hdata hN hz hNη hM0 hCz_ge hM0_sq
    hR_small hE_G hp
  have ⟨hD_le, hOff1Q_le⟩ := avg_cancel_and_off1Q_le (M := M) hN hz hNη hM_herm hM0 hB0 hI0 hCz1
    hδ0 hδ1 hE_meas hE_G hE_I hE_B0 hp hH_int
  have ⟨hDiag1_le, hDiagHi_le⟩ := avg_diag_terms_le hdata hN hz hNη hM0 hB0 hCz1 hM0_sq ha_le
    hδ0 hδ1 hE_meas hE_G hE_B0 hp hH_int
  have hOffHi_le := avg_off_hi_le hdata hN hz hNη hM0 hB0 hI0 hCz1 hM0_sq ha_le hδ0 hδ1 hE_meas
    hE_G hE_I hE_B0 hp hH_int
  -- Complex decomposition of `(U : ℂ)` into the 7 bounded pieces
  let va (a : Fin N) : ℝ :=
    Real.cos θ ^ 2 * (∫ ω, (A ω a a).re ^ 2 ∂P) + Real.sin θ ^ 2 * (N : ℝ)⁻¹
  let hi_diag (a : Fin N) (ℓ : ℕ) : ℂ :=
    (((Real.cos θ ^ (ℓ + 1) * momentCumulant (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P) (ℓ + 1) /
      (ℓ.factorial : ℝ) : ℝ) : ℂ) * ∫ ω, iteratedDeriv ℓ
        (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P)
  let hi_off (a k : Fin N) (ℓ : ℕ) : ℂ :=
    (((Real.cos θ) ^ (ℓ + 1) * momentCumulant (fun r ↦ ∫ ω, (A ω a k).re ^ r ∂P) (ℓ + 1) /
      (ℓ.factorial : ℝ) : ℝ) : ℂ) * ∫ ω, iteratedDeriv ℓ
        (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 ∂P +
    Complex.I * (((Real.cos θ) ^ (ℓ + 1) *
      momentCumulant (fun r ↦ ∫ ω, (A ω a k).im ^ r ∂P) (ℓ + 1) / (ℓ.factorial : ℝ) : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv ℓ
        (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0 ∂P
  let E_off (a k : Fin N) : ℂ :=
    ∫ ω, M ω a k * avgMulQ z a k p (M ω) ∂P -
      ((2 * (N : ℝ))⁻¹ : ℂ) * ∫ ω,
        (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦
            avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P -
      ∑ ℓ ∈ Finset.Ico 2 L, hi_off a k ℓ
  let E_diag (a : Fin N) : ℂ :=
    ∫ ω, M ω a a * avgMulQ z a a p (M ω) ∂P -
      (va a : ℂ) * ∫ ω,
        deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P -
      ∑ ℓ ∈ Finset.Ico 2 L, hi_diag a ℓ
  let D_cancel (ω : Ω) : ℂ :=
    ((N : ℂ)⁻¹) ^ 2 * (∑ a : Fin N, (M ω - z • 1)⁻¹ a a * (M ω - z • 1)⁻¹ a a) *
      avgPowQ z p (M ω)
  let T_off1Q (ω : Ω) : ℂ :=
    ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
      (M ω - z • 1)⁻¹ k a *
        (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
          Complex.I * deriv (fun t : ℝ ↦
            avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0)
  have hU_decomp : (U : ℂ) =
      ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, E_off a k +
      ((N : ℂ)⁻¹) * ∑ a : Fin N, E_diag a +
      (∫ ω, D_cancel ω ∂P) + (∫ ω, T_off1Q ω ∂P) +
      ((N : ℂ)⁻¹) * ∑ a : Fin N, (va a : ℂ) *
        ∫ ω, deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P +
      ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ ℓ ∈ Finset.Ico 2 L, hi_diag a ℓ +
      ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, hi_off a k ℓ := by
    have hcont_Q : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ avgPowQ z p y) := by
      have hRc : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ avgResidual (hermPart y) z) := by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
          continuous_iteratedDeriv_avgResidual_zero (N := N)
            (Matrix.isHermitian_symmElementary ⟨0, hN⟩ ⟨0, hN⟩) hz.ne' 0
      have heq : (fun y : Matrix (Fin N) (Fin N) ℂ ↦ avgPowQ z p y) = fun y ↦
          ∏ i : Fin (2 * p - 1),
            if i.1 + 1 < p then avgResidual (hermPart y) z
            else star (avgResidual (hermPart y) z) := funext fun y ↦ avgPowQ_def z p y
      rw [heq]
      refine continuous_finsetProd _ fun i _ ↦ ?_
      split_ifs
      · exact hRc
      · exact Complex.continuous_conj.comp hRc
    have hQ_bd (Y : Matrix (Fin N) (Fin N) ℂ) :
        ‖avgPowQ z p Y‖ ≤ (6 * Cz_gl * M_gl) ^ (2 * p - 1) := by
      rw [norm_avgPowQ]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_avgResidual_global_le hz Y) _
    have hint_m2Q : Integrable (fun ω ↦ normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω))
        P := by
      have htc : Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ normTrace (hermPart y) z) := by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
          continuous_iteratedDeriv_normTrace_zero (N := N)
            (Matrix.isHermitian_symmElementary ⟨0, hN⟩ ⟨0, hN⟩) hz.ne' 0
      have heq : (fun ω ↦ normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω)) =
          (fun y ↦ normTrace (hermPart y) z * normTrace (hermPart y) z * avgPowQ z p y) ∘ M :=
        funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      rw [heq]
      refine (integrable_const (M_gl ^ 2 * (6 * Cz_gl * M_gl) ^ (2 * p - 1))).mono'
        (((htc.mul htc).mul hcont_Q).measurable.comp hM_meas).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      have hm := (norm_normTrace_le_inv_im (isHermitian_hermPart (M ω)) hz).trans (le_max_right 1 _)
      rw [Function.comp_apply, norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul hm hm (norm_nonneg _)
        (by linarith [le_max_left (1 : ℝ) z.im⁻¹]))
        (hQ_bd (M ω)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hint_GGQ (a k : Fin N) :
        Integrable (fun ω ↦ -2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω))
          P := by
      have hGc (u v : Fin N) :
          Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ (hermPart y - z • 1)⁻¹ u v) :=
        ((continuous_apply v).comp (continuous_apply u)).comp (continuous_resolvent_hermPart hz.ne')
      have heq : (fun ω ↦ -2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω)) =
          (fun y ↦ -2 * ((hermPart y - z • 1)⁻¹ k k * (hermPart y - z • 1)⁻¹ a a) * avgPowQ z p y) ∘
            M := funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      rw [heq]
      refine (integrable_const (2 * M_gl ^ 2 * (6 * Cz_gl * M_gl) ^ (2 * p - 1))).mono'
        (((continuous_const.mul ((hGc k k).mul (hGc a a))).mul hcont_Q).measurable.comp
          hM_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      have hg1 := (norm_resolvent_apply_le_inv_im (isHermitian_hermPart (M ω)) hz k k).trans
        (le_max_right 1 _)
      have hg2 := (norm_resolvent_apply_le_inv_im (isHermitian_hermPart (M ω)) hz a a).trans
        (le_max_right 1 _)
      rw [Function.comp_apply, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hg1 hg2 (norm_nonneg _) (by linarith [le_max_left (1 : ℝ) z.im⁻¹]))
        (by norm_num)) (hQ_bd (M ω)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hint_entry (a k : Fin N) :
        Integrable (fun ω ↦ M ω a k * avgMulQ z a k p (M ω)) P := by
      have hcont :
          Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦ avgMulQ z a k p (hermPart y)) := by
        simpa only [iteratedDeriv_zero, zero_smul, add_zero] using
          continuous_iteratedDeriv_avgMulQ_zero (Matrix.isHermitian_symmElementary a k) hz.ne'
            a k hp 0
      have heq : (fun ω ↦ avgMulQ z a k p (M ω)) = (fun y ↦ avgMulQ z a k p (hermPart y)) ∘ M :=
        funext fun ω ↦ by simp [hermPart_eq_self (hM_herm ω)]
      obtain ⟨K, hK⟩ := exists_bound_iteratedDeriv_avgMulQ (Matrix.isHermitian_symmElementary a k)
        hz.ne' a k hp 0
      refine integrable_interp_entry_mul hdata a k
        (by rw [heq]; exact hcont.measurable.comp hM_meas) (K := K) fun ω ↦ ?_
      simpa only [iteratedDeriv_zero, zero_smul, add_zero, hermPart_eq_self (hM_herm ω)] using
        hK (M ω) 0
    have hU_eq : (U : ℂ) =
        ((N : ℂ)⁻¹) * ∑ a : Fin N, ∫ ω, M ω a a * avgMulQ z a a p (M ω) ∂P +
        ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ∫ ω, M ω a k * avgMulQ z a k p (M ω) ∂P +
        ∫ ω, normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω) ∂P := by
      have hpt (ω : Ω) : ((‖avgResidual (M ω) z‖ ^ (2 * p) : ℝ) : ℂ) =
          ((N : ℂ)⁻¹) * ∑ a : Fin N, M ω a a * avgMulQ z a a p (M ω) +
          ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, M ω a k * avgMulQ z a k p (M ω) +
          normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω) := by
        rw [← hermPart_eq_self (hM_herm ω), ← avgResidual_mul_avgPowQ hp (M ω),
          hermPart_eq_self (hM_herm ω), avgResidual_eq_sum (hM_herm ω) hN hz.ne', add_mul]
        congr 1; rw [mul_assoc, Finset.sum_mul]
        have hsp (a : Fin N) :
            (∑ k : Fin N, M ω a k * (M ω - z • 1)⁻¹ k a) * avgPowQ z p (M ω) =
              M ω a a * avgMulQ z a a p (M ω) +
                ∑ k ∈ Finset.univ.erase a, M ω a k * avgMulQ z a k p (M ω) := by
          rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          simp only [avgMulQ_def, hermPart_eq_self (hM_herm ω), mul_assoc]
        simp_rw [hsp, Finset.sum_add_distrib, mul_add]
      have hd := (integrable_finsetSum Finset.univ fun a _ ↦ hint_entry a a).const_mul ((N : ℂ)⁻¹)
      have ho := (integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum (Finset.univ.erase a) fun k _ ↦ hint_entry a k).const_mul ((N : ℂ)⁻¹)
      have hdo : Integrable (fun ω ↦
          ((N : ℂ)⁻¹) * ∑ a : Fin N, M ω a a * avgMulQ z a a p (M ω) +
          ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, M ω a k * avgMulQ z a k p (M ω))
          P := hd.add ho
      rw [show (U : ℂ) = ∫ ω, ((‖avgResidual (M ω) z‖ ^ (2 * p) : ℝ) : ℂ) ∂P from
        integral_ofReal.symm]
      simp_rw [hpt]
      rw [integral_add hdo hint_m2Q, integral_add hd ho, integral_const_mul,
        integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦ hint_entry a a,
        integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum (Finset.univ.erase a) fun k _ ↦ hint_entry a k]
      congr 2; congr 1
      exact Finset.sum_congr rfl fun a _ ↦
        integral_finsetSum (Finset.univ.erase a) fun k _ ↦ hint_entry a k
    have hl1_cancel :
        ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
            ((2 * (N : ℝ))⁻¹ : ℂ) * ∫ ω,
              (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P +
          ∫ ω, normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω) ∂P =
        (∫ ω, D_cancel ω ∂P) + (∫ ω, T_off1Q ω ∂P) := by
      have hint_l1 (a k : Fin N) :
          Integrable (fun ω ↦
            deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
              Complex.I * deriv (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) P := by
        have hS := integrable_avgMulQ_deriv (P := P) hz hNη hM_herm hM_meas
          (B := Matrix.symmElementary a k) (Or.inl rfl) hp (by omega : 1 ≤ 4 * p + 4)
        have hSk := integrable_avgMulQ_deriv (P := P) hz hNη hM_herm hM_meas
          (B := Matrix.skewHermitianElementary a k) (Or.inr rfl) hp (by omega : 1 ≤ 4 * p + 4)
        have hS' : Integrable (fun ω ↦
            deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0) P := by
          simpa only [iteratedDeriv_one] using hS
        have hSk' : Integrable (fun ω ↦
            deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0)
            P := by simpa only [iteratedDeriv_one] using hSk
        exact hS'.add (hSk'.const_mul Complex.I)
      have hint_D : Integrable D_cancel P := by
        have hD_eq : D_cancel = fun ω ↦ ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) *
            ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              (-2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω)) +
            normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω) :=
          funext fun ω ↦ (avgResidual_l1_cancel_eq (M ω) hN z p).symm
        rw [hD_eq]
        exact ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun k _ ↦
          hint_GGQ a k).const_mul _).add hint_m2Q
      have hint_T : Integrable T_off1Q P := by
        have hT_eq : T_off1Q = fun ω ↦ ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) *
            ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              ((deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) -
              (-2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω))) := by
          funext ω; dsimp only [T_off1Q]; congr 1
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          linear_combination -(avgMulQ_offDiag_l1_split (hM_herm ω) hz.ne'
            (Finset.ne_of_mem_erase hk).symm p)
        rw [hT_eq]
        exact (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun k _ ↦
          (hint_l1 a k).sub (hint_GGQ a k)).const_mul _
      have hcast : ((2 * (N : ℝ))⁻¹ : ℂ) = ((2 * (N : ℂ))⁻¹) := by push_cast; rfl
      have hpull :
          ((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) *
              ∫ ω, (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P =
            ∫ ω, ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ ↦
          integrable_finsetSum _ fun k _ ↦ hint_l1 a k]
        simp_rw [hcast, ← Finset.mul_sum, mul_assoc]
        congr 2; exact Finset.sum_congr rfl fun a _ ↦
          (integral_finsetSum _ fun k _ ↦ hint_l1 a k).symm
      rw [hpull, ← integral_add ((integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun k _ ↦ hint_l1 a k).const_mul _) hint_m2Q,
        ← integral_add hint_D hint_T]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [D_cancel, T_off1Q]
      have hsp : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) =
          (∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
            (-2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω))) +
          (∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, (M ω - z • 1)⁻¹ k a *
            (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
              Complex.I * deriv (fun t : ℝ ↦
                avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦
          avgMulQ_offDiag_l1_split (hM_herm ω) hz.ne' (Finset.ne_of_mem_erase hk).symm p
      have hmul : ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
            (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
              Complex.I * deriv (fun t : ℝ ↦
                avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) =
          ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) *
            ((∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
              (-2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω))) +
            (∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, (M ω - z • 1)⁻¹ k a *
              (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
                Complex.I * deriv (fun t : ℝ ↦
                  avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0))) := by
        congr 1
      calc _ = ((N : ℂ)⁻¹) * ((2 * (N : ℂ))⁻¹) *
              ((∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
                (-2 * ((M ω - z • 1)⁻¹ k k * (M ω - z • 1)⁻¹ a a) * avgPowQ z p (M ω))) +
              (∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, (M ω - z • 1)⁻¹ k a *
                (deriv (fun t : ℝ ↦ avgPowQ z p (M ω + t • Matrix.symmElementary a k)) 0 +
                  Complex.I * deriv (fun t : ℝ ↦
                    avgPowQ z p (M ω + t • Matrix.skewHermitianElementary a k)) 0))) +
              normTrace (M ω) z * normTrace (M ω) z * avgPowQ z p (M ω) := by
            congr 1
        _ = _ := by rw [mul_add]; linear_combination avgResidual_l1_cancel_eq (M ω) hN z p
    have hdiag_sum : ∑ a : Fin N, ∫ ω, M ω a a * avgMulQ z a a p (M ω) ∂P =
        (∑ a : Fin N, E_diag a) +
        (∑ a : Fin N, (va a : ℂ) * ∫ ω,
          deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P) +
        ∑ a : Fin N, ∑ ℓ ∈ Finset.Ico 2 L, hi_diag a ℓ := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [E_diag]; ring
    have hoff_sum : ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
          ∫ ω, M ω a k * avgMulQ z a k p (M ω) ∂P =
        (∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, E_off a k) +
        (∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ((2 * (N : ℝ))⁻¹ : ℂ) * ∫ ω,
          (deriv (fun t : ℝ ↦ avgMulQ z a k p (M ω + t • Matrix.symmElementary a k)) 0 +
            Complex.I * deriv (fun t : ℝ ↦
              avgMulQ z a k p (M ω + t • Matrix.skewHermitianElementary a k)) 0) ∂P) +
        ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, ∑ ℓ ∈ Finset.Ico 2 L, hi_off a k ℓ := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [E_off]; ring
    rw [hU_eq, hdiag_sum, hoff_sum, mul_add, mul_add, mul_add, mul_add]
    linear_combination hl1_cancel
  -- Triangle inequality and `(1/2) * U` absorption
  have htri : U ≤
      (‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a, E_off a k‖ +
        ‖((N : ℂ)⁻¹) * ∑ a : Fin N, E_diag a‖) +
      ‖∫ ω, D_cancel ω ∂P‖ + ‖∫ ω, T_off1Q ω ∂P‖ +
      ‖((N : ℂ)⁻¹) * ∑ a : Fin N, (va a : ℂ) *
        ∫ ω, deriv (fun t : ℝ ↦ avgMulQ z a a p (M ω + t • Matrix.symmElementary a a)) 0 ∂P‖ +
      ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ ℓ ∈ Finset.Ico 2 L, hi_diag a ℓ‖ +
      ‖((N : ℂ)⁻¹) * ∑ a : Fin N, ∑ k ∈ Finset.univ.erase a,
        ∑ ℓ ∈ Finset.Ico 2 L, hi_off a k ℓ‖ := by
    rw [show U = ‖(U : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hU_nn],
      hU_decomp]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  set S_cum : ℝ := ∑ ℓ ∈ Finset.Ico 2 L, momentCumulantBound μ (ℓ + 1) * (16 * (p : ℝ)) ^ ℓ
  have hS_nn : 0 ≤ S_cum := Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
    (momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hdata.hμ_nonneg r) le_rfl) (by positivity)
  have hW_eq : W = 1 + 4 * (p : ℝ) + (c₂ + 1) * (1 + 16 * (p : ℝ)) + 3 * S_cum := rfl
  have hU_le : U ≤ W * H + 3 * cumulantRemConst L μ * C_rem * Ψ ^ (2 * p) +
      (3 * cumulantRemConst L μ * C_rem + 6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) +
        3 * 6 ^ (2 * p) * S_cum) * BAD * P.real E_goodᶜ := by
    have hsum_bd := add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hRem_tot hD_le) hOff1Q_le) hDiag1_le) hDiagHi_le) hOffHi_le
    exact (htri.trans hsum_bd).trans_eq (by rw [hW_eq]; ring)
  have hWH : W * H = (1 / 2) * U + W * (2 * W) ^ (2 * p) * Ψ ^ (2 * p) := by
    have hWpos : (0 : ℝ) < W := by linarith
    rw [hH_eq]; dsimp only [δ]; rw [inv_inv, mul_pow]; field_simp [hWpos.ne']
  have hC_half : avgMomConst p c₂ μ / 2 =
      W * (2 * W) ^ (2 * p) + 3 * cumulantRemConst L μ * C_rem +
      6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) + 3 * 6 ^ (2 * p) * S_cum := by
    rw [avgMomConst_def]; dsimp only [L, W, C_rem, S_cum]; ring
  have hC1 : W * (2 * W) ^ (2 * p) + 3 * cumulantRemConst L μ * C_rem ≤ avgMomConst p c₂ μ / 2 := by
    rw [hC_half]; have hc2 := hdata.hc₂_nonneg
    linarith [show 0 ≤ 6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) by positivity,
      show 0 ≤ 3 * 6 ^ (2 * p) * S_cum by positivity]
  have hC2 : 3 * cumulantRemConst L μ * C_rem + 6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) +
      3 * 6 ^ (2 * p) * S_cum ≤ avgMomConst p c₂ μ / 2 := by
    rw [hC_half]; have hW_nn : 0 ≤ W := by linarith
    linarith [show 0 ≤ W * (2 * W) ^ (2 * p) by positivity]
  have hfinal : U ≤ (1 / 2) * U + (avgMomConst p c₂ μ / 2) * Ψ ^ (2 * p) +
      (avgMomConst p c₂ μ / 2) * BAD * P.real E_goodᶜ := by
    have hP_nn : 0 ≤ P.real E_goodᶜ := measureReal_nonneg
    have hU_sub : U ≤ (1 / 2) * U + (W * (2 * W) ^ (2 * p) + 3 * cumulantRemConst L μ * C_rem) *
        Ψ ^ (2 * p) +
      (3 * cumulantRemConst L μ * C_rem + 6 ^ (2 * p) * (2 + 8 * (p : ℝ) * (c₂ + 2)) +
        3 * 6 ^ (2 * p) * S_cum) * BAD * P.real E_goodᶜ := by
      rw [hWH] at hU_le; exact hU_le.trans_eq (by ring)
    exact hU_sub.trans (by gcongr)
  change U ≤ avgMomConst p c₂ μ * Ψ ^ (2 * p) +
    avgMomConst p c₂ μ * Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4) * P.real E_goodᶜ
  have hBAD_eq : BAD = Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4) := rfl
  linarith [hfinal, hBAD_eq]

end AvgMomTheorem

end ProbabilityTheory
