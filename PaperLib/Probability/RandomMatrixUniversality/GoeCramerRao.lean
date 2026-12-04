module

public import PaperLib.Probability.RandomMatrixUniversality.GoeSeparationBound

import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# GOE Spectral Cramér--Rao Variance Lower Bound

Applies `gaussian_divergence_variance_lower_bound` to `f(g) = N⁻¹ Im tr((H(g) - i y I)⁻¹)` and
the score vector field `V_p(g) = Im tr(G(g)² E_p)` at `y = η / (N ρ)`, combining the exact
spectral trace contractions from `GoeSeparationBound` to yield the finite-`N` GOE
spectral Cramér--Rao variance lower bound.

## Main declarations

* `ProbabilityTheory.goe_im_resolvent_variance_lower_bound`

## Source correspondence

Companion module to `PaperLib.Probability.RandomMatrixUniversality.GoeSeparationBound`.

-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

section CramerRaoHelpers

private def crTraceMulCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mk
    ⟨⟨fun X ↦ (A * X).trace, fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]⟩,
      fun (c : ℝ) X ↦ by
        change (A * (c • X)).trace = c • (A * X).trace
        rw [Matrix.mul_smul, Matrix.trace_smul]⟩
    (by
      have h : Continuous (fun X : Matrix (Fin N) (Fin N) ℂ ↦ (A * X).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
          continuous_const.mul ((continuous_apply i).comp ((continuous_apply k).comp continuous_id))
      exact h)

private lemma cr_diff_trace {N : ℕ}
    {f : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun g ↦ (f g).trace) := by
  have heq : (fun g ↦ (f g).trace) = ⇑(crTraceMulCLM (1 : Matrix (Fin N) (Fin N) ℂ)) ∘ f :=
    funext fun g ↦ by change (f g).trace = (1 * f g).trace; rw [Matrix.one_mul]
  rw [heq]; exact (crTraceMulCLM 1).differentiable.comp hf

private lemma cr_hasDerivAt_trace {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ (f t).trace) f'.trace s := by
  have heq : (fun t ↦ (f t).trace) = fun t ↦ crTraceMulCLM 1 (f t) :=
    funext fun t ↦ by change (f t).trace = (1 * f t).trace; rw [Matrix.one_mul]
  rw [heq]
  refine ((crTraceMulCLM 1).hasFDerivAt.comp_hasDerivAt s hf).congr_deriv ?_
  change (1 * f').trace = f'.trace; rw [Matrix.one_mul]

private lemma cr_norm_mul2 {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ha)

private lemma cr_norm_mul3 {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) :
    ‖A * B * C‖ ≤ a * b * c :=
  cr_norm_mul2 (mul_nonneg ha hb) (cr_norm_mul2 ha hA hB) hC

private lemma cr_norm_mul5 {N : ℕ} {M1 M2 M3 M4 M5 : Matrix (Fin N) (Fin N) ℂ}
    {c1 c2 c3 c4 c5 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (hc4 : 0 ≤ c4)
    (h1 : ‖M1‖ ≤ c1) (h2 : ‖M2‖ ≤ c2) (h3 : ‖M3‖ ≤ c3) (h4 : ‖M4‖ ≤ c4)
    (h5 : ‖M5‖ ≤ c5) : ‖M1 * M2 * M3 * M4 * M5‖ ≤ c1 * c2 * c3 * c4 * c5 :=
  cr_norm_mul2 (mul_nonneg (mul_nonneg (mul_nonneg hc1 hc2) hc3) hc4)
    (cr_norm_mul2 (mul_nonneg (mul_nonneg hc1 hc2) hc3) (cr_norm_mul3 hc1 hc2 h1 h2 h3) h4) h5

private lemma cr_norm_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (hA : ‖A‖ ≤ c) :
    ‖A ^ 2‖ ≤ c ^ 2 :=
  (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)

private lemma cr_norm_trace_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A.trace‖ ≤ (N : ℝ) * ‖A‖ := by
  simpa [Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm A

private lemma cr_norm_inv_sub_I_mul_sq {x y : ℝ} :
    ‖((x : ℂ) - Complex.I * y)⁻¹‖ ^ 2 = 1 / (x ^ 2 + y ^ 2) := by
  rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, one_div]; ring

end CramerRaoHelpers

/-- **GOE spectral Cramér--Rao variance lower bound.**
Applying `gaussian_divergence_variance_lower_bound` to `f(g) = N⁻¹ Im tr((H(g) - i y I)⁻¹)`
and `V_p(g) = Im tr(G(g)² E_p)` at `y = η / (N ρ)` yields an explicit finite-`N` lower bound on
`Var(f)` in terms of `goeSlopeKernel` and `goeHessKernel` at the rescaled eigenvalues
`x_j = N ρ λ_j`. -/
theorem goe_im_resolvent_variance_lower_bound {N : ℕ} [NeZero N] {ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) :
    let y := η / ((N : ℝ) * ρ)
    let μ := gaussianMatrixMeasure N
    let ev : (Fin N × Fin N → ℝ) → Fin N → ℝ := fun g j ↦
      (N : ℝ) * ρ * (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm)
    let f : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
      (N : ℝ)⁻¹ * ((gaussianEnsemble 1 N g - (Complex.I * y) • 1)⁻¹.trace).im
    ρ ^ 2 * (∫ g, ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2 ∂μ) ^ 2 ≤
      variance f μ *
        ((2 * (N : ℝ) * ρ ^ 2)⁻¹ *
            (∫ g, ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2 ∂μ) +
          (∫ g, ∑ j : Fin N, goeHessKernel η (ev g j) (ev g j) ^ 2 ∂μ) +
          (1 / 2 : ℝ) *
            (∫ g, ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
              goeHessKernel η (ev g j) (ev g k) ^ 2 ∂μ)) := by
  intro y μ ev f
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hypos : 0 < y := div_pos hη (mul_pos hNpos hρ)
  set z : ℂ := Complex.I * y
  have hzim : z.im = y := by simp [z]
  have hz : z.im ≠ 0 := hzim ▸ hypos.ne'
  set G : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun g ↦ (gaussianEnsemble 1 N g - z • 1)⁻¹
  have hG_le : ∀ g, ‖G g‖ ≤ y⁻¹ := fun g ↦ by
    simpa [hzim, abs_of_pos hypos] using
      (isHermitian_gaussianEnsemble 1 N g).l2_opNorm_inv_sub_smul_one_le (z := z) hz
  have hG_diff : Differentiable ℝ G := fun g ↦
    (hasFDerivAt_resolvent_goe_entry hz g).differentiableAt
  set V : (Fin N × Fin N) → (Fin N × Fin N → ℝ) → ℝ :=
    fun p g ↦ ((G g ^ 2 * goeBasis p).trace).im
  have hf_diff : Differentiable ℝ f :=
    (Complex.imCLM.differentiable.comp (cr_diff_trace hG_diff)).const_mul (N : ℝ)⁻¹
  have hV_diff : ∀ p, Differentiable ℝ (V p) := fun p ↦
    Complex.imCLM.differentiable.comp
      (cr_diff_trace ((hG_diff.pow 2).mul (differentiable_const (goeBasis p))))
  have hdf_deriv : ∀ p g,
      HasDerivAt (fun s ↦ f (Function.update g p s))
        (-(N : ℝ)⁻¹ * V p g) (g p) := fun p g ↦ by
    refine ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (g p)
      (cr_hasDerivAt_trace (hasDerivAt_resolvent_goe_update hz g p))).const_mul
      (N : ℝ)⁻¹).congr_deriv ?_
    change (N : ℝ)⁻¹ * ((-G g * goeBasis p * G g).trace).im = -(N : ℝ)⁻¹ * V p g
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_im, mul_neg, neg_mul]
    congr 2; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← sq]
  have hdG2_upd : ∀ q g, HasDerivAt (fun s ↦ G (Function.update g q s) ^ 2)
      (-(G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g)) (g q) := fun q g ↦ by
    have hdG := hasDerivAt_resolvent_goe_update hz g q
    simp_rw [sq]
    refine (hdG.mul hdG).congr_deriv ?_
    simp only [Function.update_eq_self, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hdV_deriv : ∀ p q g,
      HasDerivAt (fun s ↦ V p (Function.update g q s))
        ((-((G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g) * goeBasis p).trace).im)
        (g q) := fun p q g ↦ by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (g q)
      (cr_hasDerivAt_trace ((hdG2_upd q g).mul_const (goeBasis p)))).congr_deriv ?_
    change ((-(G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g) *
      goeBasis p).trace).im = _
    rw [Matrix.neg_mul, Matrix.trace_neg]
  have hdV_eq : ∀ p q g,
      deriv (fun s ↦ V p (Function.update g q s)) (g q) =
        (-((G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g) * goeBasis p).trace).im :=
    fun p q g ↦ (hdV_deriv p q g).deriv
  have hdV_symm : ∀ p q g,
      deriv (fun s ↦ V p (Function.update g q s)) (g q) =
        deriv (fun s ↦ V q (Function.update g p s)) (g p) := fun p q g ↦ by
    rw [hdV_eq, hdV_eq]; congr 2
    have h1 : (G g * goeBasis q * G g ^ 2 * goeBasis p).trace =
        (G g ^ 2 * goeBasis p * G g * goeBasis q).trace := by
      rw [show G g * goeBasis q * G g ^ 2 * goeBasis p =
          (G g * goeBasis q) * (G g ^ 2 * goeBasis p) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have h2 : (G g ^ 2 * goeBasis q * G g * goeBasis p).trace =
        (G g * goeBasis p * G g ^ 2 * goeBasis q).trace := by
      rw [show G g ^ 2 * goeBasis q * G g * goeBasis p =
          (G g ^ 2 * goeBasis q) * (G g * goeBasis p) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    simp only [Matrix.add_mul, Matrix.trace_add, h1, h2]; ring
  have hdV_diff : ∀ p q,
      Differentiable ℝ (fun g ↦ deriv (fun s ↦ V p (Function.update g q s)) (g q)) :=
    fun p q ↦ by
    simp_rw [hdV_eq]
    exact Complex.imCLM.differentiable.comp
      ((cr_diff_trace
        ((((hG_diff.mul (differentiable_const _)).mul (hG_diff.pow 2)).add
          (((hG_diff.pow 2).mul (differentiable_const _)).mul hG_diff)).mul
          (differentiable_const _))).neg)
  let d2Term : (Fin N × Fin N) → (Fin N × Fin N) → (Fin N × Fin N) →
      (Fin N × Fin N → ℝ) → ℂ :=
    fun p q r g ↦
      ((G g * goeBasis r * G g * goeBasis q * G g ^ 2 +
        G g * goeBasis q * G g * goeBasis r * G g ^ 2 +
        G g * goeBasis q * G g ^ 2 * goeBasis r * G g +
        G g * goeBasis r * G g ^ 2 * goeBasis q * G g +
        G g ^ 2 * goeBasis r * G g * goeBasis q * G g +
        G g ^ 2 * goeBasis q * G g * goeBasis r * G g) * goeBasis p).trace
  have hddV_deriv : ∀ p q r g,
      HasDerivAt (fun t ↦ deriv (fun s ↦ V p (Function.update (Function.update g r t) q s))
          (Function.update g r t q)) ((d2Term p q r g).im) (g r) := fun p q r g ↦ by
    simp_rw [hdV_eq]
    have hdG := hasDerivAt_resolvent_goe_update hz g r
    have h1 := ((hdG.mul_const (goeBasis q)).mul (hdG2_upd r g)).add
      (((hdG2_upd r g).mul_const (goeBasis q)).mul hdG)
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (g r)
      (cr_hasDerivAt_trace (h1.mul_const (goeBasis p))).neg).congr_deriv ?_
    change (-(((((-G g * goeBasis r * G g) * goeBasis q) * G (Function.update g r (g r)) ^ 2 +
        (G (Function.update g r (g r)) * goeBasis q) *
          -(G g * goeBasis r * G g ^ 2 + G g ^ 2 * goeBasis r * G g)) +
      ((-(G g * goeBasis r * G g ^ 2 + G g ^ 2 * goeBasis r * G g) * goeBasis q) *
          G (Function.update g r (g r)) +
        (G (Function.update g r (g r)) ^ 2 * goeBasis q) * (-G g * goeBasis r * G g))) *
      goeBasis p).trace).im = (d2Term p q r g).im
    congr 1; simp only [Function.update_eq_self, d2Term]
    rw [← Matrix.trace_neg]; congr 1
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, neg_add, neg_neg,
      Matrix.mul_assoc]; abel
  have hsymm : ∀ a b g,
      deriv (fun s ↦ deriv (fun t ↦ V a (Function.update (Function.update g b s) a t))
        (Function.update g b s a)) (g b) =
      deriv (fun t ↦ deriv (fun s ↦ V a (Function.update (Function.update g a t) b s))
        (Function.update g a t b)) (g a) := fun a b g ↦ by
    rw [(hddV_deriv a a b g).deriv, (hddV_deriv a b a g).deriv]
    have hM : (G g * goeBasis b * G g * goeBasis a * G g ^ 2 +
        G g * goeBasis a * G g * goeBasis b * G g ^ 2 +
        G g * goeBasis a * G g ^ 2 * goeBasis b * G g +
        G g * goeBasis b * G g ^ 2 * goeBasis a * G g +
        G g ^ 2 * goeBasis b * G g * goeBasis a * G g +
        G g ^ 2 * goeBasis a * G g * goeBasis b * G g) =
      (G g * goeBasis a * G g * goeBasis b * G g ^ 2 +
        G g * goeBasis b * G g * goeBasis a * G g ^ 2 +
        G g * goeBasis b * G g ^ 2 * goeBasis a * G g +
        G g * goeBasis a * G g ^ 2 * goeBasis b * G g +
        G g ^ 2 * goeBasis a * G g * goeBasis b * G g +
        G g ^ 2 * goeBasis b * G g * goeBasis a * G g) := by abel
    simp only [d2Term, hM]
  set B : ℝ := max 1 ((N : ℝ) * (y⁻¹ + 2 * y⁻¹ ^ 2 + 8 * y⁻¹ ^ 3 + 48 * y⁻¹ ^ 4))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_ge : (N : ℝ) * (y⁻¹ + 2 * y⁻¹ ^ 2 + 8 * y⁻¹ ^ 3 + 48 * y⁻¹ ^ 4) ≤ B :=
    le_max_right _ _
  have hyi : 0 ≤ y⁻¹ := by positivity
  have htr_prod : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (c : ℝ), ‖M‖ ≤ c →
      |(M.trace).im| ≤ (N : ℝ) * c := fun M c hMc ↦
    (Complex.abs_im_le_norm _).trans ((cr_norm_trace_le M).trans
      (mul_le_mul_of_nonneg_left hMc hNpos.le))
  have hf_bdd : ∀ g, |f g| ≤ B := fun g ↦ by
    have h1 : |f g| ≤ y⁻¹ := by
      simp only [f, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
      exact (mul_le_mul_of_nonneg_left (htr_prod (G g) y⁻¹ (hG_le g))
        (inv_nonneg.mpr hNpos.le)).trans_eq (by field_simp [hN0])
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.pos N : 1 ≤ N)
    have hpos : 0 ≤ 2 * y⁻¹ ^ 2 + 8 * y⁻¹ ^ 3 + 48 * y⁻¹ ^ 4 := by positivity
    have hle : y⁻¹ ≤ (N : ℝ) * (y⁻¹ + 2 * y⁻¹ ^ 2 + 8 * y⁻¹ ^ 3 + 48 * y⁻¹ ^ 4) := by
      nlinarith
    exact h1.trans (hle.trans hB_ge)
  have hV_bdd : ∀ p g, |V p g| ≤ B := fun p g ↦ by
    have hnorm : ‖G g ^ 2 * goeBasis p‖ ≤ 2 * y⁻¹ ^ 2 :=
      (cr_norm_mul2 (by positivity) (cr_norm_sq (hG_le g)) (l2OpNorm_goeBasis_le_two p)).trans_eq
        (by ring)
    have hpos : 0 ≤ y⁻¹ + 8 * y⁻¹ ^ 3 + 48 * y⁻¹ ^ 4 := by positivity
    exact (htr_prod _ _ hnorm).trans <|
      (mul_le_mul_of_nonneg_left (by linarith) hNpos.le).trans hB_ge
  have hdf_bdd : ∀ p g,
      |deriv (fun s ↦ f (Function.update g p s)) (g p)| ≤ B := fun p g ↦ by
    rw [(hdf_deriv p g).deriv, neg_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hN1 : (N : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (NeZero.pos N : 1 ≤ N))
    exact (mul_le_of_le_one_left (abs_nonneg _) hN1).trans (hV_bdd p g)
  have hdV_bdd : ∀ p q g,
      |deriv (fun s ↦ V p (Function.update g q s)) (g q)| ≤ B := fun p q g ↦ by
    rw [hdV_eq, Complex.neg_im, abs_neg]
    have hG2 := cr_norm_sq (hG_le g)
    have hM1 : ‖G g * goeBasis q * G g ^ 2‖ ≤ 2 * y⁻¹ ^ 3 :=
      (cr_norm_mul3 hyi zero_le_two (hG_le g) (l2OpNorm_goeBasis_le_two q) hG2).trans_eq (by ring)
    have hM2 : ‖G g ^ 2 * goeBasis q * G g‖ ≤ 2 * y⁻¹ ^ 3 :=
      (cr_norm_mul3 (by positivity) zero_le_two hG2 (l2OpNorm_goeBasis_le_two q)
        (hG_le g)).trans_eq (by ring)
    have hMadd : ‖G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g‖ ≤ 4 * y⁻¹ ^ 3 :=
      (norm_add_le _ _).trans (by linarith)
    have hM : ‖(G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g) * goeBasis p‖ ≤
        8 * y⁻¹ ^ 3 :=
      (cr_norm_mul2 (by positivity) hMadd (l2OpNorm_goeBasis_le_two p)).trans_eq (by ring)
    have hpos : 0 ≤ y⁻¹ + 2 * y⁻¹ ^ 2 + 48 * y⁻¹ ^ 4 := by positivity
    exact (htr_prod _ _ hM).trans <|
      (mul_le_mul_of_nonneg_left (by linarith) hNpos.le).trans hB_ge
  have hddV_bdd : ∀ a b c g,
      |deriv (fun t ↦ deriv (fun s ↦ V a (Function.update (Function.update g c t) b s))
        (Function.update g c t b)) (g c)| ≤ B := fun a b c g ↦ by
    rw [(hddV_deriv a b c g).deriv]
    have hG := hG_le g; have hG2 := cr_norm_sq hG
    have hEb := l2OpNorm_goeBasis_le_two b; have hEc := l2OpNorm_goeBasis_le_two c
    have hyi2 : 0 ≤ y⁻¹ ^ 2 := by positivity
    have ht1 : ‖G g * goeBasis c * G g * goeBasis b * G g ^ 2‖ ≤ 4 * y⁻¹ ^ 4 :=
      (cr_norm_mul5 hyi zero_le_two hyi zero_le_two hG hEc hG hEb hG2).trans_eq (by ring)
    have ht2 : ‖G g * goeBasis b * G g * goeBasis c * G g ^ 2‖ ≤ 4 * y⁻¹ ^ 4 :=
      (cr_norm_mul5 hyi zero_le_two hyi zero_le_two hG hEb hG hEc hG2).trans_eq (by ring)
    have ht3 : ‖G g * goeBasis b * G g ^ 2 * goeBasis c * G g‖ ≤ 4 * y⁻¹ ^ 4 :=
      (cr_norm_mul5 hyi zero_le_two hyi2 zero_le_two hG hEb hG2 hEc hG).trans_eq (by ring)
    have ht4 : ‖G g * goeBasis c * G g ^ 2 * goeBasis b * G g‖ ≤ 4 * y⁻¹ ^ 4 :=
      (cr_norm_mul5 hyi zero_le_two hyi2 zero_le_two hG hEc hG2 hEb hG).trans_eq (by ring)
    have ht5 : ‖G g ^ 2 * goeBasis c * G g * goeBasis b * G g‖ ≤ 4 * y⁻¹ ^ 4 :=
      (cr_norm_mul5 hyi2 zero_le_two hyi zero_le_two hG2 hEc hG hEb hG).trans_eq (by ring)
    have ht6 : ‖G g ^ 2 * goeBasis b * G g * goeBasis c * G g‖ ≤ 4 * y⁻¹ ^ 4 :=
      (cr_norm_mul5 hyi2 zero_le_two hyi zero_le_two hG2 hEb hG hEc hG).trans_eq (by ring)
    have hsum6 : ‖(G g * goeBasis c * G g * goeBasis b * G g ^ 2 +
        G g * goeBasis b * G g * goeBasis c * G g ^ 2 +
        G g * goeBasis b * G g ^ 2 * goeBasis c * G g +
        G g * goeBasis c * G g ^ 2 * goeBasis b * G g +
        G g ^ 2 * goeBasis c * G g * goeBasis b * G g +
        G g ^ 2 * goeBasis b * G g * goeBasis c * G g) * goeBasis a‖ ≤ 48 * y⁻¹ ^ 4 :=
      (cr_norm_mul2 (by positivity)
        ((norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
          ((norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <| add_le_add
            ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3) ht4) ht5) ht6)
        (l2OpNorm_goeBasis_le_two a)).trans_eq (by ring)
    have hpos : 0 ≤ y⁻¹ + 2 * y⁻¹ ^ 2 + 8 * y⁻¹ ^ 3 := by positivity
    exact (htr_prod _ _ hsum6).trans <|
      (mul_le_mul_of_nonneg_left (by linarith) hNpos.le).trans hB_ge
  have hcr := gaussian_divergence_variance_lower_bound hf_diff hV_diff hdV_diff hsymm
    hf_bdd hdf_bdd hV_bdd hdV_bdd hddV_bdd
  rw [← gaussianMatrixMeasure_def] at hcr
  have hVsq_pt : ∀ g, ∑ p : Fin N × Fin N, V p g ^ 2 =
      2 * (N : ℝ) ^ 3 * ρ ^ 4 * ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2 := fun g ↦ by
    dsimp only [V]; rw [sum_im_trace_goeBasis_sq_resolvent_sq hypos g]
    have hresc : ∀ j : Fin N,
        (2 * y * (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) /
          ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) ^ 2 + y ^ 2) ^ 2) ^ 2 =
        ((N : ℝ) * ρ) ^ 4 * goeSlopeKernel η (ev g j) ^ 2 := fun j ↦ by
      rw [goeSlopeKernel_rescaled (NeZero.pos N) hρ]; ring
    simp_rw [hresc, ← Finset.mul_sum]; field_simp [hN0]
  have hscore_pt : ∀ g, ∑ p : Fin N × Fin N,
      deriv (fun s ↦ f (Function.update g p s)) (g p) * V p g =
      -(2 * (N : ℝ) ^ 2 * ρ ^ 4) * ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2 := fun g ↦ by
    have h1 : ∑ p : Fin N × Fin N, deriv (fun s ↦ f (Function.update g p s)) (g p) * V p g =
        -(N : ℝ)⁻¹ * ∑ p : Fin N × Fin N, V p g ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [(hdf_deriv p g).deriv]; ring
    rw [h1, hVsq_pt g]; field_simp [hN0]
  have hhess_pt : ∀ g, ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
      deriv (fun s ↦ V p (Function.update g q s)) (g q) *
        deriv (fun s ↦ V q (Function.update g p s)) (g p) =
      4 * (N : ℝ) ^ 4 * ρ ^ 6 * ∑ j : Fin N, goeHessKernel η (ev g j) (ev g j) ^ 2 +
        2 * (N : ℝ) ^ 4 * ρ ^ 6 * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          goeHessKernel η (ev g j) (ev g k) ^ 2 := fun g ↦ by
    have hsym : ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
        deriv (fun s ↦ V p (Function.update g q s)) (g q) *
          deriv (fun s ↦ V q (Function.update g p s)) (g p) =
        ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
          ((-((G g * goeBasis q * G g ^ 2 + G g ^ 2 * goeBasis q * G g) *
            goeBasis p).trace).im) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [← hdV_symm p q g, hdV_eq, ← sq]
    rw [hsym, sum_hessian_goe_resolvent_sq hypos g]
    have hresc : ∀ j k : Fin N,
        (-((((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) : ℂ) - Complex.I * y)⁻¹ *
          (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (k.cast (Fintype.card_fin N).symm) : ℂ) - Complex.I * y)⁻¹ ^ 2) -
        (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) : ℂ) - Complex.I * y)⁻¹ ^ 2 *
          (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (k.cast (Fintype.card_fin N).symm) : ℂ) - Complex.I * y)⁻¹).im ^ 2 =
        ((N : ℝ) * ρ) ^ 6 * goeHessKernel η (ev g j) (ev g k) ^ 2 := fun j k ↦ by
      rw [goeHessKernel_rescaled (NeZero.pos N) hρ]; ring
    simp_rw [hresc, ← Finset.mul_sum]; field_simp [hN0]
  have hS_int : Integrable (fun g ↦ ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2) μ := by
    have hbdd : Integrable (fun g ↦ ∑ p : Fin N × Fin N, V p g ^ 2) μ :=
      Integrable.of_bound
        (continuous_finsetSum _ fun p _ ↦ (hV_diff p).continuous.pow 2).aestronglyMeasurable
        ((Fintype.card (Fin N × Fin N) : ℝ) * B ^ 2) (.of_forall fun g ↦ by
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          calc ∑ p : Fin N × Fin N, V p g ^ 2
              ≤ ∑ _p : Fin N × Fin N, B ^ 2 := Finset.sum_le_sum fun p _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_bdd p g) 2
            _ = (Fintype.card (Fin N × Fin N) : ℝ) * B ^ 2 := by simp)
    have hc : 0 < 2 * (N : ℝ) ^ 3 * ρ ^ 4 := by positivity
    exact (hbdd.const_mul (2 * (N : ℝ) ^ 3 * ρ ^ 4)⁻¹).congr (.of_forall fun g ↦ by
      dsimp only; rw [hVsq_pt g, inv_mul_cancel_left₀ hc.ne'])
  have hKdiag_int :
      Integrable (fun g ↦ ∑ j : Fin N, goeHessKernel η (ev g j) (ev g j) ^ 2) μ := by
    have hcont_ev : Continuous (fun g ↦ (⟨gaussianEnsemble 1 N g,
        isHermitian_gaussianEnsemble 1 N g⟩ :
          {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
      Continuous.subtype_mk (by
        rw [show (gaussianEnsemble 1 N : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ) =
          fun g ↦ ∑ p : Fin N × Fin N, (g p : ℂ) • goeBasis p from
            funext goe_eq_sum_goeBasis]
        exact continuous_finsetSum _ fun p _ ↦
          (Complex.continuous_ofReal.comp (continuous_apply p)).smul continuous_const) _
    have hcont_K : Continuous (fun x : ℝ × ℝ ↦ goeHessKernel η x.1 x.2) := by
      have hinv : Continuous (fun t : ℝ ↦ ((t : ℂ) - Complex.I * η)⁻¹) :=
        (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h ↦ by
          have := congrArg Complex.im h; simp [hη.ne'] at this
      simp_rw [goeHessKernel_def]
      exact Complex.continuous_im.comp <|
        (((hinv.comp continuous_fst).mul ((hinv.comp continuous_snd).pow 2)).neg).sub
          (((hinv.comp continuous_fst).pow 2).mul (hinv.comp continuous_snd))
    have hcont_eig : ∀ j : Fin N, Continuous (fun g ↦ ev g j) := fun j ↦
      continuous_const.mul ((continuous_apply _).comp
        (Matrix.continuous_eigenvalues₀.comp hcont_ev))
    have hK_le : ∀ x w : ℝ, |goeHessKernel η x w| ≤ 2 / η ^ 3 := fun x w ↦ by
      rw [goeHessKernel_def]; refine (Complex.abs_im_le_norm _).trans ?_
      have hn : ∀ t : ℝ, ‖((t : ℂ) - Complex.I * η)⁻¹‖ ≤ η⁻¹ := fun t ↦ by
        have hsq : ‖((t : ℂ) - Complex.I * η)⁻¹‖ ^ 2 ≤ (η⁻¹) ^ 2 := by
          rw [cr_norm_inv_sub_I_mul_sq, inv_pow, one_div]
          exact inv_anti₀ (sq_pos_of_pos hη) (by nlinarith [sq_nonneg t])
        nlinarith [norm_nonneg ((t : ℂ) - Complex.I * η)⁻¹, inv_nonneg.mpr hη.le]
      rw [sub_eq_add_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 := mul_le_mul (hn x) (pow_le_pow_left₀ (norm_nonneg _) (hn w) 2)
        (by positivity) (by positivity)
      have h2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hn x) 2) (hn w)
        (by positivity) (by positivity)
      have hsum_eq : η⁻¹ * η⁻¹ ^ 2 + η⁻¹ ^ 2 * η⁻¹ = 2 / η ^ 3 := by
        field_simp [hη.ne']; ring
      linarith
    exact Integrable.of_bound
      (continuous_finsetSum _ fun j _ ↦
        (hcont_K.comp ((hcont_eig j).prodMk (hcont_eig j))).pow 2).aestronglyMeasurable
      ((N : ℝ) * (2 / η ^ 3) ^ 2) (.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ j : Fin N, goeHessKernel η (ev g j) (ev g j) ^ 2
            ≤ ∑ _j : Fin N, (2 / η ^ 3) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK_le _ _) 2
          _ = (N : ℝ) * (2 / η ^ 3) ^ 2 := by simp)
  have hKoff_int : Integrable (fun g ↦ ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
      goeHessKernel η (ev g j) (ev g k) ^ 2) μ := by
    have htot : Integrable (fun g ↦ ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
        deriv (fun s ↦ V p (Function.update g q s)) (g q) *
          deriv (fun s ↦ V q (Function.update g p s)) (g p)) μ :=
      Integrable.of_bound
        (continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun q _ ↦
          (hdV_diff p q).continuous.mul (hdV_diff q p).continuous).aestronglyMeasurable
        ((Fintype.card (Fin N × Fin N) : ℝ) * ((Fintype.card (Fin N × Fin N) : ℝ) * B ^ 2))
        (.of_forall fun g ↦ by
          rw [Real.norm_eq_abs]
          calc |∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
                deriv (fun s ↦ V p (Function.update g q s)) (g q) *
                  deriv (fun s ↦ V q (Function.update g p s)) (g p)|
              ≤ ∑ p : Fin N × Fin N, |∑ q : Fin N × Fin N,
                deriv (fun s ↦ V p (Function.update g q s)) (g q) *
                  deriv (fun s ↦ V q (Function.update g p s)) (g p)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p : Fin N × Fin N, ((Fintype.card (Fin N × Fin N) : ℝ) * B ^ 2) :=
                Finset.sum_le_sum fun p _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| by
                  calc ∑ q : Fin N × Fin N,
                        |deriv (fun s ↦ V p (Function.update g q s)) (g q) *
                          deriv (fun s ↦ V q (Function.update g p s)) (g p)|
                      ≤ ∑ _q : Fin N × Fin N, B ^ 2 := Finset.sum_le_sum fun q _ ↦ by
                        rw [abs_mul, sq]
                        exact mul_le_mul (hdV_bdd p q g) (hdV_bdd q p g) (abs_nonneg _) hB_pos.le
                    _ = (Fintype.card (Fin N × Fin N) : ℝ) * B ^ 2 := by simp
            _ = _ := by simp)
    have hc : 0 < 2 * (N : ℝ) ^ 4 * ρ ^ 6 := by positivity
    have hsub := (htot.congr (.of_forall hhess_pt)).sub
      (hKdiag_int.const_mul (4 * (N : ℝ) ^ 4 * ρ ^ 6))
    exact (hsub.const_mul (2 * (N : ℝ) ^ 4 * ρ ^ 6)⁻¹).congr (.of_forall fun g ↦ by
      dsimp only [Pi.sub_apply]; rw [add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne'])
  simp_rw [hscore_pt, hVsq_pt, hhess_pt] at hcr
  set IS : ℝ := ∫ g, ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2 ∂μ
  set ID : ℝ := ∫ g, ∑ j : Fin N, goeHessKernel η (ev g j) (ev g j) ^ 2 ∂μ
  set IO : ℝ := ∫ g, ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
    goeHessKernel η (ev g j) (ev g k) ^ 2 ∂μ
  have hcr_rhs :
      ∫ g, (2 * (N : ℝ) ^ 3 * ρ ^ 4 * ∑ j : Fin N, goeSlopeKernel η (ev g j) ^ 2 +
        (4 * (N : ℝ) ^ 4 * ρ ^ 6 * ∑ j : Fin N, goeHessKernel η (ev g j) (ev g j) ^ 2 +
          2 * (N : ℝ) ^ 4 * ρ ^ 6 * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
            goeHessKernel η (ev g j) (ev g k) ^ 2)) ∂μ =
      2 * (N : ℝ) ^ 3 * ρ ^ 4 * IS +
        (4 * (N : ℝ) ^ 4 * ρ ^ 6 * ID + 2 * (N : ℝ) ^ 4 * ρ ^ 6 * IO) := by
    rw [integral_add (hS_int.const_mul _)
        ((hKdiag_int.const_mul _).fun_add (hKoff_int.const_mul _)),
      integral_add (hKdiag_int.const_mul _) (hKoff_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [integral_const_mul, hcr_rhs] at hcr
  have hscale : 0 < 4 * (N : ℝ) ^ 4 * ρ ^ 6 := by positivity
  rw [show (-(2 * (N : ℝ) ^ 2 * ρ ^ 4) * IS) ^ 2 =
        (4 * (N : ℝ) ^ 4 * ρ ^ 6) * (ρ ^ 2 * IS ^ 2) by ring,
      show 2 * (N : ℝ) ^ 3 * ρ ^ 4 * IS +
        (4 * (N : ℝ) ^ 4 * ρ ^ 6 * ID + 2 * (N : ℝ) ^ 4 * ρ ^ 6 * IO) =
        (4 * (N : ℝ) ^ 4 * ρ ^ 6) *
          ((2 * (N : ℝ) * ρ ^ 2)⁻¹ * IS + ID + (1 / 2 : ℝ) * IO) by
        field_simp [hN0, hρ.ne']; ring,
      mul_left_comm (variance f μ)] at hcr
  exact le_of_mul_le_mul_left hcr hscale

end ProbabilityTheory

end
end
