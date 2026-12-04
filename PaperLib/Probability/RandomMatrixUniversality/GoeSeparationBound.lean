module

public import PaperLib.Probability.RandomMatrixUniversality.GoeBulkSeparation

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# GOE Resolvent Second-Moment Bound and Spectral Trace Contractions

Under standard Lean axioms, finite-`N` bounds and spectral trace contractions for the Gaussian
Orthogonal Ensemble
(`gaussianEnsemble 1 N` under `gaussianMatrixMeasure N`), used by
`GoeSeparationRefute` to prove the GOE spectral Cramér--Rao lower bound and refute vague
`β = 2` sine-kernel bulk universality for GOE:

1. **GOE Schwinger--Dyson second-moment bound** (`goe_im_resolvent_sq_integral_le`):
   Gaussian Stein integration by parts on `tr(H G(i y)) * conj(m_N(i y))` yields
   `𝔼[(Im m_N(i y))²] ≤ 12` uniformly for all `N ≥ 1` and `y ≥ 3 / N`.
2. **GOE spectral trace contractions** (`sum_im_trace_goeBasis_sq_resolvent_sq`,
   `sum_hessian_goe_resolvent_sq`): exact spectral evaluations of the squared score and squared
   Hessian norms of the GOE resolvent `G(i y) = (H - i y I)⁻¹` along `goeBasis`.

## Main declarations

* `ProbabilityTheory.goe_im_resolvent_sq_integral_le`
* `ProbabilityTheory.goe_eq_sum_goeBasis`
* `ProbabilityTheory.l2OpNorm_goeBasis_le_two`
* `ProbabilityTheory.sum_im_trace_goeBasis_sq_resolvent_sq`
* `ProbabilityTheory.sum_hessian_goe_resolvent_sq`

## Source correspondence

Companion limit module to `PaperLib.Probability.RandomMatrixUniversality.GoeBulkSeparation`.

-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Shared GOE resolvent calculus helpers -/

section SharedHelpers

/-- The GOE matrix expands linearly in the coordinate basis `goeBasis`. -/
theorem goe_eq_sum_goeBasis {N : ℕ} (g : Fin N × Fin N → ℝ) :
    gaussianEnsemble 1 N g = ∑ p : Fin N × Fin N, (g p : ℂ) • goeBasis p := by
  ext i j
  rw [Matrix.sum_apply]
  have h1 : ∀ p : Fin N × Fin N, ((g p : ℂ) • goeBasis p) i j =
      if p = (i, j) ∧ i = j then (g (i, i) : ℂ) * (Real.sqrt 2 / Real.sqrt (N : ℝ) : ℝ)
      else if p = (i, j) ∧ i < j then (g (i, j) : ℂ) * ((Real.sqrt (N : ℝ))⁻¹ : ℝ)
      else if p = (j, i) ∧ j < i then (g (j, i) : ℂ) * ((Real.sqrt (N : ℝ))⁻¹ : ℝ)
      else 0 := fun ⟨a, b⟩ ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, goeBasis_def]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Prod.mk.injEq]
      by_cases hia : a = i ∧ a = j
      · rcases hia with ⟨rfl, rfl⟩; simp
      · by_cases hij : i = j
        · subst hij; simp [show a ≠ i from fun h ↦ hia ⟨h, h⟩]
        · have h3' : ¬((a = j ∧ a = i) ∧ j < i) := fun h ↦ hia ⟨h.1.2, h.1.1⟩
          simp [hia, h3', hij]
    · by_cases hlt : a < b
      · simp only [hab, ↓reduceIte, hlt, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
          Matrix.single_apply, Prod.mk.injEq]
        by_cases h1' : a = i ∧ b = j
        · rcases h1' with ⟨rfl, rfl⟩; simp [hlt, hlt.ne]
        · by_cases h2' : b = i ∧ a = j
          · rcases h2' with ⟨rfl, rfl⟩; simp [hlt, hlt.ne', hlt.not_gt]
          · have h2a : ¬(a = j ∧ b = i) := fun h ↦ h2' ⟨h.2, h.1⟩
            simp [h1', h2', h2a]
      · simp only [hab, ↓reduceIte, hlt, Matrix.zero_apply, mul_zero, Prod.mk.injEq]
        split_ifs with c1 c2 c3
        · exact absurd (c1.1.1.trans (c1.2.trans c1.1.2.symm)) hab
        · exact absurd (c2.1.1.symm ▸ c2.1.2.symm ▸ c2.2) hlt
        · exact absurd (c3.1.2.symm ▸ c3.1.1.symm ▸ c3.2) hlt
        · rfl
  simp_rw [h1]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Finset.sum_eq_single (i, j) (fun p _ hp ↦ by
        simp [show ¬(p = (i, j) ∧ i = j) from fun h ↦ hij.ne h.2,
          show ¬(p = (i, j) ∧ i < j) from fun h ↦ hp h.1,
          show ¬(p = (j, i) ∧ j < i) from fun h ↦ hij.not_gt h.2])
      (fun h ↦ absurd (Finset.mem_univ _) h), gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij]
    simp [hij, hij.ne]; ring
  · rw [Finset.sum_eq_single (i, i) (fun p _ hp ↦ by simp [hp])
      (fun h ↦ absurd (Finset.mem_univ _) h), gaussianEnsemble_apply_self_of_eq_one g rfl]
    simp; ring
  · rw [Finset.sum_eq_single (j, i) (fun p _ hp ↦ by
        simp [show ¬(p = (i, j) ∧ i = j) from fun h ↦ hji.ne' h.2,
          show ¬(p = (i, j) ∧ i < j) from fun h ↦ hji.not_gt h.2,
          show ¬(p = (j, i) ∧ j < i) from fun h ↦ hp h.1])
      (fun h ↦ absurd (Finset.mem_univ _) h), gaussianEnsemble_apply_of_gt_of_eq_one g rfl hji]
    simp [hji, hji.ne', hji.not_gt]; ring

private def traceMulCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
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

private lemma l2OpNorm_resolvent_goe_le {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) :
    ‖(gaussianEnsemble 1 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹‖ ≤
      |z.im|⁻¹ := by
  simpa using (isHermitian_gaussianEnsemble 1 N g).l2_opNorm_inv_sub_smul_one_le (z := z) hz

private lemma resolvent_star_eq_conj {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (z : ℂ) :
    star (H - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ = (H - star z • 1)⁻¹ := by
  simpa [Matrix.star_eq_conjTranspose, RCLike.star_def] using
    hH.conjTranspose_inv_sub_smul_one z

private lemma norm_trace_le_card_mul_l2OpNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A.trace‖ ≤ (N : ℝ) * ‖A‖ := by
  simpa [Fintype.card_fin] using Matrix.norm_trace_le_card_mul_l2_opNorm A

private lemma im_inv_sub_I_mul {x y : ℝ} :
    (((x : ℂ) - Complex.I * y)⁻¹).im = y / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_inv_sub_I_mul_sq {x y : ℝ} :
    ‖((x : ℂ) - Complex.I * y)⁻¹‖ ^ 2 = 1 / (x ^ 2 + y ^ 2) := by
  rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, one_div]; ring

/-- Every GOE coordinate basis matrix has `ℓ²`-operator norm at most `2`. -/
theorem l2OpNorm_goeBasis_le_two {N : ℕ} (p : Fin N × Fin N) : ‖goeBasis p‖ ≤ 2 := by
  have hsingle : ∀ a b : Fin N,
      ‖(Matrix.single a b (1 : ℂ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := fun a b ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hterm : ∀ i : Fin N,
        ‖(Matrix.toEuclideanLin (Matrix.single a b (1 : ℂ)) v).ofLp i‖ ^ 2 =
          if i = a then ‖v.ofLp b‖ ^ 2 else 0 := fun i ↦ by
      have hv : (Matrix.toEuclideanLin (Matrix.single a b (1 : ℂ)) v).ofLp i =
          if i = a then v.ofLp b else 0 := by
        change (Matrix.single a b (1 : ℂ)).mulVec v.ofLp i = _
        simp only [Matrix.mulVec, dotProduct, Matrix.single_apply]
        by_cases hia : i = a
        · subst hia
          rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [Ne.symm hjb])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
        · simp [Ne.symm hia, hia]
      rw [hv]; split_ifs <;> simp
    have hsum_eq :
        ∑ i : Fin N, (if i = a then ‖v.ofLp b‖ ^ 2 else 0) = ‖v.ofLp b‖ ^ 2 := by
      rw [Finset.sum_ite_eq' Finset.univ a]; simp
    calc ∑ i : Fin N, ‖(Matrix.toEuclideanLin (Matrix.single a b (1 : ℂ)) v).ofLp i‖ ^ 2
        = ∑ i : Fin N, (if i = a then ‖v.ofLp b‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ‖v.ofLp b‖ ^ 2 := hsum_eq
      _ ≤ ∑ i : Fin N, ‖v.ofLp i‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin N ↦ ‖v.ofLp i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
  rw [goeBasis_def]
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Fin.pos p.1 : 1 ≤ N)
  split_ifs with h1 h2
  · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hrat : Real.sqrt 2 / Real.sqrt (N : ℝ) ≤ 2 :=
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one
        (Real.one_le_sqrt.mpr hNpos)).trans (by rw [div_one, Real.sqrt_le_iff]; norm_num)
    exact (mul_le_mul hrat (hsingle p.1 p.1) (norm_nonneg _) zero_le_two).trans_eq (mul_one 2)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hs : (Real.sqrt (N : ℝ))⁻¹ ≤ 1 :=
      (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith))).mpr (Real.one_le_sqrt.mpr hNpos)
    have hadd : ‖(Matrix.single p.1 p.2 (1 : ℂ) : Matrix (Fin N) (Fin N) ℂ) +
        Matrix.single p.2 p.1 1‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith [hsingle p.1 p.2, hsingle p.2 p.1])
    exact (mul_le_mul hs hadd (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)
  · rw [norm_zero]; exact zero_le_two

private lemma trace_goe_mul_resolvent {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) :
    (gaussianEnsemble 1 N g * (gaussianEnsemble 1 N g - z • 1)⁻¹).trace =
      (N : ℂ) + z * ((gaussianEnsemble 1 N g - z • 1)⁻¹).trace := by
  set H := gaussianEnsemble 1 N g; set G := (H - z • 1)⁻¹
  obtain ⟨u, hu⟩ := (isHermitian_gaussianEnsemble 1 N g).isUnit_sub_smul_one_of_im_ne_zero hz
  have hHG : (H - z • 1) * G = 1 := by
    rw [show G = (H - z • 1)⁻¹ from rfl, Matrix.nonsing_inv_eq_ringInverse, ← hu,
      Ring.inverse_unit, Units.mul_inv]
  have hdec : H * G = 1 + z • G := by
    calc H * G = ((H - z • 1) + z • 1) * G := by rw [sub_add_cancel]
      _ = (H - z • 1) * G + (z • (1 : Matrix (Fin N) (Fin N) ℂ)) * G := Matrix.add_mul _ _ _
      _ = 1 + z • G := by rw [hHG, Matrix.smul_mul, Matrix.one_mul]
  rw [hdec, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]

private lemma norm_trace_resolvent_goe_pow_le {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ‖((gaussianEnsemble 1 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ ^ k).trace‖ ≤
      (N : ℝ) * |z.im|⁻¹ ^ k :=
  (norm_trace_le_card_mul_l2OpNorm _).trans <| by
    gcongr; exact (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _)
      (l2OpNorm_resolvent_goe_le hz g) k)

private lemma differentiable_trace_of_diff {N : ℕ}
    {f : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun g ↦ (f g).trace) := by
  have heq : (fun g ↦ (f g).trace) = ⇑(traceMulCLM (1 : Matrix (Fin N) (Fin N) ℂ)) ∘ f :=
    funext fun g ↦ by change (f g).trace = (1 * f g).trace; rw [Matrix.one_mul]
  rw [heq]; exact (traceMulCLM 1).differentiable.comp hf

private lemma hasDerivAt_trace_of_hasDerivAt {N : ℕ} {f : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {f' : Matrix (Fin N) (Fin N) ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun t ↦ (f t).trace) f'.trace s := by
  have heq : (fun t ↦ (f t).trace) = fun t ↦ traceMulCLM 1 (f t) :=
    funext fun t ↦ by change (f t).trace = (1 * f t).trace; rw [Matrix.one_mul]
  rw [heq]
  refine ((traceMulCLM 1).hasFDerivAt.comp_hasDerivAt s hf).congr_deriv ?_
  change (1 * f').trace = f'.trace; rw [Matrix.one_mul]

private lemma goeBasis_conjTranspose {N : ℕ} (p : Fin N × Fin N) :
    (goeBasis p)ᴴ = goeBasis p := by
  ext i j
  rw [Matrix.conjTranspose_apply, goeBasis_def]
  rcases p with ⟨a, b⟩
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, star_mul',
      RCLike.star_def, Complex.conj_ofReal]
    by_cases h1 : a = j ∧ a = i
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬(a = i ∧ a = j) := fun h ↦ h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · by_cases hlt : a < b
    · simp only [hab, ↓reduceIte, hlt, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.single_apply, star_mul', star_add, RCLike.star_def]
      by_cases h1 : a = j ∧ b = i
      · rcases h1 with ⟨rfl, rfl⟩; simp [hlt.ne, hlt.ne']
      · by_cases h2 : b = j ∧ a = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [hlt.ne, hlt.ne']
        · have h1' : ¬(a = i ∧ b = j) := fun h ↦ h2 ⟨h.2, h.1⟩
          have h2' : ¬(b = i ∧ a = j) := fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h2, h1', h2']
    · simp [hab, hlt]

private lemma conj_trace_mul_goeBasis {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N × Fin N) : star ((A * goeBasis p).trace) = (Aᴴ * goeBasis p).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, goeBasis_conjTranspose,
    Matrix.trace_mul_comm]

private lemma norm_mul2_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ha)

private lemma norm_mul4_le {N : ℕ} {A B C D : Matrix (Fin N) (Fin N) ℂ} {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b)
    (hC : ‖C‖ ≤ c) (hD : ‖D‖ ≤ d) : ‖A * B * C * D‖ ≤ a * b * c * d :=
  norm_mul2_le (mul_nonneg (mul_nonneg ha hb) hc)
    (norm_mul2_le (mul_nonneg ha hb) (norm_mul2_le ha hA hB) hC) hD

private lemma norm_sq_mat_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ}
    (hA : ‖A‖ ≤ c) : ‖A ^ 2‖ ≤ c ^ 2 :=
  (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hA 2)

end SharedHelpers

/-! ### Section 1: GOE Schwinger--Dyson uniform second-moment bound -/

section SchwingerDysonBound

/-- **Uniform GOE resolvent second-moment bound.** For every `N ≥ 1` and every `y ≥ 3 / N`, the
GOE Stieltjes transform `m_N(i y) = N⁻¹ tr((H - i y I)⁻¹)` satisfies
`𝔼[(Im m_N(i y))²] ≤ 12`. -/
theorem goe_im_resolvent_sq_integral_le {N : ℕ} [NeZero N] {y : ℝ}
    (hy : 3 / (N : ℝ) ≤ y) :
    ∫ g, (((N : ℝ)⁻¹ * ((gaussianEnsemble 1 N g - (Complex.I * y) • 1)⁻¹.trace).im)) ^ 2
        ∂gaussianMatrixMeasure N ≤ 12 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
  set z : ℂ := Complex.I * y
  have hzim : z.im = y := by simp [z]
  have hz : z.im ≠ 0 := hzim ▸ hypos.ne'
  have hzs : (star z).im ≠ 0 := by simp [z, hypos.ne']
  set G : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ :=
    fun g ↦ (gaussianEnsemble 1 N g - z • 1)⁻¹
  set m : (Fin N × Fin N → ℝ) → ℂ := fun g ↦ (N : ℂ)⁻¹ * (G g).trace
  have hG_le : ∀ g, ‖G g‖ ≤ y⁻¹ := fun g ↦ by
    simpa [hzim, abs_of_pos hypos] using l2OpNorm_resolvent_goe_le hz g
  have hGs_le : ∀ g, ‖star (G g)‖ ≤ y⁻¹ := fun g ↦ by
    rw [resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z]
    simpa [z, abs_of_pos hypos] using l2OpNorm_resolvent_goe_le hzs g
  have hm_bdd : ∀ g, ‖m g‖ ≤ y⁻¹ := fun g ↦ by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 := norm_trace_resolvent_goe_pow_le hz g 1 le_rfl
    rw [pow_one, hzim, abs_of_pos hypos] at h1
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)).trans_eq
      (by field_simp [hNpos.ne'])
  have hG_diff : Differentiable ℝ G := fun g ↦
    (hasFDerivAt_resolvent_goe_entry hz g).differentiableAt
  have hGs_diff : Differentiable ℝ (fun g ↦ star (G g)) := by
    have heq : (fun g ↦ star (G g)) = fun g ↦ (gaussianEnsemble 1 N g - star z • 1)⁻¹ :=
      funext fun g ↦ resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z
    rw [heq]; exact fun g ↦ (hasFDerivAt_resolvent_goe_entry hzs g).differentiableAt
  have hm_diff : Differentiable ℝ m :=
    (differentiable_trace_of_diff hG_diff).const_mul (N : ℂ)⁻¹
  have hms_eq : ∀ g, star (m g) = (N : ℂ)⁻¹ * (star (G g)).trace := fun g ↦ by
    simp only [m, star_mul', star_inv₀, star_natCast, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, RCLike.star_def]
  have hms_diff : Differentiable ℝ (fun g ↦ star (m g)) := by
    simp_rw [hms_eq]; exact (differentiable_trace_of_diff hGs_diff).const_mul (N : ℂ)⁻¹
  let F : Fin N × Fin N → (Fin N × Fin N → ℝ) → ℂ :=
    fun p g ↦ (goeBasis p * G g).trace * star (m g)
  have hF_deriv : ∀ p g, HasDerivAt (fun s ↦ F p (Function.update g p s))
      (-((goeBasis p * G g * goeBasis p * G g).trace * star (m g)) -
        (N : ℂ)⁻¹ * ((goeBasis p * G g).trace * (goeBasis p * (star (G g)) ^ 2).trace))
      (g p) := fun p g ↦ by
    have hd1 : HasDerivAt (fun s ↦ (goeBasis p * G (Function.update g p s)).trace)
        (-(goeBasis p * G g * goeBasis p * G g).trace) (g p) := by
      refine ((traceMulCLM (goeBasis p)).hasFDerivAt.comp_hasDerivAt (g p)
        (hasDerivAt_resolvent_goe_update hz g p)).congr_deriv ?_
      change (goeBasis p * (-G g * goeBasis p * G g)).trace = _
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
      simp only [Matrix.mul_assoc]
    have hd2 : HasDerivAt (fun s ↦ star (m (Function.update g p s)))
        (-(N : ℂ)⁻¹ * (goeBasis p * (star (G g)) ^ 2).trace) (g p) := by
      have hdGs : HasDerivAt (fun s ↦ star (G (Function.update g p s)))
          (-star (G g) * goeBasis p * star (G g)) (g p) := by
        have heq : (fun s ↦ star (G (Function.update g p s))) =
            fun s ↦ (gaussianEnsemble 1 N (Function.update g p s) - star z • 1)⁻¹ :=
          funext fun s ↦ resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N _) z
        rw [heq]
        refine (hasDerivAt_resolvent_goe_update hzs g p).congr_deriv ?_
        rw [(resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z).symm]
      simp_rw [hms_eq]
      refine ((hasDerivAt_trace_of_hasDerivAt hdGs).const_mul (N : ℂ)⁻¹).congr_deriv ?_
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, mul_neg, neg_mul]
      congr 2; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (star (G g) * star (G g)), ← sq]
    refine (hd1.mul hd2).congr_deriv ?_; simp only [Function.update_eq_self]; ring
  have hF_diff : ∀ p, Differentiable ℝ (F p) := fun p ↦
    ((traceMulCLM (goeBasis p)).differentiable.comp hG_diff).mul hms_diff
  have htr_EG : ∀ p g, ‖(goeBasis p * G g).trace‖ ≤ (N : ℝ) * (2 * y⁻¹) := fun p g ↦
    (norm_trace_le_card_mul_l2OpNorm _).trans <| by
      gcongr; exact norm_mul2_le zero_le_two (l2OpNorm_goeBasis_le_two p) (hG_le g)
  have hL_int : ∀ p, Integrable (fun g ↦ (g p : ℂ) * F p g)
      (gaussianMatrixMeasure N) := fun p ↦ by
    rw [gaussianMatrixMeasure_def]
    have hnorm_g : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|)
        (Measure.pi fun _ : Fin N × Fin N ↦ gaussianReal 0 1) :=
      ((((measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p).hasLaw).memLp
        (memLp_id_gaussianReal 1)).integrable le_rfl).norm
    exact (hnorm_g.mul_const ((N : ℝ) * (2 * y⁻¹) * y⁻¹)).mono'
      ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p)).aestronglyMeasurable.mul
        (hF_diff p).continuous.aestronglyMeasurable)
      (.of_forall fun g ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [norm_mul, norm_star]
        exact mul_le_mul (htr_EG p g) (hm_bdd g) (norm_nonneg _) (by positivity))
  have hR_int : ∀ p, Integrable (fun g ↦ deriv (fun s ↦ F p (Function.update g p s)) (g p))
      (gaussianMatrixMeasure N) := fun p ↦ by
    have hcont : Continuous (fun g ↦ deriv (fun s ↦ F p (Function.update g p s)) (g p)) := by
      simp_rw [fun g ↦ (hF_deriv p g).deriv]
      have hd1 := (((differentiable_const (goeBasis p)).mul hG_diff).mul
        (differentiable_const (goeBasis p))).mul hG_diff
      have hd2 := (differentiable_const (goeBasis p)).mul hG_diff
      have hd3 := (differentiable_const (goeBasis p)).mul (hGs_diff.pow 2)
      exact (((differentiable_trace_of_diff hd1).continuous.mul hms_diff.continuous).neg).sub
        (continuous_const.mul ((differentiable_trace_of_diff hd2).continuous.mul
          (differentiable_trace_of_diff hd3).continuous))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((N : ℝ) * (4 * y⁻¹ ^ 2) * y⁻¹ +
        (N : ℝ)⁻¹ * ((N : ℝ) * (2 * y⁻¹) * ((N : ℝ) * (2 * y⁻¹ ^ 2))))
      (.of_forall fun g ↦ ?_)
    rw [(hF_deriv p g).deriv]
    have ht1 : ‖(goeBasis p * G g * goeBasis p * G g).trace‖ ≤ (N : ℝ) * (4 * y⁻¹ ^ 2) :=
      (norm_trace_le_card_mul_l2OpNorm _).trans <| by
        gcongr
        exact (norm_mul4_le zero_le_two (by positivity) zero_le_two (l2OpNorm_goeBasis_le_two p)
          (hG_le g) (l2OpNorm_goeBasis_le_two p) (hG_le g)).trans_eq (by ring)
    have ht3 : ‖(goeBasis p * (star (G g)) ^ 2).trace‖ ≤ (N : ℝ) * (2 * y⁻¹ ^ 2) :=
      (norm_trace_le_card_mul_l2OpNorm _).trans <| by
        gcongr
        exact norm_mul2_le zero_le_two (l2OpNorm_goeBasis_le_two p) (norm_sq_mat_le (hGs_le g))
    calc ‖-((goeBasis p * G g * goeBasis p * G g).trace * star (m g)) -
            (N : ℂ)⁻¹ * ((goeBasis p * G g).trace * (goeBasis p * (star (G g)) ^ 2).trace)‖
        ≤ ‖(goeBasis p * G g * goeBasis p * G g).trace‖ * ‖m g‖ +
            (N : ℝ)⁻¹ *
              (‖(goeBasis p * G g).trace‖ * ‖(goeBasis p * (star (G g)) ^ 2).trace‖) := by
          simpa [sub_eq_add_neg, norm_inv] using norm_add_le
            (-((goeBasis p * G g * goeBasis p * G g).trace * star (m g)))
            (-((N : ℂ)⁻¹ * ((goeBasis p * G g).trace * (goeBasis p * (star (G g)) ^ 2).trace)))
      _ ≤ _ := by
          refine add_le_add
            (mul_le_mul ht1 (hm_bdd g) (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (htr_EG p g) ht3 (norm_nonneg _) (by positivity)) (by positivity))
  have hms_norm : ∀ g, m g * star (m g) = ((‖m g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hlhs_pt : ∀ g, ∑ p : Fin N × Fin N, (g p : ℂ) * F p g =
      (N : ℂ) * star (m g) + z * (N : ℂ) * (m g * star (m g)) := fun g ↦ by
    have h1 : ∑ p : Fin N × Fin N, (g p : ℂ) * F p g =
        (gaussianEnsemble 1 N g * G g).trace * star (m g) := by
      rw [goe_eq_sum_goeBasis g, Finset.sum_mul, Matrix.trace_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
    rw [h1, trace_goe_mul_resolvent hz g]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [m]; field_simp [hN0]; ring
  have hrhs_pt : ∀ g,
      ∑ p : Fin N × Fin N, deriv (fun s ↦ F p (Function.update g p s)) (g p) =
        -((N : ℂ) * (m g * (m g * star (m g))) + (N : ℂ)⁻¹ * (G g ^ 2).trace * star (m g) +
          (2 : ℂ) * (N : ℂ)⁻¹ ^ 2 * (G g * (star (G g)) ^ 2).trace) := fun g ↦ by
    simp_rw [fun p ↦ (hF_deriv p g).deriv, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hGT : (G g)ᵀ = G g :=
      resolvent_transpose_of_realSymm (gaussianEnsemble_one_transpose g) z
    have hGsT : (star (G g))ᵀ = star (G g) := by
      rw [resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z]
      exact resolvent_transpose_of_realSymm (gaussianEnsemble_one_transpose g) (star z)
    have hsum1 : ∑ p : Fin N × Fin N, (goeBasis p * G g * goeBasis p * G g).trace =
        (N : ℂ)⁻¹ * ((G g ^ 2).trace + (G g).trace * (G g).trace) := by
      have h := sum_trace_mul_goeBasis_mul_goeBasis (G g) (G g); rw [hGT, ← sq] at h
      exact (Finset.sum_congr rfl fun p _ ↦ by
        rw [Matrix.trace_mul_comm (goeBasis p * G g * goeBasis p)]
        simp only [Matrix.mul_assoc]).trans h
    have hsum2 : ∑ p : Fin N × Fin N,
        (goeBasis p * G g).trace * (goeBasis p * (star (G g)) ^ 2).trace =
        ((2 / (N : ℝ) : ℝ) : ℂ) * (G g * (star (G g)) ^ 2).trace :=
      (Finset.sum_congr rfl fun p _ ↦ by
        rw [Matrix.trace_mul_comm (goeBasis p), Matrix.trace_mul_comm (goeBasis p)]).trans
        (sum_trace_goeBasis_mul_eq hGT (by rw [sq, Matrix.transpose_mul, hGsT]))
    rw [hsum1, hsum2]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [m, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_natCast]
    field_simp [hN0]; ring
  set LC : (Fin N × Fin N → ℝ) → ℂ :=
    fun g ↦ (N : ℂ) * star (m g) + z * (N : ℂ) * (m g * star (m g))
  set RC : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
    -((N : ℂ) * (m g * (m g * star (m g))) + (N : ℂ)⁻¹ * (G g ^ 2).trace * star (m g) +
      (2 : ℂ) * (N : ℂ)⁻¹ ^ 2 * (G g * (star (G g)) ^ 2).trace)
  have hsum_eq :
      ∫ g, LC g ∂gaussianMatrixMeasure N = ∫ g, RC g ∂gaussianMatrixMeasure N := by
    calc _ = ∫ g, ∑ p, (g p : ℂ) * F p g ∂gaussianMatrixMeasure N :=
          integral_congr_ae (.of_forall fun g ↦ (hlhs_pt g).symm)
      _ = ∑ p, ∫ g, (g p : ℂ) * F p g ∂gaussianMatrixMeasure N :=
          integral_finsetSum _ fun p _ ↦ hL_int p
      _ = ∑ p, ∫ g, deriv (fun s ↦ F p (Function.update g p s)) (g p)
            ∂gaussianMatrixMeasure N :=
          Finset.sum_congr rfl fun p _ ↦ by
            have h1 := hL_int p; have h2 := hR_int p; rw [gaussianMatrixMeasure_def] at h1 h2 ⊢
            exact integral_coord_mul_eq_integral_deriv_gaussianPi p (hF_diff p) h1 h2
      _ = ∫ g, ∑ p, deriv (fun s ↦ F p (Function.update g p s)) (g p)
            ∂gaussianMatrixMeasure N :=
          (integral_finsetSum _ fun p _ ↦ hR_int p).symm
      _ = _ := integral_congr_ae (.of_forall hrhs_pt)
  have hint_LC : Integrable LC (gaussianMatrixMeasure N) :=
    (integrable_finsetSum _ fun p _ ↦ hL_int p).congr (.of_forall hlhs_pt)
  have hint_RC : Integrable RC (gaussianMatrixMeasure N) :=
    (integrable_finsetSum _ fun p _ ↦ hR_int p).congr (.of_forall hrhs_pt)
  have him_eq : ∫ g, (LC g).im ∂gaussianMatrixMeasure N =
      ∫ g, (RC g).im ∂gaussianMatrixMeasure N :=
    (Complex.imCLM.integral_comp_comm hint_LC).trans
      ((congrArg Complex.imCLM hsum_eq).trans (Complex.imCLM.integral_comp_comm hint_RC).symm)
  have hm_im_eq : ∀ g, (m g).im = (N : ℝ)⁻¹ * ((G g).trace).im := fun g ↦ by
    simp only [m, Complex.mul_im, Complex.inv_im, Complex.natCast_im, neg_zero, zero_div,
      zero_mul, add_zero, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast]
    congr 1; field_simp [hNpos.ne']
  have hm_im_sum : ∀ g, (m g).im = (N : ℝ)⁻¹ * ∑ j : Fin N,
      y / (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm) : ℝ) ^ 2 + y ^ 2) := fun g ↦ by
    have hspec1 := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 1 0
    simp only [pow_zero, mul_one, pow_one] at hspec1
    rw [hm_im_eq g, hspec1, Complex.im_sum]
    exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ by
      simpa [z] using im_inv_sub_I_mul
        (x := (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
          (j.cast (Fintype.card_fin N).symm)) (y := y))
  have hv_nn : ∀ g, 0 ≤ (m g).im := fun g ↦ by
    rw [hm_im_sum g]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hv_le : ∀ g, (m g).im ≤ ‖m g‖ := fun g ↦
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hterm1 : ∀ g, ‖(G g ^ 2).trace‖ ≤ (N : ℝ) * y⁻¹ * (m g).im := fun g ↦ by
    have hspec := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 2 0
    simp only [pow_zero, mul_one] at hspec; rw [hspec]
    calc ‖∑ j : Fin N, (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) : ℂ) - z)⁻¹ ^ 2‖
        ≤ ∑ j : Fin N, 1 / (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) : ℝ) ^ 2 + y ^ 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_pow]
            have hsq := norm_inv_sub_I_mul_sq
              (x := (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
                (j.cast (Fintype.card_fin N).symm)) (y := y)
            exact le_of_eq (by simpa [z] using hsq))
      _ = (N : ℝ) * y⁻¹ * (m g).im := by
          rw [hm_im_sum g, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hNpos.ne', hypos.ne']
  have hterm2 : ∀ g,
      ‖(G g * (star (G g)) ^ 2).trace‖ ≤ (N : ℝ) * y⁻¹ ^ 2 * (m g).im := fun g ↦ by
    have hspec := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 1 2
    simp only [pow_one] at hspec
    rw [show star (G g) = (gaussianEnsemble 1 N g - star z • 1)⁻¹ from
      resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z, hspec]
    calc _ ≤ ∑ j : Fin N, y⁻¹ * (1 / (((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) : ℝ) ^ 2 + y ^ 2)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            set t : ℝ := (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
              (j.cast (Fintype.card_fin N).symm)
            rw [norm_mul, norm_pow]
            have hns : ‖((t : ℂ) - star z)⁻¹‖ ^ 2 = 1 / (t ^ 2 + y ^ 2) := by
              rw [show (t : ℂ) - star z = star ((t : ℂ) - z) by simp, ← star_inv₀,
                norm_star]
              simpa [z] using norm_inv_sub_I_mul_sq (x := t) (y := y)
            have hn1 : ‖((t : ℂ) - z)⁻¹‖ ≤ y⁻¹ := by
              have hsq : ‖((t : ℂ) - z)⁻¹‖ ^ 2 ≤ (y⁻¹) ^ 2 := by
                rw [show ‖((t : ℂ) - z)⁻¹‖ ^ 2 = 1 / (t ^ 2 + y ^ 2) by
                  simpa [z] using norm_inv_sub_I_mul_sq (x := t) (y := y), inv_pow, one_div]
                exact inv_anti₀ (sq_pos_of_pos hypos) (by nlinarith [sq_nonneg t])
              nlinarith [norm_nonneg ((t : ℂ) - z)⁻¹, inv_nonneg.mpr hypos.le]
            rw [hns]; exact mul_le_mul_of_nonneg_right hn1 (by positivity))
      _ = (N : ℝ) * y⁻¹ ^ 2 * (m g).im := by
          rw [hm_im_sum g, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hNpos.ne', hypos.ne']
  have hint_vp : ∀ k : ℕ, Integrable (fun g ↦ (m g).im ^ k)
      (gaussianMatrixMeasure N) := fun k ↦
    Integrable.of_bound ((Complex.continuous_im.comp hm_diff.continuous).pow k).aestronglyMeasurable
      (y⁻¹ ^ k) (.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (hv_nn g) k)]
        exact pow_le_pow_left₀ (hv_nn g) ((hv_le g).trans (hm_bdd g)) k)
  have hint_v : Integrable (fun g ↦ (m g).im) (gaussianMatrixMeasure N) := by
    simpa only [pow_one] using hint_vp 1
  have hNy : 3 ≤ (N : ℝ) * y := by
    have := mul_le_mul_of_nonneg_left hy hNpos.le; rwa [mul_div_cancel₀ _ hNpos.ne'] at this
  have hyinv_le : y⁻¹ ≤ (N : ℝ) / 3 := by
    rw [inv_le_comm₀ hypos (by positivity)]
    linarith [show 3 / (N : ℝ) = ((N : ℝ) / 3)⁻¹ by field_simp [hNpos.ne']]
  have hNy2_le : 2 / ((N : ℝ) * y ^ 2) ≤ (2 / 9 : ℝ) * (N : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hpt_L : ∀ g, -((N : ℝ) * (m g).im) ≤ (LC g).im := fun g ↦ by
    simp only [LC, hms_norm g, Complex.add_im]
    have h1 : ((N : ℂ) * star (m g)).im = -((N : ℝ) * (m g).im) := by simp [RCLike.star_def]
    have h2 :
        (z * (N : ℂ) * ((‖m g‖ ^ 2 : ℝ) : ℂ)).im = y * (N : ℝ) * ‖m g‖ ^ 2 := by
      simp only [z, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]; ring
    rw [h1, h2]; nlinarith [sq_nonneg ‖m g‖]
  have hpt_R : ∀ g, (RC g).im ≤
      -((5 / 6 : ℝ) * (N : ℝ) * (m g).im ^ 3) +
        (7 / 18 : ℝ) * (N : ℝ) * (m g).im := fun g ↦ by
    simp only [RC, Complex.neg_im, Complex.add_im, hms_norm g]
    have h1 : ((N : ℂ) * (m g * ((‖m g‖ ^ 2 : ℝ) : ℂ))).im =
        (N : ℝ) * (m g).im * ‖m g‖ ^ 2 := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im]; ring
    have ha : |((N : ℂ)⁻¹ * (G g ^ 2).trace * star (m g)).im| ≤
        (N : ℝ) / 6 * (m g).im + (N : ℝ) / 6 * ((m g).im * ‖m g‖ ^ 2) := by
      have ha1 : |((N : ℂ)⁻¹ * (G g ^ 2).trace * star (m g)).im| ≤
          y⁻¹ * ((m g).im * ‖m g‖) :=
        (Complex.abs_im_le_norm _).trans <| by
          calc ‖(N : ℂ)⁻¹ * (G g ^ 2).trace * star (m g)‖
              = (N : ℝ)⁻¹ * ‖(G g ^ 2).trace‖ * ‖m g‖ := by simp [norm_inv]
            _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * y⁻¹ * (m g).im) * ‖m g‖ := by
                gcongr; exact hterm1 g
            _ = y⁻¹ * ((m g).im * ‖m g‖) := by field_simp [hNpos.ne']
      have ham : (m g).im * ‖m g‖ ≤ (1 / 2 : ℝ) * (m g).im +
          (1 / 2 : ℝ) * ((m g).im * ‖m g‖ ^ 2) := by
        nlinarith [mul_nonneg (hv_nn g) (sq_nonneg (‖m g‖ - 1))]
      have ha2 := (mul_le_mul_of_nonneg_left ham (inv_nonneg.mpr hypos.le)).trans
        (mul_le_mul_of_nonneg_right hyinv_le (by have := hv_nn g; positivity))
      linarith
    have hb : |((2 : ℂ) * (N : ℂ)⁻¹ ^ 2 * (G g * (star (G g)) ^ 2).trace).im| ≤
        (2 / 9 : ℝ) * (N : ℝ) * (m g).im :=
      (Complex.abs_im_le_norm _).trans <| by
        calc ‖(2 : ℂ) * (N : ℂ)⁻¹ ^ 2 * (G g * (star (G g)) ^ 2).trace‖
            = 2 * (N : ℝ)⁻¹ ^ 2 * ‖(G g * (star (G g)) ^ 2).trace‖ := by
                simp [norm_pow, norm_inv]
          _ ≤ 2 * (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * y⁻¹ ^ 2 * (m g).im) := by
                gcongr; exact hterm2 g
          _ = (2 / ((N : ℝ) * y ^ 2)) * (m g).im := by field_simp [hNpos.ne', hypos.ne']
          _ ≤ (2 / 9 : ℝ) * (N : ℝ) * (m g).im := mul_le_mul_of_nonneg_right hNy2_le (hv_nn g)
    have hv3 : (m g).im ^ 3 ≤ (m g).im * ‖m g‖ ^ 2 := by
      nlinarith [hv_nn g, pow_le_pow_left₀ (hv_nn g) (hv_le g) 2]
    rw [h1]; nlinarith [(abs_le.mp ha).1, (abs_le.mp hb).1, hv3, hNpos]
  set E1 : ℝ := ∫ g, (m g).im ∂gaussianMatrixMeasure N
  set E2 : ℝ := ∫ g, (m g).im ^ 2 ∂gaussianMatrixMeasure N
  set E3 : ℝ := ∫ g, (m g).im ^ 3 ∂gaussianMatrixMeasure N
  have hint_L_le : -((N : ℝ) * E1) ≤ ∫ g, (LC g).im ∂gaussianMatrixMeasure N := by
    rw [← neg_mul, ← integral_const_mul]
    exact integral_mono (hint_v.const_mul _) (Complex.imCLM.integrable_comp hint_LC)
      fun g ↦ by simpa only [neg_mul] using hpt_L g
  have hint_R_le : ∫ g, (RC g).im ∂gaussianMatrixMeasure N ≤
      -((5 / 6 : ℝ) * (N : ℝ) * E3) + (7 / 18 : ℝ) * (N : ℝ) * E1 := by
    rw [← neg_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_vp 3).const_mul _) (hint_v.const_mul _)]
    exact integral_mono (Complex.imCLM.integrable_comp hint_RC)
      (((hint_vp 3).const_mul _).add (hint_v.const_mul _))
      fun g ↦ by simpa only [neg_mul] using hpt_R g
  have hE3_le : E3 ≤ (5 / 3 : ℝ) * E1 := by nlinarith [hint_L_le, him_eq, hint_R_le, hNpos]
  have hE2_le : E2 ≤ (1 / 2 : ℝ) * E1 + (1 / 2 : ℝ) * E3 := by
    have hi := integral_mono (hint_vp 2)
      ((hint_v.const_mul (1 / 2)).fun_add ((hint_vp 3).const_mul (1 / 2)))
      fun g ↦ by nlinarith [mul_nonneg (hv_nn g) (sq_nonneg ((m g).im - 1))]
    rwa [integral_add (hint_v.const_mul _) ((hint_vp 3).const_mul _),
      integral_const_mul, integral_const_mul] at hi
  have hcs : E1 ^ 2 ≤ E2 := by
    have hvar : 0 ≤ ∫ g, ((m g).im - E1) ^ 2 ∂gaussianMatrixMeasure N :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ g, ((m g).im - E1) ^ 2 ∂gaussianMatrixMeasure N = E2 - E1 ^ 2 := by
      have h1 : (fun g ↦ ((m g).im - E1) ^ 2) =
          fun g ↦ (m g).im ^ 2 - 2 * E1 * (m g).im + E1 ^ 2 := funext fun _ ↦ by ring
      have hsub : Integrable (fun g ↦ (m g).im ^ 2 - 2 * E1 * (m g).im)
          (gaussianMatrixMeasure N) := (hint_vp 2).sub (hint_v.const_mul _)
      rw [h1, integral_add hsub (integrable_const _),
        integral_sub (hint_vp 2) (hint_v.const_mul _), integral_const_mul, integral_const,
        probReal_univ, one_smul]; ring
    linarith
  have hE2_le_12 : E2 ≤ 12 := by
    have hE1_nn : 0 ≤ E1 := integral_nonneg fun g ↦ hv_nn g
    have h1 : E2 ≤ (4 / 3 : ℝ) * E1 := by linarith
    have h2 : E1 ≤ 4 / 3 := by nlinarith
    linarith
  have heq_goal :
      (∫ g, (((N : ℝ)⁻¹ * ((G g).trace).im)) ^ 2 ∂gaussianMatrixMeasure N) = E2 :=
    integral_congr_ae (.of_forall fun g ↦ by dsimp only; rw [← hm_im_eq g])
  linarith [heq_goal, hE2_le_12]

end SchwingerDysonBound

/-! ### Section 2: GOE resolvent spectral trace contractions -/

section SpectralContractions

private lemma im_trace_goeBasis_sq_sum {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hAT : Aᵀ = A) :
    ∑ p : Fin N × Fin N, ((A * goeBasis p).trace).im ^ 2 =
      (1 / (2 * (N : ℝ))) *
        (2 * (A * Aᴴ).trace - (A * A).trace - (Aᴴ * Aᴴ).trace).re := by
  have hAhT : Aᴴᵀ = Aᴴ := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    congr 1; exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M j i) hAT
  have hsq : ∀ p : Fin N × Fin N,
      (((A * goeBasis p).trace).im ^ 2 : ℝ) =
        (-(1 / 4 : ℂ) *
          ((A * goeBasis p).trace - (Aᴴ * goeBasis p).trace) ^ 2).re := fun p ↦ by
    set w : ℂ := (A * goeBasis p).trace
    rw [(conj_trace_mul_goeBasis A p).symm, RCLike.star_def, Complex.sub_conj]
    have halg : -(1 / 4 : ℂ) * (((2 * w.im : ℝ) : ℂ) * Complex.I) ^ 2 =
        ((w.im ^ 2 : ℝ) : ℂ) := by rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [halg, Complex.ofReal_re]
  simp_rw [hsq, ← Complex.re_sum, ← Finset.mul_sum]
  have hexp : ∑ p : Fin N × Fin N, ((A * goeBasis p).trace - (Aᴴ * goeBasis p).trace) ^ 2 =
      ((2 / (N : ℝ) : ℝ) : ℂ) *
        ((A * A).trace - 2 * (A * Aᴴ).trace + (Aᴴ * Aᴴ).trace) := by
    have hsub : ∀ p : Fin N × Fin N,
        ((A * goeBasis p).trace - (Aᴴ * goeBasis p).trace) ^ 2 =
          (A * goeBasis p).trace * (A * goeBasis p).trace -
          2 * ((A * goeBasis p).trace * (Aᴴ * goeBasis p).trace) +
          (Aᴴ * goeBasis p).trace * (Aᴴ * goeBasis p).trace := fun _ ↦ by ring
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_trace_goeBasis_mul_eq hAT hAT, sum_trace_goeBasis_mul_eq hAT hAhT,
      sum_trace_goeBasis_mul_eq hAhT hAhT]; ring
  rw [hexp]
  have halg : -(1 / 4 : ℂ) *
      (((2 / (N : ℝ) : ℝ) : ℂ) *
        ((A * A).trace - 2 * (A * Aᴴ).trace + (Aᴴ * Aᴴ).trace)) =
      (((1 / (2 * (N : ℝ)) : ℝ) : ℂ)) *
        (2 * (A * Aᴴ).trace - (A * A).trace - (Aᴴ * Aᴴ).trace) := by push_cast; ring
  rw [halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Exact spectral evaluation of `∑_p (Im tr(G(i y)² E_p))²` along the GOE coordinate basis. -/
theorem sum_im_trace_goeBasis_sq_resolvent_sq {N : ℕ} {y : ℝ} (hy : 0 < y)
    (g : Fin N × Fin N → ℝ) :
    let G := (gaussianEnsemble 1 N g - (Complex.I * y) • 1)⁻¹
    ∑ p : Fin N × Fin N, ((G ^ 2 * goeBasis p).trace).im ^ 2 =
      (2 / (N : ℝ)) * ∑ j : Fin N,
        (2 * y * (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) /
          ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
            (j.cast (Fintype.card_fin N).symm) ^ 2 + y ^ 2) ^ 2) ^ 2 := by
  intro G
  set z : ℂ := Complex.I * y
  have hz : z.im ≠ 0 := by simp [z, hy.ne']
  have hGT : Gᵀ = G := resolvent_transpose_of_realSymm (gaussianEnsemble_one_transpose g) z
  have hG2T : (G ^ 2)ᵀ = G ^ 2 := by rw [sq, Matrix.transpose_mul, hGT]
  have hGs : Gᴴ = (gaussianEnsemble 1 N g - star z • 1)⁻¹ :=
    resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z
  have hG2h : (G ^ 2)ᴴ = (gaussianEnsemble 1 N g - star z • 1)⁻¹ ^ 2 := by
    rw [sq, Matrix.conjTranspose_mul, hGs, sq]
  rw [im_trace_goeBasis_sq_sum hG2T, hG2h]
  have h1 := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 2 2
  have h2 := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 4 0
  have h3 := trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz 0 4
  simp only [pow_zero, mul_one, one_mul] at h2 h3
  rw [show G ^ 2 * G ^ 2 = G ^ 4 from (pow_add G 2 2).symm,
    show (gaussianEnsemble 1 N g - star z • 1)⁻¹ ^ 2 *
        (gaussianEnsemble 1 N g - star z • 1)⁻¹ ^ 2 =
      (gaussianEnsemble 1 N g - star z • 1)⁻¹ ^ 4 from (pow_add _ 2 2).symm,
    h1, h2, h3, Complex.sub_re, Complex.sub_re,
    show ∀ c : ℂ, (2 * c).re = 2 * c.re from fun c ↦ by simp,
    Complex.re_sum, Complex.re_sum, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set t : ℝ :=
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
  set w : ℂ := ((t : ℂ) - z)⁻¹ ^ 2
  have hws : ((t : ℂ) - star z)⁻¹ ^ 2 = star w := by
    simp only [w, star_pow, star_inv₀, star_sub, RCLike.star_def, Complex.conj_ofReal]
  rw [hws, show ((t : ℂ) - z)⁻¹ ^ 4 = w ^ 2 from by rw [show w = _ from rfl, ← pow_mul],
    show ((t : ℂ) - star z)⁻¹ ^ 4 = star w ^ 2 from by rw [← hws, ← pow_mul]]
  have hre : 2 * (w * star w).re - (w ^ 2).re - (star w ^ 2).re = 4 * w.im ^ 2 := by
    simp only [RCLike.star_def, sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hre, show w.im = 2 * y * t / (t ^ 2 + y ^ 2) ^ 2 from by
    simpa [w, z, goeSlopeKernel_def] using im_inv_sq_sub_I_mul (x := t) (y := y)]
  ring

/-- Exact spectral evaluation of `∑_{p, q} (Im(-tr((G E_q G² + G² E_q G) E_p)))²` along
`goeBasis` into diagonal and off-diagonal sums of the unrescaled GOE Hessian kernel. -/
theorem sum_hessian_goe_resolvent_sq {N : ℕ} {y : ℝ} (hy : 0 < y)
    (g : Fin N × Fin N → ℝ) :
    let G := (gaussianEnsemble 1 N g - (Complex.I * y) • 1)⁻¹
    let K : ℝ → ℝ → ℝ := fun t s ↦
      (-(((t : ℂ) - Complex.I * y)⁻¹ * ((s : ℂ) - Complex.I * y)⁻¹ ^ 2) -
        ((t : ℂ) - Complex.I * y)⁻¹ ^ 2 * ((s : ℂ) - Complex.I * y)⁻¹).im
    ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N,
        ((-((G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G) * goeBasis p).trace).im) ^ 2 =
      (4 / (N : ℝ) ^ 2) * ∑ j : Fin N,
          K ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
              (j.cast (Fintype.card_fin N).symm)) ^ 2 +
        (2 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j,
          K ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
            ((isHermitian_gaussianEnsemble 1 N g).eigenvalues₀
              (k.cast (Fintype.card_fin N).symm)) ^ 2 := by
  intro G K
  set z : ℂ := Complex.I * y
  have hz : z.im ≠ 0 := by simp [z, hy.ne']
  have hGT : Gᵀ = G := resolvent_transpose_of_realSymm (gaussianEnsemble_one_transpose g) z
  have hGs : Gᴴ = (gaussianEnsemble 1 N g - star z • 1)⁻¹ :=
    resolvent_star_eq_conj (isHermitian_gaussianEnsemble 1 N g) z
  have hGsT : (Gᴴ)ᵀ = Gᴴ := by
    rw [hGs]; exact resolvent_transpose_of_realSymm (gaussianEnsemble_one_transpose g) (star z)
  have hG2T : (G ^ 2)ᵀ = G ^ 2 := by rw [sq, Matrix.transpose_mul, hGT]
  have hGs2T : (Gᴴ ^ 2)ᵀ = Gᴴ ^ 2 := by rw [sq, Matrix.transpose_mul, hGsT]
  rw [Finset.sum_comm]
  have hp_sum : ∀ q : Fin N × Fin N,
      ∑ p : Fin N × Fin N,
        ((-((G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G) * goeBasis p).trace).im) ^ 2 =
      (1 / (2 * (N : ℝ))) *
        (2 * ((G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G) *
            (Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2)).trace -
          ((G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G) *
            (G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G)).trace -
          ((Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2) *
            (Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2)).trace).re := fun q ↦ by
    set Aq : Matrix (Fin N) (Fin N) ℂ := G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G
    have hAqT : Aqᵀ = Aq := by
      simp only [Aq, Matrix.transpose_add, Matrix.transpose_mul, hGT, hG2T, goeBasis_transpose,
        Matrix.mul_assoc]; rw [add_comm]
    have hAqh : Aqᴴ = Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2 := by
      simp only [Aq, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, goeBasis_conjTranspose,
        sq, Matrix.mul_assoc]
    simp_rw [Complex.neg_im, neg_sq]; simpa [hAqh] using im_trace_goeBasis_sq_sum hAqT
  simp_rw [hp_sum, ← Finset.mul_sum, ← Complex.re_sum]
  have hcontract : ∀ (X1 X2 Y1 Y2 : Matrix (Fin N) (Fin N) ℂ), X1ᵀ = X1 → Y2ᵀ = Y2 →
      ∑ q : Fin N × Fin N, ((X1 * goeBasis q * X2) * (Y1 * goeBasis q * Y2)).trace =
        (N : ℂ)⁻¹ * ((X2 * Y1 * X1 * Y2).trace + (X2 * Y1).trace * (Y2 * X1).trace) := by
    intro X1 X2 Y1 Y2 hX1 hY2
    have hcyc : ∀ q : Fin N × Fin N,
        ((X1 * goeBasis q * X2) * (Y1 * goeBasis q * Y2)).trace =
          ((X2 * Y1) * goeBasis q * (Y2 * X1) * goeBasis q).trace := fun q ↦ by
      rw [show (X1 * goeBasis q * X2) * (Y1 * goeBasis q * Y2) =
          (X1 * goeBasis q) * (X2 * Y1 * goeBasis q * Y2) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    simp_rw [hcyc]
    rw [sum_trace_mul_goeBasis_mul_goeBasis (Y2 * X1) (X2 * Y1), Matrix.transpose_mul, hX1, hY2]
    simp only [Matrix.mul_assoc]
  have hGcomm : Commute G Gᴴ := by
    change G * Gᴴ = Gᴴ * G
    rw [show G = (gaussianEnsemble 1 N g - z • 1)⁻¹ from rfl, hGs]
    have h1 := (isHermitian_gaussianEnsemble 1 N g).inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      ((isHermitian_gaussianEnsemble 1 N g).notMem_spectrum_of_im_ne_zero hz)
    have hzs : RCLike.im (star z) ≠ 0 := by simpa [RCLike.im, z] using hy.ne'
    have h2 := (isHermitian_gaussianEnsemble 1 N g).inv_sub_smul_one_eq_conjStarAlgAut_diagonal
      ((isHermitian_gaussianEnsemble 1 N g).notMem_spectrum_of_im_ne_zero hzs)
    rw [h1, h2, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2; ext i; exact mul_comm _ _
  set T : ℕ → ℕ → ℂ := fun a b ↦ (G ^ a * Gᴴ ^ b).trace
  have hT_pow : ∀ a b c d : ℕ,
      (G ^ a * Gᴴ ^ b * G ^ c * Gᴴ ^ d).trace = T (a + c) (b + d) := fun a b c d ↦ by
    dsimp only [T]; congr 1
    calc G ^ a * Gᴴ ^ b * G ^ c * Gᴴ ^ d
        = G ^ a * (Gᴴ ^ b * G ^ c) * Gᴴ ^ d := by simp only [Matrix.mul_assoc]
      _ = G ^ a * (G ^ c * Gᴴ ^ b) * Gᴴ ^ d := by rw [(hGcomm.pow_pow c b).symm]
      _ = (G ^ a * G ^ c) * (Gᴴ ^ b * Gᴴ ^ d) := by simp only [Matrix.mul_assoc]
      _ = G ^ (a + c) * Gᴴ ^ (b + d) := by rw [pow_add, pow_add]
  have hT_G4 : ∀ a b c d : ℕ,
      (G ^ a * G ^ b * G ^ c * G ^ d).trace = T (a + b + c + d) 0 := fun a b c d ↦ by
    simp [T, ← pow_add]
  have hT_Gh4 : ∀ a b c d : ℕ,
      (Gᴴ ^ a * Gᴴ ^ b * Gᴴ ^ c * Gᴴ ^ d).trace = T 0 (a + b + c + d) := fun a b c d ↦ by
    simp [T, ← pow_add]
  have hT_swap : ∀ a b : ℕ, (Gᴴ ^ b * G ^ a).trace = T a b := fun a b ↦ by
    dsimp only [T]; rw [(hGcomm.pow_pow a b).eq]
  have hprod_sum : ∀ (A1 A2 B1 B2 : Matrix (Fin N) (Fin N) ℂ),
      A1ᵀ = A1 → A2ᵀ = A2 → B1ᵀ = B1 → B2ᵀ = B2 →
      ∑ q : Fin N × Fin N,
        ((A1 * goeBasis q * A2 + A2 * goeBasis q * A1) *
          (B1 * goeBasis q * B2 + B2 * goeBasis q * B1)).trace =
        (N : ℂ)⁻¹ *
          ((A2 * B1 * A1 * B2).trace + (A2 * B2 * A1 * B1).trace +
            (A1 * B1 * A2 * B2).trace + (A1 * B2 * A2 * B1).trace +
            (A2 * B1).trace * (B2 * A1).trace + (A2 * B2).trace * (B1 * A1).trace +
            (A1 * B1).trace * (B2 * A2).trace + (A1 * B2).trace * (B1 * A2).trace) := by
    intro A1 A2 B1 B2 hA1 hA2 hB1 hB2
    have hexp : ∀ q : Fin N × Fin N,
        ((A1 * goeBasis q * A2 + A2 * goeBasis q * A1) *
          (B1 * goeBasis q * B2 + B2 * goeBasis q * B1)).trace =
        ((A1 * goeBasis q * A2) * (B1 * goeBasis q * B2)).trace +
        ((A1 * goeBasis q * A2) * (B2 * goeBasis q * B1)).trace +
        ((A2 * goeBasis q * A1) * (B1 * goeBasis q * B2)).trace +
        ((A2 * goeBasis q * A1) * (B2 * goeBasis q * B1)).trace := fun q ↦ by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hcontract A1 A2 B1 B2 hA1 hB2, hcontract A1 A2 B2 B1 hA1 hB1,
      hcontract A2 A1 B1 B2 hA2 hB2, hcontract A2 A1 B2 B1 hA2 hB1]; ring
  have hsum_split : ∑ q : Fin N × Fin N,
      (2 * ((G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G) *
          (Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2)).trace -
        ((G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G) *
          (G * goeBasis q * G ^ 2 + G ^ 2 * goeBasis q * G)).trace -
        ((Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2) *
          (Gᴴ ^ 2 * goeBasis q * Gᴴ + Gᴴ * goeBasis q * Gᴴ ^ 2)).trace) =
      (N : ℂ)⁻¹ *
        (8 * T 3 3 - 4 * T 6 0 - 4 * T 0 6 +
          (4 * T 2 2 * T 1 1 + 4 * T 1 2 * T 2 1 -
            2 * T 3 0 * T 3 0 - 2 * T 2 0 * T 4 0 -
            2 * T 0 3 * T 0 3 - 2 * T 0 2 * T 0 4)) := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hprod_sum G (G ^ 2) (Gᴴ ^ 2) Gᴴ hGT hG2T hGs2T hGsT,
      hprod_sum G (G ^ 2) G (G ^ 2) hGT hG2T hGT hG2T,
      hprod_sum (Gᴴ ^ 2) Gᴴ (Gᴴ ^ 2) Gᴴ hGs2T hGsT hGs2T hGsT]
    have hT2G : ∀ a b : ℕ, (G ^ a * G ^ b).trace = T (a + b) 0 := fun a b ↦ by
      simp [T, ← pow_add]
    have hT2Gh : ∀ a b : ℕ, (Gᴴ ^ a * Gᴴ ^ b).trace = T 0 (a + b) := fun a b ↦ by
      simp [T, ← pow_add]
    rw [show (G ^ 2 * Gᴴ ^ 2 * G * Gᴴ).trace = T 3 3 by simpa using hT_pow 2 2 1 1,
      show (G ^ 2 * Gᴴ * G * Gᴴ ^ 2).trace = T 3 3 by simpa using hT_pow 2 1 1 2,
      show (G * Gᴴ ^ 2 * G ^ 2 * Gᴴ).trace = T 3 3 by simpa using hT_pow 1 2 2 1,
      show (G * Gᴴ * G ^ 2 * Gᴴ ^ 2).trace = T 3 3 by simpa using hT_pow 1 1 2 2,
      show (G ^ 2 * G * G * G ^ 2).trace = T 6 0 by simpa using hT_G4 2 1 1 2,
      show (G ^ 2 * G ^ 2 * G * G).trace = T 6 0 by simpa using hT_G4 2 2 1 1,
      show (G * G * G ^ 2 * G ^ 2).trace = T 6 0 by simpa using hT_G4 1 1 2 2,
      show (G * G ^ 2 * G ^ 2 * G).trace = T 6 0 by simpa using hT_G4 1 2 2 1,
      show (Gᴴ * Gᴴ ^ 2 * Gᴴ ^ 2 * Gᴴ).trace = T 0 6 by simpa using hT_Gh4 1 2 2 1,
      show (Gᴴ * Gᴴ * Gᴴ ^ 2 * Gᴴ ^ 2).trace = T 0 6 by simpa using hT_Gh4 1 1 2 2,
      show (Gᴴ ^ 2 * Gᴴ ^ 2 * Gᴴ * Gᴴ).trace = T 0 6 by simpa using hT_Gh4 2 2 1 1,
      show (Gᴴ ^ 2 * Gᴴ * Gᴴ * Gᴴ ^ 2).trace = T 0 6 by simpa using hT_Gh4 2 1 1 2,
      show (G ^ 2 * Gᴴ ^ 2).trace = T 2 2 from rfl,
      show (Gᴴ * G).trace = T 1 1 by simpa using hT_swap 1 1,
      show (G ^ 2 * Gᴴ).trace = T 2 1 by simp [T],
      show (Gᴴ ^ 2 * G).trace = T 1 2 by simpa using hT_swap 1 2,
      show (G * Gᴴ ^ 2).trace = T 1 2 by simp [T],
      show (Gᴴ * G ^ 2).trace = T 2 1 by simpa using hT_swap 2 1,
      show (G * Gᴴ).trace = T 1 1 by simp [T],
      show (Gᴴ ^ 2 * G ^ 2).trace = T 2 2 from hT_swap 2 2,
      show (G ^ 2 * G).trace = T 3 0 by simpa using hT2G 2 1,
      show (G ^ 2 * G ^ 2).trace = T 4 0 from hT2G 2 2,
      show (G * G).trace = T 2 0 by simpa using hT2G 1 1,
      show (G * G ^ 2).trace = T 3 0 by simpa using hT2G 1 2,
      show (Gᴴ * Gᴴ ^ 2).trace = T 0 3 by simpa using hT2Gh 1 2,
      show (Gᴴ * Gᴴ).trace = T 0 2 by simpa using hT2Gh 1 1,
      show (Gᴴ ^ 2 * Gᴴ ^ 2).trace = T 0 4 from hT2Gh 2 2,
      show (Gᴴ ^ 2 * Gᴴ).trace = T 0 3 by simpa using hT2Gh 2 1]
    ring
  rw [hsum_split]
  set ev : Fin N → ℝ := fun j ↦
    (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
  set a : Fin N → ℂ := fun j ↦ ((ev j : ℂ) - z)⁻¹
  have has : ∀ j, ((ev j : ℂ) - star z)⁻¹ = star (a j) := fun j ↦ by
    simp only [a, star_inv₀, star_sub, RCLike.star_def, Complex.conj_ofReal]
  have hT_sum : ∀ m n : ℕ, T m n = ∑ j : Fin N, a j ^ m * star (a j) ^ n := fun m n ↦ by
    dsimp only [T]
    rw [hGs, trace_resolvent_pow_mul_conj_eq_sum (isHermitian_gaussianEnsemble 1 N g) hz m n]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [a, ev, has]
  have hsingle : (8 * T 3 3 - 4 * T 6 0 - 4 * T 0 6).re =
      4 * ∑ j : Fin N, K (ev j) (ev j) ^ 2 := by
    rw [hT_sum 3 3, hT_sum 6 0, hT_sum 0 6]
    simp only [pow_zero, mul_one, one_mul]
    have hre8 : ∀ c : ℂ, (8 * c).re = 8 * c.re := fun c ↦ by simp
    have hre4 : ∀ c : ℂ, (4 * c).re = 4 * c.re := fun c ↦ by simp
    rw [Complex.sub_re, Complex.sub_re, hre8, hre4, hre4,
      Complex.re_sum, Complex.re_sum, Complex.re_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show K (ev j) (ev j) = (-2 * a j ^ 3).im by simp only [K, a, z]; congr 1; ring]
    set w : ℂ := a j ^ 3
    rw [show a j ^ 6 = w ^ 2 by rw [show w = a j ^ 3 from rfl, ← pow_mul],
      show star (a j) ^ 6 = star w ^ 2 by rw [show w = a j ^ 3 from rfl, star_pow, ← pow_mul],
      show star (a j) ^ 3 = star w by rw [show w = a j ^ 3 from rfl, star_pow]]
    simp only [RCLike.star_def, sq, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have hdouble : (4 * T 2 2 * T 1 1 + 4 * T 1 2 * T 2 1 -
        2 * T 3 0 * T 3 0 - 2 * T 2 0 * T 4 0 -
        2 * T 0 3 * T 0 3 - 2 * T 0 2 * T 0 4).re =
      4 * ∑ j : Fin N, ∑ k : Fin N, K (ev j) (ev k) ^ 2 := by
    have hmul_sum : ∀ m1 n1 m2 n2 : ℕ, T m1 n1 * T m2 n2 =
        ∑ j : Fin N, ∑ k : Fin N, (a j ^ m1 * star (a j) ^ n1) * (a k ^ m2 * star (a k) ^ n2) :=
      fun m1 n1 m2 n2 ↦ by
        rw [hT_sum m1 n1, hT_sum m2 n2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    have halg_double :
        4 * T 2 2 * T 1 1 + 4 * T 1 2 * T 2 1 -
          2 * T 3 0 * T 3 0 - 2 * T 2 0 * T 4 0 -
          2 * T 0 3 * T 0 3 - 2 * T 0 2 * T 0 4 =
        ∑ j : Fin N, ∑ k : Fin N,
          -(a j * a k ^ 2 + a j ^ 2 * a k -
              (star (a j) * star (a k) ^ 2 + star (a j) ^ 2 * star (a k))) ^ 2 := by
      have hsym : 4 * T 2 2 * T 1 1 + 4 * T 1 2 * T 2 1 -
            2 * T 3 0 * T 3 0 - 2 * T 2 0 * T 4 0 -
            2 * T 0 3 * T 0 3 - 2 * T 0 2 * T 0 4 =
          2 * (T 2 2 * T 1 1) + 2 * (T 1 1 * T 2 2) +
            2 * (T 1 2 * T 2 1) + 2 * (T 2 1 * T 1 2) -
            2 * (T 3 0 * T 3 0) - (T 2 0 * T 4 0) - (T 4 0 * T 2 0) -
            2 * (T 0 3 * T 0 3) - (T 0 2 * T 0 4) - (T 0 4 * T 0 2) := by ring
      rw [hsym]
      simp_rw [hmul_sum, pow_zero, mul_one, one_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [halg_double, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u : ℂ := a j * a k ^ 2 + a j ^ 2 * a k
    rw [show star (a j) * star (a k) ^ 2 + star (a j) ^ 2 * star (a k) = star u by
        simp only [u, star_add, star_mul', star_pow],
      show K (ev j) (ev k) = -u.im by
        simp only [K, u, a, z]
        rw [show -(a j * a k ^ 2) - a j ^ 2 * a k = -(a j * a k ^ 2 + a j ^ 2 * a k) by ring,
          Complex.neg_im],
      neg_sq]
    simp only [RCLike.star_def, sq, Complex.neg_re, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
  have hNinv : (((N : ℂ)⁻¹) *
      (8 * T 3 3 - 4 * T 6 0 - 4 * T 0 6 +
        (4 * T 2 2 * T 1 1 + 4 * T 1 2 * T 2 1 -
          2 * T 3 0 * T 3 0 - 2 * T 2 0 * T 4 0 -
          2 * T 0 3 * T 0 3 - 2 * T 0 2 * T 0 4))).re =
      (N : ℝ)⁻¹ * (4 * ∑ j : Fin N, K (ev j) (ev j) ^ 2 +
        4 * ∑ j : Fin N, ∑ k : Fin N, K (ev j) (ev k) ^ 2) := by
    rw [show (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, hsingle, hdouble]
  rw [hNinv]
  have hsplit : ∑ j : Fin N, ∑ k : Fin N, K (ev j) (ev k) ^ 2 =
      (∑ j : Fin N, K (ev j) (ev j) ^ 2) +
        ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, K (ev j) (ev k) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  rw [hsplit]; ring

end SpectralContractions

end ProbabilityTheory

end
end
