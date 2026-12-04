module

public import PaperLib.Probability.Distributions.ComplexWishart.Basic

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.Distributions.Gamma

/-!
# Second Moments and Real Covariance Matrix of $2 \times 2$ Complex Wishart Laws

Four-dimensional real Euclidean coordinate embedding, positive-definite cone support, exact
first and second entrywise moments, $L^2$ integrability (`MemLp _ 2`), and the explicit $4 \times 4$
real covariance matrix for $2 \times 2$ unscaled and scaled complex Wishart distributions.

## Main declarations
- `ProbabilityTheory.wishart2CoordVec`, `ProbabilityTheory.wishart2CoordCLM`: four-dimensional
  Euclidean embedding $((z_{11}, z_{22}), z_{12}) \mapsto (z_{11}, z_{22}, \mathrm{Re}\,z_{12},
  \mathrm{Im}\,z_{12}) \in \mathbb{R}^4$.
- `ProbabilityTheory.ae_isComplexPosDef2_scaledComplexWishart2Measure`,
  `ProbabilityTheory.scaledComplexWishart2Measure_complexPosDefCone2`: almost-sure positive-definite
  cone support of `scaledComplexWishart2Measure`.
- `ProbabilityTheory.integral_wishart2CoordVec_scaledComplexWishart2Measure`,
  `ProbabilityTheory.memLp_wishart2CoordVec_scaledComplexWishart2Measure`: vector expectation and
  square-integrability of `wishart2CoordVec` under `scaledComplexWishart2Measure`.
- `ProbabilityTheory.integral_sq_fst_complexWishart2Measure`,
  `ProbabilityTheory.integral_sq_snd_complexWishart2Measure`,
  `ProbabilityTheory.integral_fst_mul_snd_complexWishart2Measure`,
  `ProbabilityTheory.integral_norm_sq_offDiag_complexWishart2Measure`,
  `ProbabilityTheory.integral_sq_offDiag_complexWishart2Measure`,
  `ProbabilityTheory.integral_fst_mul_offDiag_complexWishart2Measure`,
  `ProbabilityTheory.integral_snd_mul_offDiag_complexWishart2Measure`: exact entrywise second
  moments under `complexWishart2Measure` (with scaled counterparts under
  `scaledComplexWishart2Measure`).
- `ProbabilityTheory.scaledComplexWishart2CovMatrix`,
  `ProbabilityTheory.covMatrix_map_wishart2CoordVec_scaledComplexWishart2Measure`,
  `ProbabilityTheory.posDef_scaledComplexWishart2CovMatrix`,
  `ProbabilityTheory.posSemidef_scaledComplexWishart2CovMatrix`,
  `ProbabilityTheory.exists_scaledComplexWishart2_moments_covMatrix_witness`: explicit $4 \times 4$
  real covariance matrix, identification with `TauCeti.covMatrix`, positive definiteness,
  `corrCovMatrix2` specializations, and active non-vacuity witness.
-/

@[expose] public section

namespace ProbabilityTheory

open Matrix MeasureTheory Real Set WithLp
open scoped BigOperators ComplexOrder ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Four-Dimensional Real Coordinate Embedding -/

/-- Real 4D Euclidean coordinate vector $(z_{11}, z_{22}, \mathrm{Re}\,z_{12}, \mathrm{Im}\,z_{12})$
of $2 \times 2$ Hermitian coordinates $((z_{11}, z_{22}), z_{12})$. -/
def wishart2CoordVec (x : (ℝ × ℝ) × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![x.1.1, x.1.2, x.2.re, x.2.im]
lemma wishart2CoordVec_def (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec x = toLp 2 ![x.1.1, x.1.2, x.2.re, x.2.im] := rfl
@[simp, grind =] lemma wishart2CoordVec_apply_zero (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec x 0 = x.1.1 := rfl
@[simp, grind =] lemma wishart2CoordVec_apply_one (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec x 1 = x.1.2 := rfl
@[simp, grind =] lemma wishart2CoordVec_apply_two (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec x 2 = x.2.re := rfl
@[simp, grind =] lemma wishart2CoordVec_apply_three (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec x 3 = x.2.im := rfl
@[simp] lemma wishart2CoordVec_zero : wishart2CoordVec 0 = 0 := by ext i; fin_cases i <;> rfl
/-- Additivity of `wishart2CoordVec`. -/
theorem wishart2CoordVec_add (x y : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec (x + y) = wishart2CoordVec x + wishart2CoordVec y := by
  ext i; fin_cases i <;> rfl
/-- Real scalar homogeneity of `wishart2CoordVec`. -/
theorem wishart2CoordVec_smul (c : ℝ) (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec (c • x) = c • wishart2CoordVec x := by ext i; fin_cases i <;> simp
/-- Subtraction compatibility of `wishart2CoordVec`. -/
theorem wishart2CoordVec_sub (x y : (ℝ × ℝ) × ℂ) :
    wishart2CoordVec (x - y) = wishart2CoordVec x - wishart2CoordVec y := by
  ext i; fin_cases i <;> rfl
/-- Injectivity of `wishart2CoordVec`. -/
theorem injective_wishart2CoordVec : Function.Injective wishart2CoordVec := by
  intro x y h
  rw [Prod.ext_iff, Prod.ext_iff, Complex.ext_iff]
  exact ⟨⟨congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h,
    congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h⟩,
    congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) h,
    congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h⟩
/-- Continuity of `wishart2CoordVec`. -/
@[fun_prop] theorem continuous_wishart2CoordVec : Continuous wishart2CoordVec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact Complex.continuous_re.comp continuous_snd
  · exact Complex.continuous_im.comp continuous_snd
/-- Measurability of `wishart2CoordVec`. -/
@[fun_prop] theorem measurable_wishart2CoordVec : Measurable wishart2CoordVec :=
  continuous_wishart2CoordVec.measurable
/-- Squared Euclidean norm $\lVert \mathrm{wishart2CoordVec}(x) \rVert^2 =
z_{11}^2 + z_{22}^2 + \lVert z_{12} \rVert^2$. -/
theorem norm_wishart2CoordVec_sq (x : (ℝ × ℝ) × ℂ) :
    ‖wishart2CoordVec x‖ ^ 2 = x.1.1 ^ 2 + x.1.2 ^ 2 + ‖x.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [wishart2CoordVec_apply_zero, wishart2CoordVec_apply_one, wishart2CoordVec_apply_two,
    wishart2CoordVec_apply_three, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]; ring
/-- `wishart2CoordVec` bundled as a continuous $\mathbb{R}$-linear map into
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def wishart2CoordCLM : ((ℝ × ℝ) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := wishart2CoordVec
  map_add' := wishart2CoordVec_add
  map_smul' := wishart2CoordVec_smul
  cont := continuous_wishart2CoordVec
lemma wishart2CoordCLM_def :
    (wishart2CoordCLM : ((ℝ × ℝ) × ℂ) → EuclideanSpace ℝ (Fin 4)) = wishart2CoordVec := rfl
@[simp, grind =] lemma wishart2CoordCLM_apply (x : (ℝ × ℝ) × ℂ) :
    wishart2CoordCLM x = wishart2CoordVec x := rfl

/-! ### Section 2: Positive-Definite Cone Support -/

/-- The unscaled $2 \times 2$ complex Wishart measure assigns mass $0$ to `complexPosDefCone2ᶜ`. -/
theorem complexWishart2Measure_compl_complexPosDefCone2 (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    complexWishart2Measure L S complexPosDefCone2ᶜ = 0 := by
  rw [complexWishart2Measure_def, withDensity_apply _ measurableSet_complexPosDefCone2.compl]
  refine (lintegral_eq_zero_iff (measurable_complexWishart2PDFReal L S).ennreal_ofReal).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_complexPosDefCone2.compl] with x hx
  have hnot : ¬ (1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x) := fun h ↦
    hx ((mem_complexPosDefCone2_iff x).mpr h.2.2)
  rw [complexWishart2PDFReal_def, Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]; rfl
/-- The scaled $2 \times 2$ complex Wishart measure assigns mass $0$ to `complexPosDefCone2ᶜ`. -/
theorem scaledComplexWishart2Measure_compl_complexPosDefCone2 (L : ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℂ) :
    scaledComplexWishart2Measure L S complexPosDefCone2ᶜ = 0 := by
  rw [scaledComplexWishart2Measure_def, withDensity_apply _ measurableSet_complexPosDefCone2.compl]
  refine (lintegral_eq_zero_iff (measurable_scaledComplexWishart2PDFReal L S).ennreal_ofReal).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_complexPosDefCone2.compl] with x hx
  have hnot : ¬ (((2 : ℕ) : ℝ) - 1 < L ∧ S.PosDef ∧ (hermitianFin2 x).PosDef) := fun h ↦
    hx ((mem_complexPosDefCone2_iff x).mpr ((posDef_hermitianFin2_iff x).mp h.2.2))
  rw [scaledComplexWishart2PDFReal_def, scaledComplexWishartPDFReal_def,
    Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]; rfl
/-- Almost every sample under `complexWishart2Measure L S` lies in `IsComplexPosDef2`. -/
theorem ae_isComplexPosDef2_complexWishart2Measure (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ᵐ x ∂complexWishart2Measure L S, IsComplexPosDef2 x := by
  rw [ae_iff]; exact complexWishart2Measure_compl_complexPosDefCone2 L S
/-- Almost every sample under `scaledComplexWishart2Measure L S` lies in `IsComplexPosDef2`. -/
theorem ae_isComplexPosDef2_scaledComplexWishart2Measure (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ᵐ x ∂scaledComplexWishart2Measure L S, IsComplexPosDef2 x := by
  rw [ae_iff]; exact scaledComplexWishart2Measure_compl_complexPosDefCone2 L S
/-- For $L > 1$ and $S \succ 0$, `complexPosDefCone2` has probability $1$ under
`complexWishart2Measure L S`. -/
theorem complexWishart2Measure_complexPosDefCone2 {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    complexWishart2Measure L S complexPosDefCone2 = 1 := by
  have := isProbabilityMeasure_complexWishart2Measure hL hS
  exact (prob_compl_eq_zero_iff measurableSet_complexPosDefCone2).mp
    (complexWishart2Measure_compl_complexPosDefCone2 L S)
/-- For $L > 1$ and $S \succ 0$, `complexPosDefCone2` has probability $1$ under
`scaledComplexWishart2Measure L S`. -/
theorem scaledComplexWishart2Measure_complexPosDefCone2 {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    scaledComplexWishart2Measure L S complexPosDefCone2 = 1 := by
  have := isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  exact (prob_compl_eq_zero_iff measurableSet_complexPosDefCone2).mp
    (scaledComplexWishart2Measure_compl_complexPosDefCone2 L S)

/-! ### Section 3: Schur-Complement & Complex Gaussian Helpers -/

private lemma posDef_real_smul {p : ℕ} {c : ℝ} (hc : 0 < c) {S : Matrix (Fin p) (Fin p) ℂ}
    (hS : S.PosDef) : (c • S).PosDef := hS.smul hc
private lemma re_smul_apply (c : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ((c • S) i j).re = c * (S i j).re := by simp [Matrix.smul_apply, Complex.real_smul]
private lemma re_det_pos_of_posDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [show A.det = ((∏ i : Fin p, hA.isHermitian.eigenvalues i : ℝ) : ℂ) by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i
private lemma complexWishart2PDFReal_of_not_mem {L : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ}
    {x : (ℝ × ℝ) × ℂ} (h : ¬ (1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x)) :
    complexWishart2PDFReal L S x = 0 := by
  rw [complexWishart2PDFReal_def, Set.indicator_of_notMem h]
private lemma integrable_complexWishart2Measure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ} {g : ((ℝ × ℝ) × ℂ) → E} :
    Integrable g (complexWishart2Measure L S) ↔
      Integrable (fun x ↦ complexWishart2PDFReal L S x • g x) volume := by
  rw [complexWishart2Measure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_complexWishart2PDFReal L S).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (complexWishart2PDFReal_nonneg L S _)]
private lemma integral_complexWishart2Measure_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (g : ((ℝ × ℝ) × ℂ) → E) :
    ∫ x, g x ∂complexWishart2Measure L S = ∫ x, complexWishart2PDFReal L S x • g x := by
  rw [complexWishart2Measure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_complexWishart2PDFReal L S).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (complexWishart2PDFReal_nonneg L S _)]
private noncomputable def coordEquiv : ((ℝ × ℝ) × ℂ) ≃ᵐ ℝ × (ℂ × ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)
private lemma measurePreserving_coordEquiv : MeasurePreserving coordEquiv volume volume :=
  ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
    volume_preserving_prodAssoc
private noncomputable def swapEquiv : ((ℝ × ℝ) × ℂ) ≃ᵐ ((ℝ × ℝ) × ℂ) :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
    Complex.conjCLE.toHomeomorph.toMeasurableEquiv
private lemma swapEquiv_apply (x : (ℝ × ℝ) × ℂ) : swapEquiv x = ((x.1.2, x.1.1), star x.2) := rfl
private lemma measurePreserving_swapEquiv : MeasurePreserving swapEquiv volume volume := by
  have h1 := Complex.volume_preserving_equiv_real_prod
  have hc : MeasurePreserving Complex.conjCLE.toHomeomorph.toMeasurableEquiv volume volume := by
    rw [show Complex.conjCLE.toHomeomorph.toMeasurableEquiv =
      ((Complex.measurableEquivRealProd.symm ∘ fun p : ℝ × ℝ ↦ (p.1, -p.2)) ∘
        Complex.measurableEquivRealProd) from funext fun _ ↦ Complex.ext (by simp) (by simp)]
    exact (h1.symm.comp ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_neg volume))).comp h1
  exact Measure.measurePreserving_swap.prod hc
private lemma isComplexPosDef2_swapEquiv_iff (y : (ℝ × ℝ) × ℂ) :
    IsComplexPosDef2 (swapEquiv y) ↔ IsComplexPosDef2 y := by
  simp only [swapEquiv_apply, isComplexPosDef2_def, norm_star]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, by linarith⟩⟩
private lemma posDef_swap_of_posDef {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (hermitianFin2 (swapEquiv (((S 0 0).re, (S 1 1).re), S 0 1))).PosDef :=
  (posDef_hermitianFin2_iff _).mpr ((isComplexPosDef2_swapEquiv_iff _).mpr
    ((posDef_hermitianFin2_iff _).mp (eq_hermitianFin2_of_isHermitian hS.isHermitian ▸ hS)))
private lemma complexWishart2PDFReal_swapEquiv (L : ℝ) (s x : (ℝ × ℝ) × ℂ) :
    complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) (swapEquiv x) =
      complexWishart2PDFReal L (hermitianFin2 s) x := by
  have hSiff : (hermitianFin2 (swapEquiv s)).PosDef ↔ (hermitianFin2 s).PosDef := by
    rw [posDef_hermitianFin2_iff, posDef_hermitianFin2_iff, isComplexPosDef2_swapEquiv_iff]
  by_cases h : 1 < L ∧ (hermitianFin2 s).PosDef ∧ IsComplexPosDef2 x
  · rw [complexWishart2PDFReal_of_posDef h.1 (hSiff.mpr h.2.1)
      ((isComplexPosDef2_swapEquiv_iff x).mpr h.2.2),
      complexWishart2PDFReal_of_posDef h.1 h.2.1 h.2.2,
      show (hermitianFin2 (swapEquiv x)).det.re = (hermitianFin2 x).det.re by
        simp only [re_det_hermitianFin2, swapEquiv_apply, norm_star]; ring,
      show (hermitianFin2 (swapEquiv s)).det.re = (hermitianFin2 s).det.re by
        simp only [re_det_hermitianFin2, swapEquiv_apply, norm_star]; ring,
      show ((hermitianFin2 (swapEquiv s))⁻¹ * hermitianFin2 (swapEquiv x)).trace.re =
        ((hermitianFin2 s)⁻¹ * hermitianFin2 x).trace.re by
        simp only [re_trace_inv_mul_hermitianFin2, swapEquiv_apply, RCLike.star_def,
          Complex.norm_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring]
  · rw [complexWishart2PDFReal_of_not_mem (fun hcon ↦ h ⟨hcon.1, hSiff.mp hcon.2.1,
      (isComplexPosDef2_swapEquiv_iff x).mp hcon.2.2⟩), complexWishart2PDFReal_of_not_mem h]
private noncomputable abbrev det2 (s : (ℝ × ℝ) × ℂ) : ℝ := s.1.1 * s.1.2 - ‖s.2‖ ^ 2
private noncomputable def wishart2K (L : ℝ) (s : (ℝ × ℝ) × ℂ) : ℝ :=
  (det2 s ^ L * complexMultivariateGamma 2 L)⁻¹ * (det2 s / s.1.1) ^ (L - 1) * Gamma (L - 1)
private lemma wishart2K_pos {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s) :
    0 < wishart2K L s := by
  rw [isComplexPosDef2_def] at hs; have hd : 0 < det2 s := by linarith [hs.2.2]
  have := hs.1; have := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
  have := Gamma_pos_of_pos (by linarith : 0 < L - 1); unfold wishart2K; positivity
private lemma wishart2K_cancel {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s) :
    wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L = 1 := by
  rw [isComplexPosDef2_def] at hs; have hd : 0 < det2 s := by linarith [hs.2.2]
  have ha : 0 < s.1.1 := hs.1
  rw [wishart2K, complexMultivariateGamma_two, div_rpow hd.le ha.le, rpow_sub hd, rpow_one,
    rpow_sub ha, rpow_one]
  field_simp [ha.ne', hd.ne', pi_pos.ne', (rpow_pos_of_pos hd L).ne', (rpow_pos_of_pos ha L).ne',
    (Gamma_pos_of_pos (by linarith : 0 < L)).ne', (Gamma_pos_of_pos (by linarith : 0 < L - 1)).ne']
private lemma integrable_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {c : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) : Integrable f μ :=
  ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf), h]
    exact ENNReal.ofReal_lt_top⟩
private lemma integral_of_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c) : ∫ x, f x ∂μ = c := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_ofReal hm hf h)
    (Filter.Eventually.of_forall hf)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf) hc).mp h
private noncomputable def wishart2Pre (L : ℝ) (s : (ℝ × ℝ) × ℂ) (z₁₁ : ℝ) (z₁₂ : ℂ) : ℝ :=
  (det2 s ^ L * complexMultivariateGamma 2 L)⁻¹ * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) *
    exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2)
private lemma complexWishart2PDFReal_schur_shift {L : ℝ} (hL : 1 < L)
    {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s) {z₁₁ : ℝ} (hz : 0 < z₁₁) (z₁₂ : ℂ) (t : ℝ) :
    complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, t + ‖z₁₂‖ ^ 2 / z₁₁), z₁₂) =
      wishart2Pre L s z₁₁ z₁₂ * Set.indicator (Set.Ioi 0)
        (fun w ↦ w ^ ((L - 1) - 1) * exp (-(s.1.1 / det2 s * w))) t := by
  have hs' := (isComplexPosDef2_def s).mp hs; have hd : 0 < det2 s := by linarith [hs'.2.2]
  have hmul : z₁₁ * (t + ‖z₁₂‖ ^ 2 / z₁₁) = z₁₁ * t + ‖z₁₂‖ ^ 2 := by field_simp [hz.ne']
  by_cases ht : 0 < t
  · have hx : IsComplexPosDef2 ((z₁₁, t + ‖z₁₂‖ ^ 2 / z₁₁), z₁₂) :=
      (isComplexPosDef2_def _).mpr
        ⟨hz, add_pos_of_pos_of_nonneg ht (by positivity), by rw [hmul]; linarith [mul_pos hz ht]⟩
    let μ := ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2
    have htr : ((hermitianFin2 s)⁻¹ * hermitianFin2 ((z₁₁, t + ‖z₁₂‖ ^ 2 / z₁₁), z₁₂)).trace.re =
        z₁₁ / s.1.1 + s.1.1 / det2 s * t + s.1.1 / (det2 s * z₁₁) * ‖z₁₂ - μ‖ ^ 2 := by
      have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [re_trace_inv_mul_hermitianFin2, show ‖z₁₂ - μ‖ ^ 2 =
          ‖z₁₂‖ ^ 2 - 2 * (z₁₁ / s.1.1) * (star s.2 * z₁₂).re + (z₁₁ / s.1.1) ^ 2 * ‖s.2‖ ^ 2 by
        rw [hns, hns, hns]; simp only [μ, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
          Complex.conj_im]; ring]; field_simp [hs'.1.ne', hd.ne', hz.ne']; ring
    rw [complexWishart2PDFReal_of_posDef hL ((posDef_hermitianFin2_iff s).mpr hs) hx,
      Set.indicator_of_mem ht, re_det_hermitianFin2, re_det_hermitianFin2, htr]
    simp only [hmul, add_sub_cancel_right]
    rw [mul_rpow hz.le ht.le, div_eq_mul_inv, show L - 1 - 1 = L - 2 by ring,
      show -(z₁₁ / s.1.1 + s.1.1 / det2 s * t + s.1.1 / (det2 s * z₁₁) * ‖z₁₂ - μ‖ ^ 2) =
        -(z₁₁ / s.1.1) + (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - μ‖ ^ 2) + -(s.1.1 / det2 s * t)
        by ring, exp_add, exp_add, wishart2Pre]; ring
  · rw [complexWishart2PDFReal_of_not_mem fun hcon ↦
      ht (pos_of_mul_pos_right (by linarith [((isComplexPosDef2_def _).mp hcon.2.2).2.2, hmul])
        hz.le), Set.indicator_of_notMem ht, mul_zero]
private lemma lintegral_gamma_indicator {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Set.indicator (Set.Ioi 0)
      (fun t ↦ t ^ (a - 1) * exp (-(r * t))) u) = ENNReal.ofReal ((1 / r) ^ a * Gamma a) := by
  have hint : Integrable (Set.indicator (Set.Ioi 0) fun t : ℝ ↦ t ^ (a - 1) * exp (-(r * t))) :=
    (integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mp <|
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < a - 1) one_pos
        hr).congr_fun (fun x hx ↦ by dsimp only; rw [Set.indicator_of_mem hx, rpow_one, neg_mul])
        measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun u ↦
      Set.indicator_nonneg (fun t ht ↦ mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_nonneg _)) u),
    integral_indicator measurableSet_Ioi, integral_rpow_mul_exp_neg_mul_Ioi ha hr]
private lemma lintegral_z22_schur {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s)
    {z₁₁ : ℝ} (hz : 0 < z₁₁) (z₁₂ : ℂ) :
    ∫⁻ z₂₂ : ℝ, ENNReal.ofReal (complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂)) =
      ENNReal.ofReal (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) *
        exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2)) := by
  have hs' := (isComplexPosDef2_def s).mp hs; have hd : 0 < det2 s := by linarith [hs'.2.2]
  have hnn : 0 ≤ wishart2Pre L s z₁₁ z₁₂ := by
    have := complexMultivariateGamma_pos (p := 2) (by norm_num; exact hL)
    unfold wishart2Pre; positivity
  rw [← lintegral_add_right_eq_self (fun z₂₂ : ℝ ↦
    ENNReal.ofReal (complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂)))
    (‖z₁₂‖ ^ 2 / z₁₁)]
  simp_rw [complexWishart2PDFReal_schur_shift hL hs hz z₁₂, ENNReal.ofReal_mul hnn]
  rw [lintegral_const_mul _ ((Measurable.indicator (by fun_prop) measurableSet_Ioi).ennreal_ofReal),
    lintegral_gamma_indicator (by linarith) (div_pos hs'.1 hd), one_div_div,
    ← ENNReal.ofReal_mul hnn, wishart2Pre, wishart2K]; congr 1; ring
private lemma integral_z22_schur {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s)
    {z₁₁ : ℝ} (hz : 0 < z₁₁) (z₁₂ : ℂ) :
    ∫ z₂₂ : ℝ, complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂) =
      wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1)) *
        exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) :=
  integral_of_lintegral_ofReal (by fun_prop) (fun _ ↦ complexWishart2PDFReal_nonneg _ _ _)
    (by have := wishart2K_pos hL hs; positivity) (lintegral_z22_schur hL hs hz z₁₂)
private lemma lintegral_complex_gaussian {β : ℝ} (hβ : 0 < β) (μ : ℂ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (exp (-β * ‖z - μ‖ ^ 2)) = ENNReal.ofReal (π / β) := by
  let e := Complex.measurableEquivRealProd.symm
  have h1d : ∫⁻ t : ℝ, ENNReal.ofReal (exp (-β * t ^ 2)) = ENNReal.ofReal (√(π / β)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hβ)
      (Filter.Eventually.of_forall fun _ ↦ exp_nonneg _), integral_gaussian β]
  rw [← lintegral_add_right_eq_self (fun z : ℂ ↦ ENNReal.ofReal (exp (-β * ‖z - μ‖ ^ 2))) μ]
  simp_rw [add_sub_cancel_right]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb e.measurableEmbedding,
    Measure.volume_eq_prod, show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-β * ‖e p‖ ^ 2))) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (exp (-β * p.1 ^ 2)) *
        ENNReal.ofReal (exp (-β * p.2 ^ 2)) from funext fun ⟨x, y⟩ ↦ by
      rw [← ENNReal.ofReal_mul (exp_nonneg _), ← exp_add]; congr 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e, sq]; ring,
    lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (exp (-β * x ^ 2)))
      (g := fun y : ℝ ↦ ENNReal.ofReal (exp (-β * y ^ 2))) (by fun_prop) (by fun_prop),
    h1d, ← ENNReal.ofReal_mul (sqrt_nonneg _), mul_self_sqrt (div_nonneg pi_pos.le hβ.le)]
private lemma integral_sq_mul_exp_neg_mul_sq {β : ℝ} (hβ : 0 < β) :
    ∫ x : ℝ, x ^ 2 * exp (-β * x ^ 2) = (2 * β)⁻¹ * √(π / β) := by
  let f : ℝ → ℝ := fun x ↦ -(2 * β)⁻¹ * x * exp (-β * x ^ 2)
  let f' : ℝ → ℝ := fun x ↦ x ^ 2 * exp (-β * x ^ 2) - (2 * β)⁻¹ * exp (-β * x ^ 2)
  have hf : Integrable f := by
    simpa [f, mul_assoc] using (integrable_mul_exp_neg_mul_sq hβ).const_mul (-(2 * β)⁻¹)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2 * exp (-β * x ^ 2)) := by
    simpa [rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hβ (by norm_num : (-1 : ℝ) < 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * β)⁻¹ * t) (-(2 * β)⁻¹) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 * β)⁻¹)
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-β * t ^ 2)) (exp (-β * x ^ 2) * (-β * (2 * x))) x := by
      simpa [pow_one] using (((hasDerivAt_pow 2 x).const_mul (-β)).exp)
    convert h1.mul h2 using 1; dsimp only [f']; field_simp [hβ.ne']; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hsq.sub ((integrable_exp_neg_mul_sq hβ).const_mul _)) hf
  rw [integral_sub hsq ((integrable_exp_neg_mul_sq hβ).const_mul _), integral_const_mul,
    integral_gaussian β, sub_eq_zero] at h0; exact h0
private lemma integral_mul_exp_neg_mul_sq_eq_zero (β : ℝ) :
    ∫ x : ℝ, x * exp (-β * x ^ 2) = 0 := by
  have hneg : ∫ x : ℝ, x * exp (-β * x ^ 2) = -(∫ x : ℝ, x * exp (-β * x ^ 2)) := by
    conv_lhs => rw [← integral_neg_eq_self]
    simp_rw [neg_sq, show ∀ x : ℝ, (-x) * exp (-β * x ^ 2) = -(x * exp (-β * x ^ 2)) from
      fun _ ↦ neg_mul _ _, integral_neg]
  linarith
private lemma centered_complex_gaussian_zero {β : ℝ} (hβ : 0 < β) :
    Integrable (fun w : ℂ ↦ exp (-β * ‖w‖ ^ 2)) ∧ ∫ w : ℂ, exp (-β * ‖w‖ ^ 2) = π / β := by
  have hg : ∫⁻ w : ℂ, ENNReal.ofReal (exp (-β * ‖w‖ ^ 2)) = ENNReal.ofReal (π / β) := by
    simpa using lintegral_complex_gaussian hβ 0
  exact ⟨integrable_of_lintegral_ofReal (by fun_prop) (fun _ ↦ exp_nonneg _) hg,
    integral_of_lintegral_ofReal (by fun_prop) (fun _ ↦ exp_nonneg _) (by positivity) hg⟩
private lemma integrable_mul_centered_complex_gaussian {β : ℝ} (hβ : 0 < β) :
    Integrable (fun w : ℂ ↦ (exp (-β * ‖w‖ ^ 2) : ℂ) * w) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod]
  have ha := integrable_exp_neg_mul_sq hβ; have hb := integrable_mul_exp_neg_mul_sq hβ
  exact ((hb.mul_prod ha).ofReal.add ((ha.mul_prod hb).ofReal.const_mul Complex.I)).congr
    (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ by
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [show ‖Complex.measurableEquivRealProd.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq], mul_add, exp_add]
      apply Complex.ext <;> simp <;> ring)
private lemma integral_mul_complex_gaussian {β : ℝ} (hβ : 0 < β) (μ : ℂ) :
    ∫ z : ℂ, (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z = ((π / β : ℝ) : ℂ) * μ := by
  obtain ⟨hint0, h0⟩ := centered_complex_gaussian_zero hβ
  have hint1 := integrable_mul_centered_complex_gaussian hβ
  have hodd : ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w = 0 := by
    have hneg : ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w =
        -(∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w) := by
      conv_lhs => rw [← integral_neg_eq_self]; simp only [norm_neg, mul_neg, integral_neg]
    exact (mul_eq_zero.mp (by linear_combination hneg :
      (2 : ℂ) * ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w = 0)).resolve_left two_ne_zero
  rw [show ∫ z : ℂ, (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z =
      ∫ w : ℂ, ((exp (-β * ‖w‖ ^ 2) : ℂ) * w + (exp (-β * ‖w‖ ^ 2) : ℂ) * μ) by
      simpa only [add_sub_cancel_right, mul_add] using
        (integral_add_right_eq_self (μ := (volume : Measure ℂ))
          (fun z : ℂ ↦ (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z) μ).symm,
    integral_add hint1 (by simpa using hint0.ofReal.mul_const μ), hodd, zero_add,
    integral_mul_const, integral_complex_ofReal, h0]
private lemma integral_norm_sq_mul_complex_gaussian {β : ℝ} (hβ : 0 < β) (μ : ℂ) :
    ∫ z : ℂ, exp (-β * ‖z - μ‖ ^ 2) * ‖z‖ ^ 2 = π / β ^ 2 + π / β * ‖μ‖ ^ 2 := by
  obtain ⟨hint0, h0⟩ := centered_complex_gaussian_zero hβ
  have ha := integrable_exp_neg_mul_sq hβ
  have hc : Integrable (fun x : ℝ ↦ x ^ 2 * exp (-β * x ^ 2)) := by
    simpa [rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hβ (by norm_num : (-1 : ℝ) < 2)
  let e := Complex.measurableEquivRealProd.symm
  have hprod_eq : (fun p : ℝ × ℝ ↦ exp (-β * ‖e p‖ ^ 2) * ‖e p‖ ^ 2) =
      fun p : ℝ × ℝ ↦ (p.1 ^ 2 * exp (-β * p.1 ^ 2)) * exp (-β * p.2 ^ 2) +
        exp (-β * p.1 ^ 2) * (p.2 ^ 2 * exp (-β * p.2 ^ 2)) := funext fun ⟨x, y⟩ ↦ by
    have hn : ‖e (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e, sq]
    dsimp only; rw [hn, mul_add (-β), exp_add]; ring
  have hint2 : Integrable (fun w : ℂ ↦ exp (-β * ‖w‖ ^ 2) * ‖w‖ ^ 2) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb e.measurableEmbedding,
      Measure.volume_eq_prod]
    exact ((hc.mul_prod ha).add (ha.mul_prod hc)).congr (Filter.Eventually.of_forall fun p ↦
      (congr_fun hprod_eq p).symm)
  have hw2 : ∫ w : ℂ, exp (-β * ‖w‖ ^ 2) * ‖w‖ ^ 2 = π / β ^ 2 := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp e.measurableEmbedding]
    change ∫ p : ℝ × ℝ, exp (-β * ‖e p‖ ^ 2) * ‖e p‖ ^ 2 = _
    rw [hprod_eq, Measure.volume_eq_prod, integral_add (hc.mul_prod ha) (ha.mul_prod hc),
      integral_prod_mul (f := fun x : ℝ ↦ x ^ 2 * exp (-β * x ^ 2))
        (g := fun y : ℝ ↦ exp (-β * y ^ 2)),
      integral_prod_mul (f := fun x : ℝ ↦ exp (-β * x ^ 2))
        (g := fun y : ℝ ↦ y ^ 2 * exp (-β * y ^ 2)),
      integral_sq_mul_exp_neg_mul_sq hβ, integral_gaussian β]
    have hsq : √(π / β) * √(π / β) = π / β := mul_self_sqrt (div_nonneg pi_pos.le hβ.le)
    calc (2 * β)⁻¹ * √(π / β) * √(π / β) + √(π / β) * ((2 * β)⁻¹ * √(π / β))
        = 2 * (2 * β)⁻¹ * (√(π / β) * √(π / β)) := by ring
      _ = π / β ^ 2 := by rw [hsq]; field_simp [hβ.ne']
  have hint1 : Integrable (fun w : ℂ ↦ exp (-β * ‖w‖ ^ 2) * (2 * (star μ * w).re)) :=
    (Complex.reCLM.integrable_comp
      ((integrable_mul_centered_complex_gaussian hβ).const_mul (2 * star μ))).congr
      (Filter.Eventually.of_forall fun w ↦ by
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring)
  have hodd : ∫ w : ℂ, exp (-β * ‖w‖ ^ 2) * (2 * (star μ * w).re) = 0 := by
    have hneg : ∫ w : ℂ, exp (-β * ‖w‖ ^ 2) * (2 * (star μ * w).re) =
        -(∫ w : ℂ, exp (-β * ‖w‖ ^ 2) * (2 * (star μ * w).re)) := by
      conv_lhs => rw [← integral_neg_eq_self]
      simp only [norm_neg, mul_neg, Complex.neg_re, integral_neg]
    linarith
  have hexp : ∀ w : ℂ, ‖w + μ‖ ^ 2 = ‖w‖ ^ 2 + 2 * (star μ * w).re + ‖μ‖ ^ 2 := fun w ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [← integral_add_right_eq_self (fun z : ℂ ↦ exp (-β * ‖z - μ‖ ^ 2) * ‖z‖ ^ 2) μ]
  simp_rw [add_sub_cancel_right, hexp, mul_add]
  rw [integral_add (f := fun w : ℂ ↦ exp (-β * ‖w‖ ^ 2) * ‖w‖ ^ 2 +
      exp (-β * ‖w‖ ^ 2) * (2 * (star μ * w).re)) (hint2.add hint1) (hint0.mul_const _),
    integral_add hint2 hint1, hw2, hodd, add_zero, integral_mul_const, h0]
private lemma integral_sq_mul_complex_gaussian {β : ℝ} (hβ : 0 < β) (μ : ℂ) :
    ∫ z : ℂ, (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z ^ 2 = ((π / β : ℝ) : ℂ) * μ ^ 2 := by
  obtain ⟨hint0, h0⟩ := centered_complex_gaussian_zero hβ
  have ha := integrable_exp_neg_mul_sq hβ; have hb := integrable_mul_exp_neg_mul_sq hβ
  have hc : Integrable (fun x : ℝ ↦ x ^ 2 * exp (-β * x ^ 2)) := by
    simpa [rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hβ (by norm_num : (-1 : ℝ) < 2)
  let e := Complex.measurableEquivRealProd.symm
  let g₁ : ℝ × ℝ → ℂ := fun p ↦ (((p.1 ^ 2 * exp (-β * p.1 ^ 2)) * exp (-β * p.2 ^ 2) : ℝ) : ℂ)
  let g₂ : ℝ × ℝ → ℂ := fun p ↦ ((exp (-β * p.1 ^ 2) * (p.2 ^ 2 * exp (-β * p.2 ^ 2)) : ℝ) : ℂ)
  let g₃ : ℝ × ℝ → ℂ := fun p ↦
    (2 * Complex.I) * (((p.1 * exp (-β * p.1 ^ 2)) * (p.2 * exp (-β * p.2 ^ 2)) : ℝ) : ℂ)
  have hg₁ : Integrable g₁ (volume.prod volume) := (hc.mul_prod ha).ofReal
  have hg₂ : Integrable g₂ (volume.prod volume) := (ha.mul_prod hc).ofReal
  have hg₃ : Integrable g₃ (volume.prod volume) := (hb.mul_prod hb).ofReal.const_mul (2 * Complex.I)
  have hprod_eq : (fun p : ℝ × ℝ ↦ (exp (-β * ‖e p‖ ^ 2) : ℂ) * e p ^ 2) =
      fun p ↦ g₁ p - g₂ p + g₃ p := funext fun ⟨x, y⟩ ↦ by
    have hn : ‖e (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [e, sq]
    dsimp only [g₁, g₂, g₃]; rw [hn, mul_add (-β), exp_add]
    apply Complex.ext <;> simp [e, sq] <;> ring
  have hint2 : Integrable (fun w : ℂ ↦ (exp (-β * ‖w‖ ^ 2) : ℂ) * w ^ 2) := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb e.measurableEmbedding,
      Measure.volume_eq_prod]
    exact ((hg₁.sub hg₂).add hg₃).congr (Filter.Eventually.of_forall fun p ↦
      (congr_fun hprod_eq p).symm)
  have hw2 : ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * w ^ 2 = 0 := by
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp e.measurableEmbedding]
    change ∫ p : ℝ × ℝ, (exp (-β * ‖e p‖ ^ 2) : ℂ) * e p ^ 2 = 0
    rw [hprod_eq, Measure.volume_eq_prod, integral_add (f := fun p ↦ g₁ p - g₂ p) (hg₁.sub hg₂) hg₃,
      integral_sub hg₁ hg₂]; dsimp only [g₁, g₂, g₃]
    rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      integral_complex_ofReal,
      integral_prod_mul (f := fun x : ℝ ↦ x ^ 2 * exp (-β * x ^ 2))
        (g := fun y : ℝ ↦ exp (-β * y ^ 2)),
      integral_prod_mul (f := fun x : ℝ ↦ exp (-β * x ^ 2))
        (g := fun y : ℝ ↦ y ^ 2 * exp (-β * y ^ 2)),
      integral_prod_mul (f := fun x : ℝ ↦ x * exp (-β * x ^ 2))
        (g := fun y : ℝ ↦ y * exp (-β * y ^ 2)),
      integral_mul_exp_neg_mul_sq_eq_zero β, mul_zero, Complex.ofReal_zero, mul_zero, add_zero,
      mul_comm (∫ x : ℝ, exp (-β * x ^ 2)), sub_self]
  have hint1 : Integrable (fun w : ℂ ↦ (exp (-β * ‖w‖ ^ 2) : ℂ) * (2 * μ * w)) :=
    ((integrable_mul_centered_complex_gaussian hβ).const_mul (2 * μ)).congr
      (Filter.Eventually.of_forall fun w ↦ by ring)
  have hodd : ∫ w : ℂ, (exp (-β * ‖w‖ ^ 2) : ℂ) * (2 * μ * w) = 0 := by
    have hneg := integral_mul_complex_gaussian hβ 0; simp only [sub_zero, mul_zero] at hneg
    rw [show (fun w : ℂ ↦ (exp (-β * ‖w‖ ^ 2) : ℂ) * (2 * μ * w)) =
        fun w ↦ (2 * μ) * ((exp (-β * ‖w‖ ^ 2) : ℂ) * w) from funext fun w ↦ by ring,
      integral_const_mul, hneg, mul_zero]
  rw [← integral_add_right_eq_self (fun z : ℂ ↦ (exp (-β * ‖z - μ‖ ^ 2) : ℂ) * z ^ 2) μ]
  simp_rw [add_sub_cancel_right, show ∀ w : ℂ, (w + μ) ^ 2 = w ^ 2 + 2 * μ * w + μ ^ 2
    from fun w ↦ by ring, mul_add]
  rw [integral_add (f := fun w : ℂ ↦ (exp (-β * ‖w‖ ^ 2) : ℂ) * w ^ 2 +
      (exp (-β * ‖w‖ ^ 2) : ℂ) * (2 * μ * w)) (hint2.add hint1)
      (by simpa using hint0.ofReal.mul_const (μ ^ 2)),
    integral_add hint2 hint1, hw2, hodd, add_zero, zero_add, integral_mul_const,
    integral_complex_ofReal, h0]
private lemma integral_marginal_z11_z12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ} (hs : IsComplexPosDef2 s)
    {g : ℝ → ℂ → E}
    (hint : Integrable (fun x : (ℝ × ℝ) × ℂ ↦ g x.1.1 x.2)
      (complexWishart2Measure L (hermitianFin2 s))) :
    ∫ x, g x.1.1 x.2 ∂complexWishart2Measure L (hermitianFin2 s) =
      ∫ z₁₁ in Ioi (0 : ℝ),
        (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) •
          ∫ z₁₂ : ℂ,
            exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) •
              g z₁₁ z₁₂ := by
  let f := complexWishart2PDFReal L (hermitianFin2 s)
  let G : ℝ × (ℂ × ℝ) → E := (fun x : (ℝ × ℝ) × ℂ ↦ f x • g x.1.1 x.2) ∘ coordEquiv.symm
  have hint_q : Integrable G := (measurePreserving_coordEquiv.symm.integrable_comp_emb
    coordEquiv.symm.measurableEmbedding).mpr (integrable_complexWishart2Measure_iff.mp hint)
  rw [integral_complexWishart2Measure_eq,
    ← measurePreserving_coordEquiv.symm.integral_comp coordEquiv.symm.measurableEmbedding]
  change ∫ q : ℝ × (ℂ × ℝ), G q = _
  rw [Measure.volume_eq_prod, integral_prod _ hint_q, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [hint_q.prod_right_ae] with z₁₁ hint_p
  by_cases hz : 0 < z₁₁
  · rw [Set.indicator_of_mem hz, Measure.volume_eq_prod, integral_prod _ hint_p]
    have hinner : ∀ z₁₂ : ℂ, ∫ z₂₂ : ℝ, G (z₁₁, (z₁₂, z₂₂)) =
        (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) •
          (exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) •
            g z₁₁ z₁₂) := fun z₁₂ ↦ by
      change (∫ z₂₂ : ℝ, f ((z₁₁, z₂₂), z₁₂) • g z₁₁ z₁₂) = _
      rw [integral_smul_const, integral_z22_schur hL hs hz z₁₂, mul_smul]
    simp_rw [hinner]; rw [integral_smul]
  · rw [Set.indicator_of_notMem hz, show (fun p : ℂ × ℝ ↦ G (z₁₁, p)) = fun _ ↦ 0 from
      funext fun ⟨z₁₂, z₂₂⟩ ↦ by
        change complexWishart2PDFReal L (hermitianFin2 s) ((z₁₁, z₂₂), z₁₂) • g z₁₁ z₁₂ = 0
        rw [complexWishart2PDFReal_of_not_mem (x := ((z₁₁, z₂₂), z₁₂)) fun h ↦
          hz ((isComplexPosDef2_def _).mp h.2.2).1, zero_smul], integral_zero]
private lemma integral_wishart2K_gamma_two {L : ℝ} (hL : 1 < L) {s : (ℝ × ℝ) × ℂ}
    (hs : IsComplexPosDef2 s) :
    ∫ z₁₁ in Ioi (0 : ℝ), wishart2K L s * (π * det2 s / s.1.1 ^ 3) *
      (z₁₁ ^ ((L + 2) - 1) * exp (-(s.1.1⁻¹ * z₁₁))) = L * (L + 1) := by
  have ha : 0 < s.1.1 := ((isComplexPosDef2_def s).mp hs).1
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L + 1 := by linarith
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by linarith) (inv_pos.mpr ha),
    one_div, inv_inv, show L + 2 = (L + 1) + 1 by ring, rpow_add_one ha.ne', rpow_add_one ha.ne',
    Gamma_add_one hL1.ne', Gamma_add_one hL0.ne',
    show wishart2K L s * (π * det2 s / s.1.1 ^ 3) *
      (s.1.1 ^ L * s.1.1 * s.1.1 * ((L + 1) * (L * Gamma L))) =
      (wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L) * (L * (L + 1)) by
        field_simp [ha.ne'], wishart2K_cancel hL hs, one_mul]

private noncomputable abbrev coordsOf (S : Matrix (Fin 2) (Fin 2) ℂ) : (ℝ × ℝ) × ℂ :=
  (((S 0 0).re, (S 1 1).re), S 0 1)
private lemma coordsOf_posDef {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    IsComplexPosDef2 (coordsOf S) ∧ 0 < (coordsOf S).1.1 ∧ 0 < det2 (coordsOf S) := by
  have hs : IsComplexPosDef2 (coordsOf S) :=
    (posDef_hermitianFin2_iff _).mp (eq_hermitianFin2_of_isHermitian hS.isHermitian ▸ hS)
  have hs' := (isComplexPosDef2_def _).mp hs
  exact ⟨hs, hs'.1, by linarith [hs'.2.2]⟩
private lemma integral_marginal_posDef {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef)
    {g : ℝ → ℂ → E} (hint : Integrable (fun x : (ℝ × ℝ) × ℂ ↦ g x.1.1 x.2)
      (complexWishart2Measure L S)) :
    ∫ x, g x.1.1 x.2 ∂complexWishart2Measure L S =
      ∫ z₁₁ in Ioi (0 : ℝ),
        (wishart2K L (coordsOf S) * z₁₁ ^ (L - 2) * exp (-(z₁₁ / (coordsOf S).1.1))) •
          ∫ z₁₂ : ℂ, exp (-((coordsOf S).1.1 / (det2 (coordsOf S) * z₁₁)) *
            ‖z₁₂ - ((z₁₁ / (coordsOf S).1.1 : ℝ) : ℂ) * (coordsOf S).2‖ ^ 2) • g z₁₁ z₁₂ := by
  have hSeq := eq_hermitianFin2_of_isHermitian hS.isHermitian
  conv_lhs => rw [hSeq]
  exact integral_marginal_z11_z12 hL (coordsOf_posDef hS).1 (hSeq ▸ hint)

/-! ### Section 4: First and Second Entrywise Moments and `MemLp _ 2` -/

private lemma lintegral_pow_fst_complexWishart2PDFReal {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) (k : ℕ) :
    ∫⁻ x : (ℝ × ℝ) × ℂ, ENNReal.ofReal ((max x.1.1 0) ^ k * complexWishart2PDFReal L S x) =
      ENNReal.ofReal ((S 0 0).re ^ k * (Gamma (L + k) / Gamma L)) := by
  let s := coordsOf S; obtain ⟨hs, ha, hd⟩ := coordsOf_posDef hS
  have hSeq : S = hermitianFin2 s := eq_hermitianFin2_of_isHermitian hS.isHermitian
  have hK := wishart2K_pos hL hs; let f := complexWishart2PDFReal L (hermitianFin2 s)
  let F : ℝ × (ℂ × ℝ) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((max q.1 0) ^ k * f ((q.1, q.2.2), q.2.1))
  have hmeas : Measurable F := by dsimp only [F, f]; fun_prop
  rw [hSeq, ← measurePreserving_coordEquiv.symm.lintegral_comp_emb
    coordEquiv.symm.measurableEmbedding, Measure.volume_eq_prod]
  change ∫⁻ q : ℝ × (ℂ × ℝ), F q ∂(volume.prod volume) = _; rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ z₁₁ : ℝ, ∫⁻ p : ℂ × ℝ, F (z₁₁, p) =
      ENNReal.ofReal (wishart2K L s * (π * det2 s / s.1.1)) * ENNReal.ofReal
        (Set.indicator (Set.Ioi 0) (fun t ↦ t ^ ((L + (k : ℝ)) - 1) * exp (-(s.1.1⁻¹ * t))) z₁₁) :=
    fun z₁₁ ↦ by
      have hm : Measurable (fun p : ℂ × ℝ ↦ F (z₁₁, p)) :=
        hmeas.comp (measurable_const.prodMk measurable_id)
      by_cases hz : 0 < z₁₁
      · rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
        have hshift : ∀ z₁₂ : ℂ, ∫⁻ z₂₂ : ℝ, F (z₁₁, (z₁₂, z₂₂)) =
            ENNReal.ofReal (wishart2K L s * z₁₁ ^ k * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) *
              ENNReal.ofReal (exp (-(s.1.1 / (det2 s * z₁₁)) *
                ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2)) := fun z₁₂ ↦ by
          dsimp only [F]; simp_rw [max_eq_left hz.le, ENNReal.ofReal_mul (pow_nonneg hz.le k)]
          rw [lintegral_const_mul (ENNReal.ofReal (z₁₁ ^ k))
              (f := fun z₂₂ ↦ ENNReal.ofReal (f ((z₁₁, z₂₂), z₁₂))) (by dsimp only [f]; fun_prop),
            lintegral_z22_schur hL hs hz z₁₂, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        simp_rw [hshift]; rw [lintegral_const_mul _ (by fun_prop),
          lintegral_complex_gaussian (div_pos ha (mul_pos hd hz)) (((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2),
          Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1
        rw [show π / (s.1.1 / (det2 s * z₁₁)) = π * det2 s / s.1.1 * z₁₁ by
            field_simp [ha.ne', hd.ne', hz.ne'],
          ← show z₁₁ ^ (k : ℕ) * z₁₁ ^ (L - 2) * z₁₁ = z₁₁ ^ (L + (k : ℝ) - 1) by
            rw [← rpow_natCast z₁₁ k, ← rpow_add hz, ← rpow_add_one hz.ne']; congr 1; ring,
          div_eq_inv_mul z₁₁ s.1.1]; ring
      · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero, mul_zero]
        exact (lintegral_eq_zero_iff hm).mpr (Filter.Eventually.of_forall fun ⟨z₁₂, z₂₂⟩ ↦ by
          dsimp only [F, f]; rw [complexWishart2PDFReal_of_not_mem (x := ((z₁₁, z₂₂), z₁₂)) fun h ↦
            hz ((isComplexPosDef2_def _).mp h.2.2).1]; simp)
  simp_rw [hinner]
  rw [lintegral_const_mul _ ((Measurable.indicator (by fun_prop) measurableSet_Ioi).ennreal_ofReal),
    lintegral_gamma_indicator (by positivity : 0 < L + (k : ℝ)) (inv_pos.mpr ha),
    one_div, inv_inv, ← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [rpow_add ha, rpow_natCast]
  rw [show wishart2K L s * (π * det2 s / s.1.1) * (s.1.1 ^ L * s.1.1 ^ k * Gamma (L + k)) =
      (wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L) *
        (s.1.1 ^ k * (Gamma (L + k) / Gamma L)) by
      field_simp [(Gamma_pos_of_pos (by linarith : 0 < L)).ne'], wishart2K_cancel hL hs, one_mul]
  rfl
private lemma sq_fst_mul_eq_max_pow_two {L : ℝ} {S : Matrix (Fin 2) (Fin 2) ℂ}
    (x : (ℝ × ℝ) × ℂ) : complexWishart2PDFReal L S x * x.1.1 ^ 2 =
      (max x.1.1 0) ^ 2 * complexWishart2PDFReal L S x := by
  by_cases hx : 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x
  · rw [max_eq_left ((isComplexPosDef2_def x).mp hx.2.2).1.le, mul_comm]
  · rw [complexWishart2PDFReal_of_not_mem hx, zero_mul, mul_zero]

/-- Integrability of $z_{11}^2$ under `complexWishart2Measure L S` for $L > 1$ and $S \succ 0$. -/
theorem integrable_sq_fst_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.1 ^ 2) (complexWishart2Measure L S) := by
  rw [integrable_complexWishart2Measure_iff]; simp_rw [smul_eq_mul, sq_fst_mul_eq_max_pow_two]
  exact integrable_of_lintegral_ofReal (by fun_prop)
    (fun x ↦ mul_nonneg (sq_nonneg _) (complexWishart2PDFReal_nonneg L S x))
    (lintegral_pow_fst_complexWishart2PDFReal hL hS 2)
/-- Second moment $\int z_{11}^2\,d\mathcal{W}_2(L, S) = L(L + 1)(\mathrm{Re}\,S_{00})^2$. -/
theorem integral_sq_fst_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.1 ^ 2 ∂complexWishart2Measure L S =
      L * (L + 1) * (S 0 0).re ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L + 1 := by linarith
  rw [integral_complexWishart2Measure_eq]; simp_rw [smul_eq_mul, sq_fst_mul_eq_max_pow_two]
  refine integral_of_lintegral_ofReal (by fun_prop)
    (fun x ↦ mul_nonneg (sq_nonneg _) (complexWishart2PDFReal_nonneg L S x)) (by positivity) ?_
  rw [lintegral_pow_fst_complexWishart2PDFReal hL hS 2]; congr 1
  rw [show L + ((2 : ℕ) : ℝ) = (L + 1) + 1 by push_cast; ring,
    Gamma_add_one hL1.ne', Gamma_add_one hL0.ne']; field_simp [(Gamma_pos_of_pos hL0).ne']
/-- Integrability of $z_{22}^2$ under `complexWishart2Measure L S` for $L > 1$ and $S \succ 0$. -/
theorem integrable_sq_snd_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.2 ^ 2) (complexWishart2Measure L S) := by
  rw [integrable_complexWishart2Measure_iff]
  have h1 := integrable_complexWishart2Measure_iff.mp
    (integrable_sq_fst_complexWishart2Measure hL (posDef_swap_of_posDef hS))
  exact ((measurePreserving_swapEquiv.integrable_comp_emb swapEquiv.measurableEmbedding).mpr
    h1).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [eq_hermitianFin2_of_isHermitian hS.isHermitian, complexWishart2PDFReal_swapEquiv]; rfl)
/-- Second moment $\int z_{22}^2\,d\mathcal{W}_2(L, S) = L(L + 1)(\mathrm{Re}\,S_{11})^2$. -/
theorem integral_sq_snd_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.2 ^ 2 ∂complexWishart2Measure L S =
      L * (L + 1) * (S 1 1).re ^ 2 := by
  let s : (ℝ × ℝ) × ℂ := (((S 0 0).re, (S 1 1).re), S 0 1)
  rw [integral_complexWishart2Measure_eq]
  simp_rw [smul_eq_mul, show ∀ x : (ℝ × ℝ) × ℂ, complexWishart2PDFReal L S x * x.1.2 ^ 2 =
      complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) (swapEquiv x) *
        (swapEquiv x).1.1 ^ 2 from fun x ↦ by
    rw [eq_hermitianFin2_of_isHermitian hS.isHermitian, complexWishart2PDFReal_swapEquiv]; rfl]
  rw [measurePreserving_swapEquiv.integral_comp swapEquiv.measurableEmbedding
    (fun y ↦ complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) y * y.1.1 ^ 2)]
  have h := integral_sq_fst_complexWishart2Measure hL (posDef_swap_of_posDef hS)
  rw [integral_complexWishart2Measure_eq] at h; exact h

private lemma integrable_of_cone_le_sq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 1 < L) {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) {g : ((ℝ × ℝ) × ℂ) → E}
    (hg : AEStronglyMeasurable g volume)
    (hbound : ∀ x, IsComplexPosDef2 x → ‖g x‖ ≤ x.1.1 ^ 2 + x.1.2 ^ 2) :
    Integrable g (complexWishart2Measure L S) := by
  rw [integrable_complexWishart2Measure_iff]
  have hdom := (integrable_complexWishart2Measure_iff.mp
    (integrable_sq_fst_complexWishart2Measure hL hS)).add
    (integrable_complexWishart2Measure_iff.mp (integrable_sq_snd_complexWishart2Measure hL hS))
  refine hdom.mono' ((measurable_complexWishart2PDFReal L S).aestronglyMeasurable.smul hg)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply, smul_eq_mul]
  by_cases hx : 1 < L ∧ S.PosDef ∧ IsComplexPosDef2 x
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (complexWishart2PDFReal_nonneg L S x), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hbound x hx.2.2) (complexWishart2PDFReal_nonneg L S x)
  · simp [complexWishart2PDFReal_of_not_mem hx]
private lemma cone_norm_sq_le_sq_sum {x : (ℝ × ℝ) × ℂ} (hx : IsComplexPosDef2 x) :
    ‖x.2‖ ^ 2 ≤ x.1.1 ^ 2 + x.1.2 ^ 2 := by
  have hx' := (isComplexPosDef2_def x).mp hx
  nlinarith [hx'.2.2, sq_nonneg (x.1.1 - x.1.2), sq_nonneg x.1.1, sq_nonneg x.1.2]

/-- Integrability of $\lVert z_{12} \rVert^2$ under `complexWishart2Measure L S`. -/
theorem integrable_norm_sq_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ ‖x.2‖ ^ 2) (complexWishart2Measure L S) :=
  integrable_of_cone_le_sq_sum hL hS (by fun_prop) fun x hx ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cone_norm_sq_le_sq_sum hx
/-- Integrability of $z_{11} z_{22}$ under `complexWishart2Measure L S`. -/
theorem integrable_fst_mul_snd_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.1.1 * x.1.2) (complexWishart2Measure L S) :=
  integrable_of_cone_le_sq_sum hL hS (by fun_prop) fun x hx ↦ by
    have hx' := (isComplexPosDef2_def x).mp hx
    rw [Real.norm_of_nonneg (mul_pos hx'.1 hx'.2.1).le]
    nlinarith [sq_nonneg (x.1.1 - x.1.2), sq_nonneg x.1.1, sq_nonneg x.1.2]
/-- Integrability of $z_{12}^2$ under `complexWishart2Measure L S`. -/
theorem integrable_sq_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.2 ^ 2) (complexWishart2Measure L S) :=
  integrable_of_cone_le_sq_sum hL hS (by fun_prop) fun x hx ↦ by
    rw [norm_pow]; exact cone_norm_sq_le_sq_sum hx
/-- Integrability of $z_{11} z_{12}$ under `complexWishart2Measure L S`. -/
theorem integrable_fst_mul_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ (x.1.1 : ℂ) * x.2) (complexWishart2Measure L S) :=
  integrable_of_cone_le_sq_sum hL hS (by fun_prop) fun x hx ↦ by
    have hx' := (isComplexPosDef2_def x).mp hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx'.1.le]
    nlinarith [cone_norm_sq_le_sq_sum hx, sq_nonneg (x.1.1 - ‖x.2‖), sq_nonneg x.1.2]
/-- Integrability of $z_{22} z_{12}$ under `complexWishart2Measure L S`. -/
theorem integrable_snd_mul_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    Integrable (fun x : (ℝ × ℝ) × ℂ ↦ (x.1.2 : ℂ) * x.2) (complexWishart2Measure L S) :=
  integrable_of_cone_le_sq_sum hL hS (by fun_prop) fun x hx ↦ by
    have hx' := (isComplexPosDef2_def x).mp hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx'.2.1.le]
    nlinarith [cone_norm_sq_le_sq_sum hx, sq_nonneg (x.1.2 - ‖x.2‖), sq_nonneg x.1.1]

/-- Square-integrability of `wishart2CoordVec` under `complexWishart2Measure L S`. -/
theorem memLp_wishart2CoordVec_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp wishart2CoordVec 2 (complexWishart2Measure L S) := by
  rw [memLp_two_iff_integrable_sq_norm measurable_wishart2CoordVec.aestronglyMeasurable]
  simp_rw [norm_wishart2CoordVec_sq]
  exact ((integrable_sq_fst_complexWishart2Measure hL hS).add
    (integrable_sq_snd_complexWishart2Measure hL hS)).add
    (integrable_norm_sq_offDiag_complexWishart2Measure hL hS)
/-- Square-integrability of `wishart2CoordVec` under `scaledComplexWishart2Measure L S`. -/
theorem memLp_wishart2CoordVec_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp wishart2CoordVec 2 (scaledComplexWishart2Measure L S) := by
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS]
  exact memLp_wishart2CoordVec_complexWishart2Measure hL
    (posDef_real_smul (inv_pos.mpr (by linarith)) hS)
/-- Square-integrability of $z_{11}$ under `scaledComplexWishart2Measure L S`. -/
theorem memLp_fst_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp (fun x : (ℝ × ℝ) × ℂ ↦ x.1.1) 2 (scaledComplexWishart2Measure L S) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS]
  simp_rw [Real.norm_eq_abs, sq_abs]
  exact integrable_sq_fst_complexWishart2Measure hL
    (posDef_real_smul (inv_pos.mpr (by linarith)) hS)
/-- Square-integrability of $z_{22}$ under `scaledComplexWishart2Measure L S`. -/
theorem memLp_snd_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp (fun x : (ℝ × ℝ) × ℂ ↦ x.1.2) 2 (scaledComplexWishart2Measure L S) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS]
  simp_rw [Real.norm_eq_abs, sq_abs]
  exact integrable_sq_snd_complexWishart2Measure hL
    (posDef_real_smul (inv_pos.mpr (by linarith)) hS)
/-- Square-integrability of $z_{12}$ under `scaledComplexWishart2Measure L S`. -/
theorem memLp_offDiag_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp (fun x : (ℝ × ℝ) × ℂ ↦ x.2) 2 (scaledComplexWishart2Measure L S) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop),
    scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS]
  exact integrable_norm_sq_offDiag_complexWishart2Measure hL
    (posDef_real_smul (inv_pos.mpr (by linarith)) hS)
/-- Square-integrability of $\mathrm{Re}\,z_{12}$ under `scaledComplexWishart2Measure L S`. -/
theorem memLp_offDiag_re_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp (fun x : (ℝ × ℝ) × ℂ ↦ x.2.re) 2 (scaledComplexWishart2Measure L S) := by
  have h := Complex.reCLM.comp_memLp' (memLp_offDiag_scaledComplexWishart2Measure hL hS); exact h
/-- Square-integrability of $\mathrm{Im}\,z_{12}$ under `scaledComplexWishart2Measure L S`. -/
theorem memLp_offDiag_im_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    MemLp (fun x : (ℝ × ℝ) × ℂ ↦ x.2.im) 2 (scaledComplexWishart2Measure L S) := by
  have h := Complex.imCLM.comp_memLp' (memLp_offDiag_scaledComplexWishart2Measure hL hS); exact h

/-- First diagonal expectation $\int z_{11}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\mathrm{Re}\,S_{00}$. -/
theorem integral_fst_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.1 ∂scaledComplexWishart2Measure L S = (S 0 0).re := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_complexWishart2Measure_eq]
  simp_rw [smul_eq_mul, mul_comm (complexWishart2PDFReal _ _ _)]
  rw [integral_fst_complexWishart2PDFReal hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply, mul_inv_cancel_left₀ hLpos.ne']
/-- Second diagonal expectation $\int z_{22}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\mathrm{Re}\,S_{11}$. -/
theorem integral_snd_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.2 ∂scaledComplexWishart2Measure L S = (S 1 1).re := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_complexWishart2Measure_eq]
  simp_rw [smul_eq_mul, mul_comm (complexWishart2PDFReal _ _ _)]
  rw [integral_snd_complexWishart2PDFReal hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply, mul_inv_cancel_left₀ hLpos.ne']
/-- Off-diagonal expectation $\int z_{12}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) = S_{01}$. -/
theorem integral_offDiag_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.2 ∂scaledComplexWishart2Measure L S = S 0 1 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_complexWishart2Measure_eq]; simp_rw [Complex.real_smul]
  rw [integral_offDiag_complexWishart2PDFReal hL (posDef_real_smul (inv_pos.mpr hLpos) hS)]
  simp only [Matrix.smul_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hLpos.ne', Complex.ofReal_one, one_mul]
/-- Real-part off-diagonal expectation
$\int \mathrm{Re}\,z_{12}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) = \mathrm{Re}\,S_{01}$. -/
theorem integral_offDiag_re_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.2.re ∂scaledComplexWishart2Measure L S = (S 0 1).re := by
  have := isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  have hint := (memLp_offDiag_scaledComplexWishart2Measure hL hS).integrable one_le_two
  simpa only [RCLike.re_eq_complex_re] using (integral_re hint).trans
    (congrArg RCLike.re (integral_offDiag_scaledComplexWishart2Measure hL hS))
/-- Imaginary-part off-diagonal expectation
$\int \mathrm{Im}\,z_{12}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) = \mathrm{Im}\,S_{01}$. -/
theorem integral_offDiag_im_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.2.im ∂scaledComplexWishart2Measure L S = (S 0 1).im := by
  have := isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  have hint := (memLp_offDiag_scaledComplexWishart2Measure hL hS).integrable one_le_two
  simpa only [RCLike.im_eq_complex_im] using (integral_im hint).trans
    (congrArg RCLike.im (integral_offDiag_scaledComplexWishart2Measure hL hS))
/-- Four-dimensional real vector expectation of `wishart2CoordVec` under
`scaledComplexWishart2Measure L S`. -/
theorem integral_wishart2CoordVec_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, wishart2CoordVec x ∂scaledComplexWishart2Measure L S =
      toLp 2 ![(S 0 0).re, (S 1 1).re, (S 0 1).re, (S 0 1).im] := by
  have := isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  have hint := (memLp_wishart2CoordVec_scaledComplexWishart2Measure hL hS).integrable one_le_two
  refine PiLp.ext fun i ↦ ?_
  have hp := ((EuclideanSpace.proj i).integral_comp_comm hint).symm
  simp only [EuclideanSpace.coe_proj] at hp
  fin_cases i
  · exact hp.trans (integral_fst_scaledComplexWishart2Measure hL hS)
  · exact hp.trans (integral_snd_scaledComplexWishart2Measure hL hS)
  · exact hp.trans (integral_offDiag_re_scaledComplexWishart2Measure hL hS)
  · exact hp.trans (integral_offDiag_im_scaledComplexWishart2Measure hL hS)

/-- Off-diagonal squared-modulus moment $\int \lVert z_{12}\rVert^2\,d\mathcal{W}_2(L, S) =
L\,\mathrm{Re}\,S_{00}\,\mathrm{Re}\,S_{11} + L^2\lVert S_{01}\rVert^2$. -/
theorem integral_norm_sq_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, ‖x.2‖ ^ 2 ∂complexWishart2Measure L S =
      L * (S 0 0).re * (S 1 1).re + L ^ 2 * ‖S 0 1‖ ^ 2 := by
  let s := coordsOf S; obtain ⟨hs, ha, hd⟩ := coordsOf_posDef hS
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L + 1 := by linarith
  rw [integral_marginal_posDef hL hS (g := fun _ z₁₂ ↦ ‖z₁₂‖ ^ 2)
    (integrable_norm_sq_offDiag_complexWishart2Measure hL hS)]
  have hcongr : EqOn
      (fun z₁₁ : ℝ ↦ (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) •
        ∫ z₁₂ : ℂ, exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) •
          ‖z₁₂‖ ^ 2)
      (fun z₁₁ : ℝ ↦ wishart2K L s * (π * det2 s ^ 2 / s.1.1 ^ 2) *
          (z₁₁ ^ ((L + 1) - 1) * exp (-(s.1.1⁻¹ * z₁₁))) +
        ‖s.2‖ ^ 2 * (wishart2K L s * (π * det2 s / s.1.1 ^ 3) *
          (z₁₁ ^ ((L + 2) - 1) * exp (-(s.1.1⁻¹ * z₁₁))))) (Ioi 0) := fun z₁₁ hz ↦ by
    have hz' : 0 < z₁₁ := hz; simp only [smul_eq_mul]
    rw [integral_norm_sq_mul_complex_gaussian (div_pos ha (mul_pos hd hz'))
        (((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hz'.le ha.le), mul_pow,
      show π / (s.1.1 / (det2 s * z₁₁)) ^ 2 = π * det2 s ^ 2 / s.1.1 ^ 2 * z₁₁ ^ 2 by
        field_simp [ha.ne', hd.ne', hz'.ne'],
      show π / (s.1.1 / (det2 s * z₁₁)) * ((z₁₁ / s.1.1) ^ 2 * ‖s.2‖ ^ 2) =
        π * det2 s * ‖s.2‖ ^ 2 / s.1.1 ^ 3 * (z₁₁ ^ 2 * z₁₁) by
        field_simp [ha.ne', hd.ne', hz'.ne'], mul_add, div_eq_inv_mul z₁₁ s.1.1]
    have hp1 : z₁₁ ^ (L - 2) * z₁₁ ^ 2 = z₁₁ ^ ((L + 1) - 1) := by
      rw [← rpow_natCast z₁₁ 2, ← rpow_add hz']; congr 1; push_cast; ring
    have hp2 : z₁₁ ^ (L - 2) * (z₁₁ ^ 2 * z₁₁) = z₁₁ ^ ((L + 2) - 1) := by
      rw [← rpow_natCast z₁₁ 2, ← rpow_add_one hz'.ne', ← rpow_add hz']; congr 1; push_cast; ring
    rw [← hp1, ← hp2]; ring
  have hi1 : IntegrableOn (fun t : ℝ ↦ t ^ ((L + 1) - 1) * exp (-(s.1.1⁻¹ * t))) (Ioi 0) := by
    simpa [rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (by linarith : -1 < (L + 1) - 1) one_pos (inv_pos.mpr ha)
  have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ ((L + 2) - 1) * exp (-(s.1.1⁻¹ * t))) (Ioi 0) := by
    simpa [rpow_one, neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1)
      (by linarith : -1 < (L + 2) - 1) one_pos (inv_pos.mpr ha)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add (hi1.const_mul _) ((hi2.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul (‖s.2‖ ^ 2), integral_wishart2K_gamma_two hL hs,
    integral_rpow_mul_exp_neg_mul_Ioi hL1 (inv_pos.mpr ha), one_div, inv_inv,
    rpow_add_one ha.ne', Gamma_add_one hL0.ne',
    show wishart2K L s * (π * det2 s ^ 2 / s.1.1 ^ 2) * (s.1.1 ^ L * s.1.1 * (L * Gamma L)) =
      (wishart2K L s * (π * det2 s / s.1.1) * s.1.1 ^ L * Gamma L) * (L * det2 s) by
        field_simp [ha.ne'], wishart2K_cancel hL hs, one_mul]; dsimp only [det2, s]; ring

/-- Expected real determinant $\int \mathrm{Re}\det H(x)\,d\mathcal{W}_2(L, S) =
L(L - 1)\,\mathrm{Re}\det S$. -/
theorem integral_re_det_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, (hermitianFin2 x).det.re ∂complexWishart2Measure L S =
      L * (L - 1) * S.det.re := by
  have hL0 : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  have hLp1 : 1 < L + 1 := by linarith
  have hdetS : 0 < S.det.re := re_det_pos_of_posDef hS
  have hpt : ∀ x : (ℝ × ℝ) × ℂ, complexWishart2PDFReal L S x * (hermitianFin2 x).det.re =
      L * (L - 1) * S.det.re * complexWishart2PDFReal (L + 1) S x := fun x ↦ by
    by_cases hx : IsComplexPosDef2 x
    · have hdx := re_det_pos_of_posDef ((posDef_hermitianFin2_iff x).mpr hx)
      rw [complexWishart2PDFReal_of_posDef hL hS hx, complexWishart2PDFReal_of_posDef hLp1 hS hx,
        complexMultivariateGamma_two, complexMultivariateGamma_two, show L + 1 - 1 = L by ring,
        show L + 1 - 2 = (L - 2) + 1 by ring, rpow_add_one hdx.ne', rpow_add_one hdetS.ne',
        Gamma_add_one hL0.ne', ← show (L - 1) * Gamma (L - 1) = Gamma L by
          simpa [sub_add_cancel] using (Gamma_add_one hL1.ne').symm]
      field_simp [hdetS.ne', (rpow_pos_of_pos hdetS L).ne', pi_pos.ne',
        (Gamma_pos_of_pos hL1).ne', hL0.ne', hL1.ne']
    · rw [complexWishart2PDFReal_of_not_mem (fun h ↦ hx h.2.2),
        complexWishart2PDFReal_of_not_mem (fun h ↦ hx h.2.2), zero_mul, mul_zero]
  rw [integral_complexWishart2Measure_eq]; simp_rw [smul_eq_mul, hpt]
  rw [integral_const_mul, integral_complexWishart2PDFReal_eq_one hLp1 hS, mul_one]

/-- Diagonal cross-moment $\int z_{11} z_{22}\,d\mathcal{W}_2(L, S) =
L^2\,\mathrm{Re}\,S_{00}\,\mathrm{Re}\,S_{11} + L\lVert S_{01}\rVert^2$. -/
theorem integral_fst_mul_snd_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.1 * x.1.2 ∂complexWishart2Measure L S =
      L ^ 2 * (S 0 0).re * (S 1 1).re + L * ‖S 0 1‖ ^ 2 := by
  have hdet := integral_re_det_complexWishart2Measure hL hS; simp_rw [re_det_hermitianFin2] at hdet
  rw [integral_sub (integrable_fst_mul_snd_complexWishart2Measure hL hS)
      (integrable_norm_sq_offDiag_complexWishart2Measure hL hS),
    integral_norm_sq_offDiag_complexWishart2Measure hL hS,
    show S.det.re = (S 0 0).re * (S 1 1).re - ‖S 0 1‖ ^ 2 by
      conv_lhs => rw [eq_hermitianFin2_of_isHermitian hS.isHermitian, re_det_hermitianFin2]] at hdet
  linarith

/-- Complex pseudomoment $\int z_{12}^2\,d\mathcal{W}_2(L, S) = L(L + 1)\,S_{01}^2$. -/
theorem integral_sq_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.2 ^ 2 ∂complexWishart2Measure L S =
      (L * (L + 1) : ℂ) * S 0 1 ^ 2 := by
  let s := coordsOf S; obtain ⟨hs, ha, hd⟩ := coordsOf_posDef hS
  rw [integral_marginal_posDef hL hS (g := fun _ z₁₂ ↦ z₁₂ ^ 2)
    (integrable_sq_offDiag_complexWishart2Measure hL hS)]
  have hcongr : EqOn
      (fun z₁₁ : ℝ ↦ (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) •
        ∫ z₁₂ : ℂ, exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) •
          z₁₂ ^ 2)
      (fun z₁₁ : ℝ ↦ ((wishart2K L s * (π * det2 s / s.1.1 ^ 3) *
        (z₁₁ ^ ((L + 2) - 1) * exp (-(s.1.1⁻¹ * z₁₁))) : ℝ) : ℂ) * s.2 ^ 2) (Ioi 0) :=
    fun z₁₁ hz ↦ by
      have hz' : 0 < z₁₁ := hz; simp only [Complex.real_smul]
      rw [integral_sq_mul_complex_gaussian (div_pos ha (mul_pos hd hz'))
          (((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2),
        show π / (s.1.1 / (det2 s * z₁₁)) = π * det2 s / s.1.1 * z₁₁ by
          field_simp [ha.ne', hd.ne', hz'.ne'], mul_pow, ← Complex.ofReal_pow]
      simp only [← mul_assoc, ← Complex.ofReal_mul]; congr 2; rw [div_pow, div_eq_inv_mul z₁₁ s.1.1]
      have hp : z₁₁ ^ (L - 2) * z₁₁ * z₁₁ ^ 2 = z₁₁ ^ ((L + 2) - 1) := by
        rw [← rpow_add_one hz'.ne', ← rpow_natCast z₁₁ 2, ← rpow_add hz']; congr 1; push_cast; ring
      rw [← hp]; field_simp [ha.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, integral_complex_ofReal,
    integral_wishart2K_gamma_two hL hs]; dsimp only [s]; push_cast; ring

/-- Mixed diagonal/off-diagonal second moment $\int z_{11} z_{12}\,d\mathcal{W}_2(L, S) =
L(L + 1)(\mathrm{Re}\,S_{00})\,S_{01}$. -/
theorem integral_fst_mul_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, (x.1.1 : ℂ) * x.2 ∂complexWishart2Measure L S =
      (L * (L + 1) : ℂ) * (S 0 0).re * S 0 1 := by
  let s := coordsOf S; obtain ⟨hs, ha, hd⟩ := coordsOf_posDef hS
  rw [integral_marginal_posDef hL hS (g := fun z₁₁ z₁₂ ↦ (z₁₁ : ℂ) * z₁₂)
    (integrable_fst_mul_offDiag_complexWishart2Measure hL hS)]
  have hcongr : EqOn
      (fun z₁₁ : ℝ ↦ (wishart2K L s * z₁₁ ^ (L - 2) * exp (-(z₁₁ / s.1.1))) •
        ∫ z₁₂ : ℂ, exp (-(s.1.1 / (det2 s * z₁₁)) * ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) •
          ((z₁₁ : ℂ) * z₁₂))
      (fun z₁₁ : ℝ ↦ ((s.1.1 * (wishart2K L s * (π * det2 s / s.1.1 ^ 3) *
        (z₁₁ ^ ((L + 2) - 1) * exp (-(s.1.1⁻¹ * z₁₁)))) : ℝ) : ℂ) * s.2) (Ioi 0) :=
    fun z₁₁ hz ↦ by
      have hz' : 0 < z₁₁ := hz; simp only [Complex.real_smul]
      rw [show (fun z₁₂ : ℂ ↦ (exp (-(s.1.1 / (det2 s * z₁₁)) *
          ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) : ℂ) * ((z₁₁ : ℂ) * z₁₂)) =
          fun z₁₂ ↦ (z₁₁ : ℂ) * ((exp (-(s.1.1 / (det2 s * z₁₁)) *
            ‖z₁₂ - ((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2‖ ^ 2) : ℂ) * z₁₂) from funext fun _ ↦ by ring,
        integral_const_mul,
        integral_mul_complex_gaussian (div_pos ha (mul_pos hd hz'))
          (((z₁₁ / s.1.1 : ℝ) : ℂ) * s.2),
        show π / (s.1.1 / (det2 s * z₁₁)) = π * det2 s / s.1.1 * z₁₁ by
          field_simp [ha.ne', hd.ne', hz'.ne']]
      simp only [← mul_assoc, ← Complex.ofReal_mul]; congr 2; rw [div_eq_inv_mul z₁₁ s.1.1]
      have hp : z₁₁ ^ (L - 2) * z₁₁ * z₁₁ * z₁₁ = z₁₁ ^ ((L + 2) - 1) := by
        rw [← rpow_add_one hz'.ne', ← rpow_add_one hz'.ne', ← rpow_add_one hz'.ne']; congr 1; ring
      rw [← hp]; field_simp [ha.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, integral_complex_ofReal,
    integral_const_mul, integral_wishart2K_gamma_two hL hs]; dsimp only [s]; push_cast; ring

/-- Mixed second-diagonal/off-diagonal second moment $\int z_{22} z_{12}\,d\mathcal{W}_2(L, S) =
L(L + 1)(\mathrm{Re}\,S_{11})\,S_{01}$. -/
theorem integral_snd_mul_offDiag_complexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, (x.1.2 : ℂ) * x.2 ∂complexWishart2Measure L S =
      (L * (L + 1) : ℂ) * (S 1 1).re * S 0 1 := by
  let s : (ℝ × ℝ) × ℂ := (((S 0 0).re, (S 1 1).re), S 0 1)
  have hswap := integral_fst_mul_offDiag_complexWishart2Measure hL (posDef_swap_of_posDef hS)
  rw [integral_complexWishart2Measure_eq] at hswap ⊢
  rw [← measurePreserving_swapEquiv.integral_comp swapEquiv.measurableEmbedding] at hswap
  have hpt : (fun x : (ℝ × ℝ) × ℂ ↦
      complexWishart2PDFReal L (hermitianFin2 (swapEquiv s)) (swapEquiv x) •
        (((swapEquiv x).1.1 : ℂ) * (swapEquiv x).2)) =
      fun x ↦ star (complexWishart2PDFReal L S x • ((x.1.2 : ℂ) * x.2)) := funext fun x ↦ by
    conv_lhs => rw [complexWishart2PDFReal_swapEquiv]
    rw [← eq_hermitianFin2_of_isHermitian hS.isHermitian]; simp [swapEquiv_apply, Complex.real_smul]
  rw [hpt, RCLike.star_def, integral_conj] at hswap
  simpa [swapEquiv_apply, RCLike.star_def] using congr_arg star hswap

/-- Scaled second moment $\int z_{11}^2\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\frac{L + 1}{L}(\mathrm{Re}\,S_{00})^2$. -/
theorem integral_sq_fst_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.1 ^ 2 ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * (S 0 0).re ^ 2 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_sq_fst_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply]; field_simp [hLpos.ne']
/-- Scaled second moment $\int z_{22}^2\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\frac{L + 1}{L}(\mathrm{Re}\,S_{11})^2$. -/
theorem integral_sq_snd_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.2 ^ 2 ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * (S 1 1).re ^ 2 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_sq_snd_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply]; field_simp [hLpos.ne']
/-- Scaled diagonal cross-moment $\int z_{11} z_{22}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\mathrm{Re}\,S_{00}\,\mathrm{Re}\,S_{11} + \lVert S_{01}\rVert^2 / L$. -/
theorem integral_fst_mul_snd_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.1.1 * x.1.2 ∂scaledComplexWishart2Measure L S =
      (S 0 0).re * (S 1 1).re + ‖S 0 1‖ ^ 2 / L := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_fst_mul_snd_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply, re_smul_apply]
  simp only [Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]; field_simp [hLpos.ne']
/-- Scaled off-diagonal squared-modulus moment
$\int \lVert z_{12}\rVert^2\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\mathrm{Re}\,S_{00}\,\mathrm{Re}\,S_{11} / L + \lVert S_{01}\rVert^2$. -/
theorem integral_norm_sq_offDiag_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, ‖x.2‖ ^ 2 ∂scaledComplexWishart2Measure L S =
      (S 0 0).re * (S 1 1).re / L + ‖S 0 1‖ ^ 2 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_norm_sq_offDiag_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply, re_smul_apply]
  simp only [Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le)]; field_simp [hLpos.ne']
/-- Scaled complex pseudomoment $\int z_{12}^2\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\frac{L + 1}{L}\,S_{01}^2$. -/
theorem integral_sq_offDiag_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, x.2 ^ 2 ∂scaledComplexWishart2Measure L S =
      (((L + 1) / L : ℝ) : ℂ) * S 0 1 ^ 2 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_sq_offDiag_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS)]
  simp only [Matrix.smul_apply, Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hLpos.ne']
/-- Scaled mixed diagonal/off-diagonal moment
$\int z_{11} z_{12}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\frac{L + 1}{L}(\mathrm{Re}\,S_{00})\,S_{01}$. -/
theorem integral_fst_mul_offDiag_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, (x.1.1 : ℂ) * x.2 ∂scaledComplexWishart2Measure L S =
      (((L + 1) / L : ℝ) : ℂ) * (S 0 0).re * S 0 1 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_fst_mul_offDiag_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply]; simp only [Matrix.smul_apply, Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hLpos.ne']
/-- Scaled mixed second-diagonal/off-diagonal moment
$\int z_{22} z_{12}\,d\mathcal{W}_2^{\mathrm{sc}}(L, S) =
\frac{L + 1}{L}(\mathrm{Re}\,S_{11})\,S_{01}$. -/
theorem integral_snd_mul_offDiag_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    ∫ x : (ℝ × ℝ) × ℂ, (x.1.2 : ℂ) * x.2 ∂scaledComplexWishart2Measure L S =
      (((L + 1) / L : ℝ) : ℂ) * (S 1 1).re * S 0 1 := by
  have hLpos : 0 < L := by linarith
  rw [scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS,
    integral_snd_mul_offDiag_complexWishart2Measure hL (posDef_real_smul (inv_pos.mpr hLpos) hS),
    re_smul_apply]; simp only [Matrix.smul_apply, Complex.real_smul]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hLpos.ne']

/-! ### Section 5: Explicit $4 \times 4$ Real Covariance Matrix and `TauCeti.covMatrix` Bridge -/

/-- Explicit $4 \times 4$ real covariance matrix of
$(z_{11}, z_{22}, \mathrm{Re}\,z_{12}, \mathrm{Im}\,z_{12})$ under
`scaledComplexWishart2Measure L S`. -/
noncomputable def scaledComplexWishart2CovMatrix (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let s₁ := (S 0 0).re; let s₂ := (S 1 1).re; let u := (S 0 1).re; let v := (S 0 1).im
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => s₁ ^ 2 / L | 0, 1 | 1, 0 => (u ^ 2 + v ^ 2) / L
    | 0, 2 | 2, 0 => s₁ * u / L | 0, 3 | 3, 0 => s₁ * v / L
    | 1, 1 => s₂ ^ 2 / L | 1, 2 | 2, 1 => s₂ * u / L | 1, 3 | 3, 1 => s₂ * v / L
    | 2, 2 => (s₁ * s₂ + u ^ 2 - v ^ 2) / (2 * L) | 2, 3 | 3, 2 => u * v / L
    | _, _ => (s₁ * s₂ - u ^ 2 + v ^ 2) / (2 * L)
lemma scaledComplexWishart2CovMatrix_def (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    scaledComplexWishart2CovMatrix L S =
      let s₁ := (S 0 0).re; let s₂ := (S 1 1).re; let u := (S 0 1).re; let v := (S 0 1).im
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => s₁ ^ 2 / L | 0, 1 | 1, 0 => (u ^ 2 + v ^ 2) / L
        | 0, 2 | 2, 0 => s₁ * u / L | 0, 3 | 3, 0 => s₁ * v / L
        | 1, 1 => s₂ ^ 2 / L | 1, 2 | 2, 1 => s₂ * u / L | 1, 3 | 3, 1 => s₂ * v / L
        | 2, 2 => (s₁ * s₂ + u ^ 2 - v ^ 2) / (2 * L) | 2, 3 | 3, 2 => u * v / L
        | _, _ => (s₁ * s₂ - u ^ 2 + v ^ 2) / (2 * L) := rfl
section CovMatrixApply
variable (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_0_0 :
    scaledComplexWishart2CovMatrix L S 0 0 = (S 0 0).re ^ 2 / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_0_1 :
    scaledComplexWishart2CovMatrix L S 0 1 = ((S 0 1).re ^ 2 + (S 0 1).im ^ 2) / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_1_0 :
    scaledComplexWishart2CovMatrix L S 1 0 = ((S 0 1).re ^ 2 + (S 0 1).im ^ 2) / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_0_2 :
    scaledComplexWishart2CovMatrix L S 0 2 = (S 0 0).re * (S 0 1).re / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_2_0 :
    scaledComplexWishart2CovMatrix L S 2 0 = (S 0 0).re * (S 0 1).re / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_0_3 :
    scaledComplexWishart2CovMatrix L S 0 3 = (S 0 0).re * (S 0 1).im / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_3_0 :
    scaledComplexWishart2CovMatrix L S 3 0 = (S 0 0).re * (S 0 1).im / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_1_1 :
    scaledComplexWishart2CovMatrix L S 1 1 = (S 1 1).re ^ 2 / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_1_2 :
    scaledComplexWishart2CovMatrix L S 1 2 = (S 1 1).re * (S 0 1).re / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_2_1 :
    scaledComplexWishart2CovMatrix L S 2 1 = (S 1 1).re * (S 0 1).re / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_1_3 :
    scaledComplexWishart2CovMatrix L S 1 3 = (S 1 1).re * (S 0 1).im / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_3_1 :
    scaledComplexWishart2CovMatrix L S 3 1 = (S 1 1).re * (S 0 1).im / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_2_2 :
    scaledComplexWishart2CovMatrix L S 2 2 =
      ((S 0 0).re * (S 1 1).re + (S 0 1).re ^ 2 - (S 0 1).im ^ 2) / (2 * L) := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_2_3 :
    scaledComplexWishart2CovMatrix L S 2 3 = (S 0 1).re * (S 0 1).im / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_3_2 :
    scaledComplexWishart2CovMatrix L S 3 2 = (S 0 1).re * (S 0 1).im / L := rfl
@[simp, grind =] lemma scaledComplexWishart2CovMatrix_apply_3_3 :
    scaledComplexWishart2CovMatrix L S 3 3 =
      ((S 0 0).re * (S 1 1).re - (S 0 1).re ^ 2 + (S 0 1).im ^ 2) / (2 * L) := rfl
end CovMatrixApply

/-- Symmetry of `scaledComplexWishart2CovMatrix L S`. -/
theorem isSymm_scaledComplexWishart2CovMatrix (L : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (scaledComplexWishart2CovMatrix L S).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Positive definiteness of `scaledComplexWishart2CovMatrix L S` for $L > 0$ and $S \succ 0$. -/
theorem posDef_scaledComplexWishart2CovMatrix {L : ℝ} (hL : 0 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (scaledComplexWishart2CovMatrix L S).PosDef := by
  have hs := (isComplexPosDef2_def _).mp
    ((posDef_hermitianFin2_iff (((S 0 0).re, (S 1 1).re), S 0 1)).mp
      (eq_hermitianFin2_of_isHermitian hS.isHermitian ▸ hS))
  set s₁ := (S 0 0).re; set s₂ := (S 1 1).re; set u := (S 0 1).re; set v := (S 0 1).im
  have hs₁ : 0 < s₁ := hs.1
  have hD : 0 < s₁ * s₂ - u ^ 2 - v ^ 2 := by
    have hn : ‖S 0 1‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith [hs.2.2]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.isHermitian_iff_isSymm).mpr (isSymm_scaledComplexWishart2CovMatrix L S)) fun w hw ↦ ?_
  set D := s₁ * s₂ - u ^ 2 - v ^ 2
  set A := (s₁ * w 0 + (u ^ 2 + v ^ 2) / s₁ * w 1 + u * w 2 + v * w 3) ^ 2
  set B := D / 2 * (w 2 + 2 * u / s₁ * w 1) ^ 2; set C := D / 2 * (w 3 + 2 * v / s₁ * w 1) ^ 2
  set E := D ^ 2 / s₁ ^ 2 * w 1 ^ 2
  have hA : 0 ≤ A := sq_nonneg _; have hE : 0 ≤ E := mul_nonneg (by positivity) (sq_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hD.le zero_le_two) (sq_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hD.le zero_le_two) (sq_nonneg _)
  have hqf : star w ⬝ᵥ (scaledComplexWishart2CovMatrix L S *ᵥ w) = L⁻¹ * (A + B + C + E) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply, RCLike.star_def,
      conj_trivial]
    change w 0 * ((s₁ ^ 2 / L) * w 0 + ((u ^ 2 + v ^ 2) / L) * w 1 +
          (s₁ * u / L) * w 2 + (s₁ * v / L) * w 3) +
        w 1 * (((u ^ 2 + v ^ 2) / L) * w 0 + (s₂ ^ 2 / L) * w 1 +
          (s₂ * u / L) * w 2 + (s₂ * v / L) * w 3) +
        w 2 * ((s₁ * u / L) * w 0 + (s₂ * u / L) * w 1 +
          ((s₁ * s₂ + u ^ 2 - v ^ 2) / (2 * L)) * w 2 + (u * v / L) * w 3) +
        w 3 * ((s₁ * v / L) * w 0 + (s₂ * v / L) * w 1 + (u * v / L) * w 2 +
          ((s₁ * s₂ - u ^ 2 + v ^ 2) / (2 * L)) * w 3) = _
    dsimp only [A, B, C, E, D]; field_simp [hL.ne', hs₁.ne']; ring
  rw [hqf]; refine mul_pos (inv_pos.mpr hL) (lt_of_le_of_ne (by linarith) fun hzero ↦ hw ?_)
  have hE0 : E = 0 := by linarith
  have hB0 : B = 0 := by linarith
  have hC0 : C = 0 := by linarith
  have hA0 : A = 0 := by linarith
  have hw1 : w 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hE0).resolve_left
    (div_pos (pow_pos hD 2) (pow_pos hs₁ 2)).ne')
  have hw2 : w 2 = 0 := by
    simpa [hw1] using sq_eq_zero_iff.mp ((mul_eq_zero.mp hB0).resolve_left
      (div_pos hD zero_lt_two).ne')
  have hw3 : w 3 = 0 := by
    simpa [hw1] using sq_eq_zero_iff.mp ((mul_eq_zero.mp hC0).resolve_left
      (div_pos hD zero_lt_two).ne')
  have hw0 : w 0 = 0 := by
    have h := sq_eq_zero_iff.mp hA0; simp only [hw1, hw2, hw3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hs₁.ne'
  ext i; fin_cases i <;> assumption

/-- Positive semidefiniteness of `scaledComplexWishart2CovMatrix L S` for $L \ge 0$ and
$S \succ 0$. -/
theorem posSemidef_scaledComplexWishart2CovMatrix {L : ℝ} (hL : 0 ≤ L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    (scaledComplexWishart2CovMatrix L S).PosSemidef := by
  rcases hL.eq_or_lt with rfl | hLpos
  · rw [show scaledComplexWishart2CovMatrix 0 S = 0 by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact Matrix.PosSemidef.zero
  · exact (posDef_scaledComplexWishart2CovMatrix hLpos hS).posSemidef

/-- Exact identification of `TauCeti.covMatrix ((scaledComplexWishart2Measure L S).map
wishart2CoordVec)` with `scaledComplexWishart2CovMatrix L S` for $L > 1$ and $S \succ 0$. -/
theorem covMatrix_map_wishart2CoordVec_scaledComplexWishart2Measure {L : ℝ} (hL : 1 < L)
    {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.PosDef) :
    TauCeti.covMatrix ((scaledComplexWishart2Measure L S).map wishart2CoordVec) =
      scaledComplexWishart2CovMatrix L S := by
  have hprob := isProbabilityMeasure_scaledComplexWishart2Measure hL hS
  have hLpos : 0 < L := by linarith
  have hvec := memLp_wishart2CoordVec_scaledComplexWishart2Measure hL hS
  have hm0 := memLp_fst_scaledComplexWishart2Measure hL hS
  have hm1 := memLp_snd_scaledComplexWishart2Measure hL hS
  have hm2 := memLp_offDiag_re_scaledComplexWishart2Measure hL hS
  have hm3 := memLp_offDiag_im_scaledComplexWishart2Measure hL hS
  have he0 := integral_fst_scaledComplexWishart2Measure hL hS
  have he1 := integral_snd_scaledComplexWishart2Measure hL hS
  have he2 := integral_offDiag_re_scaledComplexWishart2Measure hL hS
  have he3 := integral_offDiag_im_scaledComplexWishart2Measure hL hS
  have hLpS := posDef_real_smul (inv_pos.mpr hLpos) hS
  have hmeas := (scaledComplexWishart2Measure_eq_complexWishart2Measure hL hS).symm
  have hint_z2 : Integrable (fun x : (ℝ × ℝ) × ℂ ↦ x.2 ^ 2) (scaledComplexWishart2Measure L S) :=
    hmeas ▸ integrable_sq_offDiag_complexWishart2Measure hL hLpS
  have hint_0z : Integrable (fun x : (ℝ × ℝ) × ℂ ↦ (x.1.1 : ℂ) * x.2)
      (scaledComplexWishart2Measure L S) :=
    hmeas ▸ integrable_fst_mul_offDiag_complexWishart2Measure hL hLpS
  have hint_1z : Integrable (fun x : (ℝ × ℝ) × ℂ ↦ (x.1.2 : ℂ) * x.2)
      (scaledComplexWishart2Measure L S) :=
    hmeas ▸ integrable_snd_mul_offDiag_complexWishart2Measure hL hLpS
  have hre_sq_sub : ∫ x, (x.2.re ^ 2 - x.2.im ^ 2) ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * ((S 0 1).re ^ 2 - (S 0 1).im ^ 2) := by
    have h := (integral_re hint_z2).trans
      (congrArg RCLike.re (integral_sq_offDiag_scaledComplexWishart2Measure hL hS))
    simpa only [RCLike.re_eq_complex_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using h
  have hre_sq_add : ∫ x, (x.2.re ^ 2 + x.2.im ^ 2) ∂scaledComplexWishart2Measure L S =
      (S 0 0).re * (S 1 1).re / L + ((S 0 1).re ^ 2 + (S 0 1).im ^ 2) := by
    simpa only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] using
      integral_norm_sq_offDiag_scaledComplexWishart2Measure hL hS
  have him_z2 : ∫ x, x.2.re * x.2.im ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * ((S 0 1).re * (S 0 1).im) := by
    have h := (integral_im hint_z2).trans
      (congrArg RCLike.im (integral_sq_offDiag_scaledComplexWishart2Measure hL hS))
    simp only [RCLike.im_eq_complex_im, sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] at h
    have h2 : ∫ x, (x.2.re * x.2.im + x.2.im * x.2.re) ∂scaledComplexWishart2Measure L S =
        2 * ∫ x, x.2.re * x.2.im ∂scaledComplexWishart2Measure L S := by
      rw [← integral_const_mul]; congr with x; ring
    rw [h2] at h; linarith
  have h02 : ∫ x, x.1.1 * x.2.re ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * (S 0 0).re * (S 0 1).re := by
    have h := (integral_re hint_0z).trans
      (congrArg RCLike.re (integral_fst_mul_offDiag_scaledComplexWishart2Measure hL hS))
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h; exact h
  have h03 : ∫ x, x.1.1 * x.2.im ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * (S 0 0).re * (S 0 1).im := by
    have h := (integral_im hint_0z).trans
      (congrArg RCLike.im (integral_fst_mul_offDiag_scaledComplexWishart2Measure hL hS))
    simp only [RCLike.im_eq_complex_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h; exact h
  have h12 : ∫ x, x.1.2 * x.2.re ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * (S 1 1).re * (S 0 1).re := by
    have h := (integral_re hint_1z).trans
      (congrArg RCLike.re (integral_snd_mul_offDiag_scaledComplexWishart2Measure hL hS))
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h; exact h
  have h13 : ∫ x, x.1.2 * x.2.im ∂scaledComplexWishart2Measure L S =
      (L + 1) / L * (S 1 1).re * (S 0 1).im := by
    have h := (integral_im hint_1z).trans
      (congrArg RCLike.im (integral_snd_mul_offDiag_scaledComplexWishart2Measure hL hS))
    simp only [RCLike.im_eq_complex_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at h; exact h
  have hnorm01 : ‖S 0 1‖ ^ 2 = (S 0 1).re ^ 2 + (S 0 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [integral_sub hm2.integrable_sq hm3.integrable_sq] at hre_sq_sub
  rw [integral_add hm2.integrable_sq hm3.integrable_sq] at hre_sq_add
  have h22 : ∫ x, x.2.re ^ 2 ∂scaledComplexWishart2Measure L S =
      (S 0 1).re ^ 2 + ((S 0 0).re * (S 1 1).re + (S 0 1).re ^ 2 - (S 0 1).im ^ 2) / (2 * L) := by
    have : 2 * ∫ x, x.2.re ^ 2 ∂scaledComplexWishart2Measure L S =
        ((S 0 0).re * (S 1 1).re / L + ((S 0 1).re ^ 2 + (S 0 1).im ^ 2)) +
        (L + 1) / L * ((S 0 1).re ^ 2 - (S 0 1).im ^ 2) := by linarith
    calc ∫ x, x.2.re ^ 2 ∂scaledComplexWishart2Measure L S =
          (2 * ∫ x, x.2.re ^ 2 ∂scaledComplexWishart2Measure L S) / 2 := by ring
      _ = _ := by rw [this]; field_simp [hLpos.ne']; ring
  have h33 : ∫ x, x.2.im ^ 2 ∂scaledComplexWishart2Measure L S =
      (S 0 1).im ^ 2 + ((S 0 0).re * (S 1 1).re - (S 0 1).re ^ 2 + (S 0 1).im ^ 2) / (2 * L) := by
    have : 2 * ∫ x, x.2.im ^ 2 ∂scaledComplexWishart2Measure L S =
        ((S 0 0).re * (S 1 1).re / L + ((S 0 1).re ^ 2 + (S 0 1).im ^ 2)) -
        (L + 1) / L * ((S 0 1).re ^ 2 - (S 0 1).im ^ 2) := by linarith
    calc ∫ x, x.2.im ^ 2 ∂scaledComplexWishart2Measure L S =
          (2 * ∫ x, x.2.im ^ 2 ∂scaledComplexWishart2Measure L S) / 2 := by ring
      _ = _ := by rw [this]; field_simp [hLpos.ne']; ring
  ext i j
  suffices ∀ a b : Fin 4, a ≤ b →
      TauCeti.covMatrix ((scaledComplexWishart2Measure L S).map wishart2CoordVec) a b =
        scaledComplexWishart2CovMatrix L S a b by
    rcases le_total i j with hij | hji
    · exact this i j hij
    · rw [TauCeti.covMatrix_apply_comm, this j i hji]
      exact (congr_fun (congr_fun (isSymm_scaledComplexWishart2CovMatrix L S) j) i).symm
  intro a b hab; rw [covMatrix_map_apply hvec a b]
  fin_cases a <;> fin_cases b
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.1, fun x : (ℝ × ℝ) × ℂ ↦ x.1.1; _] = (S 0 0).re ^ 2 / L
    rw [covariance_eq_sub hm0 hm0]; simp only [Pi.mul_apply, ← sq]
    rw [integral_sq_fst_scaledComplexWishart2Measure hL hS, he0]; field_simp [hLpos.ne']; ring
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.1, fun x : (ℝ × ℝ) × ℂ ↦ x.1.2; _] =
      ((S 0 1).re ^ 2 + (S 0 1).im ^ 2) / L
    rw [covariance_eq_sub hm0 hm1, Pi.mul_def,
      integral_fst_mul_snd_scaledComplexWishart2Measure hL hS, he0, he1, hnorm01]; ring
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.1, fun x : (ℝ × ℝ) × ℂ ↦ x.2.re; _] =
      (S 0 0).re * (S 0 1).re / L
    rw [covariance_eq_sub hm0 hm2, Pi.mul_def, h02, he0, he2]; field_simp [hLpos.ne']; ring
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.1, fun x : (ℝ × ℝ) × ℂ ↦ x.2.im; _] =
      (S 0 0).re * (S 0 1).im / L
    rw [covariance_eq_sub hm0 hm3, Pi.mul_def, h03, he0, he3]; field_simp [hLpos.ne']; ring
  · exact absurd hab (by decide)
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.2, fun x : (ℝ × ℝ) × ℂ ↦ x.1.2; _] = (S 1 1).re ^ 2 / L
    rw [covariance_eq_sub hm1 hm1]; simp only [Pi.mul_apply, ← sq]
    rw [integral_sq_snd_scaledComplexWishart2Measure hL hS, he1]; field_simp [hLpos.ne']; ring
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.2, fun x : (ℝ × ℝ) × ℂ ↦ x.2.re; _] =
      (S 1 1).re * (S 0 1).re / L
    rw [covariance_eq_sub hm1 hm2, Pi.mul_def, h12, he1, he2]; field_simp [hLpos.ne']; ring
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.1.2, fun x : (ℝ × ℝ) × ℂ ↦ x.2.im; _] =
      (S 1 1).re * (S 0 1).im / L
    rw [covariance_eq_sub hm1 hm3, Pi.mul_def, h13, he1, he3]; field_simp [hLpos.ne']; ring
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.2.re, fun x : (ℝ × ℝ) × ℂ ↦ x.2.re; _] =
      ((S 0 0).re * (S 1 1).re + (S 0 1).re ^ 2 - (S 0 1).im ^ 2) / (2 * L)
    rw [covariance_eq_sub hm2 hm2]; simp only [Pi.mul_apply, ← sq]; rw [h22, he2]; ring
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.2.re, fun x : (ℝ × ℝ) × ℂ ↦ x.2.im; _] =
      (S 0 1).re * (S 0 1).im / L
    rw [covariance_eq_sub hm2 hm3, Pi.mul_def, him_z2, he2, he3]; field_simp [hLpos.ne']; ring
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · change cov[fun x : (ℝ × ℝ) × ℂ ↦ x.2.im, fun x : (ℝ × ℝ) × ℂ ↦ x.2.im; _] =
      ((S 0 0).re * (S 1 1).re - (S 0 1).re ^ 2 + (S 0 1).im ^ 2) / (2 * L)
    rw [covariance_eq_sub hm3 hm3]; simp only [Pi.mul_apply, ← sq]; rw [h33, he3]; ring

/-- Explicit covariance entries for `S = corrCovMatrix2 σ₁₁ σ₂₂ ρc` ($\sigma_{11}, \sigma_{22}
\ge 0$). -/
theorem scaledComplexWishart2CovMatrix_corrCovMatrix2 {σ₁₁ σ₂₂ : ℝ} (h₁ : 0 ≤ σ₁₁)
    (h₂ : 0 ≤ σ₂₂) (L : ℝ) (ρc : ℂ) :
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 0 0 = σ₁₁ ^ 2 / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 1 1 = σ₂₂ ^ 2 / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 0 1 =
      σ₁₁ * σ₂₂ * ‖ρc‖ ^ 2 / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 0 2 =
      σ₁₁ * √(σ₁₁ * σ₂₂) * ρc.re / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 0 3 =
      σ₁₁ * √(σ₁₁ * σ₂₂) * ρc.im / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 1 2 =
      σ₂₂ * √(σ₁₁ * σ₂₂) * ρc.re / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 1 3 =
      σ₂₂ * √(σ₁₁ * σ₂₂) * ρc.im / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 2 2 =
      σ₁₁ * σ₂₂ * (1 + ρc.re ^ 2 - ρc.im ^ 2) / (2 * L) ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 3 3 =
      σ₁₁ * σ₂₂ * (1 - ρc.re ^ 2 + ρc.im ^ 2) / (2 * L) ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) 2 3 =
      σ₁₁ * σ₂₂ * ρc.re * ρc.im / L := by
  have hsq : √(σ₁₁ * σ₂₂) ^ 2 = σ₁₁ * σ₂₂ := sq_sqrt (mul_nonneg h₁ h₂)
  have hnorm : ρc.re ^ 2 + ρc.im ^ 2 = ‖ρc‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [scaledComplexWishart2CovMatrix_apply_0_0, scaledComplexWishart2CovMatrix_apply_1_1,
    scaledComplexWishart2CovMatrix_apply_0_1, scaledComplexWishart2CovMatrix_apply_0_2,
    scaledComplexWishart2CovMatrix_apply_0_3, scaledComplexWishart2CovMatrix_apply_1_2,
    scaledComplexWishart2CovMatrix_apply_1_3, scaledComplexWishart2CovMatrix_apply_2_2,
    scaledComplexWishart2CovMatrix_apply_3_3, scaledComplexWishart2CovMatrix_apply_2_3,
    corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one, corrCovMatrix2_apply_zero_one,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero,
    add_zero, mul_pow]
  refine ⟨trivial, trivial, by rw [hsq, ← mul_add, hnorm], by ring, by ring, by ring, by ring,
    by rw [hsq]; ring, by rw [hsq]; ring, by linear_combination ρc.re * ρc.im / L * hsq⟩

/-- Explicit covariance entries for unit-variance correlation matrices `corrCovMatrix2 1 1 ρc`. -/
theorem scaledComplexWishart2CovMatrix_corrCovMatrix2_one_one (L : ℝ) (ρc : ℂ) :
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 0 0 = 1 / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 1 1 = 1 / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 0 1 = ‖ρc‖ ^ 2 / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 0 2 = ρc.re / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 0 3 = ρc.im / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 1 2 = ρc.re / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 1 3 = ρc.im / L ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 2 2 =
      (1 + ρc.re ^ 2 - ρc.im ^ 2) / (2 * L) ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 3 3 =
      (1 - ρc.re ^ 2 + ρc.im ^ 2) / (2 * L) ∧
    scaledComplexWishart2CovMatrix L (corrCovMatrix2 1 1 ρc) 2 3 = ρc.re * ρc.im / L := by
  simpa using scaledComplexWishart2CovMatrix_corrCovMatrix2 zero_le_one zero_le_one L ρc

/-- `TauCeti.covMatrix` bridge specialized to `corrCovMatrix2 σ₁₁ σ₂₂ ρc` ($\sigma_{11}, \sigma_{22}
> 0$, $\lVert\rho_c\rVert < 1$, $L > 1$). -/
theorem covMatrix_map_wishart2CoordVec_corrCovMatrix2 {L σ₁₁ σ₂₂ : ℝ} (hL : 1 < L)
    (h₁ : 0 < σ₁₁) (h₂ : 0 < σ₂₂) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    TauCeti.covMatrix
      ((scaledComplexWishart2Measure L (corrCovMatrix2 σ₁₁ σ₂₂ ρc)).map wishart2CoordVec) =
      scaledComplexWishart2CovMatrix L (corrCovMatrix2 σ₁₁ σ₂₂ ρc) :=
  covMatrix_map_wishart2CoordVec_scaledComplexWishart2Measure hL
    ((posDef_corrCovMatrix2_iff σ₁₁ σ₂₂ ρc).mpr ⟨h₁, h₂, hρ⟩)

/-! ### Section 6: Active Non-Vacuity Witness -/

/-- Joint non-vacuity witness at $L = 2$ and $S = \Sigma(1, 1, 1 / 2)$ verifying probability
normalization, `MemLp wishart2CoordVec 2`, almost-sure `IsComplexPosDef2` cone support, positive
definiteness of the $4 \times 4$ covariance matrix, and exact coordinate variances and covariances
$\mathrm{Var}(z_{11}) = 1 / 2$, $\mathrm{Cov}(z_{11}, z_{22}) = 1 / 8$,
$\mathrm{Var}(\mathrm{Re}\,z_{12}) = 5 / 16$, and $\mathrm{Var}(\mathrm{Im}\,z_{12}) = 3 / 16$. -/
theorem exists_scaledComplexWishart2_moments_covMatrix_witness :
    let S := corrCovMatrix2 1 1 (1 / 2 : ℂ)
    let μ := scaledComplexWishart2Measure 2 S
    let C := TauCeti.covMatrix (μ.map wishart2CoordVec)
    IsProbabilityMeasure μ ∧
      MemLp wishart2CoordVec 2 μ ∧
      (∀ᵐ x ∂μ, IsComplexPosDef2 x) ∧
      C.PosDef ∧
      C 0 0 = 1 / 2 ∧
      C 0 1 = 1 / 8 ∧
      C 2 2 = 5 / 16 ∧
      C 3 3 = 3 / 16 := by
  have hL : (1 : ℝ) < 2 := by norm_num
  have hS : (corrCovMatrix2 1 1 (1 / 2 : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff 1 1 (1 / 2 : ℂ)).mpr ⟨zero_lt_one, zero_lt_one, by norm_num⟩
  have hC := covMatrix_map_wishart2CoordVec_scaledComplexWishart2Measure hL hS
  refine ⟨isProbabilityMeasure_scaledComplexWishart2Measure hL hS,
    memLp_wishart2CoordVec_scaledComplexWishart2Measure hL hS,
    ae_isComplexPosDef2_scaledComplexWishart2Measure 2 _,
    hC ▸ posDef_scaledComplexWishart2CovMatrix (by norm_num) hS, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hC]; norm_num [corrCovMatrix2_apply_zero_one]

end ProbabilityTheory

