module

public import PaperLib.Probability.RandomMatrix.VarianceProfileDyson.RowConcentration

import PaperLib.Probability.RandomMatrix.QuadraticForm
import PaperLib.Probability.SpikedSampleCovariance.ResolventAlgebra
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Leave-One-Out Approximation, Coupled Dyson Contraction, and Benchmarks

Non-asymptotic `O(n^{-1/2})` expectation-approximation bounds for variance-profile sample Gram
resolvents `Q_p(z) = Matrix.gramRightRes X z`, companion resolvents
`Q̃_n(z) = Matrix.gramLeftRes X z`, HLN diagonal resolvents `R_p(z) = hlnDiagResolvent γ X z`,
and bipartite Dyson solutions `(T_p(z), T̃_n(z))` on `ℂ₊`:

* Leave-one-column-out `L¹` and expectation bounds
  `ProbabilityTheory.integral_norm_gramRightRes_sub_hlnDiagResolventEntry_le` and
  `ProbabilityTheory.norm_integral_gramRightRes_sub_hlnDiagResolventEntry_le` with dimension-free
  constant `ProbabilityTheory.hlnApproxConst`.
* Coupled Herglotz-cone contraction on `ProbabilityTheory.hlnContractDomain d γMax` giving
  `ProbabilityTheory.norm_integral_gramRightRes_sub_dysonRightEntry_le`,
  `ProbabilityTheory.norm_integral_gramLeftRes_sub_dysonLeftEntry_le`,
  `ProbabilityTheory.norm_integral_hlnDiagResolventEntry_sub_dysonRightEntry_le`, and
  `ProbabilityTheory.norm_integral_trace_hlnDiagResolvent_sub_dysonRightSol_le` with
  dimension-free `ProbabilityTheory.dysonApproxConst`.
* Concrete zero-profile (`ProbabilityTheory.gramRightRes_zero_profile_eq_dysonRightSol`) and
  Rademacher Marchenko--Pastur
  (`ProbabilityTheory.rademacher_norm_integral_hlnDiagResolvent_sub_dyson_le`) benchmarks.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal

namespace ProbabilityTheory

section LocalHelpers

open scoped Matrix.Norms.L2Operator

private def vpRows {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (Y : Fin n → Fin p → ℝ) :
    Matrix (Fin n) (Fin p) ℂ :=
  Matrix.varianceProfileMul γ ((Matrix.of Y).map Complex.ofReal)

private lemma vpRows_eq {n p : ℕ} (γ Z : Matrix (Fin n) (Fin p) ℝ) :
    vpRows γ (fun i j ↦ Z i j) = Matrix.varianceProfileMul γ (Z.map Complex.ofReal) := by
  ext i j; simp [vpRows]

private lemma sampleGramLeft_eq_zeroColMat_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ)
    (j : Fin p) :
    Matrix.sampleGramLeft X =
      Matrix.sampleGramLeft (Matrix.of fun i k ↦ if k = j then 0 else X i k) +
        ((n : ℝ)⁻¹ : ℂ) • Matrix.vecMulVec (fun i ↦ X i j) (star (fun i ↦ X i j)) := by
  ext a b
  simp only [Matrix.sampleGramLeft_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase (a := j)
    (f := fun k ↦ (if k = j then (0 : ℂ) else X a k) * star (if k = j then (0 : ℂ) else X b k))
    _ (Finset.mem_univ j)]
  have hrest : (∑ k ∈ Finset.univ.erase j, (if k = j then (0 : ℂ) else X a k) *
        star (if k = j then (0 : ℂ) else X b k)) =
      ∑ k ∈ Finset.univ.erase j, X a k * star (X b k) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  simp only [↓reduceIte, zero_mul, zero_add, hrest, mul_add]; rw [add_comm]

private lemma sampleGramRight_eq_zeroRowMat_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ)
    (i : Fin n) :
    Matrix.sampleGramRight X =
      Matrix.sampleGramRight (Matrix.of fun l k ↦ if l = i then 0 else X l k) +
        ((n : ℝ)⁻¹ : ℂ) •
          Matrix.vecMulVec (fun k ↦ star (X i k)) (star (fun k ↦ star (X i k))) := by
  ext a b
  simp only [Matrix.sampleGramRight_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, star_star]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (a := i)
    (f := fun l ↦ star (if l = i then (0 : ℂ) else X l a) * (if l = i then (0 : ℂ) else X l b))
    _ (Finset.mem_univ i)]
  have hrest : (∑ l ∈ Finset.univ.erase i, star (if l = i then (0 : ℂ) else X l a) *
        (if l = i then (0 : ℂ) else X l b)) =
      ∑ l ∈ Finset.univ.erase i, star (X l a) * X l b :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Finset.ne_of_mem_erase hl]
  simp only [↓reduceIte, star_zero, zero_mul, zero_add, hrest, mul_add]; rw [add_comm]

private lemma l2_opNorm_diagonal_sq_le {m : ℕ} (w : Fin m → ℝ) {γMax : ℝ}
    (hw : ∀ k, |w k| ≤ γMax) :
    ‖Matrix.diagonal (fun k ↦ (((w k) ^ 2 : ℝ) : ℂ))‖ ≤ γMax ^ 2 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg γMax)).mpr fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hw k) 2

private lemma norm_trace_mul_inv_sub_le_of_rank {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {K : ℝ}
    (hM : ‖M‖ ≤ K) {S₁ S₂ : Matrix (Fin m) (Fin m) ℂ} (hS₁ : S₁.IsHermitian)
    (hS₂ : S₂.IsHermitian) {r : ℕ} (hr : (S₁ - S₂).rank ≤ r) {z : ℂ} (hz : 0 < z.im) :
    ‖(M * (S₁ - z • 1)⁻¹).trace - (M * (S₂ - z • 1)⁻¹).trace‖ ≤ (r : ℝ) * K / z.im := by
  have htr := Matrix.norm_trace_mul_inv_sub_smul_one_sub_le M hS₁ hS₂ hz.ne'
  rw [Matrix.l2_opNorm_toEuclideanCLM, abs_of_pos hz] at htr
  exact htr.trans ((mul_le_mul (Nat.cast_le.mpr hr) (div_le_div_of_nonneg_right hM hz.le)
    (by positivity) (Nat.cast_nonneg r)).trans_eq (by ring))

private lemma norm_neg_inv_sub_neg_inv_le {W₁ W₂ : ℂ} {y : ℝ} (hy : 0 < y)
    (h₁ : y ≤ W₁.im) (h₂ : y ≤ W₂.im) :
    ‖(-W₁⁻¹) - (-W₂⁻¹)‖ ≤ ‖W₁ - W₂‖ / y ^ 2 := by
  have hn₁ := h₁.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn₂ := h₂.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hne₁ : W₁ ≠ 0 := norm_pos_iff.mp (hy.trans_le hn₁)
  have hne₂ : W₂ ≠ 0 := norm_pos_iff.mp (hy.trans_le hn₂)
  rw [show (-W₁⁻¹) - (-W₂⁻¹) = (W₁ - W₂) / (W₁ * W₂) by field_simp [hne₁, hne₂]; ring,
    norm_div, norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hy)
    (by rw [sq]; exact mul_le_mul hn₁ hn₂ hy.le (hy.le.trans hn₁))

private lemma measurable_res_of_gram {m : ℕ} {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Fin m) (Fin m) ℂ} (hS : Measurable S) (z : ℂ) :
    Measurable (fun x ↦ (S x - z • 1)⁻¹) :=
  (by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    have heq : (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A⁻¹ i j) = fun A ↦ A.det⁻¹ * A.adjugate i j :=
      funext fun A ↦ by simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]; exact (continuous_id.matrix_det.measurable.inv).mul
      (Matrix.measurable_apply.comp continuous_id.matrix_adjugate.measurable) :
    Measurable fun A : Matrix (Fin m) (Fin m) ℂ ↦ A⁻¹).comp <|
    Measurable.of_eval_matrix _ fun _ _ ↦ by
      simp only [Matrix.sub_apply]; exact (Matrix.measurable_apply.comp hS).sub measurable_const

private lemma measurable_vpRows_entry {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (j : Fin p) : Measurable (fun Y : Fin n → Fin p → ℝ ↦ vpRows γ Y i j) := by
  rw [show (fun Y : Fin n → Fin p → ℝ ↦ vpRows γ Y i j) = fun Y ↦ (γ i j : ℂ) * (Y i j : ℂ)
    from funext fun Y ↦ by simp [vpRows]]
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply j).comp (measurable_pi_apply i)))

private lemma measurable_sampleGramRight_vpRows {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦ Matrix.sampleGramRight (vpRows γ Y)) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [Matrix.sampleGramRight_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
    (continuous_star.measurable.comp (measurable_vpRows_entry γ l a)).mul
      (measurable_vpRows_entry γ l b))

private lemma measurable_sampleGramLeft_vpRows {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ) :
    Measurable (fun Y : Fin n → Fin p → ℝ ↦ Matrix.sampleGramLeft (vpRows γ Y)) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [Matrix.sampleGramLeft_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_vpRows_entry γ a k).mul
      (continuous_star.measurable.comp (measurable_vpRows_entry γ b k)))

end LocalHelpers

section LeaveOneOutApprox

open scoped Matrix.Norms.L2Operator

private lemma norm_integral_le_sqrt_integral_norm_sq_local {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hvar := variance_nonneg (fun ω ↦ ‖f ω‖) P
  rw [variance_eq_sub hf.norm] at hvar
  exact Real.le_sqrt_of_sq_le (by simpa only [Pi.pow_apply, sub_nonneg] using hvar)

private lemma memLp_four_ofReal_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M4 : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M4) (i : Fin n) (k : Fin p) :
    MemLp (fun ω ↦ (Z ω i k : ℂ)) 4 P := by
  have haesm := Complex.continuous_ofReal.comp_aestronglyMeasurable
    (hZ.integrable_entry i k).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff haesm (by norm_num) (by norm_num)]
  refine (hZ.integrable_pow_four_entry i k).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

private lemma indepFun_filter_erase_slice {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M4 : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M4) (P0 : Fin n × Fin p → Prop) [DecidablePred P0]
    (emb : ι → Fin n × Fin p) (hdisj : ∀ k, ¬ P0 (emb k))
    (zeroMat : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (hzero : ∀ M a b, zeroMat M a b = if P0 (a, b) then M a b else 0) :
    IndepFun (fun ω ↦ zeroMat (Z ω)) (fun ω k ↦ (Z ω (emb k).1 (emb k).2 : ℂ)) P := by
  classical
  cases nonempty_fintype ι
  let S0 : Finset (Fin n × Fin p) := Finset.univ.filter P0
  let S1 : Finset (Fin n × Fin p) := Finset.image emb Finset.univ
  have hS : Disjoint S0 S1 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
    exact hdisj k (Finset.mem_filter.mp h1).2
  have hind := hZ.iIndepFun.indepFun_finset₀ S0 S1 hS (fun q ↦ hZ.aemeasurable_entry q.1 q.2)
  let φ0 : (S0 → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun u ↦ Matrix.of fun a b ↦
    if h : P0 (a, b) then u ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0
  let φ1 : (S1 → ℝ) → (ι → ℂ) := fun v k ↦
    (v ⟨emb k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩ : ℂ)
  have hφ0 : Measurable φ0 := measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
    dsimp only [φ0, Matrix.of_apply]; by_cases h : P0 (a, b)
    · simpa only [dite_eq_left, h, not_true_eq_false, IsEmpty.forall_iff] using
        (measurable_pi_apply (⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ : S0))
    · simp only [h, ↓reduceDIte]; exact measurable_const
  have hφ1 : Measurable φ1 := measurable_pi_iff.mpr fun _ ↦
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)
  have h0_eq : (fun ω ↦ zeroMat (Z ω)) = φ0 ∘ (fun ω (q : S0) ↦ Z ω q.1.1 q.1.2) := by
    funext ω; ext a b; rw [hzero]; dsimp only [Function.comp_apply, φ0, Matrix.of_apply]
    by_cases h : P0 (a, b) <;> simp [h]
  rw [h0_eq, show (fun ω k ↦ (Z ω (emb k).1 (emb k).2 : ℂ)) =
    φ1 ∘ (fun ω (q : S1) ↦ Z ω q.1.1 q.1.2) from rfl]
  exact hind.comp hφ0 hφ1

private lemma norm_inv_mul_l2_diag_approx_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} (hn : 0 < n)
    {x : Fin m → Ω → ℂ} (hx_indep : iIndepFun x P) (hx_mem : ∀ k, MemLp (x k) 4 P)
    (hx_mean : ∀ k, ∫ ω, x k ω ∂P = 0) (hx_var : ∀ k, ∫ ω, ‖x k ω‖ ^ 2 ∂P = 1)
    {M4 γMax : ℝ} (hx_m4 : ∀ k, ∫ ω, ‖x k ω‖ ^ 4 ∂P ≤ M4) (hM4 : 0 ≤ M4)
    {S S0 : Ω → Matrix (Fin m) (Fin m) ℂ} (hS_meas : AEMeasurable S P)
    (hS0_meas : AEMeasurable S0 P) (hS_herm : ∀ ω, (S ω).IsHermitian)
    (hS0_herm : ∀ ω, (S0 ω).IsHermitian) (hS0X : IndepFun S0 (fun ω k ↦ x k ω) P)
    (w : Fin m → ℝ) (hw : ∀ k, |w k| ≤ γMax) (hrank : ∀ ω, (S ω - S0 ω).rank ≤ 1)
    {z : ℂ} (hz : 0 < z.im) :
    let D2 : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ ((w k ^ 2 : ℝ) : ℂ)
    let y : Ω → Fin m → ℂ := fun ω k ↦ (w k : ℂ) * x k ω
    let diff : Ω → ℂ := fun ω ↦
      ((n : ℂ)⁻¹ * (star (y ω) ⬝ᵥ ((S0 ω - z • 1)⁻¹ *ᵥ y ω)) -
        (n : ℂ)⁻¹ * (D2 * (S ω - z • 1)⁻¹).trace)
    Integrable (fun ω ↦ ‖diff ω‖) P ∧
      ∫ ω, ‖diff ω‖ ∂P ≤
        (Real.sqrt (2 * M4 * (m : ℝ) / (n : ℝ)) + 1) * γMax ^ 2 / (Real.sqrt (n : ℝ) * z.im) := by
  intro D2 y diff
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun k ↦ (w k : ℂ)
  let M : Ω → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ D * (S0 ω - z • 1)⁻¹ * D
  have hD_clm : ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) D‖ ^ 2 ≤ γMax ^ 2 := by
    have hclm : ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) D‖ ≤ |γMax| := by
      rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg γMax)).mpr fun k ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (hw k).trans (le_abs_self γMax)
    simpa [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hclm 2
  have hres_meas : Measurable (fun A : Matrix (Fin m) (Fin m) ℂ ↦ D * (A - z • 1)⁻¹ * D) := by
    refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp
        (measurable_res_of_gram measurable_id z))).mul measurable_const
  have hM_meas : AEMeasurable M P := hres_meas.comp_aemeasurable hS0_meas
  have hMX : IndepFun M (fun ω k ↦ x k ω) P := hS0X.comp hres_meas measurable_id
  have hM_frob : ∀ᵐ ω ∂P,
      @norm (Matrix (Fin m) (Fin m) ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm (M ω) ^ 2 ≤
        γMax ^ 4 * (m : ℝ) / z.im ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    refine ae_of_all _ fun ω ↦ ?_
    have h1 := Matrix.frobenius_norm_mul_sq_le_mul_toEuclideanCLM_sq (D * (S0 ω - z • 1)⁻¹) D
    have h2 := Matrix.frobenius_norm_mul_sq_le_toEuclideanCLM_sq_mul D (S0 ω - z • 1)⁻¹
    have hW := (hS0_herm ω).frobenius_norm_inv_sub_smul_one_sq_le hz.ne'
    simp only [Fintype.card_fin] at hW
    calc ‖M ω‖ ^ 2
        ≤ (‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) D‖ ^ 2 * ‖(S0 ω - z • 1)⁻¹‖ ^ 2) *
            ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)) D‖ ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      _ ≤ (γMax ^ 2 * ((m : ℝ) / z.im ^ 2)) * γMax ^ 2 :=
          mul_le_mul (mul_le_mul hD_clm hW (sq_nonneg _) (sq_nonneg γMax)) hD_clm (sq_nonneg _)
            (by positivity)
      _ = γMax ^ 4 * (m : ℝ) / z.im ^ 2 := by ring
  have heq (ω : Ω) :
      star (y ω) ⬝ᵥ ((S0 ω - z • 1)⁻¹ *ᵥ y ω) - (D2 * (S0 ω - z • 1)⁻¹).trace =
        star (fun k ↦ x k ω) ⬝ᵥ (M ω *ᵥ fun k ↦ x k ω) - ((1 : ℝ) : ℂ) * (M ω).trace := by
    have hD_herm : Dᴴ = D := by
      ext a b; by_cases hab : a = b <;> simp [D, hab, Ne.symm, Complex.conj_ofReal]
    have hxD : y ω = D *ᵥ fun k ↦ x k ω := by ext k; simp [y, D, Matrix.mulVec_diagonal]
    have htr : (M ω).trace = (D2 * (S0 ω - z • 1)⁻¹).trace := by
      dsimp only [M]; rw [Matrix.trace_mul_cycle, show D * D = D2 by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; push_cast; ring]
    rw [hxD, Matrix.star_mulVec, hD_herm, ← Matrix.dotProduct_mulVec, htr]
    simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc, Complex.ofReal_one, one_mul]
  let err1 : Ω → ℂ := fun ω ↦
    (n : ℂ)⁻¹ * (star (y ω) ⬝ᵥ ((S0 ω - z • 1)⁻¹ *ᵥ y ω) - (D2 * (S0 ω - z • 1)⁻¹).trace)
  let err2 : Ω → ℂ := fun ω ↦
    (n : ℂ)⁻¹ * ((D2 * (S0 ω - z • 1)⁻¹).trace - (D2 * (S ω - z • 1)⁻¹).trace)
  have herr1_raw_lp : MemLp (fun ω ↦
      star (y ω) ⬝ᵥ ((S0 ω - z • 1)⁻¹ *ᵥ y ω) - (D2 * (S0 ω - z • 1)⁻¹).trace) 2 P := by
    simp_rw [heq]
    exact memLp_two_star_dotProduct_mulVec_sub_trace_of_indepFun hM_meas hMX hx_indep hx_mem
      hx_mean hx_var hx_m4 hM4 (C := γMax ^ 4 * (m : ℝ) / z.im ^ 2) (by positivity) hM_frob
  have herr1_raw_sq : ∫ ω,
      ‖star (y ω) ⬝ᵥ ((S0 ω - z • 1)⁻¹ *ᵥ y ω) - (D2 * (S0 ω - z • 1)⁻¹).trace‖ ^ 2 ∂P ≤
      2 * M4 * γMax ^ 4 * (m : ℝ) / z.im ^ 2 := by
    simp_rw [heq]
    exact (integral_norm_star_dotProduct_mulVec_sub_trace_sq_le_of_indepFun hM_meas hMX hx_indep
      hx_mem hx_mean hx_var hx_m4 hM4 (C := γMax ^ 4 * (m : ℝ) / z.im ^ 2)
      (by positivity) hM_frob).trans_eq (by ring)
  have herr1_mem : MemLp err1 2 P := by
    simpa only [err1, ← mul_sub] using herr1_raw_lp.const_mul (n : ℂ)⁻¹
  have herr1_norm : ∫ ω, ‖err1 ω‖ ∂P ≤
      Real.sqrt (2 * M4 * (m : ℝ) / (n : ℝ)) * γMax ^ 2 / (Real.sqrt (n : ℝ) * z.im) := by
    have hsq : ∫ ω, ‖err1 ω‖ ^ 2 ∂P ≤
        (2 * M4 * (m : ℝ) / (n : ℝ)) * γMax ^ 4 / ((n : ℝ) * z.im ^ 2) := by
      have hcongr (ω : Ω) : ‖err1 ω‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ *
          ‖star (y ω) ⬝ᵥ ((S0 ω - z • 1)⁻¹ *ᵥ y ω) - (D2 * (S0 ω - z • 1)⁻¹).trace‖ ^ 2 := by
        dsimp only [err1]; rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      simp_rw [hcongr, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left herr1_raw_sq (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hz.ne'])
    refine ((norm_integral_le_sqrt_integral_norm_sq_local herr1_mem).trans
      (Real.sqrt_le_sqrt hsq)).trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hn_pos.le (z.im ^ 2), show γMax ^ 4 = (γMax ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg γMax), Real.sqrt_sq hz.le]
  have herr2_bd (ω : Ω) : ‖err2 ω‖ ≤ γMax ^ 2 / ((n : ℝ) * z.im) := by
    have hrk : (S0 ω - S ω).rank ≤ 1 := by
      rw [show S0 ω - S ω = -(S ω - S0 ω) from (neg_sub _ _).symm, Matrix.rank_neg]; exact hrank ω
    have htr := norm_trace_mul_inv_sub_le_of_rank D2 (l2_opNorm_diagonal_sq_le w hw)
      (hS0_herm ω) (hS_herm ω) hrk hz
    rw [Nat.cast_one, one_mul] at htr; dsimp only [err2]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq
      (by field_simp [hn_pos.ne', hz.ne'])
  have herr2_int : Integrable err2 P := by
    let g1 : Matrix (Fin m) (Fin m) ℂ → ℂ := fun A ↦ (D2 * (A - z • 1)⁻¹).trace
    have hg1 : Measurable g1 := by
      rw [show g1 = fun A ↦ ∑ a : Fin m, ∑ b : Fin m, D2 a b * (A - z • 1)⁻¹ b a from
        funext fun A ↦ by simp [g1, Matrix.trace, Matrix.mul_apply]]
      exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp (measurable_res_of_gram measurable_id z))
    exact Integrable.of_bound (aemeasurable_const.mul ((hg1.comp_aemeasurable hS0_meas).sub
      (hg1.comp_aemeasurable hS_meas))).aestronglyMeasurable
      (γMax ^ 2 / ((n : ℝ) * z.im)) (ae_of_all _ herr2_bd)
  have hdiff_eq : diff = fun ω ↦ err1 ω + err2 ω := funext fun ω ↦ by dsimp [diff, err1, err2]; ring
  have herr1_int : Integrable err1 P := herr1_mem.integrable one_le_two
  refine ⟨hdiff_eq ▸ (herr1_int.add herr2_int).norm, ?_⟩
  have htri : ∫ ω, ‖diff ω‖ ∂P ≤ ∫ ω, ‖err1 ω‖ ∂P + ∫ ω, ‖err2 ω‖ ∂P := by
    rw [← integral_add herr1_int.norm herr2_int.norm]
    exact integral_mono (hdiff_eq ▸ (herr1_int.add herr2_int).norm)
      (herr1_int.norm.add herr2_int.norm) fun ω ↦ by rw [hdiff_eq]; exact norm_add_le _ _
  have herr2_sqrt : ∫ ω, ‖err2 ω‖ ∂P ≤ γMax ^ 2 / (Real.sqrt (n : ℝ) * z.im) := by
    have hle : ∫ ω, ‖err2 ω‖ ∂P ≤ γMax ^ 2 / ((n : ℝ) * z.im) :=
      (integral_mono herr2_int.norm (integrable_const _) herr2_bd).trans_eq (by simp)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.sqrt_nonneg (n : ℝ), Real.mul_self_sqrt hn_pos.le]
    exact hle.trans (by gcongr)
  exact (htri.trans (add_le_add herr1_norm herr2_sqrt)).trans_eq (by ring)

private lemma z_im_le_im_z_one_add_quad_psd {m : ℕ} (n : ℕ) {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) (u : Fin m → ℂ) :
    z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u)))).im := by
  rw [show z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) =
    z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * (z * (star u ⬝ᵥ ((S - z • 1)⁻¹ *ᵥ u))) by push_cast; ring,
    Complex.add_im, Complex.im_ofReal_mul]
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    (hS.im_mul_star_dotProduct_inv_sub_smul_one_mulVec_nonneg hz u)]

private lemma z_im_le_im_z_one_add_sum_sq_mul {m : ℕ} (n : ℕ) (w : Fin m → ℝ) {z : ℂ}
    (v : Fin m → ℂ) (hv : ∀ k, 0 ≤ (z * v k).im) :
    z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * v k)).im := by
  have heq : z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * v k) =
      z + (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * (z * v k) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm z ((n : ℝ)⁻¹ : ℂ), mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    congr 1; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Complex.ofReal_inv, Complex.ofReal_natCast]; ring
  rw [heq, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum]
  have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin m, (((w k ^ 2 : ℝ) : ℂ) * (z * v k)).im :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by
      rw [Complex.im_ofReal_mul]; exact mul_nonneg (sq_nonneg _) (hv k))
  linarith

private lemma star_single_dot_mulVec_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (k : Fin m) :
    star (Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ)) ⬝ᵥ
      (A *ᵥ Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ)) = A k k := by
  have hst : star (Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ)) =
      Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ) := by
    ext i; by_cases hik : i = k <;> simp [hik]
  rw [hst, Matrix.mulVec_single_one, dotProduct]; simp [Pi.single_apply]

private lemma im_gramRes_nonneg {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℂ) {z : ℂ} (hz : 0 < z.im) :
    (∀ k : Fin p, 0 ≤ (Matrix.gramRightRes X z k k).im ∧
      0 ≤ (z * Matrix.gramRightRes X z k k).im) ∧
    (∀ i : Fin n, 0 ≤ (Matrix.gramLeftRes X z i i).im ∧
      0 ≤ (z * Matrix.gramLeftRes X z i i).im) := by
  refine ⟨fun k ↦ ?_, fun i ↦ ?_⟩
  · have h1 :=
      (Matrix.isHermitian_sampleGramRight X).im_star_dotProduct_inv_sub_smul_one_mulVec_nonneg
        hz (Pi.single k (1 : ℂ))
    have h2 :=
      (Matrix.posSemidef_sampleGramRight X).im_mul_star_dotProduct_inv_sub_smul_one_mulVec_nonneg
        hz (Pi.single k (1 : ℂ))
    rw [← Matrix.gramRightRes_def, star_single_dot_mulVec_single] at h1 h2; exact ⟨h1, h2⟩
  · have h1 :=
      (Matrix.isHermitian_sampleGramLeft X).im_star_dotProduct_inv_sub_smul_one_mulVec_nonneg
        hz (Pi.single i (1 : ℂ))
    have h2 :=
      (Matrix.posSemidef_sampleGramLeft X).im_mul_star_dotProduct_inv_sub_smul_one_mulVec_nonneg
        hz (Pi.single i (1 : ℂ))
    rw [← Matrix.gramLeftRes_def, star_single_dot_mulVec_single] at h1 h2; exact ⟨h1, h2⟩

/-- Dimension-free prefactor `(‖z‖ / |z.im| ^ 3) * (√(2 * max M₄ 0) + 1) * γMax ^ 2` for the
leave-one-column-out HLN resolvent approximation `Q_p(z)_{jj} ≈ R_p^{(j)}(z)`. -/
def hlnApproxConst (z : ℂ) (M₄ γMax : ℝ) : ℝ :=
  (‖z‖ / |z.im| ^ 3) * (Real.sqrt (2 * max M₄ 0) + 1) * γMax ^ 2

/-- Definitional expansion of `ProbabilityTheory.hlnApproxConst`. -/
theorem hlnApproxConst_def (z : ℂ) (M₄ γMax : ℝ) :
    hlnApproxConst z M₄ γMax =
      (‖z‖ / |z.im| ^ 3) * (Real.sqrt (2 * max M₄ 0) + 1) * γMax ^ 2 := by rfl

/-- `ProbabilityTheory.hlnApproxConst` is always nonnegative. -/
theorem hlnApproxConst_nonneg (z : ℂ) (M₄ γMax : ℝ) : 0 ≤ hlnApproxConst z M₄ γMax := by
  rw [hlnApproxConst_def]; positivity

private lemma l1_woodbury_slice_approx_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p m : ℕ} (hn : 0 < n) {γ : Matrix (Fin n) (Fin p) ℝ}
    {γMax : ℝ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im)
    (P0 : Fin n × Fin p → Prop) [DecidablePred P0] (emb : Fin m → Fin n × Fin p)
    (hemb_inj : Function.Injective emb) (hdisj : ∀ k, ¬ P0 (emb k))
    (zeroMatR : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
    (hzeroR : ∀ W a b, zeroMatR W a b = if P0 (a, b) then W a b else 0)
    (G : Matrix (Fin n) (Fin p) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hG_meas : Measurable fun Y : Fin n → Fin p → ℝ ↦ G (vpRows γ Y))
    (hG_herm : ∀ X, (G X).IsHermitian)
    (zeroMatC : Matrix (Fin n) (Fin p) ℂ → Matrix (Fin n) (Fin p) ℂ)
    (hzeroC : ∀ W, zeroMatC (Matrix.varianceProfileMul γ (W.map Complex.ofReal)) =
      Matrix.varianceProfileMul γ ((zeroMatR W).map Complex.ofReal))
    {eRes : Ω → ℂ} (heRes_int : Integrable eRes P)
    (w : Fin m → ℝ) (hw : ∀ k, |w k| ≤ γMax)
    (hrank : ∀ ω, (G (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) -
      G (zeroMatC (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)))).rank ≤ 1)
    {rhs : Ω → ℂ} (hrhs_int : Integrable rhs P)
    (hpt : ∀ ω, ‖eRes ω - rhs ω‖ ≤ (‖z‖ / z.im ^ 2) *
      ‖(n : ℂ)⁻¹ * (star (fun k ↦ (w k : ℂ) * (Z ω (emb k).1 (emb k).2 : ℂ)) ⬝ᵥ
          ((G (zeroMatC (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal))) - z • 1)⁻¹ *ᵥ
            fun k ↦ (w k : ℂ) * (Z ω (emb k).1 (emb k).2 : ℂ))) -
        (n : ℂ)⁻¹ * (Matrix.diagonal (fun k ↦ (((w k) ^ 2 : ℝ) : ℂ)) *
          (G (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)) - z • 1)⁻¹).trace‖) :
    ∫ ω, ‖eRes ω - rhs ω‖ ∂P ≤
      (‖z‖ / z.im ^ 3) * (Real.sqrt (2 * max M₄ 0 * (m : ℝ) / (n : ℝ)) + 1) * γMax ^ 2 /
        Real.sqrt (n : ℝ) := by
  have hM4' : IsStandardizedFourthMomentMatrix Z P (max M₄ 0) := hZ.mono (le_max_left M₄ 0)
  let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
    fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
  let x : Fin m → Ω → ℂ := fun k ω ↦ (Z ω (emb k).1 (emb k).2 : ℂ)
  let S : Ω → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ G (X ω)
  let S0 : Ω → Matrix (Fin m) (Fin m) ℂ := fun ω ↦ G (zeroMatC (X ω))
  let φS0 : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun W ↦ G (Matrix.varianceProfileMul γ (W.map Complex.ofReal))
  have hφS0 : Measurable φS0 := hG_meas.comp (measurable_pi_iff.mpr fun l ↦
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp (measurable_pi_apply l))
  have hS_meas : AEMeasurable S P :=
    hφS0.comp_aemeasurable (aemeasurable_pi_iff.mpr fun a ↦
      aemeasurable_pi_iff.mpr fun b ↦ hZ.aemeasurable_entry a b)
  have hS0_eq : S0 = fun ω ↦ φS0 (zeroMatR (Z ω)) := funext fun ω ↦ congrArg G (hzeroC (Z ω))
  have hS0_meas : AEMeasurable S0 P := hS0_eq ▸ hφS0.comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr fun b ↦ by
      simp_rw [hzeroR]; split_ifs; exacts [hZ.aemeasurable_entry a b, aemeasurable_const])
  have hS0X : IndepFun S0 (fun ω k ↦ x k ω) P := hS0_eq ▸
    (indepFun_filter_erase_slice hZ P0 emb hdisj zeroMatR hzeroR).comp hφS0 measurable_id
  have hx_indep : iIndepFun x P :=
    (hZ.iIndepFun.precomp hemb_inj).comp (fun _ ↦ Complex.ofReal)
      fun _ ↦ Complex.continuous_ofReal.measurable
  have hquad := norm_inv_mul_l2_diag_approx_le hn hx_indep
    (fun k ↦ memLp_four_ofReal_entry hZ _ _)
    (fun k ↦ by
      change ∫ ω, ((Z ω (emb k).1 (emb k).2 : ℝ) : ℂ) ∂P = 0
      rw [integral_complex_ofReal, hZ.integral_entry, Complex.ofReal_zero])
    (fun k ↦ by
      change ∫ ω, ‖((Z ω (emb k).1 (emb k).2 : ℝ) : ℂ)‖ ^ 2 ∂P = 1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact hZ.integral_sq_entry _ _)
    (fun k ↦ by
      change ∫ ω, ‖((Z ω (emb k).1 (emb k).2 : ℝ) : ℂ)‖ ^ 4 ∂P ≤ max M₄ 0
      simp only [Complex.norm_real, Real.norm_eq_abs, show ∀ r : ℝ, |r| ^ 4 = r ^ 4 from fun r ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
      exact hM4'.integral_pow_four_entry_le _ _)
    (le_max_right M₄ 0) hS_meas hS0_meas (fun ω ↦ hG_herm _) (fun ω ↦ hG_herm _)
    hS0X w hw hrank hz
  refine ((integral_mono (heRes_int.sub hrhs_int).norm (hquad.1.const_mul _) hpt).trans_eq
    (integral_const_mul _ _)).trans ?_
  exact (mul_le_mul_of_nonneg_left hquad.2 (by positivity)).trans_eq (by ring)

/-- **Leave-one-column-out `L¹` approximation (`Q_p(z)_{jj} ≈ R_p^{(j)}(z)`)**: under
`IsStandardizedFourthMomentMatrix Z P M₄`, `0 < n`, `0 < z.im`, and `∀ i k, |γ i k| ≤ γMax`,
`∫ ω, ‖gramRightRes (X ω) z j j - hlnDiagResolventEntry γ (X ω) z j‖ ∂P ≤
  hlnApproxConst z M₄ γMax / Real.sqrt (n : ℝ)`. -/
theorem integral_norm_gramRightRes_sub_hlnDiagResolventEntry_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n)
    {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ} (hγ : ∀ i k, |γ i k| ≤ γMax)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ∫ ω, ‖Matrix.gramRightRes (X ω) z j j - hlnDiagResolventEntry γ (X ω) z j‖ ∂P ≤
      hlnApproxConst z M₄ γMax / Real.sqrt (n : ℝ) := by
  intro X
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  have h1 := l1_woodbury_slice_approx_le hn hZ hz (fun q ↦ q.2 ≠ j)
    (fun i : Fin n ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1) (fun _ h ↦ h rfl)
    (fun W ↦ Matrix.of fun i k ↦ if k = j then 0 else W i k)
    (fun W i k ↦ by by_cases hk : k = j <;> simp [hk])
    Matrix.sampleGramLeft (measurable_sampleGramLeft_vpRows γ) Matrix.isHermitian_sampleGramLeft
    (fun M ↦ Matrix.of fun i k ↦ if k = j then 0 else M i k)
    (fun W ↦ Matrix.ext fun i k ↦ by by_cases hk : k = j <;> simp [hk])
    (integrable_gramRightRes_apply γ hZ.aemeasurable_entry hzcut j j)
    (fun i ↦ γ i j) (fun i ↦ hγ i j)
    (fun ω ↦ by
      rw [sampleGramLeft_eq_zeroColMat_add (X ω) j, add_sub_cancel_left]
      exact Matrix.rank_smul_vecMulVec_le_one _ _ _)
    (integrable_hlnDiagResolventEntry γ hZ.aemeasurable_entry hz j)
    fun ω ↦ by
      rw [Matrix.gramRightRes_apply_self_eq (X ω) hz.ne' j,
        hlnDiagResolventEntry_eq_neg_inv_hlnDenom]
      have hdenL : z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star (fun i ↦ X ω i j) ⬝ᵥ
          (Matrix.gramLeftRes (Matrix.of fun i k ↦ if k = j then 0 else X ω i k) z *ᵥ
            fun i ↦ X ω i j)))).im := by
        simpa only [Matrix.gramLeftRes_def] using
          z_im_le_im_z_one_add_quad_psd n (Matrix.posSemidef_sampleGramLeft _) hz (fun i ↦ X ω i j)
      have hnb := norm_neg_inv_sub_neg_inv_le hz hdenL (z_im_le_im_hlnDenom γ (X ω) hz j)
      have hsub : z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star (fun i ↦ X ω i j) ⬝ᵥ
            (Matrix.gramLeftRes (Matrix.of fun i k ↦ if k = j then 0 else X ω i k) z *ᵥ
              fun i ↦ X ω i j))) - hlnDenom γ (X ω) z j =
          z * (((n : ℂ)⁻¹ * (star (fun i ↦ (γ i j : ℂ) * (Z ω i j : ℂ)) ⬝ᵥ
              ((Matrix.sampleGramLeft (Matrix.of fun i k ↦ if k = j then 0 else X ω i k) -
                z • 1)⁻¹ *ᵥ fun i ↦ (γ i j : ℂ) * (Z ω i j : ℂ)))) -
            (n : ℂ)⁻¹ * (Matrix.diagonal (fun i ↦ (((γ i j) ^ 2 : ℝ) : ℂ)) *
              (Matrix.sampleGramLeft (X ω) - z • 1)⁻¹).trace) := by
        rw [hlnDenom_def, show (fun i ↦ X ω i j) = fun i ↦ (γ i j : ℂ) * (Z ω i j : ℂ) from
            funext fun i ↦ by simp [X],
          Matrix.colVarDiag_def n p γ j, ← Matrix.gramLeftRes_def, ← Matrix.gramLeftRes_def]
        simp only [Complex.ofReal_natCast]; ring
      rw [hsub, norm_mul, div_eq_mul_inv, mul_comm _ (z.im ^ 2)⁻¹] at hnb
      exact hnb.trans_eq (by rw [div_eq_mul_inv]; ring)
  refine h1.trans_eq ?_
  rw [show 2 * max M₄ 0 * (n : ℝ) / (n : ℝ) = 2 * max M₄ 0 by field_simp [hn_pos.ne'],
    hlnApproxConst_def, abs_of_pos hz]

/-- **Leave-one-column-out expectation approximation (`E[Q_p(z)_{jj}] ≈ E[R_p^{(j)}(z)]`)**: under
`IsStandardizedFourthMomentMatrix Z P M₄`, `0 < n`, `0 < z.im`, and `∀ i k, |γ i k| ≤ γMax`,
`‖∫ ω, gramRightRes (X ω) z j j ∂P - ∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P‖ ≤
  hlnApproxConst z M₄ γMax / Real.sqrt (n : ℝ)`. -/
theorem norm_integral_gramRightRes_sub_hlnDiagResolventEntry_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n)
    {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ} (hγ : ∀ i k, |γ i k| ≤ γMax)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {z : ℂ} (hz : 0 < z.im) (j : Fin p) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ‖(∫ ω, Matrix.gramRightRes (X ω) z j j ∂P) -
        ∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P‖ ≤
      hlnApproxConst z M₄ γMax / Real.sqrt (n : ℝ) := by
  intro X
  rw [← integral_sub (integrable_gramRightRes_apply γ hZ.aemeasurable_entry
      (TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne') j j)
    (integrable_hlnDiagResolventEntry γ hZ.aemeasurable_entry hz j)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_gramRightRes_sub_hlnDiagResolventEntry_le hn hγ hZ hz j)

private lemma norm_integral_diag_var_mean_approx_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p m : ℕ} {γ : Matrix (Fin n) (Fin p) ℝ}
    {γMax : ℝ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {z : ℂ} (hz : 0 < z.im)
    (D : Matrix (Fin m) (Fin m) ℂ) (hD_op : ‖D‖ ≤ γMax ^ 2)
    (R : Matrix (Fin n) (Fin p) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hR_bd : ∀ X, ‖R X‖ ≤ (Complex.nonnegDist z)⁻¹)
    (hden1_im : ∀ ω, z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) *
      (D * R (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal))).trace)).im)
    (hden2_im : z.im ≤ (z * (1 + ∫ ω', ((n : ℝ)⁻¹ : ℂ) *
      (D * R (Matrix.varianceProfileMul γ ((Z ω').map Complex.ofReal))).trace ∂P)).im)
    (hint_tr : Integrable (fun ω ↦ ((n : ℝ)⁻¹ : ℂ) *
      (D * R (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal))).trace) P)
    (hR_var : ∫ ω, ‖((n : ℝ)⁻¹ : ℂ) *
        (D * R (Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal))).trace -
      ∫ ω', ((n : ℝ)⁻¹ : ℂ) *
        (D * R (Matrix.varianceProfileMul γ ((Z ω').map Complex.ofReal))).trace ∂P‖ ^ 2 ∂P ≤
      2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2)) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ‖(∫ ω, -(z * (1 + ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω)).trace))⁻¹ ∂P) -
        (-(z * (1 + ∫ ω', ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω')).trace ∂P))⁻¹)‖ ≤
      (‖z‖ / z.im ^ 3) * 2 * γMax ^ 2 / Real.sqrt (n : ℝ) := by
  intro X
  let R1 : Ω → ℂ := fun ω ↦ -(z * (1 + ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω)).trace))⁻¹
  let d0 : ℂ := -(z * (1 + ∫ ω', ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω')).trace ∂P))⁻¹
  let dev : Ω → ℂ := fun ω ↦ ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω)).trace -
    ∫ ω', ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω')).trace ∂P
  have hdev_lp : MemLp dev 2 P :=
    (MemLp.of_bound hint_tr.aestronglyMeasurable
      ((n : ℝ)⁻¹ * ((m : ℝ) * (γMax ^ 2 * (Complex.nonnegDist z)⁻¹))) (ae_of_all _ fun ω ↦ by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
        have htr := (Matrix.norm_trace_le_card_mul_l2_opNorm (D * R (X ω))).trans
          (mul_le_mul_of_nonneg_left ((norm_mul_le D (R (X ω))).trans
            (mul_le_mul hD_op (hR_bd (X ω)) (norm_nonneg (R (X ω))) (sq_nonneg γMax)))
            (Nat.cast_nonneg _))
        simp only [Fintype.card_fin] at htr; exact mul_le_mul_of_nonneg_left htr (by positivity)))
      |>.sub (memLp_const _)
  have hR1_int : Integrable R1 P := by
    refine Integrable.of_bound ((aemeasurable_const.mul (aemeasurable_const.add
      hint_tr.aestronglyMeasurable.aemeasurable)).inv).neg.aestronglyMeasurable z.im⁻¹
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_neg, norm_inv]
    exact inv_anti₀ hz ((hden1_im ω).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
  have hpt (ω : Ω) : ‖R1 ω - d0‖ ≤ (‖z‖ / z.im ^ 2) * ‖dev ω‖ := by
    have h1 := norm_neg_inv_sub_neg_inv_le hz (hden1_im ω) hden2_im
    rw [show z * (1 + ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω)).trace) -
        z * (1 + ∫ ω', ((n : ℝ)⁻¹ : ℂ) * (D * R (X ω')).trace ∂P) = z * dev ω by
      dsimp only [dev]; ring, norm_mul, div_eq_mul_inv, mul_comm _ (z.im ^ 2)⁻¹] at h1
    exact h1.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hcs : ∫ ω, ‖dev ω‖ ∂P ≤ 2 * γMax ^ 2 / (Real.sqrt (n : ℝ) * z.im) := by
    have hsq2 : Real.sqrt (2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2)) ≤
        2 * γMax ^ 2 / (Real.sqrt (n : ℝ) * z.im) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num) (γMax ^ 4),
        Real.sqrt_mul (Nat.cast_nonneg n) (z.im ^ 2), show γMax ^ 4 = (γMax ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg γMax), Real.sqrt_sq hz.le]
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.mul_self_sqrt zero_le_two]
      gcongr
    exact ((norm_integral_le_sqrt_integral_norm_sq_local hdev_lp).trans
      (Real.sqrt_le_sqrt hR_var)).trans hsq2
  rw [show (∫ ω, R1 ω ∂P) - d0 = ∫ ω, R1 ω - d0 ∂P from by
    simpa [integral_const] using (integral_sub hR1_int (integrable_const d0)).symm]
  refine ((norm_integral_le_integral_norm _).trans ((integral_mono
    (hR1_int.sub (integrable_const d0)).norm (hdev_lp.norm.integrable one_le_two |>.const_mul _)
    hpt).trans_eq (integral_const_mul _ _))).trans ?_
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)

private lemma norm_integral_gramLeftRes_sub_approx_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n) {d : ℝ} (hd : (p : ℝ) / n ≤ d)
    {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ} (hγ : ∀ l k, |γ l k| ≤ γMax)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄)
    {z : ℂ} (hz : 0 < z.im) (i : Fin n) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    let eR : Fin p → ℂ := fun k ↦ ∫ ω, Matrix.gramRightRes (X ω) z k k ∂P
    ‖(∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P) -
        (-(z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * eR k))⁻¹)‖ ≤
      (‖z‖ / |z.im| ^ 3) * (Real.sqrt (2 * max M₄ 0 * max d 1) + 3) * γMax ^ 2 /
        Real.sqrt (n : ℝ) := by
  intro X eR
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  let Rrow : Ω → ℂ := fun ω ↦ -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
    (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω) z).trace))⁻¹
  have hemean : ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * eR k =
      ∫ ω', ((n : ℝ)⁻¹ : ℂ) *
        (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω') z).trace ∂P := by
    simp_rw [Matrix.trace_rowVarDiag_mul]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
      (integrable_gramRightRes_apply γ hZ.aemeasurable_entry hzcut k k).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  have hzeR_im (k : Fin p) : 0 ≤ (z * eR k).im := by
    have hint := integrable_gramRightRes_apply γ hZ.aemeasurable_entry hzcut k k
    rw [show z * eR k = ∫ ω, z * Matrix.gramRightRes (X ω) z k k ∂P from
        (integral_const_mul z _).symm,
      show (∫ ω, z * Matrix.gramRightRes (X ω) z k k ∂P).im =
        ∫ ω, (z * Matrix.gramRightRes (X ω) z k k).im ∂P by
        simpa using (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm]
    exact integral_nonneg fun ω ↦ ((im_gramRes_nonneg (X ω) hz).1 k).2
  have hden0_im : z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) *
      ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * eR k)).im :=
    z_im_le_im_z_one_add_sum_sq_mul n (fun k ↦ γ i k) eR hzeR_im
  have hdenR_im (ω : Ω) : z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) *
      (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω) z).trace)).im := by
    rw [Matrix.trace_rowVarDiag_mul]
    exact z_im_le_im_z_one_add_sum_sq_mul n (fun k ↦ γ i k) _
      fun k ↦ ((im_gramRes_nonneg (X ω) hz).1 k).2
  have hint_tr : Integrable (fun ω ↦ ((n : ℝ)⁻¹ : ℂ) *
      (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω) z).trace) P := by
    simp_rw [Matrix.trace_rowVarDiag_mul]
    exact (integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_gramRightRes_apply γ hZ.aemeasurable_entry hzcut k k).const_mul _).const_mul _
  have hR_int : Integrable Rrow P := by
    refine Integrable.of_bound ((aemeasurable_const.mul (aemeasurable_const.add
      hint_tr.aestronglyMeasurable.aemeasurable)).inv).neg.aestronglyMeasurable z.im⁻¹
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_neg, norm_inv]
    exact inv_anti₀ hz ((hdenR_im ω).trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
  have hL_int := integrable_gramLeftRes_apply γ hZ.aemeasurable_entry hzcut i i
  have hest1_0 := l1_woodbury_slice_approx_le hn hZ hz (fun q ↦ q.1 ≠ i)
    (fun k : Fin p ↦ (i, k)) (fun _ _ h ↦ (Prod.mk.inj h).2) (fun _ h ↦ h rfl)
    (fun W ↦ Matrix.of fun l k ↦ if l = i then 0 else W l k)
    (fun W l k ↦ by by_cases hl : l = i <;> simp [hl])
    Matrix.sampleGramRight (measurable_sampleGramRight_vpRows γ) Matrix.isHermitian_sampleGramRight
    (fun M ↦ Matrix.of fun l k ↦ if l = i then 0 else M l k)
    (fun W ↦ Matrix.ext fun l k ↦ by by_cases hl : l = i <;> simp [hl])
    hL_int (fun k ↦ γ i k) (fun k ↦ hγ i k)
    (fun ω ↦ by
      rw [sampleGramRight_eq_zeroRowMat_add (X ω) i, add_sub_cancel_left]
      exact Matrix.rank_smul_vecMulVec_le_one _ _ _)
    hR_int fun ω ↦ by
      rw [Matrix.gramLeftRes_apply_self_eq (X ω) hz.ne' i]
      have hdenL : z.im ≤ (z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star (fun k ↦ star (X ω i k)) ⬝ᵥ
          (Matrix.gramRightRes (Matrix.of fun l k ↦ if l = i then 0 else X ω l k) z *ᵥ
            fun k ↦ star (X ω i k))))).im := by
        simpa only [Matrix.gramRightRes_def] using
          z_im_le_im_z_one_add_quad_psd n (Matrix.posSemidef_sampleGramRight _) hz _
      have h1 := norm_neg_inv_sub_neg_inv_le hz hdenL (hdenR_im ω)
      have hsub : z * (1 + ((n : ℝ)⁻¹ : ℂ) * (star (fun k ↦ star (X ω i k)) ⬝ᵥ
            (Matrix.gramRightRes (Matrix.of fun l k ↦ if l = i then 0 else X ω l k) z *ᵥ
              fun k ↦ star (X ω i k)))) -
          z * (1 + ((n : ℝ)⁻¹ : ℂ) *
            (Matrix.rowVarDiag n p γ i * Matrix.gramRightRes (X ω) z).trace) =
          z * (((n : ℂ)⁻¹ * (star (fun k ↦ (γ i k : ℂ) * (Z ω i k : ℂ)) ⬝ᵥ
              ((Matrix.sampleGramRight (Matrix.of fun l k ↦ if l = i then 0 else X ω l k) -
                z • 1)⁻¹ *ᵥ fun k ↦ (γ i k : ℂ) * (Z ω i k : ℂ)))) -
            (n : ℂ)⁻¹ * (Matrix.diagonal (fun k ↦ (((γ i k) ^ 2 : ℝ) : ℂ)) *
              (Matrix.sampleGramRight (X ω) - z • 1)⁻¹).trace) := by
        rw [show (fun k ↦ star (X ω i k)) = fun k ↦ (γ i k : ℂ) * (Z ω i k : ℂ) from
            funext fun k ↦ by simp [X, Complex.conj_ofReal],
          Matrix.rowVarDiag_def n p γ i, ← Matrix.gramRightRes_def, ← Matrix.gramRightRes_def]
        simp only [Complex.ofReal_natCast]; ring
      dsimp only [Rrow]; rw [hsub, norm_mul, div_eq_mul_inv, mul_comm _ (z.im ^ 2)⁻¹] at h1
      exact h1.trans_eq (by rw [div_eq_mul_inv]; ring)
  have hest1 : ‖(∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P) - ∫ ω, Rrow ω ∂P‖ ≤
      (‖z‖ / z.im ^ 3) * (Real.sqrt (2 * max M₄ 0 * max d 1) + 1) * γMax ^ 2 /
        Real.sqrt (n : ℝ) := by
    rw [← integral_sub hL_int hR_int]
    have hsq : Real.sqrt (2 * max M₄ 0 * (p : ℝ) / (n : ℝ)) ≤
        Real.sqrt (2 * max M₄ 0 * max d 1) := by
      refine Real.sqrt_le_sqrt ?_; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hd.trans (le_max_left d 1)) (by positivity)
    exact (norm_integral_le_integral_norm _).trans (hest1_0.trans (by gcongr))
  have hest2 : ‖(∫ ω, Rrow ω ∂P) -
      (-(z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin p, (((γ i k) ^ 2 : ℝ) : ℂ) * eR k))⁻¹)‖ ≤
      (‖z‖ / z.im ^ 3) * 2 * γMax ^ 2 / Real.sqrt (n : ℝ) := by
    rw [hemean]
    have hvar' : ∫ ω, ‖((n : ℝ)⁻¹ : ℂ) * (Matrix.rowVarDiag n p γ i *
          Matrix.gramRightRes (X ω) z).trace -
        ∫ ω', ((n : ℝ)⁻¹ : ℂ) * (Matrix.rowVarDiag n p γ i *
          Matrix.gramRightRes (X ω') z).trace ∂P‖ ^ 2 ∂P ≤ 2 * γMax ^ 4 / ((n : ℝ) * z.im ^ 2) := by
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
        integral_norm_trace_rowVarDiag_gramRightRes_sub_mean_sq_le hn hγ
          hZ.aemeasurable_entry hZ.iIndepFun hz i
    exact norm_integral_diag_var_mean_approx_le hz (Matrix.rowVarDiag n p γ i)
      (Matrix.rowVarDiag_def n p γ i ▸ l2_opNorm_diagonal_sq_le (fun k ↦ γ i k) fun k ↦ hγ i k)
      (fun M ↦ Matrix.gramRightRes M z)
      (fun M ↦ Matrix.l2_opNorm_gramRightRes_le M hzcut) hdenR_im
      (by rw [← hemean]; exact hden0_im) hint_tr hvar'
  rw [abs_of_pos hz]
  exact ((norm_add_le _ _).trans_eq' (congrArg norm (by ring)) |>.trans
    (add_le_add hest1 hest2)).trans_eq (by ring)

end LeaveOneOutApprox

/-! ### Coupled Dyson contraction on `hlnContractDomain` and concrete benchmarks -/

section DysonContraction

open scoped Matrix.Norms.L2Operator

/-- Dimension-free constant `2 * (‖z‖ / |z.im|^3) * (√(2 * max M₄ 0 * max d 1) + 3) * γMax^2`
controlling the `O(n^{-1/2})` Dyson expectation error on `hlnContractDomain d γMax`. -/
def dysonApproxConst (z : ℂ) (d M₄ γMax : ℝ) : ℝ :=
  2 * (‖z‖ / |z.im| ^ 3) * (Real.sqrt (2 * max M₄ 0 * max d 1) + 3) * γMax ^ 2

/-- Definitional expansion of `ProbabilityTheory.dysonApproxConst`. -/
theorem dysonApproxConst_def (z : ℂ) (d M₄ γMax : ℝ) :
    dysonApproxConst z d M₄ γMax =
      2 * (‖z‖ / |z.im| ^ 3) * (Real.sqrt (2 * max M₄ 0 * max d 1) + 3) * γMax ^ 2 := by rfl

/-- `ProbabilityTheory.dysonApproxConst` is always nonnegative. -/
theorem dysonApproxConst_nonneg (z : ℂ) (d M₄ γMax : ℝ) : 0 ≤ dysonApproxConst z d M₄ γMax := by
  rw [dysonApproxConst_def]; positivity

private lemma im_exp_gramRes_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (γ : Matrix (Fin n) (Fin p) ℝ)
    {Z : Ω → Matrix (Fin n) (Fin p) ℝ} (hZ : ∀ l k, AEMeasurable (fun ω ↦ Z ω l k) P)
    {z : ℂ} (hz : 0 < z.im) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    (∀ j : Fin p, 0 ≤ (∫ ω, Matrix.gramRightRes (X ω) z j j ∂P).im ∧
      0 ≤ (z * ∫ ω, Matrix.gramRightRes (X ω) z j j ∂P).im) ∧
    (∀ i : Fin n, 0 ≤ (∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P).im ∧
      0 ≤ (z * ∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P).im) := by
  intro X
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hint := integrable_gramRightRes_apply γ hZ hzcut j j
    refine ⟨?_, ?_⟩
    · rw [show (∫ ω, Matrix.gramRightRes (X ω) z j j ∂P).im =
          ∫ ω, (Matrix.gramRightRes (X ω) z j j).im ∂P by
        simpa using (Complex.imCLM.integral_comp_comm hint).symm]
      exact integral_nonneg fun ω ↦ ((im_gramRes_nonneg (X ω) hz).1 j).1
    · rw [show z * ∫ ω, Matrix.gramRightRes (X ω) z j j ∂P =
          ∫ ω, z * Matrix.gramRightRes (X ω) z j j ∂P from (integral_const_mul z _).symm,
        show (∫ ω, z * Matrix.gramRightRes (X ω) z j j ∂P).im =
          ∫ ω, (z * Matrix.gramRightRes (X ω) z j j).im ∂P by
        simpa using (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm]
      exact integral_nonneg fun ω ↦ ((im_gramRes_nonneg (X ω) hz).1 j).2
  · have hint := integrable_gramLeftRes_apply γ hZ hzcut i i
    refine ⟨?_, ?_⟩
    · rw [show (∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P).im =
          ∫ ω, (Matrix.gramLeftRes (X ω) z i i).im ∂P by
        simpa using (Complex.imCLM.integral_comp_comm hint).symm]
      exact integral_nonneg fun ω ↦ ((im_gramRes_nonneg (X ω) hz).2 i).1
    · rw [show z * ∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P =
          ∫ ω, z * Matrix.gramLeftRes (X ω) z i i ∂P from (integral_const_mul z _).symm,
        show (∫ ω, z * Matrix.gramLeftRes (X ω) z i i ∂P).im =
          ∫ ω, (z * Matrix.gramLeftRes (X ω) z i i).im ∂P by
        simpa using (Complex.imCLM.integral_comp_comm (hint.const_mul z)).symm]
      exact integral_nonneg fun ω ↦ ((im_gramRes_nonneg (X ω) hz).2 i).2

private lemma herglotz_dyson_step_lip {n m : ℕ} (w : Fin m → ℝ) {B : ℝ}
    (hB : (n : ℝ)⁻¹ * ∑ k : Fin m, (w k) ^ 2 ≤ B) {z : ℂ} (hz : 0 < z.im)
    {u v : Fin m → ℂ} (hu : ∀ k, 0 ≤ (u k).im ∧ 0 ≤ (z * u k).im)
    (hv : ∀ k, 0 ≤ (v k).im ∧ 0 ≤ (z * v k).im) {M : ℝ} (hM : ∀ k, ‖u k - v k‖ ≤ M)
    (hM_nn : 0 ≤ M) :
    let F : (Fin m → ℂ) → ℂ := fun t ↦
      -(z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * t k))⁻¹
    ‖F u - F v‖ ≤ (‖z‖ / z.im ^ 2) * B * M := by
  intro F
  have h1 := norm_neg_inv_sub_neg_inv_le hz
    (z_im_le_im_z_one_add_sum_sq_mul n w u fun k ↦ (hu k).2)
    (z_im_le_im_z_one_add_sum_sq_mul n w v fun k ↦ (hv k).2)
  have hdiff :
      z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * u k) -
        z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * v k) =
      z * (((n : ℝ)⁻¹ : ℂ) * ∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * (u k - v k)) := by
    rw [mul_add, mul_one, mul_add, mul_one, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by ring
  dsimp only [F]
  rw [hdiff, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast] at h1
  have hsum : ‖∑ k : Fin m, ((w k ^ 2 : ℝ) : ℂ) * (u k - v k)‖ ≤ (∑ k : Fin m, (w k) ^ 2) * M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM k) (sq_nonneg _)
  refine (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (by positivity)) (norm_nonneg z)) (sq_nonneg _))).trans ?_
  rw [show ‖z‖ * ((n : ℝ)⁻¹ * ((∑ k : Fin m, w k ^ 2) * M)) / z.im ^ 2 =
    (‖z‖ / z.im ^ 2) * ((n : ℝ)⁻¹ * ∑ k : Fin m, w k ^ 2) * M by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) hM_nn

private lemma norm_exp_gram_sub_dyson_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n) {d : ℝ} (hd : 1 ≤ d)
    (hd_ratio : (p : ℝ) / n ≤ d) {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ}
    (hγ : ∀ i k, |γ i k| ≤ γMax) {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ}
    (hz_dom : z ∈ hlnContractDomain d γMax) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    (∀ j : Fin p, ‖(∫ ω, Matrix.gramRightRes (X ω) z j j ∂P) - dysonRightEntry γ z j‖ ≤
      dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ)) ∧
    (∀ i : Fin n, ‖(∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P) - dysonLeftEntry γ z i‖ ≤
      dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ)) := by
  intro X
  rcases mem_hlnContractDomain_iff.mp hz_dom with ⟨hz, hz_rat, hz_big⟩
  have hzcut := TauCeti.mem_extNonnegReals_of_im_ne_zero hz.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let eR : Fin p → ℂ := fun j ↦ ∫ ω, Matrix.gramRightRes (X ω) z j j ∂P
  let eL : Fin n → ℂ := fun i ↦ ∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P
  let tR : Fin p → ℂ := dysonRightEntry γ z
  let tL : Fin n → ℂ := dysonLeftEntry γ z
  let err : ℝ := (‖z‖ / |z.im| ^ 3) * (Real.sqrt (2 * max M₄ 0 * max d 1) + 3) * γMax ^ 2 /
    Real.sqrt (n : ℝ)
  have herr_nn : 0 ≤ err := by dsimp [err]; positivity
  have heCone := im_exp_gramRes_nonneg γ hZ.aemeasurable_entry hz
  have hcol_err (j : Fin p) : ‖eR j - (-(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
      ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * eL i))⁻¹)‖ ≤ err := by
    let g1 : Fin p → ℂ := fun k ↦ ∫ ω, hlnDiagResolventEntry γ (X ω) z k ∂P
    have hA : ‖eR j - g1 j‖ ≤ hlnApproxConst z M₄ γMax / Real.sqrt (n : ℝ) :=
      norm_integral_gramRightRes_sub_hlnDiagResolventEntry_le hn hγ hZ hz j
    have he_mean : ((n : ℝ)⁻¹ : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * eL i =
        ∫ ω', ((n : ℝ)⁻¹ : ℂ) *
          (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (X ω') z).trace ∂P := by
      simp_rw [Matrix.trace_colVarDiag_mul]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
        (integrable_gramLeftRes_apply γ hZ.aemeasurable_entry hzcut i i).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
    have hint_tr : Integrable (fun ω ↦ ((n : ℝ)⁻¹ : ℂ) *
        (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (X ω) z).trace) P := by
      simp_rw [Matrix.trace_colVarDiag_mul]
      exact (integrable_finsetSum _ fun i _ ↦
        (integrable_gramLeftRes_apply γ hZ.aemeasurable_entry hzcut i i).const_mul _).const_mul _
    have hdenE : z.im ≤ (z * (1 + ∫ ω', ((n : ℝ)⁻¹ : ℂ) *
        (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (X ω') z).trace ∂P)).im := by
      rw [← he_mean]; exact z_im_le_im_z_one_add_sum_sq_mul n (fun i ↦ γ i j) eL
        fun i ↦ (heCone.2 i).2
    have hB0 := norm_integral_diag_var_mean_approx_le hz (Matrix.colVarDiag n p γ j)
      (Matrix.colVarDiag_def n p γ j ▸ l2_opNorm_diagonal_sq_le (fun i ↦ γ i j) fun i ↦ hγ i j)
      (fun M ↦ Matrix.gramLeftRes M z) (fun M ↦ Matrix.l2_opNorm_gramLeftRes_le M hzcut)
      (fun ω ↦ by simpa only [hlnDenom_def] using z_im_le_im_hlnDenom γ (X ω) hz j)
      hdenE hint_tr (by
        simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
          integral_norm_trace_colVarDiag_gramLeftRes_sub_mean_sq_le hn hγ
            hZ.aemeasurable_entry hZ.iIndepFun hz j)
    have hB : ‖g1 j - (-(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
        ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * eL i))⁻¹)‖ ≤
        (‖z‖ / z.im ^ 3) * 2 * γMax ^ 2 / Real.sqrt (n : ℝ) := by
      rw [he_mean, show g1 j = ∫ ω, -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
          (Matrix.colVarDiag n p γ j * Matrix.gramLeftRes (X ω) z).trace))⁻¹ ∂P from
        integral_congr_ae (ae_of_all _ fun ω ↦ hlnDiagResolventEntry_def γ (X ω) z j)]
      exact hB0
    have hsum_le : hlnApproxConst z M₄ γMax / Real.sqrt (n : ℝ) +
        (‖z‖ / z.im ^ 3) * 2 * γMax ^ 2 / Real.sqrt (n : ℝ) ≤ err := by
      rw [hlnApproxConst_def, abs_of_pos hz]; dsimp only [err]; rw [abs_of_pos hz]
      have hrt : Real.sqrt (2 * max M₄ 0) ≤ Real.sqrt (2 * max M₄ 0 * max d 1) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) (le_max_right d 1))
      rw [show (‖z‖ / z.im ^ 3) * (Real.sqrt (2 * max M₄ 0) + 1) * γMax ^ 2 / Real.sqrt (n : ℝ) +
          (‖z‖ / z.im ^ 3) * 2 * γMax ^ 2 / Real.sqrt (n : ℝ) =
          (‖z‖ / z.im ^ 3) * (Real.sqrt (2 * max M₄ 0) + 3) * γMax ^ 2 / Real.sqrt (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_left hrt 3) (by positivity)) (sq_nonneg _)) (Real.sqrt_nonneg _)
    exact (((norm_add_le _ _).trans_eq' (congrArg norm (by ring))).trans
      (add_le_add hA hB)).trans hsum_le
  have hrow_err (i : Fin n) : ‖eL i - (-(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
      ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * eR j))⁻¹)‖ ≤ err :=
    norm_integral_gramLeftRes_sub_approx_le hn hd_ratio hγ hZ hz i
  let q : ℝ := (‖z‖ / z.im ^ 2) * d * γMax ^ 2
  have hq_lt : q < 1 / 2 := by
    have hq2 : d * γMax ^ 2 / z.im < 1 / 4 := by
      have : 0 < d := lt_of_lt_of_le zero_lt_one hd
      rw [div_lt_div_iff₀ hz (by norm_num : (0 : ℝ) < 4)]; linarith
    rw [show q = (‖z‖ / z.im) * (d * γMax ^ 2 / z.im) by dsimp [q]; ring]
    exact (mul_lt_mul' hz_rat.le hq2 (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  let ΔRnn : ℝ≥0 := Finset.univ.sup fun j : Fin p ↦ ‖eR j - tR j‖₊
  let ΔLnn : ℝ≥0 := Finset.univ.sup fun i : Fin n ↦ ‖eL i - tL i‖₊
  let ΔR : ℝ := (ΔRnn : ℝ); let ΔL : ℝ := (ΔLnn : ℝ)
  have hΔR_le (j : Fin p) : ‖eR j - tR j‖ ≤ ΔR :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k : Fin p ↦ ‖eR k - tR k‖₊) (Finset.mem_univ j))
  have hΔL_le (i : Fin n) : ‖eL i - tL i‖ ≤ ΔL :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun l : Fin n ↦ ‖eL l - tL l‖₊) (Finset.mem_univ i))
  have hcol_B (j : Fin p) : (n : ℝ)⁻¹ * ∑ i : Fin n, (γ i j) ^ 2 ≤ d * γMax ^ 2 := by
    refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (f := fun i ↦ (γ i j) ^ 2)
      (g := fun _ ↦ γMax ^ 2) fun i _ ↦ ?_) (by positivity)).trans_eq ?_).trans
      (le_mul_of_one_le_left (sq_nonneg _) hd)
    · rw [← sq_abs (γ i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
    · simp [hn_pos.ne']
  have hrow_B (i : Fin n) : (n : ℝ)⁻¹ * ∑ j : Fin p, (γ i j) ^ 2 ≤ d * γMax ^ 2 := by
    refine ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (f := fun j ↦ (γ i j) ^ 2)
      (g := fun _ ↦ γMax ^ 2) fun j _ ↦ ?_) (by positivity)).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_right hd_ratio (sq_nonneg _))
    · rw [← sq_abs (γ i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ i j) 2
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      ring
  have hlipR (j : Fin p) : ‖eR j - tR j‖ ≤ err + q * ΔL := by
    let FL := -(z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * eL i))⁻¹
    have hstep : ‖FL - tR j‖ ≤ q * ΔL := by
      have ht_eq : tR j = -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
          ∑ i : Fin n, (((γ i j) ^ 2 : ℝ) : ℂ) * tL i))⁻¹ := by
        simpa [tR, tL] using dysonRightEntry_eq γ hzcut j
      rw [ht_eq]
      exact (herglotz_dyson_step_lip (fun i ↦ γ i j) (hcol_B j) hz heCone.2
        (fun i ↦ ⟨(im_dysonLeftEntry_pos γ hz i).le, im_mul_dysonLeftEntry_nonneg γ hz i⟩)
        hΔL_le ΔLnn.coe_nonneg).trans_eq (by dsimp [q]; ring)
    exact (((norm_add_le _ _).trans_eq' (congrArg norm (by ring))).trans
      (add_le_add (hcol_err j) hstep))
  have hlipL (i : Fin n) : ‖eL i - tL i‖ ≤ err + q * ΔR := by
    let FR := -(z * (1 + ((n : ℝ)⁻¹ : ℂ) * ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * eR j))⁻¹
    have hstep : ‖FR - tL i‖ ≤ q * ΔR := by
      have ht_eq : tL i = -(z * (1 + ((n : ℝ)⁻¹ : ℂ) *
          ∑ j : Fin p, (((γ i j) ^ 2 : ℝ) : ℂ) * tR j))⁻¹ := by
        simpa [tL, tR] using dysonLeftEntry_eq γ hzcut i
      rw [ht_eq]
      exact (herglotz_dyson_step_lip (fun j ↦ γ i j) (hrow_B i) hz heCone.1
        (fun j ↦ ⟨(im_dysonRightEntry_pos γ hz j).le, im_mul_dysonRightEntry_nonneg γ hz j⟩)
        hΔR_le ΔRnn.coe_nonneg).trans_eq (by dsimp [q]; ring)
    exact (((norm_add_le _ _).trans_eq' (congrArg norm (by ring))).trans
      (add_le_add (hrow_err i) hstep))
  have hΔR_bound : ΔR ≤ err + q * ΔL := by
    rw [← Real.coe_toNNReal (err + q * ΔL) (by positivity)]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦
      NNReal.coe_le_coe.mp (by rw [coe_nnNorm, Real.coe_toNNReal _ (by positivity)]; exact hlipR j))
  have hΔL_bound : ΔL ≤ err + q * ΔR := by
    rw [← Real.coe_toNNReal (err + q * ΔR) (by positivity)]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦
      NNReal.coe_le_coe.mp (by rw [coe_nnNorm, Real.coe_toNNReal _ (by positivity)]; exact hlipL i))
  have hM_bound : max ΔR ΔL ≤ 2 * err := by
    have hadd : max ΔR ΔL ≤ err + q * max ΔR ΔL :=
      max_le (hΔR_bound.trans (by gcongr; exact le_max_right _ _))
        (hΔL_bound.trans (by gcongr; exact le_max_left _ _))
    have hqm : q * max ΔR ΔL ≤ (1 / 2 : ℝ) * max ΔR ΔL :=
      mul_le_mul_of_nonneg_right hq_lt.le (le_max_of_le_left ΔRnn.coe_nonneg)
    linarith
  rw [show 2 * err = dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ) by
    rw [dysonApproxConst_def]; dsimp only [err]; ring] at hM_bound
  exact ⟨fun j ↦ (hΔR_le j).trans ((le_max_left ΔR ΔL).trans hM_bound),
    fun i ↦ (hΔL_le i).trans ((le_max_right ΔR ΔL).trans hM_bound)⟩

/-- **Coupled Dyson expectation approximation for `Q_p(z)_{jj}`**: on `hlnContractDomain d γMax`
with `1 ≤ d`, `0 < n`, `(p : ℝ) / n ≤ d`, `∀ i k, |γ i k| ≤ γMax`, and
`IsStandardizedFourthMomentMatrix Z P M₄`,
`‖∫ ω, gramRightRes (X ω) z j j ∂P - dysonRightEntry γ z j‖ ≤
  dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ)` with `dysonApproxConst` independent of
`n, p, γ, Z`. -/
theorem norm_integral_gramRightRes_sub_dysonRightEntry_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n) {d : ℝ} (hd : 1 ≤ d)
    (hd_ratio : (p : ℝ) / n ≤ d) {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ}
    (hγ : ∀ i k, |γ i k| ≤ γMax) {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ}
    (hz_dom : z ∈ hlnContractDomain d γMax) (j : Fin p) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ‖(∫ ω, Matrix.gramRightRes (X ω) z j j ∂P) - dysonRightEntry γ z j‖ ≤
      dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ) :=
  (norm_exp_gram_sub_dyson_le hn hd hd_ratio hγ hZ hz_dom).1 j

/-- **Coupled Dyson expectation approximation for `Q̃_n(z)_{ii}`**: on `hlnContractDomain d γMax`,
`‖∫ ω, gramLeftRes (X ω) z i i ∂P - dysonLeftEntry γ z i‖ ≤
  dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ)`. -/
theorem norm_integral_gramLeftRes_sub_dysonLeftEntry_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n) {d : ℝ} (hd : 1 ≤ d)
    (hd_ratio : (p : ℝ) / n ≤ d) {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ}
    (hγ : ∀ i k, |γ i k| ≤ γMax) {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ}
    (hz_dom : z ∈ hlnContractDomain d γMax) (i : Fin n) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ‖(∫ ω, Matrix.gramLeftRes (X ω) z i i ∂P) - dysonLeftEntry γ z i‖ ≤
      dysonApproxConst z d M₄ γMax / Real.sqrt (n : ℝ) :=
  (norm_exp_gram_sub_dyson_le hn hd hd_ratio hγ hZ hz_dom).2 i

/-- **HLN expectation approximation (`E[R_p^{(j)}(z)] ≈ T_p^{(j)}(z)`)**: on
`hlnContractDomain d γMax`, `‖∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P - dysonRightEntry γ z j‖ ≤
  (dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax) / Real.sqrt (n : ℝ)`. -/
theorem norm_integral_hlnDiagResolventEntry_sub_dysonRightEntry_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hn : 0 < n) {d : ℝ} (hd : 1 ≤ d)
    (hd_ratio : (p : ℝ) / n ≤ d) {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ}
    (hγ : ∀ i k, |γ i k| ≤ γMax) {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {M₄ : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ}
    (hz_dom : z ∈ hlnContractDomain d γMax) (j : Fin p) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ‖(∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P) - dysonRightEntry γ z j‖ ≤
      (dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax) / Real.sqrt (n : ℝ) := by
  intro X
  have h1 := norm_integral_gramRightRes_sub_hlnDiagResolventEntry_le hn hγ hZ
    (mem_hlnContractDomain_iff.mp hz_dom).1 j
  have h2 := norm_integral_gramRightRes_sub_dysonRightEntry_le hn hd hd_ratio hγ hZ hz_dom j
  exact (((norm_sub_le _ _).trans_eq' (congrArg norm (by ring))).trans
    (add_le_add h2 h1)).trans_eq (by ring)

/-- **Normalized trace HLN-to-Dyson expectation bound**: for any test matrix `U` with `‖U j j‖ ≤ K`,
`‖(p : ℂ)⁻¹ * ∫ ω, (hlnDiagResolvent γ (X ω) z * U).trace ∂P -
    (p : ℂ)⁻¹ * (dysonRightSol γ z * U).trace‖ ≤
  K * (dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax) / Real.sqrt (n : ℝ)`. -/
theorem norm_integral_trace_hlnDiagResolvent_sub_dysonRightSol_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} (hp : 0 < p) (hn : 0 < n) {d : ℝ}
    (hd : 1 ≤ d) (hd_ratio : (p : ℝ) / n ≤ d) {γ : Matrix (Fin n) (Fin p) ℝ} {γMax : ℝ}
    (hγ : ∀ i k, |γ i k| ≤ γMax) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    {M₄ : ℝ} (hZ : IsStandardizedFourthMomentMatrix Z P M₄) (U : Matrix (Fin p) (Fin p) ℂ)
    {K : ℝ} (hU : ∀ j : Fin p, ‖U j j‖ ≤ K) {z : ℂ} (hz_dom : z ∈ hlnContractDomain d γMax) :
    let X : Ω → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((Z ω).map Complex.ofReal)
    ‖(p : ℂ)⁻¹ * (∫ ω, (hlnDiagResolvent γ (X ω) z * U).trace ∂P) -
        (p : ℂ)⁻¹ * (dysonRightSol γ z * U).trace‖ ≤
      K * (dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax) / Real.sqrt (n : ℝ) := by
  intro X
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hint_j (j : Fin p) := integrable_hlnDiagResolventEntry γ
    hZ.aemeasurable_entry (mem_hlnContractDomain_iff.mp hz_dom).1 j
  have htr_eq : (p : ℂ)⁻¹ * (∫ ω, (hlnDiagResolvent γ (X ω) z * U).trace ∂P) -
      (p : ℂ)⁻¹ * (dysonRightSol γ z * U).trace = (p : ℂ)⁻¹ * ∑ j : Fin p,
        ((∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P) - dysonRightEntry γ z j) * U j j := by
    simp only [hlnDiagResolvent_def, dysonRightSol_def, Matrix.trace, Matrix.diagonal_mul,
      Matrix.diag_apply]
    have hsum : ∫ ω, ∑ j : Fin p, hlnDiagResolventEntry γ (X ω) z j * U j j ∂P =
        ∑ j : Fin p, (∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P) * U j j := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hint_j j).mul_const (U j j)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    rw [hsum, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (sub_mul _ _ _).symm
  have hK_nn : 0 ≤ K := (norm_nonneg (U ⟨0, hp⟩ ⟨0, hp⟩)).trans (hU ⟨0, hp⟩)
  rw [htr_eq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (p : ℝ)⁻¹ * ‖∑ j : Fin p,
        ((∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P) - dysonRightEntry γ z j) * U j j‖
      ≤ (p : ℝ)⁻¹ * ∑ j : Fin p,
          ‖((∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂P) - dysonRightEntry γ z j) * U j j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ)⁻¹ * ∑ _j : Fin p,
          ((dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax) / Real.sqrt (n : ℝ)) * K := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        rw [norm_mul]
        exact mul_le_mul (norm_integral_hlnDiagResolventEntry_sub_dysonRightEntry_le hn hd hd_ratio
          hγ hZ hz_dom j) (hU j) (norm_nonneg _) (div_nonneg (add_nonneg
            (dysonApproxConst_nonneg z d M₄ γMax) (hlnApproxConst_nonneg z M₄ γMax))
            (Real.sqrt_nonneg _))
    _ = K * (dysonApproxConst z d M₄ γMax + hlnApproxConst z M₄ γMax) / Real.sqrt (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hp_pos.ne']

/-- **Zero-profile benchmark**: for `γ = 0` and any `z ∈ TauCeti.extNonnegReals`,
`gramRightRes (varianceProfileMul 0 Z) z = dysonRightSol 0 z` identically. -/
theorem gramRightRes_zero_profile_eq_dysonRightSol {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℂ)
    {z : ℂ} (hz : z ∈ TauCeti.extNonnegReals) :
    Matrix.gramRightRes (Matrix.varianceProfileMul (0 : Matrix (Fin n) (Fin p) ℝ) Z) z =
      dysonRightSol (0 : Matrix (Fin n) (Fin p) ℝ) z := by
  have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
  rw [show Matrix.varianceProfileMul (0 : Matrix (Fin n) (Fin p) ℝ) Z = 0 by ext i j; simp,
    Matrix.gramRightRes_def, Matrix.sampleGramRight_def, Matrix.conjTranspose_zero,
    Matrix.zero_mul, smul_zero, zero_sub,
    Matrix.inv_eq_right_inv (B := (-z⁻¹) • (1 : Matrix (Fin p) (Fin p) ℂ)) (by
      rw [neg_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm,
        Matrix.mul_one, smul_smul, mul_inv_cancel₀ hz0, one_smul]), dysonRightSol_def]
  ext j k; by_cases hjk : j = k <;> simp [hjk, dysonRightEntry_zero hz]

/-- **Rademacher Marchenko--Pastur benchmark**: for an all-ones variance profile and
`rademacherMatrixSlice k n p` (`n, p > 0`, `z = 10 * d * I`), `hlnDiagResolvent` approximates the
diagonal Marchenko--Pastur resolvent transform at rate `O(n^{-1/2})`. -/
theorem rademacher_norm_integral_hlnDiagResolvent_sub_dyson_le (k n p : ℕ) (hn : 0 < n)
    (hp : 0 < p) {d : ℝ} (hd : 1 ≤ d) (hd_ratio : (p : ℝ) / n ≤ d) (j : Fin p) :
    let γ : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
    let X : RademacherArraySpace → Matrix (Fin n) (Fin p) ℂ :=
      fun ω ↦ Matrix.varianceProfileMul γ ((rademacherMatrixSlice k n p ω).map Complex.ofReal)
    let z : ℂ := ((10 * d : ℝ) : ℂ) * I
    ‖(∫ ω, hlnDiagResolventEntry γ (X ω) z j ∂rademacherArrayMeasure) -
        resolventTransform (marchenkoPasturMeasure ((p : ℝ) / (n : ℝ))) z‖ ≤
      (dysonApproxConst z d 1 1 + hlnApproxConst z 1 1) / Real.sqrt (n : ℝ) := by
  intro γ X z
  have hd0 : 0 ≤ d := by linarith
  have hz_im : 0 < z.im := by simp [z]; linarith
  have hz_dom : z ∈ hlnContractDomain d 1 := mem_hlnContractDomain_iff.mpr ⟨hz_im, by
    rw [show ‖z‖ = 10 * d by simp [z, Complex.norm_real, Real.norm_of_nonneg hd0],
      show z.im = 10 * d by simp [z], div_self (by linarith)]; norm_num, by simp [z]; linarith⟩
  rw [← dysonRightEntry_eq_resolventTransform_marchenkoPastur γ hn hp
    (fun _ ↦ by simp [γ, div_eq_inv_mul])
    (fun _ ↦ by simp [γ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)])
    (TauCeti.mem_extNonnegReals_of_im_ne_zero hz_im.ne') j]
  exact norm_integral_hlnDiagResolventEntry_sub_dysonRightEntry_le hn hd hd_ratio
    (fun _ _ ↦ by simp [γ]) (isStandardizedFourthMomentMatrix_rademacherMatrixSlice k n p) hz_dom j

end DysonContraction

end ProbabilityTheory
