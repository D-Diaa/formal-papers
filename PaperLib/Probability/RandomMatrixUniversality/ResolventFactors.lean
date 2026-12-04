module

public import PaperLib.Probability.RandomMatrixUniversality.QuadraticMoments
public import PaperLib.Probability.RandomMatrixUniversality.SchurResolvent

/-!
# Resolvent Factor Calculus and Polynomial Envelope

Provides the good event, universal polynomial envelope, and minor-resolvent monomial calculus
supporting fluctuation averaging for Hermitian random matrices with independent centered
upper-triangular entries (`Measure.pi μ` on `BUpIdx N → ℂ`).

## Main declarations

* `ProbabilityTheory.fluctGoodEvent`, `ProbabilityTheory.isClosed_fluctGoodEvent`,
  `ProbabilityTheory.measurableSet_fluctGoodEvent`.
* `ProbabilityTheory.resEnvelope`, `ProbabilityTheory.integral_norm_pow_le_of_higher`,
  `ProbabilityTheory.integral_resEnvelope_pow_le`.
* `ProbabilityTheory.BResAtm`, `ProbabilityTheory.BResFac`, and rank-one splitting lemmas
  `ProbabilityTheory.BResFac.eval_eq_split`, `ProbabilityTheory.BResFac.eval_bound_and_meas`,
  `ProbabilityTheory.BResFac.norm_conjRawEval_le_of_good`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Good event and universal polynomial envelope -/

section GoodEvent

/-- Good event for fluctuation averaging at spectral parameter `z` and off-diagonal scale `B`. -/
def fluctGoodEvent {N : ℕ} (z : ℂ) (B : ℝ) : Set (BUpIdx N → ℂ) :=
  {x | (∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z‖ ≤ (8 * (‖z‖ + 1))⁻¹) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ B / (‖z‖ + 1) ^ 2)}

/-- Definitional expansion of `ProbabilityTheory.fluctGoodEvent`. -/
theorem fluctGoodEvent_def {N : ℕ} (z : ℂ) (B : ℝ) (x : BUpIdx N → ℂ) :
    x ∈ fluctGoodEvent z B ↔
      (∀ i : Fin N,
        ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (8 * (‖z‖ + 1))⁻¹) ∧
      (∀ i j : Fin N, i ≠ j →
        ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ B / (‖z‖ + 1) ^ 2) := Iff.rfl

@[simp] theorem fluctGoodEvent_empty_fin_zero (z : ℂ) (B : ℝ) :
    fluctGoodEvent (N := 0) z B = Set.univ := by
  ext x; simp [fluctGoodEvent_def]

/-- `fluctGoodEvent z B` is closed whenever `0 < z.im`. -/
theorem isClosed_fluctGoodEvent {N : ℕ} {z : ℂ} (hz : 0 < z.im) (B : ℝ) :
    IsClosed (fluctGoodEvent (N := N) z B) := by
  have hcont (i j : Fin N) :
      Continuous (fun x : BUpIdx N → ℂ ↦ (hermMatrixOfUpper x - z • 1)⁻¹ i j) := by
    simpa only [bMinRes_empty] using continuous_minorRes_hermMatrixOfUpper_apply ∅ hz i j
  have h1 : IsClosed {x : BUpIdx N → ℂ | ∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z‖ ≤ (8 * (‖z‖ + 1))⁻¹} := by
    have heq : {x : BUpIdx N → ℂ | ∀ i : Fin N,
        ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (8 * (‖z‖ + 1))⁻¹} =
        ⋂ i : Fin N, {x | ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (8 * (‖z‖ + 1))⁻¹} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le ((hcont i i).sub continuous_const).norm continuous_const
  have h2 : IsClosed {x : BUpIdx N → ℂ | ∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ B / (‖z‖ + 1) ^ 2} := by
    have heq : {x : BUpIdx N → ℂ | ∀ i j : Fin N, i ≠ j →
        ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ B / (‖z‖ + 1) ^ 2} =
        ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j),
          {x | ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ B / (‖z‖ + 1) ^ 2} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (hcont i j).norm continuous_const
  exact h1.inter h2

/-- `fluctGoodEvent z B` is measurable whenever `0 < z.im`. -/
theorem measurableSet_fluctGoodEvent {N : ℕ} {z : ℂ} (hz : 0 < z.im) (B : ℝ) :
    MeasurableSet (fluctGoodEvent (N := N) z B) :=
  (isClosed_fluctGoodEvent hz B).measurableSet

end GoodEvent

section EnvelopeAndMoments

private lemma sum_pow_le_card_pow_mul_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℕ) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, f i ^ p := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hconv := (convexOn_pow p).map_sum_le (t := s)
    (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := f)
    (fun _ _ ↦ inv_nonneg.mpr hcard.le)
    (by simp [hcard.ne']) (fun i hi ↦ Set.mem_Ici.mpr (hf i hi))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  rw [mul_pow, inv_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hcard.le p)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hcard.ne'), one_mul] at hmul
  have h1 : (s.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs.card_pos)
  have hsum_nn : 0 ≤ ∑ i ∈ s, f i ^ p :=
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hf i hi) p
  have hle : (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ p ≤ ∑ i ∈ s, f i ^ p :=
    mul_le_of_le_one_left hsum_nn h1
  exact hmul.trans (mul_le_mul_of_nonneg_left hle (pow_nonneg hcard.le p))

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have h := sum_pow_le_card_pow_mul_sum (s := (Finset.univ : Finset (Fin 2)))
    ⟨0, Finset.mem_univ _⟩ (f := fun i ↦ if i = 0 then a else b)
    (fun i _ ↦ by fin_cases i <;> simp [ha, hb]) p
  simpa [Fin.sum_univ_two] using h

private lemma add3_pow_le_three_pow_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : ℕ) :
    (a + b + c) ^ p ≤ (3 : ℝ) ^ p * (a ^ p + b ^ p + c ^ p) := by
  have h := sum_pow_le_card_pow_mul_sum (s := (Finset.univ : Finset (Fin 3)))
    ⟨0, Finset.mem_univ _⟩
    (f := fun i ↦ if i = 0 then a else if i = 1 then b else c)
    (fun i _ ↦ by fin_cases i <;> simp [ha, hb, hc]) p
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- Universal polynomial envelope dominating `1`, `‖z‖`, and all `‖(G^{(T)}_{ii})⁻¹‖`. -/
def resEnvelope {N : ℕ} (z : ℂ) (x : BUpIdx N → ℂ) : ℝ :=
  1 + ‖z‖ + ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ +
    z.im⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2

theorem resEnvelope_def {N : ℕ} (z : ℂ) (x : BUpIdx N → ℂ) :
    resEnvelope z x =
      1 + ‖z‖ + ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ +
        z.im⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2 := by rfl

theorem one_le_resEnvelope {N : ℕ} {z : ℂ} (hz : 0 < z.im) (x : BUpIdx N → ℂ) :
    1 ≤ resEnvelope z x := by
  rw [resEnvelope_def]
  have h1 : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h2 : 0 ≤ z.im⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hz.le)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith [norm_nonneg z]

theorem continuous_resEnvelope {N : ℕ} (z : ℂ) :
    Continuous (resEnvelope (N := N) z) := by
  unfold resEnvelope
  have hc (a b : Fin N) : Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x a b) :=
    continuous_hermMatrixOfUpper_apply a b
  fun_prop

private lemma hermMatrixOfUpper_mergeRow_eq {N : ℕ} (i : Fin N) (x y : BUpIdx N → ℂ)
    (a b : Fin N) :
    hermMatrixOfUpper (mergeRow i x y) a b = hermMatrixOfUpper x a b ∨
      hermMatrixOfUpper (mergeRow i x y) a b = hermMatrixOfUpper y a b := by
  rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def, hermMatrixOfUpper_def]
  by_cases h1 : a ≤ b
  · by_cases h2 : a = b
    · subst h2
      by_cases hm : (⟨(a, a), le_rfl⟩ : BUpIdx N) ∈ rowSet i
      · right; simp [mergeRow_def, hm]
      · left; simp [mergeRow_def, hm]
    · by_cases hm : (⟨(a, b), h1⟩ : BUpIdx N) ∈ rowSet i
      · right; simp [h1, h2, mergeRow_def, hm]
      · left; simp [h1, h2, mergeRow_def, hm]
  · have hba : b ≤ a := le_of_not_ge h1
    by_cases hm : (⟨(b, a), hba⟩ : BUpIdx N) ∈ rowSet i
    · right; simp [h1, mergeRow_def, hm]
    · left; simp [h1, mergeRow_def, hm]

theorem resEnvelope_mergeRow_le {N : ℕ} {z : ℂ} (hz : 0 < z.im) (i : Fin N)
    (x y : BUpIdx N → ℂ) :
    resEnvelope z (mergeRow i x y) ≤ resEnvelope z x + resEnvelope z y := by
  rw [resEnvelope_def, resEnvelope_def, resEnvelope_def]
  have h1 : ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper (mergeRow i x y) a b‖ ≤
      (∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖) +
        ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper y a b‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rcases hermMatrixOfUpper_mergeRow_eq i x y a b with h | h <;> rw [h] <;>
      linarith [norm_nonneg (hermMatrixOfUpper x a b), norm_nonneg (hermMatrixOfUpper y a b)]
  have h2 : ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper (mergeRow i x y) a b‖ ^ 2 ≤
      (∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2) +
        ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper y a b‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rcases hermMatrixOfUpper_mergeRow_eq i x y a b with h | h <;> rw [h] <;>
      linarith [sq_nonneg ‖hermMatrixOfUpper x a b‖, sq_nonneg ‖hermMatrixOfUpper y a b‖]
  have hz_nn : 0 ≤ z.im⁻¹ := inv_nonneg.mpr hz.le
  nlinarith [norm_nonneg z]

theorem norm_inv_minorRes_self_le_resEnvelope {N : ℕ} (T : Finset (Fin N)) {z : ℂ}
    (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) (x : BUpIdx N → ℂ) :
    ‖(bMinRes (hermMatrixOfUpper x) T z i i)⁻¹‖ ≤ resEnvelope z x := by
  have h := norm_inv_minorRes_self_le (isHermitian_hermMatrixOfUpper x) T hz hi
  have h1 : ‖hermMatrixOfUpper x i i‖ ≤
      ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ := by
    refine le_trans ?_ (Finset.single_le_sum
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg (hermMatrixOfUpper x a b))
      (Finset.mem_univ i))
    exact Finset.single_le_sum (fun b _ ↦ norm_nonneg (hermMatrixOfUpper x i b))
      (Finset.mem_univ i)
  have h2 : ∑ a : Fin N, ‖hermMatrixOfUpper x a i‖ ^ 2 ≤
      ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2 :=
    Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖hermMatrixOfUpper x a b‖) (Finset.mem_univ i)
  rw [resEnvelope_def]
  have hz_nn : 0 ≤ z.im⁻¹ := inv_nonneg.mpr hz.le
  nlinarith

private lemma norm_hermMatrixOfUpper_le {N : ℕ} (x : BUpIdx N → ℂ) (a b : Fin N) :
    ‖hermMatrixOfUpper x a b‖ ≤
      ‖x (if h : a ≤ b then ⟨(a, b), h⟩ else ⟨(b, a), le_of_not_ge h⟩)‖ := by
  rw [hermMatrixOfUpper_def]
  by_cases h1 : a ≤ b
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : a = b
    · subst h2
      simpa [Complex.norm_real] using Complex.abs_re_le_norm (x ⟨(a, a), le_rfl⟩)
    · simp [h2]
  · simp [h1]

/-- Lower-order moment bound extracted from a higher-order rescaled moment bound. -/
theorem integral_norm_pow_le_of_higher {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {N r Q : ℕ} (hN : 1 ≤ N) (hrQ : r ≤ Q) {M : ℝ}
    {f : α → ℂ} (hf : MemLp f Q P)
    (hQ : ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ Q ∂P ≤ M) :
    Integrable (fun ω ↦ ‖f ω‖ ^ r) P ∧
      ∫ ω, ‖f ω‖ ^ r ∂P ≤ (1 + M) / (Real.sqrt N) ^ r := by
  have hsq_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hfm : AEStronglyMeasurable f P := hf.aestronglyMeasurable
  have hfQ_int : Integrable (fun ω ↦ ‖f ω‖ ^ Q) P := hf.integrable_norm_pow'
  have hscaled_le : ∀ ω, ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ r ≤
      1 + ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ Q := fun ω ↦ by
    rcases le_total ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ 1 with h1 | h1
    · linarith [pow_le_one₀ (norm_nonneg _) h1 (n := r),
        pow_nonneg (norm_nonneg (((Real.sqrt N : ℝ) : ℂ) * f ω)) Q]
    · linarith [pow_le_pow_right₀ h1 hrQ]
  have hscaled_Q_int : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ Q) P := by
    have heq : (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ Q) =
        fun ω ↦ (Real.sqrt N) ^ Q * ‖f ω‖ ^ Q := by
      funext ω; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow]
    rw [heq]; exact hfQ_int.const_mul _
  have hscaled_r_int : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ r) P := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hscaled_Q_int)
      ((hfm.const_mul _).norm.pow r) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hscaled_le ω
  have hfr_int : Integrable (fun ω ↦ ‖f ω‖ ^ r) P := by
    have heq : (fun ω ↦ ‖f ω‖ ^ r) =
        fun ω ↦ ((Real.sqrt N) ^ r)⁻¹ * ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ r := by
      funext ω
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow,
        inv_mul_cancel_left₀ (pow_ne_zero r hsq_pos.ne')]
    rw [heq]; exact hscaled_r_int.const_mul _
  refine ⟨hfr_int, ?_⟩
  have hint_scaled : ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ r ∂P ≤ 1 + M := by
    calc ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ r ∂P
        ≤ ∫ ω, (1 + ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ Q) ∂P :=
          integral_mono hscaled_r_int ((integrable_const (1 : ℝ)).add hscaled_Q_int) hscaled_le
      _ = 1 + ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ Q ∂P := by
          rw [integral_add (integrable_const (1 : ℝ)) hscaled_Q_int, integral_const]; simp
      _ ≤ 1 + M := by linarith
  have heq : ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * f ω‖ ^ r ∂P =
      (Real.sqrt N) ^ r * ∫ ω, ‖f ω‖ ^ r ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow]
  rw [heq] at hint_scaled
  exact (le_div_iff₀ (pow_pos hsq_pos r)).mpr (by linarith)

/-- Integrability and explicit polynomial moment bound for `resEnvelope z x ^ P`. -/
theorem integral_resEnvelope_pow_le {N P : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) {M : ℝ} (hM_ge : 1 ≤ M)
    (hLp : ∀ p : BUpIdx N, MemLp (fun w : ℂ ↦ w) ((2 * P : ℕ) : ℝ≥0∞) (μ p))
    (hM : ∀ p : BUpIdx N,
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (2 * P) ∂(μ p) ≤ M) :
    Integrable (fun x ↦ (resEnvelope z x) ^ P) (Measure.pi μ) ∧
      ∫ x, (resEnvelope z x) ^ P ∂(Measure.pi μ) ≤
        (3 * (N : ℝ) ^ 2) ^ (P + 1) * (4 * M) * (1 + ‖z‖ + z.im⁻¹) ^ P := by
  set ν := Measure.pi μ
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have hne_prod : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
  have hcoord (p : BUpIdx N) (r : ℕ) (hr : r ≤ 2 * P) :
      Integrable (fun x : BUpIdx N → ℂ ↦ ‖x p‖ ^ r) ν ∧
        ∫ x : BUpIdx N → ℂ, ‖x p‖ ^ r ∂ν ≤ 1 + M := by
    have hmp := measurePreserving_eval μ p
    have ⟨hint, hbd⟩ := integral_norm_pow_le_of_higher hN hr (hLp p) (hM p)
    refine ⟨hmp.integrable_comp_of_integrable hint, ?_⟩
    have heq : ∫ x : BUpIdx N → ℂ, ‖x p‖ ^ r ∂ν = ∫ w, ‖w‖ ^ r ∂(μ p) := by
      have h1 := (integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)).symm
      rw [hmp.map_eq] at h1
      exact h1
    rw [heq]
    exact hbd.trans (div_le_self (by linarith) (one_le_pow₀ hsq_ge1))
  have hentry (a b : Fin N) (r : ℕ) (hr : r ≤ 2 * P) :
      Integrable (fun x : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper x a b‖ ^ r) ν ∧
        ∫ x : BUpIdx N → ℂ, ‖hermMatrixOfUpper x a b‖ ^ r ∂ν ≤ 1 + M := by
    let p : BUpIdx N := if h : a ≤ b then ⟨(a, b), h⟩ else ⟨(b, a), le_of_not_ge h⟩
    have ⟨hint_p, hbd_p⟩ := hcoord p r hr
    have hpt : ∀ x : BUpIdx N → ℂ, ‖hermMatrixOfUpper x a b‖ ^ r ≤ ‖x p‖ ^ r :=
      fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_hermMatrixOfUpper_le x a b) r
    have hint_ab : Integrable (fun x ↦ ‖hermMatrixOfUpper x a b‖ ^ r) ν :=
      Integrable.mono' hint_p
        (((continuous_hermMatrixOfUpper_apply a b).norm.pow r).aestronglyMeasurable)
        (ae_of_all ν fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
    exact ⟨hint_ab, (integral_mono hint_ab hint_p hpt).trans hbd_p⟩
  let U (x : BUpIdx N → ℂ) : ℝ :=
    (3 : ℝ) ^ P * ((1 + ‖z‖) ^ P +
      ((N : ℝ) ^ 2) ^ P * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ P +
      (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
        ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ (2 * P))
  have hpt : ∀ x : BUpIdx N → ℂ, (resEnvelope z x) ^ P ≤ U x := fun x ↦ by
    have ha : 0 ≤ 1 + ‖z‖ := by positivity
    have hb : 0 ≤ ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hc : 0 ≤ z.im⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hz.le)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3 := add3_pow_le_three_pow_mul ha hb hc P
    have hb_pow : (∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖) ^ P ≤
        ((N : ℝ) ^ 2) ^ P * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ P := by
      have hcard : ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ) = (N : ℝ) ^ 2 := by
        simp [sq]
      have hs := sum_pow_le_card_pow_mul_sum hne_prod
        (f := fun p ↦ ‖hermMatrixOfUpper x p.1 p.2‖) (fun _ _ ↦ norm_nonneg _) P
      rw [hcard, Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
      exact hs
    have hc_pow :
        (z.im⁻¹ * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ 2) ^ P ≤
        (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
          ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ (2 * P) := by
      rw [mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hz.le) P)
      have hcard : ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ) = (N : ℝ) ^ 2 := by
        simp [sq]
      have hs := sum_pow_le_card_pow_mul_sum hne_prod
        (f := fun p ↦ ‖hermMatrixOfUpper x p.1 p.2‖ ^ 2) (fun _ _ ↦ sq_nonneg _) P
      rw [hcard, Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
      simpa only [← pow_mul] using hs
    have hmul : (3 : ℝ) ^ P *
        ((1 + ‖z‖) ^ P + (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖) ^ P +
          (z.im⁻¹ * ∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ 2) ^ P) ≤ U x := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    exact h3.trans hmul
  have hsum_int (r : ℕ) (hr : r ≤ 2 * P) :
      Integrable (fun x ↦ ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ r) ν ∧
        ∫ x, (∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ r) ∂ν ≤
          (N : ℝ) ^ 2 * (1 + M) := by
    have hint : Integrable
        (fun x ↦ ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ r) ν :=
      integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hentry a b r hr).1
    refine ⟨hint, ?_⟩
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hentry a b r hr).1]
    calc ∑ a : Fin N, ∫ x, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ r ∂ν
        = ∑ a : Fin N, ∑ b : Fin N, ∫ x, ‖hermMatrixOfUpper x a b‖ ^ r ∂ν :=
          Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ (hentry a b r hr).1
      _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, (1 + M) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hentry a b r hr).2
      _ = (N : ℝ) ^ 2 * (1 + M) := by simp [sq]; ring
  have ⟨hsumP_int, hI1⟩ := hsum_int P (by omega)
  have ⟨hsum2P_int, hI2⟩ := hsum_int (2 * P) le_rfl
  have hU_int : Integrable U ν :=
    (((integrable_const ((1 + ‖z‖) ^ P)).add (hsumP_int.const_mul _)).add
      (hsum2P_int.const_mul _)).const_mul _
  have hEnv_int : Integrable (fun x ↦ (resEnvelope z x) ^ P) ν :=
    Integrable.mono' hU_int (((continuous_resEnvelope z).pow P).aestronglyMeasurable)
      (ae_of_all ν fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith [one_le_resEnvelope hz x]) P)]
        exact hpt x)
  refine ⟨hEnv_int, (integral_mono hEnv_int hU_int hpt).trans ?_⟩
  have hU_eq : ∫ x, U x ∂ν = (3 : ℝ) ^ P * ((1 + ‖z‖) ^ P +
      ((N : ℝ) ^ 2) ^ P * ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ P) ∂ν +
      (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
        ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ (2 * P)) ∂ν) := by
    have hA : Integrable (fun x ↦ (1 + ‖z‖) ^ P +
        ((N : ℝ) ^ 2) ^ P * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ P) ν :=
      (integrable_const _).add (hsumP_int.const_mul _)
    have hB : Integrable (fun x ↦ (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
        ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ (2 * P)) ν :=
      hsum2P_int.const_mul _
    change ∫ x, (3 : ℝ) ^ P * (((1 + ‖z‖) ^ P +
        ((N : ℝ) ^ 2) ^ P * ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ P) +
        (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
          ∑ a : Fin N, ∑ b : Fin N, ‖hermMatrixOfUpper x a b‖ ^ (2 * P)) ∂ν = _
    rw [integral_const_mul, integral_add hA hB,
      integral_add (integrable_const _) (hsumP_int.const_mul _),
      integral_const, integral_const_mul, integral_const_mul]
    simp
  rw [hU_eq]
  set Z : ℝ := 1 + ‖z‖ + z.im⁻¹
  have hZ_ge1 : 1 ≤ Z := by linarith [norm_nonneg z, inv_nonneg.mpr hz.le]
  have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have ht1 : (1 + ‖z‖) ^ P ≤ ((N : ℝ) ^ 2) ^ (P + 1) * M * Z ^ P := by
    have h1 : (1 + ‖z‖) ^ P ≤ Z ^ P :=
      pow_le_pow_left₀ (by positivity) (by linarith [inv_nonneg.mpr hz.le]) P
    have h2 : (1 : ℝ) ≤ ((N : ℝ) ^ 2) ^ (P + 1) * M :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN2_ge1) hM_ge
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Z) P]
  have ht2 :
      ((N : ℝ) ^ 2) ^ P * ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ P) ∂ν ≤
      ((N : ℝ) ^ 2) ^ (P + 1) * (2 * M) * Z ^ P := by
    have h1 : ((N : ℝ) ^ 2) ^ P * ((N : ℝ) ^ 2 * (1 + M)) =
        ((N : ℝ) ^ 2) ^ (P + 1) * (1 + M) := by rw [pow_succ]; ring
    have hZ_pow : 1 ≤ Z ^ P := one_le_pow₀ hZ_ge1
    calc ((N : ℝ) ^ 2) ^ P * ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ P) ∂ν
        ≤ ((N : ℝ) ^ 2) ^ P * ((N : ℝ) ^ 2 * (1 + M)) :=
          mul_le_mul_of_nonneg_left hI1 (by positivity)
      _ = ((N : ℝ) ^ 2) ^ (P + 1) * (1 + M) := h1
      _ ≤ ((N : ℝ) ^ 2) ^ (P + 1) * (2 * M) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((N : ℝ) ^ 2) ^ (P + 1) * (2 * M) * Z ^ P :=
          le_mul_of_one_le_right (by positivity) hZ_pow
  have ht3 : (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
      ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ (2 * P)) ∂ν ≤
      ((N : ℝ) ^ 2) ^ (P + 1) * (2 * M) * Z ^ P := by
    have h1 : (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P * ((N : ℝ) ^ 2 * (1 + M)) =
        ((N : ℝ) ^ 2) ^ (P + 1) * (1 + M) * (z.im⁻¹) ^ P := by rw [pow_succ]; ring
    have h2 : (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
        ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ (2 * P)) ∂ν ≤
        ((N : ℝ) ^ 2) ^ (P + 1) * (1 + M) * (z.im⁻¹) ^ P := by
      calc _ ≤ (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P * ((N : ℝ) ^ 2 * (1 + M)) :=
            mul_le_mul_of_nonneg_left hI2 (by positivity)
        _ = _ := h1
    have h3 : (z.im⁻¹) ^ P ≤ Z ^ P :=
      pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (by linarith [norm_nonneg z]) P
    have h4 : (1 + M) * (z.im⁻¹) ^ P ≤ (2 * M) * Z ^ P :=
      mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    exact h2.trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by positivity))
  have hsum_le : (1 + ‖z‖) ^ P +
      ((N : ℝ) ^ 2) ^ P * ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ P) ∂ν +
      (z.im⁻¹) ^ P * ((N : ℝ) ^ 2) ^ P *
        ∫ x, (∑ a, ∑ b, ‖hermMatrixOfUpper x a b‖ ^ (2 * P)) ∂ν ≤
      5 * ((N : ℝ) ^ 2) ^ (P + 1) * M * Z ^ P := by
    calc _ ≤ ((N : ℝ) ^ 2) ^ (P + 1) * M * Z ^ P +
          ((N : ℝ) ^ 2) ^ (P + 1) * (2 * M) * Z ^ P +
          ((N : ℝ) ^ 2) ^ (P + 1) * (2 * M) * Z ^ P := add_le_add (add_le_add ht1 ht2) ht3
      _ = 5 * ((N : ℝ) ^ 2) ^ (P + 1) * M * Z ^ P := by ring
  calc (3 : ℝ) ^ P * _
      ≤ (3 : ℝ) ^ P * (5 * ((N : ℝ) ^ 2) ^ (P + 1) * M * Z ^ P) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (3 : ℝ) ^ (P + 1) * ((N : ℝ) ^ 2) ^ (P + 1) * (4 * M) * Z ^ P := by
        rw [show (3 : ℝ) ^ (P + 1) = (3 : ℝ) ^ P * 3 by rw [pow_succ]]
        have hnn : 0 ≤ (3 : ℝ) ^ P * ((N : ℝ) ^ 2) ^ (P + 1) * M * Z ^ P := by positivity
        nlinarith
    _ = (3 * (N : ℝ) ^ 2) ^ (P + 1) * (4 * M) * Z ^ P := by rw [mul_pow]

end EnvelopeAndMoments

/-! ### Resolvent monomial factor calculus and rank-one splitting -/

section FactorCalculus

/-- Elementary minor resolvent atom: off-diagonal entry `G^{(T)}_{xy}` or
inverse diagonal entry `(G^{(T)}_{xx})⁻¹`. -/
inductive BResAtm (N : ℕ) where
  | off (T : Finset (Fin N)) (x y : Fin N)
  | invDiag (T : Finset (Fin N)) (x : Fin N)

/-- Evaluate a minor resolvent atom at spectral parameter `z` and upper-triangular data `x`. -/
def BResAtm.eval {N : ℕ} : BResAtm N → ℂ → (BUpIdx N → ℂ) → ℂ
  | .off T a b, z, x => bMinRes (hermMatrixOfUpper x) T z a b
  | .invDiag T a, z, x => (bMinRes (hermMatrixOfUpper x) T z a a)⁻¹

/-- Deleted index set `T` of a minor resolvent atom. -/
def BResAtm.T {N : ℕ} : BResAtm N → Finset (Fin N)
  | .off T _ _ => T
  | .invDiag T _ => T

/-- `true` for an off-diagonal atom, `false` for an inverse-diagonal atom. -/
def BResAtm.isOff {N : ℕ} : BResAtm N → Bool
  | .off _ _ _ => true
  | .invDiag _ _ => false

/-- Validity predicate ensuring `T.card ≤ m` and all evaluated indices lie outside `T`. -/
def BResAtm.Valid {N : ℕ} : BResAtm N → ℕ → Prop
  | .off T a b, m => T.card ≤ m ∧ a ∉ T ∧ b ∉ T ∧ a ≠ b
  | .invDiag T a, m => T.card ≤ m ∧ a ∉ T

/-- Freshness predicate ensuring index `k` does not appear in a minor resolvent atom. -/
def BResAtm.Fresh {N : ℕ} : BResAtm N → Fin N → Prop
  | .off T a b, k => k ∉ T ∧ a ≠ k ∧ b ≠ k
  | .invDiag T a, k => k ∉ T ∧ a ≠ k

/-- Insert index `k` into the minor set `T` of an atom. -/
def BResAtm.shift {N : ℕ} : BResAtm N → Fin N → BResAtm N
  | .off T a b, k => .off (insert k T) a b
  | .invDiag T a, k => .invDiag (insert k T) a

/-- Rank-one update remainder `a - a.shift k` encoded as sign times product of atoms. -/
def BResAtm.diff {N : ℕ} : BResAtm N → Fin N → ℂ × List (BResAtm N)
  | .off T a b, k => (1, [.off T a k, .off T k b, .invDiag T k])
  | .invDiag T a, k => (-1, [.off T a k, .off T k a, .invDiag T k,
      .invDiag T a, .invDiag (insert k T) a])

private lemma BResAtm.valid_mono {N : ℕ} {a : BResAtm N} {m n : ℕ}
    (hv : a.Valid m) (hmn : m ≤ n) :
    a.Valid n := by
  cases a with
  | off T u v => exact ⟨hv.1.trans hmn, hv.2⟩
  | invDiag T u => exact ⟨hv.1.trans hmn, hv.2⟩

private lemma BResAtm.continuous_eval {N : ℕ} {z : ℂ} (hz : 0 < z.im) (a : BResAtm N) {m : ℕ}
    (hval : a.Valid m) :
    Continuous (fun x : BUpIdx N → ℂ ↦ a.eval z x) := by
  cases a with
  | off T u v => exact continuous_minorRes_hermMatrixOfUpper_apply T hz u v
  | invDiag T u =>
    exact (continuous_minorRes_hermMatrixOfUpper_apply T hz u u).inv₀ fun x ↦
      minorRes_self_ne_zero (isHermitian_hermMatrixOfUpper x) T hz hval.2

private lemma BResAtm.indepOfRow_shift {N : ℕ} (k : Fin N) (z : ℂ) (a : BResAtm N) :
    IndepOfRow k (fun x ↦ (a.shift k).eval z x) := by
  rw [indepOfRow_def]
  intro x y
  cases a with
  | off T u v =>
    simp only [BResAtm.shift, BResAtm.eval,
      minorRes_hermMatrixOfUpper_mergeRow_of_mem _ _ (Finset.mem_insert_self k T)]
  | invDiag T u =>
    simp only [BResAtm.shift, BResAtm.eval,
      minorRes_hermMatrixOfUpper_mergeRow_of_mem _ _ (Finset.mem_insert_self k T)]

private lemma BResAtm.eval_sub_shift {N : ℕ} {z : ℂ} (hz : 0 < z.im) {k : Fin N} {m : ℕ}
    {a : BResAtm N} (hv : a.Valid m) (hf : a.Fresh k) (x : BUpIdx N → ℂ) :
    a.eval z x - (a.shift k).eval z x =
      (a.diff k).1 * ((a.diff k).2.map fun b ↦ b.eval z x).prod := by
  cases a with
  | off T u v =>
    rcases hv with ⟨_, huT, hvT, _⟩
    rcases hf with ⟨hkT, huk, hvk⟩
    have hu' : u ∉ insert k T := by simp [huk, huT]
    have hv' : v ∉ insert k T := by simp [hvk, hvT]
    have hupd := minorRes_update (isHermitian_hermMatrixOfUpper x) T hz hkT hu' hv'
    simp only [BResAtm.eval, BResAtm.shift, BResAtm.diff, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, one_mul, mul_one]
    nth_rw 1 [hupd]
    rw [div_eq_mul_inv]
    ring
  | invDiag T u =>
    rcases hv with ⟨_, huT⟩
    rcases hf with ⟨hkT, huk⟩
    have hu' : u ∉ insert k T := by simp [huk, huT]
    have hupd := inv_minorRes_self_update (isHermitian_hermMatrixOfUpper x) T hz hkT hu'
    simp only [BResAtm.eval, BResAtm.shift, BResAtm.diff, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    nth_rw 1 [hupd]
    rw [div_eq_mul_inv, mul_inv, mul_inv]
    ring

private lemma BResAtm.valid_shift {N : ℕ} {k : Fin N} {m : ℕ} {a : BResAtm N}
    (hv : a.Valid m) (hf : a.Fresh k) : (a.shift k).Valid (m + 1) := by
  cases a with
  | off T u v =>
    rcases hv with ⟨hc, huT, hvT, huv⟩
    rcases hf with ⟨_, huk, hvk⟩
    exact ⟨(Finset.card_insert_le k T).trans (Nat.add_le_add_right hc 1),
      by simp [huk, huT], by simp [hvk, hvT], huv⟩
  | invDiag T u =>
    rcases hv with ⟨hc, huT⟩
    rcases hf with ⟨_, huk⟩
    exact ⟨(Finset.card_insert_le k T).trans (Nat.add_le_add_right hc 1), by simp [huk, huT]⟩

private lemma BResAtm.fresh_shift {N : ℕ} {k k' : Fin N} (hkk' : k' ≠ k) {a : BResAtm N}
    (hf : a.Fresh k') : (a.shift k).Fresh k' := by
  cases a with
  | off T u v => exact ⟨by simp [hkk', hf.1], hf.2.1, hf.2.2⟩
  | invDiag T u => exact ⟨by simp [hkk', hf.1], hf.2⟩

private lemma BResAtm.valid_diff {N : ℕ} {k : Fin N} {m : ℕ} {a : BResAtm N}
    (hv : a.Valid m) (hf : a.Fresh k) :
    ∀ b ∈ (a.diff k).2, b.Valid (m + 1) := by
  cases a with
  | off T u v =>
    rcases hv with ⟨hc, huT, hvT, _⟩
    rcases hf with ⟨hkT, huk, hvk⟩
    intro b hb
    simp only [BResAtm.diff, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨hc.trans (Nat.le_succ m), huT, hkT, huk⟩
    · exact ⟨hc.trans (Nat.le_succ m), hkT, hvT, hvk.symm⟩
    · exact ⟨hc.trans (Nat.le_succ m), hkT⟩
  | invDiag T u =>
    rcases hv with ⟨hc, huT⟩
    rcases hf with ⟨hkT, huk⟩
    intro b hb
    simp only [BResAtm.diff, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc.trans (Nat.le_succ m), huT, hkT, huk⟩
    · exact ⟨hc.trans (Nat.le_succ m), hkT, huT, huk.symm⟩
    · exact ⟨hc.trans (Nat.le_succ m), hkT⟩
    · exact ⟨hc.trans (Nat.le_succ m), huT⟩
    · exact ⟨(Finset.card_insert_le k T).trans (Nat.add_le_add_right hc 1), by simp [huk, huT]⟩

private lemma BResAtm.fresh_diff {N : ℕ} {k k' : Fin N} (hkk' : k' ≠ k) {a : BResAtm N}
    (hf : a.Fresh k') :
    ∀ b ∈ (a.diff k).2, b.Fresh k' := by
  cases a with
  | off T u v =>
    rcases hf with ⟨hk'T, huk', hvk'⟩
    intro b hb
    simp only [BResAtm.diff, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨hk'T, huk', hkk'.symm⟩
    · exact ⟨hk'T, hkk'.symm, hvk'⟩
    · exact ⟨hk'T, hkk'.symm⟩
  | invDiag T u =>
    rcases hf with ⟨hk'T, huk'⟩
    intro b hb
    simp only [BResAtm.diff, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hk'T, huk', hkk'.symm⟩
    · exact ⟨hk'T, hkk'.symm, huk'⟩
    · exact ⟨hk'T, hkk'.symm⟩
    · exact ⟨hk'T, huk'⟩
    · exact ⟨by simp [hkk', hk'T], huk'⟩

private lemma BResAtm.norm_diff_sign {N : ℕ} (k : Fin N) (a : BResAtm N) :
    ‖(a.diff k).1‖ = 1 := by
  cases a <;> simp [BResAtm.diff]

private lemma list_mul_sum (c : ℂ) (L : List ℂ) :
    c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih, mul_add]

private lemma list_norm_prod (L : List ℂ) :
    ‖L.prod‖ = (L.map norm).prod := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [ih]

private lemma list_star_sum (L : List ℂ) :
    star L.sum = (L.map star).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [star_add, ih]

private lemma list_prod_sub_eq_sum {α : Type*} (f g : α → ℂ) :
    ∀ L : List α,
      (L.map f).prod - (L.map g).prod =
        ((List.finRange L.length).map fun j ↦
          (((L.take j.val).map g).prod * (f (L.get j) - g (L.get j)) *
            ((L.drop (j.val + 1)).map f).prod)).sum
  | [] => by simp
  | a :: rest => by
    have ih := list_prod_sub_eq_sum f g rest
    have hrange : List.finRange (rest.length + 1) =
        (0 : Fin (rest.length + 1)) :: (List.finRange rest.length).map Fin.succ :=
      List.finRange_succ
    simp only [List.map_cons, List.prod_cons, List.length_cons, hrange, List.sum_cons,
      List.take_zero, List.map_nil, List.prod_nil, one_mul, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
      List.map_map]
    have htail : ((List.finRange rest.length).map
        ((fun j : Fin (rest.length + 1) ↦
          (((a :: rest).take j.val).map g).prod *
            (f ((a :: rest)[j.val]) - g ((a :: rest)[j.val])) *
            ((rest.drop j.val).map f).prod) ∘ Fin.succ)).sum =
        g a * ((List.finRange rest.length).map fun j ↦
          (((rest.take j.val).map g).prod * (f (rest.get j) - g (rest.get j)) *
            ((rest.drop (j.val + 1)).map f).prod)).sum := by
      rw [list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_def, Fin.val_succ, List.take_succ_cons, List.map_cons,
        List.prod_cons, List.getElem_cons_succ, List.get_eq_getElem]
      ring
    rw [htail, ← ih]
    ring

/-- A single factor inside the `2q`-fold product: either a base factor `Q_u(-(G^{(T)}_{uu})⁻¹)`
or a product factor `Q_u(sign * ∏ atoms)`, optionally complex-conjugated. -/
inductive BResFac (N : ℕ) where
  | base (u : Fin N) (T : Finset (Fin N)) (conjFlag : Bool)
  | prod (u : Fin N) (sign : ℂ) (atoms : List (BResAtm N)) (conjFlag : Bool)

/-- Fluctuation index `u` of a resolvent factor. -/
def BResFac.u {N : ℕ} : BResFac N → Fin N
  | .base u _ _ => u
  | .prod u _ _ _ => u

/-- Conjugation flag of a resolvent factor. -/
def BResFac.conjFlag {N : ℕ} : BResFac N → Bool
  | .base _ _ c => c
  | .prod _ _ _ c => c

/-- Number of off-diagonal atoms in a resolvent factor. -/
def BResFac.offCount {N : ℕ} : BResFac N → ℕ
  | .base _ _ _ => 0
  | .prod _ _ atoms _ => atoms.countP (fun a ↦ a.isOff)

/-- Number of inverse-diagonal atoms in a resolvent factor. -/
def BResFac.invCount {N : ℕ} : BResFac N → ℕ
  | .base _ _ _ => 0
  | .prod _ _ atoms _ => atoms.countP (fun a ↦ !a.isOff)

/-- Effective `B`-power weight of a resolvent factor (`1` for base, `offCount` for product). -/
def BResFac.weight {N : ℕ} : BResFac N → ℕ
  | .base _ _ _ => 1
  | .prod _ _ atoms _ => atoms.countP (fun a ↦ a.isOff)

/-- Total number of atoms in a resolvent factor (`0` for base, `atoms.length` for product). -/
def BResFac.numAtoms {N : ℕ} : BResFac N → ℕ
  | .base _ _ _ => 0
  | .prod _ _ atoms _ => atoms.length

@[simp] theorem BResFac.u_base {N : ℕ} (u : Fin N) (T : Finset (Fin N)) (c : Bool) :
    (BResFac.base u T c).u = u := by rfl

@[simp] theorem BResFac.u_prod {N : ℕ} (u : Fin N) (s : ℂ) (atoms : List (BResAtm N))
    (c : Bool) :
    (BResFac.prod u s atoms c).u = u := by rfl

@[simp] theorem BResFac.weight_base {N : ℕ} (u : Fin N) (T : Finset (Fin N)) (c : Bool) :
    (BResFac.base u T c).weight = 1 := by rfl

@[simp] theorem BResFac.weight_prod {N : ℕ} (u : Fin N) (s : ℂ) (atoms : List (BResAtm N))
    (c : Bool) :
    (BResFac.prod u s atoms c).weight = atoms.countP (fun a ↦ a.isOff) := by rfl

private lemma BResFac.offCount_add_invCount {N : ℕ} (f : BResFac N) :
    f.offCount + f.invCount = f.numAtoms := by
  cases f with
  | base _ _ _ => rfl
  | prod _ _ atoms _ =>
    simp only [BResFac.offCount, BResFac.invCount, BResFac.numAtoms]
    induction atoms with
    | nil => simp
    | cons a rest ih =>
      simp only [List.countP_cons, List.length_cons]
      cases a.isOff <;> simp <;> omega

/-- Unconjugated pre-fluctuation evaluation of a resolvent factor. -/
def BResFac.rawEval {N : ℕ} : BResFac N → ℂ → (BUpIdx N → ℂ) → ℂ
  | .base u T _, z, x => -(bMinRes (hermMatrixOfUpper x) T z u u)⁻¹
  | .prod _ s atoms _, z, x => s * (atoms.map fun a ↦ a.eval z x).prod

/-- Optionally conjugated pre-fluctuation evaluation of a resolvent factor. -/
def BResFac.conjRawEval {N : ℕ} (f : BResFac N) (z : ℂ) (x : BUpIdx N → ℂ) : ℂ :=
  if f.conjFlag then star (f.rawEval z x) else f.rawEval z x

/-- Fluctuation-centered evaluation `Q_u(f.conjRawEval z)` of a resolvent factor. -/
def BResFac.eval {N : ℕ} (f : BResFac N) (ν : Measure (BUpIdx N → ℂ)) (z : ℂ)
    (x : BUpIdx N → ℂ) : ℂ :=
  fluctOp ν f.u (f.conjRawEval z) x

theorem BResFac.eval_def {N : ℕ} (f : BResFac N) (ν : Measure (BUpIdx N → ℂ)) (z : ℂ)
    (x : BUpIdx N → ℂ) :
    f.eval ν z x = fluctOp ν f.u (f.conjRawEval z) x := by rfl

theorem BResFac.eval_base_eq {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (z : ℂ)
    (u : Fin N) (T : Finset (Fin N)) (c : Bool) (x : BUpIdx N → ℂ) :
    (BResFac.base u T c).eval ν z x =
      if c then star (fluctOp ν u (fun w ↦ -(bMinRes (hermMatrixOfUpper w) T z u u)⁻¹) x)
      else fluctOp ν u (fun w ↦ -(bMinRes (hermMatrixOfUpper w) T z u u)⁻¹) x := by
  simp only [BResFac.eval, BResFac.u, BResFac.conjRawEval, BResFac.conjFlag,
    BResFac.rawEval, fluctOp_def, condRowExp_def]
  cases c
  · simp
  · simp only [↓reduceIte, star_sub, Complex.star_def, integral_conj]

/-- Structural validity invariant of a resolvent factor after at most `m` splitting steps. -/
def BResFac.Valid {N : ℕ} : BResFac N → ℕ → Prop
  | .base u T _, m => T.card ≤ m ∧ u ∉ T
  | .prod _ s atoms _, m =>
      ‖s‖ = 1 ∧
      (∀ a ∈ atoms, a.Valid m) ∧
      2 ≤ atoms.countP (fun a ↦ a.isOff) ∧
      atoms.countP (fun a ↦ !a.isOff) + 1 ≤ 2 * atoms.countP (fun a ↦ a.isOff) ∧
      atoms.countP (fun a ↦ a.isOff) ≤ 2 * m ∧
      atoms.countP (fun a ↦ !a.isOff) ≤ 2 * m + 1

/-- Freshness predicate ensuring index `k` does not appear anywhere in a resolvent factor. -/
def BResFac.Fresh {N : ℕ} : BResFac N → Fin N → Prop
  | .base u T _, k => k ∉ T ∧ u ≠ k
  | .prod u _ atoms _, k => u ≠ k ∧ ∀ a ∈ atoms, a.Fresh k

theorem BResFac.valid_base_iff {N : ℕ} (u : Fin N) (T : Finset (Fin N)) (c : Bool) (m : ℕ) :
    (BResFac.base u T c).Valid m ↔ T.card ≤ m ∧ u ∉ T := by rfl

theorem BResFac.fresh_base_iff {N : ℕ} (u : Fin N) (T : Finset (Fin N)) (c : Bool)
    (k : Fin N) :
    (BResFac.base u T c).Fresh k ↔ k ∉ T ∧ u ≠ k := by rfl

theorem BResFac.valid_mono {N : ℕ} {f : BResFac N} {m n : ℕ}
    (hv : f.Valid m) (hmn : m ≤ n) :
    f.Valid n := by
  cases f with
  | base u T c => exact ⟨hv.1.trans hmn, hv.2⟩
  | prod u s atoms c =>
    rcases hv with ⟨hs, hat, h2, hio, hm1, hm2⟩
    exact ⟨hs, fun a ha ↦ BResAtm.valid_mono (hat a ha) hmn, h2, hio, by omega, by omega⟩

theorem BResFac.weight_le_of_valid {N : ℕ} {f : BResFac N} {m : ℕ} (hm : 1 ≤ m)
    (hv : f.Valid m) : f.weight ≤ 2 * m := by
  cases f with
  | base _ _ _ => simp; omega
  | prod _ _ atoms _ =>
    rcases hv with ⟨_, _, _, _, hm1, _⟩
    simpa [BResFac.weight] using hm1

theorem BResFac.u_ne_of_fresh {N : ℕ} {f : BResFac N} {k : Fin N} (hf : f.Fresh k) :
    f.u ≠ k := by
  cases f with
  | base _ _ _ => exact hf.2
  | prod _ _ _ _ => exact hf.1

/-- Insert index `k` into every minor set of a resolvent factor. -/
def BResFac.shift {N : ℕ} : BResFac N → Fin N → BResFac N
  | .base u T c, k => .base u (insert k T) c
  | .prod u s atoms c, k => .prod u s (atoms.map fun a ↦ a.shift k) c

/-- Remainder terms in the rank-one splitting `f.eval = (f.shift k).eval + ∑ remList`. -/
def BResFac.remList {N : ℕ} : BResFac N → Fin N → List (BResFac N)
  | .base u T c, k =>
      [.prod u 1 [.off T u k, .off T k u, .invDiag T k,
        .invDiag T u, .invDiag (insert k T) u] c]
  | .prod u s atoms c, k =>
      (List.finRange atoms.length).map fun j ↦
        let d := (atoms.get j).diff k
        .prod u (s * d.1)
          (((atoms.take j.val).map fun a ↦ a.shift k) ++ d.2 ++ atoms.drop (j.val + 1)) c

@[simp] theorem BResFac.u_shift {N : ℕ} (k : Fin N) (f : BResFac N) :
    (f.shift k).u = f.u := by
  cases f <;> rfl

theorem BResFac.u_mem_remList {N : ℕ} {k : Fin N} {f t : BResFac N}
    (ht : t ∈ f.remList k) : t.u = f.u := by
  cases f with
  | base u T c =>
    simp only [BResFac.remList, List.mem_singleton] at ht
    subst ht; rfl
  | prod u s atoms c =>
    rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; rfl

@[simp] theorem BResFac.weight_shift {N : ℕ} (k : Fin N) (f : BResFac N) :
    (f.shift k).weight = f.weight := by
  cases f with
  | base _ _ _ => rfl
  | prod _ _ atoms _ =>
    simp only [BResFac.shift, BResFac.weight, List.countP_map]
    congr 1; funext a; cases a <;> rfl

theorem BResFac.indepOfRow_shift {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (k : Fin N)
    (z : ℂ) (f : BResFac N) :
    IndepOfRow k ((f.shift k).eval ν z) := by
  refine indepOfRow_fluctOp ν (f.shift k).u k ?_
  rw [indepOfRow_def]
  intro x y
  dsimp only [BResFac.conjRawEval]
  have hraw : (f.shift k).rawEval z (mergeRow k x y) = (f.shift k).rawEval z x := by
    cases f with
    | base u T c =>
      simp only [BResFac.shift, BResFac.rawEval,
        minorRes_hermMatrixOfUpper_mergeRow_of_mem _ _ (Finset.mem_insert_self k T)]
    | prod u s atoms c =>
      simp only [BResFac.shift, BResFac.rawEval, List.map_map]
      congr 2
      refine List.map_congr_left fun a _ ↦ ?_
      exact (indepOfRow_def k _).mp (BResAtm.indepOfRow_shift k z a) x y
  rw [hraw]

private lemma list_countP_take_add_drop {α : Type*} (p : α → Bool) (L : List α)
    (j : Fin L.length) :
    (L.take j.val).countP p + (if p (L.get j) then 1 else 0) +
      (L.drop (j.val + 1)).countP p = L.countP p := by
  have hsplit : L = L.take j.val ++ [L.get j] ++ L.drop (j.val + 1) := by
    have h1 := (List.take_append_drop j.val L).symm
    have h2 : L.drop j.val = L.get j :: L.drop (j.val + 1) := by
      rw [List.get_eq_getElem]
      exact List.drop_eq_getElem_cons j.isLt
    rw [h2] at h1
    exact h1.trans (by simp)
  conv_rhs => rw [hsplit]
  rw [List.countP_append, List.countP_append, List.countP_cons, List.countP_nil]
  simp

theorem BResFac.valid_shift {N : ℕ} {k : Fin N} {m : ℕ} {f : BResFac N}
    (hv : f.Valid m) (hf : f.Fresh k) : (f.shift k).Valid (m + 1) := by
  cases f with
  | base u T c =>
    exact ⟨(Finset.card_insert_le k T).trans (Nat.add_le_add_right hv.1 1),
      by simp [hf.2, hv.2]⟩
  | prod u s atoms c =>
    rcases hv with ⟨hs, hat, hoff2, hinv_off, hoff_m, hinv_m⟩
    have h1 : (atoms.map fun a ↦ a.shift k).countP (fun a ↦ a.isOff) =
        atoms.countP (fun a ↦ a.isOff) := by
      rw [List.countP_map]; congr 1; funext a; cases a <;> rfl
    have h2 : (atoms.map fun a ↦ a.shift k).countP (fun a ↦ !a.isOff) =
        atoms.countP (fun a ↦ !a.isOff) := by
      rw [List.countP_map]; congr 1; funext a; cases a <;> rfl
    refine ⟨hs, fun b hb ↦ ?_, by omega, by omega, by omega, by omega⟩
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact BResAtm.valid_shift (hat a ha) (hf.2 a ha)

theorem BResFac.fresh_shift {N : ℕ} {k k' : Fin N} (hkk' : k' ≠ k) {f : BResFac N}
    (hf : f.Fresh k') : (f.shift k).Fresh k' := by
  cases f with
  | base u T c => exact ⟨by simp [hkk', hf.1], hf.2⟩
  | prod u s atoms c =>
    refine ⟨hf.1, fun b hb ↦ ?_⟩
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact BResAtm.fresh_shift hkk' (hf.2 a ha)

theorem BResFac.remList_spec {N : ℕ} {k : Fin N} {m : ℕ} {f : BResFac N}
    (hv : f.Valid m) (hf : f.Fresh k) :
    ∀ t ∈ f.remList k,
      t.Valid (m + 1) ∧ f.weight + 1 ≤ t.weight ∧
        (∀ k' : Fin N, k' ≠ k → f.Fresh k' → t.Fresh k') := by
  cases f with
  | base u T c =>
    rcases hv with ⟨hc, huT⟩
    rcases hf with ⟨hkT, huk⟩
    intro t ht
    simp only [BResFac.remList, List.mem_singleton] at ht
    subst ht
    have hco : ([BResAtm.off T u k, BResAtm.off T k u, BResAtm.invDiag T k,
        BResAtm.invDiag T u, BResAtm.invDiag (insert k T) u]).countP
        (fun a ↦ a.isOff) = 2 := by
      simp [BResAtm.isOff]
    have hci : ([BResAtm.off T u k, BResAtm.off T k u, BResAtm.invDiag T k,
        BResAtm.invDiag T u, BResAtm.invDiag (insert k T) u]).countP
        (fun a ↦ !a.isOff) = 3 := by
      simp [BResAtm.isOff]
    refine ⟨⟨norm_one, fun b hb ↦ ?_, by omega, by omega, by omega, by omega⟩,
      by simp [BResFac.weight, hco], fun k' hkk' hfk' ↦ ⟨hfk'.2, fun b hb ↦ ?_⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hc.trans (Nat.le_succ m), huT, hkT, huk⟩
      · exact ⟨hc.trans (Nat.le_succ m), hkT, huT, huk.symm⟩
      · exact ⟨hc.trans (Nat.le_succ m), hkT⟩
      · exact ⟨hc.trans (Nat.le_succ m), huT⟩
      · exact ⟨(Finset.card_insert_le k T).trans (Nat.add_le_add_right hc 1),
          by simp [huk, huT]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hfk'.1, hfk'.2, hkk'.symm⟩
      · exact ⟨hfk'.1, hkk'.symm, hfk'.2⟩
      · exact ⟨hfk'.1, hkk'.symm⟩
      · exact ⟨hfk'.1, hfk'.2⟩
      · exact ⟨by simp [hkk', hfk'.1], hfk'.2⟩
  | prod u s atoms c =>
    rcases hv with ⟨hs, hat, hoff2, hinv_off, hoff_m, hinv_m⟩
    intro t ht
    rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
    set aj := atoms.get j
    have haj_mem : aj ∈ atoms := List.get_mem atoms j
    have haj_v : aj.Valid m := hat aj haj_mem
    have haj_f : aj.Fresh k := hf.2 aj haj_mem
    have htake_off : ((atoms.take j.val).map fun a ↦ a.shift k).countP (fun a ↦ a.isOff) =
        (atoms.take j.val).countP (fun a ↦ a.isOff) := by
      rw [List.countP_map]; congr 1; funext a; cases a <;> rfl
    have htake_inv : ((atoms.take j.val).map fun a ↦ a.shift k).countP (fun a ↦ !a.isOff) =
        (atoms.take j.val).countP (fun a ↦ !a.isOff) := by
      rw [List.countP_map]; congr 1; funext a; cases a <;> rfl
    have htot_off : (atoms.take j.val).countP (fun a ↦ a.isOff) +
        (if aj.isOff then 1 else 0) + (atoms.drop (j.val + 1)).countP (fun a ↦ a.isOff) =
        atoms.countP (fun a ↦ a.isOff) :=
      list_countP_take_add_drop (fun a : BResAtm N ↦ a.isOff) atoms j
    have htot_inv : (atoms.take j.val).countP (fun a ↦ !a.isOff) +
        (if !aj.isOff then 1 else 0) + (atoms.drop (j.val + 1)).countP (fun a ↦ !a.isOff) =
        atoms.countP (fun a ↦ !a.isOff) :=
      list_countP_take_add_drop (fun a : BResAtm N ↦ !a.isOff) atoms j
    have hdiff_off : (aj.diff k).2.countP (fun a ↦ a.isOff) = 2 := by
      cases aj <;> simp [BResAtm.diff, BResAtm.isOff]
    have hdiff_inv : (aj.diff k).2.countP (fun a ↦ !a.isOff) =
        if aj.isOff then 1 else 3 := by
      cases aj <;> simp [BResAtm.diff, BResAtm.isOff]
    have hnew_off :
        (((atoms.take j.val).map fun a ↦ a.shift k) ++ (aj.diff k).2 ++
            atoms.drop (j.val + 1)).countP (fun a ↦ a.isOff) =
          atoms.countP (fun a ↦ a.isOff) + (if aj.isOff then 1 else 2) := by
      simp only [List.countP_append, htake_off, hdiff_off]
      cases h : aj.isOff
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at htot_off ⊢; omega
      · simp only [h, ↓reduceIte] at htot_off ⊢; omega
    have hnew_inv :
        (((atoms.take j.val).map fun a ↦ a.shift k) ++ (aj.diff k).2 ++
            atoms.drop (j.val + 1)).countP (fun a ↦ !a.isOff) =
          atoms.countP (fun a ↦ !a.isOff) + (if aj.isOff then 1 else 2) := by
      simp only [List.countP_append, htake_inv, hdiff_inv]
      cases h : aj.isOff
      · simp only [h, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at htot_inv ⊢; omega
      · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htot_inv ⊢; omega
    have hδ_ge1 : 1 ≤ if aj.isOff then 1 else 2 := by cases aj.isOff <;> decide
    have hδ_le2 : (if aj.isOff then 1 else 2) ≤ 2 := by cases aj.isOff <;> decide
    refine ⟨⟨by rw [norm_mul, hs, BResAtm.norm_diff_sign, one_mul], fun b hb ↦ ?_,
      by omega, by omega, by omega, by omega⟩, by dsimp [BResFac.weight]; omega,
      fun k' hkk' hfk' ↦ ⟨hfk'.1, fun b hb ↦ ?_⟩⟩
    · simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        have ham : a ∈ atoms := List.mem_of_mem_take ha
        exact BResAtm.valid_shift (hat a ham) (hf.2 a ham)
      · exact BResAtm.valid_diff haj_v haj_f b hb
      · exact BResAtm.valid_mono (hat b (List.mem_of_mem_drop hb)) (Nat.le_succ m)
    · simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
        exact BResAtm.fresh_shift hkk' (hfk'.2 a (List.mem_of_mem_take ha))
      · exact BResAtm.fresh_diff hkk' (hfk'.2 aj haj_mem) b hb
      · exact hfk'.2 b (List.mem_of_mem_drop hb)

theorem BResFac.remList_length_le {N : ℕ} {m : ℕ} (k : Fin N) {f : BResFac N}
    (hv : f.Valid m) :
    (f.remList k).length ≤ 4 * m + 1 := by
  cases f with
  | base _ _ _ => simp [BResFac.remList]
  | prod u s atoms c =>
    have hsum := BResFac.offCount_add_invCount (.prod u s atoms c)
    simp only [BResFac.remList, List.length_map, List.length_finRange]
    simp only [BResFac.offCount, BResFac.invCount, BResFac.numAtoms] at hsum
    rcases hv with ⟨_, _, _, _, h1, h2⟩
    omega

private lemma BResFac.rawEval_eq_split {N : ℕ} {z : ℂ} (hz : 0 < z.im) {k : Fin N} {m : ℕ}
    {f : BResFac N} (hv : f.Valid m) (hf : f.Fresh k) (x : BUpIdx N → ℂ) :
    f.rawEval z x = (f.shift k).rawEval z x +
      ((f.remList k).map fun t ↦ t.rawEval z x).sum := by
  cases f with
  | base u T c =>
    rcases hv with ⟨_, huT⟩
    rcases hf with ⟨hkT, huk⟩
    have hu' : u ∉ insert k T := by simp [huk, huT]
    have hupd := inv_minorRes_self_update (isHermitian_hermMatrixOfUpper x) T hz hkT hu'
    simp only [BResFac.rawEval, BResFac.shift, BResFac.remList, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, one_mul, List.prod_cons, List.prod_nil, mul_one,
      BResAtm.eval]
    nth_rw 1 [hupd]
    rw [div_eq_mul_inv, mul_inv, mul_inv]
    ring
  | prod u s atoms c =>
    have htele := list_prod_sub_eq_sum (fun a : BResAtm N ↦ a.eval z x)
      (fun a : BResAtm N ↦ (a.shift k).eval z x) atoms
    have hsum_eq :
        (((BResFac.prod u s atoms c).remList k).map fun t ↦ t.rawEval z x).sum =
        s * ((List.finRange atoms.length).map fun j ↦
          (((atoms.take j.val).map fun a ↦ (a.shift k).eval z x).prod *
            ((atoms.get j).eval z x - ((atoms.get j).shift k).eval z x) *
            ((atoms.drop (j.val + 1)).map fun a ↦ a.eval z x).prod)).sum := by
      simp only [BResFac.remList, List.map_map]
      rw [list_mul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      have hsub := BResAtm.eval_sub_shift hz (hv.2.1 _ (List.get_mem atoms j))
        (hf.2 _ (List.get_mem atoms j)) x
      simp only [Function.comp_def, BResFac.rawEval, List.map_append, List.prod_append,
        List.map_map, hsub]
      ring
    rw [hsum_eq, ← htele]
    simp only [BResFac.rawEval, BResFac.shift, List.map_map]
    have hmap_shift :
        atoms.map ((fun a : BResAtm N ↦ a.eval z x) ∘ fun a ↦ a.shift k) =
          atoms.map (fun a ↦ (a.shift k).eval z x) := rfl
    rw [hmap_shift]
    ring

/-! ### Envelope bounds, continuity, good-event bounds, and splitting -/

theorem BResFac.continuous_conjRawEval {N : ℕ} {z : ℂ} (hz : 0 < z.im) {m : ℕ}
    {f : BResFac N} (hv : f.Valid m) :
    Continuous (f.conjRawEval z) := by
  have hraw : Continuous (f.rawEval z) := by
    cases f with
    | base u T c =>
      exact ((continuous_minorRes_hermMatrixOfUpper_apply T hz u u).inv₀ fun x ↦
        minorRes_self_ne_zero (isHermitian_hermMatrixOfUpper x) T hz hv.2).neg
    | prod u s atoms c =>
      refine continuous_const.mul (continuous_list_prod _ fun a ha ↦ ?_)
      exact BResAtm.continuous_eval hz a (hv.2.1 a ha)
  unfold BResFac.conjRawEval
  split_ifs
  · exact Complex.continuous_conj.comp hraw
  · exact hraw

theorem BResFac.norm_conjRawEval_le {N : ℕ} {z : ℂ} (hz : 0 < z.im) {m : ℕ}
    {f : BResFac N} (hv : f.Valid m) (x : BUpIdx N → ℂ) :
    ‖f.conjRawEval z x‖ ≤ (1 + z.im⁻¹) ^ (2 * m) * (resEnvelope z x) ^ (2 * m + 1) := by
  have hZ_nn : 0 ≤ 1 + z.im⁻¹ := by linarith [inv_nonneg.mpr hz.le]
  have hE_nn : 0 ≤ resEnvelope z x := by linarith [one_le_resEnvelope hz x]
  have hraw :
      ‖f.rawEval z x‖ ≤ (1 + z.im⁻¹) ^ (2 * m) * (resEnvelope z x) ^ (2 * m + 1) := by
    cases f with
    | base u T c =>
      have h1 := norm_inv_minorRes_self_le_resEnvelope T hz hv.2 x
      have h2 : resEnvelope z x ≤ (resEnvelope z x) ^ (2 * m + 1) :=
        le_self_pow₀ (one_le_resEnvelope hz x) (by omega)
      have h3 : (1 : ℝ) ≤ (1 + z.im⁻¹) ^ (2 * m) :=
        one_le_pow₀ (by linarith [inv_nonneg.mpr hz.le])
      simp only [BResFac.rawEval, norm_neg]
      nlinarith [one_le_resEnvelope hz x]
    | prod u s atoms c =>
      rcases hv with ⟨hs, hat, _, _, hoff_m, hinv_m⟩
      simp only [BResFac.rawEval, norm_mul, hs, one_mul, list_norm_prod, List.map_map]
      have hbound : ∀ L : List (BResAtm N), (∀ a ∈ L, a.Valid m) →
          (L.map fun a ↦ ‖a.eval z x‖).prod ≤
            (1 + z.im⁻¹) ^ (L.countP fun a ↦ a.isOff) *
              (resEnvelope z x) ^ (L.countP fun a ↦ !a.isOff) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons a rest ih =>
          intro hL
          have ha := hL a (by simp)
          have hih := ih fun b hb ↦ hL b (by simp [hb])
          cases a with
          | off T v w =>
            have hna : ‖(BResAtm.off T v w).eval z x‖ ≤ 1 + z.im⁻¹ := by
              simp only [BResAtm.eval]
              linarith [norm_minorRes_apply_le (isHermitian_hermMatrixOfUpper x) T hz v w]
            simp only [List.map_cons, List.prod_cons, List.countP_cons, BResAtm.isOff,
              Bool.not_true, ↓reduceIte, Bool.false_eq_true, pow_succ']
            rw [mul_assoc]
            exact mul_le_mul hna hih (List.prod_nonneg fun _ h ↦ by
              rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact norm_nonneg _)
              hZ_nn
          | invDiag T v =>
            have hna : ‖(BResAtm.invDiag T v).eval z x‖ ≤ resEnvelope z x :=
              norm_inv_minorRes_self_le_resEnvelope T hz ha.2 x
            simp only [List.map_cons, List.prod_cons, List.countP_cons, BResAtm.isOff,
              Bool.not_false, Bool.false_eq_true, ↓reduceIte, pow_succ']
            calc ‖(BResAtm.invDiag T v).eval z x‖ * (rest.map fun b ↦ ‖b.eval z x‖).prod
                ≤ resEnvelope z x * ((1 + z.im⁻¹) ^ (rest.countP fun a ↦ a.isOff) *
                    (resEnvelope z x) ^ (rest.countP fun a ↦ !a.isOff)) :=
                  mul_le_mul hna hih (List.prod_nonneg fun _ h ↦ by
                    rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact norm_nonneg _) hE_nn
              _ = (1 + z.im⁻¹) ^ (rest.countP fun a ↦ a.isOff) *
                    (resEnvelope z x * (resEnvelope z x) ^ (rest.countP fun a ↦ !a.isOff)) := by
                  ring
      have hL := hbound atoms hat
      have h1 : (1 + z.im⁻¹) ^ (atoms.countP fun a ↦ a.isOff) ≤ (1 + z.im⁻¹) ^ (2 * m) :=
        pow_le_pow_right₀ (by linarith [inv_nonneg.mpr hz.le]) hoff_m
      have h2 : (resEnvelope z x) ^ (atoms.countP fun a ↦ !a.isOff) ≤
          (resEnvelope z x) ^ (2 * m + 1) :=
        pow_le_pow_right₀ (one_le_resEnvelope hz x) hinv_m
      exact hL.trans (mul_le_mul h1 h2 (pow_nonneg hE_nn _) (pow_nonneg hZ_nn _))
  unfold BResFac.conjRawEval
  split_ifs
  · simpa using hraw
  · exact hraw

/-- On `fluctGoodEvent z B`, every valid product factor is bounded by `(8 * B) ^ weight`. -/
theorem BResFac.norm_conjRawEval_prod_le_of_good {N m r : ℕ} {z : ℂ} (hz : 0 < z.im)
    (hr : 1 ≤ r) (hmr : m ≤ r) {B : ℝ} (hB_nn : 0 ≤ B) (hB_hi : 8 * (r : ℝ) * B ≤ 1)
    {u : Fin N} {s : ℂ} {atoms : List (BResAtm N)} {c : Bool}
    (hv : (BResFac.prod u s atoms c).Valid m)
    {x : BUpIdx N → ℂ} (hx : x ∈ fluctGoodEvent z B) :
    ‖(BResFac.prod u s atoms c).conjRawEval z x‖ ≤
      (8 * B) ^ (BResFac.prod u s atoms c).weight := by
  rcases hv with ⟨hs, hat, _, hinv_off, _, _⟩
  have hgx := (fluctGoodEvent_def z B x).mp hx
  set R : ℝ := ‖z‖ + 1
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith [norm_nonneg z]
  have hmb := minorRes_bound_of_empty (isHermitian_hermMatrixOfUpper x) hz hr hB_nn hB_hi
    hgx.1 hgx.2
  have hprod : ∀ L : List (BResAtm N), (∀ a ∈ L, a.Valid m) →
      (L.map fun a ↦ ‖a.eval z x‖).prod ≤
        (2 * B / R ^ 2) ^ (L.countP fun a ↦ a.isOff) *
          (2 * R) ^ (L.countP fun a ↦ !a.isOff) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hL
      have ha := hL a (by simp)
      have hih := ih fun b hb ↦ hL b (by simp [hb])
      cases a with
      | off T v w =>
        rcases ha with ⟨hc, hvT, hwT, hvw⟩
        have hT := hmb T (hc.trans hmr)
        have hna : ‖(BResAtm.off T v w).eval z x‖ ≤ 2 * B / R ^ 2 := by
          have ho := hT.2.2 v w hvT hwT hvw
          have hcard_le : (T.card : ℝ) / r ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hc.trans hmr
          refine ho.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          nlinarith
        simp only [List.map_cons, List.prod_cons, List.countP_cons, BResAtm.isOff,
          Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero]
        rw [pow_succ', mul_assoc]
        exact mul_le_mul hna hih (List.prod_nonneg fun _ h ↦ by
          rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact norm_nonneg _) (by positivity)
      | invDiag T v =>
        rcases ha with ⟨hc, hvT⟩
        have hna : ‖(BResAtm.invDiag T v).eval z x‖ ≤ 2 * R :=
          (hmb T (hc.trans hmr)).2.1 v hvT
        simp only [List.map_cons, List.prod_cons, List.countP_cons, BResAtm.isOff,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [pow_succ' (2 * R)]
        calc ‖(BResAtm.invDiag T v).eval z x‖ * (rest.map fun b ↦ ‖b.eval z x‖).prod
            ≤ (2 * R) * ((2 * B / R ^ 2) ^ (rest.countP fun a ↦ a.isOff) *
                (2 * R) ^ (rest.countP fun a ↦ !a.isOff)) :=
              mul_le_mul hna hih (List.prod_nonneg fun _ h ↦ by
                rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact norm_nonneg _) (by positivity)
          _ = (2 * B / R ^ 2) ^ (rest.countP fun a ↦ a.isOff) *
                (2 * R * (2 * R) ^ (rest.countP fun a ↦ !a.isOff)) := by ring
  set k : ℕ := atoms.countP fun a ↦ a.isOff
  set j : ℕ := atoms.countP fun a ↦ !a.isOff
  have hraw : ‖(BResFac.prod u s atoms c).rawEval z x‖ ≤ (8 * B) ^ k := by
    simp only [BResFac.rawEval, norm_mul, hs, one_mul, list_norm_prod, List.map_map]
    refine (hprod atoms hat).trans ?_
    have hj_le : j ≤ 2 * k := by omega
    have hR_cancel : R ^ j / (R ^ 2) ^ k ≤ 1 := by
      rw [div_le_one (by positivity), ← pow_mul]
      exact pow_le_pow_right₀ hR_ge1 hj_le
    have h2_le : (2 : ℝ) ^ k * (2 : ℝ) ^ j ≤ (8 : ℝ) ^ k := by
      rw [← pow_add, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 * B / R ^ 2) ^ k * (2 * R) ^ j
        = ((2 : ℝ) ^ k * (2 : ℝ) ^ j) * B ^ k * (R ^ j / (R ^ 2) ^ k) := by
          rw [div_pow, mul_pow, mul_pow]; ring
      _ ≤ (8 : ℝ) ^ k * B ^ k * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2_le (by positivity)) hR_cancel
            (by positivity) (by positivity)
      _ = (8 * B) ^ k := by rw [mul_one, ← mul_pow]
  unfold BResFac.conjRawEval
  change ‖if c then star ((BResFac.prod u s atoms c).rawEval z x)
      else (BResFac.prod u s atoms c).rawEval z x‖ ≤ (8 * B) ^ k
  split_ifs
  · simpa using hraw
  · exact hraw

theorem BResFac.eval_bound_and_meas {N m P : ℕ}
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) (hmP : 2 * m + 1 ≤ P)
    (henv : Integrable (fun x ↦ (resEnvelope z x) ^ P) (Measure.pi μ))
    {f : BResFac N} (hv : f.Valid m) :
    AEStronglyMeasurable (f.eval (Measure.pi μ) z) (Measure.pi μ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : BUpIdx N → ℂ,
        ‖f.eval (Measure.pi μ) z x‖ ≤ C * (resEnvelope z x) ^ (2 * m + 1) := by
  set ν := Measure.pi μ
  have hcont := BResFac.continuous_conjRawEval hz hv
  have hmp := measurePreserving_mergeRow μ f.u
  have hmeas_cond : AEStronglyMeasurable (condRowExp ν f.u (f.conjRawEval z)) ν := by
    have h1 : AEStronglyMeasurable
        (fun x ↦ ∫ y, f.conjRawEval z (mergeRow f.u x y) ∂ν) ν :=
      ((hcont.aemeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving).aestronglyMeasurable).integral_prod_right'
    simpa only [funext fun x ↦ condRowExp_def ν f.u (f.conjRawEval z) x] using h1
  have hmeas_eval : AEStronglyMeasurable (f.eval ν z) ν := by
    have heq : f.eval ν z =
        fun x ↦ f.conjRawEval z x - condRowExp ν f.u (f.conjRawEval z) x :=
      funext fun x ↦ by rw [BResFac.eval_def, fluctOp_def]
    rw [heq]
    exact hcont.aestronglyMeasurable.sub hmeas_cond
  refine ⟨hmeas_eval, ?_⟩
  set K : ℕ := 2 * m + 1
  have hI_K : Integrable (fun y ↦ (resEnvelope z y) ^ K) ν :=
    Integrable.mono' henv (((continuous_resEnvelope z).pow K).aestronglyMeasurable)
      (ae_of_all ν fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (by linarith [one_le_resEnvelope hz y]) K)]
        exact pow_le_pow_right₀ (one_le_resEnvelope hz y) hmP)
  set I_K : ℝ := ∫ y, (resEnvelope z y) ^ K ∂ν
  have hI_K_nn : 0 ≤ I_K :=
    integral_nonneg fun y ↦ pow_nonneg (by linarith [one_le_resEnvelope hz y]) K
  set C0 : ℝ := (1 + z.im⁻¹) ^ (2 * m)
  refine ⟨C0 * (1 + (2 : ℝ) ^ K * (1 + I_K)), by positivity, fun x ↦ ?_⟩
  have h1 : ‖f.conjRawEval z x‖ ≤ C0 * (resEnvelope z x) ^ K :=
    BResFac.norm_conjRawEval_le hz hv x
  have hcond_le : ‖condRowExp ν f.u (f.conjRawEval z) x‖ ≤
      C0 * (2 : ℝ) ^ K * (1 + I_K) * (resEnvelope z x) ^ K := by
    have hpt : ∀ y, ‖f.conjRawEval z (mergeRow f.u x y)‖ ≤
        C0 * (2 : ℝ) ^ K * ((resEnvelope z x) ^ K + (resEnvelope z y) ^ K) := fun y ↦ by
      have hraw := BResFac.norm_conjRawEval_le hz hv (mergeRow f.u x y)
      have hm := resEnvelope_mergeRow_le hz f.u x y
      have hpow := (pow_le_pow_left₀
        (by linarith [one_le_resEnvelope hz (mergeRow f.u x y)]) hm K).trans
        (add_pow_le_two_pow_mul (by linarith [one_le_resEnvelope hz x])
          (by linarith [one_le_resEnvelope hz y]) K)
      calc ‖f.conjRawEval z (mergeRow f.u x y)‖
          ≤ C0 * (resEnvelope z (mergeRow f.u x y)) ^ K := hraw
        _ ≤ C0 * ((2 : ℝ) ^ K * ((resEnvelope z x) ^ K + (resEnvelope z y) ^ K)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by ring
    have hint_y : Integrable (fun y ↦ ‖f.conjRawEval z (mergeRow f.u x y)‖) ν :=
      Integrable.mono' (((integrable_const ((resEnvelope z x) ^ K)).add hI_K).const_mul _)
        ((hcont.comp ((continuous_mergeRow f.u).comp
          (continuous_const.prodMk continuous_id))).norm.aestronglyMeasurable)
        (ae_of_all ν fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt y)
    calc ‖condRowExp ν f.u (f.conjRawEval z) x‖
        = ‖∫ y, f.conjRawEval z (mergeRow f.u x y) ∂ν‖ := by rw [condRowExp_def]
      _ ≤ ∫ y, ‖f.conjRawEval z (mergeRow f.u x y)‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, C0 * (2 : ℝ) ^ K * ((resEnvelope z x) ^ K + (resEnvelope z y) ^ K) ∂ν :=
          integral_mono hint_y (((integrable_const _).add hI_K).const_mul _) hpt
      _ = C0 * (2 : ℝ) ^ K * ((resEnvelope z x) ^ K + I_K) := by
          rw [integral_const_mul, integral_add (integrable_const _) hI_K, integral_const]
          simp [I_K]
      _ ≤ C0 * (2 : ℝ) ^ K * ((resEnvelope z x) ^ K + I_K * (resEnvelope z x) ^ K) := by
          have hge1 : 1 ≤ (resEnvelope z x) ^ K := one_le_pow₀ (one_le_resEnvelope hz x)
          have : I_K ≤ I_K * (resEnvelope z x) ^ K := le_mul_of_one_le_right hI_K_nn hge1
          gcongr
      _ = C0 * (2 : ℝ) ^ K * (1 + I_K) * (resEnvelope z x) ^ K := by ring
  rw [BResFac.eval_def, fluctOp_def]
  calc ‖f.conjRawEval z x - condRowExp ν f.u (f.conjRawEval z) x‖
      ≤ ‖f.conjRawEval z x‖ + ‖condRowExp ν f.u (f.conjRawEval z) x‖ := norm_sub_le _ _
    _ ≤ C0 * (resEnvelope z x) ^ K + C0 * (2 : ℝ) ^ K * (1 + I_K) * (resEnvelope z x) ^ K :=
        add_le_add h1 hcond_le
    _ = C0 * (1 + (2 : ℝ) ^ K * (1 + I_K)) * (resEnvelope z x) ^ K := by ring

theorem BResFac.eval_eq_split {N m P : ℕ}
    (μ : BUpIdx N → Measure ℂ) [∀ p, IsProbabilityMeasure (μ p)]
    {z : ℂ} (hz : 0 < z.im) (hmP : 2 * (m + 1) + 1 ≤ P)
    (henv : Integrable (fun x ↦ (resEnvelope z x) ^ P) (Measure.pi μ))
    {k : Fin N} {f : BResFac N} (hv : f.Valid m) (hf : f.Fresh k) (x : BUpIdx N → ℂ) :
    f.eval (Measure.pi μ) z x =
      (f.shift k).eval (Measure.pi μ) z x +
        ((f.remList k).map fun t ↦ t.eval (Measure.pi μ) z x).sum := by
  set ν := Measure.pi μ
  have hint_raw (g : BResFac N) (hg : g.Valid (m + 1)) (u : Fin N) :
      Integrable (fun y ↦ g.conjRawEval z (mergeRow u x y)) ν := by
    set K := 2 * (m + 1) + 1
    have hI_K : Integrable (fun y ↦ (resEnvelope z y) ^ K) ν :=
      Integrable.mono' henv (((continuous_resEnvelope z).pow K).aestronglyMeasurable)
        (ae_of_all ν fun y ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (by linarith [one_le_resEnvelope hz y]) K)]
          exact pow_le_pow_right₀ (one_le_resEnvelope hz y) hmP)
    refine Integrable.mono'
      (((integrable_const ((resEnvelope z x) ^ K)).add hI_K).const_mul
        ((1 + z.im⁻¹) ^ (2 * (m + 1)) * (2 : ℝ) ^ K))
      (((BResFac.continuous_conjRawEval hz hg).comp
        ((continuous_mergeRow u).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (ae_of_all ν fun y ↦ ?_)
    have hraw := BResFac.norm_conjRawEval_le hz hg (mergeRow u x y)
    have hpow := (pow_le_pow_left₀ (by linarith [one_le_resEnvelope hz (mergeRow u x y)])
      (resEnvelope_mergeRow_le hz u x y) K).trans
      (add_pow_le_two_pow_mul (by linarith [one_le_resEnvelope hz x])
        (by linarith [one_le_resEnvelope hz y]) K)
    calc ‖g.conjRawEval z (mergeRow u x y)‖
        ≤ (1 + z.im⁻¹) ^ (2 * (m + 1)) * (resEnvelope z (mergeRow u x y)) ^ K := hraw
      _ ≤ (1 + z.im⁻¹) ^ (2 * (m + 1)) *
            ((2 : ℝ) ^ K * ((resEnvelope z x) ^ K + (resEnvelope z y) ^ K)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((1 + z.im⁻¹) ^ (2 * (m + 1)) * (2 : ℝ) ^ K) *
            ((resEnvelope z x) ^ K + (resEnvelope z y) ^ K) := by ring
  have hpt (y : BUpIdx N → ℂ) :
      f.conjRawEval z y = (f.shift k).conjRawEval z y +
        ((f.remList k).map fun t ↦ t.conjRawEval z y).sum := by
    have hraw := BResFac.rawEval_eq_split hz hv hf y
    have hc_shift : (f.shift k).conjFlag = f.conjFlag := by cases f <;> rfl
    have hc_rem : ∀ t ∈ f.remList k, t.conjFlag = f.conjFlag := by
      intro t ht
      cases f with
      | base _ _ _ => simp only [BResFac.remList, List.mem_singleton] at ht; subst ht; rfl
      | prod _ _ _ _ => rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; rfl
    dsimp only [BResFac.conjRawEval]
    rw [hc_shift]
    cases hc : f.conjFlag
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hraw]
      congr 2
      refine List.map_congr_left fun t ht ↦ ?_
      simp [hc_rem t ht, hc]
    · simp only [↓reduceIte]
      rw [hraw, star_add, list_star_sum, List.map_map]
      congr 2
      refine List.map_congr_left fun t ht ↦ ?_
      simp [hc_rem t ht, hc]
  have hlist_int (L : List (BResFac N)) (hLv : ∀ t ∈ L, t.Valid (m + 1)) :
      Integrable (fun y ↦ (L.map fun t ↦ t.conjRawEval z (mergeRow f.u x y)).sum) ν := by
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hint_raw a (hLv a (by simp)) f.u).add (ih fun b hb ↦ hLv b (by simp [hb]))
  have hsum_int : Integrable
      (fun y ↦ ((f.remList k).map fun t ↦ t.conjRawEval z (mergeRow f.u x y)).sum) ν :=
    hlist_int (f.remList k) fun t ht ↦ (BResFac.remList_spec hv hf t ht).1
  have hint_list :
      ∫ y, ((f.remList k).map fun t ↦ t.conjRawEval z (mergeRow f.u x y)).sum ∂ν =
      ((f.remList k).map fun t ↦ condRowExp ν f.u (t.conjRawEval z) x).sum := by
    have hrem_valid : ∀ t ∈ f.remList k, t.Valid (m + 1) :=
      fun t ht ↦ (BResFac.remList_spec hv hf t ht).1
    generalize hL : f.remList k = L at hrem_valid ⊢
    clear hL
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hrest_v : ∀ t ∈ rest, t.Valid (m + 1) := fun b hb ↦ hrem_valid b (by simp [hb])
      rw [integral_add (hint_raw a (hrem_valid a (by simp)) f.u) (hlist_int rest hrest_v),
        ih hrest_v, condRowExp_def]
  have hcond : condRowExp ν f.u (f.conjRawEval z) x =
      condRowExp ν (f.shift k).u ((f.shift k).conjRawEval z) x +
        ((f.remList k).map fun t ↦ condRowExp ν t.u (t.conjRawEval z) x).sum := by
    rw [condRowExp_def, BResFac.u_shift]
    have heq : (fun y ↦ f.conjRawEval z (mergeRow f.u x y)) =
        fun y ↦ (f.shift k).conjRawEval z (mergeRow f.u x y) +
          ((f.remList k).map fun t ↦ t.conjRawEval z (mergeRow f.u x y)).sum :=
      funext fun y ↦ hpt (mergeRow f.u x y)
    rw [heq, integral_add (hint_raw (f.shift k) (BResFac.valid_shift hv hf) f.u) hsum_int,
      hint_list, condRowExp_def]
    congr 2
    refine List.map_congr_left fun t ht ↦ ?_
    rw [BResFac.u_mem_remList ht]
  have hsub_list :
      ((f.remList k).map fun t ↦ t.conjRawEval z x).sum -
        ((f.remList k).map fun t ↦ condRowExp ν t.u (t.conjRawEval z) x).sum =
      ((f.remList k).map fun t ↦ t.eval ν z x).sum := by
    generalize f.remList k = L
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih, BResFac.eval_def a, fluctOp_def]
      ring
  rw [BResFac.eval_def f, fluctOp_def, BResFac.eval_def (f.shift k), fluctOp_def,
    hpt x, hcond, ← hsub_list]
  ring

end FactorCalculus

end ProbabilityTheory
