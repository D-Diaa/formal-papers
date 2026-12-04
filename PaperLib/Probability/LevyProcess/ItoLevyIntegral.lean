module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Probability.SkorokhodSpace.HalfLine

/-!
# Pathwise Itô–Lévy Stieltjes Integrals

This module develops a pathwise theory of $C^1$-integrand Wiener / Itô–Lévy Stieltjes integrals
against càdlàg and locally integrable paths, together with matrix-valued $C^1$ Stieltjes integrals
and their associativity law.

## Main declarations

- **Pathwise $C^1$ Itô–Lévy Stieltjes integrals**: `ProbabilityTheory.itoLevyC1Integral`,
  `itoLevyC1Integral_def`, `itoLevyC1Integral_self`, `itoLevyC1Integral_zero_left`,
  `itoLevyC1Integral_zero_right`, `itoLevyC1Integral_congr`, `itoLevyC1Integral_add_left`,
  `itoLevyC1Integral_add_right`, `itoLevyC1Integral_smul_left`, `itoLevyC1Integral_smul_right`,
  `itoLevyC1Integral_add_adjacent`, `itoLevyC1Integral_symm`,
  `ContinuousLinearMap.map_itoLevyC1Integral`, `intervalIntegrable_smul_deriv_of_contDiffOn`,
  `itoLevyC1Integral_eq_integral_deriv`, `itoLevyC1Integral_indicator_Ici`,
  `intervalIntegrable_of_isCadlag`, `IsLevyProcess.intervalIntegrable`,
  `integral_itoLevyC1Integral_eq_zero`.
- **Matrix-valued $C^1$ Stieltjes integrals**: `ProbabilityTheory.matrixC1StieltjesIntegral`,
  `matrixC1StieltjesIntegral_def`, `matrixC1StieltjesIntegral_self`,
  `matrixC1StieltjesIntegral_zero_left`, `matrixC1StieltjesIntegral_zero_right`,
  `matrixC1StieltjesIntegral_congr`, `matrixC1StieltjesIntegral_add_right`,
  `matrixC1StieltjesIntegral_smul_right`, `matrixC1StieltjesIntegral_add_adjacent`,
  `mulVec_matrixC1StieltjesIntegral`, `matrixC1StieltjesIntegral_itoLevyC1Integral`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator NNReal Topology

namespace ProbabilityTheory

section PrivateCalculusHelpers

@[instance_reducible]
private noncomputable def instENormedAddMonoidMatrix (n : ℕ) :
    ENormedAddMonoid (Matrix (Fin n) (Fin n) ℝ) :=
  @NormedAddGroup.toENormedAddMonoid (Matrix (Fin n) (Fin n) ℝ)
    Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup

attribute [local instance] instENormedAddMonoidMatrix

private theorem clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ T (f x)) volume a b :=
  ⟨T.integrable_comp hf.1, T.integrable_comp hf.2⟩

private def mulVecRightCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous (Matrix.mulVecLin M) ‖M‖ fun v ↦ Matrix.linfty_opNorm_mulVec M v

@[simp]
private theorem mulVecRightCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecRightCLM n M v = M *ᵥ v := rfl

private def mulVecLeftCLM (n : ℕ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
    ‖v‖ (fun M ↦ (Matrix.linfty_opNorm_mulVec M v).trans_eq (mul_comm _ _))

@[simp]
private theorem mulVecLeftCLM_apply {n : ℕ} (v : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    mulVecLeftCLM n v M = M *ᵥ v := rfl

private def matMulLeftCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) M) ‖M‖
    fun N ↦ Matrix.linfty_opNorm_mul M N

@[simp]
private theorem matMulLeftCLM_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matMulLeftCLM n M N = M * N := rfl

private theorem ae_mem_Ioo_of_mem_uIoc {a b : ℝ} :
    ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → s ∈ Set.Ioo (min a b) (max a b) := by
  filter_upwards [Ioo_ae_eq_Ioc] with s hs hmem; exact hs.mpr hmem

private theorem ae_Ioo_restrict_uIoc {a b : ℝ} :
    ∀ᵐ s ∂(volume.restrict (Set.uIoc a b)), s ∈ Set.Ioo (min a b) (max a b) := by
  rw [Set.uIoc, ae_restrict_iff' measurableSet_Ioc]; exact ae_mem_Ioo_of_mem_uIoc

private theorem hasDerivWithinAt_uIcc_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≠ b)
    (hf : ContDiffOn ℝ 1 f (Set.uIcc a b)) :
    (∀ x ∈ Set.uIcc a b,
        HasDerivWithinAt f (derivWithin f (Set.uIcc a b) x) (Set.uIcc a b) x) ∧
      ContinuousOn (derivWithin f (Set.uIcc a b)) (Set.uIcc a b) ∧
      ∀ x ∈ Set.Ioo (min a b) (max a b),
        HasDerivAt f (deriv f x) x ∧ derivWithin f (Set.uIcc a b) x = deriv f x := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivWithinAt f (derivWithin f (Set.uIcc a b) x) (Set.uIcc a b) x :=
    fun x hx ↦ (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  refine ⟨hd, hf.continuousOn_derivWithin hu le_rfl, fun x hx ↦ ?_⟩
  have hda : HasDerivAt f (derivWithin f (Set.uIcc a b) x) x :=
    (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  rw [hda.deriv]; exact ⟨hda, rfl⟩

private theorem intervalIntegrable_deriv_uIcc_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b c d : ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.uIcc a b)) (hc : c ∈ Set.uIcc a b) (hd : d ∈ Set.uIcc a b) :
    IntervalIntegrable (deriv f) volume c d := by
  rcases eq_or_ne c d with rfl | hcd
  · exact IntervalIntegrable.refl
  · have hab : a ≠ b := fun h ↦ hcd (by
      subst h; exact (by simpa using hc : c = a).trans (by simpa using hd : d = a).symm)
    obtain ⟨_, hcont, hinner⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hab hf
    refine ((hcont.mono (Set.uIcc_subset_uIcc hc hd)).intervalIntegrable).congr_ae ?_
    filter_upwards [ae_Ioo_restrict_uIoc] with x hxoo
    exact (hinner x ⟨(le_min hc.1 hd.1).trans_lt hxoo.1,
      hxoo.2.trans_le (max_le hc.2 hd.2)⟩).2

private theorem intervalIntegrable_deriv_matrix {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b c d : ℝ}
    (hΨ : ContDiffOn ℝ 1 Ψ (Set.uIcc a b)) (hc : c ∈ Set.uIcc a b) (hd : d ∈ Set.uIcc a b) :
    IntervalIntegrable (deriv Ψ) volume c d :=
  intervalIntegrable_deriv_uIcc_sub hΨ hc hd

private theorem continuousOn_primitive_uIcc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t₀ t : ℝ} (hf : IntervalIntegrable f volume t₀ t) :
    ContinuousOn (fun s ↦ ∫ u in t₀..s, f u) (Set.uIcc t₀ t) := by
  rcases le_total t₀ t with hle | hle
  · have h1 : IntegrableOn f (Set.uIcc t₀ t) volume := by
      rw [Set.uIcc_of_le hle]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hf
    exact intervalIntegral.continuousOn_primitive_interval h1
  · have h1 : IntegrableOn f (Set.uIcc t t₀) volume := by
      rw [Set.uIcc_of_le hle]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hf.symm
    have h2 : ContinuousOn (fun s ↦ -(∫ u in s..t₀, f u)) (Set.uIcc t₀ t) := by
      rw [Set.uIcc_comm]
      exact (intervalIntegral.continuousOn_primitive_interval_left h1).neg
    exact h2.congr fun s _ ↦ intervalIntegral.integral_symm s t₀

private theorem mulVec_eq_sum_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    M *ᵥ v = ∑ j : Fin n, v j • (M *ᵥ Pi.single j (1 : ℝ)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_comm]

private theorem intervalIntegrable_mulVec_of_continuousOn {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {a b : ℝ}
    (hΨ : ContinuousOn Ψ (Set.uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ Ψ x *ᵥ g x) volume a b := by
  have hsum : IntervalIntegrable
      (∑ j : Fin n, fun x ↦ g x j • (Ψ x *ᵥ Pi.single j (1 : ℝ))) volume a b :=
    IntervalIntegrable.sum Finset.univ fun j _ ↦
      (clm_intervalIntegrable
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) hg).smul_continuousOn
        ((mulVecLeftCLM n (Pi.single j (1 : ℝ))).continuous.comp_continuousOn hΨ)
  have heq : (∑ j : Fin n, fun x ↦ g x j • (Ψ x *ᵥ Pi.single j (1 : ℝ))) =
      fun x ↦ Ψ x *ᵥ g x := by
    ext x i; simp [mulVec_eq_sum_single]
  rwa [heq] at hsum

private theorem hasDerivAt_matrix_mulVec {n : ℕ}
    {Ψ Ψ' : Matrix (Fin n) (Fin n) ℝ} {Z Z' : Fin n → ℝ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : HasDerivAt f Ψ' t) (hg : HasDerivAt g Z' t) (hft : f t = Ψ) (hgt : g t = Z) :
    HasDerivAt (fun x ↦ f x *ᵥ g x) (Ψ *ᵥ Z' + Ψ' *ᵥ Z) t := by
  subst hft hgt
  have hsum := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t
      hg).smul ((mulVecLeftCLM n (Pi.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hf)
  have hfun : (∑ j : Fin n, (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) ∘ g) •
      (⇑(mulVecLeftCLM n (Pi.single j (1 : ℝ))) ∘ f)) = fun x ↦ f x *ᵥ g x := by
    ext x i; simp [mulVec_eq_sum_single]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  ext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, mulVecLeftCLM_apply]
  rw [Finset.sum_add_distrib, add_comm, mulVec_eq_sum_single (f t) Z',
    mulVec_eq_sum_single Ψ' (g t)]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rfl

private theorem integral_deriv_mulVec_const {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hab : a ≠ b)
    (hΨ : ContDiffOn ℝ 1 Ψ (Set.uIcc a b)) (v : Fin n → ℝ) :
    ∫ s in a..b, (deriv Ψ s) *ᵥ v = (Ψ b - Ψ a) *ᵥ v := by
  obtain ⟨_, _, hΨin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hab hΨ
  have hcont : ContinuousOn (fun x ↦ Ψ x *ᵥ v) (Set.uIcc a b) :=
    (mulVecLeftCLM n v).continuous.comp_continuousOn hΨ.continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (min a b) (max a b),
      HasDerivWithinAt (fun x ↦ Ψ x *ᵥ v) (deriv Ψ s *ᵥ v) (Set.Ioi s) s := fun s hs ↦
    ((mulVecLeftCLM n v).hasFDerivAt.comp_hasDerivAt s (hΨin s hs).1).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦ deriv Ψ s *ᵥ v) volume a b :=
    clm_intervalIntegrable (mulVecLeftCLM n v)
      (intervalIntegrable_deriv_matrix hΨ left_mem_uIcc right_mem_uIcc)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hderiv hint, Matrix.sub_mulVec]

private theorem intervalIntegrable_deriv_mulVec {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {a b : ℝ}
    (hΨ : ContDiffOn ℝ 1 Ψ (Set.uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ g s) volume a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact IntervalIntegrable.refl
  · obtain ⟨_, hΨc, hΨin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hab hΨ
    refine (intervalIntegrable_mulVec_of_continuousOn hΨc hg).congr_ae ?_
    filter_upwards [ae_Ioo_restrict_uIoc] with s hsoo
    rw [(hΨin s hsoo).2]
    rfl

end PrivateCalculusHelpers

section ItoLevyC1Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pathwise Wiener / Itô–Lévy Stieltjes integral `∫_{t₀}^t dL(s) • F(s)` of a `C¹` integrand `F`
against a scalar path `L`, defined via integration by parts as
`L t • F t - L t₀ • F t₀ - ∫ s in t₀..t, L s • deriv F s`. -/
def itoLevyC1Integral (F : ℝ → E) (L : ℝ → ℝ) (t₀ t : ℝ) : E :=
  L t • F t - L t₀ • F t₀ - ∫ s in t₀..t, L s • deriv F s

/-- Definitional unfolding of `ProbabilityTheory.itoLevyC1Integral`. -/
theorem itoLevyC1Integral_def (F : ℝ → E) (L : ℝ → ℝ) (t₀ t : ℝ) :
    itoLevyC1Integral F L t₀ t = L t • F t - L t₀ • F t₀ - ∫ s in t₀..t, L s • deriv F s := by
  rfl

/-- The pathwise Itô–Lévy Stieltjes integral over a degenerate interval `[t, t]` vanishes. -/
@[simp]
theorem itoLevyC1Integral_self (F : ℝ → E) (L : ℝ → ℝ) (t : ℝ) :
    itoLevyC1Integral F L t t = 0 := by simp [itoLevyC1Integral_def]

/-- The pathwise Itô–Lévy Stieltjes integral of the zero integrand vanishes. -/
@[simp]
theorem itoLevyC1Integral_zero_left (L : ℝ → ℝ) (t₀ t : ℝ) :
    itoLevyC1Integral (0 : ℝ → E) L t₀ t = 0 := by simp [itoLevyC1Integral_def]

/-- The pathwise Itô–Lévy Stieltjes integral against the zero driver vanishes. -/
@[simp]
theorem itoLevyC1Integral_zero_right (F : ℝ → E) (t₀ t : ℝ) :
    itoLevyC1Integral F (0 : ℝ → ℝ) t₀ t = 0 := by simp [itoLevyC1Integral_def]

/-- Congruence of `itoLevyC1Integral` in the driver path `L` on `[t₀, t]`. -/
theorem itoLevyC1Integral_congr (F : ℝ → E) {L₁ L₂ : ℝ → ℝ} {t₀ t : ℝ}
    (ht₀ : L₁ t₀ = L₂ t₀) (ht : L₁ t = L₂ t) (hL : Set.EqOn L₁ L₂ (Set.uIoc t₀ t)) :
    itoLevyC1Integral F L₁ t₀ t = itoLevyC1Integral F L₂ t₀ t := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def, ht₀, ht]
  congr 1; exact intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by rw [hL hs])

/-- Additivity of `itoLevyC1Integral` in the integrand `F`. -/
theorem itoLevyC1Integral_add_left {F₁ F₂ : ℝ → E} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hF₁ : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), DifferentiableAt ℝ F₁ s)
    (hF₂ : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), DifferentiableAt ℝ F₂ s)
    (hi₁ : IntervalIntegrable (fun s ↦ L s • deriv F₁ s) volume t₀ t)
    (hi₂ : IntervalIntegrable (fun s ↦ L s • deriv F₂ s) volume t₀ t) :
    itoLevyC1Integral (F₁ + F₂) L t₀ t =
      itoLevyC1Integral F₁ L t₀ t + itoLevyC1Integral F₂ L t₀ t := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def, itoLevyC1Integral_def]
  have hint : ∫ s in t₀..t, L s • deriv (F₁ + F₂) s =
      (∫ s in t₀..t, L s • deriv F₁ s) + ∫ s in t₀..t, L s • deriv F₂ s := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (a := t₀) (b := t)] with s hsoo hs
    rw [deriv_add (hF₁ s (hsoo hs)) (hF₂ s (hsoo hs)), smul_add]
  rw [hint, Pi.add_apply, Pi.add_apply, smul_add, smul_add]; abel

/-- Additivity of `itoLevyC1Integral` in the driver `L`. -/
theorem itoLevyC1Integral_add_right (F : ℝ → E) {L₁ L₂ : ℝ → ℝ} {t₀ t : ℝ}
    (hi₁ : IntervalIntegrable (fun s ↦ L₁ s • deriv F s) volume t₀ t)
    (hi₂ : IntervalIntegrable (fun s ↦ L₂ s • deriv F s) volume t₀ t) :
    itoLevyC1Integral F (L₁ + L₂) t₀ t =
      itoLevyC1Integral F L₁ t₀ t + itoLevyC1Integral F L₂ t₀ t := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def, itoLevyC1Integral_def]
  have hint : ∫ s in t₀..t, (L₁ + L₂) s • deriv F s =
      (∫ s in t₀..t, L₁ s • deriv F s) + ∫ s in t₀..t, L₂ s • deriv F s := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [Pi.add_apply, add_smul]
  rw [hint, Pi.add_apply, Pi.add_apply, add_smul, add_smul]; abel

/-- Scalar homogeneity of `itoLevyC1Integral` in the driver `L`. -/
theorem itoLevyC1Integral_smul_right (F : ℝ → E) (c : ℝ) (L : ℝ → ℝ) (t₀ t : ℝ) :
    itoLevyC1Integral F (c • L) t₀ t = c • itoLevyC1Integral F L t₀ t := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def]
  have hint : ∫ s in t₀..t, (c • L) s • deriv F s = c • ∫ s in t₀..t, L s • deriv F s := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [hint, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul,
    smul_sub, smul_sub]

/-- Interval additivity of `itoLevyC1Integral` over adjacent intervals `[t₀, t₁]` and `[t₁, t₂]`. -/
theorem itoLevyC1Integral_add_adjacent (F : ℝ → E) (L : ℝ → ℝ) {t₀ t₁ t₂ : ℝ}
    (h01 : IntervalIntegrable (fun s ↦ L s • deriv F s) volume t₀ t₁)
    (h12 : IntervalIntegrable (fun s ↦ L s • deriv F s) volume t₁ t₂) :
    itoLevyC1Integral F L t₀ t₁ + itoLevyC1Integral F L t₁ t₂ = itoLevyC1Integral F L t₀ t₂ := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def, itoLevyC1Integral_def,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  abel

/-- Antisymmetry of `itoLevyC1Integral` upon swapping endpoints. -/
theorem itoLevyC1Integral_symm (F : ℝ → E) (L : ℝ → ℝ) (t₀ t : ℝ) :
    itoLevyC1Integral F L t t₀ = -itoLevyC1Integral F L t₀ t := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def, intervalIntegral.integral_symm t₀ t]; abel

/-- Commutativity of continuous linear maps with `itoLevyC1Integral`. -/
theorem ContinuousLinearMap.map_itoLevyC1Integral {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E] [CompleteSpace E'] (T : E →L[ℝ] E')
    {F : ℝ → E} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hF : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), DifferentiableAt ℝ F s)
    (hint : IntervalIntegrable (fun s ↦ L s • deriv F s) volume t₀ t) :
    T (itoLevyC1Integral F L t₀ t) = itoLevyC1Integral (T ∘ F) L t₀ t := by
  rw [itoLevyC1Integral_def, itoLevyC1Integral_def, map_sub, map_sub, map_smul, map_smul,
    ← T.intervalIntegral_comp_comm hint]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_uIoc (a := t₀) (b := t)] with s hsoo hs
  rw [map_smul]
  exact congrArg (L s • ·)
    ((T.hasFDerivAt.comp_hasDerivAt s (hF s (hsoo hs)).hasDerivAt).deriv).symm

/-- Scalar homogeneity of `itoLevyC1Integral` in the integrand `F`. -/
theorem itoLevyC1Integral_smul_left [CompleteSpace E] (c : ℝ) {F : ℝ → E} {L : ℝ → ℝ}
    {t₀ t : ℝ} (hF : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), DifferentiableAt ℝ F s)
    (hint : IntervalIntegrable (fun s ↦ L s • deriv F s) volume t₀ t) :
    itoLevyC1Integral (c • F) L t₀ t = c • itoLevyC1Integral F L t₀ t :=
  (ContinuousLinearMap.map_itoLevyC1Integral (c • ContinuousLinearMap.id ℝ E) hF hint).symm

/-- When `F` is `C¹` on `uIcc t₀ t` and `L` is interval-integrable on `[t₀, t]`,
`s ↦ L s • deriv F s` is interval-integrable on `[t₀, t]`. -/
theorem intervalIntegrable_smul_deriv_of_contDiffOn {F : ℝ → E} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.uIcc t₀ t)) (hL : IntervalIntegrable L volume t₀ t) :
    IntervalIntegrable (fun s ↦ L s • deriv F s) volume t₀ t := by
  rcases eq_or_ne t₀ t with rfl | hne
  · exact IntervalIntegrable.refl
  · obtain ⟨_, hcont, hinner⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hne hF
    refine (hL.smul_continuousOn hcont).congr_ae ?_
    filter_upwards [ae_Ioo_restrict_uIoc] with s hsoo
    rw [(hinner s hsoo).2]

/-- **Integration-by-parts identity for `itoLevyC1Integral`**: when both `F` and `L` are `C¹` on
`uIcc t₀ t`, `itoLevyC1Integral F L t₀ t = ∫ s in t₀..t, deriv L s • F s`. -/
theorem itoLevyC1Integral_eq_integral_deriv [CompleteSpace E] {F : ℝ → E} {L : ℝ → ℝ}
    {t₀ t : ℝ} (hF : ContDiffOn ℝ 1 F (Set.uIcc t₀ t))
    (hL : ContDiffOn ℝ 1 L (Set.uIcc t₀ t)) :
    itoLevyC1Integral F L t₀ t = ∫ s in t₀..t, deriv L s • F s := by
  rcases eq_or_ne t₀ t with rfl | hne
  · simp
  · obtain ⟨_, _, hFin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hne hF
    obtain ⟨_, _, hLin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hne hL
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDeriv_right
      hL.continuousOn hF.continuousOn (fun x hx ↦ (hLin x hx).1.hasDerivWithinAt)
      (fun x hx ↦ (hFin x hx).1.hasDerivWithinAt)
      (intervalIntegrable_deriv_uIcc_sub hL left_mem_uIcc right_mem_uIcc)
      (intervalIntegrable_deriv_uIcc_sub hF left_mem_uIcc right_mem_uIcc)
    rw [itoLevyC1Integral_def, hibp]; abel

/-- **Pure-jump evaluation**: for a single step jump `L = (Set.Ici τ).indicator (fun _ ↦ c)` with
`t₀ < τ ≤ t` and `F` `C¹` on `uIcc t₀ t`, `itoLevyC1Integral F L t₀ t = c • F τ`. -/
theorem itoLevyC1Integral_indicator_Ici [CompleteSpace E] {F : ℝ → E} {t₀ τ t c : ℝ}
    (ht₀τ : t₀ < τ) (hτt : τ ≤ t) (hF : ContDiffOn ℝ 1 F (Set.uIcc t₀ t)) :
    itoLevyC1Integral F ((Set.Ici τ).indicator (fun _ ↦ c)) t₀ t = c • F τ := by
  let L : ℝ → ℝ := (Set.Ici τ).indicator (fun _ ↦ c)
  have hτ_mem : τ ∈ Set.uIcc t₀ t := Set.mem_uIcc.mpr (Or.inl ⟨ht₀τ.le, hτt⟩)
  have h0τ : IntervalIntegrable (fun s ↦ L s • deriv F s) volume t₀ τ := by
    refine (IntervalIntegrable.zero (μ := volume) (a := t₀) (b := τ)).congr_ae ?_
    filter_upwards [ae_Ioo_restrict_uIoc] with s hsoo
    rw [min_eq_left ht₀τ.le, max_eq_right ht₀τ.le] at hsoo
    simp [L, Set.notMem_Ici.mpr hsoo.2]
  have hτt_int : IntervalIntegrable (fun s ↦ L s • deriv F s) volume τ t := by
    refine ((intervalIntegrable_deriv_uIcc_sub hF hτ_mem right_mem_uIcc).smul c).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le hτt] at hs
    simp [L, Set.mem_Ici.mpr hs.1.le]
  have hint0τ : ∫ s in t₀..τ, L s • deriv F s = 0 := by
    rw [← intervalIntegral.integral_zero (a := t₀) (b := τ) (μ := volume)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_of_mem_uIoc (a := t₀) (b := τ)] with s hsoo hs
    simp [L, Set.notMem_Ici.mpr (min_eq_left ht₀τ.le ▸ max_eq_right ht₀τ.le ▸ hsoo hs).2]
  have hintτt : ∫ s in τ..t, L s • deriv F s = c • (F t - F τ) := by
    have heq : ∫ s in τ..t, L s • deriv F s = c • ∫ s in τ..t, deriv F s := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
      rw [Set.uIoc_of_le hτt] at hs; simp [L, Set.mem_Ici.mpr hs.1.le]
    rw [heq]; congr 1
    rcases eq_or_lt_of_le hτt with rfl | hlt
    · simp
    · have hFsub := hF.mono (Set.uIcc_subset_uIcc hτ_mem right_mem_uIcc)
      obtain ⟨_, _, hFin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hlt.ne hFsub
      exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hFsub.continuousOn
        (fun x hx ↦ (hFin x hx).1.hasDerivWithinAt)
        (intervalIntegrable_deriv_uIcc_sub hF hτ_mem right_mem_uIcc)
  rw [itoLevyC1Integral_def, ← intervalIntegral.integral_add_adjacent_intervals h0τ hτt_int,
    hint0τ, zero_add, hintτt]
  simp only [indicator_of_mem (Set.mem_Ici.mpr hτt),
    indicator_of_notMem (Set.notMem_Ici.mpr ht₀τ), zero_smul, sub_zero, smul_sub]
  abel

omit [NormedSpace ℝ E] in
/-- Every càdlàg path on `[0, ∞)` is interval-integrable on `[t₀, t]` for all `0 ≤ t₀, t`. -/
theorem intervalIntegrable_of_isCadlag {f : ℝ → E}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    IntervalIntegrable f volume t₀ t := by
  let x : SkorokhodSpace E := ⟨fun s : ℝ≥0 ↦ f (s : ℝ), hf⟩
  refine (SkorokhodSpace.intervalIntegrable x t₀ t).congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  change f (s.toNNReal : ℝ) = f s
  rw [Real.coe_toNNReal s ((le_min ht₀ ht).trans hs.1.le)]

omit [NormedSpace ℝ E] in
/-- Every sample path of a càdlàg Lévy process is interval-integrable on `[t₀, t]` for `0 ≤ t₀, t`.
-/
theorem IsLevyProcess.intervalIntegrable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {X : ℝ → Ω → E} (h : IsLevyProcess P X) (ω : Ω) {t₀ t : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    IntervalIntegrable (X · ω) volume t₀ t :=
  intervalIntegrable_of_isCadlag (h.isCadlag ω) ht₀ ht

private theorem integrable_intervalIntegral_of_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {f : ℝ → Ω → E} {t₀ t : ℝ}
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Set.uIoc t₀ t)).prod P)) :
    Integrable (fun ω ↦ ∫ s in t₀..t, f s ω) P := by
  have hprod := hf.integral_prod_right
  rcases le_total t₀ t with hle | hle
  · refine hprod.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
  · refine hprod.neg.congr (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.neg_apply, Function.uncurry_apply_pair]
    rw [intervalIntegral.integral_symm t t₀, intervalIntegral.integral_of_le hle,
      Set.uIoc_of_ge hle]

/-- **Zero-expectation theorem**: if `L : ℝ → Ω → ℝ` has zero mean on `uIcc t₀ t`, `L t₀, L t ∈ L¹`,
and `(s, ω) ↦ L s ω • deriv F s` is product-integrable, then
`E[itoLevyC1Integral F (L · ω) t₀ t] = 0`. -/
theorem integral_itoLevyC1Integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace E]
    {P : Measure Ω} [SFinite P] {F : ℝ → E} {L : ℝ → Ω → ℝ} {t₀ t : ℝ}
    (hmean : ∀ s ∈ Set.uIcc t₀ t, ∫ ω, L s ω ∂P = 0)
    (ht₀ : Integrable (L t₀) P) (ht : Integrable (L t) P)
    (hFubini : Integrable (Function.uncurry fun s ω ↦ L s ω • deriv F s)
      ((volume.restrict (Set.uIoc t₀ t)).prod P)) :
    ∫ ω, itoLevyC1Integral F (fun s ↦ L s ω) t₀ t ∂P = 0 := by
  have hint_t : Integrable (fun ω ↦ L t ω • F t) P := ht.smul_const (F t)
  have hint_t₀ : Integrable (fun ω ↦ L t₀ ω • F t₀) P := ht₀.smul_const (F t₀)
  have hint_sub : Integrable (fun ω ↦ L t ω • F t - L t₀ ω • F t₀) P := hint_t.sub hint_t₀
  have hint_int := integrable_intervalIntegral_of_prod hFubini
  simp_rw [itoLevyC1Integral_def]
  rw [integral_sub hint_sub hint_int, integral_sub hint_t hint_t₀,
    integral_smul_const, integral_smul_const, hmean t right_mem_uIcc, hmean t₀ left_mem_uIcc,
    zero_smul, zero_smul, sub_zero, zero_sub,
    ← MeasureTheory.intervalIntegral_integral_swap hFubini]
  have hzero_s : ∫ s in t₀..t, ∫ ω, L s ω • deriv F s ∂P = 0 := by
    rw [← intervalIntegral.integral_zero (a := t₀) (b := t) (μ := volume)]
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [integral_smul_const, hmean s (Set.uIoc_subset_uIcc hs), zero_smul]
  rw [hzero_s, neg_zero]

end ItoLevyC1Integral

section MatrixC1StieltjesIntegral

/-- Pathwise matrix-valued Stieltjes integral `∫_{t₀}^t Ψ(s) dZ(s)` of a `C¹` matrix kernel `Ψ`
against a vector path `Z`, defined via integration by parts as
`Ψ t *ᵥ Z t - Ψ t₀ *ᵥ Z t₀ - ∫ s in t₀..t, (deriv Ψ s) *ᵥ Z s`. -/
def matrixC1StieltjesIntegral {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (t₀ t : ℝ) : Fin n → ℝ :=
  Ψ t *ᵥ Z t - Ψ t₀ *ᵥ Z t₀ - ∫ s in t₀..t, (deriv Ψ s) *ᵥ Z s

/-- Definitional unfolding of `ProbabilityTheory.matrixC1StieltjesIntegral`. -/
theorem matrixC1StieltjesIntegral_def {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (t₀ t : ℝ) :
    matrixC1StieltjesIntegral Ψ Z t₀ t =
      Ψ t *ᵥ Z t - Ψ t₀ *ᵥ Z t₀ - ∫ s in t₀..t, (deriv Ψ s) *ᵥ Z s := by rfl

/-- The matrix Stieltjes integral over a degenerate interval `[t, t]` vanishes. -/
@[simp]
theorem matrixC1StieltjesIntegral_self {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (t : ℝ) : matrixC1StieltjesIntegral Ψ Z t t = 0 := by
  simp [matrixC1StieltjesIntegral_def]

/-- The matrix Stieltjes integral with zero matrix kernel vanishes. -/
@[simp]
theorem matrixC1StieltjesIntegral_zero_left {n : ℕ} (Z : ℝ → Fin n → ℝ) (t₀ t : ℝ) :
    matrixC1StieltjesIntegral (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) Z t₀ t = 0 := by
  have h0 : ∀ s : ℝ, deriv (fun _ : ℝ ↦ (0 : Matrix (Fin n) (Fin n) ℝ)) s = 0 :=
    fun s ↦ congrFun (deriv_const' (0 : Matrix (Fin n) (Fin n) ℝ)) s
  simp [matrixC1StieltjesIntegral_def,
    show (0 : ℝ → Matrix (Fin n) (Fin n) ℝ) = fun _ ↦ 0 from rfl, h0]

/-- The matrix Stieltjes integral against the zero vector path vanishes. -/
@[simp]
theorem matrixC1StieltjesIntegral_zero_right {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ t : ℝ) : matrixC1StieltjesIntegral Ψ (0 : ℝ → Fin n → ℝ) t₀ t = 0 := by
  simp [matrixC1StieltjesIntegral_def]

/-- Congruence of `matrixC1StieltjesIntegral` in the vector path `Z` on `[t₀, t]`. -/
theorem matrixC1StieltjesIntegral_congr {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {Z₁ Z₂ : ℝ → Fin n → ℝ} {t₀ t : ℝ} (ht₀ : Z₁ t₀ = Z₂ t₀) (ht : Z₁ t = Z₂ t)
    (hZ : Set.EqOn Z₁ Z₂ (Set.uIoc t₀ t)) :
    matrixC1StieltjesIntegral Ψ Z₁ t₀ t = matrixC1StieltjesIntegral Ψ Z₂ t₀ t := by
  rw [matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def, ht₀, ht]
  congr 1; exact intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ by rw [hZ hs])

/-- Additivity of `matrixC1StieltjesIntegral` in the vector path `Z`. -/
theorem matrixC1StieltjesIntegral_add_right {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {Z₁ Z₂ : ℝ → Fin n → ℝ} {t₀ t : ℝ}
    (hi₁ : IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ Z₁ s) volume t₀ t)
    (hi₂ : IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ Z₂ s) volume t₀ t) :
    matrixC1StieltjesIntegral Ψ (Z₁ + Z₂) t₀ t =
      matrixC1StieltjesIntegral Ψ Z₁ t₀ t + matrixC1StieltjesIntegral Ψ Z₂ t₀ t := by
  rw [matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def]
  have hint : ∫ s in t₀..t, (deriv Ψ s) *ᵥ (Z₁ + Z₂) s =
      (∫ s in t₀..t, (deriv Ψ s) *ᵥ Z₁ s) + ∫ s in t₀..t, (deriv Ψ s) *ᵥ Z₂ s := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [Pi.add_apply, Matrix.mulVec_add]
  rw [hint, Pi.add_apply, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_add]; abel

/-- Scalar homogeneity of `matrixC1StieltjesIntegral` in the vector path `Z`. -/
theorem matrixC1StieltjesIntegral_smul_right {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (Z : ℝ → Fin n → ℝ) (t₀ t : ℝ) :
    matrixC1StieltjesIntegral Ψ (c • Z) t₀ t = c • matrixC1StieltjesIntegral Ψ Z t₀ t := by
  rw [matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def]
  have hint : ∫ s in t₀..t, (deriv Ψ s) *ᵥ (c • Z) s =
      c • ∫ s in t₀..t, (deriv Ψ s) *ᵥ Z s := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [Pi.smul_apply, Matrix.mulVec_smul]
  rw [hint, Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub,
    smul_sub]

/-- Interval additivity of `matrixC1StieltjesIntegral` over adjacent intervals. -/
theorem matrixC1StieltjesIntegral_add_adjacent {n : ℕ} (Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) {t₀ t₁ t₂ : ℝ}
    (h01 : IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ Z s) volume t₀ t₁)
    (h12 : IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ Z s) volume t₁ t₂) :
    matrixC1StieltjesIntegral Ψ Z t₀ t₁ + matrixC1StieltjesIntegral Ψ Z t₁ t₂ =
      matrixC1StieltjesIntegral Ψ Z t₀ t₂ := by
  rw [matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12]
  abel

/-- Left multiplication by a constant matrix `M` pulls inside `matrixC1StieltjesIntegral`. -/
theorem mulVec_matrixC1StieltjesIntegral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {Z : ℝ → Fin n → ℝ} {t₀ t : ℝ}
    (hΨ : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), DifferentiableAt ℝ Ψ s)
    (hint : IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ Z s) volume t₀ t) :
    M *ᵥ matrixC1StieltjesIntegral Ψ Z t₀ t =
      matrixC1StieltjesIntegral (fun s ↦ M * Ψ s) Z t₀ t := by
  rw [matrixC1StieltjesIntegral_def, matrixC1StieltjesIntegral_def, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hcomm := (mulVecRightCLM n M).intervalIntegral_comp_comm hint
  simp only [mulVecRightCLM_apply] at hcomm
  rw [← hcomm]; congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_of_mem_uIoc (a := t₀) (b := t)] with s hsoo hs
  rw [Matrix.mulVec_mulVec]
  exact congrArg (· *ᵥ Z s)
    ((matMulLeftCLM n M).hasFDerivAt.comp_hasDerivAt s (hΨ s (hsoo hs)).hasDerivAt).deriv.symm

private theorem integral_deriv_mulVec_integral_lt {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {a b : ℝ} (hab : a < b)
    (hΨ : ContDiffOn ℝ 1 Ψ (Set.uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    ∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in a..s, g u) =
      Ψ b *ᵥ (∫ u in a..b, g u) - ∫ u in a..b, Ψ u *ᵥ g u := by
  obtain ⟨_, hΨc, hΨin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hab.ne hΨ
  let Ψ' : ℝ → Matrix (Fin n) (Fin n) ℝ := derivWithin Ψ (Set.uIcc a b)
  let I : Set ℝ := Set.Ioc a b
  let μ : Measure ℝ := volume.restrict I
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc a b, ‖Ψ' s‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΨc
    exact ⟨max C 0, le_max_right _ _,
      fun s hs ↦ (hC s (Set.Icc_subset_uIcc hs)).trans (le_max_left _ _)⟩
  let F : ℝ → ℝ → Fin n → ℝ := fun s u ↦ if u ≤ s then Ψ' s *ᵥ g u else 0
  have hg_meas : AEStronglyMeasurable g μ := by
    simpa [μ, I, Set.uIoc_of_le hab.le] using hg.1.aestronglyMeasurable
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Ψ' p.1 *ᵥ g p.2) (μ.prod μ) := by
    have hfun : (fun p : ℝ × ℝ ↦ Ψ' p.1 *ᵥ g p.2) =
        fun p : ℝ × ℝ ↦ ∑ j : Fin n, g p.2 j • (Ψ' p.1 *ᵥ Pi.single j (1 : ℝ)) :=
      funext fun p ↦ mulVec_eq_sum_single (Ψ' p.1) (g p.2)
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 j) (μ.prod μ) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
        j).continuous.comp_aestronglyMeasurable hg_meas).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ))
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Ψ' p.1 *ᵥ Pi.single j (1 : ℝ)) (μ.prod μ) :=
      ((((mulVecLeftCLM n (Pi.single j (1 : ℝ))).continuous.comp_continuousOn
        (hΨc.mono Set.Icc_subset_uIcc)).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ))
    exact h1.smul h2
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
    (hprod_meas.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (.of_forall fun ⟨s, u⟩ ↦ by by_cases h : u ≤ s <;> simp [F, h])
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hg_int : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hg
    refine ((integrable_const C).mul_prod hg_int.norm).mono' hF_meas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ∈ I ∧ p.2 ∈ I :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
        (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦
          ae_restrict_mem measurableSet_Ioc |>.mono fun y hy ↦ ⟨hx, hy⟩)
    filter_upwards [hae] with ⟨s, u⟩ ⟨hs, _⟩
    by_cases hus : u ≤ s
    · simp only [Function.uncurry_apply_pair, F, hus, ↓reduceIte]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hC s (Set.Ioc_subset_Icc_self hs)) (norm_nonneg _))
    · simp [F, hus, mul_nonneg hC0 (norm_nonneg _)]
  have hlhs : ∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in a..s, g u) =
      ∫ s, (∫ u, F s u ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine integral_congr_ae ?_
    have hae_oo : ∀ᵐ s ∂μ, s ∈ Set.Ioo (min a b) (max a b) := by
      simpa [μ, I, Set.uIoc_of_le hab.le] using ae_Ioo_restrict_uIoc (a := a) (b := b)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_oo] with s hs hsoo
    have hΨs : deriv Ψ s = Ψ' s := (hΨin s hsoo).2.symm
    rw [hΨs]
    have hgs : IntervalIntegrable g volume a s :=
      hg.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨hs.1.le, hs.2⟩)))
    have hcomm := (mulVecRightCLM n (Ψ' s)).intervalIntegral_comp_comm hgs
    simp only [mulVecRightCLM_apply] at hcomm
    rw [← hcomm, intervalIntegral.integral_of_le hs.1.le]
    have hset_eq : Set.Ioc a s = Set.Iic s ∩ I := by
      ext u; simp only [I, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, ⟨h1, h2.trans hs.2⟩⟩, fun ⟨h2, ⟨h1, _⟩⟩ ↦ ⟨h1, h2⟩⟩
    rw [hset_eq, ← Measure.restrict_restrict measurableSet_Iic,
      ← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (.of_forall fun u ↦ by by_cases hus : u ≤ s <;> simp [F, hus])
  have hrhs : ∫ u, (∫ s, F s u ∂μ) ∂μ =
      Ψ b *ᵥ (∫ u in a..b, g u) - ∫ u in a..b, Ψ u *ᵥ g u := by
    have hinner : ∀ u ∈ I, ∫ s, F s u ∂μ = Ψ b *ᵥ g u - Ψ u *ᵥ g u := by
      intro u hu
      have hset_eq : Set.Ioc u b = Set.Ioi u ∩ I := by
        ext s; simp only [I, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨hu.1.trans h1, h2⟩⟩, fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
      have hint_eq : ∫ s, F s u ∂μ = ∫ s in u..b, Ψ' s *ᵥ g u := by
        rw [intervalIntegral.integral_of_le hu.2, hset_eq,
          ← Measure.restrict_restrict measurableSet_Ioi,
          Measure.restrict_congr_set Ioi_ae_eq_Ici,
          ← integral_indicator measurableSet_Ici]
        exact integral_congr_ae (.of_forall fun s ↦ by by_cases hus : u ≤ s <;> simp [F, hus])
      rw [hint_eq]
      have hsub : Set.uIcc u b ⊆ Set.uIcc a b :=
        Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hu)) right_mem_uIcc
      have hderiv : ∀ s ∈ Set.Ioo (min u b) (max u b),
          HasDerivWithinAt (fun x ↦ Ψ x *ᵥ g u) (Ψ' s *ᵥ g u) (Set.Ioi s) s := fun s hs ↦ by
        rw [min_eq_left hu.2, max_eq_right hu.2] at hs
        have hs_ab : s ∈ Set.Ioo (min a b) (max a b) := by
          rw [min_eq_left hab.le, max_eq_right hab.le]; exact ⟨hu.1.trans hs.1, hs.2⟩
        have hΨs : HasDerivAt Ψ (Ψ' s) s := by
          have h1 := (hΨin s hs_ab).1
          rwa [← (hΨin s hs_ab).2] at h1
        exact ((mulVecLeftCLM n (g u)).hasFDerivAt.comp_hasDerivAt s hΨs).hasDerivWithinAt
      have hsub_eq : ((mulVecLeftCLM n (g u)) ∘ Ψ) b - ((mulVecLeftCLM n (g u)) ∘ Ψ) u =
          Ψ b *ᵥ g u - Ψ u *ᵥ g u := by
        simp only [Function.comp_apply, mulVecLeftCLM_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
        ((mulVecLeftCLM n (g u)).continuous.comp_continuousOn (hΨ.continuousOn.mono hsub)) hderiv
        ((mulVecLeftCLM n (g u)).continuous.comp_continuousOn (hΨc.mono hsub)).intervalIntegrable,
        hsub_eq]
    have hcong : ∫ u, (∫ s, F s u ∂μ) ∂μ = ∫ u in a..b, (Ψ b *ᵥ g u - Ψ u *ᵥ g u) := by
      rw [intervalIntegral.integral_of_le hab.le]
      exact integral_congr_ae (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ hinner u hu)
    have hint1 : IntervalIntegrable (fun u ↦ Ψ b *ᵥ g u) volume a b :=
      clm_intervalIntegrable (mulVecRightCLM n (Ψ b)) hg
    rw [hcong, intervalIntegral.integral_sub hint1
      (intervalIntegrable_mulVec_of_continuousOn hΨ.continuousOn hg)]
    have hcomm := (mulVecRightCLM n (Ψ b)).intervalIntegral_comp_comm hg
    simp only [mulVecRightCLM_apply] at hcomm; rw [hcomm]
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int, hrhs]

/-- **Volterra Fubini identity for `C¹` matrix kernels**: for `C¹` `Ψ` and interval-integrable
`g` on `uIcc a b`,
`∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in a..s, g u) =
  Ψ b *ᵥ (∫ u in a..b, g u) - ∫ u in a..b, Ψ u *ᵥ g u`. -/
theorem integral_deriv_mulVec_integral {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {a b : ℝ}
    (hΨ : ContDiffOn ℝ 1 Ψ (Set.uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    ∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in a..s, g u) =
      Ψ b *ᵥ (∫ u in a..b, g u) - ∫ u in a..b, Ψ u *ᵥ g u := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact integral_deriv_mulVec_integral_lt hab hΨ hg
  · simp
  · have hΨ' : ContDiffOn ℝ 1 Ψ (Set.uIcc b a) := by rwa [Set.uIcc_comm]
    have hg' : IntervalIntegrable g volume b a := hg.symm
    have hsplit : ∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in a..s, g u) =
        (∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in a..b, g u)) +
          ∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in b..s, g u) := by
      have hi1 : IntervalIntegrable (fun s ↦ (deriv Ψ s) *ᵥ (∫ u in a..b, g u)) volume a b :=
        clm_intervalIntegrable (mulVecLeftCLM n (∫ u in a..b, g u))
          (intervalIntegrable_deriv_matrix hΨ left_mem_uIcc right_mem_uIcc)
      have hi2 := (intervalIntegrable_deriv_mulVec hΨ'
        (continuousOn_primitive_uIcc hg').intervalIntegrable).symm
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [← Matrix.mulVec_add, intervalIntegral.integral_add_adjacent_intervals hg
        (hg'.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_comm a b ▸ hs)))]
    have hterm2 : ∫ s in a..b, (deriv Ψ s) *ᵥ (∫ u in b..s, g u) =
        Ψ a *ᵥ (∫ u in a..b, g u) - ∫ u in a..b, Ψ u *ᵥ g u := by
      rw [intervalIntegral.integral_symm b a, integral_deriv_mulVec_integral_lt hba hΨ' hg',
        intervalIntegral.integral_symm a b, intervalIntegral.integral_symm a b, Matrix.mulVec_neg]
      abel
    rw [hsplit, integral_deriv_mulVec_const hba.ne' hΨ (∫ u in a..b, g u), hterm2,
      Matrix.sub_mulVec]
    abel

/-- **Associativity of matrix Stieltjes and pathwise Itô–Lévy integrals**:
for `C¹` `Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ`, `C¹` `G : ℝ → Fin n → ℝ`, and interval-integrable
`L : ℝ → ℝ`, integrating `Ψ` against `Z s := itoLevyC1Integral G L t₀ s` equals
`itoLevyC1Integral (fun s ↦ Ψ s *ᵥ G s) L t₀ t`. -/
theorem matrixC1StieltjesIntegral_itoLevyC1Integral {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : ℝ → Fin n → ℝ} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hΨ : ContDiffOn ℝ 1 Ψ (Set.uIcc t₀ t)) (hG : ContDiffOn ℝ 1 G (Set.uIcc t₀ t))
    (hL : IntervalIntegrable L volume t₀ t) :
    matrixC1StieltjesIntegral Ψ (fun s ↦ itoLevyC1Integral G L t₀ s) t₀ t =
      itoLevyC1Integral (fun s ↦ Ψ s *ᵥ G s) L t₀ t := by
  rcases eq_or_ne t₀ t with rfl | hne
  · simp
  · obtain ⟨_, _, hΨin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hne hΨ
    obtain ⟨_, _, hGin⟩ := hasDerivWithinAt_uIcc_of_contDiffOn hne hG
    have hg := intervalIntegrable_smul_deriv_of_contDiffOn hG hL
    have hfub := integral_deriv_mulVec_integral hΨ hg
    have hG0 := integral_deriv_mulVec_const hne hΨ (G t₀)
    have hi_a : IntervalIntegrable (fun s ↦ L s • ((deriv Ψ s) *ᵥ G s)) volume t₀ t := by
      simpa only [Matrix.mulVec_smul] using
        intervalIntegrable_deriv_mulVec hΨ (hL.smul_continuousOn hG.continuousOn)
    have hsplit_s : ∫ s in t₀..t, (deriv Ψ s) *ᵥ itoLevyC1Integral G L t₀ s =
        (∫ s in t₀..t, L s • ((deriv Ψ s) *ᵥ G s)) -
          L t₀ • (Ψ t *ᵥ G t₀ - Ψ t₀ *ᵥ G t₀) -
          (Ψ t *ᵥ (∫ u in t₀..t, L u • deriv G u) -
            ∫ u in t₀..t, Ψ u *ᵥ (L u • deriv G u)) := by
      have hi2 : IntervalIntegrable (fun s ↦ L t₀ • ((deriv Ψ s) *ᵥ G t₀)) volume t₀ t :=
        (clm_intervalIntegrable (mulVecLeftCLM n (G t₀))
          (intervalIntegrable_deriv_matrix hΨ left_mem_uIcc right_mem_uIcc)).smul (L t₀)
      have hi3 :=
        intervalIntegrable_deriv_mulVec hΨ (continuousOn_primitive_uIcc hg).intervalIntegrable
      have hcongr : ∫ s in t₀..t, (deriv Ψ s) *ᵥ itoLevyC1Integral G L t₀ s =
          ∫ s in t₀..t, (L s • ((deriv Ψ s) *ᵥ G s) - L t₀ • ((deriv Ψ s) *ᵥ G t₀) -
            (deriv Ψ s) *ᵥ (∫ u in t₀..s, L u • deriv G u)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [itoLevyC1Integral_def, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
      rw [hcongr, intervalIntegral.integral_sub (hi_a.sub hi2) hi3,
        intervalIntegral.integral_sub hi_a hi2, intervalIntegral.integral_smul, hG0,
        Matrix.sub_mulVec, hfub]
    have hint_rhs : ∫ u in t₀..t, L u • deriv (fun s ↦ Ψ s *ᵥ G s) u =
        (∫ s in t₀..t, L s • ((deriv Ψ s) *ᵥ G s)) +
          ∫ u in t₀..t, Ψ u *ᵥ (L u • deriv G u) := by
      rw [← intervalIntegral.integral_add hi_a
        (intervalIntegrable_mulVec_of_continuousOn hΨ.continuousOn hg)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_of_mem_uIoc (a := t₀) (b := t)] with u huo hu
      have hd : deriv (fun s ↦ Ψ s *ᵥ G s) u = (deriv Ψ u) *ᵥ G u + Ψ u *ᵥ deriv G u :=
        (hasDerivAt_matrix_mulVec (hΨin u (huo hu)).1 (hGin u (huo hu)).1 rfl rfl).deriv.trans
          (add_comm _ _)
      rw [hd, smul_add, Matrix.mulVec_smul]
    rw [matrixC1StieltjesIntegral_def, itoLevyC1Integral_self, Matrix.mulVec_zero, sub_zero,
      itoLevyC1Integral_def, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hsplit_s, itoLevyC1Integral_def, hint_rhs]
    simp only [Matrix.mulVec_smul, smul_sub]; abel

end MatrixC1StieltjesIntegral

end ProbabilityTheory

end
