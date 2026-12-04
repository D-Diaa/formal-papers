module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Probability.LevyProcess.ItoLevyIntegral

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Non-Autonomous Linear Lévy-Driven Ornstein–Uhlenbeck Equations

This module develops exact variation-of-constants existence, local and global uniqueness, flow
properties, commuting-drift exponential formulas, piecewise-constant concatenation, and mean
evolution for non-autonomous linear Lévy-driven Ornstein–Uhlenbeck equations via two-parameter
Dyson propagators.

## Main declarations

- **Linear Lévy OU equations & variation-of-constants solution**:
  `ProbabilityTheory.IsLinearLevyOUSol`, `isLinearLevyOUSol_def`, `isLinearLevyOUSol_at_initial`,
  `IsLinearLevyOUSolOn`, `isLinearLevyOUSolOn_def`,
  `isLinearLevyOUSol_iff_isLinearLevyOUSolOn_univ`, `linearLevyOUSol`, `linearLevyOUSol_def`,
  `linearLevyOUSol_at_initial`, `intervalIntegrable_linearLevyOUSol`,
  `isLinearLevyOUSol_linearLevyOUSol`, `eqOn_linearLevyOUSol_of_isLinearLevyOUSolOn`,
  `eq_linearLevyOUSol_of_isLinearLevyOUSol`, `isLinearLevyOUSol_iff_eq_linearLevyOUSol`,
  `linearLevyOUSol_trans`, `linearLevyOUSol_of_itoLevyC1Integral`, `linearLevyOUSol_const`,
  `linearLevyOUSol_const_of_itoLevyC1Integral`.
- **Commuting time-dependent drift specializations**:
  `ProbabilityTheory.hasDerivAt_exp_integral_of_commute`,
  `linearPropagator_eq_exp_integral_of_commute`,
  `linearPropagator_symm_eq_exp_neg_integral_of_commute`,
  `linearLevyOUSol_eq_exp_integral_of_commute`,
  `linearLevyOUSol_eq_exp_integral_of_pairwise_commute`.
- **Piecewise-constant propagators & multi-step concatenation**:
  `ProbabilityTheory.piecewiseConstPropagator`, `piecewiseConstPropagator_def`,
  `piecewiseConstPropagator_zero`, `piecewiseConstPropagator_succ_last`,
  `piecewiseConstPropagator_const`, `isUnit_piecewiseConstPropagator`,
  `det_piecewiseConstPropagator`, `piecewiseConstLevyOUSol`, `piecewiseConstLevyOUSol_zero`,
  `piecewiseConstLevyOUSol_succ_last`, `piecewiseConstLevyOUSol_zero_driver`,
  `eq_piecewiseConstLevyOUSol_of_isLinearLevyOUSolOn`, `eq_two_step_const_of_isLinearLevyOUSolOn`.
- **Mean evolution & non-degenerate jump witness**:
  `ProbabilityTheory.integral_linearLevyOUSol_eq`, `exists_nontrivial_linearLevyOUSol_jump`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator NNReal Topology

namespace ProbabilityTheory

section PrivateOUHelpers

private theorem clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun x ↦ T (f x)) volume a b :=
  ⟨T.integrable_comp hf.1, T.integrable_comp hf.2⟩

private theorem continuous_intervalIntegrable_matrix {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (a b : ℝ) :
    @IntervalIntegrable (Matrix (Fin n) (Fin n) ℝ)
      Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (@NormedAddGroup.toENormedAddMonoid _ Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup)
      A volume a b :=
  @Continuous.intervalIntegrable (Matrix (Fin n) (Fin n) ℝ)
    Matrix.linftyOpNormedAddCommGroup volume _ A hA a b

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

private def matMulRightCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mkContinuous ((LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip M) ‖M‖
    fun N ↦ (Matrix.linfty_opNorm_mul N M).trans_eq (mul_comm _ _)

@[simp]
private theorem matMulRightCLM_apply {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    matMulRightCLM n M N = N * M := rfl

private theorem exp_matrix_congr {n : ℕ}
    {t₁ t₂ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)}
    {tr₁ : @IsTopologicalRing (Matrix (Fin n) (Fin n) ℝ) t₁ _}
    {tr₂ : @IsTopologicalRing (Matrix (Fin n) (Fin n) ℝ) t₂ _}
    (ht : t₁ = t₂) (M : Matrix (Fin n) (Fin n) ℝ) :
    @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _ t₁ tr₁ M =
      @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _ t₂ tr₂ M := by
  subst ht; congr 1

private theorem matrix_exp_eq_linfty {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp M =
      @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance M :=
  exp_matrix_congr (Matrix.linftyOpTopologicalSpace_eq _ _ _).symm M

private theorem linearPropagator_const_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    TauCeti.linearPropagator (fun _ ↦ A) t s = NormedSpace.exp ((t - s) • A) := by
  rw [matrix_exp_eq_linfty]; exact TauCeti.linearPropagator_const A t s

private theorem matrix_exp_add_of_commute {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (h : Commute M N) : NormedSpace.exp (M + N) = NormedSpace.exp M * NormedSpace.exp N := by
  simp_rw [matrix_exp_eq_linfty]
  exact NormedSpace.exp_add_of_commute (𝔸 := Matrix (Fin n) (Fin n) ℝ) h

private theorem matrix_exp_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]; exact matrix_exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

private theorem matrix_isUnit_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (NormedSpace.exp M) := by
  rw [matrix_exp_eq_linfty]; exact Matrix.isUnit_exp (𝔸 := ℝ) M

private theorem continuous_mulVecRightCLM_comp {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) :
    Continuous (fun s ↦ mulVecRightCLM n (A s)) := by
  let op : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.mkContinuous
      { toFun := mulVecRightCLM n
        map_add' := fun M N ↦ by ext v i; simp [Matrix.add_mulVec]
        map_smul' := fun c M ↦ by ext v i; simp [Matrix.smul_mulVec] }
      1 (fun M ↦ by
        rw [one_mul]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg M)
          (fun v ↦ Matrix.linfty_opNorm_mulVec M v))
  exact op.continuous.comp hA

private theorem contDiff_of_hasDerivAt_matrix {n : ℕ}
    {f f' : ℝ → Matrix (Fin n) (Fin n) ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf' : Continuous f') :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
  convert hf'
  · exact (Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ).symm
  · exact funext fun s ↦ (hd s).deriv

private theorem contDiff_matrix_exp_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) :
    ContDiff ℝ 1 (fun s : ℝ ↦ NormedSpace.exp ((t₀ - s) • A)) := by
  have h1 : ContDiff ℝ 1
      (fun s : ℝ ↦ @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance ((t₀ - s) • A)) :=
    (NormedSpace.contDiff_exp ℝ (A := Matrix (Fin n) (Fin n) ℝ) (k := 1)).comp
      ((contDiff_const.sub contDiff_id).smul (contDiff_const (c := A)))
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((t₀ - s) • A)) =
      fun s : ℝ ↦ @NormedSpace.exp (Matrix (Fin n) (Fin n) ℝ) _
        (Matrix.linftyOpTopologicalSpace _ _ _) inferInstance ((t₀ - s) • A) :=
    funext fun s ↦ matrix_exp_eq_linfty ((t₀ - s) • A)
  rw [heq]; exact h1

private theorem contDiffOn_mulVec {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hΨ : ContDiffOn ℝ 1 Ψ s) (hg : ContDiffOn ℝ 1 g s) :
    ContDiffOn ℝ 1 (fun x ↦ Ψ x *ᵥ g x) s := by
  have hfun : (fun x ↦ Ψ x *ᵥ g x) =
      fun x ↦ ∑ j : Fin n, g x j • (Ψ x *ᵥ Pi.single j (1 : ℝ)) := by
    ext x i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hfun]
  exact ContDiffOn.sum fun j _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ :=
      fun _ : Fin n ↦ ℝ) j).contDiff.comp_contDiffOn hg).smul
      ((mulVecLeftCLM n (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn hΨ)

private theorem continuousOn_mulVec_of_continuousOn {n : ℕ}
    {Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hΨ : ContinuousOn Ψ s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ Ψ x *ᵥ g x) s := by
  have hfun : (fun x ↦ Ψ x *ᵥ g x) =
      ∑ j : Fin n, fun x ↦ g x j • (Ψ x *ᵥ Pi.single j (1 : ℝ)) := by
    ext x i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hfun]
  exact Finset.sum_induction _ (fun h ↦ ContinuousOn h s)
    (fun _ _ ha hb ↦ ha.add hb) continuousOn_const fun j _ ↦
    (continuousOn_pi.mp hg j).smul
      ((mulVecLeftCLM n (Pi.single j (1 : ℝ))).continuous.comp_continuousOn hΨ)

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
    ext x i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rwa [heq] at hsum

private theorem mulVec_itoLevyC1Integral_of_contDiffOn {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {F : ℝ → Fin n → ℝ} {L : ℝ → ℝ} {t₀ t : ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.uIcc t₀ t)) (hL : IntervalIntegrable L volume t₀ t) :
    M *ᵥ itoLevyC1Integral F L t₀ t = itoLevyC1Integral (fun s ↦ M *ᵥ F s) L t₀ t := by
  rcases eq_or_ne t₀ t with rfl | hne
  · simp
  · have hdiff : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t), DifferentiableAt ℝ F s := fun s hs ↦
      (hF.differentiableOn (by norm_num) s (Ioo_subset_Icc_self hs)).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)
    exact ContinuousLinearMap.map_itoLevyC1Integral (mulVecRightCLM n M) hdiff
      (intervalIntegrable_smul_deriv_of_contDiffOn hF hL)

private theorem integrable_intervalIntegral_of_prod {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} [SFinite P] {f : ℝ → Ω → E}
    {t₀ t : ℝ}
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

private theorem contDiff_linearPropagator_right {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t₀ : ℝ) :
    ContDiff ℝ 1 (fun s ↦ TauCeti.linearPropagator A t₀ s) :=
  contDiff_of_hasDerivAt_matrix (TauCeti.hasDerivAt_linearPropagator_right hA t₀)
    (((TauCeti.continuous_linearPropagator hA).comp
      (continuous_const.prodMk continuous_id) |>.mul hA).neg)

private theorem contDiff_linearPropagator_left {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t₀ : ℝ) :
    ContDiff ℝ 1 (fun s ↦ TauCeti.linearPropagator A s t₀) :=
  contDiff_of_hasDerivAt_matrix (fun s ↦ TauCeti.hasDerivAt_linearPropagator_left hA s t₀)
    (hA.mul ((TauCeti.continuous_linearPropagator hA).comp
      (continuous_id.prodMk continuous_const)))

end PrivateOUHelpers

section LinearLevyOU

/-- A path `X : ℝ → Fin n → ℝ` is a solution of the non-autonomous linear Lévy-driven
Ornstein–Uhlenbeck integral equation `dX(t) = A(t) X(t) dt + dZ(t)` with initial state
`X(t₀) = x₀` if `X t = x₀ + ∫ s in t₀..t, A s *ᵥ X s + (Z t - Z t₀)` for all `t : ℝ`. -/
def IsLinearLevyOUSol {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ) (X : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, X t = x₀ + (∫ s in t₀..t, A s *ᵥ X s) + (Z t - Z t₀)

/-- Definitional characterization of `ProbabilityTheory.IsLinearLevyOUSol`. -/
theorem isLinearLevyOUSol_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ) (X : ℝ → Fin n → ℝ) :
    IsLinearLevyOUSol A Z x₀ t₀ X ↔
      ∀ t, X t = x₀ + (∫ s in t₀..t, A s *ᵥ X s) + (Z t - Z t₀) :=
  Iff.rfl

/-- Evaluating a solution of the linear Lévy OU equation at the initial time `t₀` returns `x₀`. -/
theorem isLinearLevyOUSol_at_initial {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Z : ℝ → Fin n → ℝ} {x₀ : Fin n → ℝ} {t₀ : ℝ} {X : ℝ → Fin n → ℝ}
    (h : IsLinearLevyOUSol A Z x₀ t₀ X) : X t₀ = x₀ := by
  have h0 := h t₀
  simp only [intervalIntegral.integral_same, add_zero, sub_self] at h0
  exact h0

/-- Restricted-domain version of `IsLinearLevyOUSol` on a subset `J ⊆ ℝ`. -/
def IsLinearLevyOUSolOn {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ) (J : Set ℝ) (X : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ J, X t = x₀ + (∫ s in t₀..t, A s *ᵥ X s) + (Z t - Z t₀)

/-- Definitional characterization of `ProbabilityTheory.IsLinearLevyOUSolOn`. -/
theorem isLinearLevyOUSolOn_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ) (J : Set ℝ) (X : ℝ → Fin n → ℝ) :
    IsLinearLevyOUSolOn A Z x₀ t₀ J X ↔
      ∀ t ∈ J, X t = x₀ + (∫ s in t₀..t, A s *ᵥ X s) + (Z t - Z t₀) :=
  Iff.rfl

/-- Global solutions coincide with solutions on `Set.univ`. -/
theorem isLinearLevyOUSol_iff_isLinearLevyOUSolOn_univ {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ)
    (X : ℝ → Fin n → ℝ) :
    IsLinearLevyOUSol A Z x₀ t₀ X ↔ IsLinearLevyOUSolOn A Z x₀ t₀ Set.univ X := by
  simp [isLinearLevyOUSol_def, isLinearLevyOUSolOn_def]

/-- Variation-of-constants solution formula for the non-autonomous linear Lévy-driven OU
equation, expressed via the two-parameter Dyson propagator `TauCeti.linearPropagator A`. -/
def linearLevyOUSol {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ t : ℝ) : Fin n → ℝ :=
  TauCeti.linearPropagator A t t₀ *ᵥ x₀ +
    TauCeti.linearPropagator A t t₀ *ᵥ
      matrixC1StieltjesIntegral (fun s ↦ TauCeti.linearPropagator A t₀ s) Z t₀ t

/-- Definitional unfolding of `ProbabilityTheory.linearLevyOUSol`. -/
theorem linearLevyOUSol_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ t : ℝ) :
    linearLevyOUSol A Z x₀ t₀ t =
      TauCeti.linearPropagator A t t₀ *ᵥ x₀ +
        TauCeti.linearPropagator A t t₀ *ᵥ
          matrixC1StieltjesIntegral (fun s ↦ TauCeti.linearPropagator A t₀ s) Z t₀ t := by
  rfl

/-- At `t = t₀`, `linearLevyOUSol A Z x₀ t₀ t₀` equals `x₀`. -/
@[simp]
theorem linearLevyOUSol_at_initial {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    linearLevyOUSol A Z x₀ t₀ t₀ = x₀ := by
  simp [linearLevyOUSol_def, TauCeti.linearPropagator_self hA t₀]

private theorem linearLevyOUSol_eq_add_integral {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    (x₀ : Fin n → ℝ) (t₀ t : ℝ) :
    linearLevyOUSol A Z x₀ t₀ t =
      Z t + TauCeti.linearPropagator A t t₀ *ᵥ (x₀ - Z t₀) +
        ∫ s in t₀..t, TauCeti.linearPropagator A t s *ᵥ (A s *ᵥ Z s) := by
  have hderiv_eq : ∀ s : ℝ,
      deriv (fun u ↦ TauCeti.linearPropagator A t₀ u) s =
        -(TauCeti.linearPropagator A t₀ s * A s) :=
    fun s ↦ (TauCeti.hasDerivAt_linearPropagator_right hA t₀ s).deriv
  have hint_Z : IntervalIntegrable
      (fun s ↦ deriv (fun u ↦ TauCeti.linearPropagator A t₀ u) s *ᵥ Z s) volume t₀ t := by
    have hcont : Continuous (fun s ↦ deriv (fun u ↦ TauCeti.linearPropagator A t₀ u) s) := by
      simp_rw [hderiv_eq]
      exact ((TauCeti.continuous_linearPropagator hA).comp (continuous_const.prodMk continuous_id)
        |>.mul hA).neg
    exact intervalIntegrable_mulVec_of_continuousOn hcont.continuousOn (hZ t₀ t)
  have hpull := (mulVecRightCLM n (TauCeti.linearPropagator A t t₀)).intervalIntegral_comp_comm
    hint_Z
  simp only [mulVecRightCLM_apply] at hpull
  have hint_eq : TauCeti.linearPropagator A t t₀ *ᵥ
      (∫ s in t₀..t, deriv (fun u ↦ TauCeti.linearPropagator A t₀ u) s *ᵥ Z s) =
      - ∫ s in t₀..t, TauCeti.linearPropagator A t s *ᵥ (A s *ᵥ Z s) := by
    rw [← hpull, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (E := Fin n → ℝ) fun s _ ↦ ?_
    rw [hderiv_eq s, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, TauCeti.linearPropagator_mul_linearPropagator hA t t₀ s,
      ← Matrix.mulVec_mulVec]
  rw [linearLevyOUSol_def, matrixC1StieltjesIntegral_def, Matrix.mulVec_sub, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, TauCeti.linearPropagator_mul_linearPropagator hA t t₀ t,
    TauCeti.linearPropagator_self hA t, Matrix.one_mulVec, TauCeti.linearPropagator_self hA t₀,
    Matrix.one_mulVec, hint_eq, Matrix.mulVec_sub]
  abel

/-- For continuous `A` and interval-integrable `Z`, `linearLevyOUSol A Z x₀ t₀` is
interval-integrable on every compact interval `[a, b]`. -/
theorem intervalIntegrable_linearLevyOUSol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    (x₀ : Fin n → ℝ) (t₀ a b : ℝ) :
    IntervalIntegrable (linearLevyOUSol A Z x₀ t₀) volume a b := by
  have hfun : linearLevyOUSol A Z x₀ t₀ = fun t ↦
      Z t + (TauCeti.linearPropagator A t t₀ *ᵥ (x₀ - Z t₀) +
        TauCeti.dysonSeriesLeft A t *ᵥ
          ∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ (A s *ᵥ Z s)) := by
    funext t
    rw [linearLevyOUSol_eq_add_integral hA hZ x₀ t₀ t, add_assoc]
    congr 2
    have hint_s : IntervalIntegrable
        (fun s ↦ TauCeti.dysonSeries (-A) s *ᵥ (A s *ᵥ Z s)) volume t₀ t :=
      intervalIntegrable_mulVec_of_continuousOn
        (TauCeti.continuous_dysonSeries hA.neg).continuousOn
        (intervalIntegrable_mulVec_of_continuousOn hA.continuousOn (hZ t₀ t))
    have hcomm := (mulVecRightCLM n (TauCeti.dysonSeriesLeft A t)).intervalIntegral_comp_comm
      hint_s
    simp only [mulVecRightCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr (E := Fin n → ℝ) fun s _ ↦ ?_
    rw [TauCeti.linearPropagator_def, ← Matrix.mulVec_mulVec]
  rw [hfun]
  have hcont1 : Continuous (fun t ↦ TauCeti.linearPropagator A t t₀ *ᵥ (x₀ - Z t₀)) :=
    (mulVecLeftCLM n (x₀ - Z t₀)).continuous.comp
      ((TauCeti.continuous_linearPropagator hA).comp (continuous_id.prodMk continuous_const))
  have hcont_int : Continuous
      (fun t ↦ ∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ (A s *ᵥ Z s)) :=
    intervalIntegral.continuous_primitive (E := Fin n → ℝ) (fun u v ↦
      intervalIntegrable_mulVec_of_continuousOn
        (TauCeti.continuous_dysonSeries hA.neg).continuousOn
        (intervalIntegrable_mulVec_of_continuousOn hA.continuousOn (hZ u v))) t₀
  have hcont2 : Continuous (fun t ↦ TauCeti.dysonSeriesLeft A t *ᵥ
      ∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ (A s *ᵥ Z s)) := by
    rw [← continuousOn_univ]
    exact continuousOn_mulVec_of_continuousOn
      (TauCeti.continuous_dysonSeriesLeft hA).continuousOn hcont_int.continuousOn
  exact (hZ a b).add (hcont1.add hcont2).continuousOn.intervalIntegrable

/-- **Existence / Duhamel variation-of-constants theorem**: if `A` is continuous and `Z` is
interval-integrable on every compact interval, then `linearLevyOUSol A Z x₀ t₀` solves the
non-autonomous linear Lévy-driven OU equation `IsLinearLevyOUSol A Z x₀ t₀`. -/
theorem isLinearLevyOUSol_linearLevyOUSol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    (x₀ : Fin n → ℝ) (t₀ : ℝ) :
    IsLinearLevyOUSol A Z x₀ t₀ (linearLevyOUSol A Z x₀ t₀) := by
  intro t
  set X : ℝ → Fin n → ℝ := linearLevyOUSol A Z x₀ t₀
  have hAZ : ∀ a b, IntervalIntegrable (fun s ↦ A s *ᵥ Z s) volume a b :=
    fun a b ↦ intervalIntegrable_mulVec_of_continuousOn hA.continuousOn (hZ a b)
  have hX_eq : ∀ s, X s = Z s + TauCeti.linearPropagator A s t₀ *ᵥ (x₀ - Z t₀) +
      (TauCeti.linearPropagator A s t) *ᵥ
        (∫ u in t₀..s, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) := by
    intro s
    change linearLevyOUSol A Z x₀ t₀ s = _
    rw [linearLevyOUSol_eq_add_integral hA hZ x₀ t₀ s]
    congr 1
    have hint_u : IntervalIntegrable
        (fun u ↦ TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) volume t₀ s :=
      intervalIntegrable_mulVec_of_continuousOn
        ((TauCeti.continuous_linearPropagator hA).comp
          (continuous_const.prodMk continuous_id)).continuousOn (hAZ t₀ s)
    have hcomm := (mulVecRightCLM n (TauCeti.linearPropagator A s t)).intervalIntegral_comp_comm
      hint_u
    simp only [mulVecRightCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr (E := Fin n → ℝ) fun u _ ↦ ?_
    rw [← TauCeti.linearPropagator_mul_linearPropagator hA s t u, ← Matrix.mulVec_mulVec]
  have hAX_eq : ∀ s, A s *ᵥ X s =
      A s *ᵥ Z s + (A s * TauCeti.linearPropagator A s t₀) *ᵥ (x₀ - Z t₀) +
        (A s * TauCeti.linearPropagator A s t) *ᵥ
          (∫ u in t₀..s, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) := fun s ↦ by
    rw [hX_eq s, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hi1 : IntervalIntegrable (fun s ↦ A s *ᵥ Z s) volume t₀ t := hAZ t₀ t
  have hi2 : IntervalIntegrable
      (fun s ↦ (A s * TauCeti.linearPropagator A s t₀) *ᵥ (x₀ - Z t₀)) volume t₀ t := by
    have hcont : Continuous (fun s ↦ A s * TauCeti.linearPropagator A s t₀) :=
      hA.mul ((TauCeti.continuous_linearPropagator hA).comp (continuous_id.prodMk continuous_const))
    exact ((mulVecLeftCLM n (x₀ - Z t₀)).continuous.comp hcont).continuousOn.intervalIntegrable
  have hi3 : IntervalIntegrable
      (fun s ↦ (A s * TauCeti.linearPropagator A s t) *ᵥ
        (∫ u in t₀..s, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u))) volume t₀ t := by
    have hcont1 : Continuous (fun s ↦ A s * TauCeti.linearPropagator A s t) :=
      hA.mul ((TauCeti.continuous_linearPropagator hA).comp (continuous_id.prodMk continuous_const))
    have hcont2 : Continuous
        (fun s ↦ ∫ u in t₀..s, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) :=
      intervalIntegral.continuous_primitive (E := Fin n → ℝ) (fun a b ↦
        intervalIntegrable_mulVec_of_continuousOn
          ((TauCeti.continuous_linearPropagator hA).comp
            (continuous_const.prodMk continuous_id)).continuousOn (hAZ a b)) t₀
    exact (continuousOn_mulVec_of_continuousOn
      hcont1.continuousOn hcont2.continuousOn).intervalIntegrable
  have hint_all : ∫ s in t₀..t, A s *ᵥ X s =
      (∫ s in t₀..t, A s *ᵥ Z s) +
        (∫ s in t₀..t, (A s * TauCeti.linearPropagator A s t₀) *ᵥ (x₀ - Z t₀)) +
        ∫ s in t₀..t, (A s * TauCeti.linearPropagator A s t) *ᵥ
          (∫ u in t₀..s, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) := by
    simp_rw [hAX_eq]
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hterm2 : ∫ s in t₀..t, (A s * TauCeti.linearPropagator A s t₀) *ᵥ (x₀ - Z t₀) =
      TauCeti.linearPropagator A t t₀ *ᵥ (x₀ - Z t₀) - (x₀ - Z t₀) := by
    have hderiv : ∀ s ∈ Set.uIcc t₀ t,
        HasDerivAt (fun x ↦ TauCeti.linearPropagator A x t₀ *ᵥ (x₀ - Z t₀))
          ((A s * TauCeti.linearPropagator A s t₀) *ᵥ (x₀ - Z t₀)) s :=
      fun s _ ↦ (mulVecLeftCLM n (x₀ - Z t₀)).hasFDerivAt.comp_hasDerivAt s
        (TauCeti.hasDerivAt_linearPropagator_left hA s t₀)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi2,
      TauCeti.linearPropagator_self hA t₀, Matrix.one_mulVec]
  have hterm3 : ∫ s in t₀..t, (A s * TauCeti.linearPropagator A s t) *ᵥ
        (∫ u in t₀..s, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) =
      (∫ u in t₀..t, TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)) -
        ∫ u in t₀..t, A u *ᵥ Z u := by
    let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ TauCeti.linearPropagator A s t
    let g : ℝ → Fin n → ℝ := fun u ↦ TauCeti.linearPropagator A t u *ᵥ (A u *ᵥ Z u)
    have hΨ_cd : ContDiffOn ℝ 1 Ψ (Set.uIcc t₀ t) :=
      (contDiff_linearPropagator_left hA t).contDiffOn
    have hg_int : IntervalIntegrable g volume t₀ t :=
      intervalIntegrable_mulVec_of_continuousOn
        ((TauCeti.continuous_linearPropagator hA).comp
          (continuous_const.prodMk continuous_id)).continuousOn (hAZ t₀ t)
    have hfub := integral_deriv_mulVec_integral hΨ_cd hg_int
    have hderiv_eq : ∀ s : ℝ, deriv Ψ s = A s * TauCeti.linearPropagator A s t :=
      fun s ↦ (TauCeti.hasDerivAt_linearPropagator_left hA s t).deriv
    simp_rw [hderiv_eq] at hfub
    rw [hfub]
    simp only [Ψ, TauCeti.linearPropagator_self hA t, Matrix.one_mulVec]
    congr 1
    refine intervalIntegral.integral_congr (E := Fin n → ℝ) fun u _ ↦ ?_
    simp only [g, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [TauCeti.linearPropagator_mul_swap hA u t, Matrix.one_mul]
  rw [hint_all, hterm2, hterm3]
  have hX_t := linearLevyOUSol_eq_add_integral hA hZ x₀ t₀ t
  change X t = _ at hX_t
  rw [hX_t]
  abel

/-- **Local uniqueness on compact intervals**: if `X` solves
`IsLinearLevyOUSolOn A Z x₀ t₀ (uIcc t₀ t₁)` and is interval-integrable, then `X` agrees with
`linearLevyOUSol A Z x₀ t₀` on `uIcc t₀ t₁`. -/
theorem eqOn_linearLevyOUSol_of_isLinearLevyOUSolOn {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    {x₀ : Fin n → ℝ} {t₀ t₁ : ℝ} {X : ℝ → Fin n → ℝ}
    (hXint : ∀ a b, IntervalIntegrable X volume a b)
    (hX : IsLinearLevyOUSolOn A Z x₀ t₀ (Set.uIcc t₀ t₁) X) :
    Set.EqOn X (linearLevyOUSol A Z x₀ t₀) (Set.uIcc t₀ t₁) := by
  let Y := linearLevyOUSol A Z x₀ t₀
  have hY : IsLinearLevyOUSol A Z x₀ t₀ Y := isLinearLevyOUSol_linearLevyOUSol hA hZ x₀ t₀
  let W : ℝ → Fin n → ℝ := fun t ↦ X t - Y t
  have hW_int : ∀ a b, IntervalIntegrable W volume a b :=
    fun a b ↦ (hXint a b).sub (intervalIntegrable_linearLevyOUSol hA hZ x₀ t₀ a b)
  have hAW_int : ∀ a b, IntervalIntegrable (fun s ↦ A s *ᵥ W s) volume a b :=
    fun a b ↦ intervalIntegrable_mulVec_of_continuousOn hA.continuousOn (hW_int a b)
  have hW_eq : ∀ t ∈ Set.uIcc t₀ t₁, W t = ∫ s in t₀..t, A s *ᵥ W s := by
    intro t ht
    have hint : (∫ s in t₀..t, A s *ᵥ X s) - (∫ s in t₀..t, A s *ᵥ Y s) =
        ∫ s in t₀..t, A s *ᵥ W s := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_mulVec_of_continuousOn hA.continuousOn (hXint t₀ t))
        (intervalIntegrable_mulVec_of_continuousOn hA.continuousOn
          (intervalIntegrable_linearLevyOUSol hA hZ x₀ t₀ t₀ t))]
      exact intervalIntegral.integral_congr (E := Fin n → ℝ) fun s _ ↦
        (Matrix.mulVec_sub _ _ _).symm
    dsimp only [W]
    rw [hX t ht, hY t, ← hint]
    abel
  have hW_cont : ContinuousOn W (Set.uIcc t₀ t₁) :=
    (intervalIntegral.continuous_primitive (E := Fin n → ℝ) hAW_int t₀).continuousOn.congr
      fun t ht ↦ hW_eq t ht
  have hpicard : ∀ {B : ℝ → Matrix (Fin n) (Fin n) ℝ} {V : ℝ → Fin n → ℝ} {a b : ℝ},
      Continuous B → a < b → ContinuousOn V (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, V t = ∫ s in a..t, B s *ᵥ V s) →
      Set.EqOn V (fun _ ↦ 0) (Set.Icc a b) := by
    intro B V a b hB _ hV_cont hV_eq
    let M : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun s ↦ mulVecRightCLM n (B s)
    have hM_cont : Continuous M := continuous_mulVecRightCLM_comp hB
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hM_cont.continuousOn (s := Set.Icc a b))
    exact TauCeti.eqOn_of_forall_mem_Icc_eq_picard (x₀ := 0)
      (hM_cont.continuousOn.aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ hK t (Set.Ioo_subset_Icc_self ht))
      integrableOn_zero hV_cont continuousOn_const
      (fun t ht ↦ by simpa [ODE.picard_apply, M] using hV_eq t ht)
      (fun t _ ↦ by simp [ODE.picard_apply])
  rcases lt_trichotomy t₀ t₁ with hlt | heq | hgt
  · rw [Set.uIcc_of_le hlt.le] at hW_eq hW_cont ⊢
    exact fun t ht ↦ sub_eq_zero.mp (hpicard hA hlt hW_cont hW_eq ht)
  · subst heq
    intro t ht
    rw [Set.uIcc_self, Set.mem_singleton_iff] at ht
    subst ht
    have h0 := hW_eq t left_mem_uIcc
    simp only [intervalIntegral.integral_same] at h0
    exact sub_eq_zero.mp h0
  · rw [Set.uIcc_comm, Set.uIcc_of_le hgt.le] at hW_eq hW_cont ⊢
    let Wrev : ℝ → Fin n → ℝ := fun u ↦ W (t₁ + t₀ - u)
    let Arev : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ -A (t₁ + t₀ - u)
    have hArev : Continuous Arev := (hA.comp (continuous_const.sub continuous_id)).neg
    have hWrev_cont : ContinuousOn Wrev (Set.Icc t₁ t₀) :=
      hW_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun u hu ↦ ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
    have hWrev_eq : ∀ u ∈ Set.Icc t₁ t₀, Wrev u = ∫ v in t₁..u, Arev v *ᵥ Wrev v := by
      intro u hu
      dsimp only [Wrev, Arev]
      rw [hW_eq _ ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s ↦ A s *ᵥ W s) (t₁ + t₀) (a := t₁) (b := u)
      rw [add_sub_cancel_left] at hsub
      rw [intervalIntegral.integral_symm (t₁ + t₀ - u) t₀, ← hsub, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr (E := Fin n → ℝ) fun v _ ↦
        (Matrix.neg_mulVec _ _).symm
    have hrev0 := hpicard hArev hgt hWrev_cont hWrev_eq
    intro t ht
    have hz : W (t₁ + t₀ - (t₁ + t₀ - t)) = 0 :=
      hrev0 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    rw [show t₁ + t₀ - (t₁ + t₀ - t) = t by ring] at hz
    exact sub_eq_zero.mp hz

/-- **Global uniqueness theorem**: any interval-integrable solution `X` of
`IsLinearLevyOUSol A Z x₀ t₀ X` coincides everywhere with `linearLevyOUSol A Z x₀ t₀`. -/
theorem eq_linearLevyOUSol_of_isLinearLevyOUSol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    {x₀ : Fin n → ℝ} {t₀ : ℝ} {X : ℝ → Fin n → ℝ}
    (hXint : ∀ a b, IntervalIntegrable X volume a b)
    (hX : IsLinearLevyOUSol A Z x₀ t₀ X) :
    X = linearLevyOUSol A Z x₀ t₀ :=
  funext fun t ↦ eqOn_linearLevyOUSol_of_isLinearLevyOUSolOn hA hZ hXint
    (fun s _ ↦ hX s) (t₁ := t) right_mem_uIcc

/-- **Existence and uniqueness equivalence** for the non-autonomous linear Lévy-driven OU
equation. -/
theorem isLinearLevyOUSol_iff_eq_linearLevyOUSol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    {x₀ : Fin n → ℝ} {t₀ : ℝ} {X : ℝ → Fin n → ℝ}
    (hXint : ∀ a b, IntervalIntegrable X volume a b) :
    IsLinearLevyOUSol A Z x₀ t₀ X ↔ X = linearLevyOUSol A Z x₀ t₀ :=
  ⟨eq_linearLevyOUSol_of_isLinearLevyOUSol hA hZ hXint,
   fun h ↦ h ▸ isLinearLevyOUSol_linearLevyOUSol hA hZ x₀ t₀⟩

/-- **Flow / Chapman–Kolmogorov property** for `linearLevyOUSol`: starting from `x₀` at `t₀` and
evolving to `t₁`, then from `t₁` to `t₂`, equals evolving directly from `t₀` to `t₂`. -/
theorem linearLevyOUSol_trans {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    (x₀ : Fin n → ℝ) (t₀ t₁ t₂ : ℝ) :
    linearLevyOUSol A Z (linearLevyOUSol A Z x₀ t₀ t₁) t₁ t₂ =
      linearLevyOUSol A Z x₀ t₀ t₂ := by
  let X := linearLevyOUSol A Z x₀ t₀
  have hX : IsLinearLevyOUSol A Z x₀ t₀ X := isLinearLevyOUSol_linearLevyOUSol hA hZ x₀ t₀
  have hX1 : IsLinearLevyOUSol A Z (X t₁) t₁ X := by
    intro t
    have hint : ∫ s in t₀..t, A s *ᵥ X s =
        (∫ s in t₀..t₁, A s *ᵥ X s) + ∫ s in t₁..t, A s *ᵥ X s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mulVec_of_continuousOn hA.continuousOn
          (intervalIntegrable_linearLevyOUSol hA hZ x₀ t₀ t₀ t₁))
        (intervalIntegrable_mulVec_of_continuousOn hA.continuousOn
          (intervalIntegrable_linearLevyOUSol hA hZ x₀ t₀ t₁ t))).symm
    rw [hX t, hX t₁, hint]
    abel
  exact (congrFun (eq_linearLevyOUSol_of_isLinearLevyOUSol hA hZ
    (intervalIntegrable_linearLevyOUSol hA hZ x₀ t₀) hX1) t₂).symm

/-- **$C^1$ volatility and scalar Lévy driver specialization**: when
`Z s = itoLevyC1Integral (fun u ↦ σ u • e) L t₀ s` with `σ` `C¹` and `L` interval-integrable,
`linearLevyOUSol A Z x₀ t₀ t` simplifies to a single `itoLevyC1Integral` against `L`. -/
theorem linearLevyOUSol_of_itoLevyC1Integral {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {σ : ℝ → ℝ} {t₀ t : ℝ} (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t₀ t))
    (e : Fin n → ℝ) {L : ℝ → ℝ} (hL : IntervalIntegrable L volume t₀ t)
    (x₀ : Fin n → ℝ) :
    linearLevyOUSol A (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) L t₀ s) x₀ t₀ t =
      TauCeti.linearPropagator A t t₀ *ᵥ x₀ +
        TauCeti.linearPropagator A t t₀ *ᵥ
          itoLevyC1Integral (fun s ↦ TauCeti.linearPropagator A t₀ s *ᵥ (σ s • e)) L t₀ t := by
  rw [linearLevyOUSol_def]
  congr 2
  exact matrixC1StieltjesIntegral_itoLevyC1Integral
    (contDiff_linearPropagator_right hA t₀).contDiffOn
    (hσ.smul contDiffOn_const) hL

/-- **Constant-coefficient specialization** of `linearLevyOUSol`. -/
theorem linearLevyOUSol_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t₀ t : ℝ) :
    linearLevyOUSol (fun _ ↦ A) Z x₀ t₀ t =
      NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
        NormedSpace.exp ((t - t₀) • A) *ᵥ
          matrixC1StieltjesIntegral (fun s ↦ NormedSpace.exp ((t₀ - s) • A)) Z t₀ t := by
  simp only [linearLevyOUSol_def, linearPropagator_const_matrix]

/-- **Constant-coefficient specialization with $C^1$ volatility and scalar Lévy driver**:
`linearLevyOUSol (fun _ ↦ A) Z x₀ t₀ t =
  exp((t - t₀) • A) *ᵥ x₀ + ∫_{t₀}^t dL(s) • exp((t - s) • A) *ᵥ (σ s • e)`. -/
theorem linearLevyOUSol_const_of_itoLevyC1Integral {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {σ : ℝ → ℝ} {t₀ t : ℝ}
    (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t₀ t)) (e : Fin n → ℝ)
    {L : ℝ → ℝ} (hL : IntervalIntegrable L volume t₀ t) (x₀ : Fin n → ℝ) :
    linearLevyOUSol (fun _ ↦ A) (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) L t₀ s)
        x₀ t₀ t =
      NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
        itoLevyC1Integral (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (σ s • e)) L t₀ t := by
  rw [linearLevyOUSol_of_itoLevyC1Integral continuous_const hσ e hL x₀]
  simp only [linearPropagator_const_matrix]
  congr 1
  have hF_cd : ContDiffOn ℝ 1 (fun s ↦ NormedSpace.exp ((t₀ - s) • A) *ᵥ (σ s • e))
      (Set.uIcc t₀ t) :=
    contDiffOn_mulVec (contDiff_matrix_exp_sub_smul A t₀).contDiffOn (hσ.smul contDiffOn_const)
  rw [mulVec_itoLevyC1Integral_of_contDiffOn (NormedSpace.exp ((t - t₀) • A)) hF_cd hL]
  congr 1
  ext s i
  rw [Matrix.mulVec_mulVec, ← matrix_exp_add_smul A (t - t₀) (t₀ - s),
    show (t - t₀) + (t₀ - s) = t - s by ring]

private theorem hasDerivAt_exp_of_commute {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {f : ℝ → B} {f' : B} {t : ℝ}
    (hf : HasDerivAt f f' t) (hcomm : Commute f' (f t)) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (f τ)) (f' * NormedSpace.exp (f t)) t := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
  have hexp : HasFDerivAt (NormedSpace.exp : B → B) (fderiv ℝ NormedSpace.exp (f t)) (f t) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (f t)).differentiableAt.hasFDerivAt
  have hline1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (f t + s • f'))
      (fderiv ℝ NormedSpace.exp (f t) f') 0 := by
    have harg : HasDerivAt (fun s : ℝ ↦ f t + s • f') f' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const f').const_add (f t)
    have hexp0 : HasFDerivAt (NormedSpace.exp : B → B)
        (fderiv ℝ NormedSpace.exp (f t)) (f t + (0 : ℝ) • f') := by
      simpa using hexp
    exact hexp0.comp_hasDerivAt 0 harg
  have hline2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (f t + s • f'))
      (NormedSpace.exp (f t) * f') 0 := by
    have heq : (fun s : ℝ ↦ NormedSpace.exp (f t + s • f')) =
        fun s : ℝ ↦ NormedSpace.exp (f t) * NormedSpace.exp (s • f') :=
      funext fun s ↦ NormedSpace.exp_add_of_commute (hcomm.symm.smul_right s)
    rw [heq]
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℝ) f' 0).const_mul (NormedSpace.exp (f t))
  have hfderiv : fderiv ℝ NormedSpace.exp (f t) f' = f' * NormedSpace.exp (f t) := by
    rw [hline1.unique hline2]
    exact (hcomm.symm.exp_left).eq
  exact (hexp.comp_hasDerivAt t hf).congr_deriv hfderiv

/-- **Differentiation of the matrix exponential of an integral under commutation**: if `A` is
continuous and `A t` commutes with `∫ s in t₀..t, A s`, then
`HasDerivAt (fun τ ↦ exp (∫ s in t₀..τ, A s)) (A t * exp (∫ s in t₀..t, A s)) t`. -/
theorem hasDerivAt_exp_integral_of_commute {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t₀ t : ℝ)
    (hcomm : Commute (A t) (∫ s in t₀..t, A s)) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (∫ s in t₀..τ, A s))
      (A t * NormedSpace.exp (∫ s in t₀..t, A s)) t := by
  have h1 := hasDerivAt_exp_of_commute (hA.integral_hasStrictDerivAt t₀ t).hasDerivAt hcomm
  simp_rw [← matrix_exp_eq_linfty] at h1
  exact h1

private theorem commute_integral_of_pairwise_commute {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (hcomm : ∀ s u, Commute (A s) (A u)) (a b t : ℝ) :
    Commute (A t) (∫ s in a..b, A s) := by
  dsimp only [Commute, SemiconjBy]
  have hint := continuous_intervalIntegrable_matrix hA a b
  have hL : ∫ s in a..b, A t * A s = A t * ∫ s in a..b, A s :=
    (matMulLeftCLM n (A t)).intervalIntegral_comp_comm hint
  have hR : ∫ s in a..b, A s * A t = (∫ s in a..b, A s) * A t :=
    (matMulRightCLM n (A t)).intervalIntegral_comp_comm hint
  rw [← hL, ← hR]
  exact intervalIntegral.integral_congr (E := Matrix (Fin n) (Fin n) ℝ) fun s _ ↦ hcomm t s

/-- **Propagator formula in the commuting case**: if `A` is continuous and `A t` commutes with
`∫ s in t₀..t, A s` for all `t`, then `TauCeti.linearPropagator A t t₀ = exp (∫ s in t₀..t, A s)`.
-/
theorem linearPropagator_eq_exp_integral_of_commute {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t₀ : ℝ)
    (hcomm : ∀ t, Commute (A t) (∫ s in t₀..t, A s)) (t : ℝ) :
    TauCeti.linearPropagator A t t₀ = NormedSpace.exp (∫ s in t₀..t, A s) := by
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ NormedSpace.exp (∫ s in t₀..τ, A s)
  have hY : ∀ τ, HasDerivAt Y (A τ * Y τ) τ :=
    fun τ ↦ hasDerivAt_exp_integral_of_commute hA t₀ τ (hcomm τ)
  have heq := TauCeti.eq_linearPropagator_mul hA hY t t₀
  have hY0 : Y t₀ = 1 := by simp [Y]
  rw [hY0, mul_one] at heq
  exact heq.symm

/-- **Adjoint propagator formula in the commuting case**: under the same hypotheses,
`TauCeti.linearPropagator A t₀ s = exp (-(∫ u in t₀..s, A u))`. -/
theorem linearPropagator_symm_eq_exp_neg_integral_of_commute {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t₀ : ℝ)
    (hcomm : ∀ s, Commute (A s) (∫ u in t₀..s, A u)) (s : ℝ) :
    TauCeti.linearPropagator A t₀ s = NormedSpace.exp (-(∫ u in t₀..s, A u)) := by
  have hswap := TauCeti.linearPropagator_mul_swap hA s t₀
  rw [linearPropagator_eq_exp_integral_of_commute hA t₀ hcomm s] at hswap
  set M := ∫ u in t₀..s, A u
  calc TauCeti.linearPropagator A t₀ s
      = 1 * TauCeti.linearPropagator A t₀ s := (one_mul _).symm
    _ = (NormedSpace.exp (-M) * NormedSpace.exp M) * TauCeti.linearPropagator A t₀ s := by
        rw [← matrix_exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
          NormedSpace.exp_zero]
    _ = NormedSpace.exp (-M) * (NormedSpace.exp M * TauCeti.linearPropagator A t₀ s) :=
        Matrix.mul_assoc _ _ _
    _ = NormedSpace.exp (-M) := by rw [hswap, mul_one]

/-- **Commuting-generator variation-of-constants formula**: when `A t` commutes with
`∫ s in t₀..t, A s` for all `t`, `linearLevyOUSol A Z x₀ t₀ t` is given explicitly by matrix
exponentials of integrals. -/
theorem linearLevyOUSol_eq_exp_integral_of_commute {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {t₀ : ℝ}
    (hcomm : ∀ t, Commute (A t) (∫ s in t₀..t, A s))
    (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    linearLevyOUSol A Z x₀ t₀ t =
      NormedSpace.exp (∫ u in t₀..t, A u) *ᵥ x₀ +
        NormedSpace.exp (∫ u in t₀..t, A u) *ᵥ
          matrixC1StieltjesIntegral (fun s ↦ NormedSpace.exp (-(∫ u in t₀..s, A u))) Z t₀ t := by
  rw [linearLevyOUSol_def, linearPropagator_eq_exp_integral_of_commute hA t₀ hcomm t,
    show (fun s ↦ TauCeti.linearPropagator A t₀ s) =
        fun s ↦ NormedSpace.exp (-(∫ u in t₀..s, A u)) from
      funext fun s ↦ linearPropagator_symm_eq_exp_neg_integral_of_commute hA t₀ hcomm s]

/-- **Pairwise-commuting generator specialization with $C^1$ volatility and scalar Lévy driver**:
when `∀ s u, Commute (A s) (A u)`, the solution takes the Duhamel form with kernel
`exp (∫ u in s..t, A u)`. -/
theorem linearLevyOUSol_eq_exp_integral_of_pairwise_commute {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (hcomm : ∀ s u, Commute (A s) (A u))
    {σ : ℝ → ℝ} {t₀ t : ℝ} (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t₀ t))
    (e : Fin n → ℝ) {L : ℝ → ℝ} (hL : IntervalIntegrable L volume t₀ t)
    (x₀ : Fin n → ℝ) :
    linearLevyOUSol A (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) L t₀ s) x₀ t₀ t =
      NormedSpace.exp (∫ u in t₀..t, A u) *ᵥ x₀ +
        itoLevyC1Integral (fun s ↦ NormedSpace.exp (∫ u in s..t, A u) *ᵥ (σ s • e)) L t₀ t := by
  have hcomm_int : ∀ τ, Commute (A τ) (∫ u in t₀..τ, A u) :=
    fun τ ↦ commute_integral_of_pairwise_commute hA hcomm t₀ τ τ
  rw [linearLevyOUSol_of_itoLevyC1Integral hA hσ e hL x₀,
    linearPropagator_eq_exp_integral_of_commute hA t₀ hcomm_int t]
  have hprop_eq : (fun s ↦ TauCeti.linearPropagator A t₀ s *ᵥ (σ s • e)) =
      fun s ↦ NormedSpace.exp (-(∫ u in t₀..s, A u)) *ᵥ (σ s • e) :=
    funext fun s ↦ by rw [linearPropagator_symm_eq_exp_neg_integral_of_commute hA t₀ hcomm_int s]
  rw [hprop_eq]
  congr 1
  have hexp_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ NormedSpace.exp (-(∫ u in t₀..s, A u)))
      (Set.uIcc t₀ t) := by
    have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ NormedSpace.exp (-(∫ u in t₀..τ, A u)))
        ((-A s) * NormedSpace.exp (-(∫ u in t₀..s, A u))) s := by
      intro s
      have h1 := hasDerivAt_exp_of_commute (hA.integral_hasStrictDerivAt t₀ s).hasDerivAt.neg
        (commute_integral_of_pairwise_commute hA hcomm t₀ s s).neg_left.neg_right
      simp_rw [← matrix_exp_eq_linfty] at h1
      exact h1
    have hcont_exp : Continuous (fun s ↦ NormedSpace.exp (-(∫ u in t₀..s, A u))) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt
    exact (contDiff_of_hasDerivAt_matrix hd (hA.neg.mul hcont_exp)).contDiffOn
  have hF_cd : ContDiffOn ℝ 1 (fun s ↦ NormedSpace.exp (-(∫ u in t₀..s, A u)) *ᵥ (σ s • e))
      (Set.uIcc t₀ t) :=
    contDiffOn_mulVec hexp_cd (hσ.smul contDiffOn_const)
  rw [mulVec_itoLevyC1Integral_of_contDiffOn (NormedSpace.exp (∫ u in t₀..t, A u)) hF_cd hL]
  congr 1
  ext s i
  rw [Matrix.mulVec_mulVec]
  congr 1
  have hint1 := continuous_intervalIntegrable_matrix hA t₀ t
  have hint2 := continuous_intervalIntegrable_matrix hA t₀ s
  have hcomm_st : Commute (∫ u in t₀..t, A u) (-(∫ u in t₀..s, A u)) := by
    dsimp only [Commute, SemiconjBy]
    have hL1 : ∫ u in t₀..s, (∫ x in t₀..t, A x) * A u =
        (∫ x in t₀..t, A x) * ∫ u in t₀..s, A u :=
      (matMulLeftCLM n (∫ u in t₀..t, A u)).intervalIntegral_comp_comm hint2
    have hR1 : ∫ u in t₀..s, A u * (∫ x in t₀..t, A x) =
        (∫ u in t₀..s, A u) * ∫ x in t₀..t, A x :=
      (matMulRightCLM n (∫ u in t₀..t, A u)).intervalIntegral_comp_comm hint2
    rw [mul_neg, neg_mul, ← hL1, ← hR1]
    congr 1
    exact intervalIntegral.integral_congr (E := Matrix (Fin n) (Fin n) ℝ) fun u _ ↦
      (commute_integral_of_pairwise_commute hA hcomm t₀ t u).symm
  rw [← matrix_exp_add_of_commute hcomm_st, intervalIntegral.integral_symm s t₀, neg_neg,
    add_comm, intervalIntegral.integral_add_adjacent_intervals hint2.symm hint1]

/-- Ordered product propagator for a piecewise-constant matrix generator `A i` on `[τ i.castSucc,
τ i.succ]` over `m` steps (`i = 0, ..., m - 1`):
`exp((τ m - τ (m-1)) • A (m-1)) * ⋯ * exp((τ 1 - τ 0) • A 0)`. -/
def piecewiseConstPropagator {n : ℕ} {m : ℕ} (τ : Fin (m + 1) → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.foldl m (fun acc i ↦ NormedSpace.exp ((τ i.succ - τ i.castSucc) • A i) * acc) 1

/-- Definitional unfolding of `ProbabilityTheory.piecewiseConstPropagator`. -/
theorem piecewiseConstPropagator_def {n m : ℕ} (τ : Fin (m + 1) → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    piecewiseConstPropagator τ A =
      Fin.foldl m (fun acc i ↦ NormedSpace.exp ((τ i.succ - τ i.castSucc) • A i) * acc) 1 := by
  rfl

/-- Over `0` steps, `piecewiseConstPropagator` is the identity matrix `1`. -/
@[simp]
theorem piecewiseConstPropagator_zero {n : ℕ} (τ : Fin 1 → ℝ)
    (A : Fin 0 → Matrix (Fin n) (Fin n) ℝ) :
    piecewiseConstPropagator τ A = 1 := by
  rfl

/-- Right-peeling step recurrence for `piecewiseConstPropagator` at the last interval
`[τ (Fin.last m).castSucc, τ (Fin.last (m + 1))]`. -/
theorem piecewiseConstPropagator_succ_last {n m : ℕ} (τ : Fin (m + 2) → ℝ)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    piecewiseConstPropagator τ A =
      NormedSpace.exp ((τ (Fin.last (m + 1)) - τ (Fin.last m).castSucc) • A (Fin.last m)) *
        piecewiseConstPropagator (fun i : Fin (m + 1) ↦ τ i.castSucc)
          (fun i : Fin m ↦ A i.castSucc) :=
  Fin.foldl_succ_last _ _

/-- When every step matrix equals a constant `A₀`, `piecewiseConstPropagator` telescopes to
`exp ((τ (Fin.last m) - τ 0) • A₀)`. -/
theorem piecewiseConstPropagator_const {n m : ℕ} (τ : Fin (m + 1) → ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) :
    piecewiseConstPropagator τ (fun _ ↦ A₀) =
      NormedSpace.exp ((τ (Fin.last m) - τ 0) • A₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piecewiseConstPropagator_succ_last, ih (fun i : Fin (m + 1) ↦ τ i.castSucc),
      ← matrix_exp_add_smul]
    congr 2
    simp only [Fin.castSucc_zero]
    ring

/-- Every value of `piecewiseConstPropagator` is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_piecewiseConstPropagator {n m : ℕ} (τ : Fin (m + 1) → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (piecewiseConstPropagator τ A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piecewiseConstPropagator_succ_last]
    exact (matrix_isUnit_exp _).mul
      (ih (fun i : Fin (m + 1) ↦ τ i.castSucc) (fun i : Fin m ↦ A i.castSucc))

/-- **Liouville–Jacobi determinant identity for `piecewiseConstPropagator`**:
`det (piecewiseConstPropagator τ A) = exp (∑ i : Fin m, (τ i.succ - τ i.castSucc) * tr (A i))`. -/
theorem det_piecewiseConstPropagator {n m : ℕ} (τ : Fin (m + 1) → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    (piecewiseConstPropagator τ A).det =
      Real.exp (∑ i : Fin m, (τ i.succ - τ i.castSucc) * (A i).trace) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piecewiseConstPropagator_succ_last, Matrix.det_mul,
      ih (fun i : Fin (m + 1) ↦ τ i.castSucc) (fun i : Fin m ↦ A i.castSucc)]
    have hdet_step : (NormedSpace.exp
        ((τ (Fin.last (m + 1)) - τ (Fin.last m).castSucc) • A (Fin.last m))).det =
        Real.exp ((τ (Fin.last (m + 1)) - τ (Fin.last m).castSucc) *
          (A (Fin.last m)).trace) := by
      have h := TauCeti.det_linearPropagator_matrix (A := fun _ ↦ A (Fin.last m))
        continuous_const (τ (Fin.last (m + 1)) - τ (Fin.last m).castSucc) 0
      rw [linearPropagator_const_matrix, sub_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at h
      exact h
    rw [hdet_step, ← Real.exp_add, Fin.sum_univ_castSucc]
    congr 1
    rw [add_comm]
    rfl

/-- Recursive `m`-step variation-of-constants state at `τ (Fin.last m)` for a piecewise-constant
generator `A i` on `[τ i.castSucc, τ i.succ]` driven by `Z`. -/
def piecewiseConstLevyOUSol {n : ℕ} :
    ∀ {m : ℕ}, (Fin (m + 1) → ℝ) → (Fin m → Matrix (Fin n) (Fin n) ℝ) →
      (ℝ → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _, _, x₀ => x₀
  | m + 1, τ, A, Z, x₀ =>
    linearLevyOUSol (fun _ ↦ A (Fin.last m)) Z
      (piecewiseConstLevyOUSol (fun i : Fin (m + 1) ↦ τ i.castSucc)
        (fun i : Fin m ↦ A i.castSucc) Z x₀)
      (τ (Fin.last m).castSucc) (τ (Fin.last (m + 1)))

/-- Over `0` steps, `piecewiseConstLevyOUSol` returns the initial vector `x₀`. -/
@[simp]
theorem piecewiseConstLevyOUSol_zero {n : ℕ} (τ : Fin 1 → ℝ)
    (A : Fin 0 → Matrix (Fin n) (Fin n) ℝ) (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    piecewiseConstLevyOUSol τ A Z x₀ = x₀ := by
  rfl

/-- Step recurrence for `piecewiseConstLevyOUSol`. -/
theorem piecewiseConstLevyOUSol_succ_last {n m : ℕ} (τ : Fin (m + 2) → ℝ)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (Z : ℝ → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    piecewiseConstLevyOUSol τ A Z x₀ =
      linearLevyOUSol (fun _ ↦ A (Fin.last m)) Z
        (piecewiseConstLevyOUSol (fun i : Fin (m + 1) ↦ τ i.castSucc)
          (fun i : Fin m ↦ A i.castSucc) Z x₀)
        (τ (Fin.last m).castSucc) (τ (Fin.last (m + 1))) := by
  rfl

/-- For zero driver `Z = 0`, `piecewiseConstLevyOUSol` reduces to
`piecewiseConstPropagator τ A *ᵥ x₀`. -/
@[simp]
theorem piecewiseConstLevyOUSol_zero_driver {n m : ℕ} (τ : Fin (m + 1) → ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    piecewiseConstLevyOUSol τ A (0 : ℝ → Fin n → ℝ) x₀ =
      piecewiseConstPropagator τ A *ᵥ x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [piecewiseConstLevyOUSol_succ_last, linearLevyOUSol_const,
      matrixC1StieltjesIntegral_zero_right, Matrix.mulVec_zero, add_zero,
      ih (fun i : Fin (m + 1) ↦ τ i.castSucc) (fun i : Fin m ↦ A i.castSucc),
      Matrix.mulVec_mulVec, ← piecewiseConstPropagator_succ_last]

/-- **Multi-step piecewise-constant concatenation theorem**: if `X` is interval-integrable and
solves the constant-`A i` linear Lévy OU equation on each knot interval
`uIcc (τ i.castSucc) (τ i.succ)`, then `X (τ (Fin.last m))` equals
`piecewiseConstLevyOUSol τ A Z (X (τ 0))`. -/
theorem eq_piecewiseConstLevyOUSol_of_isLinearLevyOUSolOn {n m : ℕ}
    (τ : Fin (m + 1) → ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    {Z : ℝ → Fin n → ℝ} (hZ : ∀ a b, IntervalIntegrable Z volume a b)
    {X : ℝ → Fin n → ℝ} (hXint : ∀ a b, IntervalIntegrable X volume a b)
    (hstep : ∀ i : Fin m,
      IsLinearLevyOUSolOn (fun _ ↦ A i) Z (X (τ i.castSucc)) (τ i.castSucc)
        (Set.uIcc (τ i.castSucc) (τ i.succ)) X) :
    X (τ (Fin.last m)) = piecewiseConstLevyOUSol τ A Z (X (τ 0)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev : X (τ (Fin.last m).castSucc) =
        piecewiseConstLevyOUSol (fun i : Fin (m + 1) ↦ τ i.castSucc)
          (fun i : Fin m ↦ A i.castSucc) Z (X (τ 0)) :=
      ih (fun i : Fin (m + 1) ↦ τ i.castSucc) (fun i : Fin m ↦ A i.castSucc)
        (fun i ↦ hstep i.castSucc)
    have hlast : X (τ (Fin.last (m + 1))) =
        linearLevyOUSol (fun _ ↦ A (Fin.last m)) Z (X (τ (Fin.last m).castSucc))
          (τ (Fin.last m).castSucc) (τ (Fin.last (m + 1))) :=
      eqOn_linearLevyOUSol_of_isLinearLevyOUSolOn (A := fun _ ↦ A (Fin.last m))
        continuous_const hZ hXint (hstep (Fin.last m)) right_mem_uIcc
    rw [piecewiseConstLevyOUSol_succ_last, ← hprev]
    exact hlast

/-- **Two-step piecewise-constant concatenation formula**: if `X` solves the constant-`A₁` equation
on `uIcc t₀ t₁` with `X t₀ = x₀` and the constant-`A₂` equation on `uIcc t₁ t₂`, then `X t₂` is
given by the two-step ordered matrix exponential formula. -/
theorem eq_two_step_const_of_isLinearLevyOUSolOn {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) {Z : ℝ → Fin n → ℝ}
    (hZ : ∀ a b, IntervalIntegrable Z volume a b) {x₀ : Fin n → ℝ} {t₀ t₁ t₂ : ℝ}
    {X : ℝ → Fin n → ℝ} (hXint : ∀ a b, IntervalIntegrable X volume a b)
    (h1 : IsLinearLevyOUSolOn (fun _ ↦ A₁) Z x₀ t₀ (Set.uIcc t₀ t₁) X)
    (h2 : IsLinearLevyOUSolOn (fun _ ↦ A₂) Z (X t₁) t₁ (Set.uIcc t₁ t₂) X) :
    X t₂ =
      (NormedSpace.exp ((t₂ - t₁) • A₂) * NormedSpace.exp ((t₁ - t₀) • A₁)) *ᵥ x₀ +
        NormedSpace.exp ((t₂ - t₁) • A₂) *ᵥ
          (NormedSpace.exp ((t₁ - t₀) • A₁) *ᵥ
            matrixC1StieltjesIntegral (fun s ↦ NormedSpace.exp ((t₀ - s) • A₁)) Z t₀ t₁) +
        NormedSpace.exp ((t₂ - t₁) • A₂) *ᵥ
          matrixC1StieltjesIntegral (fun s ↦ NormedSpace.exp ((t₁ - s) • A₂)) Z t₁ t₂ := by
  have hx1 : X t₁ = linearLevyOUSol (fun _ ↦ A₁) Z x₀ t₀ t₁ :=
    eqOn_linearLevyOUSol_of_isLinearLevyOUSolOn continuous_const hZ hXint h1 right_mem_uIcc
  have hx2 : X t₂ = linearLevyOUSol (fun _ ↦ A₂) Z (X t₁) t₁ t₂ :=
    eqOn_linearLevyOUSol_of_isLinearLevyOUSolOn continuous_const hZ hXint h2 right_mem_uIcc
  rw [hx2, hx1, linearLevyOUSol_const, linearLevyOUSol_const, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]

/-- **Expectation of the linear Lévy OU process**: if `x₀` is integrable and `L` is a mean-zero
process satisfying Fubini joint integrability on `[t₀, t]`, then
`E[X(t)] = Φ(t, t₀) E[X(t₀)]`. -/
theorem integral_linearLevyOUSol_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {σ : ℝ → ℝ} {t₀ t : ℝ} (hσ : ContDiffOn ℝ 1 σ (Set.uIcc t₀ t)) (e : Fin n → ℝ)
    {L : ℝ → Ω → ℝ} (hL_int : ∀ ω, IntervalIntegrable (fun s ↦ L s ω) volume t₀ t)
    (hmean : ∀ s ∈ Set.uIcc t₀ t, ∫ ω, L s ω ∂P = 0)
    (ht₀ : Integrable (L t₀) P) (ht : Integrable (L t) P)
    (hFubini : Integrable
      (Function.uncurry fun s ω ↦
        L s ω • deriv (fun u ↦ TauCeti.linearPropagator A t₀ u *ᵥ (σ u • e)) s)
      ((volume.restrict (Set.uIoc t₀ t)).prod P))
    {x₀ : Ω → Fin n → ℝ} (hx₀ : Integrable x₀ P) :
    ∫ ω, linearLevyOUSol A
        (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) (fun u ↦ L u ω) t₀ s)
        (x₀ ω) t₀ t ∂P =
      TauCeti.linearPropagator A t t₀ *ᵥ ∫ ω, x₀ ω ∂P := by
  let F : ℝ → Fin n → ℝ := fun u ↦ TauCeti.linearPropagator A t₀ u *ᵥ (σ u • e)
  let M : Matrix (Fin n) (Fin n) ℝ := TauCeti.linearPropagator A t t₀
  have hpath : ∀ ω, linearLevyOUSol A
      (fun s ↦ itoLevyC1Integral (fun u ↦ σ u • e) (fun u ↦ L u ω) t₀ s)
      (x₀ ω) t₀ t =
      M *ᵥ x₀ ω + M *ᵥ itoLevyC1Integral F (fun u ↦ L u ω) t₀ t :=
    fun ω ↦ linearLevyOUSol_of_itoLevyC1Integral hA hσ e (hL_int ω) (x₀ ω)
  simp_rw [hpath]
  have hint2 := integrable_intervalIntegral_of_prod hFubini
  have hint_ito : Integrable (fun ω ↦ itoLevyC1Integral F (fun u ↦ L u ω) t₀ t) P := by
    simp_rw [itoLevyC1Integral_def]
    exact ((ht.smul_const (F t)).sub (ht₀.smul_const (F t₀))).sub hint2
  have hi1 : Integrable (fun ω ↦ M *ᵥ x₀ ω) P := (mulVecRightCLM n M).integrable_comp hx₀
  have hi2 : Integrable (fun ω ↦ M *ᵥ itoLevyC1Integral F (fun u ↦ L u ω) t₀ t) P :=
    (mulVecRightCLM n M).integrable_comp hint_ito
  have hcomm1 := (mulVecRightCLM n M).integral_comp_comm hx₀
  have hcomm2 := (mulVecRightCLM n M).integral_comp_comm hint_ito
  simp only [mulVecRightCLM_apply] at hcomm1 hcomm2
  rw [integral_add hi1 hi2, hcomm1, hcomm2,
    integral_itoLevyC1Integral_eq_zero hmean ht₀ ht hFubini, Matrix.mulVec_zero, add_zero]

/-- **Non-degenerate `2 × 2` jump witness**: explicit non-trivial solution of a constant-drift
`2 × 2` linear OU equation driven by a unit step jump `1_{[1, ∞)}`, verifying both initial state
and non-zero jump response. -/
theorem exists_nontrivial_linearLevyOUSol_jump :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) (Z : ℝ → Fin 2 → ℝ),
      x₀ ≠ 0 ∧
      IsLinearLevyOUSol (fun _ ↦ A) Z x₀ 0 (linearLevyOUSol (fun _ ↦ A) Z x₀ 0) ∧
      linearLevyOUSol (fun _ ↦ A) Z x₀ 0 0 = x₀ ∧
      linearLevyOUSol (fun _ ↦ A) Z x₀ 0 2 =
        NormedSpace.exp ((2 : ℝ) • A) *ᵥ x₀ + NormedSpace.exp ((1 : ℝ) • A) *ᵥ ![1, 0] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.liouvilleCoeffFinTwo
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let L : ℝ → ℝ := (Set.Ici (1 : ℝ)).indicator (fun _ ↦ 1)
  let Z : ℝ → Fin 2 → ℝ := fun s ↦ itoLevyC1Integral (fun _ ↦ ![1, 0]) L 0 s
  have hL_int : ∀ a b, IntervalIntegrable L volume a b := fun a b ↦ by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    by_cases hs : (1 : ℝ) ≤ s <;> simp [L, hs]
  refine ⟨A, x₀, Z, ?_, ?_, linearLevyOUSol_at_initial continuous_const Z x₀ 0, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [x₀] at h0
  · refine isLinearLevyOUSol_linearLevyOUSol continuous_const (fun a b ↦ ?_) x₀ 0
    have hZeq : Z = fun s ↦ (L s - L 0) • (![1, 0] : Fin 2 → ℝ) := by
      ext s i
      simp only [Z, itoLevyC1Integral_def, deriv_const, smul_zero, intervalIntegral.integral_zero,
        sub_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul]
    have hL_sub : IntervalIntegrable (fun s ↦ L s - L 0) volume a b :=
      (hL_int a b).sub intervalIntegrable_const
    rw [hZeq]
    exact ⟨hL_sub.1.smul_const _, hL_sub.2.smul_const _⟩
  · have hZ_eq : Z = fun s ↦ itoLevyC1Integral (fun _ ↦ (1 : ℝ) • (![1, 0] : Fin 2 → ℝ)) L 0 s := by
      simp [Z]
    rw [hZ_eq, linearLevyOUSol_const_of_itoLevyC1Integral A (contDiffOn_const (c := (1 : ℝ)))
      ![1, 0] (hL_int 0 2) x₀]
    simp only [sub_zero, one_smul]
    congr 1
    have hjump := itoLevyC1Integral_indicator_Ici (E := Fin 2 → ℝ)
      (F := fun s ↦ NormedSpace.exp (((2 : ℝ) - s) • A) *ᵥ ![1, 0])
      (t₀ := 0) (τ := 1) (t := 2) (c := 1) (by norm_num) (by norm_num)
      (contDiffOn_mulVec (contDiff_matrix_exp_sub_smul A 2).contDiffOn contDiffOn_const)
    simpa [L, one_smul, show (2 : ℝ) - 1 = 1 by norm_num] using hjump

end LinearLevyOU

end ProbabilityTheory

end
