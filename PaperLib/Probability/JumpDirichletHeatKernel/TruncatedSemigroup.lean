module

public import PaperLib.Probability.JumpDirichletHeatKernel.TruncatedNash
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Dissipative.Perturbation
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic

/-!
# Tail Jump Operator and Truncated Contraction Semigroup

Constructs the bounded symmetric tail jump operator $B_\rho$ on $L^2(\mathbb{R}^d)$, identifies
$A^{(\rho)} = (-B_\rho) +_{\mathrm{v}} A$ as a densely defined m-dissipative operator via
Lumer–Phillips (`yosidaLimitSemigroup`), and lifts symmetry, positivity preservation,
sub-Markovianity, and $L^1$-contractivity from the resolvent to the truncated contraction
semigroup $P_t^{(\rho)}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Nat

namespace ProbabilityTheory

/-! ### 2. Tail Jump Operator $B_\rho$ and Truncated Contraction Semigroup $P_t^{(\rho)}$ -/

section TruncatedSemigroupConstruction

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Tail jump rate $\lambda_\rho(x) = \int_{\|x - y\| > \rho} J(x, y)\,dy$. -/
noncomputable def tailRate (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, tailJumpKernel β α ψ κ ρ x y

lemma tailRate_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tailRate β α ψ κ ρ x = ∫ y, tailJumpKernel β α ψ κ ρ x y := rfl

lemma tailRate_nonneg (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ tailRate β α ψ κ ρ x :=
  integral_nonneg fun y ↦ tailJumpKernel_nonneg hψ hκ ρ x y

lemma measurable_tailRate (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    (ρ : ℝ) : Measurable (tailRate β α ψ κ ρ) :=
  (measurable_tailJumpKernel hψ hκ ρ).stronglyMeasurable.integral_prod_right.measurable

/-- Uniform upper bound on the tail jump rate $\lambda_\rho(x)$ for $\rho > 0$. -/
lemma exists_tailRate_bound (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Λ : ℝ≥0, ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun y ↦ tailJumpKernel β α ψ κ ρ x y) volume ∧
      tailRate β α ψ κ ρ x ≤ Λ := by
  obtain ⟨L₃, L₄, ρ_κ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C, hC_nn, hC_bound⟩ := radialProfile_compl_ball_bound hadm
  set M : ℝ := L₃ * (C * ρ ^ (-α))
  have hM_nn : 0 ≤ M := mul_nonneg hκ.L₃_pos.le (mul_nonneg hC_nn (by positivity))
  refine ⟨M.toNNReal, fun x ↦ ?_⟩
  have hrad_int := (hC_bound hρ).1
  have hrad_le := (hC_bound hρ).2
  have hshift_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      L₃ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
        (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) (y - x)) volume := by
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) volume volume :=
      measurePreserving_sub_right volume x
    have h1 : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
          (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) h) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr hrad_int
    exact (hmp.integrable_comp_emb (measurableEmbedding_subRight x) |>.mpr h1).const_mul L₃
  have hpt_le : ∀ y : EuclideanSpace ℝ (Fin d),
      tailJumpKernel β α ψ κ ρ x y ≤
        L₃ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
          (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) (y - x) := fun y ↦ by
    rw [tailJumpKernel_def]
    by_cases hgt : ρ < ‖x - y‖
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      have hmem : y - x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ := by
        simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev, hgt.le]
      rw [Set.indicator_of_mem hmem, stableLikeJumpKernel_apply, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hκ.le_upper x y)
        (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
      refine mul_nonneg hκ.L₃_pos.le (Set.indicator_nonneg (fun _ _ ↦ ?_) _)
      exact stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _
  have hint_x : Integrable (fun y ↦ tailJumpKernel β α ψ κ ρ x y) volume := by
    have hmeas_y : Measurable (fun y ↦ tailJumpKernel β α ψ κ ρ x y) := by
      have hcomp := (measurable_tailJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ).comp (measurable_prodMk_left (x := x))
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hcomp
    refine hshift_int.mono' hmeas_y.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg
      (tailJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ x y)]
    exact hpt_le y
  refine ⟨hint_x, ?_⟩
  rw [Real.coe_toNNReal M hM_nn]
  calc tailRate β α ψ κ ρ x
      ≤ ∫ y, L₃ * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
          (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) (y - x) :=
        integral_mono hint_x hshift_int hpt_le
    _ = L₃ * ∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ.indicator
          (fun h ↦ stableLikeRadialProfile β d α ψ ‖h‖) (y - x) := integral_const_mul _ _
    _ = L₃ * ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ)ᶜ,
          stableLikeRadialProfile β d α ψ ‖h‖ := by
        rw [integral_sub_right_eq_self, integral_indicator
          Metric.isOpen_ball.measurableSet.compl]
    _ ≤ M := mul_le_mul_of_nonneg_left hrad_le hκ.L₃_pos.le

/-- Bounded linear operator $K_\rho : L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ given by
$(K_\rho f)(x) = \int_{\|x - y\| > \rho} J(x, y) f(y)\,dy$. -/
noncomputable def tailKernelCLM (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  let K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → (ℝ →L[ℝ] ℝ) :=
    fun x y ↦ tailJumpKernel β α ψ κ ρ x y • ContinuousLinearMap.id ℝ ℝ
  let Λ := (exists_tailRate_bound hadm hρ).choose
  have hΛ := (exists_tailRate_bound hadm hρ).choose_spec
  have hen : ∀ x y, ‖K x y‖ₑ = ENNReal.ofReal (tailJumpKernel β α ψ κ ρ x y) := fun x y ↦ by
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ₑ = 1 := by
      rw [← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one]
    rw [eNorm_smul, hid, mul_one,
      Real.eNorm_eq_ofReal (tailJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ x y)]
  have hmeas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict Set.univ).prod (volume.restrict Set.univ)) :=
    ((continuous_id.smul continuous_const).measurable.comp
      (measurable_tailJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ)).aestronglyMeasurable
  have hrow : ∀ x, ∫⁻ y, ‖K x y‖ₑ ∂(volume.restrict Set.univ) ≤ Λ := by
    intro x
    rw [Measure.restrict_univ]
    simp_rw [hen]
    rw [← ofReal_integral_eq_lintegral_ofReal (hΛ x).1
      (ae_of_all _ fun y ↦
        tailJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ x y)]
    exact (ENNReal.ofReal_le_ofReal (hΛ x).2).trans_eq ENNReal.ofReal_coe_nnreal
  have hcol : ∀ y, ∫⁻ x, ‖K x y‖ₑ ∂(volume.restrict Set.univ) ≤ Λ := by
    intro y
    have hsymm : (fun x ↦ ‖K x y‖ₑ) = fun x ↦ ‖K y x‖ₑ := by
      ext x
      rw [hen, hen, tailJumpKernel_symm hadm.hasEllipticHolderJumpCoeff]
    rw [hsymm]; exact hrow y
  TauCeti.integralOperatorLp K 2 hmeas (ae_of_all _ hrow) (ae_of_all _ hcol)

lemma coeFn_tailKernelCLM (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    (tailKernelCLM hadm hρ f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y, tailJumpKernel β α ψ κ ρ x y * f y := by
  have h1 : (tailKernelCLM hadm hρ f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Set.univ]
      fun x ↦ ∫ y, (tailJumpKernel β α ψ κ ρ x y • ContinuousLinearMap.id ℝ ℝ) (f y)
        ∂(volume.restrict Set.univ) :=
    TauCeti.coeFn_integralOperatorLp f
  simpa only [Measure.restrict_univ, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] using h1

private lemma integrable_prod_tailKernel_sq_fst (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : MemLp v 2 volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * (v q.1) ^ 2) (volume.prod volume) := by
  have hΛ := (exists_tailRate_bound hadm hρ).choose_spec
  have hv_sq : Integrable (fun x ↦ (v x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hmeas_q : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tailJumpKernel β α ψ κ ρ q.1 q.2 * (v q.1) ^ 2) (volume.prod volume) :=
    (measurable_tailJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff ρ).aestronglyMeasurable.mul
      ((hv.aestronglyMeasurable.pow 2).comp_fst)
  rw [integrable_prod_iff hmeas_q]
  refine ⟨ae_of_all _ fun x ↦ (hΛ x).1.mul_const ((v x) ^ 2), ?_⟩
  have hnorm_eq : (fun x ↦ ∫ y, ‖tailJumpKernel β α ψ κ ρ x y * (v x) ^ 2‖) =
      fun x ↦ tailRate β α ψ κ ρ x * (v x) ^ 2 := by
    ext x
    have hpt : (fun y ↦ ‖tailJumpKernel β α ψ κ ρ x y * (v x) ^ 2‖) =
        fun y ↦ tailJumpKernel β α ψ κ ρ x y * (v x) ^ 2 := by
      ext y
      exact Real.norm_of_nonneg (mul_nonneg (tailJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ x y) (sq_nonneg _))
    rw [hpt, integral_mul_const, tailRate]
  rw [hnorm_eq]
  refine (hv_sq.const_mul ((exists_tailRate_bound hadm hρ).choose : ℝ)).mono'
    ((measurable_tailRate hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff ρ).aestronglyMeasurable.mul
      (hv.aestronglyMeasurable.pow 2))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (tailRate_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff ρ x) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hΛ x).2 (sq_nonneg _)

lemma integrable_prod_tailKernel_mul (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * u q.2 * v q.1) (volume.prod volume) := by
  have hv1 := integrable_prod_tailKernel_sq_fst hadm hρ hv
  have hu2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * (u q.2) ^ 2) (volume.prod volume) := by
    have hsw := (Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := volume)).integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding |>.mpr
      (integrable_prod_tailKernel_sq_fst hadm hρ hu)
    refine hsw.congr (ae_of_all _ fun q ↦ ?_)
    change tailJumpKernel β α ψ κ ρ q.2 q.1 * (u q.2) ^ 2 = _
    rw [tailJumpKernel_symm hadm.hasEllipticHolderJumpCoeff ρ q.2 q.1]
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * (tailJumpKernel β α ψ κ ρ q.1 q.2 * (u q.2) ^ 2 +
        tailJumpKernel β α ψ κ ρ q.1 q.2 * (v q.1) ^ 2)) (volume.prod volume) :=
    (hu2.add hv1).const_mul (1 / 2)
  have hmeas_q : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tailJumpKernel β α ψ κ ρ q.1 q.2 * u q.2 * v q.1) (volume.prod volume) :=
    ((measurable_tailJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff ρ).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.comp_snd).mul hv.aestronglyMeasurable.comp_fst
  refine hdom.mono' hmeas_q (ae_of_all _ fun q ↦ ?_)
  have hJ : 0 ≤ tailJumpKernel β α ψ κ ρ q.1 q.2 :=
    tailJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ q.1 q.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hJ]
  have ham : |u q.2| * |v q.1| ≤ (1 / 2 : ℝ) * ((u q.2) ^ 2 + (v q.1) ^ 2) := by
    nlinarith [sq_nonneg (|u q.2| - |v q.1|), sq_abs (u q.2), sq_abs (v q.1)]
  calc tailJumpKernel β α ψ κ ρ q.1 q.2 * |u q.2| * |v q.1|
      = tailJumpKernel β α ψ κ ρ q.1 q.2 * (|u q.2| * |v q.1|) := by ring
    _ ≤ tailJumpKernel β α ψ κ ρ q.1 q.2 * ((1 / 2 : ℝ) * ((u q.2) ^ 2 + (v q.1) ^ 2)) :=
        mul_le_mul_of_nonneg_left ham hJ
    _ = (1 / 2 : ℝ) * (tailJumpKernel β α ψ κ ρ q.1 q.2 * (u q.2) ^ 2 +
          tailJumpKernel β α ψ κ ρ q.1 q.2 * (v q.1) ^ 2) := by ring

/-- Bounded multiplication operator $M_w : L^2(\mathbb{R}^d) \to L^2(\mathbb{R}^d)$ for a bounded
measurable weight $w : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def mulWeightCLM {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ x, |w x| ≤ M) :
    Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  have hmem : ∀ f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      MemLp (fun x ↦ w x * f x) 2 (volume.restrict Set.univ) := fun f ↦
    ((Lp.memLp f).const_mul M).of_le
      (hw_meas.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hw_bdd x) (abs_nonneg _))
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (fun x ↦ w x * f x)
      map_add' := fun f g ↦ by
        ext1
        filter_upwards [(hmem (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f ↦ by
        ext1
        filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem f).toLp _),
          (hmem f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    M fun f ↦ by
      have hf := hmem f
      change ‖hf.toLp (fun x ↦ w x * f x)‖ ≤ M * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm (hf.toLp (fun x ↦ w x * f x)) 2 (volume.restrict Set.univ) =
          eLpNorm (fun x ↦ w x * f x) 2 (volume.restrict Set.univ) :=
        eLpNorm_congr_ae hf.coeFn_toLp
      rw [h1]
      have h2 : eLpNorm (fun x ↦ w x * f x) 2 (volume.restrict Set.univ) ≤
          ENNReal.ofReal M * eLpNorm f 2 (volume.restrict Set.univ) := by
        calc eLpNorm (fun x ↦ w x * f x) 2 (volume.restrict Set.univ)
            ≤ eLpNorm (fun x ↦ M * f x) 2 (volume.restrict Set.univ) :=
              eLpNorm_mono_ae hf.aestronglyMeasurable (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
                exact mul_le_mul_of_nonneg_right (hw_bdd x) (abs_nonneg _))
          _ = ‖M‖ₑ * eLpNorm f 2 (volume.restrict Set.univ) := eLpNorm_const_smul M f _ _
          _ = ENNReal.ofReal M * eLpNorm f 2 (volume.restrict Set.univ) := by
              rw [Real.eNorm_eq_ofReal hM]
      have hfin : eLpNorm f 2 (volume.restrict Set.univ) ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
      calc (eLpNorm (fun x ↦ w x * f x) 2 (volume.restrict Set.univ)).toReal
          ≤ (ENNReal.ofReal M * eLpNorm f 2 (volume.restrict Set.univ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h2
        _ = M * (eLpNorm f 2 (volume.restrict Set.univ)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

lemma coeFn_mulWeightCLM {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ x, |w x| ≤ M)
    (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    (mulWeightCLM hw_meas hM hw_bdd f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ w x * f x := by
  have hf : MemLp (fun x ↦ w x * f x) 2 (volume.restrict Set.univ) :=
    ((Lp.memLp f).const_mul M).of_le
      (hw_meas.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hw_bdd x) (abs_nonneg _))
  simpa [mulWeightCLM, Measure.restrict_univ] using hf.coeFn_toLp

/-- Tail jump difference operator $B_\rho = K_\rho - M_{\lambda_\rho}$ on $L^2(\mathbb{R}^d)$,
satisfying $(B_\rho f)(x) = \int_{\|x - y\| > \rho} (f(y) - f(x))\,J(x, y)\,dy$. -/
noncomputable def tailJumpOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ) :
    Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  tailKernelCLM hadm hρ -
    mulWeightCLM (measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ)
      (NNReal.coe_nonneg (exists_tailRate_bound hadm hρ).choose)
      (fun x ↦ by
        rw [abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff ρ x)]
        exact ((exists_tailRate_bound hadm hρ).choose_spec x).2)

lemma coeFn_tailJumpOp (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    (tailJumpOp hadm hρ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ (∫ y, tailJumpKernel β α ψ κ ρ x y * (u : EuclideanSpace ℝ (Fin d) → ℝ) y) -
        tailRate β α ψ κ ρ x * (u : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  set M_op := mulWeightCLM
    (measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ)
    (NNReal.coe_nonneg (exists_tailRate_bound hadm hρ).choose)
    (fun x ↦ by
      rw [abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ x)]
      exact ((exists_tailRate_bound hadm hρ).choose_spec x).2)
  have hK := coeFn_tailKernelCLM hadm hρ u
  have hM := coeFn_mulWeightCLM
    (measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ)
    (NNReal.coe_nonneg (exists_tailRate_bound hadm hρ).choose)
    (fun x ↦ by
      rw [abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ x)]
      exact ((exists_tailRate_bound hadm hρ).choose_spec x).2) u
  have hsub : ((tailKernelCLM hadm hρ u - M_op u :
        Lp ℝ 2 (volume.restrict Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (tailKernelCLM hadm hρ u : EuclideanSpace ℝ (Fin d) → ℝ) -
        (M_op u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa only [Measure.restrict_univ] using Lp.coeFn_sub (tailKernelCLM hadm hρ u) (M_op u)
  filter_upwards [hsub, hK, hM] with x hxsub hxK hxM
  change ((tailKernelCLM hadm hρ u - M_op u : Lp ℝ 2 (volume.restrict Set.univ)) :
      EuclideanSpace ℝ (Fin d) → ℝ) x = _
  rw [hxsub, Pi.sub_apply, hxK]
  exact congrArg ((∫ y, tailJumpKernel β α ψ κ ρ x y * (u : EuclideanSpace ℝ (Fin d) → ℝ) y) - ·)
    hxM

private lemma integrable_inner_L2
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ ⟪(u : EuclideanSpace ℝ (Fin d) → ℝ) x,
      (v : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) volume := by
  have h0 : Integrable ((u : EuclideanSpace ℝ (Fin d) → ℝ) * (v : EuclideanSpace ℝ (Fin d) → ℝ))
      volume := by
    simpa only [Measure.restrict_univ] using (Lp.memLp u).integrable_mul (Lp.memLp v)
  exact h0.congr (ae_of_all _ fun x ↦ by
    simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm])

/-- Exact bilinear identity `⟪tailJumpOp u, v⟫ = -(1 / 2) * tailJumpForm ρ u v`. -/
theorem inner_tailJumpOp_eq_neg_half_tailJumpForm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u₀) (hv_meas : Measurable v₀)
    (hu_ae : u₀ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_ae : v₀ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ⟪tailJumpOp hadm hρ u, v⟫_ℝ = -(1 / 2 : ℝ) * tailJumpForm β α ψ κ ρ u₀ v₀ := by
  have hu2 : MemLp u₀ 2 volume :=
    ((by simpa [Measure.restrict_univ] using Lp.memLp u : MemLp _ 2 volume).ae_eq hu_ae.symm)
  have hv2 : MemLp v₀ 2 volume :=
    ((by simpa [Measure.restrict_univ] using Lp.memLp v : MemLp _ 2 volume).ae_eq hv_ae.symm)
  have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1) (volume.prod volume) :=
    integrable_prod_tailKernel_mul hadm hρ hu2 hv2
  have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1) (volume.prod volume) := by
    have hΛ := (exists_tailRate_bound hadm hρ).choose_spec
    have huv : Integrable (fun x ↦ |u₀ x * v₀ x|) volume := (hu2.integrable_mul hv2).abs
    have hmeas_q : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1) (volume.prod volume) :=
      (((measurable_tailJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff ρ).mul
        (hu_meas.comp measurable_fst)).mul (hv_meas.comp measurable_fst)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas_q]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · have := ((hΛ x).1.mul_const (u₀ x * v₀ x))
      exact this.congr (ae_of_all _ fun y ↦ by dsimp only; ring)
    · have hnorm_eq : (fun x ↦ ∫ y, ‖tailJumpKernel β α ψ κ ρ x y * u₀ x * v₀ x‖) =
          fun x ↦ tailRate β α ψ κ ρ x * |u₀ x * v₀ x| := by
        ext x
        have : (fun y ↦ ‖tailJumpKernel β α ψ κ ρ x y * u₀ x * v₀ x‖) =
            fun y ↦ tailJumpKernel β α ψ κ ρ x y * |u₀ x * v₀ x| := by
          ext y
          rw [Real.norm_eq_abs, mul_assoc, abs_mul,
            abs_of_nonneg (tailJumpKernel_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff ρ x y)]
        rw [this, integral_mul_const, tailRate]
      rw [hnorm_eq]
      refine (huv.const_mul ((exists_tailRate_bound hadm hρ).choose : ℝ)).mono'
        ((measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ).mul
          (continuous_abs.measurable.comp (hu_meas.mul hv_meas))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (tailRate_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff ρ x) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hΛ x).2 (abs_nonneg _)
  have h1_swap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.2) (volume.prod volume) := by
    have hsw := integrable_prod_tailKernel_mul hadm hρ hv2 hu2
    refine hsw.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only; ring
  have h2_swap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.2) (volume.prod volume) := by
    have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := volume)).integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding |>.mpr h2
    refine hsw.congr (ae_of_all _ fun q ↦ ?_)
    change tailJumpKernel β α ψ κ ρ q.2 q.1 * u₀ q.2 * v₀ q.2 = _
    rw [tailJumpKernel_symm hadm.hasEllipticHolderJumpCoeff ρ q.2 q.1]
  have hK_inner : ⟪tailKernelCLM hadm hρ u, v⟫_ℝ =
      ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1 ∂(volume.prod volume) := by
    rw [L2.inner_def, setIntegral_univ, integral_prod _ h1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_tailKernelCLM hadm hρ u, hv_ae] with x hx hxv
    rw [hx, ← hxv, RCLike.inner_apply, conj_trivial, mul_comm, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with y hy
    rw [hy]
  have hM_inner : ⟪mulWeightCLM
      (measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ)
      (NNReal.coe_nonneg (exists_tailRate_bound hadm hρ).choose)
      (fun x ↦ by
        rw [abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff ρ x)]
        exact ((exists_tailRate_bound hadm hρ).choose_spec x).2) u, v⟫_ℝ =
      ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1 ∂(volume.prod volume) := by
    rw [L2.inner_def, setIntegral_univ, integral_prod _ h2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulWeightCLM
      (measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ)
      (NNReal.coe_nonneg (exists_tailRate_bound hadm hρ).choose)
      (fun x ↦ by
        rw [abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff ρ x)]
        exact ((exists_tailRate_bound hadm hρ).choose_spec x).2) u, hu_ae, hv_ae]
      with x hx hxu hxv
    rw [hx, ← hxu, ← hxv, RCLike.inner_apply, conj_trivial, tailRate,
      mul_comm (v₀ x), mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
  have hswap1 : ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.2 ∂(volume.prod volume) =
      ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1 ∂(volume.prod volume) := by
    have hsw := (Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := volume)).integral_comp'
      (f := MeasurableEquiv.prodComm)
      (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1)
    rw [← hsw]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    change _ = tailJumpKernel β α ψ κ ρ q.2 q.1 * u₀ q.1 * v₀ q.2
    rw [tailJumpKernel_symm hadm.hasEllipticHolderJumpCoeff ρ q.2 q.1]
  have hswap2 : ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.2 ∂(volume.prod volume) =
      ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1 ∂(volume.prod volume) := by
    have hsw := (Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := volume)).integral_comp'
      (f := MeasurableEquiv.prodComm)
      (g := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1)
    rw [← hsw]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    change _ = tailJumpKernel β α ψ κ ρ q.2 q.1 * u₀ q.2 * v₀ q.2
    rw [tailJumpKernel_symm hadm.hasEllipticHolderJumpCoeff ρ q.2 q.1]
  have htl_eq : tailJumpForm β α ψ κ ρ u₀ v₀ =
      2 * (∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1 ∂(volume.prod volume) -
           ∫ q, tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1 ∂(volume.prod volume)) := by
    have hexpand : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u₀ q.1 - u₀ q.2) * (v₀ q.1 - v₀ q.2) * tailJumpKernel β α ψ κ ρ q.1 q.2) =
        fun q ↦ (tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1 -
          tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.2) -
          (tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1 -
          tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.2) := by
      ext q; ring
    have h21 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.1 -
          tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.1 * v₀ q.2) (volume.prod volume) :=
      h2.sub h1_swap
    have h12 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.1 -
          tailJumpKernel β α ψ κ ρ q.1 q.2 * u₀ q.2 * v₀ q.2) (volume.prod volume) :=
      h1.sub h2_swap
    rw [tailJumpForm_def, hexpand, integral_sub h21 h12,
      integral_sub h2 h1_swap, integral_sub h1 h2_swap, hswap1, hswap2]
    ring
  change ⟪tailKernelCLM hadm hρ u -
    mulWeightCLM (measurable_tailRate hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff ρ)
      (NNReal.coe_nonneg (exists_tailRate_bound hadm hρ).choose)
      (fun x ↦ by
        rw [abs_of_nonneg (tailRate_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff ρ x)]
        exact ((exists_tailRate_bound hadm hρ).choose_spec x).2) u, v⟫_ℝ = _
  rw [inner_sub_left, hK_inner, hM_inner, htl_eq]
  ring

lemma inner_tailJumpOp_comm (hadm : IsAdmissibleJumpKernel β α ψ κ) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪tailJumpOp hadm hρ u, v⟫_ℝ = ⟪u, tailJumpOp hadm hρ v⟫_ℝ := by
  have hu := (Lp.memLp u).aestronglyMeasurable
  have hv := (Lp.memLp v).aestronglyMeasurable
  have hu_ae : hu.mk _ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa [Measure.restrict_univ] using hu.ae_eq_mk.symm
  have hv_ae : hv.mk _ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa [Measure.restrict_univ] using hv.ae_eq_mk.symm
  rw [inner_tailJumpOp_eq_neg_half_tailJumpForm hadm hρ u v hu.measurable_mk hv.measurable_mk
      hu_ae hv_ae,
    real_inner_comm,
    inner_tailJumpOp_eq_neg_half_tailJumpForm hadm hρ v u hv.measurable_mk hu.measurable_mk
      hv_ae hu_ae]
  congr 1
  rw [tailJumpForm_def, tailJumpForm_def]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring

/-- Truncated generator $A^{(\rho)} = (-B_\rho) +_{\mathrm{v}} A$ on $L^2(\mathbb{R}^d)$,
with the same domain as the whole-space semigroup generator $A$. -/
noncomputable def truncatedGenerator (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (-tailJumpOp hsys.admissible hρ).toLinearMap +ᵥ
    (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator

lemma truncatedGenerator_def (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    truncatedGenerator hsys hρ =
      (-tailJumpOp hsys.admissible hρ).toLinearMap +ᵥ
        (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator := rfl

@[simp] lemma truncatedGenerator_domain (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (truncatedGenerator hsys hρ).domain =
      (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator.domain :=
  LinearPMap.vadd_domain _ _

lemma truncatedGenerator_apply (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) (u : (truncatedGenerator hsys hρ).domain) :
    truncatedGenerator hsys hρ u =
      -(tailJumpOp hsys.admissible hρ u.1) +
        (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator
          ⟨u.1, by simpa only [truncatedGenerator_domain] using u.2⟩ := by
  exact LinearPMap.vadd_apply (-tailJumpOp hsys.admissible hρ).toLinearMap
    (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator u

/-- Exact bilinear identity `⟪A^{(ρ)} u, v⟫ = -(1 / 2) * truncatedJumpForm ρ u v` for
`u ∈ D(A^{(ρ)})` and `v ∈ ℱ(ℝ^d)`. -/
theorem inner_truncatedGenerator_eq_neg_half_truncatedJumpForm
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) {ρ : ℝ} (hρ : 0 < ρ)
    (u : (truncatedGenerator hsys hρ).domain)
    {v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hv : v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ))
    {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable u₀) (hv_meas : Measurable v₀)
    (hu_ae : u₀ =ᵐ[volume] ((u : Lp ℝ 2 (volume.restrict Set.univ)) :
      EuclideanSpace ℝ (Fin d) → ℝ))
    (hv_ae : v₀ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ⟪truncatedGenerator hsys hρ u, v⟫_ℝ = -(1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ v₀ := by
  let S := killedSemigroup hsys isOpen_univ
  have hsymm := killedSemigroup_inner_comm hsys isOpen_univ
  have hu_mem : (u : Lp ℝ 2 (volume.restrict Set.univ)) ∈
      S.toStronglyContinuousSemigroup.generator.domain := by
    simpa only [truncatedGenerator_domain] using u.2
  have hu_dom : (u : Lp ℝ 2 (volume.restrict Set.univ)) ∈ semigroupFormDom S :=
    (mem_semigroupFormDom_of_mem_generator hsymm ⟨u.1, hu_mem⟩).1
  have hu₀_dom := (semigroupFormDom_ambient_iff hsys hu_meas hu_ae).mp hu_dom
  have hv₀_dom := (semigroupFormDom_ambient_iff hsys hv_meas hv_ae).mp hv
  have hgen_full : ⟪S.toStronglyContinuousSemigroup.generator ⟨u.1, hu_mem⟩, v⟫_ℝ =
      -(1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u₀ v₀ := by
    have h1 := semigroupFormBilin_eq_neg_inner_generator hsymm ⟨u.1, hu_mem⟩ hv
    have h2 := semigroupFormBilin_ambient_eq hsys hu_dom hv hu_meas hv_meas hu_ae hv_ae
    linarith
  have htail := inner_tailJumpOp_eq_neg_half_tailJumpForm hsys.admissible hρ u.1 v
    hu_meas hv_meas hu_ae hv_ae
  have hsplit := truncatedJumpForm_add_tailJumpForm hsys.admissible.hasTemperingProfile
    hsys.admissible.hasEllipticHolderJumpCoeff ρ hu₀_dom hv₀_dom
  rw [truncatedGenerator_apply, inner_add_left, inner_neg_left, hgen_full, htail]
  linarith

/-- Maximal dissipativity of the truncated generator $A^{(\rho)}$ on $L^2(\mathbb{R}^d)$. -/
theorem isMDissipative_truncatedGenerator (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.Semigroups.IsMDissipative (truncatedGenerator hsys hρ) := by
  let S := killedSemigroup hsys isOpen_univ
  let A := S.toStronglyContinuousSemigroup.generator
  let B := -tailJumpOp hsys.admissible hρ
  have hdis : TauCeti.Semigroups.IsDissipative (truncatedGenerator hsys hρ) := by
    rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
    intro u
    have hu_mem : u.1 ∈ A.domain := by
      simpa only [truncatedGenerator_domain] using u.2
    have hu_dom : u.1 ∈ semigroupFormDom S :=
      (mem_semigroupFormDom_of_mem_generator (killedSemigroup_inner_comm hsys isOpen_univ)
        ⟨u.1, hu_mem⟩).1
    have hm := (Lp.memLp u.1).aestronglyMeasurable
    have hae : hm.mk _ =ᵐ[volume] (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hm.ae_eq_mk.symm
    rw [inner_truncatedGenerator_eq_neg_half_truncatedJumpForm hsys hρ u hu_dom
      hm.measurable_mk hm.measurable_mk hae hae]
    have hnn := truncatedJumpForm_self_nonneg hsys.admissible.hasTemperingProfile
      hsys.admissible.hasEllipticHolderJumpCoeff ρ (hm.mk _)
    linarith
  have hA_mdis : TauCeti.Semigroups.IsMDissipative A :=
    TauCeti.Semigroups.ContractionSemigroup.isMDissipative_generator S
  set μ : ℝ := 2 * ‖B‖ + 1
  have hμ_pos : 0 < μ := by positivity
  have hres : μ ∈ LinearPMap.resolventSet A := hA_mdis.mem_resolventSet hμ_pos
  have hbound : ‖LinearPMap.resolvent A μ‖ ≤ μ⁻¹ := hA_mdis.norm_resolvent_le hμ_pos
  have hsmall : ‖B‖ * μ⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ hμ_pos, one_mul]; dsimp only [μ]; linarith [norm_nonneg B]
  have hbij := LinearPMap.smul_sub_bijective (B.mem_resolventSet_vadd hres hbound hsmall)
  rw [truncatedGenerator_def]
  exact hdis.isMDissipative hμ_pos hbij.surjective

/-- Density of the domain of `truncatedGenerator`. -/
lemma dense_truncatedGenerator_domain (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Dense ((truncatedGenerator hsys hρ).domain : Set
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) := by
  rw [truncatedGenerator_domain,
    (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.generator_domain]
  exact (killedSemigroup hsys isOpen_univ).toStronglyContinuousSemigroup.dense_domain

/-- Strongly continuous contraction semigroup $P_t^{(\rho)}$ on $L^2(\mathbb{R}^d)$ generated by
the truncated jump operator $A^{(\rho)}$. -/
noncomputable def truncatedSemigroup (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.Semigroups.ContractionSemigroup
      (Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :=
  (isMDissipative_truncatedGenerator hsys hρ).yosidaLimitSemigroup
    (dense_truncatedGenerator_domain hsys hρ)

@[simp] lemma truncatedSemigroup_generator (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.generator =
      truncatedGenerator hsys hρ :=
  (isMDissipative_truncatedGenerator hsys hρ).yosidaLimitSemigroup_generator
    (dense_truncatedGenerator_domain hsys hρ)

/-- Helper: negative-part contraction `(u - c)_+ ∈ ℱ(ℝ^d)` for `u ∈ ℱ(ℝ^d)` and `c ≥ 0`. -/
private lemma mem_dirichletDomain_posPart_sub_const {c : ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ) :
    (fun x ↦ max (u x - c) 0) ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (u x - c) 0
  have hg_meas : Measurable g := (hu.1.sub measurable_const).max measurable_const
  have hg_lip : ∀ x y, |g x - g y| ≤ |u x - u y| := fun x y ↦ by
    dsimp only [g]
    have h1 := abs_max_sub_max_le_abs (u x - c) (u y - c) 0
    simpa only [sub_sub_sub_cancel_right] using h1
  refine ⟨hg_meas, ?_⟩
  refine hu.2.mono' ((((hg_meas.comp measurable_fst).sub
    (hg_meas.comp measurable_snd)).pow_const 2).mul
    (measurable_uncurry_stableLikeJumpKernel hψ hκ)).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
    (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2))]
  refine mul_le_mul_of_nonneg_right ?_ (stableLikeJumpKernel_nonneg hψ hκ q.1 q.2)
  rw [← sq_abs (g q.1 - g q.2), ← sq_abs (u q.1 - u q.2)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hg_lip q.1 q.2) 2

/-- Resolvent symmetry, positivity preservation, and sub-Markovianity for `A^{(ρ)}`. -/
private lemma resolvent_truncatedGenerator_props (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {lam : ℝ} (hlam : 0 < lam) :
    let R := LinearPMap.resolvent (truncatedGenerator hsys hρ) lam
    (∀ f g : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      ⟪R f, g⟫_ℝ = ⟪f, R g⟫_ℝ) ∧
    (∀ f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin d) → ℝ) →
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (R f : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
    (∀ (c : ℝ), 0 ≤ c →
      ∀ f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ᵐ x ∂volume, (f : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) →
      ∀ᵐ x ∂volume, ((lam • R f : Lp ℝ 2 (volume.restrict Set.univ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) := by
  intro R
  have hmdis := isMDissipative_truncatedGenerator hsys hρ
  have hres_mem : lam ∈ LinearPMap.resolventSet (truncatedGenerator hsys hρ) :=
    hmdis.mem_resolventSet hlam
  have hsymm := killedSemigroup_inner_comm hsys isOpen_univ
  -- Helper: variational equation for `u = R f`.
  have hvar : ∀ (f v : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
      v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) →
      ∀ {u₀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable u₀ → Measurable v₀ →
        u₀ =ᵐ[volume] (R f : EuclideanSpace ℝ (Fin d) → ℝ) →
        v₀ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ) →
        lam * ⟪R f, v⟫_ℝ + (1 / 2 : ℝ) * truncatedJumpForm β α ψ κ ρ u₀ v₀ = ⟪f, v⟫_ℝ := by
    intro f v hv u₀ v₀ hu_meas hv_meas hu_ae hv_ae
    have hmem : R f ∈ (truncatedGenerator hsys hρ).domain :=
      LinearPMap.resolvent_mem_domain hres_mem f
    have heq := LinearPMap.smul_sub_apply_resolvent hres_mem f
    have hgen := inner_truncatedGenerator_eq_neg_half_truncatedJumpForm hsys hρ ⟨R f, hmem⟩
      hv hu_meas hv_meas hu_ae hv_ae
    have hinner : ⟪lam • R f - truncatedGenerator hsys hρ ⟨R f, hmem⟩, v⟫_ℝ = ⟪f, v⟫_ℝ := by
      rw [heq]
    rw [inner_sub_left, real_inner_smul_left, hgen] at hinner
    linarith
  have hdom_of_mem : ∀ u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))),
      u ∈ (truncatedGenerator hsys hρ).domain →
      u ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) := fun u hu ↦
    (mem_semigroupFormDom_of_mem_generator hsymm
      ⟨u, by simpa only [truncatedGenerator_domain] using hu⟩).1
  refine ⟨?_, ?_, ?_⟩
  · -- Symmetry of `R`.
    intro f g
    have hmf := (Lp.memLp (R f)).aestronglyMeasurable
    have hmg := (Lp.memLp (R g)).aestronglyMeasurable
    have hfae : hmf.mk _ =ᵐ[volume] (R f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hmf.ae_eq_mk.symm
    have hgae : hmg.mk _ =ᵐ[volume] (R g : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hmg.ae_eq_mk.symm
    have hf_dom := hdom_of_mem (R f) (LinearPMap.resolvent_mem_domain hres_mem f)
    have hg_dom := hdom_of_mem (R g) (LinearPMap.resolvent_mem_domain hres_mem g)
    have h1 := hvar f (R g) hg_dom hmf.measurable_mk hmg.measurable_mk hfae hgae
    have h2 := hvar g (R f) hf_dom hmg.measurable_mk hmf.measurable_mk hgae hfae
    have hsym_form : truncatedJumpForm β α ψ κ ρ (hmf.mk _) (hmg.mk _) =
        truncatedJumpForm β α ψ κ ρ (hmg.mk _) (hmf.mk _) := by
      rw [truncatedJumpForm_def, truncatedJumpForm_def]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); ring
    rw [real_inner_comm g (R f)]
    rw [real_inner_comm (R f) (R g), ← hsym_form] at h2
    linarith
  · -- Positivity preservation of `R`.
    intro f hf_nn
    have hu_dom := hdom_of_mem (R f) (LinearPMap.resolvent_mem_domain hres_mem f)
    have hm := (Lp.memLp (R f)).aestronglyMeasurable
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := hm.mk _
    have hu_ae : u₀ =ᵐ[volume] (R f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hm.ae_eq_mk.symm
    have hu₀_dom := (semigroupFormDom_ambient_iff hsys hm.measurable_mk hu_ae).mp hu_dom
    let v₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-u₀ x) 0
    have hneg_dom := mem_nonlocalEuclideanDirichletDomain_neg hu₀_dom
    have hv₀_dom : v₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
      simpa only [v₀, sub_zero] using mem_dirichletDomain_posPart_sub_const (c := 0)
        hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff hneg_dom
    have hv_Lp_mem : MemLp v₀ 2 (volume.restrict Set.univ) := by
      refine (Lp.memLp (R f)).of_le hv₀_dom.1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hu_ae] with x hxu
      rw [← hxu, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      dsimp only [v₀]
      rcases le_total (u₀ x) 0 with h | h
      · rw [max_eq_left (by linarith), abs_of_nonpos h]
      · rw [max_eq_right (by linarith)]; exact abs_nonneg _
    let v : Lp ℝ 2 (volume.restrict Set.univ) := hv_Lp_mem.toLp v₀
    have hv_ae : v₀ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hv_Lp_mem.coeFn_toLp.symm
    have hv_dom : v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) :=
      (semigroupFormDom_ambient_iff hsys hv₀_dom.1 hv_ae).mpr hv₀_dom
    have hveq := hvar f v hv_dom hm.measurable_mk hv₀_dom.1 hu_ae hv_ae
    have hfv_nn : 0 ≤ ⟪f, v⟫_ℝ := by
      rw [L2.inner_def, setIntegral_univ]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hf_nn, hv_ae] with x hfx hxv
      rw [RCLike.inner_apply, conj_trivial, ← hxv]
      exact mul_nonneg (le_max_right _ _) hfx
    have huv_eq : ⟪R f, v⟫_ℝ = -∫ x, v₀ x ^ 2 := by
      rw [L2.inner_def, setIntegral_univ, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hv_ae] with x hxu hxv
      rw [RCLike.inner_apply, conj_trivial, ← hxu, ← hxv]
      dsimp only [v₀]
      rcases le_total (u₀ x) 0 with h | h
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    have hform_np : truncatedJumpForm β α ψ κ ρ u₀ v₀ ≤ 0 := by
      rw [truncatedJumpForm_def]
      refine integral_nonpos fun q ↦ ?_
      refine mul_nonpos_of_nonpos_of_nonneg ?_
        (truncatedJumpKernel_nonneg hsys.admissible.hasTemperingProfile
          hsys.admissible.hasEllipticHolderJumpCoeff ρ q.1 q.2)
      dsimp only [v₀]
      rcases le_total (u₀ q.1) 0 with h1 | h1 <;> rcases le_total (u₀ q.2) 0 with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith [sq_nonneg (u₀ q.1 - u₀ q.2)]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num
    have hsq_le0 : ∫ x, v₀ x ^ 2 ≤ 0 := by nlinarith
    have hv₀_sq_int : Integrable (fun x ↦ v₀ x ^ 2) volume :=
      (memLp_two_iff_integrable_sq hv₀_dom.1.aestronglyMeasurable).mp
        (by simpa only [Measure.restrict_univ] using hv_Lp_mem)
    have hv₀_zero : (fun x ↦ v₀ x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv₀_sq_int).mp
        (le_antisymm hsq_le0 (integral_nonneg fun _ ↦ sq_nonneg _))
    filter_upwards [hu_ae, hv₀_zero] with x hxu hxz
    simp only [Pi.zero_apply] at hxz ⊢
    rw [← hxu]
    have hmax0 : max (-u₀ x) 0 = 0 := sq_eq_zero_iff.mp hxz
    have : -u₀ x ≤ 0 := (le_max_left _ _).trans_eq hmax0
    linarith
  · -- Sub-Markovianity of `lam • R`: `f ≤ᵐ c → lam • R f ≤ᵐ c` for `c ≥ 0`.
    intro c hc f hfc
    have hu_dom := hdom_of_mem (R f) (LinearPMap.resolvent_mem_domain hres_mem f)
    have hm := (Lp.memLp (R f)).aestronglyMeasurable
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := hm.mk _
    have hu_ae : u₀ =ᵐ[volume] (R f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hm.ae_eq_mk.symm
    have hu₀_dom := (semigroupFormDom_ambient_iff hsys hm.measurable_mk hu_ae).mp hu_dom
    let v₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (u₀ x - c / lam) 0
    have hv₀_dom : v₀ ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ :=
      mem_dirichletDomain_posPart_sub_const (c := c / lam)
        hsys.admissible.hasTemperingProfile hsys.admissible.hasEllipticHolderJumpCoeff hu₀_dom
    have hv_Lp_mem : MemLp v₀ 2 (volume.restrict Set.univ) := by
      refine (Lp.memLp (R f)).of_le hv₀_dom.1.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hu_ae] with x hxu
      rw [← hxu, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      dsimp only [v₀]
      have hc0 : 0 ≤ c / lam := div_nonneg hc hlam.le
      rcases le_total (u₀ x - c / lam) 0 with h | h
      · rw [max_eq_right h]; exact abs_nonneg _
      · rw [max_eq_left h]
        have : u₀ x ≤ |u₀ x| := le_abs_self _
        linarith
    let v : Lp ℝ 2 (volume.restrict Set.univ) := hv_Lp_mem.toLp v₀
    have hv_ae : v₀ =ᵐ[volume] (v : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hv_Lp_mem.coeFn_toLp.symm
    have hv_dom : v ∈ semigroupFormDom (killedSemigroup hsys isOpen_univ) :=
      (semigroupFormDom_ambient_iff hsys hv₀_dom.1 hv_ae).mpr hv₀_dom
    have hveq := hvar f v hv_dom hm.measurable_mk hv₀_dom.1 hu_ae hv_ae
    have hform_nn : 0 ≤ truncatedJumpForm β α ψ κ ρ u₀ v₀ := by
      rw [truncatedJumpForm_def]
      refine integral_nonneg fun q ↦ mul_nonneg ?_
        (truncatedJumpKernel_nonneg hsys.admissible.hasTemperingProfile
          hsys.admissible.hasEllipticHolderJumpCoeff ρ q.1 q.2)
      dsimp only [v₀]
      rcases le_total (u₀ q.1 - c / lam) 0 with h1 | h1 <;>
        rcases le_total (u₀ q.2 - c / lam) 0 with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; norm_num
      · rw [max_eq_right h1, max_eq_left h2]; nlinarith
      · rw [max_eq_left h1, max_eq_right h2]; nlinarith
      · rw [max_eq_left h1, max_eq_left h2]
        have hsq : (u₀ q.1 - u₀ q.2) * (u₀ q.1 - c / lam - (u₀ q.2 - c / lam)) =
            (u₀ q.1 - u₀ q.2) ^ 2 := by ring
        rw [hsq]; exact sq_nonneg _
    have hdiff_le : lam * ⟪R f, v⟫_ℝ - ⟪f, v⟫_ℝ ≤ 0 := by linarith
    have hv₀_sq_int : Integrable (fun x ↦ v₀ x ^ 2) volume :=
      (memLp_two_iff_integrable_sq hv₀_dom.1.aestronglyMeasurable).mp
        (by simpa only [Measure.restrict_univ] using hv_Lp_mem)
    have hinner_ge : lam * ∫ x, v₀ x ^ 2 ≤ lam * ⟪R f, v⟫_ℝ - ⟪f, v⟫_ℝ := by
      have hsub_eq : lam * ⟪R f, v⟫_ℝ - ⟪f, v⟫_ℝ = ⟪lam • R f - f, v⟫_ℝ := by
        rw [inner_sub_left, real_inner_smul_left]
      rw [hsub_eq, L2.inner_def, setIntegral_univ, ← integral_const_mul]
      have hprod_int := integrable_inner_L2 (lam • R f - f) v
      refine integral_mono_ae (hv₀_sq_int.const_mul lam) hprod_int ?_
      filter_upwards [hu_ae, hv_ae, hfc,
        (by simpa [Measure.restrict_univ] using Lp.coeFn_sub (lam • R f) f :
          ((lam • R f - f : Lp ℝ 2 (volume.restrict Set.univ)) :
              EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
            ((lam • R f : Lp ℝ 2 (volume.restrict Set.univ)) :
              EuclideanSpace ℝ (Fin d) → ℝ) - (f : EuclideanSpace ℝ (Fin d) → ℝ)),
        (by simpa [Measure.restrict_univ] using Lp.coeFn_smul lam (R f) :
          ((lam • R f : Lp ℝ 2 (volume.restrict Set.univ)) :
              EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
            lam • (R f : EuclideanSpace ℝ (Fin d) → ℝ))]
        with x hxu hxv hfx hsub hsmul
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsmul
      rw [RCLike.inner_apply, conj_trivial, hsub, hsmul, ← hxu, ← hxv]
      dsimp only [v₀]
      rcases le_total (u₀ x - c / lam) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
        have hlamc : lam * (u₀ x - c / lam) = lam * u₀ x - c := by field_simp [hlam.ne']
        nlinarith
    have hv₀_zero : (fun x ↦ v₀ x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv₀_sq_int).mp
        (le_antisymm (by nlinarith) (integral_nonneg fun _ ↦ sq_nonneg _))
    filter_upwards [hu_ae, hv₀_zero,
      (by simpa [Measure.restrict_univ] using Lp.coeFn_smul lam (R f) :
        ((lam • R f : Lp ℝ 2 (volume.restrict Set.univ)) :
            EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
          lam • (R f : EuclideanSpace ℝ (Fin d) → ℝ))] with x hxu hxz hsmul
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hxz hsmul
    rw [hsmul, ← hxu]
    have hmax0 : max (u₀ x - c / lam) 0 = 0 := sq_eq_zero_iff.mp hxz
    have hle : u₀ x - c / lam ≤ 0 := (le_max_left _ _).trans_eq hmax0
    have hmul := mul_le_mul_of_nonneg_left hle hlam.le
    have hlamc : lam * (u₀ x - c / lam) = lam * u₀ x - c := by field_simp [hlam.ne']
    linarith

/-- Helper: `((c • 1) * E) x = c • E x` for bounded operators on a real normed space. -/
private lemma smul_one_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : ℝ) (E : H →L[ℝ] H) (x : H) : ((c • (1 : H →L[ℝ] H)) * E) x = c • E x := by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.one_def, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]

private lemma exp_yosidaApproximation_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (A : H →ₗ.[ℝ] H) (lam t : ℝ) (x : H) :
    NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) x =
      Real.exp (-(t * lam)) •
        NormedSpace.exp ((t * lam ^ 2) • LinearPMap.resolvent A lam) x := by
  rw [TauCeti.Semigroups.exp_yosidaApproximation, NormedSpace.exp_real_smul_one,
    smul_one_mul_apply]

private lemma pow_succ_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →L[ℝ] H) (n : ℕ) (x : H) : (T ^ (n + 1)) x = T ((T ^ n) x) := by
  rw [pow_succ']; rfl

/-- Partial-sum convergence for `⟪exp(T) f, g⟫` on a real Hilbert space. -/
private lemma tendsto_inner_exp_partialSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) (f g : H) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪(T ^ n) f, g⟫_ℝ) atTop
      (nhds ⟪NormedSpace.exp T f, g⟫_ℝ) := by
  have hsum : HasSum (fun n : ℕ ↦ (n !⁻¹ : ℝ) • T ^ n) (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' T
  have h1 := ((ContinuousLinearMap.apply ℝ H f).continuous.tendsto (NormedSpace.exp T)).comp
    hsum.tendsto_sum_nat
  have h2 : Tendsto (fun N ↦ ⟪(∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) • T ^ n) f, g⟫_ℝ) atTop
      (nhds ⟪NormedSpace.exp T f, g⟫_ℝ) :=
    h1.inner (tendsto_const_nhds (x := g))
  refine h2.congr fun N ↦ ?_
  simp only [sum_apply, sum_inner, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left]

/-- Symmetry of `exp(T)` for a bounded symmetric operator `T` on a real Hilbert space. -/
private lemma inner_exp_eq_of_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hsymT : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (f g : H) :
    ⟪NormedSpace.exp T f, g⟫_ℝ = ⟪f, NormedSpace.exp T g⟫_ℝ := by
  have hsymPow : ∀ n : ℕ, ∀ u v : H, ⟪(T ^ n) u, v⟫_ℝ = ⟪u, (T ^ n) v⟫_ℝ := by
    intro n
    induction n with
    | zero => intro u v; rfl
    | succ n ih =>
      intro u v
      have hL : (T ^ (n + 1)) u = (T ^ n) (T u) := by rw [pow_succ]; rfl
      rw [hL, pow_succ_apply, ih, hsymT]
  have hL := tendsto_inner_exp_partialSum T f g
  have hR : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪f, (T ^ n) g⟫_ℝ) atTop
      (nhds ⟪f, NormedSpace.exp T g⟫_ℝ) := by
    have h0 := tendsto_inner_exp_partialSum T g f
    rw [real_inner_comm] at h0
    refine h0.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [real_inner_comm]
  have heq : (fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪(T ^ n) f, g⟫_ℝ) =
      fun N ↦ ∑ n ∈ Finset.range N, (n !⁻¹ : ℝ) * ⟪f, (T ^ n) g⟫_ℝ := by
    ext N; exact Finset.sum_congr rfl fun n _ ↦ by rw [hsymPow n]
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma inner_exp_yosidaApproximation_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →ₗ.[ℝ] H) (lam t : ℝ)
    (hsymR : ∀ u v : H, ⟪LinearPMap.resolvent A lam u, v⟫_ℝ = ⟪u, LinearPMap.resolvent A lam v⟫_ℝ)
    (f g : H) :
    ⟪NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) f, g⟫_ℝ =
      ⟪f, NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) g⟫_ℝ := by
  rw [exp_yosidaApproximation_apply, exp_yosidaApproximation_apply,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  refine inner_exp_eq_of_symm _ (fun u v ↦ ?_) f g
  simp only [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, hsymR]

private lemma inner_exp_yosidaApproximation_le_of_pow_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →ₗ.[ℝ] H) {lam t b : ℝ}
    (ht : 0 ≤ t) (hlam : 0 < lam) (f g : H)
    (hbound : ∀ n : ℕ, ⟪((lam • LinearPMap.resolvent A lam) ^ n) f, g⟫_ℝ ≤ b) :
    ⟪NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) f, g⟫_ℝ ≤ b := by
  rw [exp_yosidaApproximation_apply, real_inner_smul_left]
  set R₁ := lam • LinearPMap.resolvent A lam
  have hT_eq : (t * lam ^ 2) • LinearPMap.resolvent A lam = (t * lam) • R₁ := by
    dsimp only [R₁]; rw [smul_smul]; congr 1; ring
  rw [hT_eq]
  have hlim := tendsto_inner_exp_partialSum ((t * lam) • R₁) f g
  have hterm_le : ∀ n : ℕ, (n !⁻¹ : ℝ) * ⟪(((t * lam) • R₁) ^ n) f, g⟫_ℝ ≤
      ((t * lam) ^ n / (n ! : ℝ)) * b := fun n ↦ by
    have hTn : (((t * lam) • R₁) ^ n) f = (t * lam) ^ n • (R₁ ^ n) f := by
      rw [smul_pow]; rfl
    rw [hTn, real_inner_smul_left]
    have hfac_nn : 0 ≤ (n !⁻¹ : ℝ) * (t * lam) ^ n := by positivity
    calc (n !⁻¹ : ℝ) * ((t * lam) ^ n * ⟪(R₁ ^ n) f, g⟫_ℝ)
        = ((n !⁻¹ : ℝ) * (t * lam) ^ n) * ⟪(R₁ ^ n) f, g⟫_ℝ := by ring
      _ ≤ ((n !⁻¹ : ℝ) * (t * lam) ^ n) * b := mul_le_mul_of_nonneg_left (hbound n) hfac_nn
      _ = ((t * lam) ^ n / (n ! : ℝ)) * b := by rw [div_eq_mul_inv]; ring
  have hsum_exp : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ((t * lam) ^ n / (n ! : ℝ)) * b) atTop
      (nhds (Real.exp (t * lam) * b)) := by
    have hexp_has : HasSum (fun n : ℕ ↦ (t * lam) ^ n / (n ! : ℝ)) (Real.exp (t * lam)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (t * lam)
    refine (hexp_has.tendsto_sum_nat.mul_const b).congr fun N ↦ ?_
    rw [Finset.sum_mul]
  have hle_exp : ⟪NormedSpace.exp ((t * lam) • R₁) f, g⟫_ℝ ≤ Real.exp (t * lam) * b :=
    le_of_tendsto_of_tendsto hlim hsum_exp
      (Eventually.of_forall fun N ↦ Finset.sum_le_sum fun n _ ↦ hterm_le n)
  calc Real.exp (-(t * lam)) * ⟪NormedSpace.exp ((t * lam) • R₁) f, g⟫_ℝ
      ≤ Real.exp (-(t * lam)) * (Real.exp (t * lam) * b) :=
        mul_le_mul_of_nonneg_left hle_exp (Real.exp_nonneg _)
    _ = b := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Symmetry of the truncated semigroup $P_t^{(\rho)}$ on $L^2(\mathbb{R}^d)$. -/
theorem truncatedSemigroup_inner_comm (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (f g : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪(truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f, g⟫_ℝ =
      ⟪f, (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t g⟫_ℝ := by
  have hmdis := isMDissipative_truncatedGenerator hsys hρ
  have hdense := dense_truncatedGenerator_domain hsys hρ
  have htf := hmdis.tendsto_yosidaLimit hdense ht f
  have htg := hmdis.tendsto_yosidaLimit hdense ht g
  rw [← hmdis.yosidaLimitSemigroup_realOperator_apply hdense ht f] at htf
  rw [← hmdis.yosidaLimitSemigroup_realOperator_apply hdense ht g] at htg
  refine tendsto_nhds_unique (htf.inner tendsto_const_nhds) ?_
  refine (tendsto_const_nhds.inner htg).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (inner_exp_yosidaApproximation_comm (truncatedGenerator hsys hρ) lam t
    (resolvent_truncatedGenerator_props hsys hρ hlam).1 f g).symm

/-- Helper: `0 ≤ᵐ u` iff `0 ≤ ⟪u, g⟫` for every nonnegative `g ∈ L²(ℝ^d)`. -/
lemma ae_nonneg_of_forall_inner_nonneg
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (h : ∀ g : Lp ℝ 2 (volume.restrict Set.univ),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ) →
      0 ≤ ⟪u, g⟫_ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hm := (Lp.memLp u).aestronglyMeasurable
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := hm.mk _
  have hu_ae : u₀ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa [Measure.restrict_univ] using hm.ae_eq_mk.symm
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-u₀ x) 0
  have hg_meas : Measurable g₀ := hm.measurable_mk.neg.max measurable_const
  have hg_mem : MemLp g₀ 2 (volume.restrict Set.univ) := by
    refine (Lp.memLp u).of_le hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hu_ae] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hx]
    dsimp only [g₀]
    rw [abs_of_nonneg (le_max_right _ _)]
    rcases le_total (u₀ x) 0 with h1 | h1
    · rw [max_eq_left (by linarith), abs_of_nonpos h1]
    · rw [max_eq_right (by linarith)]; exact abs_nonneg _
  let g := hg_mem.toLp g₀
  have hg_ae : g₀ =ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa [Measure.restrict_univ] using hg_mem.coeFn_toLp.symm
  have hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (g : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [hg_ae] with x hx; rw [← hx]; exact le_max_right _ _
  have hinner_nn := h g hg_nn
  have hinner_eq : ⟪u, g⟫_ℝ = -∫ x, g₀ x ^ 2 := by
    rw [L2.inner_def, setIntegral_univ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hg_ae] with x hxu hxg
    rw [RCLike.inner_apply, conj_trivial, ← hxu, ← hxg]
    dsimp only [g₀]
    rcases le_total (u₀ x) 0 with h1 | h1
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have hsq_int : Integrable (fun x ↦ g₀ x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mp
      (by simpa only [Measure.restrict_univ] using hg_mem)
  have hzero : (fun x ↦ g₀ x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp
      (le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [hu_ae, hzero] with x hxu hxz
  simp only [Pi.zero_apply] at hxz ⊢
  rw [← hxu]
  have : -u₀ x ≤ 0 := (le_max_left _ _).trans_eq (sq_eq_zero_iff.mp hxz)
  linarith

/-- Helper: `u ≤ᵐ c` iff `⟪u, g⟫ ≤ c * ∫ g` for every nonnegative `g ∈ L¹(ℝ^d) ∩ L²(ℝ^d)`. -/
private lemma ae_le_const_of_forall_inner_le {c : ℝ}
    (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))
    (h : ∀ g : Lp ℝ 2 (volume.restrict Set.univ),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ) →
      Integrable (g : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      ⟪u, g⟫_ℝ ≤ c * ∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x) :
    ∀ᵐ x ∂volume, (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  have hm := (Lp.memLp u).aestronglyMeasurable
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := hm.mk _
  have hu_ae : u₀ =ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa [Measure.restrict_univ] using hm.ae_eq_mk.symm
  have hall_n : ∀ n : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1) →
      u₀ x ≤ c := by
    intro n
    set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (n + 1)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator (fun x ↦ max (u₀ x - c) 0)
    have hg_meas : Measurable g₀ :=
      ((hm.measurable_mk.sub measurable_const).max measurable_const).indicator hB_meas
    have hfinB : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hdom_mem : MemLp (B.indicator (fun x ↦ |u₀ x| + |c|)) 2 volume := by
      have hu2 : MemLp (fun x ↦ |u₀ x|) 2 volume := by
        refine (by simpa [Measure.restrict_univ] using Lp.memLp u : MemLp _ 2 volume).of_le
          (continuous_abs.measurable.comp hm.measurable_mk).aestronglyMeasurable ?_
        filter_upwards [hu_ae] with x hx; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, hx]
      have hc2 : MemLp (B.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ |c|)) 2 volume :=
        memLp_indicator_const 2 hB_meas.nullMeasurableSet |c| (Or.inr hfinB)
      have heq : B.indicator (fun x ↦ |u₀ x| + |c|) =
          B.indicator (fun x ↦ |u₀ x|) + B.indicator (fun _ ↦ |c|) := by
        ext x; by_cases hx : x ∈ B <;> simp [hx]
      rw [heq]
      exact (hu2.indicator hB_meas.nullMeasurableSet).add hc2
    have hg_mem_vol : MemLp g₀ 2 volume := by
      refine hdom_mem.of_le hg_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      dsimp only [g₀]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        rcases le_total (u₀ x - c) 0 with h1 | h1
        · rw [max_eq_right h1]; positivity
        · rw [max_eq_left h1]
          linarith [le_abs_self (u₀ x), neg_le_abs c]
      · simp [hx]
    have hg_mem2 : MemLp g₀ 2 (volume.restrict Set.univ) := by
      rwa [Measure.restrict_univ]
    have hg_int : Integrable g₀ volume := by
      have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfinB
      have h1 : IntegrableOn g₀ B volume := (hg_mem_vol.restrict B).integrable one_le_two
      rw [show g₀ = B.indicator g₀ by ext x; by_cases hx : x ∈ B <;> simp [g₀, hx]]
      exact (integrable_indicator_iff hB_meas).mpr h1
    let g := hg_mem2.toLp g₀
    have hg_ae : g₀ =ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using hg_mem2.coeFn_toLp.symm
    have hg_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (g : EuclideanSpace ℝ (Fin d) → ℝ) := by
      filter_upwards [hg_ae] with x hx
      rw [← hx]; exact Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) _
    have hle := h g hg_nn (hg_int.congr hg_ae)
    have hsq_int : Integrable (fun x ↦ g₀ x ^ 2) volume :=
      (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mp hg_mem_vol
    have hsq_eq : ∫ x, g₀ x ^ 2 = ⟪u, g⟫_ℝ - c * ∫ x, (g : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      rw [L2.inner_def, setIntegral_univ, ← integral_const_mul]
      have hprod_int := integrable_inner_L2 u g
      rw [← integral_sub hprod_int ((hg_int.congr hg_ae).const_mul c)]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hg_ae] with x hxu hxg
      rw [RCLike.inner_apply, conj_trivial, ← hxu, ← hxg]
      dsimp only [g₀]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        rcases le_total (u₀ x - c) 0 with h1 | h1
        · rw [max_eq_right h1]; ring
        · rw [max_eq_left h1]; ring
      · simp [hx]
    have hzero : (fun x ↦ g₀ x ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp
        (le_antisymm (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
    filter_upwards [hzero] with x hxz hxB
    simp only [Pi.zero_apply] at hxz
    have hg0 : g₀ x = 0 := sq_eq_zero_iff.mp hxz
    dsimp only [g₀] at hg0
    rw [Set.indicator_of_mem hxB] at hg0
    have : u₀ x - c ≤ 0 := (le_max_left _ _).trans_eq hg0
    linarith
  have hall := ae_all_iff.mpr hall_n
  filter_upwards [hu_ae, hall] with x hxu hx
  rw [← hxu]
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simp [Metric.mem_ball, dist_eq_norm]; linarith)

/-- Positivity preservation of the truncated semigroup $P_t^{(\rho)}$. -/
theorem truncatedSemigroup_nonneg (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (f : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  refine ae_nonneg_of_forall_inner_nonneg _ fun g hg ↦ ?_
  have hmdis := isMDissipative_truncatedGenerator hsys hρ
  have hdense := dense_truncatedGenerator_domain hsys hρ
  have htf := hmdis.tendsto_yosidaLimit hdense ht f
  rw [← hmdis.yosidaLimitSemigroup_realOperator_apply hdense ht f] at htf
  refine ge_of_tendsto (htf.inner tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hposR := (resolvent_truncatedGenerator_props hsys hρ hlam).2.1
  rw [exp_yosidaApproximation_apply, real_inner_smul_left]
  refine mul_nonneg (Real.exp_nonneg _) ?_
  set T := (t * lam ^ 2) • LinearPMap.resolvent (truncatedGenerator hsys hρ) lam
  have hposT : ∀ u : Lp ℝ 2 (volume.restrict Set.univ),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (u : EuclideanSpace ℝ (Fin d) → ℝ) →
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (T u : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro u hu
    have h1 := hposR u hu
    have hsm_ae : ((T u : Lp ℝ 2 (volume.restrict Set.univ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (t * lam ^ 2) • (LinearPMap.resolvent (truncatedGenerator hsys hρ) lam u :
          EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [T, Measure.restrict_univ] using Lp.coeFn_smul (t * lam ^ 2)
        (LinearPMap.resolvent (truncatedGenerator hsys hρ) lam u)
    filter_upwards [h1, hsm_ae] with x hx hsm
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hx hsm ⊢
    rw [hsm]; exact mul_nonneg (by positivity) hx
  have hposPow : ∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((T ^ n) f : EuclideanSpace ℝ (Fin d) → ℝ) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih => rw [pow_succ_apply]; exact hposT _ ih
  have hlim := tendsto_inner_exp_partialSum T f g
  refine ge_of_tendsto hlim (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun n _ ↦ ?_)
  refine mul_nonneg (by positivity) ?_
  rw [L2.inner_def, setIntegral_univ]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hposPow n, hg] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial]
  exact mul_nonneg h2 h1

/-- Sub-Markovianity of the truncated semigroup: `f ≤ᵐ c` with `0 ≤ c` implies
`P_t^{(ρ)} f ≤ᵐ c`. -/
theorem truncatedSemigroup_le_const (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t) {c : ℝ} (hc : 0 ≤ c)
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : ∀ᵐ x ∂volume, (f : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c) :
    ∀ᵐ x ∂volume,
      ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f :
        EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
  refine ae_le_const_of_forall_inner_le _ fun g hg hg_int ↦ ?_
  have hmdis := isMDissipative_truncatedGenerator hsys hρ
  have hdense := dense_truncatedGenerator_domain hsys hρ
  have htf := hmdis.tendsto_yosidaLimit hdense ht f
  rw [← hmdis.yosidaLimitSemigroup_realOperator_apply hdense ht f] at htf
  refine le_of_tendsto (htf.inner tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hsubR := (resolvent_truncatedGenerator_props hsys hρ hlam).2.2
  refine inner_exp_yosidaApproximation_le_of_pow_le (truncatedGenerator hsys hρ) ht hlam f g
    fun n ↦ ?_
  set R₁ := lam • LinearPMap.resolvent (truncatedGenerator hsys hρ) lam
  have hsubPow : ∀ k : ℕ, ∀ᵐ x ∂volume, ((R₁ ^ k) f : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih => rw [pow_succ_apply]; exact hsubR c hc _ ih
  rw [L2.inner_def, setIntegral_univ, ← integral_const_mul]
  refine integral_mono_ae (integrable_inner_L2 ((R₁ ^ n) f) g) (hg_int.const_mul c) ?_
  filter_upwards [hsubPow n, hg] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 h2

/-- $L^1$-contractivity and integrability preservation of the truncated semigroup $P_t^{(\rho)}$:
if $f \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$, then $P_t^{(\rho)} f \in L^1(\mathbb{R}^d)$
and $\int |P_t^{(\rho)} f| \le \int |f|$. -/
theorem truncatedSemigroup_l1_contraction (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d))))}
    (hf_int : Integrable (f : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable ((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f :
        EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, |((truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup.realOperator t f :
        EuclideanSpace ℝ (Fin d) → ℝ) x| ≤
      ∫ x, |(f : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
  let S := (truncatedSemigroup hsys hρ).toStronglyContinuousSemigroup
  -- First prove the bound for nonnegative `h ∈ L¹ ∩ L²`.
  have hnonneg_case : ∀ (h : Lp ℝ 2 (volume.restrict Set.univ)),
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (h : _) →
      Integrable (h : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      Integrable (S.realOperator t h : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, (S.realOperator t h : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
          ∫ x, (h : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    intro h hh_nn hh_int
    have hSh_nn := truncatedSemigroup_nonneg hsys hρ ht hh_nn
    have hball_le : ∀ n : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1),
        (S.realOperator t h : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        ∫ x, (h : EuclideanSpace ℝ (Fin d) → ℝ) x := by
      intro n
      set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (n + 1)
      have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
      have h1_mem : MemLp (B.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) 2
          (volume.restrict Set.univ) := by
        rw [Measure.restrict_univ]
        exact memLp_indicator_const 2 hB_meas.nullMeasurableSet (1 : ℝ)
          (Or.inr measure_ball_lt_top.ne)
      let g := h1_mem.toLp (B.indicator (fun _ ↦ (1 : ℝ)))
      have hg_ae : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume] (g : _) := by
        simpa [Measure.restrict_univ] using h1_mem.coeFn_toLp.symm
      have hg_le1 : ∀ᵐ x ∂volume, (g : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ 1 := by
        filter_upwards [hg_ae] with x hx
        rw [← hx]; by_cases hxB : x ∈ B <;> simp [hxB]
      have hSg_le1 := truncatedSemigroup_le_const hsys hρ ht zero_le_one hg_le1
      have hLHS : ∫ x in B, (S.realOperator t h : EuclideanSpace ℝ (Fin d) → ℝ) x =
          ⟪S.realOperator t h, g⟫_ℝ := by
        rw [L2.inner_def, setIntegral_univ, ← integral_indicator hB_meas]
        refine integral_congr_ae ?_
        filter_upwards [hg_ae] with x hx
        rw [RCLike.inner_apply, conj_trivial, ← hx]
        by_cases hxB : x ∈ B <;> simp [hxB]
      rw [hLHS, truncatedSemigroup_inner_comm hsys hρ ht h g, L2.inner_def, setIntegral_univ]
      refine integral_mono_ae (integrable_inner_L2 h (S.realOperator t g)) hh_int ?_
      filter_upwards [hh_nn, hSg_le1] with x h1 h2
      rw [RCLike.inner_apply, conj_trivial]
      exact (mul_le_mul_of_nonneg_right h2 h1).trans_eq (one_mul _)
    -- Upgrade ball integrals to global `L¹` bound via monotone convergence on `lintegral`.
    have hlint : ∫⁻ x, ENNReal.ofReal ((S.realOperator t h : _) x) ≤
        ENNReal.ofReal (∫ x, (h : _) x) := by
      have hmono : Monotone (fun n : ℕ ↦
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1)).indicator
            (fun x ↦ ENNReal.ofReal ((S.realOperator t h : _) x))) := by
        intro m n hmn x
        dsimp only
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 1)
        · have hx' : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1) := by
            simp only [Metric.mem_ball, dist_zero_right] at hx ⊢
            have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
            linarith
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · rw [Set.indicator_of_notMem hx]; exact bot_le
      have hsup : (fun x ↦ ENNReal.ofReal ((S.realOperator t h : _) x)) =
          fun x ↦ ⨆ n : ℕ, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1)).indicator
            (fun y ↦ ENNReal.ofReal ((S.realOperator t h : _) y)) x := by
        ext x
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
          refine le_iSup_of_le n ?_
          rw [Set.indicator_of_mem (by simp [Metric.mem_ball, dist_zero_right]; linarith)]
        · refine iSup_le fun n ↦ ?_
          by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (n + 1)
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]; exact bot_le
      have hmeas_Sh : AEMeasurable (fun x ↦ ENNReal.ofReal ((S.realOperator t h : _) x)) volume :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (by simpa [Measure.restrict_univ] using (Lp.memLp (S.realOperator t h)).aemeasurable)
      rw [hsup, lintegral_iSup' (fun n ↦ hmeas_Sh.indicator Metric.isOpen_ball.measurableSet)
        (ae_of_all _ fun x m n hmn ↦ hmono hmn x)]
      refine iSup_le fun n ↦ ?_
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
      have hfinB : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
          (n + 1))) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      have hint_B : IntegrableOn (S.realOperator t h : EuclideanSpace ℝ (Fin d) → ℝ)
          (Metric.ball 0 (n + 1)) volume :=
        ((by simpa [Measure.restrict_univ] using Lp.memLp (S.realOperator t h) :
          MemLp _ 2 volume).restrict _).integrable one_le_two
      rw [← ofReal_integral_eq_lintegral_ofReal hint_B (ae_restrict_of_ae hSh_nn)]
      exact ENNReal.ofReal_le_ofReal (hball_le n)
    have hSh_int : Integrable (S.realOperator t h : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
      refine ⟨by simpa [Measure.restrict_univ] using
        (Lp.memLp (S.realOperator t h)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hSh_nn]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hSh_int, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hh_nn),
      ofReal_integral_eq_lintegral_ofReal hSh_int hSh_nn]
    exact hlint
  -- Split general `f` into `f_+ - f_-` and apply `hnonneg_case` to `|f|`.
  have hfabs_mem : MemLp (fun x ↦ |(f : EuclideanSpace ℝ (Fin d) → ℝ) x|) 2
      (volume.restrict Set.univ) := by
    refine (Lp.memLp f).of_le (Lp.aestronglyMeasurable f).norm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  let fabs := hfabs_mem.toLp (fun x ↦ |(f : EuclideanSpace ℝ (Fin d) → ℝ) x|)
  have hf_abs_ae : (fun x ↦ |(f : EuclideanSpace ℝ (Fin d) → ℝ) x|) =ᵐ[volume] (fabs : _) := by
    simpa [Measure.restrict_univ] using hfabs_mem.coeFn_toLp.symm
  have hfabs_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (fabs : _) := by
    filter_upwards [hf_abs_ae] with x hx; rw [← hx]; exact abs_nonneg _
  have hfabs_int : Integrable (fabs : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    hf_int.abs.congr hf_abs_ae
  obtain ⟨hSabs_int, hSabs_le⟩ := hnonneg_case fabs hfabs_nn hfabs_int
  have hpos1 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((fabs - f : Lp ℝ 2 (volume.restrict Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hsub_ae : ((fabs - f : Lp ℝ 2 (volume.restrict Set.univ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fabs : EuclideanSpace ℝ (Fin d) → ℝ) - (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using Lp.coeFn_sub fabs f
    filter_upwards [hf_abs_ae, hsub_ae] with x h1 h2
    simp only [Pi.zero_apply, Pi.sub_apply] at h2 ⊢
    rw [h2, ← h1]; linarith [le_abs_self ((f : EuclideanSpace ℝ (Fin d) → ℝ) x)]
  have hpos2 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((fabs + f : Lp ℝ 2 (volume.restrict Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hadd_ae : ((fabs + f : Lp ℝ 2 (volume.restrict Set.univ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (fabs : EuclideanSpace ℝ (Fin d) → ℝ) + (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using Lp.coeFn_add fabs f
    filter_upwards [hf_abs_ae, hadd_ae] with x h1 h2
    simp only [Pi.zero_apply, Pi.add_apply] at h2 ⊢
    rw [h2, ← h1]; linarith [neg_le_abs ((f : EuclideanSpace ℝ (Fin d) → ℝ) x)]
  have hS1 := truncatedSemigroup_nonneg hsys hρ ht hpos1
  have hS2 := truncatedSemigroup_nonneg hsys hρ ht hpos2
  rw [map_sub] at hS1
  rw [map_add] at hS2
  have hpt_abs : ∀ᵐ x ∂volume, |(S.realOperator t f : _) x| ≤ (S.realOperator t fabs : _) x := by
    have hsub_ae : ((S.realOperator t fabs - S.realOperator t f :
        Lp ℝ 2 (volume.restrict Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (S.realOperator t fabs : EuclideanSpace ℝ (Fin d) → ℝ) -
          (S.realOperator t f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using Lp.coeFn_sub (S.realOperator t fabs) (S.realOperator t f)
    have hadd_ae : ((S.realOperator t fabs + S.realOperator t f :
        Lp ℝ 2 (volume.restrict Set.univ)) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        (S.realOperator t fabs : EuclideanSpace ℝ (Fin d) → ℝ) +
          (S.realOperator t f : EuclideanSpace ℝ (Fin d) → ℝ) := by
      simpa [Measure.restrict_univ] using Lp.coeFn_add (S.realOperator t fabs) (S.realOperator t f)
    filter_upwards [hS1, hS2, hsub_ae, hadd_ae] with x h1 h2 hsub hadd
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at h1 h2 hsub hadd
    rw [hsub] at h1; rw [hadd] at h2
    rw [abs_le]; constructor <;> linarith
  have hSf_int : Integrable (S.realOperator t f : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    hSabs_int.mono' (by simpa [Measure.restrict_univ] using
      (Lp.memLp (S.realOperator t f)).aestronglyMeasurable) (by
      filter_upwards [hpt_abs] with x hx; simpa [Real.norm_eq_abs] using hx)
  refine ⟨hSf_int, ?_⟩
  calc ∫ x, |(S.realOperator t f : _) x|
      ≤ ∫ x, (S.realOperator t fabs : _) x := integral_mono_ae hSf_int.abs hSabs_int hpt_abs
    _ ≤ ∫ x, (fabs : _) x := hSabs_le
    _ = ∫ x, |(f : _) x| := integral_congr_ae hf_abs_ae.symm

end TruncatedSemigroupConstruction

end ProbabilityTheory
