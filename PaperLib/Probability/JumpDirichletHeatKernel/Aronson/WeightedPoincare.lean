module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.JumpSemigroup

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weighted Nonlocal Poincaré Inequality: 1D Core and Error Bounds

Establishes the Dirichlet-form error bounds and 1D discrete exponential Poincaré inequality for the
normalized $\ell^1$-exponential probability weight
$\varphi_{x_0, R}(z) = \prod_{i=1}^d (2 R)^{-1} \exp(-|z_i - (x_0)_i| / R)$ on $\mathbb{R}^d$.

## Main declarations

* `ProbabilityTheory.expWeight1D`, `ProbabilityTheory.expWeight`: normalized 1D and $d$-dimensional
  product exponential probability densities.
* `ProbabilityTheory.expWeight_error_integral_le`: scale-invariant $O(\Phi_{\beta, \alpha}(R)^{-1})$
  upper bound on the Nash–Fabes–Stroock weight-perturbation integral.
* `ProbabilityTheory.poincare_1d_expWeight1D`: 1D discrete exponential Poincaré inequality for
  `expWeight1D R` at step $h \in (0, R]$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Normalized Product Exponential Weight -/

section ExpWeight

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Normalized 1D two-sided exponential probability density $(2 R)^{-1} e^{-|t| / R}$. -/
noncomputable def expWeight1D (R t : ℝ) : ℝ :=
  (2 * R)⁻¹ * Real.exp (-|t| / R)

/-- Normalized $d$-dimensional product $\ell^1$-exponential probability density centered at $x_0$
with scale $R$: $\varphi_{x_0, R}(z) = \prod_{i=1}^d (2 R)^{-1} e^{-|z_i - (x_0)_i| / R}$. -/
noncomputable def expWeight (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, expWeight1D R (z i - x₀ i)

lemma expWeight1D_pos {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 < expWeight1D R t := by
  dsimp only [expWeight1D]; positivity

lemma expWeight1D_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 ≤ expWeight1D R t :=
  (expWeight1D_pos hR t).le

lemma expWeight1D_le {R : ℝ} (hR : 0 < R) (t : ℝ) : expWeight1D R t ≤ (2 * R)⁻¹ := by
  dsimp only [expWeight1D]
  have hexp : Real.exp (-|t| / R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg t)) hR.le)
  exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hexp

lemma expWeight1D_neg (R t : ℝ) : expWeight1D R (-t) = expWeight1D R t := by
  simp only [expWeight1D, abs_neg]

lemma continuous_expWeight1D (R : ℝ) : Continuous (expWeight1D R) := by
  unfold expWeight1D
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_abs.neg).div_const R))

lemma measurable_expWeight1D (R : ℝ) : Measurable (expWeight1D R) :=
  (continuous_expWeight1D R).measurable

lemma integrable_expWeight1D {R : ℝ} (hR : 0 < R) : Integrable (expWeight1D R) volume := by
  have h1 : IntegrableOn (expWeight1D R) (Ioi 0) volume := by
    have ha : -(R⁻¹) < 0 := neg_neg_of_pos (inv_pos.mpr hR)
    have h0 := (integrableOn_exp_mul_Ioi ha 0).const_mul (2 * R)⁻¹
    refine IntegrableOn.congr_fun h0 (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only [expWeight1D]
    rw [abs_of_pos ht]; congr 2; ring
  have h2 : IntegrableOn (expWeight1D R) (Iic 0) volume := by
    have ha : 0 < R⁻¹ := inv_pos.mpr hR
    have h0 := (integrableOn_exp_mul_Iic ha 0).const_mul (2 * R)⁻¹
    refine IntegrableOn.congr_fun h0 (fun t ht ↦ ?_) measurableSet_Iic
    dsimp only [expWeight1D]
    rw [abs_of_nonpos ht]; congr 2; ring
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

lemma integral_expWeight1D_Ioi {R : ℝ} (hR : 0 < R) :
    ∫ t in Ioi 0, expWeight1D R t = 1 / 2 := by
  have heq : Set.EqOn (expWeight1D R)
      (fun t ↦ (2 * R)⁻¹ * Real.exp (-(R⁻¹ * t))) (Ioi 0) := by
    intro t ht
    dsimp only [expWeight1D]
    rw [abs_of_pos ht]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 (inv_pos.mpr hR)]
  simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one, inv_inv]
  field_simp [hR.ne']

lemma integral_expWeight1D {R : ℝ} (hR : 0 < R) : ∫ t : ℝ, expWeight1D R t = 1 := by
  have hint := integrable_expWeight1D hR
  have hsplit : ∫ t : ℝ, expWeight1D R t =
      (∫ t in Iic 0, expWeight1D R t) + ∫ t in Ioi 0, expWeight1D R t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ t in Iic 0, expWeight1D R t = ∫ t in Ioi 0, expWeight1D R t := by
    have h1 := integral_comp_neg_Iic (0 : ℝ) (expWeight1D R)
    simp only [neg_zero, expWeight1D_neg] at h1
    exact h1
  rw [hsplit, hneg, integral_expWeight1D_Ioi hR]; norm_num

lemma expWeight1D_le_mul_of_sub {R : ℝ} (hR : 0 < R) (t s : ℝ) :
    expWeight1D R t ≤ Real.exp (|t - s| / R) * expWeight1D R s := by
  dsimp only [expWeight1D]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have htri : |s| - |t| ≤ |t - s| := by
    have := abs_sub_abs_le_abs_sub s t
    rw [abs_sub_comm] at this
    linarith [le_abs_self (|s| - |t|)]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hR.le

lemma expWeight_pos (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d)) : 0 < expWeight x₀ R z :=
  Finset.prod_pos fun _ _ ↦ expWeight1D_pos hR _

lemma expWeight_nonneg (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ expWeight x₀ R z :=
  (expWeight_pos x₀ hR z).le

lemma expWeight_le (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d)) : expWeight x₀ R z ≤ ((2 * R)⁻¹) ^ d := by
  dsimp only [expWeight]
  calc ∏ i : Fin d, expWeight1D R (z i - x₀ i)
      ≤ ∏ _i : Fin d, (2 * R)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ expWeight1D_nonneg hR _)
          (fun _ _ ↦ expWeight1D_le hR _)
    _ = ((2 * R)⁻¹) ^ d := by simp

lemma continuous_expWeight (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Continuous (expWeight x₀ R) := by
  unfold expWeight
  exact continuous_finsetProd _ fun i _ ↦
    (continuous_expWeight1D R).comp ((PiLp.continuous_apply 2 _ i).sub continuous_const)

lemma measurable_expWeight (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Measurable (expWeight x₀ R) :=
  (continuous_expWeight x₀ R).measurable

lemma sum_abs_le_sqrt_mul_norm (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |v i| ≤ Real.sqrt d * ‖v‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hnorm_sq : ∑ i : Fin d, (v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq] at hcs
  have hsq : (∑ i : Fin d, |v i|) ^ 2 ≤ (Real.sqrt d * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; exact hcs
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h1

lemma log_expWeight (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d)) :
    Real.log (expWeight x₀ R z) =
      -(d : ℝ) * Real.log (2 * R) - (∑ i : Fin d, |z i - x₀ i|) / R := by
  dsimp only [expWeight]
  rw [Real.log_prod (fun i _ ↦ (expWeight1D_pos hR _).ne')]
  have hterm : ∀ i : Fin d,
      Real.log (expWeight1D R (z i - x₀ i)) = -Real.log (2 * R) - |z i - x₀ i| / R := by
    intro i
    dsimp only [expWeight1D]
    rw [Real.log_mul (inv_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_div]
  ring

lemma abs_log_expWeight_sub_le (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z w : EuclideanSpace ℝ (Fin d)) :
    |Real.log (expWeight x₀ R z) - Real.log (expWeight x₀ R w)| ≤
      Real.sqrt d * ‖z - w‖ / R := by
  rw [log_expWeight x₀ hR z, log_expWeight x₀ hR w]
  have hdiff : -(d : ℝ) * Real.log (2 * R) - (∑ i : Fin d, |z i - x₀ i|) / R -
      (-(d : ℝ) * Real.log (2 * R) - (∑ i : Fin d, |w i - x₀ i|) / R) =
      (∑ i : Fin d, (|w i - x₀ i| - |z i - x₀ i|)) / R := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff, abs_div, abs_of_pos hR]
  refine div_le_div_of_nonneg_right ?_ hR.le
  calc |∑ i : Fin d, (|w i - x₀ i| - |z i - x₀ i|)|
      ≤ ∑ i : Fin d, abs (|w i - x₀ i| - |z i - x₀ i|) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, |(z - w) i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := abs_abs_sub_abs_le_abs_sub (w i - x₀ i) (z i - x₀ i)
        have h2 : w i - x₀ i - (z i - x₀ i) = -((z - w) i) := by simp [PiLp.sub_apply]
        rwa [h2, abs_neg] at h1
    _ ≤ Real.sqrt d * ‖z - w‖ := sum_abs_le_sqrt_mul_norm (z - w)

lemma expWeight_le_mul_exp (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z w : EuclideanSpace ℝ (Fin d)) :
    expWeight x₀ R z ≤ Real.exp (Real.sqrt d * ‖z - w‖ / R) * expWeight x₀ R w := by
  have h1 := abs_log_expWeight_sub_le x₀ hR z w
  have h2 : Real.log (expWeight x₀ R z) ≤
      Real.sqrt d * ‖z - w‖ / R + Real.log (expWeight x₀ R w) := by
    linarith [le_abs_self (Real.log (expWeight x₀ R z) - Real.log (expWeight x₀ R w))]
  have h3 := Real.exp_le_exp.mpr h2
  rwa [Real.exp_log (expWeight_pos x₀ hR z), Real.exp_add,
    Real.exp_log (expWeight_pos x₀ hR w)] at h3

lemma expWeight_center_le_mul_exp (x y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (z : EuclideanSpace ℝ (Fin d)) :
    expWeight x R z ≤ Real.exp (Real.sqrt d * ‖x - y‖ / R) * expWeight y R z := by
  have heq : ∀ u : EuclideanSpace ℝ (Fin d), expWeight u R z = expWeight z R u := fun u ↦ by
    dsimp only [expWeight, expWeight1D]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_sub_comm]
  rw [heq x, heq y]
  exact expWeight_le_mul_exp z hR x y

lemma expWeight_ge_on_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ‖z - x₀‖ ≤ R) :
    ((2 * R)⁻¹) ^ d * Real.exp (-Real.sqrt d) ≤ expWeight x₀ R z := by
  have h1 : expWeight x₀ R x₀ = ((2 * R)⁻¹) ^ d := by
    simp [expWeight, expWeight1D]
  have h2 := expWeight_le_mul_exp x₀ hR x₀ z
  rw [h1, norm_sub_rev] at h2
  have h3 : Real.exp (Real.sqrt d * ‖z - x₀‖ / R) ≤ Real.exp (Real.sqrt d) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg d)
  have h4 : ((2 * R)⁻¹) ^ d ≤ Real.exp (Real.sqrt d) * expWeight x₀ R z :=
    h2.trans (mul_le_mul_of_nonneg_right h3 (expWeight_nonneg x₀ hR z))
  calc ((2 * R)⁻¹) ^ d * Real.exp (-Real.sqrt d)
      ≤ (Real.exp (Real.sqrt d) * expWeight x₀ R z) * Real.exp (-Real.sqrt d) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
    _ = expWeight x₀ R z := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

lemma integral_expWeight_eq_one (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z = 1 := by
  have hshift : ∫ z : EuclideanSpace ℝ (Fin d), expWeight x₀ R z =
      ∫ z : EuclideanSpace ℝ (Fin d), expWeight 0 R z := by
    rw [← MeasureTheory.integral_add_left_eq_self (expWeight x₀ R) x₀]
    congr 1; ext z
    simp [expWeight, PiLp.add_apply, PiLp.zero_apply]
  rw [hshift]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (expWeight 0 R)]
  have hrew : (fun x : Fin d → ℝ ↦ expWeight 0 R (WithLp.toLp 2 x)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, expWeight1D R (x i) := by
    ext x; simp [expWeight, PiLp.zero_apply]
  rw [hrew, integral_fintype_prod_volume_eq_pow, integral_expWeight1D hR, one_pow]

lemma integrable_expWeight (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    Integrable (expWeight x₀ R) volume := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  have h0 : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, expWeight1D R (x i)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_expWeight1D hR
  have h1 : Integrable (expWeight (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (g := expWeight (0 : EuclideanSpace ℝ (Fin d)) R)).mp
    apply hcomp
    refine h0.congr (ae_of_all _ fun x ↦ ?_)
    simp [expWeight, PiLp.zero_apply]
  have h2 := h1.comp_sub_right x₀
  refine h2.congr (ae_of_all _ fun z ↦ ?_)
  simp [expWeight, PiLp.sub_apply, PiLp.zero_apply]

lemma memLp_two_expWeight (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    MemLp (expWeight x₀ R) 2 volume := by
  refine memLp_two_iff_integrable_sq (measurable_expWeight x₀ R).aestronglyMeasurable |>.mpr ?_
  refine ((integrable_expWeight x₀ hR).const_mul (((2 * R)⁻¹) ^ d)).mono'
    ((measurable_expWeight x₀ R).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (expWeight_le x₀ hR z) (expWeight_nonneg x₀ hR z)

lemma expWeight_mem_dirichletDomain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    expWeight x₀ R ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C_g, _, hg_all⟩ := exists_integral_min_sq_mul_radialProfile_le hadm
  obtain ⟨hg_int, _⟩ := hg_all R hR
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ min ((‖u‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖u‖
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    mul_nonneg (le_min (sq_nonneg _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hg_symm : ∀ u, g (-u) = g u := fun u ↦ by simp [g]
  have hg_m : Measurable g :=
    (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  let φ := expWeight x₀ R
  have hφ_int : Integrable φ volume := integrable_expWeight x₀ hR
  have hφ_nn : ∀ z, 0 ≤ φ z := expWeight_nonneg x₀ hR
  have hφ_m : Measurable φ := measurable_expWeight x₀ R
  let M₀ : ℝ := ((2 * R)⁻¹) ^ d
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let C_fac : ℝ := L₃ * M₀ * max (Real.exp (2 * Real.sqrt d) * (d : ℝ)) 1
  have h1_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.1 * g (q.1 - q.2)) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          φ q.1 * g (q.1 - q.2))
        (volume.prod volume) :=
      ((hφ_m.comp measurable_fst).mul
        (hg_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff hsm]
    refine ⟨ae_of_all _ fun x ↦ (hg_int.comp_sub_left x).const_mul (φ x), ?_⟩
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, ‖φ x * g (x - y)‖) =
        fun x ↦ φ x * ∫ u, g u := by
      ext x
      have hpt : (fun y ↦ ‖φ x * g (x - y)‖) = fun y ↦ φ x * g (x - y) :=
        funext fun y ↦ Real.norm_of_nonneg (mul_nonneg (hφ_nn x) (hg_nn _))
      rw [hpt, integral_const_mul, integral_sub_left_eq_self g volume x]
    rw [hinner]
    exact hφ_int.mul_const _
  have h2_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.2 * g (q.1 - q.2)) (volume.prod volume) :=
    h1_int.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]
      rw [show q.2 - q.1 = -(q.1 - q.2) by abel, hg_symm])
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      C_fac * (φ q.1 * g (q.1 - q.2) + φ q.2 * g (q.1 - q.2))) (volume.prod volume) :=
    (h1_int.add h2_int).const_mul C_fac
  refine ⟨hφ_m, ?_⟩
  rw [univ_prod_univ, integrableOn_univ]
  have hmeas_int : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) :=
    (((hφ_m.comp measurable_fst).sub (hφ_m.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
  refine hdom.mono' hmeas_int.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn)]
  have hj_nn : 0 ≤ stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ :=
    stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _
  have hJ_le : stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
      L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ :=
    mul_le_mul_of_nonneg_right (hκ.le_upper q.1 q.2) hj_nn
  have hsq_le : (φ q.1 - φ q.2) ^ 2 ≤
      M₀ * max (Real.exp (2 * Real.sqrt d) * (d : ℝ)) 1 *
        min ((‖q.1 - q.2‖ / R) ^ 2) 1 * (φ q.1 + φ q.2) := by
    by_cases hle : ‖q.1 - q.2‖ ≤ R
    · have hmin_eq : min ((‖q.1 - q.2‖ / R) ^ 2) 1 = (‖q.1 - q.2‖ / R) ^ 2 := by
        refine min_eq_left ?_
        have : ‖q.1 - q.2‖ / R ≤ 1 := (div_le_one hR).mpr hle
        nlinarith [div_nonneg (norm_nonneg (q.1 - q.2)) hR.le]
      rw [hmin_eq]
      have hexp_diff : ∀ a b : ℝ, 0 < a → 0 < b →
          |a - b| ≤ max a b * |Real.log a - Real.log b| := by
        intro a b ha hb
        wlog hba : b ≤ a generalizing a b
        · rw [abs_sub_comm, max_comm, abs_sub_comm (Real.log a)]
          exact this b a hb ha (le_of_not_ge hba)
        rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba),
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba))]
        have h1 : 1 - b / a ≤ Real.log (a / b) := by
          have := Real.log_le_sub_one_of_pos (div_pos hb ha)
          rw [Real.log_div hb.ne' ha.ne'] at this
          rw [Real.log_div ha.ne' hb.ne']; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 ha.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at h2
        rwa [Real.log_div ha.ne' hb.ne'] at h2
      have hdiff := hexp_diff (φ q.1) (φ q.2)
        (expWeight_pos x₀ hR q.1) (expWeight_pos x₀ hR q.2)
      have hlog := abs_log_expWeight_sub_le x₀ hR q.1 q.2
      have hmax_le : max (φ q.1) (φ q.2) ≤ Real.exp (Real.sqrt d) * min (φ q.1) (φ q.2) := by
        have h1 : φ q.1 ≤ Real.exp (Real.sqrt d) * φ q.2 :=
          (expWeight_le_mul_exp x₀ hR q.1 q.2).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
              rw [div_le_iff₀ hR]; exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg d)))
              (hφ_nn q.2))
        have h2 : φ q.2 ≤ Real.exp (Real.sqrt d) * φ q.1 := by
          rw [norm_sub_rev] at hle
          exact (expWeight_le_mul_exp x₀ hR q.2 q.1).trans
            (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
              rw [div_le_iff₀ hR]; exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg d)))
              (hφ_nn q.1))
        rcases le_total (φ q.1) (φ q.2) with h12 | h21
        · rw [max_eq_right h12, min_eq_left h12]; exact h2
        · rw [max_eq_left h21, min_eq_right h21]; exact h1
      have hmax_sq : max (φ q.1) (φ q.2) ^ 2 ≤
          M₀ * Real.exp (2 * Real.sqrt d) * (φ q.1 + φ q.2) := by
        have hleM : max (φ q.1) (φ q.2) ≤ M₀ :=
          max_le (expWeight_le x₀ hR q.1) (expWeight_le x₀ hR q.2)
        have hmin_le : min (φ q.1) (φ q.2) ≤ φ q.1 + φ q.2 := by
          linarith [min_le_left (φ q.1) (φ q.2), hφ_nn q.2]
        have he2 : Real.exp (Real.sqrt d) ≤ Real.exp (2 * Real.sqrt d) :=
          Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg d])
        calc max (φ q.1) (φ q.2) ^ 2
            = max (φ q.1) (φ q.2) * max (φ q.1) (φ q.2) := sq _
          _ ≤ M₀ * (Real.exp (Real.sqrt d) * min (φ q.1) (φ q.2)) :=
              mul_le_mul hleM hmax_le (le_trans (hφ_nn q.1) (le_max_left _ _)) hM₀_nn
          _ ≤ M₀ * (Real.exp (2 * Real.sqrt d) * (φ q.1 + φ q.2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul he2 hmin_le (le_min (hφ_nn q.1) (hφ_nn q.2)) (Real.exp_nonneg _))
                hM₀_nn
          _ = M₀ * Real.exp (2 * Real.sqrt d) * (φ q.1 + φ q.2) := by ring
      have hlog_sq : (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 ≤
          (d : ℝ) * (‖q.1 - q.2‖ / R) ^ 2 := by
        have h0 := pow_le_pow_left₀ (abs_nonneg _) hlog 2
        rw [sq_abs, mul_div_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at h0
        exact h0
      have hdiff_sq : (φ q.1 - φ q.2) ^ 2 ≤
          max (φ q.1) (φ q.2) ^ 2 * (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 := by
        have h0 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rwa [sq_abs, mul_pow, sq_abs] at h0
      calc (φ q.1 - φ q.2) ^ 2
          ≤ (M₀ * Real.exp (2 * Real.sqrt d) * (φ q.1 + φ q.2)) *
              ((d : ℝ) * (‖q.1 - q.2‖ / R) ^ 2) :=
            hdiff_sq.trans (mul_le_mul hmax_sq hlog_sq (sq_nonneg _)
              (mul_nonneg (mul_nonneg hM₀_nn (Real.exp_nonneg _))
                (add_nonneg (hφ_nn q.1) (hφ_nn q.2))))
        _ = M₀ * (Real.exp (2 * Real.sqrt d) * (d : ℝ)) * (‖q.1 - q.2‖ / R) ^ 2 *
              (φ q.1 + φ q.2) := by ring
        _ ≤ M₀ * max (Real.exp (2 * Real.sqrt d) * (d : ℝ)) 1 * (‖q.1 - q.2‖ / R) ^ 2 *
              (φ q.1 + φ q.2) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hM₀_nn) (sq_nonneg _))
              (add_nonneg (hφ_nn q.1) (hφ_nn q.2))
    · push Not at hle
      have hmin_eq : min ((‖q.1 - q.2‖ / R) ^ 2) 1 = 1 := by
        refine min_eq_right ?_
        have : 1 ≤ ‖q.1 - q.2‖ / R := (one_le_div hR).mpr hle.le
        nlinarith
      rw [hmin_eq, mul_one]
      have h1 : (φ q.1 - φ q.2) ^ 2 ≤ φ q.1 ^ 2 + φ q.2 ^ 2 := by
        nlinarith [mul_nonneg (hφ_nn q.1) (hφ_nn q.2)]
      have h2 : φ q.1 ^ 2 + φ q.2 ^ 2 ≤ M₀ * (φ q.1 + φ q.2) := by
        nlinarith [expWeight_le x₀ hR q.1, expWeight_le x₀ hR q.2, hφ_nn q.1, hφ_nn q.2]
      calc (φ q.1 - φ q.2) ^ 2
          ≤ M₀ * 1 * (φ q.1 + φ q.2) := by linarith
        _ ≤ M₀ * max (Real.exp (2 * Real.sqrt d) * (d : ℝ)) 1 * (φ q.1 + φ q.2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hM₀_nn)
              (add_nonneg (hφ_nn q.1) (hφ_nn q.2))
  calc (φ q.1 - φ q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
      ≤ (M₀ * max (Real.exp (2 * Real.sqrt d) * (d : ℝ)) 1 *
          min ((‖q.1 - q.2‖ / R) ^ 2) 1 * (φ q.1 + φ q.2)) *
          (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
        mul_le_mul hsq_le hJ_le hJ_nn
          (mul_nonneg (mul_nonneg (mul_nonneg hM₀_nn (le_trans zero_le_one (le_max_right _ _)))
            (le_min (sq_nonneg _) zero_le_one)) (add_nonneg (hφ_nn q.1) (hφ_nn q.2)))
    _ = C_fac * (φ q.1 * g (q.1 - q.2) + φ q.2 * g (q.1 - q.2)) := by
        dsimp only [C_fac, g]; ring

/-- Elementary bound $(\sqrt{a} - \sqrt{b})^2 \le \frac{1}{4}\max(a, b)(\log a - \log b)^2$ for
$a, b > 0$. -/
private lemma sq_sqrt_sub_le_max_mul_sq_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤
      (1 / 4 : ℝ) * max a b * (Real.log a - Real.log b) ^ 2 := by
  wlog hba : b ≤ a generalizing a b
  · rw [show (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt b - Real.sqrt a) ^ 2 by ring,
      max_comm, show (Real.log a - Real.log b) ^ 2 = (Real.log b - Real.log a) ^ 2 by ring]
    exact this hb ha (le_of_not_ge hba)
  rw [max_eq_left hba]
  have h1 : 1 - Real.sqrt b / Real.sqrt a ≤ (1 / 2 : ℝ) * (Real.log a - Real.log b) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha))
    rw [Real.log_div (Real.sqrt_pos.mpr hb).ne' (Real.sqrt_pos.mpr ha).ne',
      Real.log_sqrt hb.le, Real.log_sqrt ha.le] at hlog
    linarith
  have h2 : 0 ≤ Real.sqrt a - Real.sqrt b := sub_nonneg.mpr (Real.sqrt_le_sqrt hba)
  have h3 : Real.sqrt a - Real.sqrt b ≤
      (1 / 2 : ℝ) * Real.sqrt a * (Real.log a - Real.log b) := by
    have hm := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg a)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne'] at hm
    linarith
  have hsq := pow_le_pow_left₀ h2 h3 2
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt ha.le]; ring

/-- Uniform scale-invariant $O(\Phi_{\beta, \alpha}(R)^{-1})$ upper bound on the
Nash–Fabes–Stroock weight-perturbation error integral for `expWeight x₀ R`. -/
theorem expWeight_error_integral_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_err > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      let φ := expWeight x₀ R
      let E : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
        (if ‖q.1 - q.2‖ ≤ R then
          (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) *
              (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
            (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2
        else φ q.1 + φ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
      Integrable E (volume.prod volume) ∧
        ∫ q, E q ∂(volume.prod volume) ≤ C_err / stableLikeScale β α R := by
  obtain ⟨L₃, L₄, r₀, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃_pos : 0 < L₃ := hκ.L₃_pos
  obtain ⟨C_g, hCg_pos, hg_all⟩ := exists_integral_min_sq_mul_radialProfile_le hadm
  let C_w : ℝ := max ((d : ℝ) * (1 + Real.exp (Real.sqrt d))) 1
  have hCw_pos : 0 < C_w := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_err : ℝ := 2 * L₃ * C_w * C_g
  refine ⟨C_err, by positivity, fun x₀ {R} hR ↦ ?_⟩
  obtain ⟨hg_int, hg_bd⟩ := hg_all R hR
  let φ := expWeight x₀ R
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ↦ min ((‖u‖ / R) ^ 2) 1 * stableLikeRadialProfile β d α ψ ‖u‖
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    mul_nonneg (le_min (sq_nonneg _) zero_le_one)
      (stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _)
  have hg_symm : ∀ u, g (-u) = g u := fun u ↦ by simp [g]
  have hg_m : Measurable g :=
    (((continuous_norm.div_const R).pow 2).min continuous_const).measurable.mul
      ((measurable_stableLikeRadialProfile d α hadm.hasTemperingProfile).comp
        continuous_norm.measurable)
  have hφ_int : Integrable φ volume := integrable_expWeight x₀ hR
  have hφ_nn : ∀ z, 0 ≤ φ z := expWeight_nonneg x₀ hR
  have hφ_m : Measurable φ := measurable_expWeight x₀ R
  have h1_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.1 * g (q.1 - q.2)) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          φ q.1 * g (q.1 - q.2))
        (volume.prod volume) :=
      ((hφ_m.comp measurable_fst).mul
        (hg_m.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff hsm]
    refine ⟨ae_of_all _ fun x ↦ (hg_int.comp_sub_left x).const_mul (φ x), ?_⟩
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, ‖φ x * g (x - y)‖) =
        fun x ↦ φ x * ∫ u, g u := by
      ext x
      have hpt : (fun y ↦ ‖φ x * g (x - y)‖) = fun y ↦ φ x * g (x - y) :=
        funext fun y ↦ Real.norm_of_nonneg (mul_nonneg (hφ_nn x) (hg_nn _))
      rw [hpt, integral_const_mul, integral_sub_left_eq_self g volume x]
    rw [hinner]
    exact hφ_int.mul_const _
  have h2_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.2 * g (q.1 - q.2)) (volume.prod volume) :=
    h1_int.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]
      rw [show q.2 - q.1 = -(q.1 - q.2) by abel, hg_symm])
  let E : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (if ‖q.1 - q.2‖ ≤ R then
      (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) * (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
        (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2
    else φ q.1 + φ q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2
  have hE_m : Measurable E := by
    have hset : MeasurableSet
        {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖q.1 - q.2‖ ≤ R} :=
      (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) * (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
          (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2) :=
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp
        ((hφ_m.comp measurable_fst).mul (hφ_m.comp measurable_snd)))).mul
        (((Real.measurable_log.comp (hφ_m.comp measurable_fst)).sub
          (Real.measurable_log.comp (hφ_m.comp measurable_snd))).pow_const 2)).add
        (((Real.continuous_sqrt.measurable.comp (hφ_m.comp measurable_fst)).sub
          (Real.continuous_sqrt.measurable.comp (hφ_m.comp measurable_snd))).pow_const 2)
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ q.1 + φ q.2) :=
      (hφ_m.comp measurable_fst).add (hφ_m.comp measurable_snd)
    exact (Measurable.ite hset h1 h2).mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff)
  have hE_nn : ∀ q, 0 ≤ E q := fun q ↦ by
    dsimp only [E]
    refine mul_nonneg ?_
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff _ _)
    split_ifs
    · positivity
    · exact add_nonneg (hφ_nn q.1) (hφ_nn q.2)
  have hE_le : ∀ q, E q ≤ L₃ * C_w * (φ q.1 * g (q.1 - q.2) + φ q.2 * g (q.1 - q.2)) := by
    intro q
    have hj_nn : 0 ≤ stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ :=
      stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile _
    have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff q.1 q.2
    have hJ_le : stableLikeJumpKernel β α ψ κ q.1 q.2 ≤
        L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖ :=
      mul_le_mul_of_nonneg_right (hκ.le_upper q.1 q.2) hj_nn
    have hpref : (if ‖q.1 - q.2‖ ≤ R then
        (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) * (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
          (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2
      else φ q.1 + φ q.2) ≤
        C_w * min ((‖q.1 - q.2‖ / R) ^ 2) 1 * (φ q.1 + φ q.2) := by
      by_cases hle : ‖q.1 - q.2‖ ≤ R
      · simp only [hle, ↓reduceIte]
        have hmin_eq : min ((‖q.1 - q.2‖ / R) ^ 2) 1 = (‖q.1 - q.2‖ / R) ^ 2 := by
          refine min_eq_left ?_
          have : ‖q.1 - q.2‖ / R ≤ 1 := (div_le_one hR).mpr hle
          nlinarith [div_nonneg (norm_nonneg (q.1 - q.2)) hR.le]
        rw [hmin_eq]
        have ham : Real.sqrt (φ q.1 * φ q.2) ≤ φ q.1 + φ q.2 := by
          have h1 : Real.sqrt (φ q.1 * φ q.2) ≤ (φ q.1 + φ q.2) / 2 := by
            have hsq : Real.sqrt (φ q.1 * φ q.2) ^ 2 ≤ ((φ q.1 + φ q.2) / 2) ^ 2 := by
              rw [Real.sq_sqrt (mul_nonneg (hφ_nn q.1) (hφ_nn q.2))]
              nlinarith [sq_nonneg (φ q.1 - φ q.2)]
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (Real.sqrt_nonneg _),
              Real.sqrt_sq (by linarith [hφ_nn q.1, hφ_nn q.2])] at this
          linarith [hφ_nn q.1, hφ_nn q.2]
        have hmax_le : max (φ q.1) (φ q.2) ≤ Real.exp (Real.sqrt d) * (φ q.1 + φ q.2) := by
          have hle1 : max (φ q.1) (φ q.2) ≤ φ q.1 + φ q.2 :=
            max_le (by linarith [hφ_nn q.2]) (by linarith [hφ_nn q.1])
          exact hle1.trans (le_mul_of_one_le_left (add_nonneg (hφ_nn q.1) (hφ_nn q.2))
            (Real.one_le_exp (Real.sqrt_nonneg d)))
        have hlog_sq : (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 ≤
            (d : ℝ) * (‖q.1 - q.2‖ / R) ^ 2 := by
          have h0 := pow_le_pow_left₀ (abs_nonneg _) (abs_log_expWeight_sub_le x₀ hR q.1 q.2) 2
          rwa [sq_abs, mul_div_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at h0
        have hsq_rt := sq_sqrt_sub_le_max_mul_sq_log_sub
          (expWeight_pos x₀ hR q.1) (expWeight_pos x₀ hR q.2)
        have hsum_le : (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) *
              (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
              (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2 ≤
            (1 / 4 : ℝ) * (1 + Real.exp (Real.sqrt d)) * (φ q.1 + φ q.2) *
              (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 := by
          have h1 : (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) *
                (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 ≤
              (1 / 4 : ℝ) * (φ q.1 + φ q.2) * (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ham (by positivity)) (sq_nonneg _)
          have h2 : (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2 ≤
              (1 / 4 : ℝ) * (Real.exp (Real.sqrt d) * (φ q.1 + φ q.2)) *
                (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 :=
            hsq_rt.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (sq_nonneg _))
          linarith
        calc (1 / 4 : ℝ) * Real.sqrt (φ q.1 * φ q.2) *
              (Real.log (φ q.1) - Real.log (φ q.2)) ^ 2 +
              (Real.sqrt (φ q.1) - Real.sqrt (φ q.2)) ^ 2
            ≤ (1 / 4 : ℝ) * (1 + Real.exp (Real.sqrt d)) * (φ q.1 + φ q.2) *
                ((d : ℝ) * (‖q.1 - q.2‖ / R) ^ 2) :=
              hsum_le.trans (mul_le_mul_of_nonneg_left hlog_sq
                (mul_nonneg (mul_nonneg (by positivity) (by positivity))
                  (add_nonneg (hφ_nn q.1) (hφ_nn q.2))))
          _ ≤ ((d : ℝ) * (1 + Real.exp (Real.sqrt d))) * (‖q.1 - q.2‖ / R) ^ 2 *
                (φ q.1 + φ q.2) := by
              have hnn : 0 ≤ (d : ℝ) * (1 + Real.exp (Real.sqrt d)) *
                  (‖q.1 - q.2‖ / R) ^ 2 * (φ q.1 + φ q.2) :=
                mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by positivity))
                  (sq_nonneg _)) (add_nonneg (hφ_nn q.1) (hφ_nn q.2))
              linarith
          _ ≤ C_w * (‖q.1 - q.2‖ / R) ^ 2 * (φ q.1 + φ q.2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
                (add_nonneg (hφ_nn q.1) (hφ_nn q.2))
      · simp only [hle, ↓reduceIte]
        push Not at hle
        have hmin_eq : min ((‖q.1 - q.2‖ / R) ^ 2) 1 = 1 := by
          refine min_eq_right ?_
          have : 1 ≤ ‖q.1 - q.2‖ / R := (one_le_div hR).mpr hle.le
          nlinarith
        rw [hmin_eq, mul_one]
        exact le_mul_of_one_le_left (add_nonneg (hφ_nn q.1) (hφ_nn q.2)) (le_max_right _ _)
    dsimp only [E]
    calc _ ≤ (C_w * min ((‖q.1 - q.2‖ / R) ^ 2) 1 * (φ q.1 + φ q.2)) *
              (L₃ * stableLikeRadialProfile β d α ψ ‖q.1 - q.2‖) :=
          mul_le_mul hpref hJ_le hJ_nn
            (mul_nonneg (mul_nonneg hCw_pos.le (le_min (sq_nonneg _) zero_le_one))
              (add_nonneg (hφ_nn q.1) (hφ_nn q.2)))
      _ = L₃ * C_w * (φ q.1 * g (q.1 - q.2) + φ q.2 * g (q.1 - q.2)) := by dsimp only [g]; ring
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      L₃ * C_w * (φ q.1 * g (q.1 - q.2) + φ q.2 * g (q.1 - q.2))) (volume.prod volume) :=
    (h1_int.add h2_int).const_mul (L₃ * C_w)
  have hE_int : Integrable E (volume.prod volume) :=
    hdom.mono' hE_m.aestronglyMeasurable (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (hE_nn q)]; exact hE_le q)
  refine ⟨hE_int, ?_⟩
  have hI1 : ∫ q, φ q.1 * g (q.1 - q.2) ∂(volume.prod volume) = ∫ u, g u := by
    rw [integral_prod _ h1_int]
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, φ x * g (x - y)) =
        fun x ↦ φ x * ∫ u, g u := by
      ext x; rw [integral_const_mul, integral_sub_left_eq_self g volume x]
    rw [hinner, integral_mul_const, integral_expWeight_eq_one x₀ hR, one_mul]
  have hI2 : ∫ q, φ q.2 * g (q.1 - q.2) ∂(volume.prod volume) = ∫ u, g u := by
    rw [integral_prod_symm _ h2_int]
    have hinner : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x, φ y * g (x - y)) =
        fun y ↦ φ y * ∫ u, g u := by
      ext y
      rw [integral_const_mul]
      congr 1
      exact MeasureTheory.integral_sub_right_eq_self g y
    rw [hinner, integral_mul_const, integral_expWeight_eq_one x₀ hR, one_mul]
  calc ∫ q, E q ∂(volume.prod volume)
      ≤ ∫ q, L₃ * C_w * (φ q.1 * g (q.1 - q.2) + φ q.2 * g (q.1 - q.2))
          ∂(volume.prod volume) := integral_mono hE_int hdom hE_le
    _ = L₃ * C_w * (2 * ∫ u, g u) := by
        rw [integral_const_mul, integral_add h1_int h2_int, hI1, hI2]; ring
    _ ≤ L₃ * C_w * (2 * (C_g / stableLikeScale β α R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_bd zero_le_two)
          (mul_nonneg hL₃_pos.le hCw_pos.le)
    _ = C_err / stableLikeScale β α R := by dsimp only [C_err]; ring

end ExpWeight

/-! ### 2. One-Dimensional Discrete Exponential Poincaré Inequality -/

section Poincare1D

private lemma setIntegral_comp_add_right_real (f : ℝ → ℝ) (s : Set ℝ) (c : ℝ) :
    ∫ u in s, f (u + c) = ∫ x in (fun x : ℝ ↦ x - c) ⁻¹' s, f x := by
  have hm : MeasurableEmbedding (fun u : ℝ ↦ u + c) :=
    (Homeomorph.addRight c).measurableEmbedding
  have h := hm.setIntegral_map (μ := volume) f ((fun x : ℝ ↦ x - c) ⁻¹' s)
  rw [(measurePreserving_add_right (volume : Measure ℝ) c).map_eq] at h
  have hpre : (fun u : ℝ ↦ u + c) ⁻¹' ((fun x : ℝ ↦ x - c) ⁻¹' s) = s := by
    ext u; simp
  rw [hpre] at h; exact h.symm

private lemma integrableOn_comp_sub_right_real {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s volume) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ f (x - c)) ((fun x : ℝ ↦ x - c) ⁻¹' s) volume := by
  have hm : MeasurableEmbedding (fun x : ℝ ↦ x - c) :=
    (Homeomorph.subRight c).measurableEmbedding
  have h := (hm.integrableOn_map_iff (μ := volume) (f := f) (s := s)).mp
  rw [(measurePreserving_sub_right (volume : Measure ℝ) c).map_eq] at h
  exact h hf

private lemma setIntegral_comp_neg_real (f : ℝ → ℝ) (s : Set ℝ) :
    ∫ u in s, f (-u) = ∫ x in Neg.neg ⁻¹' s, f x := by
  have hm : MeasurableEmbedding (fun u : ℝ ↦ -u) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have h := hm.setIntegral_map (μ := volume) f (Neg.neg ⁻¹' s)
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h
  have hpre : (fun u : ℝ ↦ -u) ⁻¹' (Neg.neg ⁻¹' s) = s := by
    ext u; simp
  rw [hpre] at h; exact h.symm

/-- Elementary bound $1 - e^{-x} \ge x / 2$ for $x \in [0, 1]$. -/
private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 ≤ (1 - x / 2) * Real.exp x := by
    have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hnn : 0 ≤ 1 - x / 2 := by linarith
    have h2 : (1 - x / 2) * (1 + x) ≤ (1 - x / 2) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp hnn
    nlinarith [sq_nonneg x]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-x))
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  linarith

/-- One-sided discrete exponential Poincaré bound on $[0, \infty)$: decomposing $t \ge 0$ by
$r_h(t) = t - \lfloor t / h \rfloor h \in [0, h)$ gives a weighted telescoping bound against the
single-step shift $u \mapsto u - h$. -/
private lemma poincare_1d_nonneg_tail {R h M : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R)
    {g : ℝ → ℝ} (hg_m : Measurable g) (hg_bd : ∀ t, |g t| ≤ M) :
    let rem : ℝ → ℝ := fun t ↦ t - (Nat.floor (t / h) : ℝ) * h
    ∫ t in Ici (0 : ℝ), expWeight1D R t * (g t - g (rem t)) ^ 2 ≤
      16 * (R / h) ^ 2 * ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 := by
  intro rem
  have hM : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hg_bd 0)
  have hq_pos : 0 < h / (2 * R) := by positivity
  have hq_le1 : h / (2 * R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  let q : ℝ := Real.exp (-(h / (2 * R)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mq_ge : h / (4 * R) ≤ 1 - q := by
    have h0 := one_sub_exp_neg_ge_half hq_pos.le hq_le1
    have hdiv : h / (2 * R) / 2 = h / (4 * R) := by ring
    linarith
  have hinv_1mq : (1 - q)⁻¹ ≤ 4 * R / h := by
    have hpos : 0 < h / (4 * R) := by positivity
    have h1 := inv_anti₀ hpos h1mq_ge
    rwa [inv_div] at h1
  have htsum_q : ∑' k : ℕ, q ^ k = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0.le hq_lt1
  -- Pointwise weighted Cauchy-Schwarz telescoping on `[0, ∞)`
  have hpt : ∀ t ∈ Ici (0 : ℝ),
      expWeight1D R t * (g t - g (rem t)) ^ 2 ≤
        (1 - q)⁻¹ * ∑' k : ℕ, (Ici (((k : ℝ) + 1) * h)).indicator
          (fun s ↦ expWeight1D R s * Real.exp ((k : ℝ) * h / (2 * R)) *
            (g (s - (k : ℝ) * h) - g (s - ((k : ℝ) + 1) * h)) ^ 2) t := by
    intro t ht
    set n : ℕ := Nat.floor (t / h)
    have htele : g t - g (rem t) =
        ∑ k ∈ Finset.range n, (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)) := by
      have hsum := Finset.sum_range_sub' (fun k : ℕ ↦ g (t - (k : ℝ) * h)) n
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one] at hsum
      exact hsum.symm
    have hcs : (g t - g (rem t)) ^ 2 ≤
        (∑ k ∈ Finset.range n, q ^ k) *
          ∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * h / (2 * R)) *
            (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)) ^ 2 := by
      rw [htele]
      have h0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
        (fun k ↦ Real.exp (-((k : ℝ) * h / (4 * R))))
        (fun k ↦ Real.exp ((k : ℝ) * h / (4 * R)) *
          (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)))
      have hlhs : ∑ k ∈ Finset.range n,
            Real.exp (-((k : ℝ) * h / (4 * R))) *
              (Real.exp ((k : ℝ) * h / (4 * R)) *
                (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h))) =
          ∑ k ∈ Finset.range n, (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hlhs] at h0
      refine h0.trans_eq ?_
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hgeom_le : ∑ k ∈ Finset.range n, q ^ k ≤ (1 - q)⁻¹ := by
      rw [← htsum_q]
      exact Summable.sum_le_tsum (Finset.range n) (fun k _ ↦ pow_nonneg hq0.le k)
        (summable_geometric_of_lt_one hq0.le hq_lt1)
    have hfin_eq : ∑ k ∈ Finset.range n, expWeight1D R t * Real.exp ((k : ℝ) * h / (2 * R)) *
          (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)) ^ 2 =
        ∑' k : ℕ, (Ici (((k : ℝ) + 1) * h)).indicator
          (fun s ↦ expWeight1D R s * Real.exp ((k : ℝ) * h / (2 * R)) *
            (g (s - (k : ℝ) * h) - g (s - ((k : ℝ) + 1) * h)) ^ 2) t := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hmem : t ∈ Ici (((k : ℝ) + 1) * h) := by
          rw [mem_Ici, ← le_div_iff₀ hh]
          have h1 : (k + 1 : ℕ) ≤ n := hk
          have h2 : ((k + 1 : ℕ) : ℝ) ≤ t / h :=
            (Nat.cast_le.mpr h1).trans (Nat.floor_le (div_nonneg ht hh.le))
          simpa [Nat.cast_add, Nat.cast_one] using h2
        rw [Set.indicator_of_mem hmem]
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        have hnot : t ∉ Ici (((k : ℝ) + 1) * h) := by
          rw [mem_Ici, not_le]
          have h1 : t / h < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
          have h2 : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          have h3 : t / h < (k : ℝ) + 1 := by linarith
          exact (div_lt_iff₀ hh).mp h3
        rw [Set.indicator_of_notMem hnot]
    calc expWeight1D R t * (g t - g (rem t)) ^ 2
        ≤ expWeight1D R t * ((1 - q)⁻¹ *
            ∑ k ∈ Finset.range n, Real.exp ((k : ℝ) * h / (2 * R)) *
              (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (expWeight1D_nonneg hR t)
          exact mul_le_mul_of_nonneg_right hgeom_le
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      _ = (1 - q)⁻¹ * ∑ k ∈ Finset.range n,
            expWeight1D R t * Real.exp ((k : ℝ) * h / (2 * R)) *
              (g (t - (k : ℝ) * h) - g (t - ((k : ℝ) + 1) * h)) ^ 2 := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := by rw [hfin_eq]
  -- Evaluate each k-th term via shift `u = s - k * h`
  let F : ℕ → ℝ → ℝ := fun k s ↦
    (Ici (((k : ℝ) + 1) * h)).indicator
      (fun s ↦ expWeight1D R s * Real.exp ((k : ℝ) * h / (2 * R)) *
        (g (s - (k : ℝ) * h) - g (s - ((k : ℝ) + 1) * h)) ^ 2) s
  have hF_nn : ∀ k s, 0 ≤ F k s := fun k s ↦
    Set.indicator_nonneg (fun u _ ↦
      mul_nonneg (mul_nonneg (expWeight1D_nonneg hR u) (Real.exp_nonneg _)) (sq_nonneg _)) s
  have hbase_int : IntegrableOn (fun u : ℝ ↦ expWeight1D R u * (g u - g (u - h)) ^ 2)
      (Ici h) volume := by
    have hm : Measurable (fun u : ℝ ↦ expWeight1D R u * (g u - g (u - h)) ^ 2) :=
      (measurable_expWeight1D R).mul
        ((hg_m.sub (hg_m.comp (measurable_id.sub_const h))).pow_const 2)
    refine ((integrable_expWeight1D hR).integrableOn.const_mul (4 * M ^ 2)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight1D_nonneg hR u) (sq_nonneg _))]
    have hdiff : (g u - g (u - h)) ^ 2 ≤ 4 * M ^ 2 := by
      have hab : |g u - g (u - h)| ≤ 2 * M := by
        calc |g u - g (u - h)| ≤ |g u| + |g (u - h)| := abs_sub _ _
          _ ≤ M + M := add_le_add (hg_bd u) (hg_bd (u - h))
          _ = 2 * M := by ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rwa [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    calc expWeight1D R u * (g u - g (u - h)) ^ 2
        ≤ expWeight1D R u * (4 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff (expWeight1D_nonneg hR u)
      _ = 4 * M ^ 2 * expWeight1D R u := mul_comm _ _
  have hF_eval : ∀ k : ℕ, IntegrableOn (F k) (Ici (0 : ℝ)) volume ∧
      ∫ s in Ici (0 : ℝ), F k s =
        q ^ k * ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 := by
    intro k
    have hshift_eq : ∀ u ∈ Ici h,
        expWeight1D R (u + (k : ℝ) * h) * Real.exp ((k : ℝ) * h / (2 * R)) *
          (g (u + (k : ℝ) * h - (k : ℝ) * h) -
            g (u + (k : ℝ) * h - ((k : ℝ) + 1) * h)) ^ 2 =
        q ^ k * (expWeight1D R u * (g u - g (u - h)) ^ 2) := by
      intro u hu
      have hu0 : 0 ≤ u := hh.le.trans hu
      have huk0 : 0 ≤ u + (k : ℝ) * h := by positivity
      dsimp only [expWeight1D, q]
      rw [abs_of_nonneg huk0, abs_of_nonneg hu0, add_sub_cancel_right,
        show u + (k : ℝ) * h - ((k : ℝ) + 1) * h = u - h by ring,
        ← Real.exp_nat_mul]
      have hexp : Real.exp (-(u + (k : ℝ) * h) / R) * Real.exp ((k : ℝ) * h / (2 * R)) =
          Real.exp ((k : ℝ) * -(h / (2 * R))) * Real.exp (-u / R) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (2 * R)⁻¹ * Real.exp (-(u + (k : ℝ) * h) / R) * Real.exp ((k : ℝ) * h / (2 * R)) *
            (g u - g (u - h)) ^ 2
          = (2 * R)⁻¹ * (Real.exp (-(u + (k : ℝ) * h) / R) *
              Real.exp ((k : ℝ) * h / (2 * R))) * (g u - g (u - h)) ^ 2 := by ring
        _ = (2 * R)⁻¹ * (Real.exp ((k : ℝ) * -(h / (2 * R))) * Real.exp (-u / R)) *
              (g u - g (u - h)) ^ 2 := by rw [hexp]
        _ = _ := by ring
    have hsub : Ici (((k : ℝ) + 1) * h) ⊆ Ici (0 : ℝ) :=
      Ici_subset_Ici.mpr (by positivity)
    have hpre : (fun s : ℝ ↦ s - (k : ℝ) * h) ⁻¹' Ici h = Ici (((k : ℝ) + 1) * h) := by
      ext s; simp only [mem_preimage, mem_Ici]; constructor <;> intro hs <;> linarith
    have hcomp_int : IntegrableOn
        (fun s ↦ expWeight1D R s * Real.exp ((k : ℝ) * h / (2 * R)) *
          (g (s - (k : ℝ) * h) - g (s - ((k : ℝ) + 1) * h)) ^ 2)
        (Ici (((k : ℝ) + 1) * h)) volume := by
      have h1 : IntegrableOn (fun u ↦ q ^ k * (expWeight1D R u * (g u - g (u - h)) ^ 2))
          (Ici h) volume := hbase_int.const_mul (q ^ k)
      have h2 := IntegrableOn.congr_fun h1 (fun u hu ↦ (hshift_eq u hu).symm) measurableSet_Ici
      have h3 := integrableOn_comp_sub_right_real h2 ((k : ℝ) * h)
      rw [hpre] at h3
      refine IntegrableOn.congr_fun h3 (fun s _ ↦ ?_) measurableSet_Ici
      simp only [sub_add_cancel]
    have hFk_int : IntegrableOn (F k) (Ici (0 : ℝ)) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ici, inter_eq_left.mpr hsub]
      exact hcomp_int
    refine ⟨hFk_int, ?_⟩
    rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr hsub]
    have htr : ∫ s in Ici (((k : ℝ) + 1) * h),
          expWeight1D R s * Real.exp ((k : ℝ) * h / (2 * R)) *
            (g (s - (k : ℝ) * h) - g (s - ((k : ℝ) + 1) * h)) ^ 2 =
        ∫ u in Ici h,
          expWeight1D R (u + (k : ℝ) * h) * Real.exp ((k : ℝ) * h / (2 * R)) *
            (g (u + (k : ℝ) * h - (k : ℝ) * h) -
              g (u + (k : ℝ) * h - ((k : ℝ) + 1) * h)) ^ 2 := by
      have h1 := setIntegral_comp_add_right_real
        (fun s ↦ expWeight1D R s * Real.exp ((k : ℝ) * h / (2 * R)) *
          (g (s - (k : ℝ) * h) - g (s - ((k : ℝ) + 1) * h)) ^ 2) (Ici h) ((k : ℝ) * h)
      rw [hpre] at h1
      exact h1.symm
    rw [htr, setIntegral_congr_fun measurableSet_Ici hshift_eq, integral_const_mul]
  -- Swap `∫` and `∑'` via `integral_tsum_of_summable_integral_norm`
  have hsumm_norm : Summable (fun k : ℕ ↦ ∫ s in Ici (0 : ℝ), ‖F k s‖) := by
    have heq : (fun k : ℕ ↦ ∫ s in Ici (0 : ℝ), ‖F k s‖) =
        fun k ↦ q ^ k * ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 := by
      ext k
      have hnn : ∀ s, ‖F k s‖ = F k s := fun s ↦ Real.norm_of_nonneg (hF_nn k s)
      simp_rw [hnn]
      exact (hF_eval k).2
    rw [heq]
    exact (summable_geometric_of_lt_one hq0.le hq_lt1).mul_right _
  have hF_fin : ∀ s ∈ Ici (0 : ℝ),
      ∑' k : ℕ, F k s = ∑ k ∈ Finset.range (Nat.floor (s / h)), F k s := by
    intro s _
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hnot : s ∉ Ici (((k : ℝ) + 1) * h) := by
      rw [mem_Ici, not_le]
      have h1 : s / h < (Nat.floor (s / h) : ℝ) + 1 := Nat.lt_floor_add_one (s / h)
      have h2 : (Nat.floor (s / h) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      exact (div_lt_iff₀ hh).mp (by linarith)
    exact Set.indicator_of_notMem hnot _
  have htsum_int : IntegrableOn (fun s ↦ ∑' k : ℕ, F k s) (Ici (0 : ℝ)) volume := by
    have hmeas : AEStronglyMeasurable (fun s ↦ ∑' k : ℕ, F k s)
        (volume.restrict (Ici (0 : ℝ))) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N)
          fun k _ ↦ (hF_eval k).1.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor (s / h)) fun N hN ↦ ?_
      rw [Finset.sum_apply, hF_fin s hs]
      refine (Finset.sum_subset (f := fun k ↦ F k s)
        (Finset.range_mono hN) fun k _ hk ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hk
      have hnot : s ∉ Ici (((k : ℝ) + 1) * h) := by
        rw [mem_Ici, not_le]
        have h1 : s / h < (Nat.floor (s / h) : ℝ) + 1 := Nat.lt_floor_add_one (s / h)
        have h2 : (Nat.floor (s / h) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        exact (div_lt_iff₀ hh).mp (by linarith)
      exact Set.indicator_of_notMem hnot _
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hle_lint : ∫⁻ s in Ici (0 : ℝ), ‖∑' k : ℕ, F k s‖ₑ ≤
        ∫⁻ s in Ici (0 : ℝ), ∑' k : ℕ, ‖F k s‖ₑ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
      rw [hF_fin s hs]
      exact (eNorm_sum_le _ _).trans (sum_le_tsum _)
    have htsum_lt : ∑' k : ℕ, ∫⁻ s in Ici (0 : ℝ), ‖F k s‖ₑ < ∞ := by
      have hterm : ∀ k : ℕ, ∫⁻ s in Ici (0 : ℝ), ‖F k s‖ₑ =
          ENNReal.ofReal (∫ s in Ici (0 : ℝ), ‖F k s‖) := fun k ↦
        (ofReal_integral_norm_eq_lintegral_eNorm (hF_eval k).1).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hsumm_norm]
      exact ENNReal.ofReal_lt_top
    rw [lintegral_tsum (fun k ↦ (hF_eval k).1.aestronglyMeasurable.eNorm)] at hle_lint
    exact lt_of_le_of_lt hle_lint htsum_lt
  have htsum_eq : ∫ s in Ici (0 : ℝ), ∑' k : ℕ, F k s =
      (1 - q)⁻¹ * ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 := by
    rw [← integral_tsum_of_summable_integral_norm (fun k ↦ (hF_eval k).1) hsumm_norm]
    simp_rw [(hF_eval _).2, tsum_mul_right, htsum_q]
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ expWeight1D R t * (g t - g (rem t)) ^ 2)
      (Ici (0 : ℝ)) volume := by
    have hfl_m : Measurable (fun t : ℝ ↦ (Nat.floor (t / h) : ℝ)) :=
      measurable_from_top.comp (Nat.measurable_floor.comp (measurable_id.div_const h))
    have hrem_m : Measurable rem := measurable_id.sub (hfl_m.mul_const h)
    have hm : Measurable (fun t : ℝ ↦ expWeight1D R t * (g t - g (rem t)) ^ 2) :=
      (measurable_expWeight1D R).mul ((hg_m.sub (hg_m.comp hrem_m)).pow_const 2)
    refine ((integrable_expWeight1D hR).integrableOn.const_mul (4 * M ^ 2)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _))]
    have hab : |g t - g (rem t)| ≤ 2 * M := by
      calc |g t - g (rem t)| ≤ |g t| + |g (rem t)| := abs_sub _ _
        _ ≤ M + M := add_le_add (hg_bd t) (hg_bd (rem t))
        _ = 2 * M := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    calc expWeight1D R t * (g t - g (rem t)) ^ 2
        ≤ expWeight1D R t * (4 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (expWeight1D_nonneg hR t)
      _ = 4 * M ^ 2 * expWeight1D R t := mul_comm _ _
  have hmono := setIntegral_mono_on hlhs_int (htsum_int.const_mul (1 - q)⁻¹)
    measurableSet_Ici hpt
  rw [integral_const_mul, htsum_eq] at hmono
  have hsq_inv : (1 - q)⁻¹ * (1 - q)⁻¹ ≤ 16 * (R / h) ^ 2 := by
    have h1 := mul_le_mul hinv_1mq hinv_1mq (inv_nonneg.mpr (by linarith)) (by positivity)
    refine h1.trans_eq ?_; ring
  have hI_nn : 0 ≤ ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ici fun u _ ↦
      mul_nonneg (expWeight1D_nonneg hR u) (sq_nonneg _)
  calc ∫ t in Ici (0 : ℝ), expWeight1D R t * (g t - g (rem t)) ^ 2
      ≤ (1 - q)⁻¹ *
          ((1 - q)⁻¹ * ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2) := hmono
    _ = ((1 - q)⁻¹ * (1 - q)⁻¹) *
          ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 := by ring
    _ ≤ 16 * (R / h) ^ 2 * ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_inv hI_nn

/-- Core remainder integral on $[0, \infty)$: shifting each $[n h, (n+1) h)$ back to $[0, h)$
gives a geometric factor $\le 2 R / h$. -/
private lemma poincare_1d_nonneg_core {R h M c : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R)
    {g : ℝ → ℝ} (hg_m : Measurable g) (hg_bd : ∀ t, |g t| ≤ M) :
    let rem : ℝ → ℝ := fun t ↦ t - (Nat.floor (t / h) : ℝ) * h
    ∫ t in Ici (0 : ℝ), expWeight1D R t * (g (rem t) - c) ^ 2 ≤
      (2 * R / h) * ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (g v - c) ^ 2 := by
  intro rem
  have hM : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hg_bd 0)
  let r : ℝ := Real.exp (-(h / R))
  have hr0 : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [div_pos hh hR])
  have h1mr_ge : h / (2 * R) ≤ 1 - r := by
    have h0 := one_sub_exp_neg_ge_half (div_nonneg hh.le hR.le) ((div_le_one hR).mpr hhR)
    have hdiv : h / R / 2 = h / (2 * R) := by ring
    linarith
  have hinv_1mr : (1 - r)⁻¹ ≤ 2 * R / h := by
    have h1 := inv_anti₀ (by positivity : 0 < h / (2 * R)) h1mr_ge
    rwa [inv_div] at h1
  let F : ℕ → ℝ → ℝ := fun n t ↦
    (Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h)).indicator
      (fun s ↦ expWeight1D R s * (g (s - (n : ℝ) * h) - c) ^ 2) t
  have hF_nn : ∀ n t, 0 ≤ F n t := fun n t ↦
    Set.indicator_nonneg (fun u _ ↦ mul_nonneg (expWeight1D_nonneg hR u) (sq_nonneg _)) t
  have hbase_int : IntegrableOn (fun v : ℝ ↦ expWeight1D R v * (g v - c) ^ 2)
      (Ico (0 : ℝ) h) volume := by
    have hm : Measurable (fun v : ℝ ↦ expWeight1D R v * (g v - c) ^ 2) :=
      (measurable_expWeight1D R).mul ((hg_m.sub measurable_const).pow_const 2)
    refine ((integrable_expWeight1D hR).integrableOn.const_mul ((M + |c|) ^ 2)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight1D_nonneg hR v) (sq_nonneg _))]
    have hab : |g v - c| ≤ M + |c| := (abs_sub _ _).trans (add_le_add (hg_bd v) le_rfl)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hsq
    calc expWeight1D R v * (g v - c) ^ 2 ≤ expWeight1D R v * (M + |c|) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (expWeight1D_nonneg hR v)
      _ = (M + |c|) ^ 2 * expWeight1D R v := mul_comm _ _
  have hF_eval : ∀ n : ℕ, IntegrableOn (F n) (Ici (0 : ℝ)) volume ∧
      ∫ s in Ici (0 : ℝ), F n s =
        r ^ n * ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (g v - c) ^ 2 := by
    intro n
    have hshift_eq : ∀ v ∈ Ico (0 : ℝ) h,
        expWeight1D R (v + (n : ℝ) * h) * (g (v + (n : ℝ) * h - (n : ℝ) * h) - c) ^ 2 =
        r ^ n * (expWeight1D R v * (g v - c) ^ 2) := by
      intro v hv
      have hvn : 0 ≤ v + (n : ℝ) * h := by linarith [hv.1, mul_nonneg (Nat.cast_nonneg n) hh.le]
      dsimp only [expWeight1D, r]
      rw [abs_of_nonneg hvn, abs_of_nonneg hv.1, add_sub_cancel_right, ← Real.exp_nat_mul]
      have hexp : Real.exp (-(v + (n : ℝ) * h) / R) =
          Real.exp ((n : ℝ) * -(h / R)) * Real.exp (-v / R) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hsub : Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h) ⊆ Ici (0 : ℝ) := fun s hs ↦
      le_trans (by positivity) hs.1
    have hpre : (fun s : ℝ ↦ s - (n : ℝ) * h) ⁻¹' Ico (0 : ℝ) h =
        Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h) := by
      ext s; simp only [mem_preimage, mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp_int : IntegrableOn
        (fun s ↦ expWeight1D R s * (g (s - (n : ℝ) * h) - c) ^ 2)
        (Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h)) volume := by
      have h1 := IntegrableOn.congr_fun (hbase_int.const_mul (r ^ n))
        (fun v hv ↦ (hshift_eq v hv).symm) measurableSet_Ico
      have h2 := integrableOn_comp_sub_right_real h1 ((n : ℝ) * h)
      rw [hpre] at h2
      refine IntegrableOn.congr_fun h2 (fun s _ ↦ ?_) measurableSet_Ico
      simp only [sub_add_cancel]
    have hFn_int : IntegrableOn (F n) (Ici (0 : ℝ)) volume := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ico, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hsub]
      exact hcomp_int
    refine ⟨hFn_int, ?_⟩
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub]
    have htr : ∫ s in Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h),
          expWeight1D R s * (g (s - (n : ℝ) * h) - c) ^ 2 =
        ∫ v in Ico (0 : ℝ) h,
          expWeight1D R (v + (n : ℝ) * h) * (g (v + (n : ℝ) * h - (n : ℝ) * h) - c) ^ 2 := by
      have h1 := setIntegral_comp_add_right_real
        (fun s ↦ expWeight1D R s * (g (s - (n : ℝ) * h) - c) ^ 2)
        (Ico (0 : ℝ) h) ((n : ℝ) * h)
      rw [hpre] at h1
      exact h1.symm
    rw [htr, setIntegral_congr_fun measurableSet_Ico hshift_eq, integral_const_mul]
  have hpt : ∀ t ∈ Ici (0 : ℝ),
      expWeight1D R t * (g (rem t) - c) ^ 2 = ∑' n : ℕ, F n t := by
    intro t ht
    set n₀ : ℕ := Nat.floor (t / h)
    rw [tsum_eq_single n₀]
    · have hmem : t ∈ Ico ((n₀ : ℝ) * h) (((n₀ : ℝ) + 1) * h) := by
        refine ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le)),
          (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))⟩
      dsimp only [F]; rw [Set.indicator_of_mem hmem]
    · intro n hne
      have hnot : t ∉ Ico ((n : ℝ) * h) (((n : ℝ) + 1) * h) := by
        rintro ⟨h1, h2⟩
        have hfl : Nat.floor (t / h) = n :=
          (Nat.floor_eq_iff (div_nonneg ht hh.le)).mpr
            ⟨(le_div_iff₀ hh).mpr h1, (div_lt_iff₀ hh).mpr h2⟩
        exact hne hfl.symm
      dsimp only [F]; rw [Set.indicator_of_notMem hnot]
  have hsumm_norm : Summable (fun n : ℕ ↦ ∫ s in Ici (0 : ℝ), ‖F n s‖) := by
    have heq : (fun n : ℕ ↦ ∫ s in Ici (0 : ℝ), ‖F n s‖) =
        fun n ↦ r ^ n * ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (g v - c) ^ 2 := by
      ext n
      have hnn : ∀ s, ‖F n s‖ = F n s := fun s ↦ Real.norm_of_nonneg (hF_nn n s)
      simp_rw [hnn]; exact (hF_eval n).2
    rw [heq]
    exact (summable_geometric_of_lt_one hr0.le hr_lt1).mul_right _
  rw [setIntegral_congr_fun measurableSet_Ici hpt,
    ← integral_tsum_of_summable_integral_norm (fun n ↦ (hF_eval n).1) hsumm_norm]
  simp_rw [(hF_eval _).2, tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr_lt1]
  exact mul_le_mul_of_nonneg_right hinv_1mr
    (setIntegral_nonneg measurableSet_Ico fun v _ ↦
      mul_nonneg (expWeight1D_nonneg hR v) (sq_nonneg _))

/-- Integrability of `expWeight1D R t * (h t) ^ 2` for any uniformly bounded measurable `h`. -/
private lemma integrable_expWeight1D_mul_sq {R B : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hm : Measurable h) (hbd : ∀ t, |h t| ≤ B) :
    Integrable (fun t : ℝ ↦ expWeight1D R t * (h t) ^ 2) volume := by
  refine ((integrable_expWeight1D hR).const_mul (B ^ 2)).mono'
    ((measurable_expWeight1D R).mul (hm.pow_const 2)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (expWeight1D_nonneg hR t) (sq_nonneg _))]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbd t) 2
  rw [sq_abs] at hsq
  nlinarith [expWeight1D_nonneg hR t]

/-- One-dimensional discrete exponential Poincaré inequality for `expWeight1D R` at step
$h \in (0, R]$: bounds the weighted variance against the single shift $u \mapsto u - h$ and the
averaged small shifts $s \in (-2 h, 2 h)$. -/
theorem poincare_1d_expWeight1D {R h M : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R)
    {g : ℝ → ℝ} (hg_m : Measurable g) (hg_bd : ∀ t, |g t| ≤ M) :
    let μ_g : ℝ := ∫ t : ℝ, expWeight1D R t * g t
    ∫ t : ℝ, expWeight1D R t * (g t - μ_g) ^ 2 ≤
      128 * (R / h) ^ 2 *
        (∫ u : ℝ, expWeight1D R u * (g u - g (u - h)) ^ 2) +
      (4 * R / h) * (2 * h)⁻¹ *
        ∫ s in Ioo (-2 * h) (2 * h), ∫ u : ℝ, expWeight1D R u * (g u - g (u + s)) ^ 2 := by
  intro μ_g
  have hM : 0 ≤ M := le_trans (abs_nonneg (g 0)) (hg_bd 0)
  have hg_int_sq : ∀ c : ℝ,
      Integrable (fun t : ℝ ↦ expWeight1D R t * (g t - c) ^ 2) volume := fun c ↦
    integrable_expWeight1D_mul_sq hR (hg_m.sub measurable_const)
      (fun t ↦ (abs_sub _ _).trans (add_le_add (hg_bd t) le_rfl))
  have hwg_int : Integrable (fun t : ℝ ↦ expWeight1D R t * g t) volume := by
    refine ((integrable_expWeight1D hR).const_mul M).mono'
      ((measurable_expWeight1D R).mul hg_m).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expWeight1D_nonneg hR t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bd t) (expWeight1D_nonneg hR t)
  -- Variance minimization at `c := (2 * h)⁻¹ * ∫ v in Ioo (-h) h, g v`
  let c : ℝ := (2 * h)⁻¹ * ∫ v in Ioo (-h) h, g v
  have hvar_min : ∫ t : ℝ, expWeight1D R t * (g t - μ_g) ^ 2 ≤
      ∫ t : ℝ, expWeight1D R t * (g t - c) ^ 2 := by
    have hcross : ∫ t : ℝ, expWeight1D R t * (2 * (g t - μ_g) * (μ_g - c)) = 0 := by
      have heq : (fun t : ℝ ↦ expWeight1D R t * (2 * (g t - μ_g) * (μ_g - c))) =
          fun t ↦ (2 * (μ_g - c)) * (expWeight1D R t * g t - μ_g * expWeight1D R t) := by
        ext t; ring
      rw [heq, integral_const_mul,
        integral_sub hwg_int ((integrable_expWeight1D hR).const_mul μ_g),
        integral_const_mul, integral_expWeight1D hR, mul_one, sub_self, mul_zero]
    have hdecomp : (fun t : ℝ ↦ expWeight1D R t * (g t - c) ^ 2) =
        fun t ↦ (expWeight1D R t * (g t - μ_g) ^ 2 +
          expWeight1D R t * (2 * (g t - μ_g) * (μ_g - c))) +
          (μ_g - c) ^ 2 * expWeight1D R t := by
      ext t; ring
    have hcross_int : Integrable
        (fun t : ℝ ↦ expWeight1D R t * (2 * (g t - μ_g) * (μ_g - c))) volume := by
      have heq : (fun t : ℝ ↦ expWeight1D R t * (2 * (g t - μ_g) * (μ_g - c))) =
          fun t ↦ (2 * (μ_g - c)) * (expWeight1D R t * g t - μ_g * expWeight1D R t) := by
        ext t; ring
      rw [heq]
      exact (hwg_int.sub ((integrable_expWeight1D hR).const_mul μ_g)).const_mul _
    have h12 : Integrable (fun t : ℝ ↦ expWeight1D R t * (g t - μ_g) ^ 2 +
        expWeight1D R t * (2 * (g t - μ_g) * (μ_g - c))) volume :=
      (hg_int_sq μ_g).add hcross_int
    rw [hdecomp, integral_add h12 ((integrable_expWeight1D hR).const_mul _),
      integral_add (hg_int_sq μ_g) hcross_int, hcross, add_zero, integral_const_mul,
      integral_expWeight1D hR, mul_one]
    linarith [sq_nonneg (μ_g - c)]
  -- Split `ℝ` into `(-∞, 0)` and `[0, ∞)` and apply the half-line bounds to `g` and `g(-·)`
  have hsplit : ∫ t : ℝ, expWeight1D R t * (g t - c) ^ 2 =
      (∫ t in Iio (0 : ℝ), expWeight1D R t * (g t - c) ^ 2) +
        ∫ t in Ici (0 : ℝ), expWeight1D R t * (g t - c) ^ 2 := by
    rw [← setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici
      (hg_int_sq c).integrableOn (hg_int_sq c).integrableOn, Iio_union_Ici, setIntegral_univ]
  have hnonneg_bound : ∀ {f : ℝ → ℝ}, Measurable f → (∀ t, |f t| ≤ M) →
      ∫ t in Ici (0 : ℝ), expWeight1D R t * (f t - c) ^ 2 ≤
        32 * (R / h) ^ 2 * (∫ u in Ici h, expWeight1D R u * (f u - f (u - h)) ^ 2) +
          (4 * R / h) * ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (f v - c) ^ 2 := by
    intro f hf_m hf_bd
    let rem : ℝ → ℝ := fun t ↦ t - (Nat.floor (t / h) : ℝ) * h
    have hfl_m : Measurable (fun t : ℝ ↦ (Nat.floor (t / h) : ℝ)) :=
      measurable_from_top.comp (Nat.measurable_floor.comp (measurable_id.div_const h))
    have hrem_m : Measurable rem := measurable_id.sub (hfl_m.mul_const h)
    have hpt : ∀ t ∈ Ici (0 : ℝ),
        expWeight1D R t * (f t - c) ^ 2 ≤
          2 * (expWeight1D R t * (f t - f (rem t)) ^ 2) +
            2 * (expWeight1D R t * (f (rem t) - c) ^ 2) := fun t _ ↦ by
      have hsq : (f t - c) ^ 2 ≤ 2 * (f t - f (rem t)) ^ 2 + 2 * (f (rem t) - c) ^ 2 := by
        nlinarith [sq_nonneg ((f t - f (rem t)) - (f (rem t) - c))]
      have hm := mul_le_mul_of_nonneg_left hsq (expWeight1D_nonneg hR t)
      linarith
    have hint_f : IntegrableOn
        (fun t ↦ expWeight1D R t * (f t - c) ^ 2) (Ici (0 : ℝ)) volume :=
      (integrable_expWeight1D_mul_sq hR (hf_m.sub measurable_const)
        (fun t ↦ (abs_sub _ _).trans (add_le_add (hf_bd t) le_rfl))).integrableOn
    have hint1 : IntegrableOn
        (fun t ↦ expWeight1D R t * (f t - f (rem t)) ^ 2) (Ici (0 : ℝ)) volume :=
      (integrable_expWeight1D_mul_sq hR (hf_m.sub (hf_m.comp hrem_m))
        (fun t ↦ (abs_sub _ _).trans (add_le_add (hf_bd t) (hf_bd (rem t))))).integrableOn
    have hint2 : IntegrableOn
        (fun t ↦ expWeight1D R t * (f (rem t) - c) ^ 2) (Ici (0 : ℝ)) volume :=
      (integrable_expWeight1D_mul_sq hR ((hf_m.comp hrem_m).sub measurable_const)
        (fun t ↦ (abs_sub _ _).trans (add_le_add (hf_bd _) le_rfl))).integrableOn
    have hsum12 : IntegrableOn (fun t ↦ 2 * (expWeight1D R t * (f t - f (rem t)) ^ 2) +
        2 * (expWeight1D R t * (f (rem t) - c) ^ 2)) (Ici (0 : ℝ)) volume :=
      (hint1.const_mul 2).add (hint2.const_mul 2)
    have hmono := setIntegral_mono_on hint_f hsum12 measurableSet_Ici hpt
    rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have ht1 := poincare_1d_nonneg_tail hR hh hhR hf_m hf_bd
    have ht2 := poincare_1d_nonneg_core (c := c) hR hh hhR hf_m hf_bd
    dsimp only [rem] at hmono
    dsimp only at ht1 ht2
    have h22 : 2 * (2 * R / h * ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (f v - c) ^ 2) =
        4 * R / h * ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (f v - c) ^ 2 := by ring
    linarith
  have hpos_bd := hnonneg_bound hg_m hg_bd
  have hneg_bd : ∫ t in Iio (0 : ℝ), expWeight1D R t * (g t - c) ^ 2 ≤
      32 * (R / h) ^ 2 * (∫ u in Iic (-h), expWeight1D R u * (g u - g (u + h)) ^ 2) +
        (4 * R / h) * ∫ v in Ioc (-h) (0 : ℝ), expWeight1D R v * (g v - c) ^ 2 := by
    have href0 : ∫ t in Iio (0 : ℝ), expWeight1D R t * (g t - c) ^ 2 =
        ∫ t in Ici (0 : ℝ), expWeight1D R t * (g (-t) - c) ^ 2 := by
      have h1 := setIntegral_comp_neg_real
        (fun t ↦ expWeight1D R t * (g t - c) ^ 2) (Ioi (0 : ℝ))
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at h1
      rw [← h1, integral_Ici_eq_integral_Ioi]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [expWeight1D_neg]
    have h1 := hnonneg_bound (f := fun t ↦ g (-t))
      (hg_m.comp measurable_neg) (fun t ↦ hg_bd (-t))
    have htail_ref : ∫ u in Ici h, expWeight1D R u * (g (-u) - g (-(u - h))) ^ 2 =
        ∫ u in Iic (-h), expWeight1D R u * (g u - g (u + h)) ^ 2 := by
      have h2 := setIntegral_comp_neg_real
        (fun u ↦ expWeight1D R u * (g u - g (u + h)) ^ 2) (Ici h)
      have hpre : Neg.neg ⁻¹' Ici h = Iic (-h) := by
        ext u; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro hu <;> linarith
      rw [hpre] at h2
      rw [← h2]
      exact setIntegral_congr_fun measurableSet_Ici fun u _ ↦ by
        rw [expWeight1D_neg, show -(u - h) = -u + h by ring]
    have hcore_ref : ∫ v in Ico (0 : ℝ) h, expWeight1D R v * (g (-v) - c) ^ 2 =
        ∫ v in Ioc (-h) (0 : ℝ), expWeight1D R v * (g v - c) ^ 2 := by
      have h2 := setIntegral_comp_neg_real
        (fun v ↦ expWeight1D R v * (g v - c) ^ 2) (Ico (0 : ℝ) h)
      have hpre : Neg.neg ⁻¹' Ico (0 : ℝ) h = Ioc (-h) (0 : ℝ) := by
        ext v; simp only [mem_preimage, mem_Ico, mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hpre] at h2
      rw [← h2]
      exact setIntegral_congr_fun measurableSet_Ico fun v _ ↦ by rw [expWeight1D_neg]
    rw [href0]
    rw [htail_ref, hcore_ref] at h1
    exact h1
  -- Merge the two tail terms into one global shift `u ↦ u - h`
  have hshift_int :
      Integrable (fun u : ℝ ↦ expWeight1D R u * (g u - g (u - h)) ^ 2) volume :=
    integrable_expWeight1D_mul_sq hR (hg_m.sub (hg_m.comp (measurable_id.sub_const h)))
      (fun u ↦ (abs_sub _ _).trans (add_le_add (hg_bd u) (hg_bd (u - h))))
  have htail_pos_le : ∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2 ≤
      ∫ u : ℝ, expWeight1D R u * (g u - g (u - h)) ^ 2 :=
    setIntegral_le_integral hshift_int (ae_of_all _ fun u ↦
      mul_nonneg (expWeight1D_nonneg hR u) (sq_nonneg _))
  have htail_neg_le : ∫ u in Iic (-h), expWeight1D R u * (g u - g (u + h)) ^ 2 ≤
      Real.exp 1 * ∫ u : ℝ, expWeight1D R u * (g u - g (u - h)) ^ 2 := by
    have hshift_p :
        Integrable (fun u : ℝ ↦ expWeight1D R u * (g u - g (u + h)) ^ 2) volume :=
      integrable_expWeight1D_mul_sq hR (hg_m.sub (hg_m.comp (measurable_id.add_const h)))
        (fun u ↦ (abs_sub _ _).trans (add_le_add (hg_bd u) (hg_bd (u + h))))
    have h1 : ∫ u in Iic (-h), expWeight1D R u * (g u - g (u + h)) ^ 2 ≤
        ∫ u : ℝ, expWeight1D R u * (g u - g (u + h)) ^ 2 :=
      setIntegral_le_integral hshift_p (ae_of_all _ fun u ↦
        mul_nonneg (expWeight1D_nonneg hR u) (sq_nonneg _))
    have h2 : ∫ u : ℝ, expWeight1D R u * (g u - g (u + h)) ^ 2 =
        ∫ v : ℝ, expWeight1D R (v - h) * (g v - g (v - h)) ^ 2 := by
      rw [← MeasureTheory.integral_sub_right_eq_self
        (fun u ↦ expWeight1D R u * (g u - g (u + h)) ^ 2) h]
      congr 1; ext v; rw [sub_add_cancel]; ring
    have h3 : ∫ v : ℝ, expWeight1D R (v - h) * (g v - g (v - h)) ^ 2 ≤
        ∫ v : ℝ, Real.exp 1 * (expWeight1D R v * (g v - g (v - h)) ^ 2) := by
      refine integral_mono (by
        have htr := hshift_p.comp_sub_right h
        refine htr.congr (ae_of_all _ fun v ↦ ?_)
        simp only [sub_add_cancel]; ring) (hshift_int.const_mul _) fun v ↦ ?_
      have hw : expWeight1D R (v - h) ≤ Real.exp 1 * expWeight1D R v := by
        have h0 := expWeight1D_le_mul_of_sub hR (v - h) v
        rw [show v - h - v = -h by ring, abs_neg, abs_of_pos hh] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr ((div_le_one hR).mpr hhR)) (expWeight1D_nonneg hR v))
      calc expWeight1D R (v - h) * (g v - g (v - h)) ^ 2
          ≤ (Real.exp 1 * expWeight1D R v) * (g v - g (v - h)) ^ 2 :=
            mul_le_mul_of_nonneg_right hw (sq_nonneg _)
        _ = Real.exp 1 * (expWeight1D R v * (g v - g (v - h)) ^ 2) := by ring
    rw [integral_const_mul] at h3
    exact h1.trans (h2.trans_le h3)
  have htail_comb : 32 * (R / h) ^ 2 *
      (∫ u in Ici h, expWeight1D R u * (g u - g (u - h)) ^ 2) +
      32 * (R / h) ^ 2 * (∫ u in Iic (-h), expWeight1D R u * (g u - g (u + h)) ^ 2) ≤
      128 * (R / h) ^ 2 * ∫ u : ℝ, expWeight1D R u * (g u - g (u - h)) ^ 2 := by
    have he1 : Real.exp 1 ≤ 3 := by
      have h0 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6) h0 6
      rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num] at h6
      have hm := mul_le_mul_of_nonneg_right h6 (Real.exp_pos 1).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      norm_num at hm; linarith
    have hI_nn : 0 ≤ ∫ u : ℝ, expWeight1D R u * (g u - g (u - h)) ^ 2 :=
      integral_nonneg fun u ↦ mul_nonneg (expWeight1D_nonneg hR u) (sq_nonneg _)
    have hfac_nn : 0 ≤ 32 * (R / h) ^ 2 := by positivity
    have hneg3 : ∫ u in Iic (-h), expWeight1D R u * (g u - g (u + h)) ^ 2 ≤
        3 * ∫ u : ℝ, expWeight1D R u * (g u - g (u - h)) ^ 2 :=
      htail_neg_le.trans (mul_le_mul_of_nonneg_right he1 hI_nn)
    nlinarith [hfac_nn, htail_pos_le, hneg3]
  -- Core term: merge `Ioo (-h) 0 ∪ Ico 0 h = Ioo (-h) h`, expand variance, shift `w = v + s`
  have hcore_merge : (∫ v in Ioc (-h) (0 : ℝ), expWeight1D R v * (g v - c) ^ 2) +
      (∫ v in Ico (0 : ℝ) h, expWeight1D R v * (g v - c) ^ 2) =
      ∫ v in Ioo (-h) h, expWeight1D R v * (g v - c) ^ 2 := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hdisj : Disjoint (Ioo (-h) (0 : ℝ)) (Ico (0 : ℝ) h) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    rw [← setIntegral_union hdisj measurableSet_Ico
      (hg_int_sq c).integrableOn (hg_int_sq c).integrableOn]
    have hunion : Ioo (-h) (0 : ℝ) ∪ Ico (0 : ℝ) h = Ioo (-h) h := by
      ext x; simp only [mem_union, mem_Ioo, mem_Ico]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      · rintro ⟨h1, h2⟩; rcases lt_or_ge x 0 with hx | hx
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨hx, h2⟩
    rw [hunion]
  have hcore_cs : ∀ v : ℝ, (g v - c) ^ 2 ≤
      (2 * h)⁻¹ * ∫ w in Ioo (-h) h, (g v - g w) ^ 2 := by
    intro v
    have hfin : volume (Ioo (-h) h) < ⊤ := by simp
    have hg_ioo : IntegrableOn g (Ioo (-h) h) volume :=
      (integrableOn_const hfin.ne (C := M)).mono' hg_m.aestronglyMeasurable
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hg_bd w)
    have hvol : volume.real (Ioo (-h) h) = 2 * h := by
      rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
    have hcross_zero : ∫ w in Ioo (-h) h, (c - g w) = 0 := by
      rw [integral_sub (integrableOn_const hfin.ne) hg_ioo, setIntegral_const, smul_eq_mul, hvol]
      dsimp only [c]; field_simp [hh.ne']; ring
    have hsq_cw_int : IntegrableOn (fun w : ℝ ↦ (c - g w) ^ 2) (Ioo (-h) h) volume := by
      refine (integrableOn_const hfin.ne (C := (|c| + M) ^ 2)).mono'
        ((measurable_const.sub hg_m).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hab : |c - g w| ≤ |c| + M := (abs_sub _ _).trans (add_le_add le_rfl (hg_bd w))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rwa [sq_abs] at hsq
    have hcross_int :
        IntegrableOn (fun w : ℝ ↦ 2 * (g v - c) * (c - g w)) (Ioo (-h) h) volume :=
      ((integrableOn_const hfin.ne).sub hg_ioo).const_mul _
    have hconst_int : IntegrableOn (fun _w : ℝ ↦ (g v - c) ^ 2) (Ioo (-h) h) volume :=
      integrableOn_const hfin.ne
    have h12 : IntegrableOn (fun w : ℝ ↦ (g v - c) ^ 2 + 2 * (g v - c) * (c - g w))
        (Ioo (-h) h) volume := hconst_int.add hcross_int
    have hdecomp : (fun w : ℝ ↦ (g v - g w) ^ 2) =
        fun w ↦ ((g v - c) ^ 2 + 2 * (g v - c) * (c - g w)) + (c - g w) ^ 2 := by
      ext w; ring
    have hge : (2 * h) * (g v - c) ^ 2 ≤ ∫ w in Ioo (-h) h, (g v - g w) ^ 2 := by
      rw [hdecomp, integral_add h12 hsq_cw_int, integral_add hconst_int hcross_int,
        setIntegral_const, smul_eq_mul, hvol, integral_const_mul, hcross_zero, mul_zero, add_zero]
      have hnn : 0 ≤ ∫ w in Ioo (-h) h, (c - g w) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      linarith
    have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (by positivity : 0 ≤ 2 * h))
    rwa [inv_mul_cancel_left₀ (by positivity : (2 * h) ≠ 0)] at hmul
  have hcore_shift : ∫ v in Ioo (-h) h, expWeight1D R v * (g v - c) ^ 2 ≤
      (2 * h)⁻¹ * ∫ s in Ioo (-2 * h) (2 * h),
        ∫ u : ℝ, expWeight1D R u * (g u - g (u + s)) ^ 2 := by
    let K : ℝ × ℝ → ℝ := fun q ↦ expWeight1D R q.1 * (g q.1 - g (q.1 + q.2)) ^ 2
    have hK_m : Measurable K :=
      ((measurable_expWeight1D R).comp measurable_fst).mul
        (((hg_m.comp measurable_fst).sub
          (hg_m.comp (measurable_fst.add measurable_snd))).pow_const 2)
    have hK_nn : ∀ q, 0 ≤ K q := fun q ↦ mul_nonneg (expWeight1D_nonneg hR q.1) (sq_nonneg _)
    have hK_int : IntegrableOn K (univ ×ˢ Ioo (-2 * h) (2 * h)) (volume.prod volume) := by
      have hdom : IntegrableOn (fun q : ℝ × ℝ ↦ (4 * M ^ 2) * expWeight1D R q.1)
          (univ ×ˢ Ioo (-2 * h) (2 * h)) (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        have h1 : Integrable (fun u : ℝ ↦ (4 * M ^ 2) * expWeight1D R u)
            (volume.restrict (univ : Set ℝ)) := by
          rw [Measure.restrict_univ]; exact (integrable_expWeight1D hR).const_mul _
        have h2 : Integrable (fun _s : ℝ ↦ (1 : ℝ))
            (volume.restrict (Ioo (-2 * h) (2 * h))) :=
          integrableOn_const (by simp : volume (Ioo (-2 * h) (2 * h)) ≠ ⊤)
        simpa using h1.mul_prod h2
      refine hdom.mono' hK_m.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (hK_nn q)]
      have hab : |g q.1 - g (q.1 + q.2)| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hg_bd q.1, hg_bd (q.1 + q.2)])
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
      dsimp only [K]; nlinarith [expWeight1D_nonneg hR q.1]
    have hpt_v : ∀ v ∈ Ioo (-h) h,
        expWeight1D R v * (g v - c) ^ 2 ≤
          (2 * h)⁻¹ * ∫ s in Ioo (-2 * h) (2 * h),
            expWeight1D R v * (g v - g (v + s)) ^ 2 := by
      intro v hv
      have h1 : expWeight1D R v * (g v - c) ^ 2 ≤
          (2 * h)⁻¹ * ∫ w in Ioo (-h) h, expWeight1D R v * (g v - g w) ^ 2 := by
        rw [integral_const_mul, ← mul_assoc, mul_comm (2 * h)⁻¹, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcore_cs v) (expWeight1D_nonneg hR v)
      have h2 : ∫ w in Ioo (-h) h, expWeight1D R v * (g v - g w) ^ 2 =
          ∫ s in Ioo (-h - v) (h - v), expWeight1D R v * (g v - g (v + s)) ^ 2 := by
        have htr := setIntegral_comp_add_right_real
          (fun w ↦ expWeight1D R v * (g v - g w) ^ 2) (Ioo (-h - v) (h - v)) v
        have hpre : (fun w : ℝ ↦ w - v) ⁻¹' Ioo (-h - v) (h - v) = Ioo (-h) h := by
          ext w; simp only [mem_preimage, mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [hpre] at htr
        rw [← htr]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [add_comm]
      have hsub : Ioo (-h - v) (h - v) ⊆ Ioo (-2 * h) (2 * h) := fun s hs ↦
        ⟨by linarith [hv.2, hs.1], by linarith [hv.1, hs.2]⟩
      have hs_int : IntegrableOn (fun s ↦ expWeight1D R v * (g v - g (v + s)) ^ 2)
          (Ioo (-2 * h) (2 * h)) volume := by
        have hfin : volume (Ioo (-2 * h) (2 * h)) < ⊤ := by simp
        refine (integrableOn_const hfin.ne (C := expWeight1D R v * (4 * M ^ 2))).mono'
          (measurable_const.mul ((measurable_const.sub
            (hg_m.comp (measurable_const.add measurable_id))).pow_const 2)).aestronglyMeasurable
          (ae_of_all _ fun s ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (expWeight1D_nonneg hR v) (sq_nonneg _))]
        have hab : |g v - g (v + s)| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hg_bd v, hg_bd (v + s)])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
        rw [sq_abs, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
        exact mul_le_mul_of_nonneg_left hsq (expWeight1D_nonneg hR v)
      have h3 : ∫ s in Ioo (-h - v) (h - v), expWeight1D R v * (g v - g (v + s)) ^ 2 ≤
          ∫ s in Ioo (-2 * h) (2 * h), expWeight1D R v * (g v - g (v + s)) ^ 2 :=
        setIntegral_mono_set hs_int (ae_of_all _ fun s ↦
          mul_nonneg (expWeight1D_nonneg hR v) (sq_nonneg _)) hsub.eventuallySubset
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_le h3) (by positivity))
    have hK_prod : Integrable K
        ((volume.restrict (univ : Set ℝ)).prod (volume.restrict (Ioo (-2 * h) (2 * h)))) := by
      rwa [Measure.prod_restrict]
    have hK_int_u :
        Integrable (fun u : ℝ ↦ ∫ s in Ioo (-2 * h) (2 * h), K (u, s)) volume := by
      have h1 := hK_prod.integral_prod_left; rwa [Measure.restrict_univ] at h1
    have hmono := setIntegral_mono_on (hg_int_sq c).integrableOn
      (hK_int_u.integrableOn.const_mul (2 * h)⁻¹) measurableSet_Ioo hpt_v
    rw [integral_const_mul] at hmono
    have hle_all : ∫ v in Ioo (-h) h, (∫ s in Ioo (-2 * h) (2 * h), K (v, s)) ≤
        ∫ u : ℝ, ∫ s in Ioo (-2 * h) (2 * h), K (u, s) :=
      setIntegral_le_integral hK_int_u (ae_of_all _ fun u ↦
        setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hK_nn (u, s))
    have hfub : ∫ u : ℝ, (∫ s in Ioo (-2 * h) (2 * h), K (u, s)) =
        ∫ s in Ioo (-2 * h) (2 * h), ∫ u : ℝ, K (u, s) := by
      simpa only [Measure.restrict_univ] using integral_integral_swap
        (f := fun u s ↦ expWeight1D R u * (g u - g (u + s)) ^ 2) hK_prod
    exact (hmono.trans (mul_le_mul_of_nonneg_left hle_all (by positivity))).trans_eq (by rw [hfub])
  have hcore_final : (4 * R / h) * ∫ v in Ioo (-h) h, expWeight1D R v * (g v - c) ^ 2 ≤
      (4 * R / h) * (2 * h)⁻¹ *
        ∫ s in Ioo (-2 * h) (2 * h), ∫ u : ℝ, expWeight1D R u * (g u - g (u + s)) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcore_shift (by positivity)
  have hcm := congrArg ((4 * R / h) * ·) hcore_merge
  linarith
end Poincare1D
end ProbabilityTheory

