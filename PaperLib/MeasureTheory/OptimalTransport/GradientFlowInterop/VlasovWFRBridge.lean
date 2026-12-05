module

public import PaperLib.Probability.Diffusion.GradientFlowInterop.EVISemigroupBridge
public import PaperLib.Analysis.PDE.McKeanVlasov.Basic
public import PaperLib.Analysis.PDE.McKeanVlasov.Frechet
public import PaperLib.Analysis.PDE.NeumannFokkerPlanck.Basic
public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Defs
public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Metric
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# McKean–Vlasov Variations, Fokker–Planck Dissipation, and WFR Reaction–Transport Bridges

Cross-stack optimal-transport and gradient-flow bridges under standard Lean axioms: periodic
McKean–Vlasov free energies and Fréchet first variations, Neumann and periodic Fokker–Planck
dissipation and `2`-Wasserstein `EVI_λ` decay, and unbalanced Wasserstein–Fisher–Rao Hellinger
small-scale limits and `W_2` balanced-transport bounds.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory.OptimalTransport.GradientFlowInterop

/-! ### 1. McKean–Vlasov Free Energy and Analytic Fréchet First Variation -/

section McKeanVlasovFirstVariation

/-- Periodic McKean–Vlasov free energy `∫ V ρ + ½ ∫ ρ (W * ρ) + β⁻¹ ∫ ρ log ρ` on `AddCircle L`. -/
def mckeanVlasovFreeEnergy (L : ℝ) [Fact (0 < L)] (β : ℝ) (V W ρ : AddCircle L → ℝ) : ℝ :=
  (∫ x : AddCircle L, V x * ρ x) +
    (1 / 2 : ℝ) * (∫ x : AddCircle L, ρ x * McKeanVlasov.periodicConv L W ρ x) +
    β⁻¹ * ∫ x : AddCircle L, ρ x * Real.log (ρ x)

/-- Definitional unfolding of `mckeanVlasovFreeEnergy`. -/
theorem mckeanVlasovFreeEnergy_def (L : ℝ) [Fact (0 < L)] (β : ℝ) (V W ρ : AddCircle L → ℝ) :
    mckeanVlasovFreeEnergy L β V W ρ = (∫ x : AddCircle L, V x * ρ x) +
      (1 / 2 : ℝ) * (∫ x : AddCircle L, ρ x * McKeanVlasov.periodicConv L W ρ x) +
      β⁻¹ * ∫ x : AddCircle L, ρ x * Real.log (ρ x) := by rfl

/-- Pointwise first-variation density `δℱ/δρ(x) = V(x) + (W * ρ)(x) + β⁻¹ (log ρ(x) + 1)`. -/
def mckeanVlasovFirstVariation (L : ℝ) [Fact (0 < L)] (β : ℝ)
    (V W ρ : AddCircle L → ℝ) (x : AddCircle L) : ℝ :=
  V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * (Real.log (ρ x) + 1)

/-- Definitional unfolding of `mckeanVlasovFirstVariation`. -/
theorem mckeanVlasovFirstVariation_def (L : ℝ) [Fact (0 < L)] (β : ℝ) (V W ρ : AddCircle L → ℝ) :
    mckeanVlasovFirstVariation L β V W ρ =
      fun x ↦ V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * (Real.log (ρ x) + 1) := by rfl

/-- Pointwise evaluation of `mckeanVlasovFirstVariation`. -/
@[simp, grind =]
theorem mckeanVlasovFirstVariation_apply (L : ℝ) [Fact (0 < L)] (β : ℝ)
    (V W ρ : AddCircle L → ℝ) (x : AddCircle L) :
    mckeanVlasovFirstVariation L β V W ρ x =
      V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * (Real.log (ρ x) + 1) := by rfl

private lemma integrable_of_continuous_addCircle {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integrable_mul_cont {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (hf : Integrable f) (η : C(AddCircle L, ℝ)) : Integrable (fun x : AddCircle L ↦ f x * η x) := by
  refine (hf.norm.mul_const ‖η‖).mono' (hf.aestronglyMeasurable.mul
    η.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (η.norm_coe_le_norm x) (abs_nonneg _)

private lemma integral_add_fn {L : ℝ} [Fact (0 < L)] {f g : AddCircle L → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : AddCircle L, (f x + g x)) = (∫ x : AddCircle L, f x) + ∫ x : AddCircle L, g x :=
  integral_add hf hg

private lemma integral_sub_fn {L : ℝ} [Fact (0 < L)] {f g : AddCircle L → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : AddCircle L, (f x - g x)) = (∫ x : AddCircle L, f x) - ∫ x : AddCircle L, g x :=
  integral_sub hf hg

private lemma continuous_periodicConv_cont {L : ℝ} [Fact (0 < L)] {W : AddCircle L → ℝ}
    (hW : Integrable W) (u : C(AddCircle L, ℝ)) : Continuous (McKeanVlasov.periodicConv L W u) := by
  rw [McKeanVlasov.continuous_iff_continuous_torusLift]
  refine (McKeanVlasov.contDiff_torusLift_periodicConv (n := (0 : ℕ∞)) hW ?_).continuous
  exact contDiff_zero.mpr (McKeanVlasov.continuous_iff_continuous_torusLift.mp u.continuous)

private lemma integrable_mckeanVlasovFirstVariation {L : ℝ} [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : Integrable V) (hW : Integrable W)
    (ρ : C(AddCircle L, ℝ)) (hpos : ∀ x, 0 < ρ x) :
    Integrable (mckeanVlasovFirstVariation L β V W ρ) :=
  (hV.add (integrable_of_continuous_addCircle (continuous_periodicConv_cont hW ρ))).add
    (integrable_of_continuous_addCircle
      (continuous_const.mul ((ρ.continuous.log fun x ↦ (hpos x).ne').add continuous_const)))

/-- Continuous linear Fréchet first-variation functional on `C(AddCircle L, ℝ)`. -/
def mckeanVlasovFirstVariationCLM (L : ℝ) [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : Integrable V) (hW : Integrable W)
    (ρ : C(AddCircle L, ℝ)) (hpos : ∀ x, 0 < ρ x) : C(AddCircle L, ℝ) →L[ℝ] ℝ :=
  let f : C(AddCircle L, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦ ∫ x : AddCircle L, mckeanVlasovFirstVariation L β V W ρ x * η x
      map_add' := fun η₁ η₂ ↦ by
        have μF := integrable_mckeanVlasovFirstVariation β hV hW ρ hpos
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add_fn (integrable_mul_cont μF η₁) (integrable_mul_cont μF η₂)
      map_smul' := fun c η ↦ by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [show ∀ x, mckeanVlasovFirstVariation L β V W ρ x * (c * η x) =
          c * (mckeanVlasovFirstVariation L β V W ρ x * η x) from fun _ ↦ by ring]
        exact integral_const_mul c _ }
  { toLinearMap := f
    cont := AddMonoidHomClass.continuous_of_bound f
      (∫ x : AddCircle L, ‖mckeanVlasovFirstVariation L β V W ρ x‖) fun η ↦ by
        have μF := integrable_mckeanVlasovFirstVariation β hV hW ρ hpos
        calc ‖f η‖ ≤ ∫ x : AddCircle L, ‖mckeanVlasovFirstVariation L β V W ρ x * η x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : AddCircle L, ‖mckeanVlasovFirstVariation L β V W ρ x‖ * ‖η‖ := by
              refine integral_mono (integrable_mul_cont μF η).norm
                (μF.norm.mul_const ‖η‖) fun x ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (η.norm_coe_le_norm x) (norm_nonneg _)
          _ = (∫ x : AddCircle L, ‖mckeanVlasovFirstVariation L β V W ρ x‖) * ‖η‖ :=
              integral_mul_const ‖η‖ _ }

/-- Evaluation of `mckeanVlasovFirstVariationCLM`. -/
@[simp, grind =]
theorem mckeanVlasovFirstVariationCLM_apply (L : ℝ) [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : Integrable V) (hW : Integrable W)
    (ρ : C(AddCircle L, ℝ)) (hpos : ∀ x, 0 < ρ x) (η : C(AddCircle L, ℝ)) :
    mckeanVlasovFirstVariationCLM L β hV hW ρ hpos η =
      ∫ x : AddCircle L, mckeanVlasovFirstVariation L β V W ρ x * η x := by rfl

private lemma quasiMeasurePreserving_sub_addCircle (L : ℝ) [Fact (0 < L)] :
    QuasiMeasurePreserving (fun p : AddCircle L × AddCircle L ↦ p.1 - p.2)
      ((volume : Measure (AddCircle L)).prod volume) volume := by
  refine ⟨measurable_sub.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply measurable_sub hs, Measure.prod_apply_symm (hs.preimage measurable_sub)]
  have hslice : ∀ y : AddCircle L,
      volume ((Prod.mk · y) ⁻¹' ((fun p : AddCircle L × AddCircle L ↦ p.1 - p.2) ⁻¹' s)) = 0 :=
    fun y ↦ ((measurePreserving_sub_right (μ := (volume : Measure (AddCircle L))) y
      ).measure_preimage hs.nullMeasurableSet).trans h0
  exact (lintegral_congr hslice).trans lintegral_zero

private lemma integrable_prod_sub_kernel {L : ℝ} [Fact (0 < L)] {W : AddCircle L → ℝ}
    (hW : Integrable W) (u v : C(AddCircle L, ℝ)) :
    Integrable (fun p : AddCircle L × AddCircle L ↦ u p.1 * (W (p.1 - p.2) * v p.2))
      ((volume : Measure (AddCircle L)).prod volume) := by
  have haeW : AEStronglyMeasurable (fun p : AddCircle L × AddCircle L ↦ W (p.1 - p.2))
      ((volume : Measure (AddCircle L)).prod volume) :=
    hW.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_addCircle L)
  have hW_sub : Integrable (fun p : AddCircle L × AddCircle L ↦ W (p.1 - p.2))
      ((volume : Measure (AddCircle L)).prod volume) := by
    refine ⟨haeW, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod (fun p ↦ ‖W (p.1 - p.2)‖ₑ) haeW.eNorm,
      lintegral_congr fun x : AddCircle L ↦ lintegral_sub_left_eq_self (fun z ↦ ‖W z‖ₑ) x,
      lintegral_const]
    exact ENNReal.mul_lt_top hW.hasFiniteIntegral.lt_top (measure_lt_top volume univ)
  refine (hW_sub.norm.const_mul (‖u‖ * ‖v‖)).mono'
    ((u.continuous.comp continuous_fst).aestronglyMeasurable.mul
      (haeW.mul (v.continuous.comp continuous_snd).aestronglyMeasurable))
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, show ‖u p.1‖ * (‖W (p.1 - p.2)‖ * ‖v p.2‖) =
    (‖u p.1‖ * ‖v p.2‖) * ‖W (p.1 - p.2)‖ by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (u.norm_coe_le_norm p.1) (v.norm_coe_le_norm p.2) (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)

/-- **`L²` self-adjointness of even-kernel periodic convolution** on `AddCircle L`. -/
theorem integral_mul_periodicConv_comm {L : ℝ} [Fact (0 < L)] {W : AddCircle L → ℝ}
    (hW : Integrable W) (heven : ∀ z, W (-z) = W z) (u v : C(AddCircle L, ℝ)) :
    ∫ x : AddCircle L, u x * McKeanVlasov.periodicConv L W v x =
      ∫ x : AddCircle L, v x * McKeanVlasov.periodicConv L W u x := by
  have hint1 := integrable_prod_sub_kernel hW u v
  have hlhs : ∫ x : AddCircle L, u x * McKeanVlasov.periodicConv L W v x =
      ∫ p : AddCircle L × AddCircle L, u p.1 * (W (p.1 - p.2) * v p.2) ∂(volume.prod volume) := by
    rw [integral_prod _ hint1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [McKeanVlasov.periodicConv_def, ← integral_const_mul])
  have hrhs : ∫ y : AddCircle L, v y * McKeanVlasov.periodicConv L W u y =
      ∫ p : AddCircle L × AddCircle L, u p.1 * (W (p.1 - p.2) * v p.2) ∂(volume.prod volume) := by
    rw [integral_prod_symm _ hint1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [McKeanVlasov.periodicConv_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [show y - x = -(x - y) by abel, heven]; ring)
  exact hlhs.trans hrhs.symm

private lemma abs_mul_log_taylor_bound {a m h : ℝ} (hm : 0 < m) (ha : m ≤ a)
    (hh : |h| ≤ m / 2) :
    |(a + h) * Real.log (a + h) - a * Real.log a - (Real.log a + 1) * h| ≤ 2 / m * h ^ 2 := by
  have hm2 : 0 < m / 2 := half_pos hm
  have ha_mem : a ∈ Ici (m / 2) := by change m / 2 ≤ a; linarith
  have hs_le : ∀ s ∈ uIcc 0 h, |s| ≤ |h| := fun s hs ↦ by
    rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
  have hah_mem : ∀ s ∈ uIcc 0 h, a + s ∈ Ici (m / 2) := fun s hs ↦ by
    change m / 2 ≤ a + s; linarith [(abs_le.1 ((hs_le s hs).trans hh)).1]
  have hlog_lip : ∀ s ∈ uIcc 0 h, |Real.log (a + s) - Real.log a| ≤ 2 / m * |h| := fun s hs ↦ by
    have hbd := (convex_Ici (m / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.log)
      (f' := fun z ↦ z⁻¹) (C := 2 / m)
      (fun z hz ↦ (Real.hasDerivAt_log (lt_of_lt_of_le hm2 hz).ne').hasDerivWithinAt)
      (fun z (hz : m / 2 ≤ z) ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (lt_of_lt_of_le hm2 hz)), ← inv_div]
        exact inv_anti₀ hm2 hz)
      ha_mem (hah_mem s hs)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (hs_le s hs) (by positivity))
  set g : ℝ → ℝ := fun s ↦ (a + s) * Real.log (a + s) - a * Real.log a - (Real.log a + 1) * s
  have hg_der : ∀ s ∈ uIcc 0 h, HasDerivWithinAt g (Real.log (a + s) - Real.log a) (uIcc 0 h) s :=
    fun s hs ↦ by
      have hapos : 0 < a + s := lt_of_lt_of_le hm2 (hah_mem s hs)
      have h1 : HasDerivAt (fun τ ↦ a + τ) 1 s := (hasDerivAt_id s).const_add a
      have h3 : HasDerivAt (fun τ ↦ (a + τ) * Real.log (a + τ))
          (1 * Real.log (a + s) + (a + s) * (1 / (a + s))) s := h1.fun_mul (h1.log hapos.ne')
      have h4 : HasDerivAt g (Real.log (a + s) - Real.log a) s := by
        have hsub := (h3.sub_const (a * Real.log a)).fun_sub
          ((hasDerivAt_id s).const_mul (Real.log a + 1))
        refine hsub.congr_deriv ?_
        field_simp [hapos.ne']; ring
      exact h4.hasDerivWithinAt
  have hg_bd := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le hg_der
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hlog_lip s hs)
    left_mem_uIcc right_mem_uIcc
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hg_bd
  calc |g h| ≤ 2 / m * |h| * |h| := hg_bd
    _ = 2 / m * |h| ^ 2 := by ring
    _ = 2 / m * h ^ 2 := by rw [sq_abs]

/-- **Banach-space Fréchet first variation of `mckeanVlasovFreeEnergy`** on `C(AddCircle L, ℝ)`. -/
theorem mckeanVlasov_freeEnergy_firstVariation_eq (L : ℝ) [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : Integrable V) (hW : Integrable W)
    (heven : ∀ z, W (-z) = W z) (ρ : C(AddCircle L, ℝ)) (hpos : ∀ x, 0 < ρ x) :
    HasFDerivAt (fun u : C(AddCircle L, ℝ) ↦ mckeanVlasovFreeEnergy L β V W u)
      (mckeanVlasovFirstVariationCLM L β hV hW ρ hpos) ρ := by
  obtain ⟨x_min, -, hxmin⟩ := isCompact_univ.exists_isMinOn ⟨0, mem_univ 0⟩
    ρ.continuous.continuousOn
  set m : ℝ := ρ x_min
  have hm_pos : 0 < m := hpos x_min
  have hm_le : ∀ x : AddCircle L, m ≤ ρ x := fun x ↦ hxmin (mem_univ x)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K_quad : ℝ := (1 / 2 : ℝ) * L * (∫ y : AddCircle L, |W y|) + |β⁻¹| * L * (2 / m)
  have hK_nn : 0 ≤ K_quad := by
    have hL : 0 ≤ L := (Fact.out : 0 < L).le
    have hintW : 0 ≤ ∫ y : AddCircle L, |W y| := integral_nonneg fun _ ↦ abs_nonneg _
    positivity
  set δ : ℝ := min (m / 2) (c / (K_quad + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hm_pos) (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : C(AddCircle L, ℝ)) hδ_pos] with η hη_ball
  rw [Metric.mem_ball, dist_zero_right] at hη_ball
  have hη_m2 : ‖η‖ ≤ m / 2 := (hη_ball.trans_le (min_le_left _ _)).le
  have hη_c : K_quad * ‖η‖ ≤ c := by
    have hlt : ‖η‖ ≤ c / (K_quad + 1) := (hη_ball.trans_le (min_le_right _ _)).le
    refine (mul_le_mul_of_nonneg_left hlt hK_nn).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hpt_pos : ∀ x : AddCircle L, 0 < ρ x + η x := fun x ↦ by
    have h1 : -‖η‖ ≤ η x := (abs_le.1 (by simpa [Real.norm_eq_abs] using η.norm_coe_le_norm x)).1
    linarith [hm_le x]
  have hpot_diff : (∫ x : AddCircle L, V x * (ρ + η : C(AddCircle L, ℝ)) x) -
      (∫ x : AddCircle L, V x * ρ x) = ∫ x : AddCircle L, V x * η x := by
    rw [← integral_sub_fn (integrable_mul_cont hV (ρ + η)) (integrable_mul_cont hV ρ)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [ContinuousMap.add_apply]; ring)
  have hconv_add : ∀ x : AddCircle L,
      McKeanVlasov.periodicConv L W (ρ + η : C(AddCircle L, ℝ)) x =
        McKeanVlasov.periodicConv L W ρ x + McKeanVlasov.periodicConv L W η x := fun x ↦ by
    rw [McKeanVlasov.periodicConv_comm W (ρ + η : C(AddCircle L, ℝ)),
      McKeanVlasov.periodicConv_comm W ρ, McKeanVlasov.periodicConv_comm W η]
    simp only [McKeanVlasov.periodicConv_def]
    have hi : ∀ u : C(AddCircle L, ℝ), Integrable (fun y : AddCircle L ↦ u (x - y) * W y) :=
      fun u ↦ by
        have hm := integrable_mul_cont hW ⟨fun y ↦ u (x - y), u.continuous.comp (by fun_prop)⟩
        exact hm.congr (Eventually.of_forall fun y ↦ mul_comm _ _)
    rw [← integral_add_fn (hi ρ) (hi η)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      simp only [ContinuousMap.add_apply]; ring)
  have hint_inter : (1 / 2 : ℝ) *
        (∫ x : AddCircle L, (ρ + η : C(AddCircle L, ℝ)) x *
          McKeanVlasov.periodicConv L W (ρ + η : C(AddCircle L, ℝ)) x) -
      (1 / 2 : ℝ) * (∫ x : AddCircle L, ρ x * McKeanVlasov.periodicConv L W ρ x) -
      (∫ x : AddCircle L, McKeanVlasov.periodicConv L W ρ x * η x) =
      (1 / 2 : ℝ) * ∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W η x := by
    have hcρ := continuous_periodicConv_cont hW ρ
    have hcη := continuous_periodicConv_cont hW η
    have h1 : Integrable (fun x : AddCircle L ↦ ρ x * McKeanVlasov.periodicConv L W ρ x) :=
      integrable_of_continuous_addCircle (ρ.continuous.mul hcρ)
    have h2 : Integrable (fun x : AddCircle L ↦ ρ x * McKeanVlasov.periodicConv L W η x) :=
      integrable_of_continuous_addCircle (ρ.continuous.mul hcη)
    have h3 : Integrable (fun x : AddCircle L ↦ η x * McKeanVlasov.periodicConv L W ρ x) :=
      integrable_of_continuous_addCircle (η.continuous.mul hcρ)
    have h4 : Integrable (fun x : AddCircle L ↦ η x * McKeanVlasov.periodicConv L W η x) :=
      integrable_of_continuous_addCircle (η.continuous.mul hcη)
    have h12 : Integrable (fun x : AddCircle L ↦
        ρ x * McKeanVlasov.periodicConv L W ρ x + ρ x * McKeanVlasov.periodicConv L W η x) :=
      h1.add h2
    have h34 : Integrable (fun x : AddCircle L ↦
        η x * McKeanVlasov.periodicConv L W ρ x + η x * McKeanVlasov.periodicConv L W η x) :=
      h3.add h4
    have hexp_fn : (fun x : AddCircle L ↦ (ρ + η : C(AddCircle L, ℝ)) x *
          McKeanVlasov.periodicConv L W (ρ + η : C(AddCircle L, ℝ)) x) =
        fun x ↦ (ρ x * McKeanVlasov.periodicConv L W ρ x +
          ρ x * McKeanVlasov.periodicConv L W η x) +
          (η x * McKeanVlasov.periodicConv L W ρ x +
            η x * McKeanVlasov.periodicConv L W η x) := by
      ext x; rw [hconv_add x, ContinuousMap.add_apply]; ring
    rw [hexp_fn, integral_add_fn h12 h34, integral_add_fn h1 h2, integral_add_fn h3 h4,
      integral_mul_periodicConv_comm hW heven ρ η,
      show (∫ x : AddCircle L, McKeanVlasov.periodicConv L W ρ x * η x) =
        ∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W ρ x from
        integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
    ring
  have hquad_bd : |(1 / 2 : ℝ) * ∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W η x| ≤
      (1 / 2 : ℝ) * L * (∫ y : AddCircle L, |W y|) * ‖η‖ ^ 2 := by
    have hcη := continuous_periodicConv_cont hW η
    have hpt_conv : ∀ x : AddCircle L,
        |McKeanVlasov.periodicConv L W η x| ≤ ‖η‖ * ∫ y : AddCircle L, |W y| := fun x ↦ by
      rw [McKeanVlasov.periodicConv_comm W η]
      exact McKeanVlasov.abs_periodicConv_le
        (fun y ↦ by simpa [Real.norm_eq_abs] using η.norm_coe_le_norm y) hW x
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hint_le : |∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W η x| ≤
        L * (‖η‖ ^ 2 * ∫ y : AddCircle L, |W y|) := by
      calc |∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W η x|
          ≤ ∫ x : AddCircle L, ‖η x * McKeanVlasov.periodicConv L W η x‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle L, ‖η‖ ^ 2 * ∫ y : AddCircle L, |W y| := by
            refine integral_mono (integrable_of_continuous_addCircle (η.continuous.mul hcη)).norm
              (integrable_const _) fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            have hx1 : |η x| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using η.norm_coe_le_norm x
            exact (mul_le_mul hx1 (hpt_conv x) (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
        _ = L * (‖η‖ ^ 2 * ∫ y : AddCircle L, |W y|) := by
            rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
              ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
  set ρη : C(AddCircle L, ℝ) := ρ + η
  set ent : C(AddCircle L, ℝ) → AddCircle L → ℝ := fun u x ↦ u x * Real.log (u x)
  have hent_bd : |β⁻¹ * (∫ x, ent ρη x) - β⁻¹ * (∫ x, ent ρ x) -
        (∫ x : AddCircle L, β⁻¹ * (Real.log (ρ x) + 1) * η x)| ≤
      |β⁻¹| * L * (2 / m) * ‖η‖ ^ 2 := by
    have hi1 : Integrable (ent ρη) := integrable_of_continuous_addCircle
      (ρη.continuous.mul (ρη.continuous.log fun x ↦ (hpt_pos x).ne'))
    have hi2 : Integrable (ent ρ) := integrable_of_continuous_addCircle
      (ρ.continuous.mul (ρ.continuous.log fun x ↦ (hpos x).ne'))
    have hi12 : Integrable (fun x ↦ ent ρη x - ent ρ x) := hi1.sub hi2
    have hi3 : Integrable (fun x : AddCircle L ↦ (Real.log (ρ x) + 1) * η x) :=
      integrable_of_continuous_addCircle
        (((ρ.continuous.log fun x ↦ (hpos x).ne').add continuous_const).mul η.continuous)
    have hpull : (∫ x : AddCircle L, β⁻¹ * (Real.log (ρ x) + 1) * η x) =
        β⁻¹ * ∫ x : AddCircle L, (Real.log (ρ x) + 1) * η x := by
      simp_rw [mul_assoc]; exact integral_const_mul β⁻¹ _
    rw [hpull, show β⁻¹ * (∫ x, ent ρη x) - β⁻¹ * (∫ x, ent ρ x) -
        β⁻¹ * (∫ x : AddCircle L, (Real.log (ρ x) + 1) * η x) =
        β⁻¹ * (((∫ x, ent ρη x) - (∫ x, ent ρ x)) -
          (∫ x : AddCircle L, (Real.log (ρ x) + 1) * η x)) by ring,
      ← integral_sub_fn hi1 hi2, ← integral_sub_fn hi12 hi3, abs_mul]
    have hint_rem : |∫ x : AddCircle L, ((ent ρη x - ent ρ x) - (Real.log (ρ x) + 1) * η x)| ≤
        L * (2 / m * ‖η‖ ^ 2) := by
      calc |∫ x : AddCircle L, ((ent ρη x - ent ρ x) - (Real.log (ρ x) + 1) * η x)|
          ≤ ∫ x : AddCircle L, ‖(ent ρη x - ent ρ x) - (Real.log (ρ x) + 1) * η x‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle L, 2 / m * ‖η‖ ^ 2 := by
            refine integral_mono (hi12.sub hi3).norm (integrable_const _) fun x ↦ ?_
            rw [Real.norm_eq_abs]; dsimp only [ent, ρη]; rw [ContinuousMap.add_apply]
            have hx_abs : |η x| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using η.norm_coe_le_norm x
            have hx_sq : η x ^ 2 ≤ ‖η‖ ^ 2 := by
              rw [← sq_abs (η x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
            exact (abs_mul_log_taylor_bound hm_pos (hm_le x) (hx_abs.trans hη_m2)).trans
              (mul_le_mul_of_nonneg_left hx_sq (by positivity))
        _ = L * (2 / m * ‖η‖ ^ 2) := by
            rw [integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
              ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
    exact (mul_le_mul_of_nonneg_left hint_rem (abs_nonneg _)).trans_eq (by ring)
  have hclm_split : mckeanVlasovFirstVariationCLM L β hV hW ρ hpos η =
      (∫ x : AddCircle L, V x * η x) +
        (∫ x : AddCircle L, McKeanVlasov.periodicConv L W ρ x * η x) +
        (∫ x : AddCircle L, β⁻¹ * (Real.log (ρ x) + 1) * η x) := by
    rw [mckeanVlasovFirstVariationCLM_apply]
    have hiV : Integrable (fun x : AddCircle L ↦ V x * η x) := integrable_mul_cont hV η
    have hiC : Integrable (fun x : AddCircle L ↦ McKeanVlasov.periodicConv L W ρ x * η x) :=
      integrable_of_continuous_addCircle ((continuous_periodicConv_cont hW ρ).mul η.continuous)
    have hiVC : Integrable (fun x : AddCircle L ↦
        V x * η x + McKeanVlasov.periodicConv L W ρ x * η x) := hiV.add hiC
    have hiL : Integrable (fun x : AddCircle L ↦ β⁻¹ * (Real.log (ρ x) + 1) * η x) :=
      integrable_of_continuous_addCircle
        ((continuous_const.mul ((ρ.continuous.log fun x ↦ (hpos x).ne').add continuous_const)).mul
          η.continuous)
    have hfn : (fun x : AddCircle L ↦ mckeanVlasovFirstVariation L β V W ρ x * η x) =
        fun x ↦ (V x * η x + McKeanVlasov.periodicConv L W ρ x * η x) +
          β⁻¹ * (Real.log (ρ x) + 1) * η x := by
      ext x; rw [mckeanVlasovFirstVariation_apply]; ring
    rw [hfn, integral_add_fn hiVC hiL, integral_add_fn hiV hiC]
  have htot_eq : mckeanVlasovFreeEnergy L β V W ρη - mckeanVlasovFreeEnergy L β V W ρ -
        mckeanVlasovFirstVariationCLM L β hV hW ρ hpos η =
      ((1 / 2 : ℝ) * ∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W η x) +
        (β⁻¹ * (∫ x, ent ρη x) - β⁻¹ * (∫ x, ent ρ x) -
          (∫ x : AddCircle L, β⁻¹ * (Real.log (ρ x) + 1) * η x)) := by
    rw [mckeanVlasovFreeEnergy_def, mckeanVlasovFreeEnergy_def, hclm_split]
    dsimp only [ent, ρη]; linarith [hpot_diff, hint_inter]
  rw [htot_eq, Real.norm_eq_abs]
  calc |((1 / 2 : ℝ) * ∫ x : AddCircle L, η x * McKeanVlasov.periodicConv L W η x) +
          (β⁻¹ * (∫ x, ent ρη x) - β⁻¹ * (∫ x, ent ρ x) -
            (∫ x : AddCircle L, β⁻¹ * (Real.log (ρ x) + 1) * η x))|
      ≤ (1 / 2 : ℝ) * L * (∫ y : AddCircle L, |W y|) * ‖η‖ ^ 2 +
          |β⁻¹| * L * (2 / m) * ‖η‖ ^ 2 := (abs_add_le _ _).trans (add_le_add hquad_bd hent_bd)
    _ = (K_quad * ‖η‖) * ‖η‖ := by dsimp [K_quad]; ring
    _ ≤ c * ‖η‖ := mul_le_mul_of_nonneg_right hη_c (norm_nonneg η)

/-- Directional Gâteaux derivative of `mckeanVlasovFreeEnergy` along `ε ↦ ρ + ε • η` at `ε = 0`. -/
theorem hasDerivAt_mckeanVlasovFreeEnergy (L : ℝ) [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : Integrable V) (hW : Integrable W)
    (heven : ∀ z, W (-z) = W z) (ρ : C(AddCircle L, ℝ)) (hpos : ∀ x, 0 < ρ x)
    (η : C(AddCircle L, ℝ)) :
    HasDerivAt (fun ε : ℝ ↦ mckeanVlasovFreeEnergy L β V W (fun x ↦ ρ x + ε * η x))
      (∫ x : AddCircle L, mckeanVlasovFirstVariation L β V W ρ x * η x) 0 := by
  have hline : HasDerivAt (fun ε : ℝ ↦ ρ + ε • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add ρ
  have hfder : HasFDerivAt (fun u : C(AddCircle L, ℝ) ↦ mckeanVlasovFreeEnergy L β V W u)
      (mckeanVlasovFirstVariationCLM L β hV hW ρ hpos) (ρ + (0 : ℝ) • η) := by
    simpa only [zero_smul, add_zero] using
      mckeanVlasov_freeEnergy_firstVariation_eq L β hV hW heven ρ hpos
  exact (HasFDerivAt.comp_hasDerivAt 0 hfder hline).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ by
      change mckeanVlasovFreeEnergy L β V W (fun x ↦ ρ x + ε * η x) =
        mckeanVlasovFreeEnergy L β V W (⇑(ρ + ε • η))
      congr 1)

/-- On zero-mean perturbations (`∫ η = 0`), the additive constant `β⁻¹` drops out. -/
theorem mckeanVlasovFirstVariationCLM_zero_mean (L : ℝ) [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : Integrable V) (hW : Integrable W)
    (ρ : C(AddCircle L, ℝ)) (hpos : ∀ x, 0 < ρ x) {η : C(AddCircle L, ℝ)}
    (hmean : ∫ x : AddCircle L, η x = 0) :
    mckeanVlasovFirstVariationCLM L β hV hW ρ hpos η =
      ∫ x : AddCircle L,
        (V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * Real.log (ρ x)) * η x := by
  rw [mckeanVlasovFirstVariationCLM_apply]
  have hmain_int : Integrable (fun x : AddCircle L ↦
      V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * Real.log (ρ x)) :=
    (hV.add (integrable_of_continuous_addCircle (continuous_periodicConv_cont hW ρ))).add
      (integrable_of_continuous_addCircle
        (continuous_const.mul (ρ.continuous.log fun x ↦ (hpos x).ne')))
  have hi_main : Integrable (fun x : AddCircle L ↦
      (V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * Real.log (ρ x)) * η x) :=
    integrable_mul_cont hmain_int η
  have hi_const : Integrable (fun x : AddCircle L ↦ β⁻¹ * η x) :=
    (integrable_of_continuous_addCircle η.continuous).const_mul β⁻¹
  have hfn : (fun x : AddCircle L ↦ mckeanVlasovFirstVariation L β V W ρ x * η x) =
      fun x ↦ (V x + McKeanVlasov.periodicConv L W ρ x + β⁻¹ * Real.log (ρ x)) * η x +
        β⁻¹ * η x := by
    ext x; rw [mckeanVlasovFirstVariation_apply]; ring
  rw [hfn, integral_add_fn hi_main hi_const, integral_const_mul, hmean, mul_zero, add_zero]

/-- **Zero-mean free-energy criticality ↔ stationary McKean–Vlasov PDE ↔ `consistencyMap`.** -/
theorem mckeanVlasov_criticalPoint_iff_consistencyMap {L : ℝ} [Fact (0 < L)]
    {β κ : ℝ} (hβ : 0 < β) {W : AddCircle L → ℝ} (hW : Integrable W)
    {ρ : AddCircle L → ℝ} (hρ2 : ContDiff ℝ 2 (McKeanVlasov.torusLift L ρ))
    (hpos : ∀ x, 0 < ρ x) (hmass : ∫ x : AddCircle L, ρ x = 1) :
    let ρC : C(AddCircle L, ℝ) :=
      ⟨ρ, McKeanVlasov.continuous_iff_continuous_torusLift.mpr hρ2.continuous⟩
    (∀ η : C(AddCircle L, ℝ), (∫ x : AddCircle L, η x) = 0 →
      mckeanVlasovFirstVariationCLM L β (integrable_zero _ _ _) (hW.smul κ) ρC hpos η = 0) ↔
      McKeanVlasov.IsStationaryMcKeanVlasov L β⁻¹ κ W ρ ∧
        McKeanVlasov.consistencyMap L β⁻¹ κ W ρ = ρ := by
  intro ρC
  have hstat_iff := McKeanVlasov.isStationaryMcKeanVlasov_iff_consistencyMap_eq (κ := κ)
    (inv_pos.2 hβ) hW hρ2 hpos hmass
  set g : AddCircle L → ℝ := fun x ↦ κ * McKeanVlasov.periodicConv L W ρ x + β⁻¹ * Real.log (ρ x)
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_periodicConv_cont hW ρC)).add
      (continuous_const.mul (ρC.continuous.log fun x ↦ (hpos x).ne'))
  have hκconv : ∀ x : AddCircle L,
      McKeanVlasov.periodicConv L (κ • W) ρ x = κ * McKeanVlasov.periodicConv L W ρ x := fun x ↦ by
    simp only [McKeanVlasov.periodicConv_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul]
  constructor
  · intro hcrit
    set c : ℝ := L⁻¹ * ∫ y : AddCircle L, g y
    let η₀ : C(AddCircle L, ℝ) := ⟨fun x ↦ g x - c, hg_cont.sub continuous_const⟩
    have hη₀_mean : ∫ x : AddCircle L, η₀ x = 0 := by
      change ∫ x : AddCircle L, (g x - c) = 0
      rw [integral_sub_fn (integrable_of_continuous_addCircle hg_cont) (integrable_const c),
        integral_const, smul_eq_mul, Measure.real_def, AddCircle.measure_univ,
        ENNReal.toReal_ofReal (Fact.out : 0 < L).le]
      dsimp [c]; have hL_ne : L ≠ 0 := (Fact.out : 0 < L).ne'; field_simp; ring
    have hzero := hcrit η₀ hη₀_mean
    rw [mckeanVlasovFirstVariationCLM_zero_mean L β (integrable_zero _ _ _) (hW.smul κ) ρC hpos
      hη₀_mean] at hzero
    have hg_rew : ∀ x : AddCircle L,
        ((0 : AddCircle L → ℝ) x + McKeanVlasov.periodicConv L (κ • W) ρC x +
          β⁻¹ * Real.log (ρC x)) = g x := fun x ↦ by
      change 0 + McKeanVlasov.periodicConv L (κ • W) ρ x + β⁻¹ * Real.log (ρ x) = g x
      rw [zero_add, hκconv x]
    simp_rw [hg_rew] at hzero
    have hsq_int : ∫ x : AddCircle L, (g x - c) ^ 2 = 0 := by
      have hid : (fun x : AddCircle L ↦ (g x - c) ^ 2) = fun x ↦ g x * η₀ x - c * η₀ x := by
        ext x; change (g x - c) ^ 2 = g x * (g x - c) - c * (g x - c); ring
      have hi1 : Integrable (fun x : AddCircle L ↦ g x * η₀ x) :=
        integrable_of_continuous_addCircle (hg_cont.mul η₀.continuous)
      have hi2 : Integrable (fun x : AddCircle L ↦ c * η₀ x) :=
        (integrable_of_continuous_addCircle η₀.continuous).const_mul c
      rw [hid, integral_sub_fn hi1 hi2, hzero, integral_const_mul, hη₀_mean, mul_zero, sub_zero]
    have hcont_sq : Continuous (fun x : AddCircle L ↦ (g x - c) ^ 2) :=
      (hg_cont.sub continuous_const).pow 2
    have hae0 : (fun x : AddCircle L ↦ (g x - c) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_of_continuous_addCircle hcont_sq)).mp hsq_int
    have hpt0 : ∀ x : AddCircle L, g x = c := fun x ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        (congr_fun ((hcont_sq.ae_eq_iff_eq volume continuous_zero).mp hae0) x))
    have hstat : McKeanVlasov.IsStationaryMcKeanVlasov L β⁻¹ κ W ρ := fun x ↦ by
      have hfn_eq : (fun y : AddCircle L ↦ β⁻¹ * Real.log (ρ y) +
          κ * McKeanVlasov.periodicConv L W ρ y) = fun _ ↦ c := by ext y; linarith [hpt0 y]
      simp_rw [hfn_eq, McKeanVlasov.torusDeriv_const, Pi.zero_apply, mul_zero]
      change McKeanVlasov.torusDeriv L (fun _ : AddCircle L ↦ (0 : ℝ)) x = 0
      rw [McKeanVlasov.torusDeriv_const, Pi.zero_apply]
    exact ⟨hstat, hstat_iff.mp hstat⟩
  · rintro ⟨_, hfix⟩ η hmean
    rw [mckeanVlasovFirstVariationCLM_zero_mean L β (integrable_zero _ _ _) (hW.smul κ) ρC hpos
      hmean]
    have hZ_pos : 0 < McKeanVlasov.partitionFun L β⁻¹ κ W ρ :=
      McKeanVlasov.partitionFun_pos β⁻¹ κ hW ρC.continuous
    set c₀ : ℝ := -(β⁻¹ * Real.log (McKeanVlasov.partitionFun L β⁻¹ κ W ρ))
    have hc_fn : ∀ x : AddCircle L,
        ((0 : AddCircle L → ℝ) x + McKeanVlasov.periodicConv L (κ • W) ρC x +
          β⁻¹ * Real.log (ρC x)) = c₀ := fun x ↦ by
      change 0 + McKeanVlasov.periodicConv L (κ • W) ρ x + β⁻¹ * Real.log (ρ x) = c₀
      rw [zero_add, hκconv x]
      have hρx : ρ x = Real.exp (-(β⁻¹)⁻¹ * κ * McKeanVlasov.periodicConv L W ρ x) /
          McKeanVlasov.partitionFun L β⁻¹ κ W ρ := by
        simpa only [McKeanVlasov.consistencyMap_def] using (congr_fun hfix x).symm
      rw [hρx, Real.log_div (Real.exp_ne_zero _) hZ_pos.ne', Real.log_exp]
      have hβ_ne : β ≠ 0 := hβ.ne'
      dsimp [c₀]; rw [inv_inv]; field_simp; ring
    simp_rw [hc_fn]
    rw [integral_const_mul, hmean, mul_zero]

/-- Hilbert-space Fréchet derivative of `v ↦ ½ ⟪v, periodicConvL2CLM L W v⟫_ℝ` on `L²`. -/
theorem hasFDerivAt_interactionEnergyL2 (L : ℝ) [Fact (0 < L)]
    (W : Lp ℝ 2 (volume : Measure (AddCircle L)))
    (heven : ∀ z, (W : AddCircle L → ℝ) (-z) = (W : AddCircle L → ℝ) z)
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) :
    HasFDerivAt (fun v : Lp ℝ 2 (volume : Measure (AddCircle L)) ↦
        (1 / 2 : ℝ) * ⟪v, McKeanVlasov.periodicConvL2CLM L W v⟫_ℝ)
      (innerSL ℝ (McKeanVlasov.periodicConvL2CLM L W u)) u := by
  have hW_int : Integrable (W : AddCircle L → ℝ) := (Lp.memLp W).integrable one_le_two
  have hdense : DenseRange
      (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (volume : Measure (AddCircle L)) ℝ ENNReal.ofNat_ne_top
  have hcont_pair : ∀ vC wC : C(AddCircle L, ℝ),
      ⟪ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ vC,
        McKeanVlasov.periodicConvL2CLM L W
          (ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℝ wC)⟫_ℝ =
      ∫ x : AddCircle L, vC x * McKeanVlasov.periodicConv L W wC x := fun vC wC ↦ by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume vC,
      McKeanVlasov.periodicConvL2CLM_ae_eq L W (ContinuousMap.toLp 2 volume ℝ wC)]
      with x hxv hxK
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hxv, hxK, mul_comm]
    congr 1
    rw [McKeanVlasov.periodicConv_def, McKeanVlasov.periodicConv_def]
    exact integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume wC).mono
      fun y hy ↦ by dsimp only; rw [hy])
  have hsymm_cont : ∀ vC : C(AddCircle L, ℝ), ∀ w : Lp ℝ 2 (volume : Measure (AddCircle L)),
      ⟪ContinuousMap.toLp 2 volume ℝ vC, McKeanVlasov.periodicConvL2CLM L W w⟫_ℝ =
        ⟪McKeanVlasov.periodicConvL2CLM L W (ContinuousMap.toLp 2 volume ℝ vC), w⟫_ℝ :=
    fun vC w ↦ congr_fun (DenseRange.equalizer hdense
      (continuous_const.inner (McKeanVlasov.periodicConvL2CLM L W).continuous)
      ((continuous_const : Continuous fun _ ↦
        McKeanVlasov.periodicConvL2CLM L W (ContinuousMap.toLp 2 volume ℝ vC)).inner continuous_id)
      (funext fun wC ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [hcont_pair vC wC, real_inner_comm _ (McKeanVlasov.periodicConvL2CLM L W _),
          hcont_pair wC vC]
        exact integral_mul_periodicConv_comm hW_int heven vC wC)) w
  have hsymm : ∀ v w : Lp ℝ 2 (volume : Measure (AddCircle L)),
      ⟪v, McKeanVlasov.periodicConvL2CLM L W w⟫_ℝ =
        ⟪McKeanVlasov.periodicConvL2CLM L W v, w⟫_ℝ :=
    fun v w ↦ congr_fun (DenseRange.equalizer hdense
      (continuous_id.inner (continuous_const : Continuous fun _ ↦
        McKeanVlasov.periodicConvL2CLM L W w))
      ((McKeanVlasov.periodicConvL2CLM L W).continuous.inner continuous_const)
      (funext fun vC ↦ hsymm_cont vC w)) v
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := (1 / 2 : ℝ) * ‖McKeanVlasov.periodicConvL2CLM L W‖
  have hK_nn : 0 ≤ K := by positivity
  have hrad : 0 < c / (K + 1) := div_pos hc (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ 2 (volume : Measure (AddCircle L))) hrad]
    with η hη
  rw [Metric.mem_ball, dist_zero_right] at hη
  have hquad_id : (1 / 2 : ℝ) * ⟪u + η, McKeanVlasov.periodicConvL2CLM L W (u + η)⟫_ℝ -
        (1 / 2 : ℝ) * ⟪u, McKeanVlasov.periodicConvL2CLM L W u⟫_ℝ -
        innerSL ℝ (McKeanVlasov.periodicConvL2CLM L W u) η =
      (1 / 2 : ℝ) * ⟪η, McKeanVlasov.periodicConvL2CLM L W η⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, innerSL_apply_apply,
      hsymm u η, real_inner_comm (McKeanVlasov.periodicConvL2CLM L W u) η]
    ring
  have hKη : K * ‖η‖ ≤ c := by
    refine (mul_le_mul_of_nonneg_left hη.le hK_nn).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  rw [hquad_id, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |⟪η, McKeanVlasov.periodicConvL2CLM L W η⟫_ℝ|
      ≤ (1 / 2 : ℝ) * (‖η‖ * ‖McKeanVlasov.periodicConvL2CLM L W η‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) * (‖η‖ * (‖McKeanVlasov.periodicConvL2CLM L W‖ * ‖η‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          (by positivity)
    _ = (K * ‖η‖) * ‖η‖ := by dsimp [K]; ring
    _ ≤ c * ‖η‖ := mul_le_mul_of_nonneg_right hKη (norm_nonneg η)

end McKeanVlasovFirstVariation

/-! ### 2. Neumann & McKean–Vlasov Fokker–Planck Entropy Dissipation and `W_2` `EVI_λ` Decay -/

section FokkerPlanckDissipation

/-- Relative entropy `∫ ρ(x) (log ρ(x) - S_∞(x)) dμ(x)`. -/
def fokkerPlanckRelativeEntropy {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Sinf ρ : E → ℝ) : ℝ :=
  ∫ x, ρ x * (Real.log (ρ x) - Sinf x) ∂μ

/-- Definitional unfolding of `fokkerPlanckRelativeEntropy`. -/
theorem fokkerPlanckRelativeEntropy_def {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (Sinf ρ : E → ℝ) :
    fokkerPlanckRelativeEntropy μ Sinf ρ = ∫ x, ρ x * (Real.log (ρ x) - Sinf x) ∂μ := by rfl

/-- Relative Fisher information `∫ ρ(x) ‖∇S_∞(x) - ∇ log ρ(x)‖² dμ(x)`. -/
def fokkerPlanckFisherInfo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (Sinf ρ : E → ℝ) : ℝ :=
  ∫ x, ρ x * ‖gradient Sinf x - FokkerPlanck.logGrad ρ x‖ ^ 2 ∂μ

/-- Definitional unfolding of `fokkerPlanckFisherInfo`. -/
theorem fokkerPlanckFisherInfo_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (Sinf ρ : E → ℝ) :
    fokkerPlanckFisherInfo μ Sinf ρ =
      ∫ x, ρ x * ‖gradient Sinf x - FokkerPlanck.logGrad ρ x‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `fokkerPlanckFisherInfo` for `μ`-a.e. nonnegative densities `ρ`. -/
theorem fokkerPlanckFisherInfo_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} (Sinf : E → ℝ) {ρ : E → ℝ}
    (hρ : 0 ≤ᵐ[μ] ρ) : 0 ≤ fokkerPlanckFisherInfo μ Sinf ρ := by
  rw [fokkerPlanckFisherInfo_def]
  exact integral_nonneg_of_ae (hρ.mono fun _ hx ↦ mul_nonneg hx (sq_nonneg _))

/-- At the Boltzmann–Gibbs equilibrium `ρ = exp ∘ Sinf`, relative Fisher information vanishes. -/
theorem fokkerPlanckFisherInfo_eq_zero_of_equilibrium {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (Sinf : E → ℝ) :
    fokkerPlanckFisherInfo μ Sinf (Real.exp ∘ Sinf) = 0 := by
  rw [fokkerPlanckFisherInfo_def]
  have hlog : (fun y : E ↦ Real.log ((Real.exp ∘ Sinf) y)) = Sinf :=
    funext fun y ↦ Real.log_exp (Sinf y)
  have hzero : (fun x : E ↦ (Real.exp ∘ Sinf) x *
      ‖gradient Sinf x - FokkerPlanck.logGrad (Real.exp ∘ Sinf) x‖ ^ 2) = fun _ ↦ 0 := by
    ext x; rw [FokkerPlanck.logGrad_apply, hlog, sub_self]; simp
  rw [hzero]; simp only [integral_zero]

/-- Kinetic-energy identity expressing `fokkerPlanckFisherInfo` via `FokkerPlanck.fpVelocity`. -/
theorem fokkerPlanckFisherInfo_eq_integral_fpVelocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] {μ : Measure E}
    {Sinf : E → ℝ} {ρ : ℝ → E → ℝ} {t : ℝ}
    (hS : ∀ᵐ x ∂μ, DifferentiableAt ℝ Sinf x)
    (hρ : ∀ᵐ x ∂μ, DifferentiableAt ℝ (ρ t) x ∧ 0 < ρ t x) :
    fokkerPlanckFisherInfo μ Sinf (ρ t) =
      ∫ x, ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2 ∂μ := by
  rw [fokkerPlanckFisherInfo_def]
  refine integral_congr_ae ?_
  filter_upwards [hS, hρ] with x hxS ⟨hxρ, hpos⟩
  rw [FokkerPlanck.fpVelocity_eq_sub_logGrad hxS (hxρ.log hpos.ne')]

private lemma trace_fderiv_gradient_eq_lap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E) = Δ f x := by
  have hgrad_eq : gradient f = fun y ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) := by rfl
  have hfg : fderiv ℝ (gradient f) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hf.hasFDerivAt).fderiv
  set b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner (fderiv ℝ (gradient f) x : E →ₗ[ℝ] E) b,
    TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, hfg, ContinuousLinearMap.comp_apply]
  change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x (b i))⟫_ℝ = _
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- **Pointwise classical de Bruijn / Bakry–Émery entropy-production identity.** -/
theorem hasDerivAt_entropyDensity_of_isClassicalFokkerPlanckOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {Sinf : E → ℝ} {ρ : ℝ → E → ℝ}
    (hfp : FokkerPlanck.IsClassicalFokkerPlanckOn Ω Sinf ρ)
    {t : ℝ} (ht : 0 < t) {x : E} (hx : x ∈ Ω)
    (hSinf : ContDiffAt ℝ 2 Sinf x) (hρ : ContDiffAt ℝ 2 (ρ t) x) (hpos : 0 < ρ t x) :
    HasDerivAt (fun s ↦ ρ s x * (Real.log (ρ s x) - Sinf x))
      (-LinearMap.trace ℝ E
          (fderiv ℝ (fun y ↦
            (Real.log (ρ t y) - Sinf y + 1) • FokkerPlanck.fpFlux Sinf (ρ t) y) x : E →ₗ[ℝ] E) -
        ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2) t := by
  set dt_ρ : ℝ := Δ (ρ t) x -
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ρ t y • gradient Sinf y) x : E →ₗ[ℝ] E)
  have hdt : HasDerivAt (fun s ↦ ρ s x) dt_ρ t :=
    (FokkerPlanck.isClassicalFokkerPlanckOn_iff Ω Sinf ρ).1 hfp t ht x hx
  have hlog_t : HasDerivAt (fun s ↦ Real.log (ρ s x) - Sinf x) (dt_ρ / ρ t x) t := by
    simpa only [sub_zero] using (hdt.log hpos.ne').sub_const (Sinf x)
  have hprod : HasDerivAt (fun s ↦ ρ s x * (Real.log (ρ s x) - Sinf x))
      (dt_ρ * (Real.log (ρ t x) - Sinf x + 1)) t :=
    (hdt.fun_mul hlog_t).congr_deriv (by field_simp [hpos.ne'])
  refine hprod.congr_deriv ?_
  have hρd : DifferentiableAt ℝ (ρ t) x := hρ.differentiableAt (by norm_num)
  have hSd : DifferentiableAt ℝ Sinf x := hSinf.differentiableAt (by norm_num)
  have hρ_fd : DifferentiableAt ℝ (fderiv ℝ (ρ t)) x :=
    (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hS_fd : DifferentiableAt ℝ (fderiv ℝ Sinf) x :=
    (hSinf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgradρ_d :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x hρ_fd
  have hgradS_d :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.differentiableAt.comp x hS_fd
  have hdrift_d : DifferentiableAt ℝ (fun y ↦ ρ t y • gradient Sinf y) x := hρd.smul hgradS_d
  have hflux_d : DifferentiableAt ℝ (FokkerPlanck.fpFlux Sinf (ρ t)) x := by
    rw [FokkerPlanck.fpFlux_def]; exact hdrift_d.sub hgradρ_d
  set ψ : E → ℝ := fun y ↦ Real.log (ρ t y) - Sinf y + 1
  have hlog_d : DifferentiableAt ℝ (fun y ↦ Real.log (ρ t y)) x := hρd.log hpos.ne'
  have hψ_d : DifferentiableAt ℝ ψ x := (hlog_d.fun_sub hSd).add_const 1
  have hdiv_ψ := TauCeti.trace_fderiv_smul hψ_d hflux_d
  have hdiv_flux : LinearMap.trace ℝ E (fderiv ℝ (FokkerPlanck.fpFlux Sinf (ρ t)) x : E →ₗ[ℝ] E) =
      -dt_ρ := by
    have hsub_fd : fderiv ℝ (FokkerPlanck.fpFlux Sinf (ρ t)) x =
        fderiv ℝ (fun y ↦ ρ t y • gradient Sinf y) x - fderiv ℝ (gradient (ρ t)) x := by
      rw [FokkerPlanck.fpFlux_def]; exact fderiv_fun_sub hdrift_d hgradρ_d
    rw [hsub_fd, ContinuousLinearMap.toLinearMap_sub, map_sub, trace_fderiv_gradient_eq_lap hρ_fd]
    dsimp [dt_ρ]; ring
  have hfderiv_ψ : fderiv ℝ ψ x (FokkerPlanck.fpFlux Sinf (ρ t) x) =
      -ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2 := by
    have hdψ : fderiv ℝ ψ x = fderiv ℝ (fun y ↦ Real.log (ρ t y)) x - fderiv ℝ Sinf x := by
      dsimp [ψ]; rw [fderiv_add_const, fderiv_fun_sub hlog_d hSd]
    rw [hdψ, _root_.sub_apply, inner_gradient_left.symm, inner_gradient_left.symm,
      ← FokkerPlanck.logGrad_apply, FokkerPlanck.fpFlux_eq_smul_fpVelocity hpos hSd hρd,
      FokkerPlanck.fpVelocity_eq_sub_logGrad hSd hlog_d]
    set v : E := gradient Sinf x - FokkerPlanck.logGrad (ρ t) x
    change ⟪FokkerPlanck.logGrad (ρ t) x, ρ t x • v⟫_ℝ - ⟪gradient Sinf x, ρ t x • v⟫_ℝ =
      -ρ t x * ‖v‖ ^ 2
    rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left,
      show FokkerPlanck.logGrad (ρ t) x - gradient Sinf x = -v by dsimp [v]; abel,
      inner_neg_left, real_inner_self_eq_norm_sq]
    ring
  change dt_ρ * ψ x =
    -LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ ψ y • FokkerPlanck.fpFlux Sinf (ρ t) y) x : E →ₗ[ℝ] E) -
      ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2
  rw [hdiv_ψ, hdiv_flux, hfderiv_ψ]; ring

/-- **Neumann Fokker–Planck relative-entropy dissipation (`d/dt H = -I`).** -/
theorem fokkerPlanck_relativeEntropy_dissipation {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Sinf : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfp : FokkerPlanck.IsClassicalFokkerPlanckOn Ω Sinf ρ)
    {t δ : ℝ} (hδ : 0 < δ) (htδ : δ < t)
    (hSinf : ∀ x ∈ Ω, ContDiffAt ℝ 2 Sinf x)
    (hρ : ∀ s ∈ Icc (t - δ) (t + δ), ∀ x ∈ Ω, ContDiffAt ℝ 2 (ρ s) x ∧ 0 < ρ s x)
    (hmeas : ∀ s ∈ Icc (t - δ) (t + δ),
      AEStronglyMeasurable (fun x ↦ ρ s x * (Real.log (ρ s x) - Sinf x)) (volume.restrict Ω))
    (hint_t : Integrable (fun x ↦ ρ t x * (Real.log (ρ t x) - Sinf x)) (volume.restrict Ω))
    {bound : EuclideanSpace ℝ (Fin d) → ℝ} (hbound_int : Integrable bound (volume.restrict Ω))
    (hdom : ∀ s ∈ Icc (t - δ) (t + δ), ∀ x ∈ Ω,
      |-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (fderiv ℝ (fun y ↦
            (Real.log (ρ s y) - Sinf y + 1) • FokkerPlanck.fpFlux Sinf (ρ s) y) x :
            EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) -
        ρ s x * ‖FokkerPlanck.fpVelocity Sinf ρ s x‖ ^ 2| ≤ bound x)
    (hdiv_meas : AEStronglyMeasurable
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦
          (Real.log (ρ t y) - Sinf y + 1) • FokkerPlanck.fpFlux Sinf (ρ t) y) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) (volume.restrict Ω))
    (hfish_int : Integrable
      (fun x ↦ ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2) (volume.restrict Ω))
    (hneumann : ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (fun y ↦
          (Real.log (ρ t y) - Sinf y + 1) • FokkerPlanck.fpFlux Sinf (ρ t) y) x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = 0)
    (hΩ_meas : MeasurableSet Ω) :
    HasDerivAt (fun s ↦ fokkerPlanckRelativeEntropy (volume.restrict Ω) Sinf (ρ s))
      (-fokkerPlanckFisherInfo (volume.restrict Ω) Sinf (ρ t)) t := by
  set divJ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x ↦
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun y ↦
        (Real.log (ρ s y) - Sinf y + 1) • FokkerPlanck.fpFlux Sinf (ρ s) y) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  set F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ -divJ s x - ρ s x * ‖FokkerPlanck.fpVelocity Sinf ρ s x‖ ^ 2
  have ht_mem : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hdiff_ae : ∀ᵐ x ∂volume.restrict Ω, ∀ s ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun r ↦ ρ r x * (Real.log (ρ r x) - Sinf x)) (F' s x) s := by
    rw [ae_restrict_iff' hΩ_meas]
    exact Eventually.of_forall fun x hx s hs ↦
      hasDerivAt_entropyDensity_of_isClassicalFokkerPlanckOn hfp (by linarith [hs.1]) hx
        (hSinf x hx) (hρ s hs x hx).1 (hρ s hs x hx).2
  have hbound_ae : ∀ᵐ x ∂volume.restrict Ω, ∀ s ∈ Icc (t - δ) (t + δ), ‖F' s x‖ ≤ bound x := by
    rw [ae_restrict_iff' hΩ_meas]
    exact Eventually.of_forall fun x hx s hs ↦ by rw [Real.norm_eq_abs]; exact hdom s hs x hx
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith) (by linarith))
    (eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hmeas)
    hint_t (hdiv_meas.neg.sub hfish_int.aestronglyMeasurable) hbound_ae hbound_int hdiff_ae
  have hdiv_int : Integrable (fun x ↦ -divJ t x) (volume.restrict Ω) := by
    have heq_fn : (fun x ↦ -divJ t x) =
        fun x ↦ F' t x + ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2 := by
      ext x; dsimp [F']; ring
    rw [heq_fn]; exact hmain.1.add hfish_int
  have hfish_eq : fokkerPlanckFisherInfo (volume.restrict Ω) Sinf (ρ t) =
      ∫ x in Ω, ρ t x * ‖FokkerPlanck.fpVelocity Sinf ρ t x‖ ^ 2 :=
    fokkerPlanckFisherInfo_eq_integral_fpVelocity
      ((ae_restrict_iff' hΩ_meas).2 (Eventually.of_forall fun x hx ↦
        (hSinf x hx).differentiableAt (by norm_num)))
      ((ae_restrict_iff' hΩ_meas).2 (Eventually.of_forall fun x hx ↦
        ⟨(hρ t ht_mem x hx).1.differentiableAt (by norm_num), (hρ t ht_mem x hx).2⟩))
  refine hmain.2.congr_deriv ?_
  dsimp [F']
  rw [integral_sub hdiv_int hfish_int, integral_neg, show ∫ x in Ω, divJ t x = 0 from hneumann,
    neg_zero, zero_sub, hfish_eq]

/-- **Boundary-free periodic McKean–Vlasov–Fokker–Planck free-energy dissipation** on
`AddCircle L`. -/
theorem mckeanVlasov_fokkerPlanck_freeEnergy_deriv {L : ℝ} [Fact (0 < L)] (β : ℝ)
    {V W : AddCircle L → ℝ} (hV : ContDiff ℝ 2 (McKeanVlasov.torusLift L V))
    (hW : Integrable W) (heven : ∀ z, W (-z) = W z)
    {ρ : ℝ → AddCircle L → ℝ} {t : ℝ} (ht : 0 < t)
    (hρ_cd : ∀ s > 0, ContDiff ℝ 2 (McKeanVlasov.torusLift L (ρ s)))
    (hpos : ∀ x : AddCircle L, 0 < ρ t x)
    (hpde : ∀ s > 0, ∀ x : AddCircle L, HasDerivAt (fun r ↦ ρ r x)
      (McKeanVlasov.torusDeriv L (fun z ↦ ρ s z * McKeanVlasov.torusDeriv L
        (mckeanVlasovFirstVariation L β V W (ρ s)) z) x) s)
    (hdt_cont : ContinuousOn (fun p : ℝ × AddCircle L ↦ McKeanVlasov.torusDeriv L
      (fun z ↦ ρ p.1 z * McKeanVlasov.torusDeriv L
        (mckeanVlasovFirstVariation L β V W (ρ p.1)) z) p.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (AddCircle L)))) :
    HasDerivAt (fun s ↦ mckeanVlasovFreeEnergy L β V W (ρ s)) (-∫ x : AddCircle L,
      ρ t x * (McKeanVlasov.torusDeriv L (mckeanVlasovFirstVariation L β V W (ρ t)) x) ^ 2) t := by
  have hV_int := integrable_of_continuous_addCircle
    (McKeanVlasov.continuous_iff_continuous_torusLift.mpr hV.continuous)
  set μ_t : AddCircle L → ℝ := mckeanVlasovFirstVariation L β V W (ρ t)
  set dt_fn : ℝ → AddCircle L → ℝ := fun s x ↦ McKeanVlasov.torusDeriv L
    (fun z ↦ ρ s z * McKeanVlasov.torusDeriv L (mckeanVlasovFirstVariation L β V W (ρ s)) z) x
  have hρ2 := hρ_cd t ht
  have hconv2 := McKeanVlasov.contDiff_torusLift_periodicConv (n := (2 : ℕ∞)) hW hρ2
  have hlog2 : ContDiff ℝ 2 (McKeanVlasov.torusLift L (fun y ↦ Real.log (ρ t y))) :=
    hρ2.log fun y ↦ (hpos (y : AddCircle L)).ne'
  have hμ2 : ContDiff ℝ 2 (McKeanVlasov.torusLift L μ_t) :=
    (hV.add hconv2).add (contDiff_const.mul (hlog2.add contDiff_const))
  have hμ2' : ContDiff ℝ ((1 : ℕ∞ω) + 1) (McKeanVlasov.torusLift L μ_t) := hμ2
  have hdμ1 : ContDiff ℝ 1 (McKeanVlasov.torusLift L (McKeanVlasov.torusDeriv L μ_t)) := by
    rw [McKeanVlasov.torusLift_torusDeriv]
    exact (contDiff_succ_iff_deriv.mp hμ2').2.2
  have hflux1 : ContDiff ℝ 1
      (McKeanVlasov.torusLift L (fun z ↦ ρ t z * McKeanVlasov.torusDeriv L μ_t z)) :=
    (hρ2.of_le one_le_two).mul hdμ1
  have hflux1' : ContDiff ℝ ((0 : ℕ∞ω) + 1)
      (McKeanVlasov.torusLift L (fun z ↦ ρ t z * McKeanVlasov.torusDeriv L μ_t z)) := hflux1
  have hdt_t_cont : Continuous (dt_fn t) := by
    rw [McKeanVlasov.continuous_iff_continuous_torusLift]
    change Continuous (McKeanVlasov.torusLift L
      (McKeanVlasov.torusDeriv L (fun z ↦ ρ t z * McKeanVlasov.torusDeriv L μ_t z)))
    rw [McKeanVlasov.torusLift_torusDeriv]
    exact (contDiff_succ_iff_deriv.mp hflux1').2.2.continuous
  set ρC : ℝ → C(AddCircle L, ℝ) := fun s ↦
    if hs : 0 < s then
      ⟨ρ s, McKeanVlasov.continuous_iff_continuous_torusLift.mpr (hρ_cd s hs).continuous⟩
    else ⟨ρ t, McKeanVlasov.continuous_iff_continuous_torusLift.mpr hρ2.continuous⟩
  set dtC : C(AddCircle L, ℝ) := ⟨dt_fn t, hdt_t_cont⟩
  have hρC_pos : ∀ {s : ℝ} (hs : 0 < s), ρC s =
      ⟨ρ s, McKeanVlasov.continuous_iff_continuous_torusLift.mpr (hρ_cd s hs).continuous⟩ :=
    fun {s} hs ↦ by simp only [ρC]; split_ifs; rfl
  have hcurve_der : HasDerivAt ρC dtC t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    set g : ℝ × AddCircle L → ℝ := fun p ↦ |dt_fn p.1 p.2 - dt_fn t p.2|
    have hg_cont : ContinuousOn g (Ioi (0 : ℝ) ×ˢ (univ : Set (AddCircle L))) :=
      (hdt_cont.sub (hdt_t_cont.comp continuous_snd).continuousOn).abs
    have hpt_nhds : ∀ x : AddCircle L,
        ∃ U ∈ 𝓝 t, ∃ V_set ∈ 𝓝 x, U ×ˢ V_set ⊆ {p | g p < ε} := fun x ↦ by
      have hopen_mem : Ioi (0 : ℝ) ×ˢ (univ : Set (AddCircle L)) ∈ 𝓝 (t, x) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩
      have hcat := hg_cont.continuousAt hopen_mem
      have hmem : {p | g p < ε} ∈ 𝓝 (t, x) :=
        hcat.preimage_mem_nhds (Iio_mem_nhds (by simp [g, hε]))
      rwa [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    choose U_fn hU_nhds V_fn hV_nhds hUV_sub using hpt_nhds
    obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_nhds_subcover V_fn fun x _ ↦ hV_nhds x
    have hU_inter : (⋂ x ∈ F, U_fn x) ∈ 𝓝 t :=
      (Filter.biInter_finset_mem F).2 fun x _ ↦ hU_nhds x
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 (inter_mem hU_inter (Ioi_mem_nhds ht))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hth_ball : ∀ s ∈ uIcc t (t + h), s ∈ Metric.ball t δ := fun s hs ↦ by
      rw [Metric.mem_ball, Real.dist_eq]
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hle : |s - t| ≤ |h| := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        exact hle.trans_lt hh
      · have hle : |s - t| ≤ |h| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact hle.trans_lt hh
    have hth_pos : 0 < t + h := (hδ_sub (hth_ball (t + h) right_mem_uIcc)).2
    rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))]
    intro x
    change |(ρC (t + h) - ρC t - h • dtC) x| ≤ ε * ‖h‖
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      hρC_pos hth_pos, hρC_pos ht, dtC, ContinuousMap.coe_mk]
    set φ : ℝ → ℝ := fun s ↦ ρ s x - (s - t) * dt_fn t x
    have hφ_der : ∀ s ∈ uIcc t (t + h),
        HasDerivWithinAt φ (dt_fn s x - dt_fn t x) (uIcc t (t + h)) s := fun s hs ↦
      ((hpde s (hδ_sub (hth_ball s hs)).2 x).fun_sub
        (by simpa using ((hasDerivAt_id s).sub_const t).mul_const (dt_fn t x))).hasDerivWithinAt
    have hφ_bd : ∀ s ∈ uIcc t (t + h), ‖dt_fn s x - dt_fn t x‖ ≤ ε := fun s hs ↦ by
      obtain ⟨y, hyF, hxV⟩ := mem_iUnion₂.1 (hF_cov.2 (mem_univ x))
      have hlt : g (s, x) < ε := hUV_sub y ⟨mem_iInter₂.1 (hδ_sub (hth_ball s hs)).1 y hyF, hxV⟩
      rw [Real.norm_eq_abs]; exact hlt.le
    have hmvt := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_der hφ_bd left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, show ρ (t + h) x - ρ t x - h * dt_fn t x =
      φ (t + h) - φ t by dsimp [φ]; ring]
    simpa [Real.norm_eq_abs] using hmvt
  have hcomp := HasFDerivAt.comp_hasDerivAt t
    (mckeanVlasov_freeEnergy_firstVariation_eq L β hV_int hW heven (ρC t)
      (by simpa only [hρC_pos ht, ContinuousMap.coe_mk] using hpos)) hcurve_der
  have hev : (fun s ↦ mckeanVlasovFreeEnergy L β V W (ρC s)) =ᶠ[𝓝 t]
      fun s ↦ mckeanVlasovFreeEnergy L β V W (ρ s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hρC_pos hs]; rfl
  refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [mckeanVlasovFirstVariationCLM_apply]
  have hrew : (∫ x : AddCircle L, mckeanVlasovFirstVariation L β V W (ρC t) x * dtC x) =
      ∫ x : AddCircle L, mckeanVlasovFirstVariation L β V W (ρ t) x *
        McKeanVlasov.torusDeriv L
          (fun z ↦ ρ t z * McKeanVlasov.torusDeriv L
            (mckeanVlasovFirstVariation L β V W (ρ t)) z) x := by
    simp only [hρC_pos ht, dtC, dt_fn, ContinuousMap.coe_mk]
  rw [hrew, McKeanVlasov.integral_mul_torusDeriv_eq_neg (hμ2.of_le one_le_two) hflux1]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- **Joint displacement convexity of potential plus interaction energy on `P₂(E)`.** -/
theorem geodesicallyConvex_potentialEnergy_add_interactionEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {lam : ℝ} {V w : E → ℝ} (hV : StrongConvexOn univ lam V) (hVm : Measurable V)
    {A₁ B₁ : ℝ} (hVAB : ∀ x, -(A₁ + B₁ * ‖x‖ ^ 2) ≤ V x)
    (hw : ConvexOn ℝ univ w) (hwm : Measurable w)
    {A₂ B₂ : ℝ} (hwAB : ∀ x, -(A₂ + B₂ * ‖x‖ ^ 2) ≤ w x) :
    TauCeti.GeodesicallyConvex lam fun μ : TauCeti.WassersteinSpace 2 E ↦
      TauCeti.potentialEnergy V ((μ : ProbabilityMeasure E) : Measure E) +
        TauCeti.interactionEnergy (fun z ↦ w (z.1 - z.2))
          ((μ : ProbabilityMeasure E) : Measure E) := by
  rw [TauCeti.geodesicallyConvex_def]
  intro μ₀ μ₁ h0_top h1_top
  have hP0_bot := TauCeti.potentialEnergy_ne_bot_of_hasFiniteMoment
    (TauCeti.WassersteinSpace.hasFiniteMoment μ₀) hVAB
  have hP1_bot := TauCeti.potentialEnergy_ne_bot_of_hasFiniteMoment
    (TauCeti.WassersteinSpace.hasFiniteMoment μ₁) hVAB
  have hI0_bot := TauCeti.interactionEnergy_ne_bot_of_hasFiniteMoment
    (TauCeti.WassersteinSpace.hasFiniteMoment μ₀) hwAB
  have hI1_bot := TauCeti.interactionEnergy_ne_bot_of_hasFiniteMoment
    (TauCeti.WassersteinSpace.hasFiniteMoment μ₁) hwAB
  have hP0_top : TauCeti.potentialEnergy V ((μ₀ : ProbabilityMeasure E) : Measure E) ≠ ⊤ :=
    fun hp ↦ h0_top (by rw [hp, EReal.top_add_of_ne_bot hI0_bot])
  have hI0_top : TauCeti.interactionEnergy (fun z ↦ w (z.1 - z.2))
      ((μ₀ : ProbabilityMeasure E) : Measure E) ≠ ⊤ :=
    fun hi ↦ h0_top (by rw [hi, EReal.add_top_of_ne_bot hP0_bot])
  have hP1_top : TauCeti.potentialEnergy V ((μ₁ : ProbabilityMeasure E) : Measure E) ≠ ⊤ :=
    fun hp ↦ h1_top (by rw [hp, EReal.top_add_of_ne_bot hI1_bot])
  have hI1_top : TauCeti.interactionEnergy (fun z ↦ w (z.1 - z.2))
      ((μ₁ : ProbabilityMeasure E) : Measure E) ≠ ⊤ :=
    fun hi ↦ h1_top (by rw [hi, EReal.add_top_of_ne_bot hP1_bot])
  obtain ⟨π, hπ, hmem, hdist, γ, hγ, hγt⟩ :=
    TauCeti.WassersteinSpace.exists_dist_sq_eq_integral_isGeodesicSegment_map_smul_add_smul μ₀ μ₁
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  refine ⟨γ, hγ, hγ.convexAlong_iff.2 fun t ht ↦ ?_⟩
  rw [hγt t ht]
  have hP_le := hV.potentialEnergy_map_le hVm (hπ.fst_eq ▸ hP0_bot) (hπ.snd_eq ▸ hP1_bot)
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).1 hmem) ht
  have hI_le : TauCeti.interactionEnergy (fun z ↦ w (z.1 - z.2))
      (π.map fun z ↦ (1 - t) • z.1 + t • z.2) ≤
      ((1 - t : ℝ) : EReal) * TauCeti.interactionEnergy (fun z ↦ w (z.1 - z.2)) π.fst +
        (t : EReal) * TauCeti.interactionEnergy (fun z ↦ w (z.1 - z.2)) π.snd :=
    (((strongConvexOn_zero.2 hw).interactionEnergy_map_le hwm
      (hπ.fst_eq ▸ hI0_bot) (hπ.snd_eq ▸ hI1_bot)
      hmem.integrable_norm_sub_sq_prod ht).trans_eq (by simp))
  rw [hπ.fst_eq, hπ.snd_eq, ← hdist] at hP_le
  rw [hπ.fst_eq, hπ.snd_eq] at hI_le
  have hp₀ := (EReal.coe_toReal hP0_top hP0_bot).symm
  have hp₁ := (EReal.coe_toReal hP1_top hP1_bot).symm
  have hi₀ := (EReal.coe_toReal hI0_top hI0_bot).symm
  have hi₁ := (EReal.coe_toReal hI1_top hI1_bot).symm
  rw [hp₀, hp₁] at hP_le; rw [hi₀, hi₁] at hI_le
  have hsum := add_le_add hP_le hI_le
  rw [hp₀, hp₁, hi₀, hi₁]
  refine hsum.trans_eq ?_
  norm_cast; ring

/-- **`2`-Wasserstein `EVI_λ` semiflow contraction and exponential free-energy decay.** -/
theorem wasserstein_freeEnergy_evi_contraction_decay
    {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {lam : ℝ} {ℱ : TauCeti.WassersteinSpace 2 X → EReal}
    (hlsc : LowerSemicontinuous ℱ) (μ₀ ν₀ : TauCeti.eviDomain lam ℱ) (t : ℝ≥0) :
    dist (TauCeti.eviSemiflow lam hlsc t μ₀) (TauCeti.eviSemiflow lam hlsc t ν₀) ≤
        Real.exp (-(lam * t)) * dist μ₀ ν₀ ∧
      (0 < lam → ℱ (μ₀ : TauCeti.WassersteinSpace 2 X) ≠ ⊤ →
        ∀ {μ_star : TauCeti.WassersteinSpace 2 X}, (∀ ν, ℱ μ_star ≤ ℱ ν) →
          (ℱ (TauCeti.eviSemiflow lam hlsc t μ₀ : TauCeti.WassersteinSpace 2 X)).toReal -
              (ℱ μ_star).toReal ≤
            Real.exp (-(2 * lam * t)) *
              ((ℱ (μ₀ : TauCeti.WassersteinSpace 2 X)).toReal - (ℱ μ_star).toReal)) :=
  ⟨Probability.Diffusion.GradientFlowInterop.eviSemiflow_lambda_contraction_bridge hlsc t μ₀ ν₀,
    fun hlam htop {_} hmin ↦
      Probability.Diffusion.GradientFlowInterop.eviEnergyDissipation_exponential_decay
        hlam hlsc hmin μ₀ htop t⟩

end FokkerPlanckDissipation

/-! ### 3. Wasserstein–Fisher–Rao Pure-Reaction Hellinger Bounds and Small-Scale Limit -/

section WFRHellingerLimit

private lemma rnDeriv_map_diag_ae {N : Type*} [MeasurableSpace N]
    (μ ν : Measure N) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    let diag : N → N × N := fun x ↦ (x, x)
    let Γ : Measure (N × N) := μ.map diag + ν.map diag
    ((μ.map diag).rnDeriv Γ =ᵐ[Γ] fun z ↦ μ.rnDeriv (μ + ν) z.1) ∧
      ((ν.map diag).rnDeriv Γ =ᵐ[Γ] fun z ↦ ν.rnDeriv (μ + ν) z.1) := by
  intro diag Γ
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  set σ : Measure N := μ + ν
  have hΓ : Γ = σ.map diag := (Measure.map_add μ ν hdiag).symm
  have : IsFiniteMeasure (σ.map diag) := Measure.isFiniteMeasure_map σ diag
  have hhelper : ∀ (η : Measure N) [IsFiniteMeasure η], η ≪ σ →
      (η.map diag).rnDeriv Γ =ᵐ[Γ] fun z ↦ η.rnDeriv σ z.1 := fun η _ hη ↦ by
    have hf_meas : Measurable fun z : N × N ↦ η.rnDeriv σ z.1 :=
      (Measure.measurable_rnDeriv η σ).comp measurable_fst
    have hwd : η.map diag = (σ.map diag).withDensity (fun z ↦ η.rnDeriv σ z.1) := by
      ext E hE
      rw [Measure.map_apply hdiag hE, withDensity_apply _ hE, setLIntegral_map hE hf_meas hdiag]
      have hcomp : ∫⁻ x in diag ⁻¹' E, (fun z : N × N ↦ η.rnDeriv σ z.1) (diag x) ∂σ =
          ∫⁻ x in diag ⁻¹' E, η.rnDeriv σ x ∂σ := by rfl
      rw [hcomp, ← withDensity_apply _ (hE.preimage hdiag), Measure.withDensity_rnDeriv_eq η σ hη]
    rw [hΓ, hwd]; exact Measure.rnDeriv_withDensity (σ.map diag) hf_meas
  exact ⟨hhelper μ (Measure.le_add_right le_rfl).absolutelyContinuous,
    hhelper ν (Measure.le_add_left le_rfl).absolutelyContinuous⟩

/-- **Exact diagonal evaluation of `wfrFunctional`** as `4 * δ ^ 2 * hellingerSq μ ν`. -/
theorem wfrFunctional_diag_eq_hellingerSq {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.wfrFunctional δ (μ.map fun x ↦ (x, x)) (ν.map fun x ↦ (x, x)) =
      4 * δ ^ 2 * InformationTheory.hellingerSq μ ν := by
  set diag : N → N × N := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  set γ₀ : Measure (N × N) := μ.map diag
  set γ₁ : Measure (N × N) := ν.map diag
  set σ : Measure N := μ + ν
  set Γ : Measure (N × N) := γ₀ + γ₁
  have : IsFiniteMeasure γ₀ := Measure.isFiniteMeasure_map μ diag
  have : IsFiniteMeasure γ₁ := Measure.isFiniteMeasure_map ν diag
  have hΓ : Γ = σ.map diag := (Measure.map_add μ ν hdiag).symm
  rw [MeasureTheory.wfrFunctional_eq_integral_wfrIntegrand]
  congr 1
  have hker_ae : ∀ᵐ z ∂Γ, MeasureTheory.wfrKernel δ z.1 z.2 = 1 := by
    have hsub : {z : N × N | MeasureTheory.wfrKernel δ z.1 z.2 ≠ 1} =
        (fun z : N × N ↦ MeasureTheory.wfrKernel δ z.1 z.2) ⁻¹' ({1}ᶜ) := by rfl
    rw [ae_iff, hsub, hΓ, Measure.map_apply hdiag
      ((measurableSet_singleton 1).compl.preimage (MeasureTheory.measurable_wfrKernel δ))]
    have hemp : diag ⁻¹' ((fun z : N × N ↦ MeasureTheory.wfrKernel δ z.1 z.2) ⁻¹' ({1}ᶜ)) = ∅ := by
      ext x; simp [diag]
    rw [hemp, measure_empty]
  obtain ⟨hrn₀, hrn₁⟩ := rnDeriv_map_diag_ae μ ν
  have hint_ae : MeasureTheory.wfrIntegrand δ γ₀ γ₁ Γ =ᵐ[Γ]
      fun z ↦ (Real.sqrt (μ.rnDeriv σ z.1).toReal - Real.sqrt (ν.rnDeriv σ z.1).toReal) ^ 2 := by
    filter_upwards [hrn₀, hrn₁, hker_ae] with z hz₀ hz₁ hker
    rw [MeasureTheory.wfrIntegrand_def, hz₀, hz₁, hker, mul_one]
    have h1 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ.rnDeriv σ z.1))
    have h2 := Real.sq_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv σ z.1))
    linarith [show (Real.sqrt (μ.rnDeriv σ z.1).toReal - Real.sqrt (ν.rnDeriv σ z.1).toReal) ^ 2 =
      Real.sqrt (μ.rnDeriv σ z.1).toReal ^ 2 + Real.sqrt (ν.rnDeriv σ z.1).toReal ^ 2 -
        2 * Real.sqrt (μ.rnDeriv σ z.1).toReal * Real.sqrt (ν.rnDeriv σ z.1).toReal by ring]
  have hf_meas : Measurable
      (fun z : N × N ↦
        (Real.sqrt (μ.rnDeriv σ z.1).toReal - Real.sqrt (ν.rnDeriv σ z.1).toReal) ^ 2) :=
    (((Measure.measurable_rnDeriv μ σ).ennreal_toReal.sqrt.sub
      (Measure.measurable_rnDeriv ν σ).ennreal_toReal.sqrt).pow_const 2).comp measurable_fst
  rw [integral_congr_ae hint_ae, hΓ, integral_map hdiag.aemeasurable hf_meas.aestronglyMeasurable]
  exact (InformationTheory.hellingerSq_def μ ν).symm

/-- **Universal Hellinger / Fisher–Rao pure-reaction upper bound on `wfrDist`.** -/
theorem wfr_le_hellinger_fisherRao_limit {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasureTheory.wfrDist δ μ ν ≤ 2 * |δ| * Real.sqrt (InformationTheory.hellingerSq μ ν) := by
  calc MeasureTheory.wfrDist δ μ ν
      ≤ Real.sqrt (MeasureTheory.wfrFunctional δ
          (μ.map fun x ↦ (x, x)) (ν.map fun x ↦ (x, x))) :=
        MeasureTheory.wfrDist_le_sqrt_wfrFunctional δ (MeasureTheory.isSemiCoupling_diag μ ν)
    _ = Real.sqrt (4 * δ ^ 2 * InformationTheory.hellingerSq μ ν) := by
        rw [wfrFunctional_diag_eq_hellingerSq]
    _ = 2 * |δ| * Real.sqrt (InformationTheory.hellingerSq μ ν) := by
        rw [show 4 * δ ^ 2 = (2 * |δ|) ^ 2 by rw [mul_pow, sq_abs]; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Two-sided total-mass / Hellinger reaction sandwich** for `wfrDist δ μ ν / (2 * δ)`. -/
theorem abs_sqrt_mass_le_wfr_div_le_sqrt_hellingerSq {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] {δ : ℝ} (hδ : 0 < δ)
    (μ ν : Measure N) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |Real.sqrt (μ.real univ) - Real.sqrt (ν.real univ)| ≤ MeasureTheory.wfrDist δ μ ν / (2 * δ) ∧
      MeasureTheory.wfrDist δ μ ν / (2 * δ) ≤ Real.sqrt (InformationTheory.hellingerSq μ ν) := by
  refine ⟨MeasureTheory.abs_sqrt_measureReal_sub_le_wfrDist hδ μ ν, ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]
  have h := wfr_le_hellinger_fisherRao_limit δ μ ν
  rw [abs_of_pos hδ] at h; linarith

/-- **Spherical Fisher–Rao (`arccos` Bhattacharyya) upper bound** on probability measures. -/
theorem wfr_le_two_mul_abs_delta_arccos_affinity {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ ν : Measure N)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasureTheory.wfrDist δ μ ν ≤
      2 * |δ| * Real.arccos (InformationTheory.hellingerAffinity μ ν) := by
  have hsq_eq : InformationTheory.hellingerSq μ ν =
      2 - 2 * InformationTheory.hellingerAffinity μ ν := by
    linarith [InformationTheory.hellingerSq_eq_add_sub_two_mul_hellingerAffinity μ ν,
      probReal_univ (μ := μ), probReal_univ (μ := ν)]
  have haff_nn := InformationTheory.hellingerAffinity_nonneg μ ν
  have haff_le : InformationTheory.hellingerAffinity μ ν ≤ 1 := by
    linarith [InformationTheory.hellingerSq_nonneg μ ν]
  set θ : ℝ := Real.arccos (InformationTheory.hellingerAffinity μ ν)
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hcos_θ : Real.cos θ = InformationTheory.hellingerAffinity μ ν :=
    Real.cos_arccos (by linarith) haff_le
  have hsin_bd : InformationTheory.hellingerSq μ ν ≤ θ ^ 2 := by
    have hcos2 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos2
    have hsin_sq : InformationTheory.hellingerSq μ ν = 4 * Real.sin (θ / 2) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq_sin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hsqrt : Real.sqrt (InformationTheory.hellingerSq μ ν) ≤ θ :=
    (Real.sqrt_le_sqrt hsin_bd).trans_eq (Real.sqrt_sq hθ_nn)
  exact (wfr_le_hellinger_fisherRao_limit δ μ ν).trans
    (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- **Exact pure-reaction Hellinger attainment** on `π * δ`-separated supports. -/
theorem wfr_eq_hellinger_of_separated_supports {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] {δ : ℝ} (hδ : 0 < δ)
    {μ ν : Measure N} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S₀ S₁ : Set N}
    (hS₀ : MeasurableSet S₀) (hS₁ : MeasurableSet S₁) (hμ : μ S₀ᶜ = 0) (hν : ν S₁ᶜ = 0)
    (hsep : ∀ u ∈ S₀, ∀ v ∈ S₁, Real.pi * δ ≤ dist u v) :
    MeasureTheory.wfrDist δ μ ν = 2 * δ * Real.sqrt (InformationTheory.hellingerSq μ ν) ∧
      InformationTheory.hellingerSq μ ν = μ.real univ + ν.real univ := by
  have hdisj : S₀ ⊆ S₁ᶜ := fun x hx0 hx1 ↦ by
    have := hsep x hx0 x hx1; rw [dist_self] at this; linarith [mul_pos Real.pi_pos hδ]
  have hν_S₀ : ν S₀ = 0 := measure_mono_null hdisj hν
  set σ : Measure N := μ + ν
  have hμ_out : ∀ᵐ x ∂σ, x ∉ S₀ → μ.rnDeriv σ x = 0 := by
    have hwd : ∫⁻ x in S₀ᶜ, μ.rnDeriv σ x ∂σ = 0 := by
      rw [← withDensity_apply _ hS₀.compl,
        Measure.withDensity_rnDeriv_eq μ σ (Measure.le_add_right le_rfl).absolutelyContinuous, hμ]
    exact (setLIntegral_eq_zero_iff' hS₀.compl (Measure.measurable_rnDeriv μ σ).aemeasurable).1 hwd
  have hν_in : ∀ᵐ x ∂σ, x ∈ S₀ → ν.rnDeriv σ x = 0 := by
    have hwd : ∫⁻ x in S₀, ν.rnDeriv σ x ∂σ = 0 := by
      rw [← withDensity_apply _ hS₀,
        Measure.withDensity_rnDeriv_eq ν σ (Measure.le_add_left le_rfl).absolutelyContinuous, hν_S₀]
    exact (setLIntegral_eq_zero_iff' hS₀ (Measure.measurable_rnDeriv ν σ).aemeasurable).1 hwd
  have haff0 : InformationTheory.hellingerAffinity μ ν = 0 := by
    rw [InformationTheory.hellingerAffinity_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hμ_out, hν_in] with x hx0 hx1
    change Real.sqrt ((μ.rnDeriv σ x).toReal * (ν.rnDeriv σ x).toReal) = 0
    by_cases hx : x ∈ S₀
    · rw [hx1 hx, ENNReal.toReal_zero, mul_zero, Real.sqrt_zero]
    · rw [hx0 hx, ENNReal.toReal_zero, zero_mul, Real.sqrt_zero]
  have hhell_eq : InformationTheory.hellingerSq μ ν = μ.real univ + ν.real univ := by
    rw [InformationTheory.hellingerSq_eq_add_sub_two_mul_hellingerAffinity, haff0, mul_zero,
      sub_zero]
  refine ⟨le_antisymm ?_ ?_, hhell_eq⟩
  · simpa only [abs_of_pos hδ] using wfr_le_hellinger_fisherRao_limit δ μ ν
  · rw [hhell_eq]
    refine MeasureTheory.le_wfrDist_of_forall δ fun γ₀ γ₁ hsc ↦ ?_
    have : IsFiniteMeasure γ₀ := hsc.isFiniteMeasure_fst
    have : IsFiniteMeasure γ₁ := hsc.isFiniteMeasure_snd
    set γ : Measure (N × N) := γ₀ + γ₁
    have hγ₀_out : ∀ᵐ z ∂γ, z.1 ∉ S₀ → γ₀.rnDeriv γ z = 0 := by
      have h0 : γ₀ (Prod.fst ⁻¹' S₀ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_fst hS₀.compl, hsc.1, hμ]
      have hwd : ∫⁻ z in Prod.fst ⁻¹' S₀ᶜ, γ₀.rnDeriv γ z ∂γ = 0 := by
        rw [← withDensity_apply _ (hS₀.compl.preimage measurable_fst),
          Measure.withDensity_rnDeriv_eq γ₀ γ (Measure.le_add_right le_rfl).absolutelyContinuous,
          h0]
      exact (setLIntegral_eq_zero_iff' (hS₀.compl.preimage measurable_fst)
        (Measure.measurable_rnDeriv γ₀ γ).aemeasurable).1 hwd
    have hγ₁_out : ∀ᵐ z ∂γ, z.2 ∉ S₁ → γ₁.rnDeriv γ z = 0 := by
      have h0 : γ₁ (Prod.snd ⁻¹' S₁ᶜ) = 0 := by
        rw [← Measure.map_apply measurable_snd hS₁.compl, hsc.2, hν]
      have hwd : ∫⁻ z in Prod.snd ⁻¹' S₁ᶜ, γ₁.rnDeriv γ z ∂γ = 0 := by
        rw [← withDensity_apply _ (hS₁.compl.preimage measurable_snd),
          Measure.withDensity_rnDeriv_eq γ₁ γ (Measure.le_add_left le_rfl).absolutelyContinuous, h0]
      exact (setLIntegral_eq_zero_iff' (hS₁.compl.preimage measurable_snd)
        (Measure.measurable_rnDeriv γ₁ γ).aemeasurable).1 hwd
    have hcross_np : ∫ z, Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
        MeasureTheory.wfrKernel δ z.1 z.2 ∂γ ≤ 0 := by
      have hpt : (fun z ↦ Real.sqrt (γ₀.rnDeriv γ z).toReal * Real.sqrt (γ₁.rnDeriv γ z).toReal *
          MeasureTheory.wfrKernel δ z.1 z.2) ≤ᵐ[γ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hγ₀_out, hγ₁_out] with z hz₀ hz₁
        by_cases h1 : z.1 ∈ S₀
        · by_cases h2 : z.2 ∈ S₁
          · have hdist_ge : Real.pi / 2 ≤ dist z.1 z.2 / (2 * δ) := by
              rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]; linarith [hsep z.1 h1 z.2 h2]
            set θ := min (dist z.1 z.2 / (2 * δ)) Real.pi
            have hc0 : 0 ≤ Real.cos (Real.pi - θ) := Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [Real.pi_pos, min_le_right (dist z.1 z.2 / (2 * δ)) Real.pi],
               by linarith [le_min hdist_ge (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)]⟩
            rw [Real.cos_pi_sub] at hc0
            have hker_np : MeasureTheory.wfrKernel δ z.1 z.2 ≤ 0 := by
              rw [MeasureTheory.wfrKernel_def]; linarith
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hker_np
          · simp [hz₁ h2]
        · simp [hz₀ h1]
      simpa using integral_mono_ae (MeasureTheory.integrable_wfrCross δ γ₀ γ₁ γ)
        (integrable_const (0 : ℝ)) hpt
    have h0_mass : γ₀.real univ = μ.real univ := by
      rw [← hsc.1, Measure.real, Measure.real,
        Measure.map_apply measurable_fst .univ, preimage_univ]
    have h1_mass : γ₁.real univ = ν.real univ := by
      rw [← hsc.2, Measure.real, Measure.real,
        Measure.map_apply measurable_snd .univ, preimage_univ]
    have hge : 4 * δ ^ 2 * (μ.real univ + ν.real univ) ≤ MeasureTheory.wfrFunctional δ γ₀ γ₁ := by
      rw [MeasureTheory.wfrFunctional_def, MeasureTheory.wfrFunctionalWith_def, h0_mass, h1_mass]
      have h4 : 0 ≤ 4 * δ ^ 2 := by positivity
      nlinarith
    calc 2 * δ * Real.sqrt (μ.real univ + ν.real univ)
        = Real.sqrt (4 * δ ^ 2 * (μ.real univ + ν.real univ)) := by
          rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (MeasureTheory.wfrFunctional δ γ₀ γ₁) := Real.sqrt_le_sqrt hge

/-- **Small-length-scale pure-reaction Fisher–Rao limit (`δ → 0⁺`)** on separated supports. -/
theorem tendsto_wfr_div_two_delta_hellinger_separated {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)]
    {μ ν : Measure N} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S₀ S₁ : Set N}
    (hS₀ : MeasurableSet S₀) (hS₁ : MeasurableSet S₁) (hμ : μ S₀ᶜ = 0) (hν : ν S₁ᶜ = 0)
    {d_min : ℝ} (hd : 0 < d_min) (hsep : ∀ u ∈ S₀, ∀ v ∈ S₁, d_min ≤ dist u v) :
    Tendsto (fun δ ↦ MeasureTheory.wfrDist δ μ ν / (2 * δ)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (InformationTheory.hellingerSq μ ν))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hd Real.pi_pos)] with δ ⟨hδ0, hδ_lt⟩
  have hpi_le : Real.pi * δ ≤ d_min := by linarith [(lt_div_iff₀ Real.pi_pos).1 hδ_lt]
  rw [(wfr_eq_hellinger_of_separated_supports hδ0 hS₀ hS₁ hμ hν
    fun u hu v hv ↦ hpi_le.trans (hsep u hu v hv)).1]
  field_simp [hδ0.ne']

end WFRHellingerLimit

/-! ### 4. Wasserstein–Fisher–Rao Balanced-Transport `W_2` Upper Bound and Regime Crossover -/

section WFRBalancedTransport

private lemma eight_mul_sq_one_sub_wfrKernel_le_dist_sq {N : Type*} [PseudoMetricSpace N]
    (δ : ℝ) (u v : N) :
    8 * δ ^ 2 * (1 - MeasureTheory.wfrKernel δ u v) ≤ dist u v ^ 2 := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  · set θ : ℝ := min (dist u v / (2 * δ)) Real.pi
    have hcos_id : 1 - MeasureTheory.wfrKernel δ u v ≤ θ ^ 2 / 2 := by
      rw [MeasureTheory.wfrKernel_def]
      have hcos2 := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hcos2
      have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsq_sin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith
    have hθ_sq : θ ^ 2 ≤ (dist u v / (2 * δ)) ^ 2 := by
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · have hle0 : dist u v / (2 * δ) ≤ Real.pi :=
          (div_nonpos_of_nonneg_of_nonpos dist_nonneg (by linarith)).trans Real.pi_nonneg
        rw [show θ = dist u v / (2 * δ) from min_eq_left hle0]
      · have hθ_nn : 0 ≤ θ := le_min (div_nonneg dist_nonneg (by positivity)) Real.pi_nonneg
        exact pow_le_pow_left₀ hθ_nn (min_le_left _ _) 2
    calc 8 * δ ^ 2 * (1 - MeasureTheory.wfrKernel δ u v)
        ≤ 8 * δ ^ 2 * (θ ^ 2 / 2) := mul_le_mul_of_nonneg_left hcos_id (by positivity)
      _ = 4 * δ ^ 2 * θ ^ 2 := by ring
      _ ≤ 4 * δ ^ 2 * (dist u v / (2 * δ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hθ_sq (by positivity)
      _ = dist u v ^ 2 := by field_simp [hδ]; ring

private lemma ofReal_wfrDist_sq_le_lintegral_edist_sq {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ)
    {μ ν : Measure N} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Measure (N × N)} (hπ : TauCeti.IsCoupling π μ ν) :
    ENNReal.ofReal (MeasureTheory.wfrDist δ μ ν ^ 2) ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
  have hsc : MeasureTheory.IsSemiCoupling π π μ ν := ⟨hπ.fst_eq, hπ.snd_eq⟩
  have : IsFiniteMeasure π := hsc.isFiniteMeasure_fst
  have hac := Measure.AbsolutelyContinuous.rfl (μ := π)
  have hfunc : MeasureTheory.wfrFunctional δ π π =
      ∫ z, 4 * δ ^ 2 * MeasureTheory.wfrIntegrand δ π π π z ∂π := by
    rw [← MeasureTheory.wfrFunctionalWith_eq_wfrFunctional δ hac hac,
      MeasureTheory.wfrFunctionalWith_eq_integral_wfrIntegrand δ hac hac, integral_const_mul]
  calc ENNReal.ofReal (MeasureTheory.wfrDist δ μ ν ^ 2)
      ≤ ENNReal.ofReal (MeasureTheory.wfrFunctional δ π π) :=
        ENNReal.ofReal_le_ofReal (MeasureTheory.wfrDist_sq_le_wfrFunctional δ hsc)
    _ = ∫⁻ z, ENNReal.ofReal (4 * δ ^ 2 * MeasureTheory.wfrIntegrand δ π π π z) ∂π := by
        rw [hfunc, ofReal_integral_eq_lintegral_ofReal
          ((MeasureTheory.integrable_wfrIntegrand δ π π π).const_mul _)
          (Eventually.of_forall fun z ↦
            mul_nonneg (by positivity) (MeasureTheory.wfrIntegrand_nonneg δ π π π z))]
    _ ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.rnDeriv_self π] with z hz
        have hpt : 4 * δ ^ 2 * MeasureTheory.wfrIntegrand δ π π π z ≤ dist z.1 z.2 ^ 2 := by
          rw [MeasureTheory.wfrIntegrand_def, hz, ENNReal.toReal_one, Real.sqrt_one]
          linarith [eight_mul_sq_one_sub_wfrKernel_le_dist_sq δ z.1 z.2]
        simpa only [edist_dist, ENNReal.ofReal_pow dist_nonneg, ENNReal.rpow_two] using
          ENNReal.ofReal_le_ofReal hpt

/-- **Coupling-level quadratic transport bound on `wfrDist`.** -/
theorem wfrDist_sq_le_integral_dist_sq_of_isCoupling {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) {μ ν : Measure N}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (N × N)} (hπ : TauCeti.IsCoupling π μ ν)
    (hint : Integrable (fun z : N × N ↦ dist z.1 z.2 ^ 2) π) :
    MeasureTheory.wfrDist δ μ ν ^ 2 ≤ ∫ z, dist z.1 z.2 ^ 2 ∂π := by
  have hlint := ofReal_wfrDist_sq_le_lintegral_edist_sq δ hπ
  have hrhs : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π = ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by
      rw [edist_dist, ENNReal.ofReal_pow dist_nonneg, ENNReal.rpow_two]
  rw [hrhs] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hlint

/-- **Universal balanced-transport `2`-Wasserstein upper bound on `wfrDist`.** -/
theorem wfr_balanced_transport_upperBound {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) (μ ν : Measure N)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (MeasureTheory.wfrDist δ μ ν) ≤ TauCeti.wassersteinEDist 2 μ ν := by
  have hd : Measurable fun z : N × N ↦ edist z.1 z.2 := by
    simp_rw [edist_dist]; exact ENNReal.continuous_ofReal.measurable.comp continuous_dist.measurable
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  have hsq : ENNReal.ofReal (MeasureTheory.wfrDist δ μ ν) ^ (2 : ℝ) ≤
      eLpNorm (fun z : N × N ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) := by
    have hlhs : ENNReal.ofReal (MeasureTheory.wfrDist δ μ ν) ^ (2 : ℝ) =
        ENNReal.ofReal (MeasureTheory.wfrDist δ μ ν ^ 2) := by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (MeasureTheory.wfrDist_nonneg δ μ ν)]
    have hrhs : eLpNorm (fun z : N × N ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) =
        ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π := by
      simpa only [ENNReal.toReal_ofNat] using TauCeti.eLpNorm_rpow_eq_lintegral
        (p := 2) (μ := π) two_ne_zero ENNReal.ofNat_ne_top hd.aemeasurable
    rw [hlhs, hrhs]
    exact ofReal_wfrDist_sq_le_lintegral_edist_sq δ hπ
  simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    using ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- Real-valued `W_2` upper bound on `wfrDist δ μ ν` whenever `wassersteinEDist 2 μ ν ≠ ∞`. -/
theorem wfrDist_le_toReal_wassersteinEDist_two {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) {μ ν : Measure N}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hfin : TauCeti.wassersteinEDist 2 μ ν ≠ (∞ : ℝ≥0∞)) :
    MeasureTheory.wfrDist δ μ ν ≤ (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  simpa only [ENNReal.toReal_ofReal (MeasureTheory.wfrDist_nonneg δ μ ν)] using
    ENNReal.toReal_mono hfin (wfr_balanced_transport_upperBound δ μ ν)

/-- Metric-space domination `wfrDist δ μ ν ≤ dist μ ν` on `TauCeti.WassersteinSpace 2 N`. -/
theorem wfrDist_le_dist_wassersteinSpace {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [StandardBorelSpace N] [BorelSpace N] [SecondCountableTopology N]
    (δ : ℝ) (μ ν : TauCeti.WassersteinSpace 2 N) :
    MeasureTheory.wfrDist δ ((μ : ProbabilityMeasure N) : Measure N)
        ((ν : ProbabilityMeasure N) : Measure N) ≤ dist μ ν := by
  rw [TauCeti.WassersteinSpace.dist_def]
  exact wfrDist_le_toReal_wassersteinEDist_two δ
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)

/-- **Joint reaction–transport `min` upper bound.** -/
theorem wfrDist_le_min_hellinger_wasserstein {N : Type*} [PseudoMetricSpace N]
    [MeasurableSpace N] [OpensMeasurableSpace (N × N)] (δ : ℝ) {μ ν : Measure N}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hfin : TauCeti.wassersteinEDist 2 μ ν ≠ (∞ : ℝ≥0∞)) :
    MeasureTheory.wfrDist δ μ ν ≤ min (2 * |δ| * Real.sqrt (InformationTheory.hellingerSq μ ν))
      (TauCeti.wassersteinEDist 2 μ ν).toReal :=
  le_min (wfr_le_hellinger_fisherRao_limit δ μ ν) (wfrDist_le_toReal_wassersteinEDist_two δ hfin)

private lemma dirac_compl_singleton_zero (x : ℝ) : (Measure.dirac x) ({x}ᶜ) = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_singleton x).compl]; simp

/-- **Strict regime-crossover witness on `ℝ` at `δ = 1`.** -/
theorem exists_wfr_reaction_transport_crossover :
    ∃ (μ₁ ν₁ μ₂ ν₂ : Measure ℝ), IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure ν₁ ∧
      IsProbabilityMeasure μ₂ ∧ IsProbabilityMeasure ν₂ ∧
      MeasureTheory.wfrDist 1 μ₁ ν₁ ≤ (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal ∧
      (TauCeti.wassersteinEDist 2 μ₁ ν₁).toReal <
        2 * |(1 : ℝ)| * Real.sqrt (InformationTheory.hellingerSq μ₁ ν₁) ∧
      MeasureTheory.wfrDist 1 μ₂ ν₂ =
        2 * |(1 : ℝ)| * Real.sqrt (InformationTheory.hellingerSq μ₂ ν₂) ∧
      2 * |(1 : ℝ)| * Real.sqrt (InformationTheory.hellingerSq μ₂ ν₂) <
        (TauCeti.wassersteinEDist 2 μ₂ ν₂).toReal := by
  have hsep_eval : ∀ {δ y : ℝ}, 0 < δ → Real.pi * δ ≤ y →
      MeasureTheory.wfrDist δ (Measure.dirac (0 : ℝ)) (Measure.dirac y) =
        2 * δ * Real.sqrt (InformationTheory.hellingerSq (Measure.dirac 0) (Measure.dirac y)) ∧
      InformationTheory.hellingerSq (Measure.dirac (0 : ℝ)) (Measure.dirac y) = 2 := by
    intro δ y hδ hpi
    have hy0 : 0 ≤ y := (mul_pos Real.pi_pos hδ).le.trans hpi
    obtain ⟨h1, h2⟩ := wfr_eq_hellinger_of_separated_supports hδ
      (measurableSet_singleton (0 : ℝ)) (measurableSet_singleton y)
      (dirac_compl_singleton_zero 0) (dirac_compl_singleton_zero y) (fun u hu v hv ↦ by
        rw [mem_singleton_iff.1 hu, mem_singleton_iff.1 hv, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg hy0]
        exact hpi)
    exact ⟨h1, by linarith [h2, probReal_univ (μ := Measure.dirac (0 : ℝ)),
      probReal_univ (μ := Measure.dirac y)]⟩
  have hw_dirac : ∀ y : ℝ, 0 ≤ y →
      (TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ)) (Measure.dirac y)).toReal = y := by
    intro y hy
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg hy, ENNReal.toReal_ofReal hy]
  refine ⟨Measure.dirac 0, Measure.dirac 1, Measure.dirac 0, Measure.dirac 4,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine wfrDist_le_toReal_wassersteinEDist_two 1 ?_
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero]; exact edist_ne_top (0 : ℝ) 1
  · rw [hw_dirac 1 zero_le_one,
      (hsep_eval (δ := 1 / 4) (y := 1) (by norm_num) (by linarith [Real.pi_lt_four])).2,
      abs_of_pos zero_lt_one, mul_one]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · simpa [abs_of_pos zero_lt_one] using
      (hsep_eval (δ := 1) (y := 4) zero_lt_one (by linarith [Real.pi_lt_four])).1
  · rw [hw_dirac 4 (by norm_num),
      (hsep_eval (δ := 1) (y := 4) zero_lt_one (by linarith [Real.pi_lt_four])).2,
      abs_of_pos zero_lt_one, mul_one,
      show 2 * Real.sqrt 2 = Real.sqrt 8 by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)],
      show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
end WFRBalancedTransport

end PaperLib.MeasureTheory.OptimalTransport.GradientFlowInterop

end
end
