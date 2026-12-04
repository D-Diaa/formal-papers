module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfCylinder.PoissonLift
public import TauCeti.Analysis.PDE.Caccioppoli.Basic
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder

import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local `C^{1,1/2}` Schauder Estimates for Divergence-Form Equations on Balls

Uniform local `C^{1,1/2}` a priori bounds on `closedBall x₀ (R / 2)` for `C¹` weak solutions of
`-div(a ∇u) + ⟨b, ∇u⟩ = g` on `ball x₀ R ⊆ ℝ^{m+1}`, with `a` uniformly elliptic and
`1/2`-Hölder, and `b, g` bounded measurable.

## Main declarations

* `TauCeti.PDE.holderOnWith_gradient_iff_fderiv`: equivalence of Hölder bounds for `∇ u` and
  `fderiv ℝ u`.
* `TauCeti.PDE.exists_caccioppoli_ball_zero`: `L²` gradient bound on `ball 0 (3 * R / 4)`.
* `TauCeti.PDE.exists_c1Half_ball_zero`: uniform `‖∇ u‖_{L^∞}` and `[∇ u]_{1/2}` bounds on
  `closedBall 0 (R / 2)`.
* `TauCeti.PDE.exists_c1Half_ball_of_weakDiv`: translation-invariant `C^{1,1/2}` bound on
  `closedBall x₀ (R / 2)` for arbitrary center `x₀`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

section Helpers

/-- Equivalence of Hölder continuity on a set for `∇ u` and `fderiv ℝ u`. -/
theorem holderOnWith_gradient_iff_fderiv {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ ι → ℝ} {K α : ℝ≥0} {s : Set (EuclideanSpace ℝ ι)} :
    HolderOnWith K α (∇ u) s ↔ HolderOnWith K α (fderiv ℝ u) s := by
  let e := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
  have hrew : ∇ u = fun x ↦ e (fderiv ℝ u x) := by ext x; rfl
  rw [hrew]
  constructor <;> intro h x hx y hy
  · simpa [e, LinearIsometryEquiv.edist_map] using h x hx y hy
  · simpa [e, LinearIsometryEquiv.edist_map] using h x hx y hy

/-- Monotonicity of `HolderOnWith` in the Hölder constant. -/
private lemma holderOnWith_mono_const {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {K K' α : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith K α f s) (hKK' : K ≤ K') :
    HolderOnWith K' α f s :=
  fun x hx y hy ↦ (h x hx y hy).trans (by gcongr)

/-- Pointwise Young inequality absorbing the drift term in the Caccioppoli estimate. -/
private lemma caccioppoli_drift_forcing_pointwise {m : ℕ} {lam Mb Mu Mg : ℝ} (hlam : 0 < lam)
    {ψ u g : ℝ} {b gv : EuclideanSpace ℝ (Fin (m + 1))}
    (hb : ‖b‖ ≤ Mb) (hu : |u| ≤ Mu) (hg : |g| ≤ Mg) :
    2 / lam * ((g - ⟪b, gv⟫_ℝ) * (ψ ^ 2 * u)) ≤
      (1 / 2) * (ψ ^ 2 * ‖gv‖ ^ 2) +
        ψ ^ 2 * ((2 * Mb ^ 2 / lam ^ 2 + 1 / lam) * Mu ^ 2 + (1 / lam) * Mg ^ 2) := by
  have hinner : -⟪b, gv⟫_ℝ * u ≤ Mb * ‖gv‖ * |u| := by
    calc -⟪b, gv⟫_ℝ * u ≤ |-(⟪b, gv⟫_ℝ * u)| := by
          simpa [neg_mul] using le_abs_self (-(⟪b, gv⟫_ℝ * u))
      _ = |⟪b, gv⟫_ℝ| * |u| := by rw [abs_neg, abs_mul]
      _ ≤ (‖b‖ * ‖gv‖) * |u| := by gcongr; exact abs_real_inner_le_norm b gv
      _ ≤ (Mb * ‖gv‖) * |u| := by gcongr
      _ = Mb * ‖gv‖ * |u| := by ring
  have hgu : g * u ≤ |g| * |u| := by simpa [abs_mul] using le_abs_self (g * u)
  have hyoung1 : 2 / lam * (Mb * ‖gv‖ * |u|) ≤
      (1 / 2) * ‖gv‖ ^ 2 + (2 * Mb ^ 2 / lam ^ 2) * u ^ 2 := by
    have hsq : 0 ≤ (1 / 2 : ℝ) * (‖gv‖ - 2 * Mb / lam * |u|) ^ 2 := by positivity
    have hsq' : (1 / 2) * ‖gv‖ ^ 2 + (2 * Mb ^ 2 / lam ^ 2) * |u| ^ 2 -
        2 / lam * (Mb * ‖gv‖ * |u|) =
        (1 / 2) * (‖gv‖ - 2 * Mb / lam * |u|) ^ 2 := by
      field_simp; ring
    rw [sq_abs] at hsq'
    linarith [hsq, hsq']
  have hyoung2 : 2 / lam * (|g| * |u|) ≤ (1 / lam) * (g ^ 2 + u ^ 2) := by
    have hsq : 0 ≤ (|g| - |u|) ^ 2 := sq_nonneg _
    have hmul : 2 * (|g| * |u|) ≤ g ^ 2 + u ^ 2 := by nlinarith [hsq, sq_abs g, sq_abs u]
    calc 2 / lam * (|g| * |u|) = (2 * (|g| * |u|)) / lam := by ring
      _ ≤ (g ^ 2 + u ^ 2) / lam := div_le_div_of_nonneg_right hmul hlam.le
      _ = (1 / lam) * (g ^ 2 + u ^ 2) := by ring
  have hu2 : u ^ 2 ≤ Mu ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hg2 : g ^ 2 ≤ Mg ^ 2 := by
    rw [← sq_abs g]; exact pow_le_pow_left₀ (abs_nonneg g) hg 2
  have hcore : 2 / lam * ((g - ⟪b, gv⟫_ℝ) * u) ≤
      (1 / 2) * ‖gv‖ ^ 2 +
        ((2 * Mb ^ 2 / lam ^ 2 + 1 / lam) * Mu ^ 2 + (1 / lam) * Mg ^ 2) := by
    have h1 : (g - ⟪b, gv⟫_ℝ) * u = g * u + (-⟪b, gv⟫_ℝ * u) := by ring
    have h2 : 2 / lam * ((g - ⟪b, gv⟫_ℝ) * u) ≤
        2 / lam * (|g| * |u|) + 2 / lam * (Mb * ‖gv‖ * |u|) := by
      rw [h1, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hgu (by positivity))
        (mul_le_mul_of_nonneg_left hinner (by positivity))
    have h3 : (2 * Mb ^ 2 / lam ^ 2 + 1 / lam) * u ^ 2 ≤
        (2 * Mb ^ 2 / lam ^ 2 + 1 / lam) * Mu ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h4 : (1 / lam) * g ^ 2 ≤ (1 / lam) * Mg ^ 2 :=
      mul_le_mul_of_nonneg_left hg2 (by positivity)
    linarith [h2, hyoung1, hyoung2, h3, h4]
  have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg ψ)
  linarith [hmul]

/-- Test-function form of a ball weak equation restricted to a smaller open ball `Ωr`. -/
private lemma weakDiv_test_eq_sub {m : ℕ} {Mb Mg R r : ℝ} (hrR : r < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_cont : ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg)
    (hweak : ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (matrixBilinearForm (a x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
          ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (w : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2)
    (hw_grad : W1p.gradient w =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)]
      ∇ u)
    (φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩, ℝ)) :
    energyFormH1 a 0 0 w
        (W1p.ofTestFunctionₗ volume
          ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2 φ) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        (g x - ⟪b x, ∇ u x⟫_ℝ) *
          W1p.value (W1p.ofTestFunctionₗ volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2 φ) x := by
  let Ωr : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 r, isOpen_ball⟩
  let ΩR : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 R, isOpen_ball⟩
  have hsub : (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ΩR := ball_subset_ball hrR.le
  have hle : Ωr ≤ ΩR := hsub
  have hfin_r : volume (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) < ⊤ :=
    measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨by simpa using hfin_r⟩
  have hgrad_cont : ContinuousOn (∇ u) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨Mgrad₀, hMgrad₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn
      (hgrad_cont.mono (closedBall_subset_ball hrR))
  set Mgrad := max Mgrad₀ 0
  have hgrad_bdd :
      ∀ x ∈ (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖∇ u x‖ ≤ Mgrad :=
    fun x hx ↦ (hMgrad₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  rw [energyFormH1_zero_zero_eq_setIntegral]
  let φR : 𝓓(ΩR, ℝ) := TestFunction.monoCLM ℝ φ
  have hφR_coe : (φR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = φ := by
    have hle' : (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ ΩR := hle
    simp [φR, TestFunction.monoCLM_apply, hle']
  have hts : tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ⊆ Ωr := φ.tsupport_subset
  have hφ_zero : ∀ x, x ∉ (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
      (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)
  have hgradφ_zero : ∀ x, x ∉ (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
      ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := fun x hx ↦ by
    have h0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts (tsupport_fderiv_subset ℝ h))
    simp [gradient, h0]
  have hLHS : ∫ x in Ωr, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ωr 2 φ) x) (W1p.gradient w x) =
      ∫ x in Ωr, matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hw_grad] with x h1 h2
    rw [W1p.gradient_ofTestFunctionₗ, h1, h2]
  have hRHS : ∫ x in Ωr, (g x - ⟪b x, ∇ u x⟫_ℝ) *
        W1p.value (W1p.ofTestFunctionₗ volume Ωr 2 φ) x =
      ∫ x in Ωr, (g x - ⟪b x, ∇ u x⟫_ℝ) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
    rw [hx]
  change ∫ x in Ωr, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ωr 2 φ) x) (W1p.gradient w x) =
      ∫ x in Ωr, (g x - ⟪b x, ∇ u x⟫_ℝ) *
        W1p.value (W1p.ofTestFunctionₗ volume Ωr 2 φ) x
  rw [hLHS, hRHS]
  have hwR := hweak φR
  rw [hφR_coe] at hwR
  have hrestr1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (matrixBilinearForm (a x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
          ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
      ∫ x in Ωr,
        (matrixBilinearForm (a x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
          ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet hsub
      fun x hx ↦ by simp [hφ_zero x hx.2, hgradφ_zero x hx.2]
  have hrestr2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      ∫ x in Ωr, g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet hsub
      fun x hx ↦ by simp [hφ_zero x hx.2]
  rw [hrestr1, hrestr2] at hwR
  have hInt_a : Integrable
      (fun x ↦ matrixBilinearForm (a x)
        (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x))
      (volume.restrict Ωr) := by
    have hcont : ContinuousOn
        (fun x ↦ matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x))
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) := by
      have h1 : ContinuousOn (fun x ↦ matrixBilinearForm (a x))
          (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
        continuous_matrixBilinearForm.comp_continuousOn
          (ha_cont.mono (closedBall_subset_ball hrR))
      have h2 : ContinuousOn (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))
          (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
        (φ.contDiff.continuous_gradient (by simp)).continuousOn
      exact (h1.clm_apply h2).clm_apply (hgrad_cont.mono (closedBall_subset_ball hrR))
    exact (hcont.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r)).mono_set
      ball_subset_closedBall
  have hφm : MemLp (fun x ↦ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) 2
      (volume.restrict Ωr) :=
    φ.contDiff.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r)
      isOpen_ball.measurableSet ball_subset_closedBall 2
  have hInt_b : Integrable
      (fun x ↦ ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
      (volume.restrict Ωr) := by
    have hbm : MemLp (fun x ↦ ⟪b x, ∇ u x⟫_ℝ) 2 (volume.restrict Ωr) :=
      MemLp.of_bound
        ((hb_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).inner
          ((hgrad_cont.mono hsub).aestronglyMeasurable isOpen_ball.measurableSet))
        (max Mb 0 * Mgrad) (by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm (b x) (∇ u x)).trans
            (mul_le_mul ((hb_bdd x (hsub hx)).trans (le_max_left _ _))
              (hgrad_bdd x hx) (norm_nonneg _) (le_max_right _ _)))
    exact hbm.integrable_mul hφm
  have hInt_g : Integrable (fun x ↦ g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
      (volume.restrict Ωr) := by
    have hgm : MemLp g 2 (volume.restrict Ωr) :=
      MemLp.of_bound (hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) (max Mg 0) (by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact (hg_bdd x (hsub hx)).trans (le_max_left _ _))
    exact hgm.integrable_mul hφm
  rw [integral_add hInt_a hInt_b] at hwR
  have hsub_eq : ∫ x in Ωr, (g x - ⟪b x, ∇ u x⟫_ℝ) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
      (∫ x in Ωr, g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) -
        ∫ x in Ωr, ⟪b x, ∇ u x⟫_ℝ *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    rw [← integral_sub hInt_g hInt_b]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  linarith [hwR, hsub_eq]

/-- `L²` membership of `g - ⟪b, ∇ u⟫` on an inner ball `ball 0 r` (`r < R`). -/
private lemma memLp_rhs_ball {m : ℕ} {Mb Mg R r : ℝ} (hrR : r < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg) :
    MemLp (fun x ↦ g x - ⟪b x, ∇ u x⟫_ℝ) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 R :=
    ball_subset_ball hrR.le
  have hfin : volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) :=
    ⟨by simpa using hfin⟩
  have hgrad_cont : ContinuousOn (∇ u) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨Mg₀, hMg₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn
      (hgrad_cont.mono (closedBall_subset_ball hrR))
  refine MemLp.of_bound
    ((hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
      ((hb_meas.mono_measure (Measure.restrict_mono hsub le_rfl)).inner
        ((hgrad_cont.mono hsub).aestronglyMeasurable isOpen_ball.measurableSet)))
    (max Mg 0 + max Mb 0 * max Mg₀ 0) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  have hbi : |⟪b x, ∇ u x⟫_ℝ| ≤ max Mb 0 * max Mg₀ 0 :=
    (abs_real_inner_le_norm (b x) (∇ u x)).trans
      (mul_le_mul ((hb_bdd x (hsub hx)).trans (le_max_left _ _))
        ((hMg₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add ((hg_bdd x (hsub hx)).trans (le_max_left _ _)) hbi)

/-- Extending a ball weak equation from `𝓓(ball 0 R, ℝ)` to `W1p0 volume (ball 0 r) 2`
for `0 < r < R`. -/
private lemma weakDiv_to_w1p0 {m : ℕ} {lam Lam Mb Mg R r : ℝ} (hrR : r < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_ell : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam)
    (ha_cont : ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg)
    (hweak : ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (matrixBilinearForm (a x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
          ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (w : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2)
    (hw_grad : W1p.gradient w =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)]
      ∇ u) :
    ∀ v : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2,
      energyFormH1 a 0 0 w (v : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          (g x - ⟪b x, ∇ u x⟫_ℝ) *
            W1p.value (v : W1p volume
              ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) x := by
  let Ωr : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 r, isOpen_ball⟩
  have hsub : (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := ball_subset_ball hrR.le
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (m + 1) → Fin (m + 1) → ℝ))
  have ha_mem : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ωr) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) ha_ell.upper_nonneg
      ((ha_cont.mono hsub).aestronglyMeasurable isOpen_ball.measurableSet)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx η ξ ↦ ha_ell.upper_bound (hsub hx) η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ g x - ⟪b x, ∇ u x⟫_ℝ
  have hF_mem : MemLp F 2 (volume.restrict Ωr) :=
    memLp_rhs_ball hrR hu_cd hb_meas hb_bdd hg_meas hg_bdd
  let L : W1p volume Ωr 2 →L[ℝ] ℝ :=
    energyFormH1L ha_mem w - (innerSL ℝ (hF_mem.toLp F)).comp W1p.valueL
  have hL_eval : ∀ z : W1p volume Ωr 2,
      L z = energyFormH1 a 0 0 w z - ∫ x in Ωr, F x * W1p.value z x := fun z ↦ by
    have hinner : ⟪hF_mem.toLp F, W1p.value z⟫_ℝ = ∫ x in Ωr, F x * W1p.value z x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF_mem.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply, energyFormH1L_apply,
      innerSL_apply_apply, W1p.valueL_apply, hinner]
    rfl
  have hL_test :
      ∀ φ : 𝓓(Ωr, ℝ), L (W1p.ofTestFunctionₗ volume Ωr 2 φ) = 0 := fun φ ↦ by
    rw [hL_eval, sub_eq_zero]
    exact weakDiv_test_eq_sub hrR hu_cd ha_cont hb_meas hb_bdd hg_meas hg_bdd hweak w hw_grad φ
  have hsub_zero : (w1p0Submodule volume Ωr 2 : Set (W1p volume Ωr 2)) ⊆ {z | L z = 0} :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) hL_test
  intro v
  have hv := hsub_zero v.2
  simp only [mem_ofPred_eq, hL_eval] at hv
  exact sub_eq_zero.1 hv

end Helpers

section Caccioppoli

/-- Upper bound on the energy integral in the Caccioppoli cutoff inequality. -/
private lemma caccioppoli_energy_le {m : ℕ} {lam Mb Mu Mg R r : ℝ}
    (hlam : 0 < lam) (hrR : r < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hu_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |u x| ≤ Mu)
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg)
    (w : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2)
    (hw_val : W1p.value w =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)] u)
    (hw_grad : W1p.gradient w =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)]
      ∇ u)
    (v : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hv_val : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r),
      W1p.value (v : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) x =
        ψ x ^ 2 * W1p.value w x) :
    let Dconst : ℝ := (4 * Mb ^ 2 / lam ^ 2 + 2 / lam) * Mu ^ 2 + (2 / lam) * Mg ^ 2
    2 / lam * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        (g x - ⟪b x, ∇ u x⟫_ℝ) *
          W1p.value (v : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) x ≤
      (1 / 2) * (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2) +
        (1 / 2) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, ψ x ^ 2 * Dconst := by
  intro Dconst
  have hsub : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ⊆ ball 0 R :=
    ball_subset_ball hrR.le
  have hfin_r : volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) :=
    ⟨by simpa using hfin_r⟩
  have hE_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        (g x - ⟪b x, ∇ u x⟫_ℝ) *
          W1p.value (v : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) x =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        (g x - ⟪b x, W1p.gradient w x⟫_ℝ) * (ψ x ^ 2 * W1p.value w x) := by
    refine integral_congr_ae ?_
    filter_upwards [hw_grad, hv_val] with x hgw hvx
    rw [hgw, hvx]
  obtain ⟨Mψ₀, hMψ₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn
      hψ.continuous.continuousOn
  set Mψ := max Mψ₀ 0
  have hψ2_ae : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r),
      ‖ψ x ^ 2‖ ≤ Mψ ^ 2 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |ψ x| ≤ Mψ := by
      rw [← Real.norm_eq_abs]
      exact (hMψ₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hInt_L : Integrable (fun x ↦ ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (W1p.gradient w))).bdd_mul
      (hψ.continuous.pow 2).aestronglyMeasurable hψ2_ae
  have hInt_D : Integrable (fun x ↦ ψ x ^ 2 * (Dconst / 2))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) :=
    (integrable_const (Dconst / 2)).bdd_mul (hψ.continuous.pow 2).aestronglyMeasurable hψ2_ae
  have hFm := memLp_rhs_ball hrR hu_cd hb_meas hb_bdd hg_meas hg_bdd
  have hInt_E : Integrable
      (fun x ↦ 2 / lam * ((g x - ⟪b x, W1p.gradient w x⟫_ℝ) * (ψ x ^ 2 * W1p.value w x)))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) := by
    refine ((hFm.integrable_mul
      (Lp.memLp (W1p.value (v : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2)))).const_mul
      (2 / lam)).congr ?_
    filter_upwards [hw_grad, hv_val] with x hgw hvx
    simp only [Pi.mul_apply, hgw, hvx]
  have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r),
      2 / lam * ((g x - ⟪b x, W1p.gradient w x⟫_ℝ) * (ψ x ^ 2 * W1p.value w x)) ≤
        (1 / 2) * (ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2) + ψ x ^ 2 * (Dconst / 2) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hw_val] with x hx hval
    have hkey := caccioppoli_drift_forcing_pointwise hlam (Mu := Mu) (Mg := Mg)
      (u := W1p.value w x) (hb_bdd x (hsub hx))
      (by rw [hval]; exact hu_bdd x (hsub hx)) (hg_bdd x (hsub hx))
      (ψ := ψ x) (gv := W1p.gradient w x)
    exact hkey.trans_eq (by dsimp only [Dconst]; ring)
  have hhalf_D :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, ψ x ^ 2 * (Dconst / 2) =
        (1 / 2) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, ψ x ^ 2 * Dconst := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  calc 2 / lam * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          (g x - ⟪b x, ∇ u x⟫_ℝ) *
            W1p.value (v : W1p volume
              ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) x
      = ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          2 / lam * ((g x - ⟪b x, W1p.gradient w x⟫_ℝ) * (ψ x ^ 2 * W1p.value w x)) := by
        rw [hE_eq, ← integral_const_mul]
    _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          ((1 / 2) * (ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2) + ψ x ^ 2 * (Dconst / 2)) :=
        integral_mono_ae hInt_E ((hInt_L.const_mul (1 / 2)).add hInt_D) hpt
    _ = (1 / 2) * (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
            ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2) +
          (1 / 2) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, ψ x ^ 2 * Dconst := by
        rw [integral_add (hInt_L.const_mul (1 / 2)) hInt_D, integral_const_mul, hhalf_D]

/-- Cutoff Caccioppoli step on an inner ball `ball 0 r` (`r < R`). -/
private lemma caccioppoli_cutoff_step {m : ℕ} {lam Lam Mb Mu Mg R r : ℝ}
    (hlam : 0 < lam) (hrR : r < R)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hu_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |u x| ≤ Mu)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_ell : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam)
    (ha_cont : ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg)
    (w : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2)
    (hw_val : W1p.value w =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)] u)
    (hw_grad : W1p.gradient w =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)]
      ∇ u)
    (hw_weak :
      ∀ v : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2,
      energyFormH1 a 0 0 w (v : W1p volume
        ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          (g x - ⟪b x, ∇ u x⟫_ℝ) *
            W1p.value (v : W1p volume
              ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, isOpen_ball⟩ 2) x)
    (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :
    let Dconst : ℝ := (4 * Mb ^ 2 / lam ^ 2 + 2 / lam) * Mu ^ 2 + (2 / lam) * Mg ^ 2
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
        ψ x ^ 2 * ‖W1p.gradient w x‖ ^ 2 ≤
      (2 * (2 * Lam / lam) ^ 2) *
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
          ‖∇ ψ x‖ ^ 2 * W1p.value w x ^ 2) +
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r, ψ x ^ 2 * Dconst := by
  intro Dconst
  let Ωr : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 r, isOpen_ball⟩
  have hsub : (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := ball_subset_ball hrR.le
  have ha_ellr : UniformlyEllipticOn (Ωr : Set (EuclideanSpace ℝ (Fin (m + 1)))) a lam Lam :=
    ha_ell.mono_set hsub
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin (m + 1) → Fin (m + 1) → ℝ))
  have ha_measr : AEStronglyMeasurable a (volume.restrict Ωr) :=
    (ha_cont.mono hsub).aestronglyMeasurable isOpen_ball.measurableSet
  obtain ⟨v, hv_val, -, hstep⟩ :=
    ha_ellr.exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1 ha_measr w hψ hcpt hts
  have hE_le := caccioppoli_energy_le hlam hrR hu_cd hu_bdd hb_meas hb_bdd hg_meas hg_bdd
    w hw_val hw_grad v hψ hv_val
  rw [← hw_weak v] at hE_le
  have halg : ∀ A B E D : ℝ,
      A ≤ B + E → E ≤ (1 / 2) * A + (1 / 2) * D → A ≤ 2 * B + D :=
    fun _ _ _ _ h1 h2 ↦ by linarith
  have hfin := halg _ _ _ _ hstep hE_le
  rw [← mul_assoc] at hfin
  exact hfin

/-- **Local Caccioppoli `L²` gradient bound on `ball 0 (3 * R / 4)`.**
For any `C¹` weak solution `u` of `-div(a ∇u) + ⟨b, ∇u⟩ = g` on `ball 0 R` with continuous
uniformly elliptic `a` (`lam, Lam`) and bounded measurable `b, g` (`‖b‖ ≤ Mb`, `|u| ≤ Mu`,
`|g| ≤ Mg`), the `L²` norm of `∇ u` on `ball 0 (3 * R / 4)` is at most `C * (Mu + Mg)` with `C > 0`
depending only on `(m, lam, Lam, Mb, R)`. -/
theorem exists_caccioppoli_ball_zero (m : ℕ) {lam Lam Mb R : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
      {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
      {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu Mg : ℝ},
      0 ≤ Mu → 0 ≤ Mg →
      ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |u x| ≤ Mu) →
      UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam →
      ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) →
      AEStronglyMeasurable b
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb) →
      AEStronglyMeasurable g
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg) →
      (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          (matrixBilinearForm (a x)
              (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
            ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
            g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) →
      √(∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4), ‖∇ u x‖ ^ 2) ≤
        C * (Mu + Mg) := by
  obtain ⟨Cc, hCc, hcacc_loc⟩ :=
    exists_setIntegral_ball_norm_gradient_sq_le_add_setIntegral_of_cutoff (ι := Fin (m + 1))
  obtain ⟨R7, hR7_eq⟩ : ∃ R7 : ℝ, R7 = 7 * R / 8 := ⟨_, rfl⟩
  have hR7_pos : 0 < R7 := by linarith [hR7_eq, hR]
  have hR7_lt : R7 < R := by linarith [hR7_eq, hR]
  have h34_lt : 3 * R / 4 < R7 := by linarith [hR7_eq, hR]
  obtain ⟨V7, hV7_eq⟩ : ∃ V7 : ℝ,
      V7 = (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7)).toReal := ⟨_, rfl⟩
  have hV7_pos : 0 < V7 := hV7_eq ▸
    ENNReal.toReal_pos (measure_ball_pos volume _ hR7_pos).ne' measure_ball_lt_top.ne
  obtain ⟨K₀, hK₀_eq⟩ : ∃ K₀ : ℝ,
      K₀ = 2 * (2 * Lam / lam) ^ 2 * (Cc / (R7 - 3 * R / 4)) ^ 2 +
        (4 * Mb ^ 2 / lam ^ 2 + 2 / lam) + 2 / lam := ⟨_, rfl⟩
  have hK₀_pos : 0 < K₀ := hK₀_eq ▸ by positivity
  refine ⟨√(V7 * K₀), Real.sqrt_pos.2 (mul_pos hV7_pos hK₀_pos), ?_⟩
  intro u a b g Mu Mg hMu hMg hu_cd hu_bdd ha_ell ha_cont hb_meas hb_bdd hg_meas hg_bdd hweak
  let Ω7 : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 R7, isOpen_ball⟩
  have hsub7 : (Ω7 : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 R :=
    ball_subset_ball hR7_lt.le
  obtain ⟨w, hw_val, hw_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω7) (p := 2) isOpen_ball hu_cd
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R7)
    ball_subset_closedBall (closedBall_subset_ball hR7_lt)
  have hw_weak := weakDiv_to_w1p0 hR7_lt hu_cd ha_ell ha_cont hb_meas hb_bdd hg_meas
    hg_bdd hweak w hw_grad
  have hfin7 : volume (Ω7 : Set (EuclideanSpace ℝ (Fin (m + 1)))) < ⊤ :=
    measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (Ω7 : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨by simpa using hfin7⟩
  obtain ⟨Dconst, hDconst_eq⟩ : ∃ Dconst : ℝ,
      Dconst = (4 * Mb ^ 2 / lam ^ 2 + 2 / lam) * Mu ^ 2 + (2 / lam) * Mg ^ 2 := ⟨_, rfl⟩
  have hDconst_nn : 0 ≤ Dconst := hDconst_eq ▸ by positivity
  have hloc := hcacc_loc w (A := 2 * (2 * Lam / lam) ^ 2) (g := fun _ ↦ Dconst) (x₀ := 0)
    (r := 3 * R / 4) (R := R7) (by positivity) (integrable_const Dconst)
    (.of_forall fun _ ↦ hDconst_nn) h34_lt Subset.rfl
    (fun ψ hψ hcpt hts ↦ by
      rw [hDconst_eq]
      exact caccioppoli_cutoff_step hlam hR7_lt hu_cd hu_bdd ha_ell ha_cont
        hb_meas hb_bdd hg_meas hg_bdd w hw_val hw_grad hw_weak ψ hψ hcpt hts)
  have hL_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4), ‖∇ u x‖ ^ 2 =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4),
        ‖W1p.gradient w x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball h34_lt.le) hw_grad] with x hx
    rw [hx]
  have hu_L2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7, W1p.value w x ^ 2 ≤
      V7 * Mu ^ 2 := by
    have hpt : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7),
        W1p.value w x ^ 2 ≤ Mu ^ 2 := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hw_val] with x hx hval
      rw [hval, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x (hsub7 hx)) 2
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7, W1p.value w x ^ 2
        ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7, Mu ^ 2 :=
          integral_mono_ae (Lp.memLp (W1p.value w)).integrable_sq (integrable_const _) hpt
      _ = V7 * Mu ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, ← hV7_eq]
  have hD_int : ∫ _ in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7, Dconst = V7 * Dconst := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, ← hV7_eq]
  rw [hD_int] at hloc
  have hMu_le : Mu ^ 2 ≤ (Mu + Mg) ^ 2 := by nlinarith [hMu, hMg]
  have hMg_le : Mg ^ 2 ≤ (Mu + Mg) ^ 2 := by nlinarith [hMu, hMg]
  have hsq_le :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4), ‖∇ u x‖ ^ 2 ≤
        (√(V7 * K₀) * (Mu + Mg)) ^ 2 := by
    rw [hL_eq, mul_pow, Real.sq_sqrt (mul_nonneg hV7_pos.le hK₀_pos.le)]
    have hD_le : Dconst ≤ ((4 * Mb ^ 2 / lam ^ 2 + 2 / lam) + 2 / lam) * (Mu + Mg) ^ 2 := by
      rw [hDconst_eq]
      have h1 : (4 * Mb ^ 2 / lam ^ 2 + 2 / lam) * Mu ^ 2 ≤
          (4 * Mb ^ 2 / lam ^ 2 + 2 / lam) * (Mu + Mg) ^ 2 :=
        mul_le_mul_of_nonneg_left hMu_le (by positivity)
      have h2 : (2 / lam) * Mg ^ 2 ≤ (2 / lam) * (Mu + Mg) ^ 2 :=
        mul_le_mul_of_nonneg_left hMg_le (by positivity)
      linarith [h1, h2]
    have hstep1 : 2 * (2 * Lam / lam) ^ 2 * (Cc / (R7 - 3 * R / 4)) ^ 2 *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7, W1p.value w x ^ 2 ≤
        2 * (2 * Lam / lam) ^ 2 * (Cc / (R7 - 3 * R / 4)) ^ 2 * (V7 * (Mu + Mg) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (hu_L2.trans (mul_le_mul_of_nonneg_left hMu_le hV7_pos.le)) (by positivity)
    have hstep2 : V7 * Dconst ≤
        V7 * (((4 * Mb ^ 2 / lam ^ 2 + 2 / lam) + 2 / lam) * (Mu + Mg) ^ 2) :=
      mul_le_mul_of_nonneg_left hD_le hV7_pos.le
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4),
            ‖W1p.gradient w x‖ ^ 2
        ≤ 2 * (2 * Lam / lam) ^ 2 * (Cc / (R7 - 3 * R / 4)) ^ 2 * (V7 * (Mu + Mg) ^ 2) +
          V7 * (((4 * Mb ^ 2 / lam ^ 2 + 2 / lam) + 2 / lam) * (Mu + Mg) ^ 2) := by
          linarith [hloc, hstep1, hstep2]
      _ = V7 * K₀ * (Mu + Mg) ^ 2 := by rw [hK₀_eq]; ring
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

end Caccioppoli

section BallSchauderZero

/-- Divergence lifting of the lower-order right-hand side `g - ⟨b, ∇ u⟩` on `ball 0 t` via
the fixed-radius Poisson lift on `ball 0 (7 * R / 8)`. -/
private lemma lift_rhs_ball {m : ℕ} {Mb R Clift Mg t Mt : ℝ}
    (hMb : 0 ≤ Mb) (hR : 0 < R) (hClift : 0 < Clift) (hMg : 0 ≤ Mg)
    (ht_ltR7 : t < 7 * R / 8) (hMt_nn : 0 ≤ Mt)
    (hlift : ∀ {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      MemLp F (2 * (m + 1) : ℕ)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8))) →
      ∃ G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8),
          ‖G x‖ ≤ Clift * (eLpNorm F (2 * (m + 1) : ℕ)
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8)))).toReal) ∧
        HolderOnWith
          (Clift * (eLpNorm F (2 * (m + 1) : ℕ)
            (volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8)))).toReal).toNNReal
          (1 / 2) G (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8)) ∧
        ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8),
            isOpen_ball⟩, ℝ),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8),
            ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8), F x * φ x)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (ha_cont : ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg)
    (hweak : ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (matrixBilinearForm (a x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
          ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (wt : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t, isOpen_ball⟩ 2)
    (hwt_grad :
      W1p.gradient wt =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t)]
        ∇ u)
    (hMt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) t, ‖∇ u x‖ ≤ Mt) :
    let Vp : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8))).toReal ^
      (1 / (2 * (m + 1) : ℝ))
    ∃ Gt : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      HolderOnWith (Clift * Vp * (Mg + Mb * Mt)).toNNReal (1 / 2) Gt
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t) ∧
      ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t, isOpen_ball⟩, ℝ),
        energyFormH1 a 0 0 wt
          (W1p.ofTestFunctionₗ volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t, isOpen_ball⟩ 2 φ) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
            ⟪Gt x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ := by
  intro Vp
  set R7 : ℝ := 7 * R / 8
  set p : ℝ≥0∞ := ((2 * (m + 1) : ℕ) : ℝ≥0∞)
  have hp_toReal : p.toReal = (2 * (m + 1) : ℝ) := by
    rw [ENNReal.toReal_natCast]; push_cast; rfl
  have hR7_lt : R7 < R := by dsimp only [R7]; linarith
  have ht_ltR : t < R := by linarith
  let Ωt : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 t, isOpen_ball⟩
  let Ω7 : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 R7, isOpen_ball⟩
  have ht7 : (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Ω7 := ball_subset_ball ht_ltR7.le
  have h7R : (Ω7 : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 R :=
    ball_subset_ball hR7_lt.le
  have htR : (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 R := ht7.trans h7R
  have hgrad_cont : ContinuousOn (∇ u) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  let Ft : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t).indicator
      (fun x ↦ g x - ⟪b x, ∇ u x⟫_ℝ)
  have hFt_meas : AEStronglyMeasurable Ft
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7)) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_ball
    exact (hg_meas.mono_measure (Measure.restrict_mono h7R le_rfl)).sub
      ((hb_meas.mono_measure (Measure.restrict_mono h7R le_rfl)).inner
        ((hgrad_cont.mono h7R).aestronglyMeasurable isOpen_ball.measurableSet))
  have hFt_bdd : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7),
      ‖Ft x‖ ≤ Mg + Mb * Mt := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    by_cases hxt : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t
    · simp only [Ft, indicator_of_mem hxt, Real.norm_eq_abs]
      have hxR : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := htR hxt
      have hbi : |⟪b x, ∇ u x⟫_ℝ| ≤ Mb * Mt :=
        (abs_real_inner_le_norm (b x) (∇ u x)).trans
          (mul_le_mul (hb_bdd x hxR) (hMt x (ball_subset_closedBall hxt)) (norm_nonneg _) hMb)
      exact (abs_sub _ _).trans (add_le_add (hg_bdd x hxR) hbi)
    · simp only [Ft, indicator_of_notMem hxt, norm_zero]
      positivity
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hFt_mem : MemLp Ft (2 * (m + 1) : ℕ)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7)) :=
    MemLp.of_bound hFt_meas (Mg + Mb * Mt) hFt_bdd
  have hFt_norm : (eLpNorm Ft (2 * (m + 1) : ℕ)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7))).toReal ≤
      (Mg + Mb * Mt) * Vp := by
    have h1 := eLpNorm_le_of_ae_bound (p := p) hFt_meas hFt_bdd
    rw [Measure.restrict_apply_univ] at h1
    have hfin_R : volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7) ^ p.toReal⁻¹ *
        ENNReal.ofReal (Mg + Mb * Mt) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by rw [hp_toReal]; positivity)
        measure_ball_lt_top.ne) ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono hfin_R h1
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      inv_eq_one_div, hp_toReal, mul_comm] at h2
    exact h2
  obtain ⟨Gt, -, hGt_hol7, hGt_weak7⟩ := hlift hFt_mem
  refine ⟨Gt, ?_, ?_⟩
  · have hleK : (Clift * (eLpNorm Ft (2 * (m + 1) : ℕ)
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7))).toReal).toNNReal ≤
        (Clift * Vp * (Mg + Mb * Mt)).toNNReal :=
      Real.toNNReal_le_toNNReal (by
        calc Clift * (eLpNorm Ft (2 * (m + 1) : ℕ)
              (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7))).toReal
            ≤ Clift * ((Mg + Mb * Mt) * Vp) := mul_le_mul_of_nonneg_left hFt_norm hClift.le
          _ = Clift * Vp * (Mg + Mb * Mt) := by ring)
    exact (holderOnWith_mono_const hGt_hol7 hleK).mono ht7
  · intro φ
    have h1 := weakDiv_test_eq_sub ht_ltR hu_cd ha_cont hb_meas hb_bdd hg_meas hg_bdd hweak wt
      hwt_grad φ
    rw [h1]
    have h2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
          (g x - ⟪b x, ∇ u x⟫_ℝ) *
            W1p.value (W1p.ofTestFunctionₗ volume Ωt 2 φ) x =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
          (g x - ⟪b x, ∇ u x⟫_ℝ) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
      rw [hx]
    change ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t, (g x - ⟪b x, ∇ u x⟫_ℝ) *
          W1p.value (W1p.ofTestFunctionₗ volume Ωt 2 φ) x = _
    rw [h2]
    let φ7 : 𝓓(Ω7, ℝ) := TestFunction.monoCLM ℝ φ
    have hφ7_coe : (φ7 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = φ := by
      have hle' : (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t, isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ Ω7 := ht7
      simp [φ7, TestFunction.monoCLM_apply, hle']
    have hts :
        tsupport (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ⊆ Ωt := φ.tsupport_subset
    have hφ_zero : ∀ x, x ∉ (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)
    have hgradφ_zero : ∀ x, x ∉ (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
        ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 := fun x hx ↦ by
      have h0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts (tsupport_fderiv_subset ℝ h))
      simp [gradient, h0]
    have hG7 := hGt_weak7 φ7
    rw [hφ7_coe] at hG7
    have hL7 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7,
          ⟪Gt x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
          ⟪Gt x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet ht7
        fun x hx ↦ by simp [hgradφ_zero x hx.2]
    have hR7' : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7,
          Ft x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
          (g x - ⟪b x, ∇ u x⟫_ℝ) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
      have h3 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R7,
            Ft x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t,
            Ft x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet ht7
          fun x hx ↦ by simp [hφ_zero x hx.2]
      rw [h3]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
      simp [Ft, hx]
    rw [← hR7', ← hG7, hL7]

/-- Single-step Schauder estimate on `closedBall 0 ((s + t) / 2)` from fixed-radius divergence
lifting on `ball 0 (7 * R / 8)` and `DivergenceFormSchauder` on `ball 0 t`. -/
private lemma holderOnWith_gradient_mid_ball {m : ℕ} {lam Lam : ℝ} {Ka : ℝ≥0}
    {Mb R Clift Csch Cen Mu Mg s t Mt : ℝ}
    (hMb : 0 ≤ Mb) (hR : 0 < R) (hClift : 0 < Clift) (hCsch : 0 ≤ Csch)
    (hMg : 0 ≤ Mg) (hs : R / 2 ≤ s) (hst : s < t) (ht : t ≤ 3 * R / 4)
    (hMt_nn : 0 ≤ Mt)
    (hlift : ∀ {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      MemLp F (2 * (m + 1) : ℕ)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8))) →
      ∃ G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8),
          ‖G x‖ ≤ Clift * (eLpNorm F (2 * (m + 1) : ℕ)
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8)))).toReal) ∧
        HolderOnWith
          (Clift * (eLpNorm F (2 * (m + 1) : ℕ)
            (volume.restrict
              (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8)))).toReal).toNNReal
          (1 / 2) G (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8)) ∧
        ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8),
            isOpen_ball⟩, ℝ),
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8),
            ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ =
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8), F x * φ x)
    (hsch : ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {Ka' KG : ℝ≥0}
      {S : Set (EuclideanSpace ℝ (Fin (m + 1)))} {r : ℝ},
      UniformlyEllipticOn S a lam Lam →
      HolderOnWith Ka' (1 / 2) (fun x ↦ matrixBilinearForm (a x)) (thickening r S) →
      HolderOnWith KG (1 / 2) G (thickening r S) →
      (Ka' : ℝ) * r ^ ((1 / 2 : ℝ≥0) : ℝ) ≤ (Ka : ℝ) * (R / 2) ^ (1 / 2 : ℝ) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x⟫_ℝ) →
      0 < r → thickening r S ⊆ Omega →
        HolderOnWith
          (Csch * (KG + r ^ (-(((m : ℝ) + 1) / 2 + ((1 / 2 : ℝ≥0) : ℝ))) *
            ‖W1p.gradient u‖)).toNNReal (1 / 2)
          (TauCeti.MeasureTheory.preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (m + 1)) →
              EuclideanSpace ℝ (Fin (m + 1)))) S)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (ha_ell : UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam)
    (ha_hol : HolderOnWith Ka (1 / 2) (fun x ↦ matrixBilinearForm (a x))
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hb_meas : AEStronglyMeasurable b
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hb_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb)
    (hg_meas : AEStronglyMeasurable g
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)))
    (hg_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg)
    (hweak : ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (matrixBilinearForm (a x)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
          ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x)
    (hEn :
      √(∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4), ‖∇ u x‖ ^ 2) ≤
        Cen * (Mu + Mg))
    (hMt : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) t, ‖∇ u x‖ ≤ Mt) :
    let Vp : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8))).toReal ^
      (1 / (2 * (m + 1) : ℝ))
    let β : ℝ := ((m : ℝ) + 2) / 2
    HolderOnWith
      ((Csch * Clift * Vp) * Mb * Mt + (Csch * Clift * Vp) * Mg +
        (Csch * (3 : ℝ) ^ β * Cen) * (t - s) ^ (-β) * (Mu + Mg)).toNNReal (1 / 2)
      (∇ u) (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ((s + t) / 2)) := by
  intro Vp β
  have hVp_nn : 0 ≤ Vp := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have ht_ltR7 : t < 7 * R / 8 := by linarith
  have ht_ltR : t < R := by linarith
  have hd_pos : 0 < t - s := sub_pos.2 hst
  let Ωt : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 t, isOpen_ball⟩
  have htR : (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 R :=
    ball_subset_ball ht_ltR.le
  have ha_cont : ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    continuousOn_of_continuousOn_matrixBilinearForm (ha_hol.continuousOn (by norm_num))
  have hgrad_cont : ContinuousOn (∇ u) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨wt, -, hwt_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ωt) (p := 2) isOpen_ball hu_cd
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) t)
    ball_subset_closedBall (closedBall_subset_ball ht_ltR)
  have hwt_norm : ‖W1p.gradient wt‖ ≤ Cen * (Mu + Mg) := by
    have hsq : ‖W1p.gradient wt‖ ^ 2 ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4), ‖∇ u x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient wt)]
      have h1 : ∫ x in Ωt, ‖W1p.gradient wt x‖ ^ 2 =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t, ‖∇ u x‖ ^ 2 :=
        integral_congr_ae (hwt_grad.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [h1]
      have hInt34 : IntegrableOn (fun x ↦ ‖∇ u x‖ ^ 2)
          (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4)) volume :=
        (((hgrad_cont.norm.pow 2).mono
          (closedBall_subset_ball (by linarith : 3 * R / 4 < R))).integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4))).mono_set
          ball_subset_closedBall
      exact setIntegral_mono_set hInt34 (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (ball_subset_ball ht))
    calc ‖W1p.gradient wt‖
        = √(‖W1p.gradient wt‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4),
            ‖∇ u x‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ ≤ Cen * (Mu + Mg) := hEn
  obtain ⟨Gt, hGt_hol, hwt_weak⟩ := lift_rhs_ball hMb hR hClift hMg ht_ltR7 hMt_nn
    (fun hF ↦ hlift hF) hu_cd ha_cont hb_meas hb_bdd hg_meas hg_bdd hweak wt hwt_grad hMt
  set S : Set (EuclideanSpace ℝ (Fin (m + 1))) := closedBall 0 ((s + t) / 2)
  set r_sch : ℝ := (t - s) / 3
  have hr_sch_pos : 0 < r_sch := by positivity
  have hthick_sub : thickening r_sch S ⊆ (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    intro y hy
    rw [mem_thickening_iff] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    rw [mem_closedBall_zero_iff] at hz
    change y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) t
    rw [mem_ball, dist_eq_norm]
    have htri : ‖y - 0‖ ≤ dist y z + ‖z‖ := by
      simpa [dist_eq_norm] using dist_triangle y z 0
    dsimp only [r_sch] at hyz
    linarith [htri, hz, hyz]
  have hMa_le :
      (Ka : ℝ) * r_sch ^ ((1 / 2 : ℝ≥0) : ℝ) ≤ (Ka : ℝ) * (R / 2) ^ (1 / 2 : ℝ) := by
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr_sch_pos.le (by dsimp only [r_sch]; linarith) (by norm_num))
      Ka.coe_nonneg
  have hsch_out := hsch (Omega := Ωt) (u := wt) (a := a) (G := Gt) (Ka' := Ka)
    (KG := (Clift * Vp * (Mg + Mb * Mt)).toNNReal) (S := S) (r := r_sch)
    (ha_ell.mono_set (closedBall_subset_ball (by linarith)))
    (ha_hol.mono (hthick_sub.trans htR))
    (hGt_hol.mono hthick_sub) hMa_le hwt_weak hr_sch_pos hthick_sub
  have hfin_t : volume (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) < ⊤ :=
    measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨by simpa using hfin_t⟩
  have hprec : EqOn
      (TauCeti.MeasureTheory.preciseRepresentative volume
        (W1p.gradient wt : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
      (∇ u) (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.gradient wt)).integrable one_le_two))
      hwt_grad (hgrad_cont.mono htR)
  have hgrad_hol0 : HolderOnWith
      (Csch * ((Clift * Vp * (Mg + Mb * Mt)).toNNReal +
        r_sch ^ (-(((m : ℝ) + 1) / 2 + ((1 / 2 : ℝ≥0) : ℝ))) *
          ‖W1p.gradient wt‖)).toNNReal
      (1 / 2) (∇ u) S := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hx' : x ∈ (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
      closedBall_subset_ball (by linarith) hx
    have hy' : y ∈ (Ωt : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
      closedBall_subset_ball (by linarith) hy
    rw [← hprec hx', ← hprec hy']
    exact hsch_out.dist_le hx hy
  refine holderOnWith_mono_const hgrad_hol0 (Real.toNNReal_le_toNNReal ?_)
  have hexp : -(((m : ℝ) + 1) / 2 + ((1 / 2 : ℝ≥0) : ℝ)) = -β := by
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]; dsimp only [β]; ring
  rw [hexp, Real.coe_toNNReal _ (by positivity)]
  have hrpow_eq : r_sch ^ (-β) = (3 : ℝ) ^ β * (t - s) ^ (-β) := by
    rw [show r_sch = (t - s) / 3 from rfl, Real.div_rpow hd_pos.le (by positivity),
      Real.rpow_neg hd_pos.le, Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
  rw [hrpow_eq]
  have hterm2 : (3 : ℝ) ^ β * (t - s) ^ (-β) * ‖W1p.gradient wt‖ ≤
      (3 : ℝ) ^ β * (t - s) ^ (-β) * (Cen * (Mu + Mg)) :=
    mul_le_mul_of_nonneg_left hwt_norm (by positivity)
  calc Csch * (Clift * Vp * (Mg + Mb * Mt) +
          (3 : ℝ) ^ β * (t - s) ^ (-β) * ‖W1p.gradient wt‖)
      ≤ Csch * (Clift * Vp * (Mg + Mb * Mt) +
          (3 : ℝ) ^ β * (t - s) ^ (-β) * (Cen * (Mu + Mg))) := by gcongr
    _ = (Csch * Clift * Vp) * Mb * Mt + (Csch * Clift * Vp) * Mg +
        (Csch * (3 : ℝ) ^ β * Cen) * (t - s) ^ (-β) * (Mu + Mg) := by ring

/-- One-step interpolation + absorption inequality for `M(s) = sup_{closedBall 0 s} ‖∇ u‖`. -/
private lemma c1Half_absorb_step {m : ℕ} {R β C₁ C₂ Mb Mu Mg s t Mt : ℝ}
    (hR : 0 < R) (hβ : 1 ≤ β) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hMb : 0 ≤ Mb)
    (hMu : 0 ≤ Mu) (hMg : 0 ≤ Mg) (hMt_nn : 0 ≤ Mt)
    (hs : 5 * R / 8 ≤ s) (hst : s < t) (ht : t ≤ 3 * R / 4)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hu_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |u x| ≤ Mu)
    (hhol : HolderOnWith
      (C₁ * Mb * Mt + C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)).toNNReal (1 / 2)
      (∇ u) (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ((s + t) / 2)))
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) s) :
    let δ : ℝ := 1 / (4 * (C₁ * Mb + 1) ^ 2)
    let Acoeff : ℝ := 16 * (R / 8) ^ (β - 1) + √(R / 32) * C₂
    let Bcoeff : ℝ := 4 / δ + √(R / 32) * C₁
    ‖∇ u x‖ ≤ (1 / 2) * Mt + (Acoeff * (Mu + Mg)) * (t - s) ^ (-β) +
      Bcoeff * (Mu + Mg) := by
  intro δ Acoeff Bcoeff
  have hd_pos : 0 < t - s := sub_pos.2 hst
  have hd_le : t - s ≤ R / 8 := by linarith
  have hδ_pos : 0 < δ := by positivity
  set H : ℝ := C₁ * Mb * Mt + C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)
  have hH_nn : 0 ≤ H := by positivity
  have hhol_fderiv : HolderOnWith H.toNNReal (1 / 2) (fderiv ℝ u)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ((s + t) / 2)) :=
    holderOnWith_gradient_iff_fderiv.1 hhol
  set ε : ℝ := min ((t - s) / 4) δ
  have hε_pos : 0 < ε := lt_min (by positivity) hδ_pos
  have hε_le_d : ε ≤ (t - s) / 4 := min_le_left _ _
  have hε_le_δ : ε ≤ δ := min_le_right _ _
  have hx_norm : ‖x‖ ≤ s := by simpa [mem_closedBall_zero_iff] using hx
  have hball_sub : ball x ε ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ((s + t) / 2) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (y - x) x
    linarith [htri, hy, hx_norm, hε_le_d]
  have hball_subR : ball x ε ⊆ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R :=
    hball_sub.trans (closedBall_subset_ball (by linarith))
  have hinterp := (hhol_fderiv.mono hball_sub).norm_le_of_hasFDerivWithinAt_ball
    (g := u) (M := Mu)
    (fun y hy ↦ ((hu_cd.differentiableOn one_ne_zero y (hball_subR hy)).differentiableAt
      (isOpen_ball.mem_nhds (hball_subR hy))).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hu_bdd y (hball_subR hy)) hε_pos
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, Real.coe_toNNReal H hH_nn] at hinterp
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf] at hinterp
  have hinv_ε : 1 / ε ≤ 4 / (t - s) + 1 / δ := by
    rcases le_total ((t - s) / 4) δ with hle | hle
    · rw [show ε = (t - s) / 4 from min_eq_left hle]
      have h1 : 1 / ((t - s) / 4) = 4 / (t - s) := by field_simp
      rw [h1]; linarith [show 0 < 1 / δ by positivity]
    · rw [show ε = δ from min_eq_right hle]
      linarith [show 0 < 4 / (t - s) by positivity]
  have hd_inv_le : 1 / (t - s) ≤ (R / 8) ^ (β - 1) * (t - s) ^ (-β) := by
    have h1 : (t - s) ^ (β - 1) * (t - s) ^ (-β) = 1 / (t - s) := by
      rw [← Real.rpow_add hd_pos]
      have : β - 1 + -β = (-1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one, one_div]
    rw [← h1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd_pos.le hd_le (by linarith)) (by positivity)
  have hterm1 : 4 * Mu / ε ≤
      16 * (R / 8) ^ (β - 1) * Mu * (t - s) ^ (-β) + (4 / δ) * Mu := by
    calc 4 * Mu / ε = 4 * Mu * (1 / ε) := by ring
      _ ≤ 4 * Mu * (4 / (t - s) + 1 / δ) := mul_le_mul_of_nonneg_left hinv_ε (by positivity)
      _ = 16 * Mu * (1 / (t - s)) + (4 / δ) * Mu := by ring
      _ ≤ 16 * Mu * ((R / 8) ^ (β - 1) * (t - s) ^ (-β)) + (4 / δ) * Mu := by gcongr
      _ = 16 * (R / 8) ^ (β - 1) * Mu * (t - s) ^ (-β) + (4 / δ) * Mu := by ring
  have hε_half_δ : ε ^ (1 / 2 : ℝ) ≤ 1 / (2 * (C₁ * Mb + 1)) := by
    have h1 : ε ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hε_pos.le hε_le_δ (by norm_num)
    have h2 : δ ^ (1 / 2 : ℝ) = 1 / (2 * (C₁ * Mb + 1)) := by
      rw [← Real.sqrt_eq_rpow]
      dsimp only [δ]
      rw [Real.sqrt_div (by positivity), Real.sqrt_one,
        show 4 * (C₁ * Mb + 1) ^ 2 = (2 * (C₁ * Mb + 1)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    exact h1.trans_eq h2
  have hε_half_R : ε ^ (1 / 2 : ℝ) ≤ √(R / 32) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hε_pos.le (by linarith) (by norm_num)
  have hMt_absorb : C₁ * Mb * Mt * ε ^ (1 / 2 : ℝ) ≤ (1 / 2) * Mt := by
    calc C₁ * Mb * Mt * ε ^ (1 / 2 : ℝ)
        ≤ C₁ * Mb * Mt * (1 / (2 * (C₁ * Mb + 1))) :=
          mul_le_mul_of_nonneg_left hε_half_δ (by positivity)
      _ = (C₁ * Mb / (2 * (C₁ * Mb + 1))) * Mt := by ring
      _ ≤ (1 / 2) * Mt := by
          refine mul_le_mul_of_nonneg_right ?_ hMt_nn
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hrest : (C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)) * ε ^ (1 / 2 : ℝ) ≤
      √(R / 32) * C₁ * Mg + √(R / 32) * C₂ * (Mu + Mg) * (t - s) ^ (-β) := by
    calc (C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)) * ε ^ (1 / 2 : ℝ)
        ≤ (C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)) * √(R / 32) :=
          mul_le_mul_of_nonneg_left hε_half_R (by positivity)
      _ = √(R / 32) * C₁ * Mg + √(R / 32) * C₂ * (Mu + Mg) * (t - s) ^ (-β) := by ring
  have hH_split : H * ε ^ (1 / 2 : ℝ) =
      C₁ * Mb * Mt * ε ^ (1 / 2 : ℝ) +
        (C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)) * ε ^ (1 / 2 : ℝ) := by
    dsimp only [H]; ring
  have hMu_le : Mu ≤ Mu + Mg := le_add_of_nonneg_right hMg
  have hMg_le : Mg ≤ Mu + Mg := le_add_of_nonneg_left hMu
  have hA1 : 16 * (R / 8) ^ (β - 1) * Mu * (t - s) ^ (-β) ≤
      16 * (R / 8) ^ (β - 1) * (Mu + Mg) * (t - s) ^ (-β) := by gcongr
  have hB1 : (4 / δ) * Mu ≤ (4 / δ) * (Mu + Mg) := by gcongr
  have hB2 : √(R / 32) * C₁ * Mg ≤ √(R / 32) * C₁ * (Mu + Mg) := by gcongr
  have hcombine :
      (16 * (R / 8) ^ (β - 1) * (Mu + Mg) * (t - s) ^ (-β) +
        √(R / 32) * C₂ * (Mu + Mg) * (t - s) ^ (-β)) +
      ((4 / δ) * (Mu + Mg) + √(R / 32) * C₁ * (Mu + Mg)) =
      Acoeff * (Mu + Mg) * (t - s) ^ (-β) + Bcoeff * (Mu + Mg) := by
    dsimp only [Acoeff, Bcoeff]; ring
  linarith [hinterp, hterm1, hH_split, hMt_absorb, hrest, hA1, hB1, hB2, hcombine]

/-- Absorption conclusion on `closedBall 0 (R / 2)` parameterized by abstract nonnegative constants
`(C₁, C₂, Cabs)`, keeping `volume` terms out of the absorption algebra. -/
private lemma c1Half_absorb_finish {m : ℕ} {R β C₁ C₂ Cabs Mb Mu Mg : ℝ}
    (hR : 0 < R) (hβ : 1 ≤ β) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hMb : 0 ≤ Mb) (hMu : 0 ≤ Mu) (hMg : 0 ≤ Mg)
    (habs : ∀ {f : ℝ → ℝ} {r₀ r₁ A B : ℝ}, r₀ < r₁ → 0 ≤ A → 0 ≤ B →
      BddAbove (f '' Icc r₀ r₁) →
      (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
        f s ≤ (1 / 2) * f t + A * (t - s) ^ (-β) + B) →
      f r₀ ≤ Cabs * (A * (r₁ - r₀) ^ (-β) + B))
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
    (hu_bdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |u x| ≤ Mu)
    (hmid : ∀ s t Mt : ℝ, R / 2 ≤ s → s < t → t ≤ 3 * R / 4 → 0 ≤ Mt →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) t, ‖∇ u x‖ ≤ Mt) →
      HolderOnWith
        (C₁ * Mb * Mt + C₁ * Mg + C₂ * (t - s) ^ (-β) * (Mu + Mg)).toNNReal (1 / 2)
        (∇ u) (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ((s + t) / 2))) :
    let δ : ℝ := 1 / (4 * (C₁ * Mb + 1) ^ 2)
    let Acoeff : ℝ := 16 * (R / 8) ^ (β - 1) + √(R / 32) * C₂
    let Bcoeff : ℝ := 4 / δ + √(R / 32) * C₁
    let Cgrad : ℝ := Cabs * (Acoeff * (R / 8) ^ (-β) + Bcoeff)
    let Chol : ℝ := C₁ * Mb * Cgrad + C₁ + C₂ * (R / 8) ^ (-β)
    let C : ℝ := max Cgrad Chol + 1
    (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2),
      ‖∇ u x‖ ≤ C * (Mu + Mg)) ∧
    HolderOnWith (C * (Mu + Mg)).toNNReal (1 / 2) (∇ u)
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2)) := by
  intro δ Acoeff Bcoeff Cgrad Chol C
  have hgrad_cont : ContinuousOn (∇ u) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  let M : ℝ → ℝ := fun r ↦
    sSup ((fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖∇ u x‖) '' closedBall 0 r)
  have hM_bdd : ∀ r, 0 ≤ r → r < R →
      BddAbove
        ((fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖∇ u x‖) '' closedBall 0 r) := by
    intro r _ hrR
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r).exists_bound_of_continuousOn
        (hgrad_cont.norm.mono (closedBall_subset_ball hrR))
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hB x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hM_ge : ∀ r, 0 ≤ r → r < R →
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r, ‖∇ u x‖ ≤ M r :=
    fun r hr hrR x hx ↦ le_csSup (hM_bdd r hr hrR) ⟨x, hx, rfl⟩
  have hM_nn : ∀ r, 0 ≤ r → r < R → 0 ≤ M r := fun r hr hrR ↦
    (norm_nonneg (∇ u 0)).trans (hM_ge r hr hrR 0 (mem_closedBall_self hr))
  have hM_bdd_Icc : BddAbove (M '' Icc (5 * R / 8) (3 * R / 4)) := by
    refine ⟨M (3 * R / 4), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_closedBall_self (by linarith [hr.1])⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hM_ge (3 * R / 4) (by positivity) (by linarith) x (closedBall_subset_closedBall hr.2 hx)
  have hM_step : ∀ s t, 5 * R / 8 ≤ s → s < t → t ≤ 3 * R / 4 →
      M s ≤ (1 / 2) * M t + (Acoeff * (Mu + Mg)) * (t - s) ^ (-β) + Bcoeff * (Mu + Mg) := by
    intro s t hs hst ht
    refine csSup_le (Set.Nonempty.image _ ⟨0, mem_closedBall_self (by linarith)⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact c1Half_absorb_step hR hβ hC₁ hC₂ hMb hMu hMg (hM_nn t (by linarith) (by linarith))
      hs hst ht hu_cd hu_bdd (hmid s t (M t) (by linarith) hst ht
        (hM_nn t (by linarith) (by linarith)) (hM_ge t (by linarith) (by linarith))) hx
  have hM58 : M (5 * R / 8) ≤ Cgrad * (Mu + Mg) := by
    have hAcoeff : 0 ≤ Acoeff := by positivity
    have hBcoeff : 0 ≤ Bcoeff := by positivity
    have h := habs (f := M) (r₀ := 5 * R / 8) (r₁ := 3 * R / 4)
      (A := Acoeff * (Mu + Mg)) (B := Bcoeff * (Mu + Mg))
      (by linarith) (by positivity) (by positivity) hM_bdd_Icc hM_step
    have hsubR : 3 * R / 4 - 5 * R / 8 = R / 8 := by ring
    rw [hsubR] at h
    exact h.trans_eq (by dsimp only [Cgrad]; ring)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx58 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 * R / 8) :=
      closedBall_subset_closedBall (by linarith) hx
    calc ‖∇ u x‖ ≤ M (5 * R / 8) := hM_ge (5 * R / 8) (by positivity) (by linarith) x hx58
      _ ≤ Cgrad * (Mu + Mg) := hM58
      _ ≤ C * (Mu + Mg) :=
          mul_le_mul_of_nonneg_right
            ((le_max_left Cgrad Chol).trans (by dsimp only [C]; linarith)) (by positivity)
  · have hhol_fin := (hmid (R / 2) (5 * R / 8) (M (5 * R / 8)) le_rfl (by linarith) (by linarith)
      (hM_nn (5 * R / 8) (by positivity) (by linarith))
      (hM_ge (5 * R / 8) (by positivity) (by linarith))).mono
      (closedBall_subset_closedBall (by linarith : R / 2 ≤ (R / 2 + 5 * R / 8) / 2))
    refine holderOnWith_mono_const hhol_fin (Real.toNNReal_le_toNNReal ?_)
    have hsubR : 5 * R / 8 - R / 2 = R / 8 := by ring
    rw [hsubR]
    have hMg_le : Mg ≤ Mu + Mg := le_add_of_nonneg_left hMu
    calc C₁ * Mb * M (5 * R / 8) + C₁ * Mg + C₂ * (R / 8) ^ (-β) * (Mu + Mg)
        ≤ C₁ * Mb * (Cgrad * (Mu + Mg)) + C₁ * (Mu + Mg) +
            C₂ * (R / 8) ^ (-β) * (Mu + Mg) := by gcongr
      _ = Chol * (Mu + Mg) := by dsimp only [Chol]; ring
      _ ≤ C * (Mu + Mg) :=
          mul_le_mul_of_nonneg_right
            ((le_max_right Cgrad Chol).trans (by dsimp only [C]; linarith)) (by positivity)

/-- **Local `C^{1,1/2}` Schauder estimate on `closedBall 0 (R / 2)`.**
For any `C¹` weak solution `u` of `-div(a ∇u) + ⟨b, ∇u⟩ = g` on `ball 0 R` with uniformly
elliptic `1/2`-Hölder matrix `a` and bounded measurable `b, g`, both `‖∇ u‖_{L^∞}` and
`[∇ u]_{1/2}` on `closedBall 0 (R / 2)` are bounded by `C * (Mu + Mg)`, where `C > 0`
depends only on `(m, lam, Lam, Ka, Mb, R)`. -/
theorem exists_c1Half_ball_zero (m : ℕ) {lam Lam : ℝ} {Ka : ℝ≥0} {Mb R : ℝ}
    (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
      {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
      {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu Mg : ℝ},
      0 ≤ Mu → 0 ≤ Mg →
      ContDiffOn ℝ 1 u (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |u x| ≤ Mu) →
      UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a lam Lam →
      HolderOnWith Ka (1 / 2) (fun x ↦ matrixBilinearForm (a x))
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) →
      AEStronglyMeasurable b
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, ‖b x‖ ≤ Mb) →
      AEStronglyMeasurable g
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, |g x| ≤ Mg) →
      (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          (matrixBilinearForm (a x)
              (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
            ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
            g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2),
        ‖∇ u x‖ ≤ C * (Mu + Mg)) ∧
      HolderOnWith (C * (Mu + Mg)).toNNReal (1 / 2) (∇ u)
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2)) := by
  have hR7_pos : 0 < 7 * R / 8 := by positivity
  obtain ⟨Cen, hCen, hcacc⟩ := exists_caccioppoli_ball_zero m hlam hR
  obtain ⟨Clift, hClift, hlift⟩ := exists_holderOnWith_divergenceLift_ball m hR7_pos
  obtain ⟨Csch, hCsch, hsch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
      (lam := lam) (Lam := Lam) (M := (Ka : ℝ) * (R / 2) ^ (1 / 2 : ℝ))
  obtain ⟨β, hβ_eq⟩ : ∃ β : ℝ, β = ((m : ℝ) + 2) / 2 := ⟨_, rfl⟩
  have hβ_ge1 : (1 : ℝ) ≤ β := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [hβ_eq]
  obtain ⟨Cabs, hCabs, habs⟩ :=
    TauCeti.exists_le_mul_mul_rpow_add_of_le_mul_add (θ := 1 / 2) (by norm_num) (by norm_num) β
  obtain ⟨Vp, hVp_eq⟩ : ∃ Vp : ℝ,
      Vp = (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 * R / 8))).toReal ^
        (1 / (2 * (m + 1) : ℝ)) := ⟨_, rfl⟩
  have hVp_nn : 0 ≤ Vp := hVp_eq ▸ Real.rpow_nonneg ENNReal.toReal_nonneg _
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = Csch * Clift * Vp := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := hC₁_eq ▸ by positivity
  obtain ⟨C₂, hC₂_eq⟩ : ∃ C₂ : ℝ, C₂ = Csch * (3 : ℝ) ^ β * Cen := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := hC₂_eq ▸ by positivity
  let δ : ℝ := 1 / (4 * (C₁ * Mb + 1) ^ 2)
  let Acoeff : ℝ := 16 * (R / 8) ^ (β - 1) + √(R / 32) * C₂
  let Bcoeff : ℝ := 4 / δ + √(R / 32) * C₁
  let Cgrad : ℝ := Cabs * (Acoeff * (R / 8) ^ (-β) + Bcoeff)
  let Chol : ℝ := C₁ * Mb * Cgrad + C₁ + C₂ * (R / 8) ^ (-β)
  let C : ℝ := max Cgrad Chol + 1
  have hC_pos : 0 < C := by
    have hCg : 0 ≤ Cgrad := by positivity
    have hCh : 0 ≤ Chol := by positivity
    dsimp only [C]; linarith [le_max_left Cgrad Chol]
  refine ⟨C, hC_pos, ?_⟩
  intro u a b g Mu Mg hMu hMg hu_cd hu_bdd ha_ell ha_hol hb_meas hb_bdd hg_meas hg_bdd hweak
  have ha_cont : ContinuousOn a (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    continuousOn_of_continuousOn_matrixBilinearForm (ha_hol.continuousOn (by norm_num))
  have hEn :
      √(∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 * R / 4), ‖∇ u x‖ ^ 2) ≤
        Cen * (Mu + Mg) :=
    hcacc hMu hMg hu_cd hu_bdd ha_ell ha_cont hb_meas hb_bdd hg_meas hg_bdd hweak
  exact c1Half_absorb_finish hR hβ_ge1 hC₁ hC₂ hMb hMu hMg
    (fun hr hA hB hbdd hstep ↦ habs hr hA hB hbdd hstep) hu_cd hu_bdd
    (fun s t Mt hs hst ht hMt_nn hMt ↦ by
      rw [hC₁_eq, hC₂_eq, hVp_eq, hβ_eq]
      exact holderOnWith_gradient_mid_ball hMb hR hClift hCsch hMg hs hst ht hMt_nn
        (fun hF ↦ hlift hF) (fun h1 h2 h3 h4 h5 h6 h7 ↦ hsch h1 h2 h3 h4 h5 h6 h7)
        hu_cd ha_ell ha_hol hb_meas hb_bdd hg_meas hg_bdd hweak hEn hMt)

end BallSchauderZero

section TranslationInvariant

/-- **Translation-invariant local `C^{1,1/2}` Schauder estimate on any ball `ball x₀ R`.**
Bounds `‖∇ u‖` and `[∇ u]_{1/2}` on `closedBall x₀ (R / 2)` by `C * (Mu + Mg)` with `C > 0`
depending only on `(m, lam, Lam, Ka, Mb, R)`, independent of `x₀`, `(a, b, g)`, and `u`. -/
theorem exists_c1Half_ball_of_weakDiv (m : ℕ) {lam Lam : ℝ} {Ka : ℝ≥0} {Mb R : ℝ}
    (hlam : 0 < lam) (hMb : 0 ≤ Mb) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin (m + 1)))
      {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
      {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
      {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {Mu Mg : ℝ},
      0 ≤ Mu → 0 ≤ Mg →
      ContDiffOn ℝ 1 u (ball x₀ R) →
      (∀ x ∈ ball x₀ R, |u x| ≤ Mu) →
      UniformlyEllipticOn (ball x₀ R) a lam Lam →
      HolderOnWith Ka (1 / 2) (fun x ↦ matrixBilinearForm (a x)) (ball x₀ R) →
      AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
      (∀ x ∈ ball x₀ R, ‖b x‖ ≤ Mb) →
      AEStronglyMeasurable g (volume.restrict (ball x₀ R)) →
      (∀ x ∈ ball x₀ R, |g x| ≤ Mg) →
      (∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
        ∫ x in ball x₀ R,
          (matrixBilinearForm (a x)
              (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
            ⟪b x, ∇ u x⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
          ∫ x in ball x₀ R, g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) →
      (∀ x ∈ closedBall x₀ (R / 2), ‖∇ u x‖ ≤ C * (Mu + Mg)) ∧
      HolderOnWith (C * (Mu + Mg)).toNNReal (1 / 2) (∇ u) (closedBall x₀ (R / 2)) := by
  obtain ⟨C, hC, hzero⟩ := exists_c1Half_ball_zero m hlam hMb hR
  refine ⟨C, hC, ?_⟩
  intro x₀ u a b g Mu Mg hMu hMg hu_cd hu_bdd ha_ell ha_hol hb_meas hb_bdd hg_meas hg_bdd hweak
  let u' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ u (y + x₀)
  let a' : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun y ↦ a (y + x₀)
  let b' : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun y ↦ b (y + x₀)
  let g' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ g (y + x₀)
  have hmaps : MapsTo (· + x₀) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) (ball x₀ R) :=
    fun y hy ↦ by simpa [mem_ball, dist_eq_norm] using hy
  have hpre : (· + x₀) ⁻¹' (ball x₀ R) = ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := by
    ext y; simp [mem_ball, dist_eq_norm]
  have hmp : MeasurePreserving (· + x₀)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R))
      (volume.restrict (ball x₀ R)) := by
    have hmp0 := (measurePreserving_add_right volume x₀).restrict_preimage
      (s := ball x₀ R) isOpen_ball.measurableSet
    rw [hpre] at hmp0
    exact hmp0
  have hu'_cd : ContDiffOn ℝ 1 u' (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) :=
    hu_cd.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hgrad_u' : ∀ y, ∇ u' y = ∇ u (y + x₀) := fun y ↦ by
    have hf : fderiv ℝ u' y = fderiv ℝ u (y + x₀) := fderiv_comp_add_right x₀
    simp only [gradient, hf]
  have ha'_hol : HolderOnWith Ka (1 / 2) (fun y ↦ matrixBilinearForm (a' y))
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) := by
    intro y hy z hz
    have := ha_hol (y + x₀) (hmaps hy) (z + x₀) (hmaps hz)
    simpa [a', edist_dist, dist_eq_norm] using this
  have hweak' :
      ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R, isOpen_ball⟩, ℝ),
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
        (matrixBilinearForm (a' y)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) (∇ u' y) +
          ⟪b' y, ∇ u' y⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          g' y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := fun φ ↦ by
    have hts_sub :
        tsupport (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x - x₀)) ⊆ ball x₀ R := by
      have hsupp : Function.support
            (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
              (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x - x₀)) =
          (Homeomorph.subRight x₀) ⁻¹'
            Function.support (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := rfl
      intro x hx
      rw [tsupport, hsupp, ← (Homeomorph.subRight x₀).preimage_closure] at hx
      have h0 : x - x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R := φ.tsupport_subset hx
      simpa [mem_ball, dist_eq_norm] using h0
    let ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ) :=
      ⟨fun x ↦ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x - x₀),
        φ.contDiff.comp (contDiff_id.sub contDiff_const),
        φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀), hts_sub⟩
    have hgrad_ψ : ∀ x,
        ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
          ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x - x₀) := fun x ↦ by
      have hf : fderiv ℝ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x - x₀) := by
        have hfun : (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
            fun z ↦ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (z + -x₀) := by
          ext z; simp [ψ, sub_eq_add_neg]
        rw [hfun, fderiv_comp_add_right (-x₀), ← sub_eq_add_neg]
      simp only [gradient, hf]
    have h1 := hweak ψ
    have hL : ∫ x in ball x₀ R,
          (matrixBilinearForm (a x)
              (∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ u x) +
            ⟪b x, ∇ u x⟫_ℝ * (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          (matrixBilinearForm (a' y)
              (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) (∇ u' y) +
            ⟪b' y, ∇ u' y⟫_ℝ * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) := by
      rw [← hmp.integral_comp (Homeomorph.addRight x₀).measurableEmbedding]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hψy : (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y + x₀) = φ y := by
        change (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y + x₀ - x₀) = φ y
        rw [add_sub_cancel_right]
      simp only [a', b', hgrad_u', hgrad_ψ, hψy, add_sub_cancel_right]
    have hR' : ∫ x in ball x₀ R, g x * (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R,
          g' y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
      rw [← hmp.integral_comp (Homeomorph.addRight x₀).measurableEmbedding]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hψy : (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y + x₀) = φ y := by
        change (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y + x₀ - x₀) = φ y
        rw [add_sub_cancel_right]
      simp only [g', hψy]
    rw [← hL, ← hR', h1]
  have ha'_ell :
      UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R) a' lam Lam := by
    obtain ⟨h1, h2, h3⟩ := uniformlyEllipticOn_iff.1 ha_ell
    exact uniformlyEllipticOn_iff.2 ⟨h1, h2, fun y hy ↦ h3 (hmaps hy)⟩
  have hout := hzero hMu hMg hu'_cd (fun y hy ↦ hu_bdd (y + x₀) (hmaps hy)) ha'_ell ha'_hol
    (hb_meas.comp_measurePreserving hmp) (fun y hy ↦ hb_bdd (y + x₀) (hmaps hy))
    (hg_meas.comp_measurePreserving hmp) (fun y hy ↦ hg_bdd (y + x₀) (hmaps hy)) hweak'
  refine ⟨?_, ?_⟩
  · intro x hx
    have h0 : x - x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2) := by
      simpa [mem_closedBall, dist_eq_norm] using hx
    have h := hout.1 (x - x₀) h0
    simpa [hgrad_u', sub_add_cancel] using h
  · intro x hx y hy
    have hx0 : x - x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2) := by
      simpa [mem_closedBall, dist_eq_norm] using hx
    have hy0 : y - x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (R / 2) := by
      simpa [mem_closedBall, dist_eq_norm] using hy
    have h := hout.2 (x - x₀) hx0 (y - x₀) hy0
    simpa [hgrad_u', sub_add_cancel, edist_dist, dist_eq_norm] using h

end TranslationInvariant

end TauCeti.PDE
