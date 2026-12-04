module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.DiskPolar
import PaperLib.Analysis.CoronaCauchyBeltrami.DiskWolff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Proof of the Carleson Corona Theorem on the Unit Disc and Upper Half-Plane

This module proves Carleson's corona theorem on the unit disc $\mathbb{D} = B(0, 1)$
(`Complex.carleson_corona_ball_zfc`) and on the upper half-plane $\mathbb{H}$
(`Complex.carleson_corona_upperHalfPlane_zfc`) under standard Lean axioms via T. Wolff's
$\bar\partial$-duality
method (`PaperLib.Analysis.CoronaCauchyBeltrami.DiskWolff`), Hahn–Banach extension on
$L^1(\partial\mathbb{D})$, Riesz representation in $L^2(\partial\mathbb{D})$, Poisson/Cauchy
reconstruction, and Montel's selection theorem (`TauCeti.montel`).
-/

open Set Metric Filter MeasureTheory Real
open Complex.DiskPolar Complex.DiskWolff
open scoped ENNReal NNReal Topology Real InnerProductSpace

namespace Complex

namespace DiskCoronaAux

/-! ### Section 1: Hahn–Banach extension, $L^2$ Riesz representation, and $L^\infty$ bound -/

private noncomputable def lp2ToLp1 : Lp ℂ 2 μC →L[ℂ] Lp ℂ 1 μC :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ((Lp.memLp v).mono_exponent one_le_two).toLp v
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).mono_exponent one_le_two),
          MemLp.coeFn_toLp ((Lp.memLp u).mono_exponent one_le_two),
          MemLp.coeFn_toLp ((Lp.memLp v).mono_exponent one_le_two),
          Lp.coeFn_add u v,
          Lp.coeFn_add (((Lp.memLp u).mono_exponent one_le_two).toLp u)
            (((Lp.memLp v).mono_exponent one_le_two).toLp v)] with θ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5 ⊢; rw [h1, h4, h5, h2, h3]
      map_smul' := fun c v ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • v)).mono_exponent one_le_two),
          MemLp.coeFn_toLp ((Lp.memLp v).mono_exponent one_le_two),
          Lp.coeFn_smul c v,
          Lp.coeFn_smul c (((Lp.memLp v).mono_exponent one_le_two).toLp v)] with θ h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply] at h3 h4 ⊢; rw [h1, h3, h4, h2] }
    1 fun v ↦ by
      change ‖((Lp.memLp v).mono_exponent one_le_two).toLp v‖ ≤ 1 * ‖v‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private lemma exists_Linfty_repr_of_L1_dual {Λ : StrongDual ℂ (Lp ℂ 1 μC)} {C : ℝ}
    (hC0 : 0 ≤ C) (hΛ : ‖Λ‖ ≤ C) :
    ∃ b : ℝ → ℂ, StronglyMeasurable b ∧ (∀ θ, ‖b θ‖ ≤ C) ∧
      ∀ g : ℝ → ℂ, ∀ hg : MemLp g 2 μC,
        ∫ θ, b θ * g θ ∂μC = Λ ((hg.mono_exponent one_le_two).toLp g) := by
  let u : Lp ℂ 2 μC := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μC)).symm (Λ.comp lp2ToLp1)
  have hu_eq : ∀ v : Lp ℂ 2 μC, ∫ θ, starRingEnd ℂ (u θ) * v θ ∂μC = Λ (lp2ToLp1 v) := fun v ↦ by
    have h1 := InnerProductSpace.toDual_symm_apply (x := v) (y := Λ.comp lp2ToLp1)
    rw [L2.inner_def] at h1
    simpa [RCLike.inner_apply, mul_comm] using h1
  let bm : ℝ → ℂ := (Lp.aestronglyMeasurable u).mk (fun θ ↦ u θ) |> fun um θ ↦ starRingEnd ℂ (um θ)
  have hbm_sm : StronglyMeasurable bm :=
    Complex.continuous_conj.comp_stronglyMeasurable
      (Lp.aestronglyMeasurable u).stronglyMeasurable_mk
  have hbm_ae : (fun θ ↦ starRingEnd ℂ (u θ)) =ᵐ[μC] bm := by
    filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk] with θ hθ; simp [bm, hθ]
  have hbm_int : ∀ g : ℝ → ℂ, ∀ hg : MemLp g 2 μC,
      ∫ θ, bm θ * g θ ∂μC = Λ ((hg.mono_exponent one_le_two).toLp g) := fun g hg ↦ by
    have h1 : (fun θ ↦ bm θ * g θ) =ᵐ[μC] fun θ ↦ starRingEnd ℂ (u θ) * (hg.toLp g) θ := by
      filter_upwards [hbm_ae, hg.coeFn_toLp] with θ h1 h2; rw [h1, h2]
    rw [integral_congr_ae h1, hu_eq (hg.toLp g)]
    congr 1
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (hg.toLp g)).mono_exponent one_le_two),
      hg.coeFn_toLp, (hg.mono_exponent one_le_two).coeFn_toLp] with θ h1 h2 h3
    simp only [lp2ToLp1, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
    rw [h1, h2, h3]
  have hbm_ae_le : ∀ᵐ θ ∂μC, ‖bm θ‖ ≤ C := by
    have hnull_eps : ∀ k : ℕ, μC {θ : ℝ | C + ((k : ℝ) + 1)⁻¹ ≤ ‖bm θ‖} = 0 := fun k ↦ by
      let εk : ℝ := ((k : ℝ) + 1)⁻¹
      have hεk : 0 < εk := by positivity
      let S : Set ℝ := {θ : ℝ | C + εk ≤ ‖bm θ‖}
      have hS_meas : MeasurableSet S := measurableSet_le measurable_const hbm_sm.norm.measurable
      let w : ℝ → ℂ := S.indicator (fun θ ↦ ((‖bm θ‖ : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (bm θ))
      have hw_norm : ∀ θ : ℝ, ‖w θ‖ = S.indicator (fun _ ↦ (1 : ℝ)) θ := fun θ ↦ by
        by_cases hθ : θ ∈ S
        · have hpos : 0 < ‖bm θ‖ := by have : C + εk ≤ ‖bm θ‖ := hθ; linarith
          simp only [w, Set.indicator_of_mem hθ, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, RCLike.norm_conj]
          exact inv_mul_cancel₀ hpos.ne'
        · simp [w, Set.indicator_of_notMem hθ]
      have hw_mem2 : MemLp w 2 μC := MemLp.of_bound
        ((((Complex.continuous_ofReal.measurable.comp hbm_sm.norm.measurable).inv.mul
          (Complex.continuous_conj.measurable.comp hbm_sm.measurable)).stronglyMeasurable).indicator
          hS_meas).aestronglyMeasurable 1 (.of_forall fun θ ↦ by
            rw [hw_norm θ]; by_cases hθ : θ ∈ S <;> simp [hθ])
      have hw_L1 : ‖(hw_mem2.mono_exponent one_le_two).toLp w‖ ≤ μC.real S := by
        rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm hw_mem2.aestronglyMeasurable]
        have h1 : ∫⁻ θ, ‖w θ‖ₑ ∂μC = μC S := by
          have : (fun θ ↦ ‖w θ‖ₑ) = S.indicator (1 : ℝ → ℝ≥0∞) := by
            funext θ; rw [← ofReal_norm, hw_norm θ]
            by_cases hθ : θ ∈ S <;> simp [hθ]
          rw [this, lintegral_indicator_one hS_meas]
        rw [h1]; rfl
      have hbd : ‖∫ θ, bm θ * w θ ∂μC‖ ≤ C * μC.real S := by
        rw [hbm_int w hw_mem2]
        calc ‖Λ ((hw_mem2.mono_exponent one_le_two).toLp w)‖
            ≤ ‖Λ‖ * ‖(hw_mem2.mono_exponent one_le_two).toLp w‖ := Λ.le_opNorm _
          _ ≤ C * μC.real S := mul_le_mul hΛ hw_L1 (norm_nonneg _) hC0
      have hprod : (∫ θ, bm θ * w θ ∂μC) = ((∫ θ in S, ‖bm θ‖ ∂μC : ℝ) : ℂ) := by
        rw [← integral_indicator hS_meas, ← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun θ ↦ ?_)
        by_cases hθ : θ ∈ S
        · have hpos : 0 < ‖bm θ‖ := by have : C + εk ≤ ‖bm θ‖ := hθ; linarith
          have hne : ((‖bm θ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
          simp only [w, Set.indicator_of_mem hθ]
          rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; field_simp [hne]
        · simp [w, Set.indicator_of_notMem hθ]
      have hbm_int1 : Integrable (fun θ ↦ ‖bm θ‖) μC :=
        (((Lp.memLp u).integrable one_le_two).congr (by
          filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk] with θ hθ; exact hθ)).norm.congr
          (.of_forall fun θ ↦ by simp [bm])
      have hlow : (C + εk) * μC.real S ≤ ∫ θ in S, ‖bm θ‖ ∂μC := by
        simpa [integral_const, smul_eq_mul, mul_comm] using
          integral_mono_ae (integrable_const _) hbm_int1.integrableOn
            ((ae_restrict_iff' hS_meas).mpr (.of_forall fun _ hθ ↦ hθ))
      rw [hprod, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbd
      exact (ENNReal.toReal_eq_zero_iff _).mp
        (by nlinarith [show 0 ≤ μC.real S by simp [Measure.real]] : μC.real S = 0)
        |>.resolve_right (measure_ne_top μC S)
    rw [ae_iff]
    refine measure_mono_null (fun θ hθ ↦ ?_) (measure_iUnion_null hnull_eps)
    simp only [Set.mem_ofPred_eq, not_le] at hθ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ); rw [one_div] at hk
    exact Set.mem_iUnion.mpr ⟨k, by change C + ((k : ℝ) + 1)⁻¹ ≤ ‖bm θ‖; linarith⟩
  let T : Set ℝ := {θ : ℝ | ‖bm θ‖ ≤ C}
  have hT_meas : MeasurableSet T := measurableSet_le hbm_sm.norm.measurable measurable_const
  let b : ℝ → ℂ := T.indicator bm
  refine ⟨b, hbm_sm.indicator hT_meas, fun θ ↦ ?_, fun g hg ↦ ?_⟩
  · by_cases hθ : θ ∈ T
    · rw [show b θ = bm θ from Set.indicator_of_mem hθ bm]; exact hθ
    · rw [show b θ = 0 from Set.indicator_of_notMem hθ bm, norm_zero]; exact hC0
  · rw [← hbm_int g hg]
    refine integral_congr_ae ?_
    filter_upwards [hbm_ae_le] with θ hθ
    have hmem : θ ∈ T := hθ
    rw [show b θ = bm θ from Set.indicator_of_mem hmem bm]

private lemma exists_skew_koszul_Linfty {n : ℕ} {R δ : ℝ} (hR : 1 < R) (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) (ball 0 R))
    (hfle : ∀ j, ∀ z ∈ ball (0 : ℂ) R, ‖f j z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    ∃ a : Fin n → Fin n → ℝ → ℂ,
      (∀ j k, StronglyMeasurable (a j k)) ∧
      (∀ j k θ, ‖a j k θ‖ ≤ wolffConst n δ) ∧
      (∀ j k θ, a k j θ = -a j k θ) ∧
      ∀ j k, ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 R) →
        ∫ θ, eCircle θ * a j k θ * F (eCircle θ) ∂μC =
          (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ) := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hCW0 : 0 ≤ wolffConst n δ := wolffConst_nonneg n hδ
  have hmem2 : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 R) →
      MemLp (fun θ ↦ F (eCircle θ)) 2 μC := fun F hF ↦ by
    have hc : Continuous (fun θ ↦ F (eCircle θ)) :=
      hF.continuousOn.comp_continuous continuous_eCircle fun θ ↦
        hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hF.continuousOn.mono hsub)
    exact MemLp.of_bound hc.aestronglyMeasurable M
      (.of_forall fun θ ↦ hM _ (by rw [mem_closedBall_zero_iff, eCircle_norm]))
  let V : Subspace ℂ (Lp ℂ 1 μC) :=
    { carrier := {φ | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 R) ∧
        ∀ᵐ θ ∂μC, φ θ = F (eCircle θ)}
      add_mem' := fun {φ₁ φ₂} ⟨F₁, hF₁, h1⟩ ⟨F₂, hF₂, h2⟩ ↦
        ⟨fun z ↦ F₁ z + F₂ z, hF₁.add hF₂, by
          filter_upwards [Lp.coeFn_add φ₁ φ₂, h1, h2] with θ hadd h1' h2'
          simp only [Pi.add_apply] at hadd; rw [hadd, h1', h2']⟩
      zero_mem' := ⟨fun _ ↦ 0, differentiableOn_const 0, by
        filter_upwards [Lp.coeFn_zero ℂ 1 μC] with θ h0; exact h0⟩
      smul_mem' := fun c {φ} ⟨F, hF, h1⟩ ↦
        ⟨fun z ↦ c * F z, (differentiableOn_const c).mul hF, by
          filter_upwards [Lp.coeFn_smul c φ, h1] with θ hsm h1'
          simp only [Pi.smul_apply, smul_eq_mul] at hsm; rw [hsm, h1']⟩ }
  have hex_b : ∀ j k : Fin n, ∃ b : ℝ → ℂ, StronglyMeasurable b ∧ (∀ θ, ‖b θ‖ ≤ wolffConst n δ) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 R) →
        ∫ θ, b θ * F (eCircle θ) ∂μC =
          (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
            ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ) := by
    intro j k
    let Ijk : (ℂ → ℂ) → ℂ := fun F ↦
      (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ)
    have hIjk_bd : ∀ F, DifferentiableOn ℂ F (ball 0 R) →
        ‖Ijk F‖ ≤ wolffConst n δ * ∫ θ, ‖F (eCircle θ)‖ ∂μC := fun F hF ↦
      wolff_L1_bound hR hδ hf hfle hlow j k hF
    have hIjk_add : ∀ F₁ F₂, DifferentiableOn ℂ F₁ (ball 0 R) → DifferentiableOn ℂ F₂ (ball 0 R) →
        Ijk (fun z ↦ F₁ z + F₂ z) = Ijk F₁ + Ijk F₂ := fun F₁ F₂ hF₁ hF₂ ↦ by
      have ⟨_, hGc1, _, _⟩ := koszul_c1_and_derivs hδ hf hlow
      have hGcont : ContinuousOn (koszulG f j k) (closedBall 0 1) :=
        (hGc1 j k).continuousOn.mono hsub
      have hint_r : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (ball 0 R) →
          IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * F (polarPt r θ)) volume 0 1 := fun {F} hF ↦ by
        have hHcont : ContinuousOn (fun z ↦ koszulG f j k z * F z) (closedBall 0 1) :=
          hGcont.mul (hF.continuousOn.mono hsub)
        exact (Complex.continuous_ofReal.continuousOn.mul
          (continuousOn_polar_circleMean hHcont)).intervalIntegrable_of_Icc zero_le_one
      have hinner : ∀ r ∈ Icc (0 : ℝ) 1,
          ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * (F₁ (polarPt r θ) + F₂ (polarPt r θ)) =
          (∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F₁ (polarPt r θ)) +
          (∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F₂ (polarPt r θ)) := by
        intro r hr
        have hpol_mem : ∀ θ : ℝ, polarPt r θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦ by
          rw [mem_closedBall_zero_iff, polarPt_norm hr.1]; exact hr.2
        have h1 : IntervalIntegrable (fun θ ↦ koszulG f j k (polarPt r θ) * F₁ (polarPt r θ))
            volume 0 (2 * π) :=
          ((hGcont.mul (hF₁.continuousOn.mono hsub)).comp_continuous (continuous_polarPt_theta r)
            hpol_mem).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun θ ↦ koszulG f j k (polarPt r θ) * F₂ (polarPt r θ))
            volume 0 (2 * π) :=
          ((hGcont.mul (hF₂.continuousOn.mono hsub)).comp_continuous (continuous_polarPt_theta r)
            hpol_mem).intervalIntegrable _ _
        simpa [mul_add] using intervalIntegral.integral_add h1 h2
      simp only [Ijk]
      rw [← mul_add, ← intervalIntegral.integral_add (hint_r hF₁) (hint_r hF₂)]
      congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      rw [hinner r hr, mul_add]
    have hIjk_smul : ∀ (c : ℂ) F, Ijk (fun z ↦ c * F z) = c * Ijk F := fun c F ↦ by
      simp only [Ijk]
      have h1 : ∀ r : ℝ,
          ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * (c * F (polarPt r θ)) =
          c * ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ) := fun r ↦ by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
      simp_rw [h1]
      have h2 : ∫ r in (0 : ℝ)..1, (r : ℂ) * (c * ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * F (polarPt r θ)) =
          c * ∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * F (polarPt r θ) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
      rw [h2]; ring
    have hIjk_wd : ∀ F₁ F₂, DifferentiableOn ℂ F₁ (ball 0 R) → DifferentiableOn ℂ F₂ (ball 0 R) →
        (∀ᵐ θ ∂μC, F₁ (eCircle θ) = F₂ (eCircle θ)) → Ijk F₁ = Ijk F₂ := fun F₁ F₂ hF₁ hF₂ hae ↦ by
      have hnegF₂ : DifferentiableOn ℂ (fun z ↦ (-1 : ℂ) * F₂ z) (ball 0 R) :=
        (differentiableOn_const (-1 : ℂ)).mul hF₂
      have hsubF : DifferentiableOn ℂ (fun z ↦ F₁ z + (-1 : ℂ) * F₂ z) (ball 0 R) :=
        hF₁.add hnegF₂
      have h0 := hIjk_bd _ hsubF
      have hint0 : ∫ θ, ‖F₁ (eCircle θ) + (-1 : ℂ) * F₂ (eCircle θ)‖ ∂μC = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with θ hθ; simp [hθ]
      rw [hint0, mul_zero, norm_le_zero_iff, hIjk_add F₁ (fun z ↦ (-1 : ℂ) * F₂ z) hF₁ hnegF₂,
        hIjk_smul] at h0
      linear_combination h0
    let L : StrongDual ℂ V :=
      LinearMap.mkContinuous
        { toFun := fun φ ↦ Ijk φ.2.choose
          map_add' := fun φ₁ φ₂ ↦ by
            have h1 := φ₁.2.choose_spec
            have h2 := φ₂.2.choose_spec
            have h12 := (φ₁ + φ₂).2.choose_spec
            rw [← hIjk_add _ _ h1.1 h2.1]
            refine hIjk_wd _ _ h12.1 (h1.1.add h2.1) ?_
            filter_upwards [Lp.coeFn_add (φ₁ : Lp ℂ 1 μC) (φ₂ : Lp ℂ 1 μC), h1.2, h2.2, h12.2] with
              θ hadd ha hb hab
            simp only [Submodule.coe_add, Pi.add_apply] at hadd hab ⊢
            rw [← hab, hadd, ha, hb]
          map_smul' := fun c φ ↦ by
            have h1 := φ.2.choose_spec
            have hc := (c • φ).2.choose_spec
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← hIjk_smul c φ.2.choose]
            have hcmul : DifferentiableOn ℂ (fun z ↦ c * φ.2.choose z) (ball 0 R) :=
              (differentiableOn_const c).mul h1.1
            refine hIjk_wd _ _ hc.1 hcmul ?_
            filter_upwards [Lp.coeFn_smul c (φ : Lp ℂ 1 μC), h1.2, hc.2] with θ hsm ha hca
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at hsm hca ⊢
            rw [← hca, hsm, ha] }
        (wolffConst n δ) fun φ ↦ by
          have h1 := φ.2.choose_spec
          refine (hIjk_bd _ h1.1).trans_eq ?_
          congr 1
          have hnorm : ‖(φ : Lp ℂ 1 μC)‖ = ∫ θ, ‖(φ : Lp ℂ 1 μC) θ‖ ∂μC := by
            rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
              ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          change ∫ θ, ‖φ.2.choose (eCircle θ)‖ ∂μC = ‖(φ : Lp ℂ 1 μC)‖
          rw [hnorm]
          refine integral_congr_ae ?_
          filter_upwards [h1.2] with θ hθ; rw [hθ]
    obtain ⟨Λ, hΛext, hΛnorm⟩ := exists_extension_norm_eq V L
    have hΛbd : ‖Λ‖ ≤ wolffConst n δ := by
      rw [hΛnorm]; exact LinearMap.mkContinuous_norm_le _ hCW0 _
    obtain ⟨b, hb_sm, hb_bd, hb_int⟩ := exists_Linfty_repr_of_L1_dual hCW0 hΛbd
    refine ⟨b, hb_sm, hb_bd, fun F hF ↦ ?_⟩
    have hmemF := hmem2 F hF
    let φ1 : Lp ℂ 1 μC := (hmemF.mono_exponent one_le_two).toLp (fun θ ↦ F (eCircle θ))
    have hφ1V : φ1 ∈ V := ⟨F, hF, (hmemF.mono_exponent one_le_two).coeFn_toLp⟩
    rw [hb_int (fun θ ↦ F (eCircle θ)) hmemF]
    change Λ (⟨φ1, hφ1V⟩ : V) = Ijk F
    rw [hΛext ⟨φ1, hφ1V⟩]
    have hc := hφ1V.choose_spec
    refine hIjk_wd _ _ hc.1 hF ?_
    filter_upwards [hc.2, (hmemF.mono_exponent one_le_two).coeFn_toLp] with θ h1 h2
    rw [← h1, h2]
  choose b hb_sm hb_bd hb_int using hex_b
  let a : Fin n → Fin n → ℝ → ℂ := fun j k θ ↦ (eCircle θ)⁻¹ * ((b j k θ - b k j θ) / 2)
  refine ⟨a, fun j k ↦ ?_, fun j k θ ↦ ?_, fun j k θ ↦ ?_, fun j k F hF ↦ ?_⟩
  · exact (continuous_eCircle.inv₀ fun θ ↦ Complex.exp_ne_zero _).stronglyMeasurable.mul
      (((hb_sm j k).sub (hb_sm k j)).div stronglyMeasurable_const)
  · simp only [a, norm_mul, norm_inv, eCircle_norm, inv_one, one_mul, norm_div, norm_ofNat]
    have h1 := norm_sub_le (b j k θ) (b k j θ)
    linarith [hb_bd j k θ, hb_bd k j θ]
  · simp only [a]; ring
  · have h1 : (fun θ ↦ eCircle θ * a j k θ * F (eCircle θ)) =
        fun θ ↦ (2 : ℂ)⁻¹ * (b j k θ * F (eCircle θ) - b k j θ * F (eCircle θ)) := by
      funext θ
      have hne : eCircle θ ≠ 0 := Complex.exp_ne_zero _
      simp only [a]; field_simp [hne]
    have hint1 : Integrable (fun θ ↦ b j k θ * F (eCircle θ)) μC :=
      ((hmem2 F hF).integrable one_le_two).bdd_mul (hb_sm j k).aestronglyMeasurable
        (.of_forall fun θ ↦ hb_bd j k θ)
    have hint2 : Integrable (fun θ ↦ b k j θ * F (eCircle θ)) μC :=
      ((hmem2 F hF).integrable one_le_two).bdd_mul (hb_sm k j).aestronglyMeasurable
        (.of_forall fun θ ↦ hb_bd k j θ)
    rw [h1, integral_const_mul, integral_sub hint1 hint2, hb_int j k F hF, hb_int k j F hF]
    have hsk : ∀ r θ, koszulG f k j (polarPt r θ) = -koszulG f j k (polarPt r θ) := fun r θ ↦
      koszulG_skew f j k _
    have hskew : (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π), koszulG f k j (polarPt r θ) * F (polarPt r θ) =
        -((π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ)) := by
      simp_rw [hsk, neg_mul, intervalIntegral.integral_neg, mul_neg,
        intervalIntegral.integral_neg, mul_neg]
    rw [hskew]; ring

/-! ### Section 2: Cauchy–Poisson reconstruction on the unit disc -/

private lemma integral_eCircle_pow (m : ℕ) (hm : 0 < m) :
    ∫ θ, (eCircle θ) ^ m ∂μC = 0 := by
  rw [integral_μC, Complex.real_smul, Complex.ofReal_inv]
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let P : ℝ → ℂ := fun θ ↦ (I * (m : ℂ))⁻¹ * (eCircle θ) ^ m
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt P ((eCircle θ) ^ m) θ := fun θ _ ↦ by
    have h1 := ((hasDerivAt_eCircle θ).pow m).const_mul (I * (m : ℂ))⁻¹
    refine h1.congr_deriv ?_
    have hpow : (eCircle θ) ^ (m - 1) * eCircle θ = (eCircle θ) ^ m := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ]
    have hI : I ≠ 0 := Complex.I_ne_zero
    calc (I * (m : ℂ))⁻¹ * ((m : ℂ) * eCircle θ ^ (m - 1) * (I * eCircle θ))
        = ((I * (m : ℂ))⁻¹ * (I * (m : ℂ))) * (eCircle θ ^ (m - 1) * eCircle θ) := by ring
      _ = (eCircle θ) ^ m := by rw [inv_mul_cancel₀ (mul_ne_zero hI hmne), one_mul, hpow]
  have hint : IntervalIntegrable (fun θ ↦ (eCircle θ) ^ m) volume 0 (2 * π) :=
    (continuous_eCircle.pow m).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [P, eCircle_two_pi]

private lemma integral_eCircle_inv_pow (m : ℕ) (hm : 0 < m) :
    ∫ θ, ((eCircle θ)⁻¹) ^ m ∂μC = 0 := by
  rw [integral_μC, Complex.real_smul, Complex.ofReal_inv]
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hinv_eq : ∀ θ : ℝ, ((eCircle θ)⁻¹) ^ m = Complex.exp (-(m : ℂ) * ((θ : ℂ) * I)) :=
    fun θ ↦ by rw [eCircle_def, ← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
  let P : ℝ → ℂ := fun θ ↦ (-(m : ℂ) * I)⁻¹ * Complex.exp (-(m : ℂ) * ((θ : ℂ) * I))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt P (((eCircle θ)⁻¹) ^ m) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(m : ℂ) * ((t : ℂ) * I)) (-(m : ℂ) * I) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
      simpa [mul_comm] using h1.const_mul (-(m : ℂ))
    have h1 := (hlin.cexp).const_mul (-(m : ℂ) * I)⁻¹
    refine h1.congr_deriv ?_
    rw [hinv_eq θ]
    have hne : -(m : ℂ) * I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hmne) Complex.I_ne_zero
    field_simp [hne]
  have hint : IntervalIntegrable (fun θ ↦ ((eCircle θ)⁻¹) ^ m) volume 0 (2 * π) :=
    ((continuous_eCircle.inv₀ fun θ ↦ Complex.exp_ne_zero _).pow m).intervalIntegrable 0 (2 * π)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pi : P (2 * π) = P 0 := by simp only [P, ← hinv_eq, eCircle_two_pi]
  rw [h2pi, sub_self, mul_zero]

private lemma integral_cauchy_kernel_one {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ, eCircle θ / (eCircle θ - w) ∂μC = 1 := by
  have hden_ne : ∀ θ : ℝ, 1 - w * (eCircle θ)⁻¹ ≠ 0 := fun θ h0 ↦ by
    have h1 : w * (eCircle θ)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
    have h2 := congrArg norm h1
    simp [norm_inv, eCircle_norm] at h2
    linarith
  have hkern_eq : ∀ θ : ℝ, eCircle θ / (eCircle θ - w) = (1 - w * (eCircle θ)⁻¹)⁻¹ := fun θ ↦ by
    have hne : eCircle θ ≠ 0 := Complex.exp_ne_zero _
    have hsub : eCircle θ - w ≠ 0 := fun h0 ↦ by
      have := congrArg norm (sub_eq_zero.mp h0); rw [eCircle_norm] at this; linarith
    field_simp [hne, hsub, hden_ne θ]
  let G : ℕ → ℝ → ℂ := fun N θ ↦ ∑ m ∈ Finset.range N, (w * (eCircle θ)⁻¹) ^ m
  have hG_int : ∀ N : ℕ, 0 < N → ∫ θ, G N θ ∂μC = 1 := fun N hN ↦ by
    have hint : ∀ m ∈ Finset.range N, Integrable (fun θ ↦ (w * (eCircle θ)⁻¹) ^ m) μC :=
      fun m _ ↦ by
        have hc : Continuous (fun θ ↦ (w * (eCircle θ)⁻¹) ^ m) :=
          (continuous_const.mul (continuous_eCircle.inv₀ fun θ ↦ Complex.exp_ne_zero _)).pow m
        exact integrable_of_continuous_μC hc
    rw [integral_finsetSum _ hint]
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    rw [Finset.sum_eq_single 0]
    · simp [integral_const, probReal_univ]
    · intro m _ hm0
      simp_rw [mul_pow]
      rw [integral_const_mul, integral_eCircle_inv_pow m (Nat.pos_of_ne_zero hm0), mul_zero]
    · intro habs; exact absurd h0 habs
  have hG_lim : Tendsto (fun N ↦ ∫ θ, G N θ ∂μC) atTop
      (𝓝 (∫ θ, (1 - w * (eCircle θ)⁻¹)⁻¹ ∂μC)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 / (1 - ‖w‖)) ?_
      (integrable_const _) ?_ ?_
    · intro N
      exact (continuous_finsetSum _ fun m _ ↦
        (continuous_const.mul (continuous_eCircle.inv₀ fun θ ↦ Complex.exp_ne_zero _)).pow
          m).aestronglyMeasurable
    · intro N
      refine .of_forall fun θ ↦ ?_
      have hq : ‖w * (eCircle θ)⁻¹‖ = ‖w‖ := by
        rw [norm_mul, norm_inv, eCircle_norm, inv_one, mul_one]
      have hne1 : w * (eCircle θ)⁻¹ ≠ 1 := fun h1 ↦ by
        have := congrArg norm h1; rw [hq, norm_one] at this; linarith
      rw [show G N θ = ((w * (eCircle θ)⁻¹) ^ N - 1) / (w * (eCircle θ)⁻¹ - 1) from
        geom_sum_eq hne1 N, norm_div]
      have hnum : ‖(w * (eCircle θ)⁻¹) ^ N - 1‖ ≤ 2 := by
        calc _ ≤ ‖(w * (eCircle θ)⁻¹) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖w‖ ^ N + 1 := by rw [norm_pow, hq, norm_one]
          _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg w) hw.le
          _ = 2 := by norm_num
      have hden : 1 - ‖w‖ ≤ ‖w * (eCircle θ)⁻¹ - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (w * (eCircle θ)⁻¹)
        rw [norm_one, hq, norm_sub_rev] at this; exact this
      exact div_le_div₀ (by positivity) hnum (by linarith) hden
    · refine .of_forall fun θ ↦ ?_
      have hq : ‖w * (eCircle θ)⁻¹‖ = ‖w‖ := by
        rw [norm_mul, norm_inv, eCircle_norm, inv_one, mul_one]
      have hne1 : w * (eCircle θ)⁻¹ ≠ 1 := fun h1 ↦ by
        have := congrArg norm h1; rw [hq, norm_one] at this; linarith
      have heq : (fun N ↦ G N θ) =
          fun N ↦ (1 - (w * (eCircle θ)⁻¹) ^ N) / (1 - w * (eCircle θ)⁻¹) :=
        funext fun N ↦ by
          rw [show G N θ = ((w * (eCircle θ)⁻¹) ^ N - 1) / (w * (eCircle θ)⁻¹ - 1) from
            geom_sum_eq hne1 N, ← neg_sub (1 : ℂ) (w * (eCircle θ)⁻¹), div_neg, neg_div', neg_sub]
      rw [heq]
      have hpow : Tendsto (fun N ↦ (w * (eCircle θ)⁻¹) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [hq]; exact hw)
      have hlim := ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow).div_const (1 - w * (eCircle θ)⁻¹)
      simpa [sub_zero, one_div] using hlim
  have hconst : Tendsto (fun N ↦ ∫ θ, G N θ ∂μC) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ (hG_int N hN).symm⟩)
  simp_rw [hkern_eq]
  exact tendsto_nhds_unique hG_lim hconst

private lemma integral_conj_cauchy_zero {h : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh_sm : StronglyMeasurable h) (hh_bd : ∀ θ, ‖h θ‖ ≤ M)
    (horth : ∀ m : ℕ, ∫ θ, eCircle θ * h θ * (eCircle θ) ^ m ∂μC = 0)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ θ, (starRingEnd ℂ w * eCircle θ / (1 - starRingEnd ℂ w * eCircle θ)) * h θ ∂μC = 0 := by
  have hden_ne : ∀ θ : ℝ, 1 - starRingEnd ℂ w * eCircle θ ≠ 0 := fun θ h0 ↦ by
    have h1 := congrArg norm (sub_eq_zero.mp h0).symm
    simp [eCircle_norm] at h1; linarith
  let G : ℕ → ℝ → ℂ := fun N θ ↦
    starRingEnd ℂ w * eCircle θ * h θ * ∑ m ∈ Finset.range N, (starRingEnd ℂ w * eCircle θ) ^ m
  have hG_int : ∀ N : ℕ, ∫ θ, G N θ ∂μC = 0 := fun N ↦ by
    have hsum_eq : ∀ θ, G N θ = ∑ m ∈ Finset.range N,
        (starRingEnd ℂ w) ^ (m + 1) * (eCircle θ * h θ * (eCircle θ) ^ m) := fun θ ↦ by
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_pow, pow_succ]; ring
    simp_rw [hsum_eq]
    have hint : ∀ m ∈ Finset.range N, Integrable
        (fun θ ↦ (starRingEnd ℂ w) ^ (m + 1) * (eCircle θ * h θ * (eCircle θ) ^ m)) μC :=
      fun m _ ↦ by
        refine Integrable.of_bound
          ((stronglyMeasurable_const.mul ((continuous_eCircle.stronglyMeasurable.mul hh_sm).mul
            (continuous_eCircle.pow m).stronglyMeasurable)).aestronglyMeasurable)
          (‖w‖ ^ (m + 1) * M) (.of_forall fun θ ↦ ?_)
        rw [norm_mul, norm_mul, norm_mul, norm_pow, RCLike.norm_conj, norm_pow, eCircle_norm,
          one_pow, one_mul, mul_one]
        exact mul_le_mul_of_nonneg_left (hh_bd θ) (by positivity)
    rw [integral_finsetSum _ hint]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_const_mul, horth m, mul_zero]
  have hG_lim : Tendsto (fun N ↦ ∫ θ, G N θ ∂μC) atTop
      (𝓝 (∫ θ, (starRingEnd ℂ w * eCircle θ / (1 - starRingEnd ℂ w * eCircle θ)) * h θ ∂μC)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M / (1 - ‖w‖)) ?_
      (integrable_const _) ?_ ?_
    · intro N
      have hc : Continuous (fun θ ↦ ∑ m ∈ Finset.range N, (starRingEnd ℂ w * eCircle θ) ^ m) :=
        continuous_finsetSum _ fun m _ ↦ (continuous_const.mul continuous_eCircle).pow m
      exact (((continuous_const.mul continuous_eCircle).stronglyMeasurable.mul hh_sm).mul
        hc.stronglyMeasurable).aestronglyMeasurable
    · intro N
      refine .of_forall fun θ ↦ ?_
      have hq : ‖starRingEnd ℂ w * eCircle θ‖ = ‖w‖ := by
        rw [norm_mul, RCLike.norm_conj, eCircle_norm, mul_one]
      have hne1 : starRingEnd ℂ w * eCircle θ ≠ 1 := fun h1 ↦ by
        have := congrArg norm h1; rw [hq, norm_one] at this; linarith
      have hgeom := geom_sum_eq hne1 N
      rw [show G N θ = (starRingEnd ℂ w * eCircle θ * h θ) *
          (((starRingEnd ℂ w * eCircle θ) ^ N - 1) / (starRingEnd ℂ w * eCircle θ - 1)) by
        simp only [G, hgeom], norm_mul, norm_mul, norm_mul, RCLike.norm_conj, eCircle_norm,
        mul_one, norm_div]
      have hnum : ‖(starRingEnd ℂ w * eCircle θ) ^ N - 1‖ ≤ 2 := by
        calc _ ≤ ‖(starRingEnd ℂ w * eCircle θ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖w‖ ^ N + 1 := by rw [norm_pow, hq, norm_one]
          _ ≤ 1 + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg w) hw.le
          _ = 2 := by norm_num
      have hden : 1 - ‖w‖ ≤ ‖starRingEnd ℂ w * eCircle θ - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * eCircle θ)
        rw [norm_one, hq, norm_sub_rev] at this; exact this
      calc ‖w‖ * ‖h θ‖ * (‖(starRingEnd ℂ w * eCircle θ) ^ N - 1‖ /
              ‖starRingEnd ℂ w * eCircle θ - 1‖)
          ≤ 1 * M * (2 / (1 - ‖w‖)) :=
            mul_le_mul (mul_le_mul hw.le (hh_bd θ) (norm_nonneg _) zero_le_one)
              (div_le_div₀ (by positivity) hnum (by linarith) hden) (by positivity) (by positivity)
        _ = 2 * M / (1 - ‖w‖) := by ring
    · refine .of_forall fun θ ↦ ?_
      have hq : ‖starRingEnd ℂ w * eCircle θ‖ = ‖w‖ := by
        rw [norm_mul, RCLike.norm_conj, eCircle_norm, mul_one]
      have hne1 : starRingEnd ℂ w * eCircle θ ≠ 1 := fun h1 ↦ by
        have := congrArg norm h1; rw [hq, norm_one] at this; linarith
      have heq : (fun N ↦ G N θ) = fun N ↦ (starRingEnd ℂ w * eCircle θ * h θ) *
          ((1 - (starRingEnd ℂ w * eCircle θ) ^ N) / (1 - starRingEnd ℂ w * eCircle θ)) :=
        funext fun N ↦ by
          simp only [G, geom_sum_eq hne1 N]
          rw [← neg_sub (1 : ℂ) (starRingEnd ℂ w * eCircle θ), div_neg, neg_div', neg_sub]
      rw [heq]
      have hpow : Tendsto (fun N ↦ (starRingEnd ℂ w * eCircle θ) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [hq]; exact hw)
      have hlim := (((tendsto_const_nhds (x := (1 : ℂ))).sub hpow).div_const
        (1 - starRingEnd ℂ w * eCircle θ)).const_mul (starRingEnd ℂ w * eCircle θ * h θ)
      convert hlim using 2; ring
  have hconst : Tendsto (fun N ↦ ∫ θ, G N θ ∂μC) atTop (𝓝 0) := by
    simp_rw [hG_int]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hG_lim hconst

private lemma poisson_kernel_eq {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    eCircle θ / (eCircle θ - w) +
      starRingEnd ℂ w * eCircle θ / (1 - starRingEnd ℂ w * eCircle θ) =
      (((1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 : ℝ) : ℂ) := by
  have hz1 : eCircle θ * starRingEnd ℂ (eCircle θ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, eCircle_norm]; simp
  have hz0 : eCircle θ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hz1; exact zero_ne_one hz1
  have h1 : eCircle θ - w ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0); rw [eCircle_norm] at this; linarith
  have h3 : starRingEnd ℂ (eCircle θ) - starRingEnd ℂ w ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr h1
  have hden : 1 - starRingEnd ℂ w * eCircle θ =
      eCircle θ * (starRingEnd ℂ (eCircle θ) - starRingEnd ℂ w) := by
    linear_combination -hz1
  have hnw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnd : ((‖eCircle θ - w‖ ^ 2 : ℝ) : ℂ) =
      (eCircle θ - w) * (starRingEnd ℂ (eCircle θ) - starRingEnd ℂ w) := by
    rw [← map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, hnw, hnd, hden]
  field_simp [h1, h3, hz0]
  linear_combination hz1

/-- Smooth-on-larger-disc corona solution with norm bound `1 / δ^2 + n * wolffConst n δ`
independent of $R > 1$. -/
private lemma smooth_disk_corona_solution {n : ℕ} {R δ : ℝ} (hR : 1 < R) (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) (ball 0 R))
    (hfle : ∀ j, ∀ z ∈ ball (0 : ℂ) R, ‖f j z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    ∃ g : Fin n → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) ∧
      (∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ 1 / δ ^ 2 + (n : ℝ) * wolffConst n δ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1 := by
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hCW0 : 0 ≤ wolffConst n δ := wolffConst_nonneg n hδ
  have ⟨hPsic1, _, hdbarPsi, _⟩ := koszul_c1_and_derivs hδ hf hlow
  obtain ⟨a, ha_sm, ha_bd, ha_skew, ha_int⟩ := exists_skew_koszul_Linfty hR hδ hf hfle hlow
  let M : ℝ := 1 / δ ^ 2 + (n : ℝ) * wolffConst n δ
  have hM0 : 0 ≤ M := by positivity
  let h : Fin n → ℝ → ℂ := fun j θ ↦
    koszulPsi f j (eCircle θ) + ∑ k : Fin n, a j k θ * f k (eCircle θ)
  have hh_sm : ∀ j, StronglyMeasurable (h j) := fun j ↦ by
    have h1 : Continuous (fun θ ↦ koszulPsi f j (eCircle θ)) :=
      (hPsic1 j).continuousOn.comp_continuous continuous_eCircle fun θ ↦
        hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
    have h2 : ∀ k, StronglyMeasurable (fun θ ↦ a j k θ * f k (eCircle θ)) := fun k ↦
      (ha_sm j k).mul ((hf k).continuousOn.comp_continuous continuous_eCircle fun θ ↦
        hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])).stronglyMeasurable
    exact h1.stronglyMeasurable.add (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦ h2 k)
  have hh_bd : ∀ j θ, ‖h j θ‖ ≤ M := fun j θ ↦ by
    have hθb : eCircle θ ∈ ball (0 : ℂ) R := hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
    have hSge : δ ^ 2 ≤ koszulS f (eCircle θ) := koszulS_ge hlow hδ hθb
    have hSpos : 0 < koszulS f (eCircle θ) := lt_of_lt_of_le (sq_pos_of_pos hδ) hSge
    have hpsi : ‖koszulPsi f j (eCircle θ)‖ ≤ 1 / δ ^ 2 := by
      rw [koszulPsi_def, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hSpos.le]
      exact div_le_div₀ zero_le_one (hfle j _ hθb) (sq_pos_of_pos hδ) hSge
    have hsum : ‖∑ k : Fin n, a j k θ * f k (eCircle θ)‖ ≤ (n : ℝ) * wolffConst n δ := by
      calc _ ≤ ∑ k : Fin n, ‖a j k θ * f k (eCircle θ)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin n, wolffConst n δ := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul (ha_bd j k θ) (hfle k _ hθb) (norm_nonneg _) hCW0).trans_eq
              (mul_one _)
        _ = (n : ℝ) * wolffConst n δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (norm_add_le _ _).trans (add_le_add hpsi hsum)
  have hh_bez : ∀ θ, ∑ j : Fin n, f j (eCircle θ) * h j θ = 1 := fun θ ↦ by
    have hθb : eCircle θ ∈ ball (0 : ℂ) R := hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
    simp only [h, mul_add, Finset.sum_add_distrib, koszulPsi_sum hlow hδ hθb, Finset.mul_sum]
    suffices h0 : ∑ j : Fin n, ∑ k : Fin n, f j (eCircle θ) * (a j k θ * f k (eCircle θ)) = 0 by
      rw [h0, add_zero]
    have hneg : ∑ j : Fin n, ∑ k : Fin n, f j (eCircle θ) * (a j k θ * f k (eCircle θ)) =
        -(∑ j : Fin n, ∑ k : Fin n, f j (eCircle θ) * (a j k θ * f k (eCircle θ))) := by
      calc ∑ j : Fin n, ∑ k : Fin n, f j (eCircle θ) * (a j k θ * f k (eCircle θ))
          = ∑ k : Fin n, ∑ j : Fin n, f j (eCircle θ) * (a j k θ * f k (eCircle θ)) :=
            Finset.sum_comm
        _ = ∑ k : Fin n, ∑ j : Fin n, -(f k (eCircle θ) * (a k j θ * f j (eCircle θ))) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [ha_skew j k θ]; ring
        _ = -(∑ k : Fin n, ∑ j : Fin n, f k (eCircle θ) * (a k j θ * f j (eCircle θ))) := by
            simp only [Finset.sum_neg_distrib]
    linear_combination hneg / 2
  have hh_orth : ∀ j, ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 R) →
      ∫ θ, eCircle θ * h j θ * F (eCircle θ) ∂μC = 0 := fun j F hF ↦ by
    have hFc1 : ContDiffOn ℝ 1 F (ball 0 R) :=
      (contDiffOn_real_of_hol isOpen_ball hF).of_le (by norm_num)
    have hbdry := disk_dbar_boundary hR ((hPsic1 j).mul hFc1)
    have hdzbar_eq : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
        dzbar (fun z ↦ koszulPsi f j z * F z) (polarPt r θ) =
          -∑ k : Fin n, koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ)) :=
      fun r hr θ ↦ by
        have hzb : polarPt r θ ∈ ball (0 : ℂ) R :=
          hsub (by rw [mem_closedBall_zero_iff, polarPt_norm hr.1]; exact hr.2)
        have h1 := ((hPsic1 j).differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds hzb)
        have h2 := hF.differentiableAt (isOpen_ball.mem_nhds hzb)
        rw [dzbar_mul h1 (h2.restrictScalars ℝ), dzbar_hol h2, mul_zero, add_zero,
          hdbarPsi j _ hzb, neg_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hPsi_term : ∫ θ, eCircle θ * koszulPsi f j (eCircle θ) * F (eCircle θ) ∂μC =
        -∑ k : Fin n, (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ)) := by
      rw [integral_μC, Complex.real_smul, Complex.ofReal_inv]
      have hmul_assoc : (fun θ ↦ eCircle θ * koszulPsi f j (eCircle θ) * F (eCircle θ)) =
          fun θ ↦ eCircle θ * (koszulPsi f j (eCircle θ) * F (eCircle θ)) := by funext θ; ring
      rw [hmul_assoc, hbdry]
      have ⟨_, hGc1, _, _⟩ := koszul_c1_and_derivs hδ hf hlow
      have hGcont : ∀ k, ContinuousOn (fun z ↦ koszulG f j k z * (f k z * F z)) (closedBall 0 1) :=
        fun k ↦ ((hGc1 j k).continuousOn.mono hsub).mul
          (((hf k).continuousOn.mono hsub).mul (hF.continuousOn.mono hsub))
      have hint_r : ∀ k : Fin n, IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ))) volume 0 1 :=
        fun k ↦ (Complex.continuous_ofReal.continuousOn.mul
          (continuousOn_polar_circleMean (hGcont k))).intervalIntegrable_of_Icc zero_le_one
      have hcongr : ∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            dzbar (fun z ↦ koszulPsi f j z * F z) (polarPt r θ) =
          -∑ k : Fin n, ∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ)) := by
        rw [← intervalIntegral.integral_finsetSum fun k _ ↦ hint_r k,
          ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le zero_le_one] at hr
        have hpol_mem : ∀ θ : ℝ, polarPt r θ ∈ closedBall (0 : ℂ) 1 := fun θ ↦ by
          rw [mem_closedBall_zero_iff, polarPt_norm hr.1]; exact hr.2
        have h1 : ∫ θ in (0 : ℝ)..(2 * π), dzbar (fun z ↦ koszulPsi f j z * F z) (polarPt r θ) =
            -∑ k : Fin n, ∫ θ in (0 : ℝ)..(2 * π),
              koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ)) := by
          simp_rw [hdzbar_eq r hr]
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum
            (f := fun k θ ↦ koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ)))
            fun k _ ↦ ((hGcont k).comp_continuous (continuous_polarPt_theta r)
              hpol_mem).intervalIntegrable _ _]
        rw [h1, mul_neg, Finset.mul_sum]
      rw [hcongr, mul_neg, Finset.mul_sum]
    have hsplit : (fun θ ↦ eCircle θ * h j θ * F (eCircle θ)) = fun θ ↦
        eCircle θ * koszulPsi f j (eCircle θ) * F (eCircle θ) +
        ∑ k : Fin n, eCircle θ * a j k θ * (f k (eCircle θ) * F (eCircle θ)) := by
      funext θ; simp only [h, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    obtain ⟨MF, hMF⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hF.continuousOn.mono hsub)
    have hint_psi : Integrable (fun θ ↦ eCircle θ * koszulPsi f j (eCircle θ) * F (eCircle θ))
        μC := by
      have hc : Continuous (fun θ ↦ eCircle θ * koszulPsi f j (eCircle θ) * F (eCircle θ)) :=
        (continuous_eCircle.mul ((hPsic1 j).continuousOn.comp_continuous continuous_eCircle
          fun θ ↦ hsub (by rw [mem_closedBall_zero_iff, eCircle_norm]))).mul
          (hF.continuousOn.comp_continuous continuous_eCircle
            fun θ ↦ hsub (by rw [mem_closedBall_zero_iff, eCircle_norm]))
      exact integrable_of_continuous_μC hc
    have hint_a : ∀ k : Fin n, Integrable
        (fun θ ↦ eCircle θ * a j k θ * (f k (eCircle θ) * F (eCircle θ))) μC := fun k ↦
      Integrable.of_bound
        ((continuous_eCircle.stronglyMeasurable.mul (ha_sm j k)).mul
          (((hf k).continuousOn.mul hF.continuousOn).comp_continuous continuous_eCircle
            fun θ ↦ hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
          ).stronglyMeasurable).aestronglyMeasurable
        (wolffConst n δ * |MF|) (.of_forall fun θ ↦ by
          have hθm : eCircle θ ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, eCircle_norm]
          rw [norm_mul, norm_mul, eCircle_norm, one_mul, norm_mul]
          calc ‖a j k θ‖ * (‖f k (eCircle θ)‖ * ‖F (eCircle θ)‖)
              ≤ wolffConst n δ * (1 * |MF|) :=
                mul_le_mul (ha_bd j k θ)
                  (mul_le_mul (hfle k _ (hsub hθm)) ((hMF _ hθm).trans (le_abs_self _))
                    (norm_nonneg _) zero_le_one)
                  (by positivity) hCW0
            _ = wolffConst n δ * |MF| := by ring)
    rw [hsplit, integral_add hint_psi (integrable_finsetSum _ fun k _ ↦ hint_a k),
      integral_finsetSum _ fun k _ ↦ hint_a k, hPsi_term]
    have hsum_eq : ∑ k : Fin n, ∫ θ, eCircle θ * a j k θ * (f k (eCircle θ) * F (eCircle θ)) ∂μC =
        ∑ k : Fin n, (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
          koszulG f j k (polarPt r θ) * (f k (polarPt r θ) * F (polarPt r θ)) :=
      Finset.sum_congr rfl fun k _ ↦ ha_int j k (fun z ↦ f k z * F z) ((hf k).mul hF)
    rw [hsum_eq, neg_add_cancel]
  let g : Fin n → ℂ → ℂ := fun j w ↦ ∫ θ, (eCircle θ / (eCircle θ - w)) * h j θ ∂μC
  refine ⟨g, fun j ↦ ?_, fun j w hw ↦ ?_, fun w hw ↦ ?_⟩
  · intro w₀ hw₀
    rw [mem_ball_zero_iff] at hw₀
    set r₀ : ℝ := (1 - ‖w₀‖) / 2
    have hr₀ : 0 < r₀ := by simp only [r₀]; linarith
    have hden_ge : ∀ w ∈ ball w₀ r₀, ∀ θ : ℝ, r₀ ≤ ‖eCircle θ - w‖ := fun w hw θ ↦ by
      have hw_norm : ‖w‖ < 1 - r₀ := by
        have hdist : dist w w₀ < r₀ := mem_ball.mp hw
        have h1 : ‖w‖ - ‖w₀‖ ≤ ‖w - w₀‖ := norm_sub_norm_le w w₀
        rw [dist_eq_norm] at hdist; simp only [r₀] at hdist ⊢; linarith
      have := norm_sub_norm_le (eCircle θ) w
      rw [eCircle_norm] at this; linarith
    have hne : ∀ w ∈ ball w₀ r₀, ∀ θ : ℝ, eCircle θ - w ≠ 0 := fun w hw θ h0 ↦ by
      have := hden_ge w hw θ; rw [h0, norm_zero] at this; linarith
    let K : ℂ → ℝ → ℂ := fun w θ ↦ (eCircle θ / (eCircle θ - w)) * h j θ
    let K' : ℂ → ℝ → ℂ := fun w θ ↦ (eCircle θ / (eCircle θ - w) ^ 2) * h j θ
    have hmeas : ∀ w ∈ ball w₀ r₀, AEStronglyMeasurable (K w) μC := fun w hw ↦
      (((continuous_eCircle.div (continuous_eCircle.sub continuous_const)
        (hne w hw)).stronglyMeasurable).mul (hh_sm j)).aestronglyMeasurable
    have hK_int : Integrable (K w₀) μC := Integrable.of_bound (hmeas w₀ (mem_ball_self hr₀))
      (M / r₀) (.of_forall fun θ ↦ by
        simp only [K, norm_mul, norm_div, eCircle_norm]
        exact (mul_le_mul (div_le_div₀ zero_le_one le_rfl hr₀ (hden_ge w₀ (mem_ball_self hr₀) θ))
          (hh_bd j θ) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hK'_meas : AEStronglyMeasurable (K' w₀) μC :=
      (((continuous_eCircle.div ((continuous_eCircle.sub continuous_const).pow 2)
        (fun θ ↦ pow_ne_zero 2 (hne w₀ (mem_ball_self hr₀) θ))).stronglyMeasurable).mul
        (hh_sm j)).aestronglyMeasurable
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr₀)
      (Eventually.mono (ball_mem_nhds w₀ hr₀) hmeas) hK_int hK'_meas
      (.of_forall fun θ w hw ↦ by
        simp only [K', norm_mul, norm_div, eCircle_norm, norm_pow]
        have h1 : 1 / ‖eCircle θ - w‖ ^ 2 ≤ 1 / r₀ ^ 2 :=
          div_le_div₀ zero_le_one le_rfl (sq_pos_of_pos hr₀) (by nlinarith [hden_ge w hw θ])
        exact (mul_le_mul h1 (hh_bd j θ) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      (integrable_const (M / r₀ ^ 2))
      (.of_forall fun θ w hw ↦ by
        have hsub_d : HasDerivAt (fun z ↦ eCircle θ - z) (-1) w :=
          ((hasDerivAt_const w (eCircle θ)).fun_sub (hasDerivAt_id w)).congr_deriv (by ring)
        have hinv_d : HasDerivAt (fun z ↦ (eCircle θ - z)⁻¹) ((eCircle θ - w) ^ 2)⁻¹ w :=
          (hsub_d.inv (hne w hw θ)).congr_deriv (by ring)
        have hmul := (hinv_d.const_mul (eCircle θ)).mul_const (h j θ)
        refine hmul.congr_deriv ?_
        simp only [K', div_eq_mul_inv])).2
    exact hderiv.differentiableAt.differentiableWithinAt
  · rw [mem_ball_zero_iff] at hw
    have horth_pow : ∀ m : ℕ, ∫ θ, eCircle θ * h j θ * (eCircle θ) ^ m ∂μC = 0 := fun m ↦
      hh_orth j (fun z ↦ z ^ m) (differentiableOn_id.pow m)
    have hconj0 := integral_conj_cauchy_zero hM0 (hh_sm j) (hh_bd j) horth_pow hw
    have hden1 : ∀ θ : ℝ, 1 - ‖w‖ ≤ ‖eCircle θ - w‖ := fun θ ↦ by
      have := norm_sub_norm_le (eCircle θ) w; rw [eCircle_norm] at this; linarith
    have hden2 : ∀ θ : ℝ, 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ w * eCircle θ‖ := fun θ ↦ by
      have := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w * eCircle θ)
      rw [norm_one, norm_mul, RCLike.norm_conj, eCircle_norm, mul_one] at this; exact this
    have hne1 : ∀ θ : ℝ, eCircle θ - w ≠ 0 := fun θ h0 ↦ by
      have := hden1 θ; rw [h0, norm_zero] at this; linarith
    have hne2 : ∀ θ : ℝ, 1 - starRingEnd ℂ w * eCircle θ ≠ 0 := fun θ h0 ↦ by
      have := hden2 θ; rw [h0, norm_zero] at this; linarith
    have hint1 : Integrable (fun θ ↦ (eCircle θ / (eCircle θ - w)) * h j θ) μC :=
      Integrable.of_bound
        ((continuous_eCircle.div (continuous_eCircle.sub continuous_const)
          hne1).stronglyMeasurable.mul
          (hh_sm j)).aestronglyMeasurable (M / (1 - ‖w‖)) (.of_forall fun θ ↦ by
            rw [norm_mul, norm_div, eCircle_norm]
            exact (mul_le_mul (div_le_div₀ zero_le_one le_rfl (by linarith) (hden1 θ))
              (hh_bd j θ) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hint2 : Integrable
        (fun θ ↦ (starRingEnd ℂ w * eCircle θ / (1 - starRingEnd ℂ w * eCircle θ)) * h j θ) μC :=
      Integrable.of_bound
        (((continuous_const.mul continuous_eCircle).div
          (continuous_const.sub (continuous_const.mul continuous_eCircle))
          hne2).stronglyMeasurable.mul
          (hh_sm j)).aestronglyMeasurable (M / (1 - ‖w‖)) (.of_forall fun θ ↦ by
            rw [norm_mul, norm_div, norm_mul, RCLike.norm_conj, eCircle_norm, mul_one]
            exact (mul_le_mul (div_le_div₀ zero_le_one hw.le (by linarith) (hden2 θ))
              (hh_bd j θ) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hP_pos : ∀ θ : ℝ, 0 ≤ (1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 := fun θ ↦
      div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    have hP_int1 : ∫ θ, (1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 ∂μC = 1 := by
      have horth1 : ∀ m : ℕ, ∫ θ, eCircle θ * (1 : ℂ) * (eCircle θ) ^ m ∂μC = 0 := fun m ↦ by
        have : (fun θ ↦ eCircle θ * (1 : ℂ) * (eCircle θ) ^ m) =
            fun θ ↦ (eCircle θ) ^ (m + 1) := by funext θ; rw [pow_succ]; ring
        rw [this]; exact integral_eCircle_pow (m + 1) (Nat.succ_pos m)
      have hcz1 := integral_conj_cauchy_zero zero_le_one stronglyMeasurable_const
        (fun _ ↦ by simp) horth1 hw
      have h1 : Integrable (fun θ ↦ eCircle θ / (eCircle θ - w)) μC := by
        have hc : Continuous (fun θ ↦ eCircle θ / (eCircle θ - w)) :=
          continuous_eCircle.div (continuous_eCircle.sub continuous_const) hne1
        exact integrable_of_continuous_μC hc
      have h2 : Integrable (fun θ ↦ starRingEnd ℂ w * eCircle θ /
          (1 - starRingEnd ℂ w * eCircle θ)) μC := by
        have hc : Continuous (fun θ ↦ starRingEnd ℂ w * eCircle θ /
            (1 - starRingEnd ℂ w * eCircle θ)) :=
          (continuous_const.mul continuous_eCircle).div
            (continuous_const.sub (continuous_const.mul continuous_eCircle)) hne2
        exact integrable_of_continuous_μC hc
      have hsum : ∫ θ, (((1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 : ℝ) : ℂ) ∂μC = 1 := by
        simp_rw [← poisson_kernel_eq hw]
        rw [integral_add h1 h2, integral_cauchy_kernel_one hw]
        simpa using hcz1
      rw [integral_complex_ofReal] at hsum
      exact_mod_cast hsum
    have hg_eq : g j w = ∫ θ, (((1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 : ℝ) : ℂ) * h j θ ∂μC := by
      have hadd := integral_add hint1 hint2
      rw [hconj0, add_zero] at hadd
      rw [show g j w = ∫ θ, (eCircle θ / (eCircle θ - w)) * h j θ ∂μC from rfl, ← hadd]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      dsimp only; rw [← add_mul, poisson_kernel_eq hw θ]
    have hP_int : Integrable (fun θ ↦ (1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2) μC := by
      have hc : Continuous (fun θ ↦ (1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2) :=
        continuous_const.div (((continuous_eCircle.sub continuous_const).norm).pow 2) fun θ h0 ↦ by
          have := hden1 θ; have h1 : ‖eCircle θ - w‖ = 0 := sq_eq_zero_iff.mp h0; linarith
      exact integrable_of_continuous_μC hc
    rw [hg_eq]
    calc ‖∫ θ, (((1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 : ℝ) : ℂ) * h j θ ∂μC‖
        ≤ ∫ θ, ‖(((1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2 : ℝ) : ℂ) * h j θ‖ ∂μC :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ θ, ((1 - ‖w‖ ^ 2) / ‖eCircle θ - w‖ ^ 2) * M ∂μC := by
          refine integral_mono (Integrable.of_bound
            ((Complex.continuous_ofReal.comp (continuous_const.div
              (((continuous_eCircle.sub continuous_const).norm).pow 2) fun θ h0 ↦ by
                have := hden1 θ; have h1 : ‖eCircle θ - w‖ = 0 := sq_eq_zero_iff.mp h0
                linarith)).stronglyMeasurable.mul
              (hh_sm j)).norm.aestronglyMeasurable
            ((1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 * M) (.of_forall fun θ ↦ by
              rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_pos θ)]
              exact mul_le_mul
                (div_le_div₀ (by nlinarith [norm_nonneg w]) le_rfl (by nlinarith)
                  (by nlinarith [hden1 θ]))
                (hh_bd j θ) (norm_nonneg _)
                (div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _))))
            (hP_int.mul_const M) fun θ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_pos θ)]
              exact mul_le_mul_of_nonneg_left (hh_bd j θ) (hP_pos θ)
      _ = M := by rw [integral_mul_const, hP_int1, one_mul]
  · rw [mem_ball_zero_iff] at hw
    have hwR : w ∈ ball (0 : ℂ) R := hsub (by rw [mem_closedBall_zero_iff]; exact hw.le)
    have hden1 : ∀ θ : ℝ, 1 - ‖w‖ ≤ ‖eCircle θ - w‖ := fun θ ↦ by
      have := norm_sub_norm_le (eCircle θ) w; rw [eCircle_norm] at this; linarith
    have hne1 : ∀ θ : ℝ, eCircle θ - w ≠ 0 := fun θ h0 ↦ by
      have := hden1 θ; rw [h0, norm_zero] at this; linarith
    have hint_k : ∀ j : Fin n, Integrable
        (fun θ ↦ (eCircle θ / (eCircle θ - w)) * (f j (eCircle θ) * h j θ)) μC := fun j ↦
      Integrable.of_bound
        ((continuous_eCircle.div (continuous_eCircle.sub continuous_const)
          hne1).stronglyMeasurable.mul
          (((hf j).continuousOn.comp_continuous continuous_eCircle fun θ ↦
            hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])).stronglyMeasurable.mul
            (hh_sm j))).aestronglyMeasurable
        (M / (1 - ‖w‖)) (.of_forall fun θ ↦ by
          have hθb : eCircle θ ∈ ball (0 : ℂ) R :=
            hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
          rw [norm_mul, norm_div, eCircle_norm, norm_mul]
          calc 1 / ‖eCircle θ - w‖ * (‖f j (eCircle θ)‖ * ‖h j θ‖)
              ≤ 1 / (1 - ‖w‖) * (1 * M) := mul_le_mul
                (div_le_div₀ zero_le_one le_rfl (by linarith) (hden1 θ))
                (mul_le_mul (hfle j _ hθb) (hh_bd j θ) (norm_nonneg _) zero_le_one)
                (by positivity) (by positivity)
            _ = M / (1 - ‖w‖) := by ring)
    have hint_fw : ∀ j : Fin n, Integrable
        (fun θ ↦ f j w * ((eCircle θ / (eCircle θ - w)) * h j θ)) μC := fun j ↦
      Integrable.of_bound
        ((stronglyMeasurable_const.mul
          (((continuous_eCircle.div (continuous_eCircle.sub continuous_const)
            hne1).stronglyMeasurable).mul (hh_sm j))).aestronglyMeasurable)
        (M / (1 - ‖w‖)) (.of_forall fun θ ↦ by
          rw [norm_mul, norm_mul, norm_div, eCircle_norm]
          calc ‖f j w‖ * (1 / ‖eCircle θ - w‖ * ‖h j θ‖)
              ≤ 1 * (1 / (1 - ‖w‖) * M) := mul_le_mul (hfle j w hwR)
                (mul_le_mul (div_le_div₀ zero_le_one le_rfl (by linarith) (hden1 θ))
                  (hh_bd j θ) (norm_nonneg _) (by positivity))
                (by positivity) zero_le_one
            _ = M / (1 - ‖w‖) := by ring)
    have hdiff_zero : 1 - ∑ j : Fin n, f j w * g j w = 0 := by
      have h1_eq : (1 : ℂ) = ∑ j : Fin n,
          ∫ θ, (eCircle θ / (eCircle θ - w)) * (f j (eCircle θ) * h j θ) ∂μC := by
        rw [← integral_finsetSum _ fun j _ ↦ hint_k j]
        have heq : (fun θ ↦ ∑ j : Fin n, (eCircle θ / (eCircle θ - w)) *
            (f j (eCircle θ) * h j θ)) = fun θ ↦ eCircle θ / (eCircle θ - w) := by
          funext θ; rw [← Finset.mul_sum, hh_bez θ, mul_one]
        rw [heq, integral_cauchy_kernel_one hw]
      have h2_eq : ∑ j : Fin n, f j w * g j w = ∑ j : Fin n,
          ∫ θ, f j w * ((eCircle θ / (eCircle θ - w)) * h j θ) ∂μC :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [g, integral_const_mul]
      rw [h1_eq, h2_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← integral_sub (hint_k j) (hint_fw j)]
      have hdslope_hol : DifferentiableOn ℂ (dslope (f j) w) (ball 0 R) :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds hwR)).mpr (hf j)
      have heq : (fun θ ↦ (eCircle θ / (eCircle θ - w)) * (f j (eCircle θ) * h j θ) -
          f j w * ((eCircle θ / (eCircle θ - w)) * h j θ)) =
          fun θ ↦ eCircle θ * h j θ * dslope (f j) w (eCircle θ) := by
        funext θ
        have hne : eCircle θ ≠ w := fun h0 ↦ by
          have := congrArg norm h0; rw [eCircle_norm] at this; linarith
        rw [dslope_of_ne _ hne, slope_def_field]
        ring
      rw [heq]
      exact hh_orth j (dslope (f j) w) hdslope_hol
    exact (sub_eq_zero.mp hdiff_zero).symm

end DiskCoronaAux

/-! ### Section 3: Main (under standard Lean axioms) corona theorems on the unit disc and upper
half-plane -/

public section

/-- Pure-proof under standard Lean axioms of Carleson's corona theorem on the unit disc $B(0, 1)$
via Wolff's
$\bar\partial$-duality method and Montel's selection theorem. -/
theorem carleson_corona_ball_zfc {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) δ f →
        HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f := by
  let C : ℝ := 1 / δ ^ 2 + (n : ℝ) * wolffConst n δ
  have hC0 : 0 ≤ C := by
    have := wolffConst_nonneg n hδ
    positivity
  refine ⟨C, hC0, fun f ⟨_, _, hf_bh, hf_le, hf_low⟩ ↦ ?_⟩
  let r : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by
    simp only [r]
    have h1 : ((m : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    linarith
  have hr_lt : ∀ m : ℕ, r m < 1 := fun m ↦ by
    simp only [r]; linarith [show (0 : ℝ) < ((m : ℝ) + 2)⁻¹ by positivity]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h1
  have hex_m : ∀ m : ℕ, ∃ gm : Fin n → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (gm j) (ball 0 1)) ∧
      (∀ j, ∀ z ∈ ball (0 : ℂ) 1, ‖gm j z‖ ≤ C) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j ((r m : ℂ) * z) * gm j z = 1 := fun m ↦ by
    have hR : 1 < (r m)⁻¹ := one_lt_inv₀ (hr_pos m) |>.mpr (hr_lt m)
    have hmap : ∀ z ∈ ball (0 : ℂ) (r m)⁻¹, (r m : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos m).le]
      calc r m * ‖z‖ < r m * (r m)⁻¹ := mul_lt_mul_of_pos_left hz (hr_pos m)
        _ = 1 := mul_inv_cancel₀ (hr_pos m).ne'
    exact DiskCoronaAux.smooth_disk_corona_solution hR hδ
      (fun j ↦ (hf_bh j).differentiableOn.comp
        ((differentiableOn_const (r m : ℂ)).mul differentiableOn_id) hmap)
      (fun j z hz ↦ hf_le j _ (hmap z hz))
      (fun z hz ↦ hf_low _ (hmap z hz))
  choose gm hgm_hol hgm_bd hgm_sum using hex_m
  let G : ℕ → ℂ → (Fin n → ℂ) := fun m z j ↦ gm m j z
  have hG_hol : ∀ m, DifferentiableOn ℂ (G m) (ball 0 1) := fun m ↦
    differentiableOn_pi.mpr fun j ↦ hgm_hol m j
  have hG_lb : TauCeti.IsLocallyBoundedOn G (ball 0 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := C) fun m z hz ↦
      (pi_norm_le_iff_of_nonneg hC0).mpr fun j ↦ hgm_bd m j z hz
  obtain ⟨φ, gLim, hφ, hgLim_hol, hgLim_conv⟩ := TauCeti.montel isOpen_ball hG_hol hG_lb
  let g : Fin n → ℂ → ℂ := fun j z ↦ gLim z j
  refine ⟨hC0, g, fun j ↦ ⟨(differentiableOn_pi.mp hgLim_hol) j, C, hC0, fun z hz ↦ ?_⟩,
    fun j z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hpt := (continuous_apply j).continuousAt.tendsto.comp
      (hgLim_conv.tendsto_at hz)
    exact le_of_tendsto hpt.norm (.of_forall fun m ↦ hgm_bd (φ m) j z hz)
  · have hpt := (continuous_apply j).continuousAt.tendsto.comp
      (hgLim_conv.tendsto_at hz)
    exact le_of_tendsto hpt.norm (.of_forall fun m ↦ hgm_bd (φ m) j z hz)
  · have hsum_lim : Tendsto (fun m ↦ ∑ j : Fin n, f j ((r (φ m) : ℂ) * z) * gm (φ m) j z)
        atTop (𝓝 (∑ j : Fin n, f j z * g j z)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hg_lim : Tendsto (fun m ↦ gm (φ m) j z) atTop (𝓝 (g j z)) :=
        (continuous_apply j).continuousAt.tendsto.comp (hgLim_conv.tendsto_at hz)
      have hrz_lim : Tendsto (fun m ↦ (r (φ m) : ℂ) * z) atTop (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
          (hr_lim.comp hφ.tendsto_atTop)).mul_const z
      have hf_cont : ContinuousAt (f j) z :=
        ((hf_bh j).differentiableOn.continuousOn).continuousAt (isOpen_ball.mem_nhds hz)
      exact (hf_cont.tendsto.comp hrz_lim).mul hg_lim
    have hconst : Tendsto (fun m ↦ ∑ j : Fin n, f j ((r (φ m) : ℂ) * z) * gm (φ m) j z)
        atTop (𝓝 1) := by
      simp_rw [fun m ↦ hgm_sum (φ m) z hz]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hsum_lim hconst

/-- Pure-proof under standard Lean axioms of Carleson's corona theorem on the upper half-plane
$\mathbb{H}$ via Cayley
pullback from `Complex.carleson_corona_ball_zfc`. -/
theorem carleson_corona_upperHalfPlane_zfc {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ F : Fin n → ℂ → ℂ, IsCoronaTupleOn UpperHalfPlane.upperHalfPlaneSet δ F →
        HasCoronaBezoutSolutionOn UpperHalfPlane.upperHalfPlaneSet C F := by
  obtain ⟨C, hC0, hdisk⟩ := carleson_corona_ball_zfc hn hδ
  refine ⟨C, hC0, fun F hF ↦ ?_⟩
  rw [hasCoronaBezoutSolutionOn_upperHalfPlaneSet_iff_ball]
  exact hdisk (fun j ↦ cayleyPullbackToDisk (F j))
    (isCoronaTupleOn_cayleyPullbackToDisk_iff.mpr hF)

end

end Complex
