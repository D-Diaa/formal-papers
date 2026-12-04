module

public import PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow
public import PaperLib.Geometry.GeometricFlow.AllardRegularity

import PaperLib.MeasureTheory.Geometric.VarifoldExcess
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Flat Hyperplane and Negative Witnesses for Integral Brakke Flows

Verified `0`-axiom positive and negative witnesses (under standard Lean axioms) for the integral
Brakke flow API in `PaperLib.Geometry.BrakkeFlow.IntegralBrakkeFlow`:
- Static flat hyperplane `coordPlaneSubmodule (n + 1) n` as an integral `n`-Brakke flow, a cyclic
  integral `n`-varifold, a cyclic integral `n`-Brakke flow, a unit-regular `n`-Brakke flow with
  empty singular set, and its own Brakke tangent flow, with Huisken Gaussian `n`-density `1` on the
  hyperplane and `0` off it.
- Multiplicity-`2` flat hyperplane with Huisken Gaussian `n`-density `2`.
- Negative witnesses: Dirac mass failing `IsIntegralBrakkeFlowOn`, `IsCyclicIntegralVarifoldOn`,
  and `IsUnitRegularBrakkeFlow`, and the zero flow failing `IsSmoothMultiplicityOneMCFNhd`.
-/

public section

open Filter MeasureTheory Set Metric Module Topology
open scoped ContDiff InnerProductSpace ENNReal NNReal Distributions

namespace MeasureTheory

open PaperLib.MeasureTheory

section Witnesses

private lemma hasDerivAt_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x, s)) (fderiv ℝ f (x, t) (0, (1 : ℝ))) t :=
  ((hf.differentiable one_ne_zero (x, t)).hasFDerivAt.comp t
    ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))).hasDerivAt

private lemma graphImmersion_slice_pos_measure {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ U)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousWithinAt v U y₀) {ε : ℝ} (hε : 0 < ε) :
    0 < μHE[n] (((fun y ↦ Q (TauCeti.graphImmersion v y)) '' U) ∩
      ball (Q (TauCeti.graphImmersion v y₀)) ε) := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ Q (TauCeti.graphImmersion v y)
  have hanti : AntilipschitzWith 1 φ := by
    refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, Q.norm_map,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    exact le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      simp [TauCeti.graphImmersion_castSucc])) (sq_nonneg _)
  have hφ_cont : ContinuousAt φ y₀ := by
    have hcomp : (fun z ↦ TauCeti.graphImmersion v z) =
        fun z ↦ WithLp.toLp 2 (Fin.snoc z.ofLp (v z)) :=
      funext fun z ↦ TauCeti.graphImmersion_def v z
    refine Q.continuous.continuousAt.comp ((PiLp.continuous_toLp 2
      (fun _ : Fin (n + 1) ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.mpr (Fin.lastCases ?_ fun i ↦ ?_)))
    · simpa [hcomp] using hv.continuousAt (hU.mem_nhds hy₀)
    · have hcont_i : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i :=
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
      simpa using hcont_i.continuousAt
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hφ_cont.preimage_mem_nhds (ball_mem_nhds (φ y₀) hε)) (hU.mem_nhds hy₀))
  have himg : φ '' ball y₀ δ ⊆ (φ '' U) ∩ ball (φ y₀) ε := by
    rintro z ⟨y, hy, rfl⟩; exact ⟨⟨y, (hδ_ball hy).2, rfl⟩, (hδ_ball hy).1⟩
  have hle := hanti.le_hausdorffMeasure_image (Nat.cast_nonneg n) (ball y₀ δ)
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  have hpos_e : (0 : ℝ≥0∞) < μHE[n] (ball y₀ δ) := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_ball_pos volume y₀ hδ
  have hne_c :
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin n))) μH[n] ≠ 0 :=
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero n
  have hpos_h : 0 < μH[n] (ball y₀ δ) := by
    by_contra h0
    have h0' : μH[n] (ball y₀ δ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul, h0', mul_zero] at hpos_e
    exact lt_irrefl 0 hpos_e
  refine lt_of_lt_of_le ?_ (measure_mono himg)
  rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
    smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hne_c) (lt_of_lt_of_le hpos_h hle).ne'

private noncomputable def flatPlaneIsometry (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  { toFun := fun y ↦ WithLp.toLp 2 (Fin.snoc y.ofLp (0 : ℝ))
    map_add' := fun x y ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    map_smul' := fun c x ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]; simp }

private lemma range_flatPlaneIsometry (n : ℕ) :
    range (flatPlaneIsometry n) =
      (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  ext z; rw [SetLike.mem_coe, mem_coordPlaneSubmodule_iff, mem_range]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨y, rfl⟩ i hi
    have hin : i = Fin.last n := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.isLt) hi)
    subst hin; simp [flatPlaneIsometry]
  · refine ⟨WithLp.toLp 2 (fun j : Fin n ↦ z j.castSucc), ?_⟩
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [flatPlaneIsometry] using (hz (Fin.last n) le_rfl).symm
    · simp [flatPlaneIsometry]

private lemma restrict_coordPlaneSubmodule_eq_map (n : ℕ) :
    (μHE[n].restrict (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      Measure.map (flatPlaneIsometry n) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [← range_flatPlaneIsometry n, ← (flatPlaneIsometry n).isometry.map_euclideanHausdorffMeasure,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

private lemma flatPlane_measure_ball_lt_top (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    (μHE[n].restrict (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (ball x r) < ⊤ := by
  rw [restrict_coordPlaneSubmodule_eq_map n,
    Measure.map_apply (flatPlaneIsometry n).continuous.measurable isOpen_ball.measurableSet]
  refine lt_of_le_of_lt
    (measure_mono (t := closedBall (0 : EuclideanSpace ℝ (Fin n)) (‖x‖ + r)) fun y hy ↦ ?_)
    measure_closedBall_lt_top
  rw [mem_preimage, mem_ball, dist_eq_norm] at hy
  rw [mem_closedBall_zero_iff, ← (flatPlaneIsometry n).norm_map]
  have htri : ‖flatPlaneIsometry n y‖ ≤ ‖flatPlaneIsometry n y - x‖ + ‖x‖ := by
    simpa using norm_add_le (flatPlaneIsometry n y - x) x
  linarith [hy.le]

/-- **Positive witness 1**: the static flat hyperplane flow is an integral `n`-Brakke flow. -/
theorem isIntegralBrakkeFlowOn_flatPlane (n : ℕ) (I : Set ℝ) :
    IsIntegralBrakkeFlowOn n I
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  let W := coordPlaneSubmodule (n + 1) n
  let μ₀ : Measure (EuclideanSpace ℝ (Fin (n + 1))) := μHE[n].restrict (W : Set _)
  have hμ₀ : μ₀ = Measure.map (flatPlaneIsometry n) volume := restrict_coordPlaneSubmodule_eq_map n
  have hloc : IsLocallyFiniteMeasure μ₀ :=
    ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, flatPlane_measure_ball_lt_top n x 1⟩⟩
  have hW : Module.finrank ℝ W = n := finrank_coordPlaneSubmodule (Nat.le_succ n)
  rw [isIntegralBrakkeFlowOn_iff]
  refine ⟨fun _ _ ↦ hloc, fun _ ↦ flatPlaneVarifold n W, fun _ _ ↦ 0, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun _ ↦ ⟨isIntegralVarifoldOn_flatPlaneVarifold W hW,
      (varifoldWeight_flatPlaneVarifold W hW).symm,
      hasOrthogonalMeanCurvatureOn_zero_iff.mpr (isStationaryVarifoldOn_flatPlaneVarifold W hW)⟩
  · intro t₁ t₂ _ K hK
    have hint_K : ∫⁻ _ in K, ENNReal.ofReal (1 + ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) ∂μ₀ =
        μ₀ K := by
      have hfn : (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ENNReal.ofReal (1 + ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2)) = fun _ ↦ 1 := by
        ext _; simp
      rw [hfn, setLIntegral_const, one_mul]
    change (∫⁻ _ in Icc t₁ t₂, ∫⁻ _ in K,
        ENNReal.ofReal (1 + ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) ∂μ₀) < ⊤
    simp_rw [hint_K]
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (hK.measure_lt_top (μ := μ₀)) measure_Icc_lt_top
  · intro t₁ t₂ ht₁₂ _ f hf hfc _
    obtain ⟨R, hR⟩ := ((flatPlaneIsometry n).isometry.antilipschitzWith.isBounded_preimage
      (hfc.isCompact.image continuous_fst).isBounded).subset_closedBall
        (0 : EuclideanSpace ℝ (Fin n))
    let B : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 R
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict B
    have hzero_out : ∀ y ∉ B, ∀ t : ℝ, f (flatPlaneIsometry n y, t) = 0 := fun y hyB t ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hyB (hR ⟨(flatPlaneIsometry n y, t), hmem, rfl⟩)
    have hderiv_out : ∀ y ∉ B, ∀ t : ℝ, deriv (fun s ↦ f (flatPlaneIsometry n y, s)) t = 0 :=
      fun y hyB t ↦ by rw [show (fun s : ℝ ↦ f (flatPlaneIsometry n y, s)) = 0 from
        funext (hzero_out y hyB)]; simp
    have hdt_eq (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
        deriv (fun s ↦ f (flatPlaneIsometry n y, s)) t =
          fderiv ℝ f (flatPlaneIsometry n y, t) (0, (1 : ℝ)) :=
      (hasDerivAt_snd hf (flatPlaneIsometry n y) t).deriv
    have hdt_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        deriv (fun s ↦ f (flatPlaneIsometry n p.2, s)) p.1 := by
      simp_rw [fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ hdt_eq p.2 p.1]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, (1 : ℝ))).continuous.comp
        ((hf.continuous_fderiv one_ne_zero).comp
          (((flatPlaneIsometry n).continuous.comp continuous_snd).prodMk continuous_fst))
    have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        deriv (fun s ↦ f (flatPlaneIsometry n p.2, s)) p.1)
        ((volume.restrict (Icc t₁ t₂)).prod ν) := by
      have hon : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          deriv (fun s ↦ f (flatPlaneIsometry n p.2, s)) p.1)
          (Icc t₁ t₂ ×ˢ B) volume :=
        hdt_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall 0 R))
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hon
    have hslice_eq (t : ℝ) :
        (∫ x, (-‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 * f (x, t) +
          fderiv ℝ (fun y ↦ f (y, t)) x 0 + deriv (fun s ↦ f (x, s)) t) ∂μ₀) =
          ∫ y, deriv (fun s ↦ f (flatPlaneIsometry n y, s)) t ∂ν := by
      have hsimp : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          -‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 * f (x, t) +
            fderiv ℝ (fun y ↦ f (y, t)) x 0 + deriv (fun s ↦ f (x, s)) t) =
          fun x ↦ deriv (fun s ↦ f (x, s)) t := by ext x; simp
      have hcont_t : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          deriv (fun s ↦ f (x, s)) t := by
        simp_rw [fun x ↦ (hasDerivAt_snd hf x t).deriv]
        exact (ContinuousLinearMap.apply ℝ ℝ (0, (1 : ℝ))).continuous.comp
          ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))
      rw [hsimp, hμ₀, integral_map (flatPlaneIsometry n).continuous.measurable.aemeasurable
        hcont_t.aestronglyMeasurable]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
        fun y hy ↦ hderiv_out y hy t).symm
    have hftc (y : EuclideanSpace ℝ (Fin n)) :
        (∫ t in Icc t₁ t₂, deriv (fun s ↦ f (flatPlaneIsometry n y, s)) t) =
          f (flatPlaneIsometry n y, t₂) - f (flatPlaneIsometry n y, t₁) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₁₂]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hasDerivAt_snd hf (flatPlaneIsometry n y) t).differentiableAt.hasDerivAt)
        ((hdt_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t₁ t₂)
    have hspatial (t : ℝ) : (∫ y, f (flatPlaneIsometry n y, t) ∂ν) = ∫ x, f (x, t) ∂μ₀ := by
      have hf_cont : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ f (x, t) :=
        hf.continuous.comp (continuous_id.prodMk continuous_const)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := B)
        fun y hy ↦ hzero_out y hy t, hμ₀,
        integral_map (flatPlaneIsometry n).continuous.measurable.aemeasurable
          hf_cont.aestronglyMeasurable]
    have hint_t (t : ℝ) : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        f (flatPlaneIsometry n y, t)) ν :=
      (hf.continuous.comp ((flatPlaneIsometry n).continuous.prodMk continuous_const)
        |>.continuousOn).integrableOn_compact (isCompact_closedBall 0 R)
    refine le_of_eq (Eq.symm ?_)
    calc (∫ t in Icc t₁ t₂, ∫ x, (-‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 * f (x, t) +
          fderiv ℝ (fun y ↦ f (y, t)) x 0 + deriv (fun s ↦ f (x, s)) t) ∂μ₀)
        = ∫ t in Icc t₁ t₂, ∫ y, deriv (fun s ↦ f (flatPlaneIsometry n y, s)) t ∂ν :=
          setIntegral_congr_ae measurableSet_Icc (Eventually.of_forall fun t _ ↦ hslice_eq t)
      _ = ∫ y, (∫ t in Icc t₁ t₂, deriv (fun s ↦ f (flatPlaneIsometry n y, s)) t) ∂ν :=
          integral_integral_swap hprod_int
      _ = ∫ y, (f (flatPlaneIsometry n y, t₂) - f (flatPlaneIsometry n y, t₁)) ∂ν :=
          integral_congr_ae (Eventually.of_forall hftc)
      _ = (∫ y, f (flatPlaneIsometry n y, t₂) ∂ν) - (∫ y, f (flatPlaneIsometry n y, t₁) ∂ν) :=
          integral_sub (hint_t t₂) (hint_t t₁)
      _ = (∫ x, f (x, t₂) ∂μ₀) - (∫ x, f (x, t₁) ∂μ₀) := by rw [hspatial t₂, hspatial t₁]

private lemma integral_flatPlane_extDeriv_eq_zero (m : ℕ)
    (η : 𝓓((⟨univ, isOpen_univ⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 2)))),
      EuclideanSpace ℝ (Fin (m + 2)) [⋀^Fin m]→L[ℝ] ℝ)) :
    (∫ x in (univ : Set (EuclideanSpace ℝ (Fin (m + 2)))) ∩
      (coordPlaneSubmodule (m + 2) (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 2)))),
      (1 : ℝ) * exteriorPower.formDualEquiv ℝ (EuclideanSpace ℝ (Fin (m + 2))) (m + 1)
        (exteriorPower.ιMulti ℝ (m + 1)
          (fun j : Fin (m + 1) ↦
            flatPlaneIsometry (m + 1) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)))
        (TestFunction.extDerivCLM η x) ∂μHE[m + 1]) = 0 := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  let v : Fin (m + 1) → E :=
    fun j ↦ flatPlaneIsometry (m + 1) (EuclideanSpace.basisFun (Fin (m + 1)) ℝ j)
  have hpt : (fun x : E ↦
      (1 : ℝ) * exteriorPower.formDualEquiv ℝ E (m + 1) (exteriorPower.ιMulti ℝ (m + 1) v)
        (TestFunction.extDerivCLM η x)) =
      fun x : E ↦ extDeriv (η : E → E [⋀^Fin m]→L[ℝ] ℝ) x v := by
    ext x; rw [one_mul, TestFunction.extDerivCLM_apply]
    exact exteriorPower.formDualEquiv_ιMulti_apply v (extDeriv (η : E → E [⋀^Fin m]→L[ℝ] ℝ) x)
  have hdiff_η (x : E) : DifferentiableAt ℝ (η : E → E [⋀^Fin m]→L[ℝ] ℝ) x :=
    (η.contDiff.differentiable (by simp)).differentiableAt
  have hci_cont (i : Fin (m + 1)) : ContDiff ℝ 1 (fun z : E ↦ η z (i.removeNth v)) :=
    ((ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff (n := 1)).comp
      (η.contDiff.of_le (by simp))
  have hcont_ext : Continuous fun x : E ↦ extDeriv (η : E → E [⋀^Fin m]→L[ℝ] ℝ) x v := by
    simp_rw [fun x ↦ extDeriv_apply (hdiff_η x) v]
    have hterm : ∀ i : Fin (m + 1), Continuous fun x : E ↦
        (-(1 : ℤ)) ^ i.val • fderiv ℝ (fun z ↦ η z (i.removeNth v)) x (v i) := fun i ↦
      ((hci_cont i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).const_smul
        ((-(1 : ℤ)) ^ i.val)
    have hsum_cont : ∀ s : Finset (Fin (m + 1)),
        Continuous fun x : E ↦
          ∑ i ∈ s, (-(1 : ℤ)) ^ i.val • fderiv ℝ (fun z ↦ η z (i.removeNth v)) x (v i) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]; exact (hterm a).add ih
    exact hsum_cont Finset.univ
  rw [hpt, univ_inter, restrict_coordPlaneSubmodule_eq_map (m + 1),
    integral_map (flatPlaneIsometry (m + 1)).continuous.measurable.aemeasurable
      hcont_ext.aestronglyMeasurable]
  simp_rw [fun y ↦ extDeriv_apply (hdiff_η (flatPlaneIsometry (m + 1) y)) v]
  obtain ⟨R, hR⟩ := ((flatPlaneIsometry (m + 1)).isometry.antilipschitzWith.isBounded_preimage
    η.hasCompactSupport.isCompact.isBounded).subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hint_sum : ∀ i ∈ Finset.univ, Integrable (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (-(1 : ℤ)) ^ i.val •
        fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) (v i)) volume := by
    intro i _
    have hcont_i : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (-(1 : ℤ)) ^ i.val •
          fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) (v i) :=
      (((hci_cont i).continuous_fderiv one_ne_zero).comp
        (flatPlaneIsometry (m + 1)).continuous |>.clm_apply continuous_const).const_smul
        ((-(1 : ℤ)) ^ i.val)
    have hsupp_i : HasCompactSupport fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        (-(1 : ℤ)) ^ i.val •
          fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) (v i) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦
        hR ?_
      by_contra hy_not
      have hzero_nhds :
          (fun z : E ↦ η z (i.removeNth v)) =ᶠ[𝓝 (flatPlaneIsometry (m + 1) y)] 0 := by
        filter_upwards [(isClosed_tsupport (η : E → E [⋀^Fin m]→L[ℝ] ℝ)).isOpen_compl.mem_nhds
          hy_not] with z hz
        have hηz : η z = 0 := image_eq_zero_of_notMem_tsupport hz
        change η z (i.removeNth v) = 0
        rw [hηz]
        rfl
      have hf0 : fderiv ℝ (fun z : E ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) = 0 := by
        rw [hzero_nhds.fderiv_eq]
        exact ContinuousLinearMap.ext fun _ ↦ by simp
      change (-(1 : ℤ)) ^ i.val •
        fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) (v i) ≠ 0 at hy
      rw [hf0, zero_apply, smul_zero] at hy
      exact hy rfl
    exact hcont_i.integrable_of_hasCompactSupport hsupp_i
  trans ∑ i : Fin (m + 1), ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
      (-(1 : ℤ)) ^ i.val •
        fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) (v i)
  · exact integral_finsetSum Finset.univ hint_sum
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun u ↦ η (flatPlaneIsometry (m + 1) u) (i.removeNth v)
  have hg_c1 : ContDiff ℝ 1 g := (hci_cont i).comp (flatPlaneIsometry (m + 1)).contDiff
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦
      hR ?_
    by_contra hy_not; exact hy (by simp [g, image_eq_zero_of_notMem_tsupport hy_not])
  have hg_int : Integrable (fderiv ℝ g) volume :=
    (hg_c1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hg_supp.fderiv (𝕜 := ℝ))
  have hchain (y : EuclideanSpace ℝ (Fin (m + 1))) :
      fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y) (v i) =
        fderiv ℝ g y (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) := by
    have h1 : HasFDerivAt (fun z : E ↦ η z (i.removeNth v))
        (fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y))
        (flatPlaneIsometry (m + 1) y) :=
      ((hci_cont i).differentiable one_ne_zero (flatPlaneIsometry (m + 1) y)).hasFDerivAt
    have h2 : HasFDerivAt (flatPlaneIsometry (m + 1))
        (flatPlaneIsometry (m + 1)).toContinuousLinearMap y :=
      (flatPlaneIsometry (m + 1)).toContinuousLinearMap.hasFDerivAt
    have h12 : fderiv ℝ ((fun z : E ↦ η z (i.removeNth v)) ∘ flatPlaneIsometry (m + 1)) y =
        (fderiv ℝ (fun z ↦ η z (i.removeNth v)) (flatPlaneIsometry (m + 1) y)).comp
          (flatPlaneIsometry (m + 1)).toContinuousLinearMap :=
      (h1.comp y h2).fderiv
    change _ = (fderiv ℝ ((fun z : E ↦ η z (i.removeNth v)) ∘ flatPlaneIsometry (m + 1)) y)
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)
    rw [h12]; rfl
  simp_rw [hchain, ← Int.cast_smul_eq_zsmul ℝ]
  rw [integral_smul,
    ← ContinuousLinearMap.integral_apply hg_int (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i),
    TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hg_c1 hg_supp,
    zero_apply, smul_zero]

/-- **Positive witness 2**: the flat `n`-plane varifold is a cyclic integral `n`-varifold. -/
theorem isCyclicIntegralVarifoldOn_flatPlane (n : ℕ) :
    IsCyclicIntegralVarifoldOn n univ
      (flatPlaneVarifold n
        (coordPlaneSubmodule (n + 1) n : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let W := coordPlaneSubmodule (n + 1) n
  have hW : Module.finrank ℝ W = n := finrank_coordPlaneSubmodule (Nat.le_succ n)
  have hWm : MeasurableSet (W : Set E) := W.isClosed_of_finiteDimensional.measurableSet
  have hWr : TauCeti.CountablyRectifiable n (W : Set E) := by
    rw [← range_flatPlaneIsometry n, ← image_univ]
    exact (TauCeti.CountablyRectifiable.isometry_image_iff
      (flatPlaneIsometry n).isometry).mpr (.euclidean univ)
  let θ_V : E → ℝ≥0 := (W : Set E).indicator 1
  have hθm : Measurable θ_V := measurable_const.indicator hWm
  have hθloc : LocallyIntegrableOn (fun x ↦ (θ_V x : ℝ)) univ μHE[n] := by
    rw [locallyIntegrableOn_univ]
    refine fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos,
      (NNReal.continuous_coe.measurable.comp hθm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∫⁻ y in ball x 1, ‖(θ_V y : ℝ)‖ₑ ∂μHE[n] ≤
        ∫⁻ y in ball x 1, (W : Set E).indicator 1 y ∂μHE[n] :=
      setLIntegral_mono' isOpen_ball.measurableSet fun y _ ↦ by
        by_cases hy : y ∈ (W : Set E) <;> simp [θ_V, hy]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_indicator_one hWm, Measure.restrict_apply hWm, inter_comm,
      ← Measure.restrict_apply isOpen_ball.measurableSet]
    exact flatPlane_measure_ball_lt_top n x 1
  have hae_one : (fun x ↦ (θ_V x : ℝ≥0∞)) =ᵐ[μHE[n].restrict (W : Set E)] 1 :=
    (ae_restrict_iff' hWm).mpr (Eventually.of_forall fun x hx ↦ by simp [θ_V, hx])
  have hdens : ((μHE[n].restrict (W : Set E)).withDensity fun x ↦ (θ_V x : ℝ≥0∞)) =
      μHE[n].restrict (W : Set E) := by rw [withDensity_congr_ae hae_one, withDensity_one]
  let Q : E → E →L[ℝ] E := fun _ ↦ W.starProjection
  let v : Fin n → E := fun j ↦ flatPlaneIsometry n (EuclideanSpace.basisFun (Fin n) ℝ j)
  have hv_ortho : Orthonormal ℝ v :=
    ⟨fun i ↦ by simp [v, (flatPlaneIsometry n).norm_map], fun {i j} hij ↦ by
      dsimp only [v]; rw [(flatPlaneIsometry n).inner_map_map]
      exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hij⟩
  let ξ : E → ⋀[ℝ]^n E := fun _ ↦ exteriorPower.ιMulti ℝ n v
  let θ_T : E → ℝ := fun _ ↦ 1
  have hTloc : LocallyIntegrableOn (fun x ↦ θ_T x • ξ x) univ (μHE[n].restrict (W : Set E)) :=
    locallyIntegrableOn_univ.mpr fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos,
      by simp only [θ_T, one_smul, ξ]
         exact integrableOn_const (C := exteriorPower.ιMulti ℝ n v)
           (flatPlane_measure_ball_lt_top n x 1).ne⟩
  rw [isCyclicIntegralVarifoldOn_iff]
  refine ⟨isOpen_univ, (W : Set E), θ_V, Q, subset_univ _, hWm, hWr, hθm, hθloc,
    fun x ↦ by by_cases hx : x ∈ (W : Set E) <;> simp [θ_V, hx],
    Eventually.of_forall fun x hx ↦ ⟨1, by simp [θ_V, hx]⟩, measurable_const,
    Eventually.of_forall fun x hx ↦ ⟨W, isApproximateTangentPlaneAt_submodule W hW hx, rfl⟩,
    by rw [flatPlaneVarifold_def, hdens], ξ, θ_T, measurable_const,
    ⟨aestronglyMeasurable_const, Eventually.of_forall fun x hx ↦
      ⟨W, v, isApproximateTangentPlaneAt_submodule W hW hx.2, hv_ortho,
        fun j ↦ (range_flatPlaneIsometry n).subset ⟨_, rfl⟩, rfl⟩⟩,
    measurable_const, hTloc,
    Eventually.of_forall fun x hx ↦ ⟨1, 1, by simp [θ_T], by simp [θ_V, hx], rfl⟩, ?_⟩
  cases n with
  | zero => trivial
  | succ m =>
    refine ⟨0, Distribution.isIntegerRectifiableCurrentOn_zero m ⟨univ, isOpen_univ⟩, ?_⟩
    ext η
    rw [ContinuousLinearMap.comp_apply, Distribution.rectifiableIntegrationCurrent_apply hTloc,
      smul_apply, zero_apply, smul_zero]
    exact integral_flatPlane_extDeriv_eq_zero m η

/-- **Positive witness 3**: the static flat hyperplane flow is a cyclic integral `n`-Brakke flow. -/
theorem isCyclicIntegralBrakkeFlow_flatPlane (n : ℕ) (I : Set ℝ) :
    IsCyclicIntegralBrakkeFlow n I
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  rw [isCyclicIntegralBrakkeFlow_iff]
  exact ⟨isIntegralBrakkeFlowOn_flatPlane n I, Eventually.of_forall fun _ ↦
    ⟨flatPlaneVarifold n (coordPlaneSubmodule (n + 1) n),
      isCyclicIntegralVarifoldOn_flatPlane n,
      (varifoldWeight_flatPlaneVarifold _ (finrank_coordPlaneSubmodule (Nat.le_succ n))).symm⟩⟩

private lemma brakkeGaussianDensityRatio_flatPlane_eq_exp (n : ℕ)
    (X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) {r : ℝ} (hr : 0 < r) :
    brakkeGaussianDensityRatio n
        (fun _ ↦ μHE[n].restrict
          (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        X₀ r =
      ENNReal.ofReal
        (Real.exp (-‖(coordPlaneSubmodule (n + 1) n).starProjection.orthCompl X₀.1‖ ^ 2 /
          (4 * r ^ 2))) := by
  let W := coordPlaneSubmodule (n + 1) n
  have hW : Module.finrank ℝ W = n := finrank_coordPlaneSubmodule (Nat.le_succ n)
  have hint : Integrable (gaussianVarifoldWeight X₀.1 (r ^ 2))
      (varifoldWeight n (flatPlaneVarifold n W)) := by
    by_contra hnot
    have h0 : gaussianAreaFunctional n X₀.1 (r ^ 2) (flatPlaneVarifold n W) = 0 := by
      rw [gaussianAreaFunctional_def, integral_undef hnot, mul_zero]
    rw [gaussianAreaFunctional_flatPlaneVarifold W hW X₀.1 (sq_pos_of_pos hr)] at h0
    exact (Real.exp_pos _).ne' h0
  rw [brakkeGaussianDensityRatio_apply, ← varifoldWeight_flatPlaneVarifold W hW,
    ← gaussianAreaENNReal_def,
    gaussianAreaENNReal_eq_ofReal_gaussianAreaFunctional (sq_pos_of_pos hr) hint,
    gaussianAreaFunctional_flatPlaneVarifold W hW X₀.1 (sq_pos_of_pos hr)]

/-- **Positive witness 4**: on the static flat hyperplane, the Huisken Gaussian `n`-density ratio
equals `1` at every point `X₀ ∈ W × ℝ` and every `r > 0`. -/
theorem brakkeGaussianDensityRatio_flatPlane_eq_one (n : ℕ)
    {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} (hx₀ : X₀.1 ∈ coordPlaneSubmodule (n + 1) n)
    {r : ℝ} (hr : 0 < r) :
    brakkeGaussianDensityRatio n
        (fun _ ↦ μHE[n].restrict
          (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        X₀ r = 1 := by
  rw [brakkeGaussianDensityRatio_flatPlane_eq_exp n X₀ hr]
  have horth : (coordPlaneSubmodule (n + 1) n).starProjection.orthCompl X₀.1 = 0 := by
    rw [ContinuousLinearMap.orthCompl_apply, Submodule.starProjection_eq_self_iff.mpr hx₀, sub_self]
  rw [horth]; simp

/-- **Positive witness 5**: on the static flat hyperplane, the Huisken Gaussian `n`-density
equals `1` at every point `X₀ ∈ W × ℝ`. -/
theorem brakkeGaussianDensity_flatPlane_eq_one (n : ℕ)
    {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} (hx₀ : X₀.1 ∈ coordPlaneSubmodule (n + 1) n) :
    brakkeGaussianDensity n
        (fun _ ↦ μHE[n].restrict
          (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        X₀ = 1 :=
  brakkeGaussianDensity_eq_of_const one_pos
    fun _ hr ↦ brakkeGaussianDensityRatio_flatPlane_eq_one n hx₀ hr.1

/-- Off the flat hyperplane `coordPlaneSubmodule (n + 1) n`, the Huisken Gaussian `n`-density
vanishes. -/
theorem brakkeGaussianDensity_flatPlane_eq_zero_of_notMem (n : ℕ)
    {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} (hx₀ : X₀.1 ∉ coordPlaneSubmodule (n + 1) n) :
    brakkeGaussianDensity n
        (fun _ ↦ μHE[n].restrict
          (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        X₀ = 0 := by
  let W := coordPlaneSubmodule (n + 1) n
  let d : ℝ := ‖W.starProjection.orthCompl X₀.1‖
  have hd_pos : 0 < d := by
    rw [norm_pos_iff, ContinuousLinearMap.orthCompl_apply, sub_ne_zero]
    intro heq; exact hx₀ (Submodule.starProjection_eq_self_iff.mp heq.symm)
  have htend_atBot : Tendsto (fun r : ℝ ↦ -d ^ 2 / (4 * r ^ 2)) (𝓝[>] 0) atBot := by
    have hsq_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < 4 * r ^ 2 :=
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r (hr : 0 < r) ↦ by positivity)
    have h0 : ContinuousAt (fun r : ℝ ↦ 4 * r ^ 2) 0 := by fun_prop
    have h0' : Tendsto (fun r : ℝ ↦ 4 * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hsq_tend : Tendsto (fun r : ℝ ↦ 4 * r ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h0', hsq_pos⟩
    have hmul : Tendsto (fun r : ℝ ↦ -(d ^ 2 * (4 * r ^ 2)⁻¹)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (sq_pos_of_pos hd_pos) (tendsto_inv_nhdsGT_zero.comp hsq_tend))
    refine hmul.congr (fun r ↦ by ring)
  have htend_exp : Tendsto (fun r : ℝ ↦ Real.exp (-d ^ 2 / (4 * r ^ 2))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp htend_atBot
  have htend_enn :
      Tendsto (fun r : ℝ ↦ brakkeGaussianDensityRatio n
        (fun _ ↦ μHE[n].restrict (W : Set (EuclideanSpace ℝ (Fin (n + 1))))) X₀ r)
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) := by
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_exp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (brakkeGaussianDensityRatio_flatPlane_eq_exp n X₀ hr).symm
  rw [ENNReal.ofReal_zero] at htend_enn; rw [brakkeGaussianDensity_def, htend_enn.liminf_eq]

/-- **Positive witness 6**: every interior point `(x₀, t₀)` on the flat hyperplane has a smooth
multiplicity-one MCF neighborhood. -/
theorem isSmoothMultiplicityOneMCFNhd_flatPlane (n : ℕ) {I : Set ℝ}
    {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ}
    (hx₀ : X₀.1 ∈ coordPlaneSubmodule (n + 1) n) (ht₀ : X₀.2 ∈ interior I) :
    IsSmoothMultiplicityOneMCFNhd I
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      X₀ := by
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₀)
  let r : ℝ := √(ε / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (half_pos hε)
  have hr2 : r ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  have hrI : Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2) ⊆ I := by
    intro t ht; refine hεI (mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hr2]
  have hrange :
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          (TauCeti.graphImmersion (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) y)) '' univ =
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← range_flatPlaneIsometry n]; ext z; simp [flatPlaneIsometry, TauCeti.graphImmersion_def]
  rw [isSmoothMultiplicityOneMCFNhd_iff]
  refine ⟨r, univ, LinearIsometryEquiv.refl ℝ _, fun _ ↦ 0, hr, hrI, isOpen_univ,
    contDiff_const.contDiffOn, hrange ▸ hx₀, fun t _ y _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [(TauCeti.isAffineGraphFun_const 0).graphMeanCurvature_eq_zero y, mul_zero]; simp
  · rw [hrange, Measure.restrict_restrict isOpen_ball.measurableSet, inter_comm]

/-- **Positive witness 7**: the static flat hyperplane flow is a unit-regular `n`-Brakke flow. -/
theorem isUnitRegularBrakkeFlow_flatPlane (n : ℕ) (I : Set ℝ) :
    IsUnitRegularBrakkeFlow I
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  rw [isUnitRegularBrakkeFlow_iff]
  refine ⟨isIntegralBrakkeFlowOn_flatPlane n I, fun X hX_int hdens ↦ ?_⟩
  by_cases hx : X.1 ∈ coordPlaneSubmodule (n + 1) n
  · exact mem_brakkeFlowRegularSet_iff.mpr (isSmoothMultiplicityOneMCFNhd_flatPlane n hx hX_int)
  · rw [brakkeGaussianDensity_flatPlane_eq_zero_of_notMem n hx] at hdens
    exact absurd hdens zero_ne_one

/-- **Positive witness 8**: the static flat hyperplane flow has empty singular set on `[T₀, ∞)`. -/
theorem brakkeFlowSingularSet_flatPlane_eq_empty (n : ℕ) (T₀ : ℝ) :
    brakkeFlowSingularSet T₀
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) = ∅ := by
  let W := coordPlaneSubmodule (n + 1) n
  let μ_flat : ℝ → Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun _ ↦ μHE[n].restrict (W : Set _)
  have hsupp_sub : brakkeFlowSupport (Ici T₀) μ_flat ⊆ (W : Set _) ×ˢ Ici T₀ := by
    rw [brakkeFlowSupport_def]
    refine (W.isClosed_of_finiteDimensional.prod isClosed_Ici).closure_subset_iff.mpr
      (iUnion₂_subset fun t ht ↦ prod_subset_prod_iff.mpr (Or.inl ⟨?_,
        singleton_subset_iff.mpr ht⟩))
    refine Measure.support_subset_of_isClosed W.isClosed_of_finiteDimensional ?_
    rw [mem_ae_iff,
      Measure.restrict_apply W.isClosed_of_finiteDimensional.isOpen_compl.measurableSet]
    simp
  refine eq_empty_iff_forall_notMem.mpr fun X hX ↦ ?_
  rw [mem_brakkeFlowSingularSet_iff] at hX
  obtain ⟨hxW, htT₀⟩ := hsupp_sub hX.1
  have ht_int : X.2 ∈ interior (Ici T₀) := by
    rw [interior_Ici]; exact lt_of_le_of_ne htT₀ (Ne.symm hX.2.2)
  exact hX.2.1
    (mem_brakkeFlowRegularSet_iff.mpr (isSmoothMultiplicityOneMCFNhd_flatPlane n hxW ht_int))

/-- **Positive witness 9**: at any point `X₀ ∈ coordPlaneSubmodule (n + 1) n × ℝ`, the static
flat hyperplane flow is its own Brakke tangent flow. -/
theorem isBrakkeTangentFlowAt_flatPlane (n : ℕ) {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ}
    (hx₀ : X₀.1 ∈ coordPlaneSubmodule (n + 1) n) :
    IsBrakkeTangentFlowAt n univ
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      X₀
      (fun _ ↦ μHE[n].restrict
        (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have hdil {c : ℝ} (hc : 0 < c) :
      parabolicDilateMeasure n c X₀.1
          (μHE[n].restrict (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
        μHE[n].restrict (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    obtain ⟨u₀, hu₀⟩ := (range_flatPlaneIsometry n).ge hx₀
    rw [← hu₀]
    have hm1 : Measurable (flatPlaneIsometry n) := (flatPlaneIsometry n).continuous.measurable
    have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        c • (x - flatPlaneIsometry n u₀)) :=
      ((continuous_const_smul c).comp (continuous_id.sub continuous_const)).measurable
    have hm3 : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦ w + -c • u₀) :=
      (continuous_id.add continuous_const).measurable
    have hm4 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) :=
      (continuous_const_smul c).measurable
    rw [parabolicDilateMeasure_apply, restrict_coordPlaneSubmodule_eq_map n,
      Measure.map_map hm2 hm1]
    have hcomp : (fun x ↦ c • (x - flatPlaneIsometry n u₀)) ∘ flatPlaneIsometry n =
        flatPlaneIsometry n ∘ (fun w : EuclideanSpace ℝ (Fin n) ↦ w + -c • u₀) ∘
          (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) := by
      ext u; simp [sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map hm1 (hm3.comp hm4), ← Measure.map_map hm3 hm4,
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin n))) hc.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc n)),
      Measure.map_smul (ENNReal.ofReal (c ^ n)⁻¹) hm3.aemeasurable,
      (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (-c • u₀)).map_eq,
      Measure.map_smul (ENNReal.ofReal (c ^ n)⁻¹) hm1.aemeasurable, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg hc.le n), mul_inv_cancel₀ (pow_ne_zero n hc.ne'),
      ENNReal.ofReal_one, one_smul]
  have hW : Module.finrank ℝ (coordPlaneSubmodule (n + 1) n) = n :=
    finrank_coordPlaneSubmodule (Nat.le_succ n)
  let c : ℕ → ℝ := fun i ↦ (i : ℝ) + 1
  have hdil_eq : ∀ i : ℕ, parabolicDilateFlow n (c i) X₀
      (fun _ ↦ μHE[n].restrict (coordPlaneSubmodule (n + 1) n : Set _)) =
      fun _ ↦ μHE[n].restrict (coordPlaneSubmodule (n + 1) n : Set _) := fun i ↦ by
    funext t; rw [parabolicDilateFlow_apply]; exact hdil (by positivity : 0 < c i)
  rw [isBrakkeTangentFlowAt_iff]
  refine ⟨c, tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ mem_univ _, ?_⟩
  rw [brakkeFlowWeakLimit_iff]
  refine ⟨fun t _ ↦ ?_, Eventually.of_forall fun t ↦ ?_⟩
  · simp only [hdil_eq]; exact isRadonWeakLimit_const _
  · refine ⟨fun _ ↦ flatPlaneVarifold n (coordPlaneSubmodule (n + 1) n),
      flatPlaneVarifold n (coordPlaneSubmodule (n + 1) n), id, strictMono_id,
      fun i ↦ ⟨isIntegralVarifoldOn_flatPlaneVarifold _ hW,
        by rw [hdil_eq i, varifoldWeight_flatPlaneVarifold _ hW]⟩,
      isIntegralVarifoldOn_flatPlaneVarifold _ hW, (varifoldWeight_flatPlaneVarifold _ hW).symm,
      isRadonWeakLimit_const _⟩

/-- **Multiplicity-2 witness**: doubling the flat hyperplane measure gives Huisken Gaussian
`n`-density equal to `2` everywhere on `coordPlaneSubmodule (n + 1) n × ℝ`. -/
theorem brakkeGaussianDensity_two_smul_flatPlane_eq_two (n : ℕ)
    {X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ} (hx₀ : X₀.1 ∈ coordPlaneSubmodule (n + 1) n) :
    brakkeGaussianDensity n
        (fun _ ↦ (2 : ℝ≥0∞) • μHE[n].restrict
          (coordPlaneSubmodule (n + 1) n : Set (EuclideanSpace ℝ (Fin (n + 1)))))
        X₀ = 2 := by
  refine brakkeGaussianDensity_eq_of_const one_pos fun r hr ↦ ?_
  rw [brakkeGaussianDensityRatio_smul, brakkeGaussianDensityRatio_flatPlane_eq_one n hx₀ hr.1,
    mul_one]

/-- **Negative witness 1**: for `k ≥ 1` and `volume I ≠ 0`, `t ↦ Measure.dirac x₀` is NOT an
integral `k`-Brakke flow on `I`. -/
theorem not_isIntegralBrakkeFlowOn_dirac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 1 ≤ k) {I : Set ℝ} (hI : volume I ≠ 0) (x₀ : E) :
    ¬ IsIntegralBrakkeFlowOn k I (fun _ ↦ Measure.dirac x₀) := by
  rw [isIntegralBrakkeFlowOn_iff]; rintro ⟨_, V, H, hVH, _⟩
  have hex : ∃ t, IsIntegralVarifoldOn k univ (V t) ∧
      Measure.dirac x₀ = varifoldWeight k (V t) ∧
      HasOrthogonalMeanCurvatureOn k univ (V t) (H t) := by
    by_contra hnot
    have hsub : (univ : Set ℝ) ⊆ {t | ¬ (IsIntegralVarifoldOn k univ (V t) ∧
        Measure.dirac x₀ = varifoldWeight k (V t) ∧
        HasOrthogonalMeanCurvatureOn k univ (V t) (H t))} := fun t _ h ↦ hnot ⟨t, h⟩
    have h0 : (volume.restrict I) univ = 0 := measure_mono_null hsub (ae_iff.mp hVH)
    rw [Measure.restrict_apply_univ] at h0; exact hI h0
  obtain ⟨t, hVt, hwt, _⟩ := hex
  have h1 : (Measure.dirac x₀ : Measure E) {x₀} = 1 := by simp
  have h0 : (varifoldWeight k (V t)) {x₀} = 0 :=
    hVt.isRectifiableVarifoldOn.varifoldWeight_singleton_eq_zero hk x₀
  rw [← hwt, h1] at h0; exact one_ne_zero h0

/-- **Negative witness 2**: for `k ≥ 1`, `Measure.dirac (x₀, P₀)` is NOT a cyclic integral
`k`-varifold on `Ω`. -/
theorem not_isCyclicIntegralVarifoldOn_dirac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 1 ≤ k) (Ω : Set E) (x₀ : E) (P₀ : E →L[ℝ] E) :
    ¬ IsCyclicIntegralVarifoldOn k Ω (Measure.dirac (x₀, P₀)) := by
  intro hV
  have hrect := hV.isIntegralVarifoldOn.isRectifiableVarifoldOn
  have h1 : (Measure.dirac (x₀, P₀)) (Ω ×ˢ projectionGrassmannian E k)ᶜ = 0 := hrect.1.2.1
  have hmem : (x₀, P₀) ∈ Ω ×ˢ projectionGrassmannian E k := by
    by_contra hnot
    have hmeas : MeasurableSet (Ω ×ˢ projectionGrassmannian E k)ᶜ :=
      (hrect.1.1.measurableSet.prod measurableSet_projectionGrassmannian).compl
    rw [Measure.dirac_apply' _ hmeas, indicator_of_mem hnot] at h1; exact one_ne_zero h1
  exact not_isRectifiableVarifoldOn_dirac hk hrect.1.1 hmem.1 hmem.2 hrect

/-- **Negative witness 3**: for `n ≥ 1` and `volume I ≠ 0`, `t ↦ Measure.dirac x₀` is NOT a
unit-regular `n`-Brakke flow. -/
theorem not_isUnitRegularBrakkeFlow_dirac {n : ℕ} (hn : 1 ≤ n) {I : Set ℝ}
    (hI : volume I ≠ 0) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ IsUnitRegularBrakkeFlow I (fun _ ↦ Measure.dirac x₀) :=
  fun h ↦ not_isIntegralBrakkeFlowOn_dirac hn hI x₀ (isUnitRegularBrakkeFlow_iff.mp h).1

/-- **Negative witness 4**: the zero flow `t ↦ 0` has NO smooth multiplicity-one MCF
neighborhood at any spacetime point `X₀`. -/
theorem not_isSmoothMultiplicityOneMCFNhd_zero {n : ℕ} (I : Set ℝ)
    (X₀ : EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    ¬ IsSmoothMultiplicityOneMCFNhd I (fun _ ↦ (0 : Measure (EuclideanSpace ℝ (Fin (n + 1)))))
      X₀ := by
  rw [isSmoothMultiplicityOneMCFNhd_iff]
  rintro ⟨r, U, Q, u, hr, _, hU, huc, ⟨y₀, hy₀U, hx₀⟩, _, hrest⟩
  dsimp only at hx₀ huc hrest
  have ht₀_mem : X₀.2 ∈ Ioo (X₀.2 - r ^ 2) (X₀.2 + r ^ 2) :=
    ⟨sub_lt_self X₀.2 (sq_pos_of_pos hr), lt_add_of_pos_right X₀.2 (sq_pos_of_pos hr)⟩
  have hu_cont : ContinuousWithinAt (fun z ↦ u (z, X₀.2)) U y₀ :=
    (huc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun z hz ↦ ⟨hz, ht₀_mem⟩).continuousWithinAt hy₀U
  have hpos := graphImmersion_slice_pos_measure hU hy₀U Q hu_cont hr
  rw [hx₀] at hpos
  have h0 := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin (n + 1))) ↦ m univ)
    (hrest X₀.2 ht₀_mem).symm
  simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    FunLike.coe_zero, Pi.zero_apply] at h0
  rw [h0] at hpos; exact lt_irrefl _ hpos

end Witnesses

end MeasureTheory
