module

public import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.BrezisLieb
public import PaperLib.Analysis.Variational.SobolevConcentrationCompactness.Cutoff
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Local Rellich–Kondrachov Compactness, Commutators, and A.E. Subsequences in `D^{1,p}_0`

This module provides local strong `L^p` compactness, commutator convergence
`‖(∇φ) · v_k‖_{L^p} → 0`, and almost-everywhere subsequence extraction in `D^{1,p}_0`, under
standard Lean axioms:

* `Variational.d1p0_top_local_eLpNorm_tendsto_of_tendsto_toWeakSpace` and
  `Variational.d1p0_local_eLpNorm_tendsto_of_tendsto_toWeakSpace`: local strong `L^p` compactness.
* `Variational.d1p0_commutator_tendsto_zero` and
  `Variational.d1p0_commutator_eLpNorm_toReal_tendsto_zero`: lower-order commutator convergence for
  weakly null sequences in `D^{1,p}_0`.
* `Variational.d1p0_top_exists_subseq_tendsto_ae`: almost-everywhere subsequence extraction from
  weak convergence in `D^{1,p}_0(E)`.
-/

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped CompactlySupported ContDiff Distributions ENNReal Gradient NNReal Topology

public section

noncomputable section

namespace Variational

section CommutatorCompactness

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private def d1p0ToW1pL {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (V : Opens E) (hV : IsBounded (V : Set E)) :
    TauCeti.D1p0 μ ⊤ p →L[ℝ] TauCeti.W1p μ V p :=
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  let _ : IsFiniteMeasure (μ.restrict (V : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hV.measure_lt_top⟩
  have hprops := sobolev_exp_props (E := E) hpstar hexp
  have hp_le : p ≤ pstar := hprops.2.2.2.1.le
  have hmem_val (u : TauCeti.D1p0 μ ⊤ p) :
      MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u) p (μ.restrict (V : Set E)) :=
    ((Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)).mono_measure (by
      rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)).mono_exponent
      hp_le
  have hmem_grad (u : TauCeti.D1p0 μ ⊤ p) :
      MemLp (u : Lp E p (μ.restrict (⊤ : Opens E))) p (μ.restrict (V : Set E)) :=
    (Lp.memLp (u : Lp E p (μ.restrict (⊤ : Opens E)))).mono_measure (by
      rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
  have hweak (u : TauCeti.D1p0 μ ⊤ p) :
      TauCeti.HasWeakFDerivOn μ V ((hmem_val u).toLp _)
        (fun x ↦ innerSL ℝ (((hmem_grad u).toLp _) x)) := by
    have h0 := (TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).mono
      (le_top : V ≤ ⊤)
    refine (h0.congr_ae (hmem_val u).coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [(hmem_grad u).coeFn_toLp] with x hx
    rw [hx]
  let f : TauCeti.D1p0 μ ⊤ p →ₗ[ℝ] TauCeti.W1p μ V p :=
    { toFun := fun u ↦ TauCeti.W1p.mk ((hmem_val u).toLp _) ((hmem_grad u).toLp _) (hweak u)
      map_add' := fun u₁ u₂ ↦ by
        apply TauCeti.W1p.ext_value
        apply Lp.ext
        let w₁ := TauCeti.W1p.mk ((hmem_val u₁).toLp _) ((hmem_grad u₁).toLp _) (hweak u₁)
        let w₂ := TauCeti.W1p.mk ((hmem_val u₂).toLp _) ((hmem_grad u₂).toLp _) (hweak u₂)
        filter_upwards [TauCeti.W1p.value_add_ae w₁ w₂,
          (hmem_val (u₁ + u₂)).coeFn_toLp, (hmem_val u₁).coeFn_toLp, (hmem_val u₂).coeFn_toLp,
          (Lp.coeFn_add (TauCeti.D1p0.sobolevEmbeddingL hexp u₁)
            (TauCeti.D1p0.sobolevEmbeddingL hexp u₂)).filter_mono (ae_mono (by
              rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))]
          with x hv h12 h1 h2 hadd
        simp only [w₁, w₂, TauCeti.W1p.value_mk, map_add] at hv h12 ⊢
        rw [hv, h12, Pi.add_apply, h1, h2, hadd, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        apply Lp.ext
        let w := TauCeti.W1p.mk ((hmem_val u).toLp _) ((hmem_grad u).toLp _) (hweak u)
        filter_upwards [TauCeti.W1p.value_smul_ae c w,
          (hmem_val (c • u)).coeFn_toLp, (hmem_val u).coeFn_toLp,
          (Lp.coeFn_smul c (TauCeti.D1p0.sobolevEmbeddingL hexp u)).filter_mono (ae_mono (by
            rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))]
          with x hv hcu hu hsm
        simp only [w, TauCeti.W1p.value_mk, map_smul, RingHom.id_apply] at hv hcu ⊢
        rw [hv, hcu, Pi.smul_apply, hu, hsm, Pi.smul_apply] }
  let C_val : ℝ :=
    (μ V).toReal ^ (1 / p.toReal - 1 / pstar.toReal) *
      ‖TauCeti.D1p0.sobolevEmbeddingL (mu := μ) (Omega := ⊤) (p := p) hexp‖
  f.mkContinuous (C_val + 1) fun u ↦ by
    have hval_le : ‖TauCeti.W1p.value (f u)‖ ≤ C_val * ‖u‖ := by
      have hval_eq : TauCeti.W1p.value (f u) = (hmem_val u).toLp _ :=
        TauCeti.W1p.value_mk _ _ _
      rw [hval_eq, Lp.norm_toLp]
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le (hmem_val u).aestronglyMeasurable
      have hres_ne : eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u) pstar
          (μ.restrict (V : Set E)) ≠ ⊤ :=
        ((Lp.memLp (TauCeti.D1p0.sobolevEmbeddingL hexp u)).mono_measure (by
          rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)).eLpNorm_ne_top
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top hres_ne
          (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
            (zero_lt_one.trans_le hprops.2.2.2.2.2.1) hprops.2.2.2.2.2.2.1.le))
            (by rw [Measure.restrict_apply_univ]; exact hV.measure_lt_top.ne))) h1
      rw [ENNReal.toReal_mul, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow] at h2
      have h3 : (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u) pstar
          (μ.restrict (V : Set E))).toReal ≤ ‖TauCeti.D1p0.sobolevEmbeddingL hexp u‖ := by
        rw [Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ (by
          rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))
      have h4 := (TauCeti.D1p0.sobolevEmbeddingL (mu := μ) (Omega := ⊤) (p := p) hexp).le_opNorm u
      have hμ_nonneg : 0 ≤ (μ V).toReal ^ (1 / p.toReal - 1 / pstar.toReal) :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      calc (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u) p (μ.restrict (V : Set E))).toReal
          ≤ (eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp u) pstar
              (μ.restrict (V : Set E))).toReal *
              (μ V).toReal ^ (1 / p.toReal - 1 / pstar.toReal) := h2
        _ ≤ (‖TauCeti.D1p0.sobolevEmbeddingL hexp‖ * ‖u‖) *
              (μ V).toReal ^ (1 / p.toReal - 1 / pstar.toReal) :=
            mul_le_mul_of_nonneg_right (h3.trans h4) hμ_nonneg
        _ = C_val * ‖u‖ := by dsimp only [C_val]; ring
    have hgrad_le : ‖TauCeti.W1p.gradient (f u)‖ ≤ ‖u‖ := by
      have hgrad_eq : TauCeti.W1p.gradient (f u) = (hmem_grad u).toLp _ :=
        TauCeti.W1p.gradient_mk _ _ _
      rw [hgrad_eq, Lp.norm_toLp, ← Submodule.norm_coe, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ (by
        rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self))
    have hnorm := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (f u)
    linarith

private lemma value_d1p0ToW1pL_ae {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (V : Opens E) (hV : IsBounded (V : Set E)) (u : TauCeti.D1p0 μ ⊤ p) :
    (TauCeti.W1p.value (d1p0ToW1pL hpstar hexp V hV u) : E → ℝ) =ᵐ[μ.restrict (V : Set E)]
      (TauCeti.D1p0.sobolevEmbeddingL hexp u : E → ℝ) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  dsimp only [d1p0ToW1pL]
  rw [LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [TauCeti.W1p.value_mk]
  exact MemLp.coeFn_toLp _

private lemma tendsto_toWeakSpace_comp_clm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) {u : ℕ → X} {u₀ : X}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X u₀))) :
    Tendsto (fun k ↦ toWeakSpace ℝ Y (T (u k))) atTop (𝓝 (toWeakSpace ℝ Y (T u₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
  intro ℓ
  simpa using hweak (ℓ.comp T)

/-- **Local Rellich–Kondrachov compactness on `D^{1,p}_0(E)`**: weak convergence `u_k ⇀ u₀`
in `D^{1,p}_0(E)` implies strong convergence `u_k → u₀` in `L^p(K)` on every compact `K`. -/
theorem d1p0_top_local_eLpNorm_tendsto_of_tendsto_toWeakSpace {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 μ ⊤ p} {u₀ : TauCeti.D1p0 μ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 μ ⊤ p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 μ ⊤ p) u₀)))
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun k ↦ eLpNorm ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) -
      (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ)) p (μ.restrict K)) atTop (𝓝 0) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E)
  let V : Opens E := ⟨Metric.ball (0 : E) (max R 1), Metric.isOpen_ball⟩
  let W : Opens E := ⟨Metric.ball (0 : E) (max R 1 + 1), Metric.isOpen_ball⟩
  have hKV : K ⊆ (V : Set E) := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hV_cl : closure (V : Set E) ⊆ (W : Set E) :=
    (closure_minimal Metric.ball_subset_closedBall isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  have hV_cpt : IsCompact (closure (V : Set E)) :=
    (isCompact_closedBall (0 : E) (max R 1)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall isClosed_closedBall)
  have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hV_cl)
  let T : TauCeti.D1p0 μ ⊤ p →L[ℝ] Lp ℝ p (μ.restrict (V : Set E)) :=
    ((TauCeti.W1p.valueL (mu := μ) (Omega := V) (p := p)).comp (TauCeti.W1p.restrictL hVW)).comp
      (d1p0ToW1pL hpstar hexp W isBounded_ball)
  have hT_cpt : IsCompactOperator T :=
    (TauCeti.W1p.isCompactOperator_valueL_restrictL hV_cpt hV_cl).comp_clm _
  have hT_tend : Tendsto (fun k ↦ T (u k)) atTop (𝓝 (T u₀)) :=
    ContinuousLinearMap.isDunfordPettis_def.mp hT_cpt.isDunfordPettis hweak
  have hT_coe (w : TauCeti.D1p0 μ ⊤ p) :
      (T w : E → ℝ) =ᵐ[μ.restrict (V : Set E)] (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) := by
    have h0 : T w = TauCeti.W1p.value (TauCeti.W1p.restrictL hVW
        (d1p0ToW1pL hpstar hexp W isBounded_ball w)) := by
      simp only [T, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply]
    rw [h0]
    exact (TauCeti.W1p.value_restrictL_ae hVW _).trans
      ((value_d1p0ToW1pL_ae hpstar hexp W isBounded_ball w).filter_mono
        (ae_mono (Measure.restrict_mono_set μ hVW)))
  have hV_tend : Tendsto (fun k ↦ eLpNorm ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) -
      (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E →
        ℝ)) p (μ.restrict (V : Set E))) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k ↦ T (u k)) (T u₀)).mp hT_tend
    refine h.congr fun k ↦ eLpNorm_congr_ae ?_
    filter_upwards [hT_coe (u k), hT_coe u₀] with x hx1 hx2
    simp [hx1, hx2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV_tend (fun _ ↦ zero_le)
    fun k ↦ eLpNorm_mono_measure _ (Measure.restrict_mono hKV le_rfl)

/-- **Local Rellich–Kondrachov compactness on `D^{1,p}_0(Ω)`**: weak convergence `u_k ⇀ u₀`
in `D^{1,p}_0(Ω)` implies strong `L^p(Ω ∩ K)` convergence on every compact `K ⊆ E`. -/
theorem d1p0_local_eLpNorm_tendsto_of_tendsto_toWeakSpace {Ω : Opens E} {p pstar : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 μ Ω p} {u₀ : TauCeti.D1p0 μ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 μ Ω p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 μ Ω p) u₀)))
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun k ↦ eLpNorm ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) -
      (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ)) p
      (μ.restrict ((Ω : Set E) ∩ K))) atTop (𝓝 0) := by
  have hweak_top : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 μ ⊤ p) (d1p0ExtendByZeroₗᵢ (u k)))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 μ ⊤ p) (d1p0ExtendByZeroₗᵢ u₀))) :=
    tendsto_toWeakSpace_comp_clm (d1p0ExtendByZeroₗᵢ (μ := μ) (Ω := Ω) (p :=
      p)).toContinuousLinearMap
      hweak
  have htop := d1p0_top_local_eLpNorm_tendsto_of_tendsto_toWeakSpace hpstar hexp hweak_top hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ ↦ zero_le)
    fun k ↦ ?_
  have heq : eLpNorm ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) -
      (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ)) p (μ.restrict ((Ω : Set E) ∩ K)) =
      eLpNorm ((TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ (u k)) : E → ℝ) -
        (TauCeti.D1p0.sobolevEmbeddingL hexp (d1p0ExtendByZeroₗᵢ u₀) : E → ℝ)) p
        (μ.restrict ((Ω : Set E) ∩ K)) := by
    refine eLpNorm_congr_ae ?_
    have h1 := (sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp (u k)).filter_mono
      (ae_mono (Measure.restrict_le_self (s := (Ω : Set E) ∩ K)))
    have h2 := (sobolevEmbeddingL_d1p0ExtendByZeroₗᵢ_ae hpstar hexp u₀).filter_mono
      (ae_mono (Measure.restrict_le_self (s := (Ω : Set E) ∩ K)))
    filter_upwards [h1, h2, ae_restrict_mem (Ω.isOpen.measurableSet.inter hK.measurableSet)]
      with x hx1 hx2 hxOK
    simp only [Pi.sub_apply]
    rw [hx1, hx2, indicator_of_mem hxOK.1, indicator_of_mem hxOK.1]
  rw [heq]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_right le_rfl)

/-- **Lower-order commutator compactness**: if `v_k ⇀ 0` weakly in `D^{1,p}_0(Ω)` and `φ : E → ℝ`
is smooth with compact support, then `‖(∇φ) · v_k‖_{L^p(Ω)} → 0` by Rellich–Kondrachov. -/
theorem d1p0_commutator_tendsto_zero {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {v : ℕ → TauCeti.D1p0 μ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 μ Ω p) (v k)) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ) :
    Tendsto (fun k ↦ eLpNorm (fun x ↦
      (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ φ x) p (μ.restrict Ω))
      atTop (𝓝 0) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨M, hM0, -, hgM⟩ := (hφ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hφ_cpt
  have hweak0 : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 μ Ω p) (v k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 μ Ω p) 0)) := by
    simpa only [map_zero] using hweak
  have hK := d1p0_local_eLpNorm_tendsto_of_tendsto_toWeakSpace hpstar hexp hweak0 hφ_cpt
  have hK' : Tendsto (fun k ↦ ENNReal.ofReal M *
      eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) p
        (μ.restrict ((Ω : Set E) ∩ tsupport φ))) atTop (𝓝 0) := by
    have hcongr : Tendsto (fun k ↦ eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) p
        (μ.restrict ((Ω : Set E) ∩ tsupport φ))) atTop (𝓝 0) := by
      refine hK.congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [(Lp.coeFn_zero ℝ pstar (μ.restrict Ω)).filter_mono
        (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))] with x hx0
      simp only [map_zero, Pi.sub_apply, hx0, Pi.zero_apply, sub_zero]
    simpa using ENNReal.Tendsto.const_mul hcongr (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK' (fun _ ↦ zero_le)
    fun k ↦ ?_
  set K : Set E := tsupport φ
  have hK_meas : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  have h1 : eLpNorm (fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ φ x) p
      (μ.restrict Ω) =
      eLpNorm (K.indicator fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ φ x)
        p (μ.restrict Ω) := by
    refine eLpNorm_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hx]
    · have h0 : ∇ φ x = 0 := by rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
      simp [hx, h0]
  rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet,
    Measure.restrict_restrict hK_meas, Set.inter_comm]
  have hfK : AEStronglyMeasurable (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ)
      (μ.restrict ((Ω : Set E) ∩ K)) :=
    (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have haesm : AEStronglyMeasurable
      (fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ φ x)
      (μ.restrict ((Ω : Set E) ∩ K)) :=
    hfK.smul (hφ.continuous_gradient (by simp)).aestronglyMeasurable
  calc eLpNorm (fun x ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ φ x) p
        (μ.restrict ((Ω : Set E) ∩ K))
      ≤ eLpNorm (M • fun x ↦ ‖(TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x‖) p
          (μ.restrict ((Ω : Set E) ∩ K)) :=
        eLpNorm_mono_ae haesm (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Pi.smul_apply, smul_eq_mul,
            Real.norm_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), mul_comm]
          exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _))
    _ = ENNReal.ofReal M * eLpNorm (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) p
          (μ.restrict ((Ω : Set E) ∩ K)) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
        exact congrArg _ (eLpNorm_norm _ hfK)

/-- Real-valued commutator convergence `‖(∇φ) · v_k‖_{L^p(Ω)} → 0` when `v_k ⇀ 0` in
`D^{1,p}_0(Ω)`. -/
theorem d1p0_commutator_eLpNorm_toReal_tendsto_zero {Ω : Opens E} {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {v : ℕ → TauCeti.D1p0 μ Ω p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 μ Ω p) (v k)) atTop (𝓝 0))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cpt : HasCompactSupport φ) :
    Tendsto (fun k ↦ (eLpNorm (fun x ↦
      (TauCeti.D1p0.sobolevEmbeddingL hexp (v k) : E → ℝ) x • ∇ φ x) p (μ.restrict Ω)).toReal)
      atTop (𝓝 0) := by
  have h := d1p0_commutator_tendsto_zero hpstar hexp hweak hφ hφ_cpt
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

end CommutatorCompactness

section SubsequenceExtraction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Almost-everywhere subsequence extraction**: if `u_k ⇀ u₀` weakly in `D^{1,p}_0(E)`, then a
subsequence converges almost everywhere via Rellich–Kondrachov on balls and Cantor
diagonalization. -/
theorem d1p0_top_exists_subseq_tendsto_ae {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {u : ℕ → TauCeti.D1p0 ρ ⊤ p} {u₀ : TauCeti.D1p0 ρ ⊤ p}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) (u k))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.D1p0 ρ ⊤ p) u₀))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ρ,
      Tendsto (fun k ↦ (TauCeti.D1p0.sobolevEmbeddingL hexp (u (φ k)) : E → ℝ) x)
        atTop (𝓝 ((TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ) x)) := by
  let _ := Fact.mk (TauCeti.one_le_of_inv_add_eq_inv hexp)
  obtain ⟨hp0, -, -, -, -, -, -, -⟩ := sobolev_exp_props (E := E) hpstar hexp
  refine exists_subseq_tendsto_ae_of_tendstoInMeasure_ball (μ := ρ)
    (f := fun k ↦ ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp (u k)))
    (g := ⇑(TauCeti.D1p0.sobolevEmbeddingL hexp u₀)) fun m ↦ ?_
  have hK := d1p0_top_local_eLpNorm_tendsto_of_tendsto_toWeakSpace hpstar hexp hweak
    (isCompact_closedBall (0 : E) ((m : ℝ) + 1))
  have hball : Tendsto (fun k ↦ eLpNorm
      ((TauCeti.D1p0.sobolevEmbeddingL hexp (u k) : E → ℝ) -
        (TauCeti.D1p0.sobolevEmbeddingL hexp u₀ : E → ℝ)) p
      (ρ.restrict (Metric.ball (0 : E) ((m : ℝ) + 1)))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK (fun _ ↦ zero_le) fun k ↦
      eLpNorm_mono_measure _ (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  exact tendstoInMeasure_of_tendsto_eLpNorm hp0 hball

end SubsequenceExtraction

end Variational
