/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak-$*$ $L^\infty$ Convergence, Closed Convex Stability, and Plane-Wave Lamination

Sequential weak-$*$ convergence in $L^\infty(\Omega; F)$, closed convex state stability via
geometric Hahn--Banach separation, periodic plane-wave Riemann--Lebesgue cancellation, and
orthogonal directional-derivative annihilation for first-order lamination.

## Main declarations

* `PaperLib.CompensatedCompactness.TendstoWeakStarLInf`,
  `PaperLib.CompensatedCompactness.tendstoWeakStarLInf_const`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.mono`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.comp_measurePreserving`,
  `PaperLib.CompensatedCompactness.tendstoWeakStarLInf_comp_measurableEquiv_iff`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.ae_mem_of_isClosed_convex`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.ae_norm_le`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.exists_ae_norm_le`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.integrableOn_smul`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.locallyIntegrableOn`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.ae_le_of_convexOn`,
  `PaperLib.CompensatedCompactness.TendstoWeakStarLInf.comp_clm`,
  `PaperLib.CompensatedCompactness.tendstoWeakStarLInf_prod_iff`
* `PaperLib.CompensatedCompactness.laminateStep`,
  `PaperLib.CompensatedCompactness.laminatePlaneWave`,
  `PaperLib.CompensatedCompactness.tendsto_integral_mul_periodic_planeWave`,
  `PaperLib.CompensatedCompactness.tendstoWeakStarLInf_laminatePlaneWave`,
  `PaperLib.CompensatedCompactness.integral_planeWave_fderiv_eq_zero`,
  `PaperLib.CompensatedCompactness.integral_planeWave_fderiv_eq_zero_of_smooth`,
  `PaperLib.CompensatedCompactness.not_ae_mem_pair_of_tendstoWeakStarLInf_laminatePlaneWave`,
  `PaperLib.CompensatedCompactness.not_tendstoWeakStarLInf_laminatePlaneWave_zero_covector`

## References

* L. C. Evans, *Weak Convergence Methods for Nonlinear Partial Differential Equations*,
  CBMS Regional Conference Series in Mathematics, 1990. DOI `10.1090/cbms/074`.
* L. Tartar, *The Compensated Compactness Method Applied to Systems of Conservation Laws*,
  in *Systems of Nonlinear Partial Differential Equations*, Springer, 1983, 263--285.
  DOI `10.1007/978-94-009-7189-9_13`.
* G. Anzellotti, *Pairings between measures and bounded functions and compensated compactness*,
  Ann. Mat. Pura Appl. 135 (1983), no. 1, 293--318. DOI `10.1007/bf01781073`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010. DOI `10.1007/978-0-387-70914-7`.
* V. I. Bogachev, *Measure Theory*, Springer, 2007. DOI `10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

namespace PaperLib.CompensatedCompactness

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

/-! ### 1. Sequential Weak-$*$ $L^\infty$ Convergence and Basic Permanence -/

private lemma integrable_smul_of_ae_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : α → ℝ} {v : α → F} {M : ℝ}
    (hφ : Integrable φ μ) (hv_meas : AEStronglyMeasurable v μ) (hv_bdd : ∀ᵐ y ∂μ, ‖v y‖ ≤ M) :
    Integrable (fun y ↦ φ y • v y) μ :=
  (hφ.norm.mul_const (max M 0)).mono' (hφ.aestronglyMeasurable.smul hv_meas) <| hv_bdd.mono
    fun y hy ↦ by rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (norm_nonneg (φ y))

private lemma integrable_mul_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {C : ℝ} (hf : Integrable f μ) (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ f x * g x) μ :=
  (hf.norm.mul_const (max C 0)).mono' (hf.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable) <|
    .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hg_bdd x).trans (le_max_left C 0)) (norm_nonneg (f x))

section WeakStarBasic

variable {E F : Type*} [MeasureSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sequential weak-$*$ convergence in $L^\infty(\Omega; F)$ against $\varphi \in L^1(\Omega)$. -/
@[expose]
def TendstoWeakStarLInf (Ω : Set E) (u : ℕ → E → F) (u₀ : E → F) : Prop :=
  (∀ n : ℕ, AEStronglyMeasurable (u n) (volume.restrict Ω)) ∧
  AEStronglyMeasurable u₀ (volume.restrict Ω) ∧
  (∃ M : ℝ, ∀ n : ℕ, ∀ᵐ y ∂volume.restrict Ω, ‖u n y‖ ≤ M) ∧
  ∀ φ : E → ℝ, IntegrableOn φ Ω volume →
    Tendsto (fun n : ℕ ↦ ∫ y in Ω, φ y • u n y) atTop (𝓝 (∫ y in Ω, φ y • u₀ y))

theorem tendstoWeakStarLInf_def (Ω : Set E) (u : ℕ → E → F) (u₀ : E → F) :
    TendstoWeakStarLInf Ω u u₀ = ((∀ n : ℕ, AEStronglyMeasurable (u n) (volume.restrict Ω)) ∧
      AEStronglyMeasurable u₀ (volume.restrict Ω) ∧
      (∃ M : ℝ, ∀ n : ℕ, ∀ᵐ y ∂volume.restrict Ω, ‖u n y‖ ≤ M) ∧
      ∀ φ : E → ℝ, IntegrableOn φ Ω volume →
        Tendsto (fun n : ℕ ↦ ∫ y in Ω, φ y • u n y) atTop (𝓝 (∫ y in Ω, φ y • u₀ y))) := rfl

@[grind =]
theorem tendstoWeakStarLInf_iff {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F} :
    TendstoWeakStarLInf Ω u u₀ ↔ (∀ n : ℕ, AEStronglyMeasurable (u n) (volume.restrict Ω)) ∧
      AEStronglyMeasurable u₀ (volume.restrict Ω) ∧
      (∃ M : ℝ, ∀ n : ℕ, ∀ᵐ y ∂volume.restrict Ω, ‖u n y‖ ≤ M) ∧
      ∀ φ : E → ℝ, IntegrableOn φ Ω volume →
        Tendsto (fun n : ℕ ↦ ∫ y in Ω, φ y • u n y) atTop (𝓝 (∫ y in Ω, φ y • u₀ y)) := Iff.rfl

/-- Constant sequences of essentially bounded measurable fields converge weakly-$*$. -/
theorem tendstoWeakStarLInf_const {Ω : Set E} {u₀ : E → F}
    (hmeas : AEStronglyMeasurable u₀ (volume.restrict Ω))
    (hbdd : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict Ω, ‖u₀ y‖ ≤ M) :
    TendstoWeakStarLInf Ω (fun _ : ℕ ↦ u₀) u₀ :=
  let ⟨M, hM⟩ := hbdd; ⟨fun _ ↦ hmeas, hmeas, ⟨M, fun _ ↦ hM⟩, fun _ _ ↦ tendsto_const_nhds⟩

/-- Spatially and sequentially constant fields converge weakly-$*$ in $L^\infty(\Omega; F)$. -/
theorem tendstoWeakStarLInf_const_fun (Ω : Set E) (c : F) :
    TendstoWeakStarLInf Ω (fun _ _ ↦ c) (fun _ ↦ c) :=
  tendstoWeakStarLInf_const aestronglyMeasurable_const ⟨‖c‖, .of_forall fun _ ↦ le_rfl⟩

/-- Almost-everywhere congruence invariance of weak-$*$ $L^\infty(\Omega; F)$ convergence. -/
theorem TendstoWeakStarLInf.congr {Ω : Set E} {u u' : ℕ → E → F} {u₀ u₀' : E → F}
    (h : TendstoWeakStarLInf Ω u u₀) (hu : ∀ n : ℕ, u n =ᵐ[volume.restrict Ω] u' n)
    (hu₀ : u₀ =ᵐ[volume.restrict Ω] u₀') : TendstoWeakStarLInf Ω u' u₀' := by
  obtain ⟨hmeas, hmeas₀, ⟨M, hM⟩, htend⟩ := h
  refine ⟨fun n ↦ (hmeas n).congr (hu n), hmeas₀.congr hu₀,
    ⟨M, fun n ↦ by filter_upwards [hM n, hu n] with y hy heq using heq ▸ hy⟩, fun φ hφ ↦ ?_⟩
  have hn : ∀ n : ℕ, (∫ y in Ω, φ y • u n y) = ∫ y in Ω, φ y • u' n y :=
    fun n ↦ integral_congr_ae ((hu n).mono fun y hy ↦ congr_arg (φ y • ·) hy)
  have h0 : (∫ y in Ω, φ y • u₀ y) = ∫ y in Ω, φ y • u₀' y :=
    integral_congr_ae (hu₀.mono fun y hy ↦ congr_arg (φ y • ·) hy)
  simpa only [hn, h0] using htend φ hφ

/-- Pointwise negation preserves weak-$*$ $L^\infty(\Omega; F)$ convergence. -/
theorem TendstoWeakStarLInf.neg {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    (h : TendstoWeakStarLInf Ω u u₀) : TendstoWeakStarLInf Ω (fun n y ↦ -u n y) (fun y ↦ -u₀ y) :=
  let ⟨hmeas, hmeas₀, ⟨M, hM⟩, htend⟩ := h
  ⟨fun n ↦ (hmeas n).neg, hmeas₀.neg, ⟨M, fun n ↦ by simpa only [norm_neg] using hM n⟩,
    fun φ hφ ↦ by simpa only [smul_neg, integral_neg] using (htend φ hφ).neg⟩

/-- Real scalar multiplication preserves weak-$*$ $L^\infty(\Omega; F)$ convergence. -/
theorem TendstoWeakStarLInf.smul {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    (h : TendstoWeakStarLInf Ω u u₀) (c : ℝ) :
    TendstoWeakStarLInf Ω (fun n y ↦ c • u n y) (fun y ↦ c • u₀ y) := by
  obtain ⟨hmeas, hmeas₀, ⟨M, hM⟩, htend⟩ := h
  refine ⟨fun n ↦ (hmeas n).const_smul c, hmeas₀.const_smul c, ⟨|c| * max M 0, fun n ↦ ?_⟩,
    fun φ hφ ↦ by simpa only [smul_comm _ c, integral_smul] using (htend φ hφ).const_smul c⟩
  filter_upwards [hM n] with y hy; rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (abs_nonneg c)

/-- Restriction of weak-$*$ $L^\infty(\Omega; F)$ convergence to a measurable subset. -/
theorem TendstoWeakStarLInf.mono {Ω Ω' : Set E} {u : ℕ → E → F} {u₀ : E → F}
    (h : TendstoWeakStarLInf Ω u u₀) (hsub : Ω' ⊆ Ω) (hmeas : MeasurableSet Ω') :
    TendstoWeakStarLInf Ω' u u₀ := by
  obtain ⟨hu_meas, hu₀_meas, ⟨M, hM⟩, htend⟩ := h
  have hle : volume.restrict Ω' ≤ volume.restrict Ω := Measure.restrict_mono hsub le_rfl
  have hrest : (volume.restrict Ω).restrict Ω' = volume.restrict Ω' := by
    rw [Measure.restrict_restrict hmeas, inter_eq_self_of_subset_left hsub]
  refine ⟨fun n ↦ (hu_meas n).mono_measure hle, hu₀_meas.mono_measure hle,
    ⟨M, fun n ↦ (hM n).filter_mono (ae_mono hle)⟩, fun φ hφ ↦ ?_⟩
  have hφ_ind : IntegrableOn (Ω'.indicator φ) Ω volume := by
    rw [IntegrableOn, integrable_indicator_iff hmeas]; simpa only [IntegrableOn, hrest] using hφ
  have h_eq : ∀ w : E → F, (∫ y in Ω, Ω'.indicator φ y • w y) = ∫ y in Ω', φ y • w y := fun w ↦ by
    rw [show (fun y ↦ Ω'.indicator φ y • w y) = Ω'.indicator (fun y ↦ φ y • w y) by
      ext y; by_cases hy : y ∈ Ω' <;> simp [hy], integral_indicator hmeas, hrest]
  simpa only [h_eq] using htend (Ω'.indicator φ) hφ_ind

/-- Pullback of weak-$*$ $L^\infty$ convergence along a volume-preserving measurable equivalence. -/
theorem TendstoWeakStarLInf.comp_measurePreserving {E' : Type*} [MeasureSpace E']
    {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F} (h : TendstoWeakStarLInf Ω u u₀)
    (e : E' ≃ᵐ E) (he : MeasurePreserving e volume volume) :
    TendstoWeakStarLInf (e ⁻¹' Ω) (fun n ↦ u n ∘ e) (u₀ ∘ e) := by
  obtain ⟨hu_meas, hu₀_meas, ⟨M, hM⟩, htend⟩ := h
  have heΩ := he.restrict_preimage_emb e.measurableEmbedding Ω
  refine ⟨fun n ↦ (hu_meas n).comp_quasiMeasurePreserving heΩ.quasiMeasurePreserving,
    hu₀_meas.comp_quasiMeasurePreserving heΩ.quasiMeasurePreserving,
    ⟨M, fun n ↦ heΩ.quasiMeasurePreserving.ae (hM n)⟩, fun φ' hφ' ↦ ?_⟩
  let φ : E → ℝ := φ' ∘ e.symm
  have hφ : IntegrableOn φ Ω volume := by
    rw [← he.integrableOn_comp_preimage e.measurableEmbedding]
    rwa [show φ ∘ e = φ' by ext x; simp [φ]]
  have hint_eq : ∀ w : E → F, (∫ x in e ⁻¹' Ω, φ' x • (w ∘ e) x) = ∫ y in Ω, φ y • w y := fun w ↦ by
    rw [show (fun x ↦ φ' x • (w ∘ e) x) = fun x ↦ (fun y ↦ φ y • w y) (e x) by ext x; simp [φ]]
    exact he.setIntegral_preimage_emb e.measurableEmbedding (fun y ↦ φ y • w y) Ω
  simpa only [hint_eq] using htend φ hφ

/-- Equivalence of weak-$*$ $L^\infty$ convergence under a volume-preserving equivalence. -/
theorem tendstoWeakStarLInf_comp_measurableEquiv_iff {E' : Type*} [MeasureSpace E']
    {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F} (e : E' ≃ᵐ E)
    (he : MeasurePreserving e volume volume) :
    TendstoWeakStarLInf (e ⁻¹' Ω) (fun n ↦ u n ∘ e) (u₀ ∘ e) ↔ TendstoWeakStarLInf Ω u u₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_measurePreserving e he⟩
  have hback := h.comp_measurePreserving e.symm (he.symm e)
  rwa [show e.symm ⁻¹' (e ⁻¹' Ω) = Ω by ext; simp, show (fun n ↦ (u n ∘ e) ∘ e.symm) = u by
    ext; simp, show (u₀ ∘ e) ∘ e.symm = u₀ by ext; simp] at hback
end WeakStarBasic

/-! ### 2. Closed Convex Stability, Norm Bounds, and Linear/Additive Permanence -/

section ClosedConvexStability

variable {E F : Type*} [MeasureSpace E] [SigmaFinite (volume (α := E))]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Closed convex stability of weak-$*$ $L^\infty(\Omega; F)$ limits. -/
theorem TendstoWeakStarLInf.ae_mem_of_isClosed_convex {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    {S : Set F} (h : TendstoWeakStarLInf Ω u u₀) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (huS : ∀ n : ℕ, ∀ᵐ y ∂volume.restrict Ω, u n y ∈ S) : ∀ᵐ y ∂volume.restrict Ω, u₀ y ∈ S := by
  obtain ⟨hu_meas, hu₀_meas, ⟨M, hM⟩, htend⟩ := h
  let μ : Measure E := volume.restrict Ω; let u₀_mk : E → F := hu₀_meas.mk u₀
  have hu₀_sm : StronglyMeasurable u₀_mk := hu₀_meas.stronglyMeasurable_mk
  have hu₀_ae : u₀ =ᵐ[μ] u₀_mk := hu₀_meas.ae_eq_mk
  suffices hmk : ∀ᵐ y ∂μ, u₀_mk y ∈ S by
    filter_upwards [hu₀_ae, hmk] with y hy hmem using hy.symm ▸ hmem
  choose ℓ c hℓS hcℓ using fun w : (Sᶜ : Set F) ↦
    geometric_hahn_banach_closed_point hS_conv hS_closed w.2
  let H : (Sᶜ : Set F) → Set F := fun w ↦ {v : F | c w < ℓ w v}
  have hH_union : (⋃ w : (Sᶜ : Set F), H w) = Sᶜ := by
    ext v; simp only [mem_iUnion, H, mem_ofPred_eq, mem_compl_iff]
    exact ⟨fun ⟨w, hw⟩ hvS ↦ (lt_trans (hℓS w v hvS) hw).false, fun hv ↦ ⟨⟨v, hv⟩, hcℓ ⟨v, hv⟩⟩⟩
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable H
    (fun w ↦ isOpen_lt continuous_const (ℓ w).continuous)
  have _ : Countable T := hT_cnt.to_subtype
  let B : (Sᶜ : Set F) → ℕ → ℕ → Set E := fun w R N ↦
    spanningSets μ R ∩ ({y : E | c w < ℓ w (u₀_mk y)} ∩ {y : E | ‖u₀_mk y‖ ≤ (N : ℝ)})
  have hB_zero : ∀ (w : (Sᶜ : Set F)) (R N : ℕ), μ (B w R N) = 0 := fun w R N ↦ by
    let B₀ : Set E := B w R N
    have hB₀_meas : MeasurableSet B₀ := (measurableSet_spanningSets μ R).inter
      ((((ℓ w).continuous.comp_stronglyMeasurable hu₀_sm).measurable measurableSet_Ioi).inter
        (hu₀_sm.norm.measurable measurableSet_Iic))
    have hB₀_lt : μ B₀ < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ R)
    let φ : E → ℝ := B₀.indicator (fun _ ↦ (1 : ℝ))
    have hφ_int : Integrable φ μ :=
      (integrable_indicator_iff hB₀_meas).mpr (integrableOn_const hB₀_lt.ne)
    have hφ_mk_int : Integrable (fun y ↦ φ y • u₀_mk y) μ := (hφ_int.norm.mul_const (N : ℝ)).mono'
      (hφ_int.aestronglyMeasurable.smul hu₀_sm.aestronglyMeasurable) (.of_forall fun y ↦ by
        by_cases hy : y ∈ B₀
        · simp only [φ, indicator_of_mem hy, one_smul, norm_one, one_mul]; exact hy.2.2
        · simp [φ, indicator_of_notMem hy])
    have hlin_int : ∀ {w₀ : E → F}, Integrable (fun y ↦ φ y • w₀ y) μ →
        (∫ y, φ y * (ℓ w (w₀ y) - c w) ∂μ) = ℓ w (∫ y in Ω, φ y • w₀ y) - ∫ y, φ y * c w ∂μ := by
      intro w₀ hw₀; rw [show (fun y ↦ φ y * (ℓ w (w₀ y) - c w)) = fun y ↦
        ℓ w (φ y • w₀ y) - φ y * c w by ext y; simp [mul_sub],
        integral_sub ((ℓ w).integrable_comp hw₀) (hφ_int.mul_const (c w)),
        (ℓ w).integral_comp_comm hw₀]
    have hsub_n : ∀ n : ℕ, (∫ y, φ y * (ℓ w (u n y) - c w) ∂μ) =
        ℓ w (∫ y in Ω, φ y • u n y) - ∫ y, φ y * c w ∂μ :=
      fun n ↦ hlin_int (integrable_smul_of_ae_norm_le hφ_int (hu_meas n) (hM n))
    have hsub_0 : (∫ y, φ y * (ℓ w (u₀_mk y) - c w) ∂μ) =
        ℓ w (∫ y in Ω, φ y • u₀ y) - ∫ y, φ y * c w ∂μ :=
      (integral_congr_ae (hu₀_ae.symm.mono fun y hy ↦ congr_arg (fun v ↦ φ y * (ℓ w v - c w))
        hy)).trans (hlin_int (hφ_mk_int.congr (hu₀_ae.symm.mono fun y hy ↦ congr_arg (φ y • ·) hy)))
    have hdiff_tend : Tendsto (fun n : ℕ ↦ ∫ y, φ y * (ℓ w (u n y) - c w) ∂μ) atTop
        (𝓝 (∫ y, φ y * (ℓ w (u₀_mk y) - c w) ∂μ)) := by
      simp only [hsub_n, hsub_0]
      exact (((ℓ w).continuous.tendsto _).comp (htend φ hφ_int)).sub tendsto_const_nhds
    have hlim_nonpos : ∫ y, φ y * (ℓ w (u₀_mk y) - c w) ∂μ ≤ 0 :=
      le_of_tendsto' hdiff_tend fun n ↦ integral_nonpos_of_ae ((huS n).mono fun y hyS ↦
        mul_nonpos_of_nonneg_of_nonpos (by by_cases hy : y ∈ B₀ <;> simp [φ, hy])
          (sub_nonpos.mpr (hℓS w (u n y) hyS).le))
    let g : E → ℝ := fun y ↦ φ y * (ℓ w (u₀_mk y) - c w)
    have hg_nonneg : 0 ≤ g := fun y ↦ by
      by_cases hy : y ∈ B₀
      · simpa [g, φ, hy] using hy.2.1.le
      · simp [g, φ, hy]
    have hg_int : Integrable g μ := (((ℓ w).integrable_comp hφ_mk_int).sub
      (hφ_int.mul_const (c w))).congr (.of_forall fun y ↦ by simp [g, mul_sub])
    have hg_supp : Function.support g = B₀ := by
      ext y; by_cases hy : y ∈ B₀
      · simpa [Function.mem_support, g, φ, hy] using (sub_pos.mpr hy.2.1).ne'
      · simp [Function.mem_support, g, φ, hy]
    by_contra hB₀_pos
    exact (not_lt_of_ge hlim_nonpos) ((integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr
      (hg_supp.symm ▸ pos_iff_ne_zero.mpr hB₀_pos))
  rw [ae_iff]; refine measure_mono_null (s := {y : E | u₀_mk y ∉ S})
    (t := ⋃ (w : T) (R : ℕ) (N : ℕ), B w.1 R N) (fun y hy ↦ ?_) ?_
  · have hy_mem : u₀_mk y ∈ ⋃ i ∈ T, H i := by rw [hT_eq, hH_union]; exact hy
    simp only [mem_iUnion] at hy_mem; obtain ⟨i, hiT, hw⟩ := hy_mem
    obtain ⟨R, hR⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ y)
    exact mem_iUnion.mpr ⟨⟨i, hiT⟩, mem_iUnion.mpr ⟨R, mem_iUnion.mpr
      ⟨⌈‖u₀_mk y‖⌉₊, hR, hw, Nat.le_ceil ‖u₀_mk y‖⟩⟩⟩
  · simp only [measure_iUnion_null_iff]; exact fun w R N ↦ hB_zero w.1 R N

/-- Weak-$*$ $L^\infty(\Omega; F)$ limits preserve uniform a.e. norm bounds. -/
theorem TendstoWeakStarLInf.ae_norm_le {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F} {M : ℝ}
    (h : TendstoWeakStarLInf Ω u u₀) (huM : ∀ n : ℕ, ∀ᵐ y ∂volume.restrict Ω, ‖u n y‖ ≤ M) :
    ∀ᵐ y ∂volume.restrict Ω, ‖u₀ y‖ ≤ M :=
  (h.ae_mem_of_isClosed_convex (S := Metric.closedBall (0 : F) M) Metric.isClosed_closedBall
    (convex_closedBall (0 : F) M) (fun n ↦ (huM n).mono fun _ hy ↦ by simpa using hy)).mono
    fun _ hy ↦ by simpa using hy

/-- Every weak-$*$ $L^\infty(\Omega; F)$ limit is essentially bounded on $\Omega$. -/
theorem TendstoWeakStarLInf.exists_ae_norm_le {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    (h : TendstoWeakStarLInf Ω u u₀) : ∃ M ≥ 0, ∀ᵐ y ∂volume.restrict Ω, ‖u₀ y‖ ≤ M :=
  let ⟨M₀, hM₀⟩ := h.2.2.1; ⟨max M₀ 0, le_max_right M₀ 0,
    h.ae_norm_le fun n ↦ (hM₀ n).mono fun _ hy ↦ hy.trans (le_max_left M₀ 0)⟩

/-- Scalar test functions $\varphi \in L^1(\Omega)$ multiplied against $u_n$ or $u_0$ are
integrable on $\Omega$. -/
theorem TendstoWeakStarLInf.integrableOn_smul {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    {φ : E → ℝ} (h : TendstoWeakStarLInf Ω u u₀) (hφ : IntegrableOn φ Ω volume) :
    (∀ n : ℕ, IntegrableOn (fun y ↦ φ y • u n y) Ω volume) ∧
      IntegrableOn (fun y ↦ φ y • u₀ y) Ω volume :=
  let ⟨_, _, hM₀⟩ := h.exists_ae_norm_le; let ⟨_, hM_seq⟩ := h.2.2.1
  ⟨fun n ↦ integrable_smul_of_ae_norm_le hφ (h.1 n) (hM_seq n),
    integrable_smul_of_ae_norm_le hφ h.2.1 hM₀⟩

/-- Locally finite volume implies weak-$*$ $L^\infty$ limits are locally integrable. -/
theorem TendstoWeakStarLInf.locallyIntegrableOn [TopologicalSpace E]
    [IsLocallyFiniteMeasure (volume (α := E))] {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    (h : TendstoWeakStarLInf Ω u u₀) : LocallyIntegrableOn u₀ Ω volume := by
  obtain ⟨M, _, hM₀⟩ := h.exists_ae_norm_le; intro x _
  obtain ⟨U, hU_nhds, hU_lt⟩ := (volume (α := E)).finiteAt_nhds x
  refine ⟨U ∩ Ω, inter_mem (nhdsWithin_le_nhds hU_nhds) self_mem_nhdsWithin, ?_⟩
  have hle : volume.restrict (U ∩ Ω) ≤ volume.restrict Ω :=
    Measure.restrict_mono inter_subset_right le_rfl
  have _ : IsFiniteMeasure (volume.restrict (U ∩ Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt hU_lt⟩
  exact (integrable_const M).mono' (h.2.1.mono_measure hle) (hM₀.filter_mono (ae_mono hle))

/-- Sublevel stability for continuous convex functions under weak-$*$ $L^\infty$ limits. -/
theorem TendstoWeakStarLInf.ae_le_of_convexOn {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    {G : F → ℝ} {c : ℝ} (h : TendstoWeakStarLInf Ω u u₀) (hG_cont : Continuous G)
    (hG_conv : ConvexOn ℝ univ G) (huG : ∀ n : ℕ, ∀ᵐ y ∂volume.restrict Ω, G (u n y) ≤ c) :
    ∀ᵐ y ∂volume.restrict Ω, G (u₀ y) ≤ c :=
  h.ae_mem_of_isClosed_convex (isClosed_le hG_cont continuous_const)
    (by simpa using hG_conv.convex_le c) huG

/-- Postcomposition with any continuous linear map preserves weak-$*$ $L^\infty$ convergence. -/
theorem TendstoWeakStarLInf.comp_clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F} (h : TendstoWeakStarLInf Ω u u₀) (L : F →L[ℝ] F') :
    TendstoWeakStarLInf Ω (fun n y ↦ L (u n y)) (fun y ↦ L (u₀ y)) := by
  obtain ⟨M, hM⟩ := h.2.2.1
  refine ⟨fun n ↦ L.continuous.comp_aestronglyMeasurable (h.1 n),
    L.continuous.comp_aestronglyMeasurable h.2.1, ⟨‖L‖ * max M 0, fun n ↦ ?_⟩, fun φ hφ ↦ ?_⟩
  · filter_upwards [hM n] with y hy using (L.le_opNorm (u n y)).trans
      (mul_le_mul_of_nonneg_left (hy.trans (le_max_left M 0)) (norm_nonneg L))
  · by_cases hF' : CompleteSpace F'
    · obtain ⟨h_int_n, h_int_0⟩ := h.integrableOn_smul hφ
      have hcomm_n : ∀ n : ℕ, (∫ y in Ω, φ y • L (u n y)) = L (∫ y in Ω, φ y • u n y) :=
        fun n ↦ by simp_rw [← L.map_smul]; exact L.integral_comp_comm (h_int_n n)
      have hcomm_0 : (∫ y in Ω, φ y • L (u₀ y)) = L (∫ y in Ω, φ y • u₀ y) := by
        simp_rw [← L.map_smul]; exact L.integral_comp_comm h_int_0
      simp only [hcomm_n, hcomm_0]; exact (L.continuous.tendsto _).comp (h.2.2.2 φ hφ)
    · simp only [integral_of_not_completeSpace hF']; exact tendsto_const_nhds

/-- Pointwise addition preserves weak-$*$ $L^\infty(\Omega; F)$ convergence. -/
theorem TendstoWeakStarLInf.add {Ω : Set E} {u v : ℕ → E → F} {u₀ v₀ : E → F}
    (hu : TendstoWeakStarLInf Ω u u₀) (hv : TendstoWeakStarLInf Ω v v₀) :
    TendstoWeakStarLInf Ω (fun n y ↦ u n y + v n y) (fun y ↦ u₀ y + v₀ y) := by
  obtain ⟨Mu, hMu⟩ := hu.2.2.1; obtain ⟨Mv, hMv⟩ := hv.2.2.1
  refine ⟨fun n ↦ (hu.1 n).add (hv.1 n), hu.2.1.add hv.2.1, ⟨Mu + Mv, fun n ↦ ?_⟩, fun φ hφ ↦ ?_⟩
  · filter_upwards [hMu n, hMv n] with y hyu hyv using (norm_add_le _ _).trans (add_le_add hyu hyv)
  · obtain ⟨hu_n, hu_0⟩ := hu.integrableOn_smul hφ; obtain ⟨hv_n, hv_0⟩ := hv.integrableOn_smul hφ
    have hadd_n : ∀ n : ℕ, (∫ y in Ω, φ y • (u n y + v n y)) =
        (∫ y in Ω, φ y • u n y) + ∫ y in Ω, φ y • v n y :=
      fun n ↦ by simp_rw [smul_add]; exact integral_add (hu_n n) (hv_n n)
    have hadd_0 : (∫ y in Ω, φ y • (u₀ y + v₀ y)) =
        (∫ y in Ω, φ y • u₀ y) + ∫ y in Ω, φ y • v₀ y := by
      simp_rw [smul_add]; exact integral_add hu_0 hv_0
    simpa only [hadd_n, hadd_0] using (hu.2.2.2 φ hφ).add (hv.2.2.2 φ hφ)

/-- Pointwise subtraction preserves weak-$*$ $L^\infty(\Omega; F)$ convergence. -/
theorem TendstoWeakStarLInf.sub {Ω : Set E} {u v : ℕ → E → F} {u₀ v₀ : E → F}
    (hu : TendstoWeakStarLInf Ω u u₀) (hv : TendstoWeakStarLInf Ω v v₀) :
    TendstoWeakStarLInf Ω (fun n y ↦ u n y - v n y) (fun y ↦ u₀ y - v₀ y) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Componentwise characterization of weak-$*$ $L^\infty(\Omega; F \times F')$ convergence. -/
theorem tendstoWeakStarLInf_prod_iff {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] {Ω : Set E} {u : ℕ → E → F} {u₀ : E → F}
    {v : ℕ → E → F'} {v₀ : E → F'} :
    TendstoWeakStarLInf Ω (fun n y ↦ (u n y, v n y)) (fun y ↦ (u₀ y, v₀ y)) ↔
      TendstoWeakStarLInf Ω u u₀ ∧ TendstoWeakStarLInf Ω v v₀ := by
  refine ⟨fun h ↦ ⟨h.comp_clm (ContinuousLinearMap.fst ℝ F F'),
    h.comp_clm (ContinuousLinearMap.snd ℝ F F')⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  simpa using (hu.comp_clm (ContinuousLinearMap.inl ℝ F F')).add
    (hv.comp_clm (ContinuousLinearMap.inr ℝ F F'))

end ClosedConvexStability

/-! ### 3. Oscillating Laminate Step and Plane-Wave Lamination -/

section LaminateStep

/-- The $1$-periodic zero-mean laminate step function $\chi_\lambda$ on $\mathbb{R}$. -/
def laminateStep (lam s : ℝ) : ℝ := if Int.fract s < lam then 1 - lam else -lam

theorem laminateStep_def (lam s : ℝ) :
    laminateStep lam s = if Int.fract s < lam then 1 - lam else -lam := by rfl

/-- The laminate step function `laminateStep lam` has period $1$. -/
theorem laminateStep_periodic (lam : ℝ) : Function.Periodic (laminateStep lam) 1 :=
  fun s ↦ by simp only [laminateStep_def, Int.fract_add_one]

/-- The laminate step function `laminateStep lam` is Borel measurable. -/
theorem measurable_laminateStep (lam : ℝ) : Measurable (laminateStep lam) :=
  Measurable.ite (measurable_fract measurableSet_Iio) measurable_const measurable_const

/-- Uniform bound $|\chi_\lambda(s)| \le 1$ when $\lambda \in [0, 1]$. -/
theorem abs_laminateStep_le {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    |laminateStep lam s| ≤ 1 := by
  rcases hlam with ⟨h0, h1⟩; rw [laminateStep_def]; split_ifs
  · rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  · rw [abs_neg, abs_of_nonneg h0]; exact h1

/-- Zero-mean identity $\int_0^1 \chi_\lambda(s)\,\mathrm{d}s = 0$ for $\lambda \in [0, 1]$. -/
theorem intervalIntegral_laminateStep_zero_one {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, laminateStep lam s = 0 := by
  rcases hlam with ⟨h0, h1⟩
  have hint_on : ∀ a b : ℝ, IntegrableOn (laminateStep lam) (Ioc a b) volume := fun _ _ ↦
    (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
      (measurable_laminateStep lam).aestronglyMeasurable (.of_forall fun s ↦ by
        simpa only [Real.norm_eq_abs] using abs_laminateStep_le ⟨h0, h1⟩ s)
  rw [← intervalIntegral.integral_add_adjacent_intervals ⟨hint_on 0 lam, hint_on lam 0⟩
    ⟨hint_on lam 1, hint_on 1 lam⟩]
  have h_left : ∫ s in (0 : ℝ)..lam, laminateStep lam s = lam * (1 - lam) := by
    rcases eq_or_lt_of_le h0 with rfl | _
    · simp
    · rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 1 - lam) (fun s hs ↦ by
          simp [laminateStep_def, Int.fract_eq_self.mpr ⟨hs.1.le, hs.2.trans_le h1⟩, hs.2]),
        setIntegral_const, Real.volume_real_Ioo, sub_zero, smul_eq_mul, max_eq_left h0]
  have h_right : ∫ s in lam..1, laminateStep lam s = (1 - lam) * (-lam) := by
    rcases eq_or_lt_of_le h1 with rfl | _
    · simp
    · rw [intervalIntegral.integral_of_le h1, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ -lam) (fun s hs ↦ by
          simp [laminateStep_def, Int.fract_eq_self.mpr ⟨h0.trans hs.1.le, hs.2⟩,
            not_lt_of_ge hs.1.le]),
        setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, max_eq_left (sub_nonneg.mpr h1)]
  rw [h_left, h_right]; ring

/-- Set-integral form $\int_{(0, 1]} \chi_\lambda(s)\,\mathrm{d}s = 0$ for $\lambda \in [0, 1]$. -/
theorem setIntegral_laminateStep_Ioc_zero_one {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    ∫ s in Ioc (0 : ℝ) 1, laminateStep lam s = 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_laminateStep_zero_one hlam
end LaminateStep

section LaminatePlaneWaveAlgebraic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Oscillating two-state laminate plane-wave sequence between $z_1$ and $z_2$. -/
def laminatePlaneWave [AddCommGroup F] [Module ℝ F] (z₁ z₂ : F) (lam : ℝ) (ξ : E) (n : ℕ) (y : E) :
    F := (lam • z₁ + (1 - lam) • z₂) + laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ) • (z₁ - z₂)

theorem laminatePlaneWave_def [AddCommGroup F] [Module ℝ F] (z₁ z₂ : F) (lam : ℝ) (ξ : E) :
    laminatePlaneWave z₁ z₂ lam ξ = fun (n : ℕ) (y : E) ↦
      (lam • z₁ + (1 - lam) • z₂) + laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ) • (z₁ - z₂) := by
  rfl

@[simp, grind =]
theorem laminatePlaneWave_apply [AddCommGroup F] [Module ℝ F] (z₁ z₂ : F) (lam : ℝ) (ξ : E)
    (n : ℕ) (y : E) : laminatePlaneWave z₁ z₂ lam ξ n y =
      (lam • z₁ + (1 - lam) • z₂) + laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ) • (z₁ - z₂) := by
  rfl

/-- Every term of `laminatePlaneWave` takes values strictly in $\{z_1, z_2\}$. -/
theorem laminatePlaneWave_mem_pair [AddCommGroup F] [Module ℝ F] (z₁ z₂ : F) (lam : ℝ) (ξ : E)
    (n : ℕ) (y : E) : laminatePlaneWave z₁ z₂ lam ξ n y ∈ ({z₁, z₂} : Set F) := by
  rw [laminatePlaneWave_apply, laminateStep_def]; split_ifs
  · left; module
  · right; rw [mem_singleton_iff]; module

/-- Pointwise norm bound $\|W_n(y)\| \le \max(\|z_1\|, \|z_2\|)$ for `laminatePlaneWave`. -/
theorem norm_laminatePlaneWave_le [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z₁ z₂ : F) (lam : ℝ) (ξ : E) (n : ℕ) (y : E) :
    ‖laminatePlaneWave z₁ z₂ lam ξ n y‖ ≤ max ‖z₁‖ ‖z₂‖ := by
  rcases laminatePlaneWave_mem_pair z₁ z₂ lam ξ n y with h | h
  · rw [h]; exact le_max_left ‖z₁‖ ‖z₂‖
  · rw [mem_singleton_iff.mp h]; exact le_max_right ‖z₁‖ ‖z₂‖

end LaminatePlaneWaveAlgebraic

section PlaneWaveAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Zero-mean periodic plane-wave Riemann--Lebesgue cancellation against $\psi \in L^1(E)$. -/
theorem tendsto_integral_mul_periodic_planeWave {g : ℝ → ℝ} {C : ℝ} {ξ : E} {ψ : E → ℝ}
    (hg_meas : Measurable g) (hg_per : Function.Periodic g 1)
    (hg_bdd : ∀ s : ℝ, |g s| ≤ C) (hg_zero : ∫ s in (0 : ℝ)..1, g s = 0)
    (hξ : ξ ≠ 0) (hψ : Integrable ψ volume) :
    Tendsto (fun n : ℕ ↦ ∫ y : E, ψ y * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) atTop (𝓝 0) := by
  let C' : ℝ := max C 1; have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hg_bdd' : ∀ s : ℝ, |g s| ≤ C' := fun s ↦ (hg_bdd s).trans (le_max_left C 1)
  have hξ_sq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  let v : ℕ → E := fun n ↦ (((n : ℝ) + 1) * ‖ξ‖ ^ 2)⁻¹ • ξ
  have hv_inner : ∀ (n : ℕ) (y : E) (t : ℝ),
      ((n : ℝ) + 1) * ⟪y + t • v n, ξ⟫_ℝ = ((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t := fun n y t ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_add]; congr 1; field_simp [hn_pos.ne', hξ_sq_pos.ne']
  have hv_tend : Tendsto (fun n : ℕ ↦ ‖v n‖) atTop (𝓝 0) := by
    have hv0 : Tendsto v atTop (𝓝 (0 : E)) := by
      simpa only [v, mul_inv_rev, mul_comm (‖ξ‖ ^ 2)⁻¹, smul_smul, one_div, zero_mul, zero_smul]
        using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ((‖ξ‖ ^ 2)⁻¹ • ξ)
    simpa only [norm_zero] using hv0.norm
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφ_supp, hφ_sub, hφ_cont, hφ_int⟩ :=
    hψ.exists_hasCompactSupport_integral_sub_le (half_pos (div_pos hε hC'_pos))
  obtain ⟨R, _, hR⟩ := hφ_supp.exists_pos_le_norm
  let K : Set E := Metric.closedBall (0 : E) (R + 1)
  have hK_lt : volume K < ⊤ := (isCompact_closedBall (0 : E) (R + 1)).measure_lt_top
  let Bvol : ℝ := volume.real K + 1
  have hBvol_pos : 0 < Bvol := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hη_pos : 0 < (ε / 2) / (C' * Bvol) := div_pos (half_pos hε) (mul_pos hC'_pos hBvol_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hφ_supp.uniformContinuous_of_continuous hφ_cont) ((ε / 2) / (C' * Bvol)) hη_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hv_tend.eventually (gt_mem_nhds hδ_pos)).and
    (hv_tend.eventually (ge_mem_nhds zero_lt_one)))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]; obtain ⟨hvn_δ, hvn_one⟩ := hN n hn
  have hg_mn : Measurable fun y : E ↦ g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ) :=
    hg_meas.comp ((continuous_const.mul (continuous_id.inner continuous_const)).measurable)
  let fg : E → ℝ := fun z ↦ φ z * g (((n : ℝ) + 1) * ⟪z, ξ⟫_ℝ)
  have hsplit : (∫ y : E, ψ y * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) =
      (∫ y : E, (ψ y - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) + ∫ y : E, fg y := by
    simp_rw [sub_mul]; rw [integral_sub (integrable_mul_of_abs_le hψ hg_mn (fun _ ↦ hg_bdd' _))
      (integrable_mul_of_abs_le hφ_int hg_mn (fun _ ↦ hg_bdd' _)), sub_add_cancel]
  have herr : ‖∫ y : E, (ψ y - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)‖ ≤ ε / 2 := by
    calc ‖∫ y : E, (ψ y - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)‖
        ≤ ∫ y : E, ‖(ψ y - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, ‖ψ y - φ y‖ * C' := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((hψ.sub hφ_int).norm.mul_const C') (.of_forall fun y ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hg_bdd' _) (norm_nonneg _))
      _ = (∫ y : E, ‖ψ y - φ y‖) * C' := integral_mul_const C' _
      _ ≤ (ε / C' / 2) * C' := mul_le_mul_of_nonneg_right hφ_sub hC'_pos.le
      _ = ε / 2 := by field_simp [hC'_pos.ne']
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hμI_one : μI.real univ = 1 := by simp [μI, Measure.real, Real.volume_Ioc]
  have hI_shift : ∀ t : ℝ, (∫ y : E, fg y) =
      ∫ y : E, φ (y + t • v n) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t) := fun t ↦ by
    rw [show (fun y : E ↦ φ (y + t • v n) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t)) =
      fun y : E ↦ fg (y + t • v n) by ext y; dsimp only [fg]; rw [hv_inner],
      integral_add_right_eq_self fg (t • v n)]
  let Fp : E × ℝ → ℝ := fun p ↦ φ p.1 * g (((n : ℝ) + 1) * ⟪p.1, ξ⟫_ℝ + p.2)
  have hFp_int : Integrable Fp (volume.prod μI) := integrable_mul_of_abs_le (hφ_int.comp_fst μI)
    (hg_meas.comp (((continuous_const.mul (continuous_fst.inner continuous_const)).add
      continuous_snd).measurable)) (fun _ ↦ hg_bdd' _)
  have h_double_zero : ∫ t, (∫ y : E, φ y * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t)) ∂μI = 0 := by
    rw [← integral_prod_symm Fp hFp_int, integral_prod Fp hFp_int]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    dsimp only [Fp, μI]; rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    have hper_shift : ∫ t in (0 : ℝ)..1, g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t) = 0 := by
      simp_rw [add_comm (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)]
      rw [intervalIntegral.integral_comp_add_right g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ), zero_add,
        add_comm (1 : ℝ), hg_per.intervalIntegral_add_eq (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ) 0, zero_add,
        hg_zero]
    rw [hper_shift, mul_zero]; rfl
  have hI_eq : (∫ y : E, fg y) =
      ∫ t, (∫ y : E, (φ (y + t • v n) - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t)) ∂μI := by
    have hconst : (∫ y : E, fg y) =
        ∫ t, (∫ y : E, φ (y + t • v n) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t)) ∂μI := by
      simp_rw [← hI_shift, integral_const, hμI_one, one_smul]
    have hint1 : Integrable (fun t : ℝ ↦
        ∫ y : E, φ (y + t • v n) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t)) μI := by
      simp_rw [← hI_shift]; exact integrable_const _
    rw [hconst, ← sub_zero (∫ t, _ ∂μI), ← h_double_zero,
      ← integral_sub hint1 hFp_int.integral_prod_right]
    refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only [Fp]
    have hg_m : Measurable fun y : E ↦ g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t) :=
      hg_meas.comp (((continuous_const.mul (continuous_id.inner continuous_const)).add
        continuous_const).measurable)
    rw [← integral_sub (integrable_mul_of_abs_le (hφ_int.comp_add_right (t • v n)) hg_m
      (fun _ ↦ hg_bdd' _)) (integrable_mul_of_abs_le hφ_int hg_m (fun _ ↦ hg_bdd' _))]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hinner_bd : ∀ᵐ t ∂μI,
      ‖∫ y : E, (φ (y + t • v n) - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t)‖ ≤
        C' * (((ε / 2) / (C' * Bvol)) * volume.real K) := by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine .of_forall fun t ht ↦ ?_
    have htv_le : ‖t • v n‖ ≤ ‖v n‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hsupp_K : ∀ y : E, y ∉ K →
        (φ (y + t • v n) - φ y) * g (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ + t) = 0 := fun y hyK ↦ by
      simp only [K, Metric.mem_closedBall, dist_zero_right, not_le] at hyK
      have htri := norm_sub_norm_le y (-(t • v n)); simp only [sub_neg_eq_add, norm_neg] at htri
      rw [hR y (by linarith), hR (y + t • v n) (by linarith [htv_le.trans hvn_one]),
        sub_self, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_K]
    refine (norm_setIntegral_le_of_norm_le_const_ae hK_lt (.of_forall fun y ↦ ?_)).trans
      (by rw [mul_assoc])
    rw [Real.norm_eq_abs, abs_mul, mul_comm C']
    have hd : dist (y + t • v n) y < δ := by simpa [dist_eq_norm] using htv_le.trans_lt hvn_δ
    exact mul_le_mul (Real.dist_eq _ _ ▸ (hδ hd).le) (hg_bdd' _) (abs_nonneg _) hη_pos.le
  have hφ_lt : ‖∫ y : E, fg y‖ < ε / 2 := by
    rw [hI_eq]; refine lt_of_le_of_lt
      (by simpa only [hμI_one, mul_one] using norm_integral_le_of_norm_le_const hinner_bd) ?_
    calc C' * (((ε / 2) / (C' * Bvol)) * volume.real K)
        < C' * (((ε / 2) / (C' * Bvol)) * Bvol) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (lt_add_one _) hη_pos) hC'_pos
      _ = ε / 2 := by field_simp [hC'_pos.ne', hBvol_pos.ne']
  rw [hsplit]; exact (norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt herr hφ_lt).trans_eq (add_halves ε))

/-- For measurable $\Omega \subseteq E$, $\lambda \in [0, 1]$, and $\xi \neq 0$, `laminatePlaneWave`
converges weakly-$*$ in $L^\infty(\Omega; F)$ to $\lambda z_1 + (1 - \lambda) z_2$. -/
theorem tendstoWeakStarLInf_laminatePlaneWave {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : MeasurableSet Ω) (z₁ z₂ : F) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1)
    {ξ : E} (hξ : ξ ≠ 0) : TendstoWeakStarLInf Ω (laminatePlaneWave z₁ z₂ lam ξ)
      (fun _ ↦ lam • z₁ + (1 - lam) • z₂) := by
  let c₀ : F := lam • z₁ + (1 - lam) • z₂
  have hstep_meas : ∀ n : ℕ, Measurable fun y : E ↦ laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ) :=
    fun _ ↦ (measurable_laminateStep lam).comp
      ((continuous_const.mul (continuous_id.inner continuous_const)).measurable)
  refine ⟨fun n ↦ aestronglyMeasurable_const.add
      ((hstep_meas n).aestronglyMeasurable.smul_const (z₁ - z₂)), aestronglyMeasurable_const,
    ⟨max ‖z₁‖ ‖z₂‖, fun n ↦ .of_forall fun y ↦ norm_laminatePlaneWave_le z₁ z₂ lam ξ n y⟩,
    fun φ hφ ↦ ?_⟩
  by_cases hF : CompleteSpace F
  · have hscalar := tendsto_integral_mul_periodic_planeWave (measurable_laminateStep lam)
      (laminateStep_periodic lam) (abs_laminateStep_le hlam)
      (intervalIntegral_laminateStep_zero_one hlam) hξ ((integrable_indicator_iff hΩ).mpr hφ)
    have hdecomp : ∀ n : ℕ, (∫ y in Ω, φ y • laminatePlaneWave z₁ z₂ lam ξ n y) =
        (∫ y in Ω, φ y • c₀) + (∫ y : E, Ω.indicator φ y *
          laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) • (z₁ - z₂) := fun n ↦ by
      have hprod_int :=
        integrable_mul_of_abs_le hφ (hstep_meas n) (fun _ ↦ abs_laminateStep_le hlam _)
      rw [show (fun y : E ↦ φ y • laminatePlaneWave z₁ z₂ lam ξ n y) = fun y : E ↦
          φ y • c₀ + (φ y * laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) • (z₁ - z₂) by
            ext y; simp only [laminatePlaneWave_apply, smul_add, mul_smul, c₀],
        integral_add (hφ.smul_const c₀) (hprod_int.smul_const (z₁ - z₂)),
        integral_smul_const _ (z₁ - z₂)]; congr 2
      rw [show (fun y : E ↦ Ω.indicator φ y * laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) =
          Ω.indicator (fun y : E ↦ φ y * laminateStep lam (((n : ℝ) + 1) * ⟪y, ξ⟫_ℝ)) by
            ext y; by_cases hy : y ∈ Ω <;> simp [hy], integral_indicator hΩ]
    simpa only [hdecomp, zero_smul, add_zero] using
      tendsto_const_nhds.add (hscalar.smul_const (z₁ - z₂))
  · simp only [integral_of_not_completeSpace hF]; exact tendsto_const_nhds

/-- Distributional annihilation of directional derivatives orthogonal to a plane-wave covector. -/
theorem integral_planeWave_fderiv_eq_zero {g : ℝ → ℝ} {C : ℝ} {ξ w : E} {ψ : E → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ s : ℝ, |g s| ≤ C)
    (hwξ : ⟪w, ξ⟫_ℝ = 0) (hψ_diff : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ y : E, g ⟪y, ξ⟫_ℝ * fderiv ℝ ψ y w = 0 := by
  let C' : ℝ := max C 0
  have hg_bdd' : ∀ s : ℝ, |g s| ≤ C' := fun s ↦ (hg_bdd s).trans (le_max_left C 0)
  have hg_comp_meas : Measurable fun y : E ↦ g ⟪y, ξ⟫_ℝ :=
    hg_meas.comp (continuous_id.inner continuous_const).measurable
  have hdψ_cont : Continuous fun z : E ↦ fderiv ℝ ψ z w :=
    (hψ_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψ_supp : HasCompactSupport fun z : E ↦ fderiv ℝ ψ z w :=
    HasCompactSupport.intro hψ_supp fun z hz ↦ by
      have hf0 : HasFDerivAt ψ (0 : E →L[ℝ] ℝ) z :=
        (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
      simp [hf0.fderiv]
  obtain ⟨R, _, hR⟩ := hdψ_supp.exists_pos_le_norm
  obtain ⟨M, hM⟩ := hdψ_supp.exists_bound_of_continuous hdψ_cont
  let K : Set E := Metric.closedBall (0 : E) (R + ‖w‖)
  let bound : E → ℝ := K.indicator (fun _ ↦ C' * M)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (isCompact_closedBall (0 : E) (R + ‖w‖)).measure_lt_top.ne)
  let F : ℝ → E → ℝ := fun s y ↦ g ⟪y, ξ⟫_ℝ * ψ (y + s • w)
  let F' : ℝ → E → ℝ := fun s y ↦ g ⟪y, ξ⟫_ℝ * fderiv ℝ ψ (y + s • w) w
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) volume := .of_forall fun s ↦
    (hg_comp_meas.mul (hψ_diff.continuous.comp
      (continuous_id.add continuous_const)).measurable).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    simpa [F, mul_comm] using integrable_mul_of_abs_le
      (hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp) hg_comp_meas (fun _ ↦ hg_bdd' _)
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    rw [show F' 0 = fun y ↦ g ⟪y, ξ⟫_ℝ * fderiv ℝ ψ y w by ext y; simp [F']]
    exact (hg_comp_meas.mul hdψ_cont.measurable).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂(volume : Measure E), ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖F' s y‖ ≤ bound y := .of_forall fun y s hs ↦ by
    have hs_abs : |s| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hs
    by_cases hyK : y ∈ K
    · simp only [F', bound, indicator_of_mem hyK, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg_bdd' _) (Real.norm_eq_abs _ ▸ hM (y + s • w))
        (abs_nonneg _) (le_max_right C 0)
    · have hy_out : R + ‖w‖ < ‖y‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hyK
      have hsw_le : ‖s • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg w) hs_abs.le
      have htri := norm_sub_norm_le y (-(s • w)); simp only [sub_neg_eq_add, norm_neg] at htri
      simp [F', bound, hyK, hR (y + s • w) (by linarith)]
  have h_diff : ∀ᵐ y ∂(volume : Measure E), ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (F · y) (F' s y) s := .of_forall fun y s _ ↦
    ((hψ_diff.differentiable one_ne_zero (y + s • w)).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const w).const_add y)).const_mul (g ⟪y, ξ⟫_ℝ)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF0_int hF'0_meas h_bound hbound_int h_diff
  have hconst_int : ∀ s : ℝ, (∫ y : E, F s y) = ∫ y : E, F 0 y := fun s ↦ by
    rw [show F s = fun y : E ↦ F 0 (y + s • w) by ext y; simp [F, inner_add_left,
      real_inner_smul_left, hwξ], integral_add_right_eq_self (F 0) (s • w)]
  have hderiv_zero : HasDerivAt (fun s : ℝ ↦ ∫ y : E, F s y) 0 0 := by
    simp_rw [hconst_int]; exact hasDerivAt_const (0 : ℝ) (∫ y : E, F 0 y)
  simpa only [F', zero_smul, add_zero] using hderiv_int.unique hderiv_zero

/-- Smooth ($C^\infty$) specialization of `integral_planeWave_fderiv_eq_zero`. -/
theorem integral_planeWave_fderiv_eq_zero_of_smooth {g : ℝ → ℝ} {C : ℝ} {ξ w : E} {ψ : E → ℝ}
    (hg_meas : Measurable g) (hg_bdd : ∀ s : ℝ, |g s| ≤ C)
    (hwξ : ⟪w, ξ⟫_ℝ = 0) (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ y : E, g ⟪y, ξ⟫_ℝ * fderiv ℝ ψ y w = 0 :=
  integral_planeWave_fderiv_eq_zero hg_meas hg_bdd hwξ (hψ_smooth.of_le (by simp)) hψ_supp

end PlaneWaveAnalysis

/-! ### 4. Hypothesis-Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness of convexity in `TendstoWeakStarLInf.ae_mem_of_isClosed_convex` on $\{1, -1\}$. -/
theorem not_ae_mem_pair_of_tendstoWeakStarLInf_laminatePlaneWave :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let ξ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let W := laminatePlaneWave (1 : ℝ) (-1 : ℝ) (2⁻¹ : ℝ) ξ
    IsClosed ({(1 : ℝ), -1} : Set ℝ) ∧
      (∀ (n : ℕ) (y : EuclideanSpace ℝ (Fin 1)), W n y ∈ ({(1 : ℝ), -1} : Set ℝ)) ∧
      TendstoWeakStarLInf Ω W (fun _ ↦ 0) ∧
      ¬ (∀ᵐ _ ∂volume.restrict Ω, (0 : ℝ) ∈ ({(1 : ℝ), -1} : Set ℝ)) := by
  intro Ω ξ W; have hξ : ξ ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [ξ] at h1
  refine ⟨((finite_singleton (-1 : ℝ)).insert 1).isClosed,
    fun n y ↦ laminatePlaneWave_mem_pair 1 (-1) (2⁻¹ : ℝ) ξ n y, ?_, ?_⟩
  · have hconv := tendstoWeakStarLInf_laminatePlaneWave (Ω := Ω) Metric.isOpen_ball.measurableSet
      (1 : ℝ) (-1 : ℝ) (⟨by norm_num, by norm_num⟩ : (2⁻¹ : ℝ) ∈ Icc 0 1) hξ
    simpa only [show (2⁻¹ : ℝ) • (1 : ℝ) + (1 - (2⁻¹ : ℝ)) • (-1 : ℝ) = 0 by norm_num] using hconv
  · intro hae
    have hfalse : ∀ᵐ _ ∂volume.restrict Ω, False := hae.mono fun _ hy ↦
      (by norm_num : (0 : ℝ) ∉ ({(1 : ℝ), -1} : Set ℝ)) hy
    rw [ae_iff] at hfalse; exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1))
      zero_lt_one).ne' (by simpa [Measure.restrict_apply_univ] using hfalse)

/-- Sharpness of $\xi \neq 0$ in `tendstoWeakStarLInf_laminatePlaneWave` at $\xi = 0$. -/
theorem not_tendstoWeakStarLInf_laminatePlaneWave_zero_covector :
    ¬ TendstoWeakStarLInf (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (laminatePlaneWave (1 : ℝ) (-1 : ℝ) (2⁻¹ : ℝ) 0) (fun _ ↦ 0) := by
  intro h; have hΩ_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hΩ_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top
  have htend := h.2.2.2 (fun _ ↦ 1) (integrableOn_const hΩ_lt.ne)
  have hval : ∀ (n : ℕ) (y : EuclideanSpace ℝ (Fin 1)),
      laminatePlaneWave (1 : ℝ) (-1 : ℝ) (2⁻¹ : ℝ) 0 n y = 1 := fun n y ↦ by
    rw [laminatePlaneWave_apply, laminateStep_def, inner_zero_right, mul_zero, Int.fract_zero]
    norm_num
  have hint_n : (fun n : ℕ ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
      (1 : ℝ) • laminatePlaneWave (1 : ℝ) (-1 : ℝ) (2⁻¹ : ℝ) 0 n y) =
        fun _ ↦ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    ext n; simp_rw [hval n, one_smul, setIntegral_const, smul_eq_mul, mul_one]
  rw [hint_n, show (∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
    (1 : ℝ) • (0 : ℝ)) = 0 by simp] at htend
  have hreal_zero := tendsto_nhds_unique tendsto_const_nhds htend; rw [Measure.real] at hreal_zero
  exact (ENNReal.toReal_pos hΩ_pos.ne' hΩ_lt.ne).ne' hreal_zero
end Witnesses
end PaperLib.CompensatedCompactness
end
