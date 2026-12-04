module

public import PaperLib.Analysis.PDE.Vlasov.MagneticCharacteristics
public import PaperLib.Analysis.PDE.Vlasov.StochasticCycles
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Magnetic Phase-Space and Boundary Change of Variables

Boundary-to-boundary and phase-space change-of-variables formulas for three-dimensional kinetic
transport under a constant vertical magnetic field `B = (0, 0, B₃)` and downward gravity
`(0, 0, -g)` in `𝕋² × (0, ∞)`.

## Main declarations

- Coordinate equivalences and continuity: `KineticTransport.bdryTimeToVel3`,
  `KineticTransport.measurePreserving_bdryTimeToVel3`,
  `KineticTransport.continuous_magBackwardExitTime`,
  `KineticTransport.continuous_magForwardExitTime`.
- Boundary-to-boundary COV: `KineticTransport.magBdryCOV_outgoing_lintegral`,
  `KineticTransport.magBdryCOV_incoming_lintegral`, `KineticTransport.magBdryCOV_outgoing_integral`,
  `KineticTransport.magBdryCOV_incoming_integral`.
- Phase-space COV: `KineticTransport.magBackwardCOV_lintegral`,
  `KineticTransport.magBackwardCOV_integral`, `KineticTransport.magForwardCOV_lintegral`,
  `KineticTransport.magForwardCOV_integral`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Real

namespace KineticTransport

/-! ### 1. Measure-Preserving Coordinate Equivalences and Auxiliary Lemmas -/

/-- Canonical continuous linear equivalence identifying `(Fin 2 → ℝ) × ℝ` with `Vel3`. -/
public noncomputable def bdryTimeToVel3 : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] Vel3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.2]
      invFun := fun v ↦ (fun i : Fin 2 ↦ v ⟨i.1, by omega⟩, v 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl }

/-- Definitional characterization of `bdryTimeToVel3`. -/
theorem bdryTimeToVel3_def :
    (bdryTimeToVel3 : ((Fin 2 → ℝ) × ℝ) → Vel3) = fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.2] := by
  rfl

@[simp] theorem bdryTimeToVel3_apply (p : (Fin 2 → ℝ) × ℝ) (i : Fin 3) :
    bdryTimeToVel3 p i = (![p.1 0, p.1 1, p.2] : Fin 3 → ℝ) i := by rfl

@[simp] theorem bdryTimeToVel3_symm_fst (v : Vel3) (i : Fin 2) :
    (bdryTimeToVel3.symm v).1 i = v ⟨i.1, by omega⟩ := by rfl

@[simp] theorem bdryTimeToVel3_symm_snd (v : Vel3) : (bdryTimeToVel3.symm v).2 = v 2 := by rfl

/-- `bdryTimeToVel3 : ((Fin 2 → ℝ) × ℝ) ≃L[ℝ] Vel3` preserves Lebesgue measure. -/
theorem measurePreserving_bdryTimeToVel3 : MeasurePreserving bdryTimeToVel3 volume volume := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.comp
      (Measure.measurePreserving_swap (μ := (volume : Measure (Fin 2 → ℝ))) (ν := volume)))
  convert h using 1; ext p i; fin_cases i <;> rfl

private noncomputable def vel3ToProdEquiv : Vel3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.finTwoArrow.prodCongr (MeasurableEquiv.refl ℝ)))

private theorem measurePreserving_vel3ToProdEquiv :
    MeasurePreserving vel3ToProdEquiv volume volume :=
  ((volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id volume)).comp
    (Measure.measurePreserving_swap.comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))))

private theorem vel3ToProdEquiv_apply (v : Vel3) : vel3ToProdEquiv v = ((v 0, v 1), v 2) := rfl

private theorem vel3ToProdEquiv_symm_apply (p : (ℝ × ℝ) × ℝ) :
    vel3ToProdEquiv.symm p = WithLp.toLp 2 ![p.1.1, p.1.2, p.2] := by
  apply vel3ToProdEquiv.injective; simp [vel3ToProdEquiv_apply]

private noncomputable def reflVertVelCLM : Vel3 →L[ℝ] Vel3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, -v 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

private theorem magBackwardExitTime_reflVert (g : ℝ) (v : Vel3) :
    magBackwardExitTime g 0 (reflVertVelCLM v) = magForwardExitTime g 0 v := by
  rw [magBackwardExitTime_apply, magForwardExitTime_apply]; simp [reflVertVelCLM]

private noncomputable def reflVertVelEquiv : Vel3 ≃ᵐ Vel3 :=
  { toFun := reflVertVelCLM, invFun := reflVertVelCLM,
    left_inv := fun _ ↦ by ext i; fin_cases i <;> simp [reflVertVelCLM],
    right_inv := fun _ ↦ by ext i; fin_cases i <;> simp [reflVertVelCLM],
    measurable_toFun := reflVertVelCLM.continuous.measurable,
    measurable_invFun := reflVertVelCLM.continuous.measurable }

private theorem measurePreserving_reflVertVelEquiv :
    MeasurePreserving reflVertVelEquiv volume volume := by
  have h := measurePreserving_vel3ToProdEquiv.symm.comp
    (((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      measurePreserving_vel3ToProdEquiv)
  convert h using 1; ext v i
  change reflVertVelCLM v i = (vel3ToProdEquiv.symm ((v 0, v 1), -v 2)) i
  rw [vel3ToProdEquiv_symm_apply]; fin_cases i <;> rfl

private noncomputable def lin2DCLM (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }

private noncomputable def rot2D (θ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  lin2DCLM (Real.cos θ) (Real.sin θ) (-Real.sin θ) (Real.cos θ)

private theorem det_lin2DCLM (a b c d : ℝ) : (lin2DCLM a b c d).det = a * d - b * c := by
  let b2 := (Module.Basis.singleton (Fin 1) ℝ).prod (Module.Basis.singleton (Fin 1) ℝ)
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := fun s ↦ match s with | .inl _ => 0 | .inr _ => 1
      invFun := fun i ↦ if i = 0 then .inl 0 else .inr 0
      left_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  change LinearMap.det (lin2DCLM a b c d : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = a * d - b * c
  rw [← LinearMap.det_toMatrix b2, ← Matrix.det_reindex_self e,
    show Matrix.reindex e e (LinearMap.toMatrix b2 b2
      (lin2DCLM a b c d : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = !![a, b; c, d] by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e, b2, lin2DCLM, LinearMap.toMatrix_apply], Matrix.det_fin_two]; simp

private theorem measurePreserving_rot2D (θ : ℝ) : MeasurePreserving (rot2D θ) volume volume := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hdet : LinearMap.det (rot2D θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    change (rot2D θ).det = 1; rw [rot2D, det_lin2DCLM]; nlinarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨(rot2D θ).continuous.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply (rot2D θ).continuous.measurable hs]
  change volume ((rot2D θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact one_ne_zero) s, hdet]; simp

private theorem magCharVel_vel3ToProd (g B₃ t s w : ℝ) (vh : ℝ × ℝ) :
    magCharVel g B₃ t (t + s) (vel3ToProdEquiv.symm (vh, w)) =
      vel3ToProdEquiv.symm (rot2D (B₃ * (-s)) vh, w + g * s) := by
  have hdt : t - (t + s) = -s := by ring
  ext i; fin_cases i <;>
    (change magCharVel g B₃ t (t + s) _ _ = _; rw [magCharVel_apply, hdt]
     simp [vel3ToProdEquiv_symm_apply, rot2D, lin2DCLM]) <;> ring

private theorem measurableSet_sub_Ioo {α : Type*} [MeasurableSpace α]
    {B : Set α} (hB : MeasurableSet B) {τ : α → ℝ} (hτ : Measurable τ) :
    MeasurableSet {p : α × ℝ | p.1 ∈ B ∧ p.2 ∈ Set.Ioo 0 (τ p.1)} := by
  rw [show {p : α × ℝ | p.1 ∈ B ∧ p.2 ∈ Set.Ioo 0 (τ p.1)} =
    ((B ×ˢ (Set.univ : Set ℝ)) ∩ {p | 0 < p.2}) ∩ {p | p.2 < τ p.1} by
      ext p; simp [Set.mem_Ioo, and_assoc]]
  exact ((hB.prod MeasurableSet.univ).inter
    (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_lt measurable_snd (hτ.comp measurable_fst))

private theorem setLIntegral_sub_Ioo {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : Set α} (hB : MeasurableSet B) {τ : α → ℝ} (hτ : Measurable τ)
    {F : α × ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ p in {p : α × ℝ | p.1 ∈ B ∧ p.2 ∈ Set.Ioo 0 (τ p.1)}, F p ∂(μ.prod volume) =
      ∫⁻ a in B, (∫⁻ s in Set.Ioo 0 (τ a), F (a, s)) ∂μ := by
  let E := {p : α × ℝ | p.1 ∈ B ∧ p.2 ∈ Set.Ioo 0 (τ p.1)}
  have hE := measurableSet_sub_Ioo hB hτ
  rw [← lintegral_indicator hE, lintegral_prod _ (hF.indicator hE).aemeasurable,
    ← lintegral_indicator hB]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ B
  · simp only [Set.indicator_of_mem ha, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioo 0 (τ a)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (a, s) ∈ E from ⟨ha, hs⟩)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (a, s) ∉ E from fun h ↦ hs h.2)]
  · simp only [Set.indicator_of_notMem ha]
    rw [show (fun s : ℝ ↦ E.indicator F (a, s)) = fun _ ↦ 0 by ext s; simp [E, ha], lintegral_zero]

private theorem measurable_setLIntegral_Ioo {α : Type*} [MeasurableSpace α]
    {τ : α → ℝ} (hτ : Measurable τ) {g : α → ℝ → ENNReal}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun a ↦ ∫⁻ s in Set.Ioo 0 (τ a), g a s) := by
  let E : Set (α × ℝ) := {p | p.1 ∈ (Set.univ : Set α) ∧ p.2 ∈ Set.Ioo 0 (τ p.1)}
  have hG : Measurable (fun p : α × ℝ ↦ (Set.Ioo 0 (τ p.1)).indicator (g p.1) p.2) := by
    rw [show (fun p : α × ℝ ↦ (Set.Ioo 0 (τ p.1)).indicator (g p.1) p.2) =
      E.indicator (Function.uncurry g) by
      ext p; by_cases h : p.2 ∈ Set.Ioo 0 (τ p.1)
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ E from ⟨trivial, h⟩)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show p ∉ E from fun hp ↦ h hp.2)]]
    exact hg.indicator (measurableSet_sub_Ioo MeasurableSet.univ hτ)
  rw [show (fun a ↦ ∫⁻ s in Set.Ioo 0 (τ a), g a s) =
    fun a ↦ ∫⁻ s : ℝ, (Set.Ioo 0 (τ a)).indicator (g a) s by
      ext a; rw [← lintegral_indicator measurableSet_Ioo]]
  exact Measurable.lintegral_prod_right' hG

private theorem integral_mul_of_lintegral_cov {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {S : Set α} (hS : MeasurableSet S)
    {Φ : α → β} (hΦ : Measurable Φ) {w : α → ℝ} (hw : Measurable w) (hw_nn : ∀ a, 0 ≤ w a)
    (hcov : ∀ {h : β → ENNReal}, Measurable h →
      ∫⁻ a in S, h (Φ a) * ENNReal.ofReal (w a) ∂μ = ∫⁻ b, h b ∂ν)
    {f : β → ℝ} (hf : Integrable f ν) :
    IntegrableOn (fun a ↦ f (Φ a) * w a) S μ ∧ ∫ a in S, f (Φ a) * w a ∂μ = ∫ b, f b ∂ν := by
  have hwm : Measurable (fun a ↦ ENNReal.ofReal (w a)) := ENNReal.measurable_ofReal.comp hw
  have hfin : ∀ᵐ a ∂(μ.restrict S), ENNReal.ofReal (w a) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmap : Measure.map Φ ((μ.restrict S).withDensity fun a ↦ ENNReal.ofReal (w a)) = ν := by
    ext s hs
    rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), ← lintegral_indicator (hΦ hs),
      show ∫⁻ a in S, (Φ ⁻¹' s).indicator (fun a ↦ ENNReal.ofReal (w a)) a ∂μ =
        ∫⁻ a in S, s.indicator (fun _ ↦ (1 : ENNReal)) (Φ a) * ENNReal.ofReal (w a) ∂μ from
        setLIntegral_congr_fun hS fun a _ ↦ by by_cases h : Φ a ∈ s <;> simp [h],
      hcov (measurable_const.indicator hs), lintegral_indicator hs, setLIntegral_one]
  refine ⟨((integrable_withDensity_iff hwm hfin).mp
      ((integrable_map_measure (hmap.symm ▸ hf.aestronglyMeasurable) hΦ.aemeasurable).mp
        (hmap.symm ▸ hf))).congr (Filter.Eventually.of_forall fun a ↦ by
      dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (hw_nn a)]), ?_⟩
  rw [← hmap, integral_map hΦ.aemeasurable (hmap.symm ▸ hf.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul hwm hfin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nn a), mul_comm])

/-- Joint continuity of the magnetic backward exit time `magBackwardExitTime g` in `(x₃, v)`. -/
theorem continuous_magBackwardExitTime (g : ℝ) :
    Continuous (fun p : ℝ × Vel3 ↦ magBackwardExitTime g p.1 p.2) := by
  have : Continuous (fun p : ℝ × Vel3 ↦ p.2 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd
  rw [show (fun p : ℝ × Vel3 ↦ magBackwardExitTime g p.1 p.2) =
    fun p ↦ (-p.2 2 + Real.sqrt (p.2 2 ^ 2 + 2 * g * p.1)) / g by
      ext p; exact magBackwardExitTime_apply g p.1 p.2]; fun_prop

/-- Joint continuity of the magnetic forward exit time `magForwardExitTime g` in `(x₃, v)`. -/
theorem continuous_magForwardExitTime (g : ℝ) :
    Continuous (fun p : ℝ × Vel3 ↦ magForwardExitTime g p.1 p.2) := by
  have : Continuous (fun p : ℝ × Vel3 ↦ p.2 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd
  rw [show (fun p : ℝ × Vel3 ↦ magForwardExitTime g p.1 p.2) =
    fun p ↦ (p.2 2 + Real.sqrt (p.2 2 ^ 2 + 2 * g * p.1)) / g by
      ext p; exact magForwardExitTime_apply g p.1 p.2]; fun_prop

private theorem measurable_abs_inner_outwardNormal3 :
    Measurable (fun v : Vel3 ↦ |inner ℝ outwardNormal3 v|) := by
  rw [show (fun v : Vel3 ↦ |inner ℝ outwardNormal3 v|) = fun v ↦ |-v 2| by
    ext v; simp [inner_outwardNormal3]]
  exact (continuous_abs.comp (EuclideanSpace.proj (2 : Fin 3)).continuous.neg).measurable

private theorem measurable_magXb_bdry (g B₃ : ℝ) :
    Measurable (fun p : PeriodicBoundary × Vel3 ↦ magXb g B₃ (p.1, 0) p.2) := by
  rw [show (fun p : PeriodicBoundary × Vel3 ↦ magXb g B₃ (p.1, 0) p.2) =
    fun p ↦ (magCharPosHS g B₃ (-magBackwardExitTime g 0 p.2) 0 (p.1, 0) p.2).1 by
      ext p : 1; exact magXb_apply g B₃ (p.1, 0) p.2]
  exact measurable_fst.comp ((measurable_magCharPosHS g B₃).comp
    ((((continuous_magBackwardExitTime g).measurable.comp
      (measurable_const.prodMk measurable_snd)).neg.prodMk measurable_const).prodMk
      ((measurable_fst.prodMk (measurable_const (a := (0 : ℝ)))).prodMk measurable_snd)))

private theorem measurable_magXf_bdry (g B₃ : ℝ) :
    Measurable (fun p : PeriodicBoundary × Vel3 ↦ magXf g B₃ (p.1, 0) p.2) := by
  rw [show (fun p : PeriodicBoundary × Vel3 ↦ magXf g B₃ (p.1, 0) p.2) =
    fun p ↦ (magCharPosHS g B₃ (magForwardExitTime g 0 p.2) 0 (p.1, 0) p.2).1 by
      ext p : 1; exact magXf_apply g B₃ (p.1, 0) p.2]
  exact measurable_fst.comp ((measurable_magCharPosHS g B₃).comp
    ((((continuous_magForwardExitTime g).measurable.comp
      (measurable_const.prodMk measurable_snd)).prodMk measurable_const).prodMk
      ((measurable_fst.prodMk (measurable_const (a := (0 : ℝ)))).prodMk measurable_snd)))

private theorem measurable_magVb_bdry (g B₃ : ℝ) : Measurable (fun v : Vel3 ↦ magVb g B₃ 0 v) := by
  rw [show (fun v : Vel3 ↦ magVb g B₃ 0 v) =
    fun v ↦ magCharVel g B₃ (-magBackwardExitTime g 0 v) 0 v by
      ext v i; exact magVb_apply g B₃ 0 v i]
  exact (continuous_magCharVel g B₃).measurable.comp
    ((((continuous_magBackwardExitTime g).measurable.comp
      (measurable_const.prodMk measurable_id)).neg.prodMk measurable_const).prodMk measurable_id)

private theorem measurable_magVf_bdry (g B₃ : ℝ) : Measurable (fun v : Vel3 ↦ magVf g B₃ 0 v) := by
  rw [show (fun v : Vel3 ↦ magVf g B₃ 0 v) =
    fun v ↦ magCharVel g B₃ (magForwardExitTime g 0 v) 0 v by
      ext v i; exact magVf_apply g B₃ 0 v i]
  exact (continuous_magCharVel g B₃).measurable.comp
    ((((continuous_magForwardExitTime g).measurable.comp
      (measurable_const.prodMk measurable_id)).prodMk measurable_const).prodMk measurable_id)

private theorem measurable_magCharPhase (g B₃ t sgn : ℝ) :
    Measurable (fun ps : (PeriodicBoundary × Vel3) × ℝ ↦
      (magCharPosHS g B₃ t (t + sgn * ps.2) (ps.1.1, 0) ps.1.2,
       magCharVel g B₃ t (t + sgn * ps.2) ps.1.2)) := by
  have ht1 : Measurable (fun ps : (PeriodicBoundary × Vel3) × ℝ ↦ (t, t + sgn * ps.2)) :=
    measurable_const.prodMk (measurable_const.add (measurable_const.mul measurable_snd))
  exact ((measurable_magCharPosHS g B₃).comp (ht1.prodMk
    (((measurable_fst.comp measurable_fst).prodMk (measurable_const (a := (0 : ℝ)))).prodMk
      (measurable_snd.comp measurable_fst)))).prodMk
    ((continuous_magCharVel g B₃).measurable.comp (ht1.prodMk (measurable_snd.comp measurable_fst)))

private noncomputable def vertBackMap (g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * p.2 - (g / 2) * p.2 ^ 2, p.1 + g * p.2)

private def vertBackDom (g : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 < 0 ∧ 0 < p.2 ∧ p.2 < -2 * p.1 / g}

private theorem lintegral_vertBackMap {g : ℝ} (hg : 0 < g) (H : ℝ × ℝ → ENNReal) :
    ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), H q =
      ∫⁻ p in vertBackDom g, ENNReal.ofReal |p.1| * H (vertBackMap g p) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let inv : ℝ × ℝ → ℝ × ℝ := fun q ↦
    (-Real.sqrt (q.2 ^ 2 + 2 * g * q.1), (q.2 + Real.sqrt (q.2 ^ 2 + 2 * g * q.1)) / g)
  have hD : MeasurableSet (vertBackDom g) := by
    rw [show vertBackDom g = {p : ℝ × ℝ | p.1 ∈ Set.Iio (0 : ℝ) ∧ p.2 ∈ Set.Ioo 0 (-2 * p.1 / g)}
      by ext p; simp [vertBackDom, Set.mem_Ioo]]
    exact measurableSet_sub_Ioo measurableSet_Iio (τ := fun w : ℝ ↦ -2 * w / g) (by fun_prop)
  have hleft : ∀ p ∈ vertBackDom g, inv (vertBackMap g p) = p := by
    rintro ⟨w, s⟩ ⟨hw, _, _⟩
    have hsqrt : Real.sqrt ((w + g * s) ^ 2 + 2 * g * (-w * s - (g / 2) * s ^ 2)) = -w := by
      rw [show (w + g * s) ^ 2 + 2 * g * (-w * s - (g / 2) * s ^ 2) = w ^ 2 by ring,
        Real.sqrt_sq_eq_abs, abs_of_neg hw]
    simp only [inv, vertBackMap, hsqrt]; exact Prod.ext (by ring) (by field_simp [hg.ne']; ring)
  have himg : vertBackMap g '' vertBackDom g = Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x₃, v₃⟩; constructor
    · rintro ⟨⟨w, s⟩, ⟨hw, hs0, hslt⟩, hq⟩
      have h1 : s * g < -2 * w := (lt_div_iff₀ hg).mp hslt
      have hx : -w * s - (g / 2) * s ^ 2 = x₃ := congrArg Prod.fst hq
      exact ⟨by change 0 < x₃; nlinarith, trivial⟩
    · intro hq
      have hx₃ : 0 < x₃ := hq.1
      have hpos : 0 < v₃ ^ 2 + 2 * g * x₃ := by nlinarith [sq_nonneg v₃]
      have habs_lt : |v₃| < Real.sqrt (v₃ ^ 2 + 2 * g * x₃) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg v₃) (by nlinarith)
      refine ⟨inv (x₃, v₃), ⟨by simp [inv]; linarith [Real.sqrt_pos.mpr hpos],
        div_pos (by linarith [neg_abs_le v₃]) hg, by
          simp only [inv]
          exact (div_lt_div_iff_of_pos_right hg).mpr (by linarith [le_abs_self v₃])⟩,
        by simp only [vertBackMap, inv]; have := Real.sq_sqrt hpos.le
           refine Prod.ext ?_ ?_ <;> (field_simp [hg.ne']; nlinarith)⟩
  have hderiv : ∀ p : ℝ × ℝ,
      HasFDerivAt (vertBackMap g) (lin2DCLM (-p.2) (-p.1 - g * p.2) 1 g) p := fun p ↦ by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).neg.mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).sub
        (((hasDerivAt_pow 2 p.2).comp_hasFDerivAt p
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).const_mul (g / 2))
    refine (h1.prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul g))).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro d; ext <;> simp [lin2DCLM]; ring
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
    (fun p _ ↦ (hderiv p).hasFDerivWithinAt)
    (fun _ hp₁ _ hp₂ h ↦ by have := congrArg inv h; rwa [hleft _ hp₁, hleft _ hp₂] at this) H
  rw [himg] at hcov; rw [hcov]
  refine setLIntegral_congr_fun hD fun p _ ↦ ?_; rw [det_lin2DCLM]; congr 2; ring_nf

/-! ### 2. Boundary-to-Boundary and Phase-Space Change of Variables -/

private theorem vel3ToProd_preimage_out :
    vel3ToProdEquiv ⁻¹' ((Set.univ : Set (ℝ × ℝ)) ×ˢ Set.Iio (0 : ℝ)) = outgoingVelSet := by
  ext v; change (vel3ToProdEquiv v).1 ∈ Set.univ ∧ (vel3ToProdEquiv v).2 < 0 ↔ _
  simp [vel3ToProdEquiv_apply, mem_outgoingVelSet_iff]

private theorem vel3ToProd_preimage_in :
    vel3ToProdEquiv ⁻¹' ((Set.univ : Set (ℝ × ℝ)) ×ˢ Set.Ioi (0 : ℝ)) = incomingVelSet := by
  ext v; change (vel3ToProdEquiv v).1 ∈ Set.univ ∧ 0 < (vel3ToProdEquiv v).2 ↔ _
  simp [vel3ToProdEquiv_apply, mem_incomingVelSet_iff]

private theorem setLIntegral_vel3ToProd (I : Set ℝ) (G : Vel3 → ENNReal) :
    ∫⁻ v in vel3ToProdEquiv ⁻¹' ((Set.univ : Set (ℝ × ℝ)) ×ˢ I), G v =
      ∫⁻ p in (Set.univ : Set (ℝ × ℝ)) ×ˢ I, G (vel3ToProdEquiv.symm p) := by
  rw [← measurePreserving_vel3ToProdEquiv.setLIntegral_comp_preimage_emb
    vel3ToProdEquiv.measurableEmbedding]; simp only [MeasurableEquiv.symm_apply_apply]

private theorem setLIntegral_univ_prod_swap {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    {S : Set β} {G : α × β → ENNReal} (hG : Measurable G) :
    ∫⁻ p in (Set.univ : Set α) ×ˢ S, G p = ∫⁻ b in S, ∫⁻ a : α, G (a, b) := by
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hG.aemeasurable,
    lintegral_lintegral_swap (f := fun a b ↦ G (a, b)) hG.aemeasurable, Measure.restrict_univ]

/-- Boundary-to-boundary change of variables from outgoing to incoming phase boundary under
constant vertical magnetic field and downward gravity (`ENNReal` version). -/
theorem magBdryCOV_outgoing_lintegral {g : ℝ} (hg : 0 < g) (B₃ : ℝ)
    {f : PeriodicBoundary → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in outgoingPhaseBdry,
      f (magXb g B₃ (p.1, 0) p.2) (magVb g B₃ 0 p.2) *
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| =
      ∫⁻ q in incomingPhaseBdry,
        f q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2| := by
  let e := vel3ToProdEquiv.symm
  let w0 : Vel3 → ENNReal := fun v ↦ ENNReal.ofReal |inner ℝ outwardNormal3 v|
  have hw0 : Measurable w0 := ENNReal.measurable_ofReal.comp measurable_abs_inner_outwardNormal3
  have hmL : Measurable (fun p : PeriodicBoundary × Vel3 ↦
      f (magXb g B₃ (p.1, 0) p.2) (magVb g B₃ 0 p.2) * w0 p.2) :=
    (hf.comp ((measurable_magXb_bdry g B₃).prodMk
      ((measurable_magVb_bdry g B₃).comp measurable_snd))).mul (hw0.comp measurable_snd)
  have hmR : Measurable (fun q : PeriodicBoundary × Vel3 ↦ f q.1 q.2 * w0 q.2) :=
    hf.mul (hw0.comp measurable_snd)
  rw [outgoingPhaseBdry_def, incomingPhaseBdry_def, setLIntegral_univ_prod_swap hmL,
    setLIntegral_univ_prod_swap hmR]
  have hshift : ∀ v : Vel3,
      ∫⁻ y : PeriodicBoundary, f (magXb g B₃ (y, 0) v) (magVb g B₃ 0 v) * w0 v =
      ∫⁻ y : PeriodicBoundary, f y (magVb g B₃ 0 v) * w0 v := fun v ↦ by
    let c := magXb g B₃ (0, 0) v
    simp_rw [show ∀ y : PeriodicBoundary, magXb g B₃ (y, 0) v = y + c from fun y ↦ by
      ext i; simp only [c, magXb_apply, magCharPosHS_fst_apply, Pi.add_apply, Pi.zero_apply,
        zero_add]]
    exact (measurePreserving_add_right volume c).lintegral_comp
      ((hf.comp (measurable_id.prodMk measurable_const)).mul measurable_const)
  simp_rw [hshift]; rw [← vel3ToProd_preimage_out, ← vel3ToProd_preimage_in,
    setLIntegral_vel3ToProd, setLIntegral_vel3ToProd]
  have hL_m : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
      ∫⁻ y : PeriodicBoundary, f y (magVb g B₃ 0 (e p)) * w0 (e p)) :=
    Measurable.lintegral_prod_left' ((hf.comp (measurable_fst.prodMk
      ((measurable_magVb_bdry g B₃).comp (e.measurable.comp measurable_snd)))).mul
        (hw0.comp (e.measurable.comp measurable_snd)))
  have hR_m : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ∫⁻ y : PeriodicBoundary, f y (e p) * w0 (e p)) :=
    Measurable.lintegral_prod_left' ((hf.comp (measurable_fst.prodMk
      (e.measurable.comp measurable_snd))).mul (hw0.comp (e.measurable.comp measurable_snd)))
  rw [setLIntegral_univ_prod_swap hL_m, setLIntegral_univ_prod_swap hR_m]
  have hrot : ∀ w ∈ Set.Iio (0 : ℝ),
      ∫⁻ vh : ℝ × ℝ, ∫⁻ y : PeriodicBoundary, f y (magVb g B₃ 0 (e (vh, w))) * w0 (e (vh, w)) =
      ∫⁻ vh : ℝ × ℝ, ∫⁻ y : PeriodicBoundary, f y (e (vh, -w)) * w0 (e (vh, -w)) := fun w hw ↦ by
    have hEq : ∀ vh : ℝ × ℝ,
        magVb g B₃ 0 (e (vh, w)) = e (rot2D (B₃ * (2 * w / g)) vh, -w) := fun vh ↦ by
      have hv_out : e (vh, w) ∈ outgoingVelSet := by
        rw [mem_outgoingVelSet_iff, vel3ToProdEquiv_symm_apply]; exact hw
      have htb : -magBackwardExitTime g 0 (e (vh, w)) = 2 * w / g := by
        rw [magBackwardExitTime_bdry g hv_out, vel3ToProdEquiv_symm_apply]
        simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          abs_of_neg (show w < 0 from hw)]; ring
      have h0 := magCharVel_vel3ToProd g B₃ 0 (-2 * w / g) w vh
      rw [show (0 : ℝ) + -2 * w / g = -2 * w / g by ring, show -(-2 * w / g) = 2 * w / g by ring,
        show w + g * (-2 * w / g) = -w by field_simp [hg.ne']; ring] at h0
      rw [show magVb g B₃ 0 (e (vh, w)) = magCharVel g B₃ 0 (-2 * w / g) (e (vh, w)) by
        ext i; rw [magVb_apply, htb, magCharVel_apply, magCharVel_apply]
        simp only [sub_zero, zero_sub, show -(-2 * w / g) = 2 * w / g by ring], h0]
    simp_rw [hEq, show ∀ vh : ℝ × ℝ, w0 (e (vh, w)) = w0 (e (rot2D (B₃ * (2 * w / g)) vh, -w)) from
      fun _ ↦ by simp [w0, e, inner_outwardNormal3, vel3ToProdEquiv_symm_apply]]
    exact (measurePreserving_rot2D (B₃ * (2 * w / g))).lintegral_comp
      (hR_m.comp (measurable_id.prodMk measurable_const))
  rw [setLIntegral_congr_fun measurableSet_Iio hrot,
    show Set.Iio (0 : ℝ) = (fun w : ℝ ↦ -w) ⁻¹' Set.Ioi (0 : ℝ) by ext w; simp]
  simpa using (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun w : ℝ ↦ ∫⁻ vh : ℝ × ℝ, ∫⁻ y : PeriodicBoundary, f y (e (vh, w)) * w0 (e (vh, w)))
    (Set.Ioi (0 : ℝ))

/-- Boundary-to-boundary change of variables from incoming to outgoing phase boundary under
constant vertical magnetic field and downward gravity (`ENNReal` version). -/
theorem magBdryCOV_incoming_lintegral {g : ℝ} (hg : 0 < g) (B₃ : ℝ)
    {f : PeriodicBoundary → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in incomingPhaseBdry,
      f (magXf g B₃ (p.1, 0) p.2) (magVf g B₃ 0 p.2) *
        ENNReal.ofReal |inner ℝ outwardNormal3 p.2| =
      ∫⁻ q in outgoingPhaseBdry,
        f q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2| := by
  let F : PeriodicBoundary → Vel3 → ENNReal := fun y w ↦ f (magXf g B₃ (y, 0) w) (magVf g B₃ 0 w)
  rw [← magBdryCOV_outgoing_lintegral hg B₃
    (show Measurable (Function.uncurry F) from hf.comp ((measurable_magXf_bdry g B₃).prodMk
      ((measurable_magVf_bdry g B₃).comp measurable_snd)))]
  refine setLIntegral_congr_fun measurableSet_outgoingPhaseBdry (fun p hp ↦ ?_)
  have hv := (mem_outgoingVelSet_iff p.2).mpr ((mem_outgoingPhaseBdry_iff p).mp hp)
  simp only [F, magXf_magXb_bdry hg p.1 hv, magVf_magVb_bdry hg hv]

private theorem bdryCOV_integral_of_lintegral
    {S T : Set (PeriodicBoundary × Vel3)} (hS : MeasurableSet S)
    {Φ : PeriodicBoundary × Vel3 → PeriodicBoundary × Vel3} (hΦ : Measurable Φ)
    (hcov : ∀ {h : PeriodicBoundary → Vel3 → ENNReal}, Measurable (Function.uncurry h) →
      ∫⁻ p in S, h (Φ p).1 (Φ p).2 * ENNReal.ofReal |inner ℝ outwardNormal3 p.2| =
        ∫⁻ q in T, h q.1 q.2 * ENNReal.ofReal |inner ℝ outwardNormal3 q.2|)
    {f : PeriodicBoundary → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicBoundary × Vel3 ↦
      f q.1 q.2 * |inner ℝ outwardNormal3 q.2|) T) :
    ∫ p in S, f (Φ p).1 (Φ p).2 * |inner ℝ outwardNormal3 p.2| =
      ∫ q in T, f q.1 q.2 * |inner ℝ outwardNormal3 q.2| := by
  have hw : Measurable (fun p : PeriodicBoundary × Vel3 ↦
      ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) :=
    ENNReal.measurable_ofReal.comp (measurable_abs_inner_outwardNormal3.comp measurable_snd)
  have hfin : ∀ᵐ q ∂(volume.restrict T), ENNReal.ofReal |inner ℝ outwardNormal3 q.2| < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let ν := (volume.restrict T).withDensity fun q ↦ ENNReal.ofReal |inner ℝ outwardNormal3 q.2|
  have h1 := (integral_mul_of_lintegral_cov (μ := volume) (ν := ν) hS hΦ
    (w := fun p : PeriodicBoundary × Vel3 ↦ |inner ℝ outwardNormal3 p.2|)
    (measurable_abs_inner_outwardNormal3.comp measurable_snd) (fun _ ↦ abs_nonneg _)
    (fun {h} hh ↦ by
      rw [hcov (h := fun y v ↦ h (y, v)) hh, lintegral_withDensity_eq_lintegral_mul _ hw hh]
      exact lintegral_congr fun _ ↦ mul_comm _ _)
    ((integrable_withDensity_iff hw hfin).mpr (hf.congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (abs_nonneg _)])))).2
  rw [h1, integral_withDensity_eq_integral_toReal_smul hw hfin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm])

/-- Boundary-to-boundary change of variables from outgoing to incoming phase boundary (Bochner). -/
theorem magBdryCOV_outgoing_integral {g : ℝ} (hg : 0 < g) (B₃ : ℝ)
    {f : PeriodicBoundary → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicBoundary × Vel3 ↦
      f q.1 q.2 * |inner ℝ outwardNormal3 q.2|) incomingPhaseBdry) :
    ∫ p in outgoingPhaseBdry,
      f (magXb g B₃ (p.1, 0) p.2) (magVb g B₃ 0 p.2) * |inner ℝ outwardNormal3 p.2| =
      ∫ q in incomingPhaseBdry, f q.1 q.2 * |inner ℝ outwardNormal3 q.2| :=
  bdryCOV_integral_of_lintegral measurableSet_outgoingPhaseBdry
    ((measurable_magXb_bdry g B₃).prodMk ((measurable_magVb_bdry g B₃).comp measurable_snd))
    (fun hh ↦ magBdryCOV_outgoing_lintegral hg B₃ hh) hf

/-- Boundary-to-boundary change of variables from incoming to outgoing phase boundary (Bochner). -/
theorem magBdryCOV_incoming_integral {g : ℝ} (hg : 0 < g) (B₃ : ℝ)
    {f : PeriodicBoundary → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicBoundary × Vel3 ↦
      f q.1 q.2 * |inner ℝ outwardNormal3 q.2|) outgoingPhaseBdry) :
    ∫ p in incomingPhaseBdry,
      f (magXf g B₃ (p.1, 0) p.2) (magVf g B₃ 0 p.2) * |inner ℝ outwardNormal3 p.2| =
      ∫ q in outgoingPhaseBdry, f q.1 q.2 * |inner ℝ outwardNormal3 q.2| :=
  bdryCOV_integral_of_lintegral measurableSet_incomingPhaseBdry
    ((measurable_magXf_bdry g B₃).prodMk ((measurable_magVf_bdry g B₃).comp measurable_snd))
    (fun hh ↦ magBdryCOV_incoming_lintegral hg B₃ hh) hf

/-- Backward phase-space change of variables for magnetic characteristics (`ENNReal` version). -/
theorem magBackwardCOV_lintegral {g : ℝ} (hg : 0 < g) (B₃ t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in outgoingPhaseBdry,
      (∫⁻ s in Set.Ioo 0 (magBackwardExitTime g 0 p.2),
        f (magCharPosHS g B₃ t (t + s) (p.1, 0) p.2) (magCharVel g B₃ t (t + s) p.2) *
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
      ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  let e := vel3ToProdEquiv.symm
  let w0 : Vel3 → ENNReal := fun v ↦ ENNReal.ofReal |inner ℝ outwardNormal3 v|
  have hw0 : Measurable w0 := ENNReal.measurable_ofReal.comp measurable_abs_inner_outwardNormal3
  have hΦ : Measurable (fun ps : (PeriodicBoundary × Vel3) × ℝ ↦
      (magCharPosHS g B₃ t (t + ps.2) (ps.1.1, 0) ps.1.2,
       magCharVel g B₃ t (t + ps.2) ps.1.2)) := by simpa using measurable_magCharPhase g B₃ t 1
  have hinner_m : Measurable (fun p : PeriodicBoundary × Vel3 ↦
      ∫⁻ s in Set.Ioo 0 (magBackwardExitTime g 0 p.2),
        f (magCharPosHS g B₃ t (t + s) (p.1, 0) p.2) (magCharVel g B₃ t (t + s) p.2) * w0 p.2) :=
    measurable_setLIntegral_Ioo
      ((continuous_magBackwardExitTime g).measurable.comp (measurable_const.prodMk measurable_snd))
      ((hf.comp hΦ).mul (hw0.comp (measurable_snd.comp measurable_fst)))
  rw [outgoingPhaseBdry_def, setLIntegral_univ_prod_swap hinner_m]
  have hswap_y : ∀ v : Vel3,
      ∫⁻ y : PeriodicBoundary, ∫⁻ s in Set.Ioo 0 (magBackwardExitTime g 0 v),
        f (magCharPosHS g B₃ t (t + s) (y, 0) v) (magCharVel g B₃ t (t + s) v) * w0 v =
      ∫⁻ s in Set.Ioo 0 (magBackwardExitTime g 0 v), ∫⁻ y : PeriodicBoundary,
        f (y, -v 2 * s - (g / 2) * s ^ 2) (magCharVel g B₃ t (t + s) v) * w0 v := fun v ↦ by
    have hm : Measurable (fun ys : PeriodicBoundary × ℝ ↦
        f (magCharPosHS g B₃ t (t + ys.2) (ys.1, 0) v) (magCharVel g B₃ t (t + ys.2) v) * w0 v) :=
      ((hf.comp hΦ).mul (hw0.comp (measurable_snd.comp measurable_fst))).comp
        ((measurable_fst.prodMk (measurable_const (a := v))).prodMk measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ ?_)
    let c := (magCharPosHS g B₃ t (t + s) (0, 0) v).1
    simp_rw [show ∀ y : PeriodicBoundary,
        magCharPosHS g B₃ t (t + s) (y, 0) v = (y + c, -v 2 * s - (g / 2) * s ^ 2) from fun y ↦
      Prod.ext (by ext i; simp only [c, magCharPosHS_fst_apply, Pi.add_apply, Pi.zero_apply,
        zero_add]) (by simp only [magCharPosHS_snd]; ring)]
    exact (measurePreserving_add_right volume c).lintegral_comp
      ((hf.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)).mul
        measurable_const)
  simp_rw [hswap_y]; rw [← vel3ToProd_preimage_out]
  let H : ℝ × ℝ → ENNReal := fun q ↦
    ∫⁻ vh : ℝ × ℝ, ∫⁻ y : PeriodicBoundary, f (y, q.1) (e (vh, q.2))
  have hm_char : Measurable (fun q : PeriodicBoundary × (((ℝ × ℝ) × ℝ) × ℝ) ↦
      f (q.1, -q.2.1.2 * q.2.2 - (g / 2) * q.2.2 ^ 2)
        (magCharVel g B₃ t (t + q.2.2) (e q.2.1)) * w0 (e q.2.1)) :=
    (hf.comp ((measurable_fst.prodMk (by fun_prop)).prodMk
      ((continuous_magCharVel g B₃).measurable.comp ((measurable_const.prodMk
        (measurable_const.add (measurable_snd.comp measurable_snd))).prodMk
          (e.measurable.comp (measurable_fst.comp measurable_snd)))))).mul
      (hw0.comp (e.measurable.comp (measurable_fst.comp measurable_snd)))
  have houter_m : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ∫⁻ s in Set.Ioo 0 (-2 * p.2 / g),
      ∫⁻ y : PeriodicBoundary, f (y, -p.2 * s - (g / 2) * s ^ 2)
        (magCharVel g B₃ t (t + s) (e p)) * w0 (e p)) :=
    measurable_setLIntegral_Ioo (by fun_prop) (Measurable.lintegral_prod_left' hm_char)
  rw [setLIntegral_vel3ToProd, setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Iio)
    (g := fun p : (ℝ × ℝ) × ℝ ↦ ∫⁻ s in Set.Ioo 0 (-2 * p.2 / g), ∫⁻ y : PeriodicBoundary,
      f (y, -p.2 * s - (g / 2) * s ^ 2) (magCharVel g B₃ t (t + s) (e p)) * w0 (e p))
    (fun ⟨vh, w⟩ hp ↦ by
      have hv_out : e (vh, w) ∈ outgoingVelSet := by
        rw [mem_outgoingVelSet_iff, vel3ToProdEquiv_symm_apply]; exact hp.2
      have htb : magBackwardExitTime g 0 (e (vh, w)) = -2 * w / g := by
        rw [magBackwardExitTime_bdry g hv_out, vel3ToProdEquiv_symm_apply]
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          abs_of_neg (show w < 0 from hp.2)]; ring
      rw [htb, show (e (vh, w)) 2 = w by simp [e, vel3ToProdEquiv_symm_apply]]),
    setLIntegral_univ_prod_swap houter_m]
  have hrot_step : ∀ w ∈ Set.Iio (0 : ℝ),
      ∫⁻ vh : ℝ × ℝ, ∫⁻ s in Set.Ioo 0 (-2 * w / g), ∫⁻ y : PeriodicBoundary,
        f (y, -w * s - (g / 2) * s ^ 2) (magCharVel g B₃ t (t + s) (e (vh, w))) * w0 (e (vh, w)) =
      ∫⁻ s in Set.Ioo 0 (-2 * w / g), ENNReal.ofReal |w| * H (vertBackMap g (w, s)) := fun w _ ↦ by
    have hm_vs : Measurable (fun vhs : (ℝ × ℝ) × ℝ ↦ ∫⁻ y : PeriodicBoundary,
        f (y, -w * vhs.2 - (g / 2) * vhs.2 ^ 2)
          (magCharVel g B₃ t (t + vhs.2) (e (vhs.1, w))) * w0 (e (vhs.1, w))) :=
      (Measurable.lintegral_prod_left' hm_char).comp
        ((measurable_fst.prodMk (measurable_const (a := w))).prodMk measurable_snd)
    rw [lintegral_lintegral_swap hm_vs.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ ?_)
    simp_rw [show ∀ vh : ℝ × ℝ, magCharVel g B₃ t (t + s) (e (vh, w)) =
        e (rot2D (B₃ * (-s)) vh, w + g * s) from magCharVel_vel3ToProd g B₃ t s w,
      show ∀ vh : ℝ × ℝ, w0 (e (vh, w)) = ENNReal.ofReal |w| from
        fun _ ↦ by simp [w0, e, inner_outwardNormal3, vel3ToProdEquiv_symm_apply],
      lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne]
    rw [mul_comm]; congr 1
    exact (measurePreserving_rot2D (B₃ * (-s))).lintegral_comp
      (Measurable.lintegral_prod_left' (hf.comp ((measurable_fst.prodMk measurable_const).prodMk
        (e.measurable.comp (measurable_snd.prodMk measurable_const)))))
  rw [setLIntegral_congr_fun measurableSet_Iio hrot_step]
  have hH_m : Measurable H :=
    Measurable.lintegral_prod_left' (Measurable.lintegral_prod_left'
      (hf.comp ((measurable_fst.prodMk (measurable_fst.comp
        (measurable_snd.comp measurable_snd))).prodMk (e.measurable.comp
          ((measurable_fst.comp measurable_snd).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))
  have hcomb := setLIntegral_sub_Ioo (μ := (volume : Measure ℝ)) (B := Set.Iio (0 : ℝ))
    measurableSet_Iio (τ := fun w : ℝ ↦ -2 * w / g) (by fun_prop)
    (F := fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.1| * H (vertBackMap g p))
    ((ENNReal.measurable_ofReal.comp (continuous_abs.comp continuous_fst).measurable).mul
      (hH_m.comp (show Measurable (vertBackMap g) by unfold vertBackMap; fun_prop)))
  rw [show {p : ℝ × ℝ | p.1 ∈ Set.Iio (0 : ℝ) ∧ p.2 ∈ Set.Ioo 0 (-2 * p.1 / g)} = vertBackDom g by
    ext p; simp [vertBackDom, Set.mem_Ioo], ← Measure.volume_eq_prod] at hcomb
  rw [← hcomb, ← lintegral_vertBackMap hg H, Measure.volume_eq_prod,
    setLIntegral_prod _ hH_m.aemeasurable]
  simp only [Measure.restrict_univ, H]; symm
  have hf' : Measurable (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2) := hf
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hf'.aemeasurable,
    show halfSpaceInterior = (Set.univ : Set PeriodicBoundary) ×ˢ Set.Ioi (0 : ℝ) by
      ext ⟨y, x₃⟩; simp [mem_halfSpaceInterior_iff],
    setLIntegral_univ_prod_swap (Measurable.lintegral_prod_right' hf')]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun x₃ _ ↦ ?_)
  simp only [Measure.restrict_univ]
  have hm_yv : Measurable (fun yv : PeriodicBoundary × Vel3 ↦ f (yv.1, x₃) yv.2) :=
    hf.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm_yv.aemeasurable]
  have hm_p : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ∫⁻ y : PeriodicBoundary, f (y, x₃) (e p)) :=
    Measurable.lintegral_prod_left' (hf.comp ((measurable_fst.prodMk measurable_const).prodMk
      (e.measurable.comp measurable_snd)))
  rw [show ∫⁻ v : Vel3, ∫⁻ y : PeriodicBoundary, f (y, x₃) v =
      ∫⁻ p : (ℝ × ℝ) × ℝ, ∫⁻ y : PeriodicBoundary, f (y, x₃) (e p) by
    rw [← measurePreserving_vel3ToProdEquiv.lintegral_comp hm_p]
    exact lintegral_congr fun _ ↦ by simp [e],
    Measure.volume_eq_prod, lintegral_prod _ hm_p.aemeasurable,
    lintegral_lintegral_swap hm_p.aemeasurable]

/-- Forward phase-space change of variables for magnetic characteristics (`ENNReal` version),
derived by time-reversal symmetry from `magBackwardCOV_lintegral`. -/
theorem magForwardCOV_lintegral {g : ℝ} (hg : 0 < g) (B₃ t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ENNReal} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ p in incomingPhaseBdry,
      (∫⁻ s in Set.Ioo 0 (magForwardExitTime g 0 p.2),
        f (magCharPosHS g B₃ t (t - s) (p.1, 0) p.2) (magCharVel g B₃ t (t - s) p.2) *
          ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
      ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  let revHS : PeriodicHalfSpace ≃ᵐ PeriodicHalfSpace :=
    (MeasurableEquiv.neg PeriodicBoundary).prodCongr (MeasurableEquiv.refl ℝ)
  let revPhase := revHS.prodCongr reflVertVelEquiv
  let revBdry := (MeasurableEquiv.neg PeriodicBoundary).prodCongr reflVertVelEquiv
  have hmp_revPhase : MeasurePreserving revPhase volume volume :=
    ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).prod
      measurePreserving_reflVertVelEquiv
  have hmp_revBdry : MeasurePreserving revBdry volume volume :=
    (Measure.measurePreserving_neg volume).prod measurePreserving_reflVertVelEquiv
  let F : PeriodicHalfSpace → Vel3 → ENNReal := fun x v ↦ f (revHS x) (reflVertVelEquiv v)
  have hR : ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), F q.1 q.2 =
      ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
    have hpre : revPhase ⁻¹' (halfSpaceInterior ×ˢ (Set.univ : Set Vel3)) =
        halfSpaceInterior ×ˢ (Set.univ : Set Vel3) := by
      ext ⟨⟨y, x₃⟩, v⟩; simp only [Set.mem_preimage, Set.mem_prod, mem_halfSpaceInterior_iff,
        Set.mem_univ, and_true]; rfl
    conv_lhs => rw [← hpre]
    exact hmp_revPhase.setLIntegral_comp_preimage_emb revPhase.measurableEmbedding
      (Function.uncurry f) (halfSpaceInterior ×ˢ Set.univ)
  have hpre_lhs : revBdry ⁻¹' outgoingPhaseBdry = incomingPhaseBdry := by
    ext ⟨y, v⟩; simp only [Set.mem_preimage, mem_outgoingPhaseBdry_iff, mem_incomingPhaseBdry_iff]
    change reflVertVelCLM v 2 < 0 ↔ 0 < v 2; simp [reflVertVelCLM]
  rw [← hR, ← magBackwardCOV_lintegral hg (-B₃) t
    (show Measurable (Function.uncurry F) from hf.comp revPhase.measurable)]
  conv_lhs => rw [← hpre_lhs]
  conv_rhs => rw [← hmp_revBdry.setLIntegral_comp_preimage_emb revBdry.measurableEmbedding]
  refine setLIntegral_congr_fun
    (revBdry.measurableSet_preimage.mpr measurableSet_outgoingPhaseBdry) (fun ⟨y, v⟩ _ ↦ ?_)
  change ∫⁻ s in Set.Ioo 0 (magForwardExitTime g 0 v),
      f (magCharPosHS g B₃ t (t - s) (y, 0) v) (magCharVel g B₃ t (t - s) v) *
        ENNReal.ofReal |inner ℝ outwardNormal3 v| =
    ∫⁻ s in Set.Ioo 0 (magBackwardExitTime g 0 (reflVertVelCLM v)),
      F (magCharPosHS g (-B₃) t (t + s) (-y, 0) (reflVertVelCLM v))
        (magCharVel g (-B₃) t (t + s) (reflVertVelCLM v)) *
        ENNReal.ofReal |inner ℝ outwardNormal3 (reflVertVelCLM v)|
  rw [magBackwardExitTime_reflVert, show |inner ℝ outwardNormal3 (reflVertVelCLM v)| =
      |inner ℝ outwardNormal3 v| by
    rw [inner_outwardNormal3, inner_outwardNormal3]; simp [reflVertVelCLM]]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ ?_)
  congr 1; have harg : -B₃ * (t - (t + s)) = B₃ * (t - (t - s)) := by ring
  have hpos : revHS (magCharPosHS g (-B₃) t (t + s) (-y, 0) (reflVertVelCLM v)) =
      magCharPosHS g B₃ t (t - s) (y, 0) v := by
    refine Prod.ext ?_ (by
      change (magCharPosHS g (-B₃) t (t + s) (-y, 0) (reflVertVelCLM v)).2 = _
      rw [magCharPosHS_snd, magCharPosHS_snd]; simp [reflVertVelCLM])
    ext i; change -(magCharPosHS g (-B₃) t (t + s) (-y, 0) (reflVertVelCLM v)).1 i = _
    rw [magCharPosHS_fst_apply, magCharPosHS_fst_apply]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_add, neg_neg, reflVertVelCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
       congr 1; rw [← QuotientAddGroup.mk_neg]; congr 1; rw [harg]; ring)
  have hvel : reflVertVelCLM (magCharVel g (-B₃) t (t + s) (reflVertVelCLM v)) =
      magCharVel g B₃ t (t - s) v := by
    ext i; fin_cases i
    · change magCharVel g (-B₃) t (t + s) (reflVertVelCLM v) 0 = _
      rw [magCharVel_apply, magCharVel_apply, harg]; simp [reflVertVelCLM]
    · change magCharVel g (-B₃) t (t + s) (reflVertVelCLM v) 1 = _
      rw [magCharVel_apply, magCharVel_apply, harg]; simp [reflVertVelCLM]
    · change -magCharVel g (-B₃) t (t + s) (reflVertVelCLM v) 2 = _
      rw [magCharVel_apply, magCharVel_apply]; simp [reflVertVelCLM]; ring
  change _ = f (revHS _) (reflVertVelCLM _); rw [hpos, hvel]

private theorem phaseCOV_integral_of_lintegral
    {B : Set (PeriodicBoundary × Vel3)} (hB : MeasurableSet B)
    (τ : Vel3 → ℝ) (hτ : Measurable τ)
    (Φ : (PeriodicBoundary × Vel3) × ℝ → PeriodicHalfSpace × Vel3) (hΦ : Measurable Φ)
    (hcov : ∀ {h : PeriodicHalfSpace → Vel3 → ENNReal}, Measurable (Function.uncurry h) →
      ∫⁻ p in B, (∫⁻ s in Set.Ioo 0 (τ p.2),
        h (Φ (p, s)).1 (Φ (p, s)).2 * ENNReal.ofReal |inner ℝ outwardNormal3 p.2|) =
        ∫⁻ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), h q.1 q.2)
    {f : PeriodicHalfSpace → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) :
    ∫ p in B, (∫ s in Set.Ioo 0 (τ p.2),
      f (Φ (p, s)).1 (Φ (p, s)).2 * |inner ℝ outwardNormal3 p.2|) =
      ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 := by
  let E : Set ((PeriodicBoundary × Vel3) × ℝ) := {ps | ps.1 ∈ B ∧ ps.2 ∈ Set.Ioo 0 (τ ps.1.2)}
  have hE : MeasurableSet E := measurableSet_sub_Ioo hB (hτ.comp measurable_snd)
  have hw : Measurable (fun ps : (PeriodicBoundary × Vel3) × ℝ ↦
      |inner ℝ outwardNormal3 ps.1.2|) :=
    measurable_abs_inner_outwardNormal3.comp (measurable_snd.comp measurable_fst)
  obtain ⟨hf_int_E, hmain⟩ := integral_mul_of_lintegral_cov (μ := volume)
    (ν := volume.restrict (halfSpaceInterior ×ˢ (Set.univ : Set Vel3)))
    hE hΦ hw (fun _ ↦ abs_nonneg _)
    (fun {h} hh ↦ by
      rw [Measure.volume_eq_prod,
        setLIntegral_sub_Ioo hB (τ := fun p : PeriodicBoundary × Vel3 ↦ τ p.2)
          (hτ.comp measurable_snd)
          (F := fun ps ↦ h (Φ ps) * ENNReal.ofReal |inner ℝ outwardNormal3 ps.1.2|)
          ((hh.comp hΦ).mul (ENNReal.measurable_ofReal.comp hw))]
      exact hcov (h := fun x v ↦ h (x, v)) hh) hf
  rw [← hmain]
  conv_rhs =>
    rw [← integral_indicator hE, Measure.volume_eq_prod,
      integral_prod _ ((integrable_indicator_iff hE).mpr hf_int_E)]
  rw [← integral_indicator hB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ B
  · simp only [Set.indicator_of_mem hp, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s' ↦ ?_); dsimp only
    by_cases hs' : s' ∈ Set.Ioo 0 (τ p.2)
    · rw [Set.indicator_of_mem hs', Set.indicator_of_mem (show (p, s') ∈ E from ⟨hp, hs'⟩)]
    · rw [Set.indicator_of_notMem hs',
        Set.indicator_of_notMem (show (p, s') ∉ E from fun h ↦ hs' h.2)]
  · simp only [Set.indicator_of_notMem hp]
    rw [show (fun s' : ℝ ↦ E.indicator (fun ps' ↦
      f (Φ ps').1 (Φ ps').2 * |inner ℝ outwardNormal3 ps'.1.2|) (p, s')) = 0 by
      ext s'; simp [E, hp]]; simp

/-- Backward phase-space change of variables for magnetic characteristics (Bochner version). -/
theorem magBackwardCOV_integral {g : ℝ} (hg : 0 < g) (B₃ t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) :
    ∫ p in outgoingPhaseBdry,
      (∫ s in Set.Ioo 0 (magBackwardExitTime g 0 p.2),
        f (magCharPosHS g B₃ t (t + s) (p.1, 0) p.2) (magCharVel g B₃ t (t + s) p.2) *
          |inner ℝ outwardNormal3 p.2|) =
      ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 :=
  phaseCOV_integral_of_lintegral measurableSet_outgoingPhaseBdry (fun v ↦ magBackwardExitTime g 0 v)
    ((continuous_magBackwardExitTime g).measurable.comp (measurable_const.prodMk measurable_id))
    (fun ps ↦ (magCharPosHS g B₃ t (t + ps.2) (ps.1.1, 0) ps.1.2,
      magCharVel g B₃ t (t + ps.2) ps.1.2))
    (by simpa using measurable_magCharPhase g B₃ t 1)
    (fun hh ↦ magBackwardCOV_lintegral hg B₃ t hh) hf

/-- Forward phase-space change of variables for magnetic characteristics (Bochner version). -/
theorem magForwardCOV_integral {g : ℝ} (hg : 0 < g) (B₃ t : ℝ)
    {f : PeriodicHalfSpace → Vel3 → ℝ}
    (hf : IntegrableOn (fun q : PeriodicHalfSpace × Vel3 ↦ f q.1 q.2)
      (halfSpaceInterior ×ˢ (Set.univ : Set Vel3))) :
    ∫ p in incomingPhaseBdry,
      (∫ s in Set.Ioo 0 (magForwardExitTime g 0 p.2),
        f (magCharPosHS g B₃ t (t - s) (p.1, 0) p.2) (magCharVel g B₃ t (t - s) p.2) *
          |inner ℝ outwardNormal3 p.2|) =
      ∫ q in halfSpaceInterior ×ˢ (Set.univ : Set Vel3), f q.1 q.2 :=
  phaseCOV_integral_of_lintegral measurableSet_incomingPhaseBdry (fun v ↦ magForwardExitTime g 0 v)
    ((continuous_magForwardExitTime g).measurable.comp (measurable_const.prodMk measurable_id))
    (fun ps ↦ (magCharPosHS g B₃ t (t - ps.2) (ps.1.1, 0) ps.1.2,
      magCharVel g B₃ t (t - ps.2) ps.1.2))
    (by simpa [sub_eq_add_neg] using measurable_magCharPhase g B₃ t (-1))
    (fun hh ↦ magForwardCOV_lintegral hg B₃ t hh) hf

end KineticTransport
