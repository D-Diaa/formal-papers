module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.MoserExponent
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Witnesses and Sharpness Counterexamples for Parabolic Neumann Regularity

Base-case witnesses and hypothesis-sharpness counterexamples accompanying the parabolic homogeneous
Neumann maximal `L^p` regularity theorem and the global De Giorgi–Moser `L^∞` estimate, proved
under standard Lean axioms:

* Spatially homogeneous ODE base-case witness with explicit `L^p` bound and non-constant
  exponential trajectory (`exists_strongNeumannLpSolution_spatiallyHomogeneous`).
* Spatially homogeneous damped ODE witness with an explicit damping-independent `L^∞` bound for
  `β ≥ 0` (`exists_linfty_bound_damped_spatiallyHomogeneous`).
* Anti-damping blowup counterexample on the unit ball `B(0, 1) ⊆ ℝ^N` showing `β ≥ 0` cannot be
  dropped (`not_uniform_linfty_bound_antidamping_ball`).

## Main declarations

* `TauCeti.PDE.exists_strongNeumannLpSolution_spatiallyHomogeneous`
* `TauCeti.PDE.exists_linfty_bound_damped_spatiallyHomogeneous`
* `TauCeti.PDE.not_uniform_linfty_bound_antidamping_ball`
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Private measure and `L^p` helpers -/

private lemma integral_norm_Ioo_le {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))) :
    ∫ s in Ioo (0 : ℝ) T, |(g : ℝ → ℝ) s| ≤ T ^ (1 - 1 / p.toReal) * ‖g‖ := by
  simpa only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hT.le, Real.norm_eq_abs] using Lp.integral_norm_le_mul_norm g

private lemma ne_zero_restrict_open {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) : volume.restrict Ω ≠ 0 := fun hz ↦
  (hΩ_open.measure_pos volume hΩ_ne).ne' (by
    have h1 : (volume.restrict Ω) univ = 0 := by rw [hz]; rfl
    simpa using h1)

private lemma qmp_fst_cyl {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ} :
    QuasiMeasurePreserving Prod.fst (parabolicCylinderMeasure Ω T) (volume.restrict Ω) := by
  rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst

private lemma qmp_snd_cyl {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ} :
    QuasiMeasurePreserving Prod.snd (parabolicCylinderMeasure Ω T)
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_snd

private lemma norm_cylinderLp_eq_mul_of_ae_snd {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    {g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))} {one_lp : Lp ℝ p (volume.restrict Ω)}
    (hone_ae : (one_lp : _ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ))
    {F : Lp ℝ p (parabolicCylinderMeasure Ω T)}
    (hF_ae : (F : _ → ℝ) =ᵐ[parabolicCylinderMeasure Ω T] fun z ↦ (g : ℝ → ℝ) z.2) :
    ‖F‖ = ‖g‖ * ‖one_lp‖ := by
  have hg1 := memLp_prod_mul_of_ne_top (Ω := Ω) (T := T) hp0 hpt (Lp.memLp g) (Lp.memLp one_lp)
  have hprod_ae : (F : _ → ℝ) =ᵐ[parabolicCylinderMeasure Ω T]
      fun z ↦ (g : ℝ → ℝ) z.2 * (one_lp : _ → ℝ) z.1 := by
    filter_upwards [hF_ae, qmp_fst_cyl.ae hone_ae] with z h1 h2
    rw [h1, h2, mul_one]
  rw [Lp.norm_eq_lpNorm_of_ae_eq hprod_ae, hg1.2, Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl,
    Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl]

private def smulRightCompLpL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : X)
    (y : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))) :
    Lp X p (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight x).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) y

private lemma norm_smulRight_compLpL_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : X)
    (y : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))) :
    ‖smulRightCompLpL x y‖ ≤ ‖x‖ * ‖y‖ := by
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL : ‖L‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r ↦ by
    change ‖r • x‖ ≤ ‖x‖ * ‖r‖; rw [norm_smul, mul_comm]
  exact ((L.compLpL p _).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (L.norm_compLpL_le.trans hL) (norm_nonneg _))

private lemma coeFn_smulRight_compLpL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : X)
    (y : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), smulRightCompLpL x y t = (y t) • x :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight x).coeFn_compLpL y).mono fun _ ht ↦
    ht.trans (by simp)

private lemma smul_one_lp_ae {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    {one_lp : Lp ℝ p (volume.restrict Ω)}
    (hone : (one_lp : _ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ)) (c : ℝ) :
    ((c • one_lp : Lp ℝ p (volume.restrict Ω)) : _ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ c := by
  filter_upwards [Lp.coeFn_smul c one_lp, hone] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]

private lemma slice_smul_ae {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    {u one_lp : Lp ℝ p (volume.restrict Ω)} {c : ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : u = c • one_lp) (hw : w =ᵐ[volume.restrict Ω] fun x ↦ c * (one_lp : _ → ℝ) x) :
    (u : _ → ℝ) =ᵐ[volume.restrict Ω] w :=
  (EventuallyEq.of_eq (congrArg (fun q : Lp ℝ p _ ↦ (q : _ → ℝ)) hu)).trans
    ((Lp.coeFn_smul c one_lp).trans hw.symm)

/-! ### Base-case witnesses and sharpness counterexamples -/

private lemma norm_primitive_lp_le {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c₀ : ℝ) (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))) :
    MemLp (fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s) p
      (volume.restrict (Ioo (0 : ℝ) T)) ∧
    ContinuousOn (fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s) (Icc 0 T) ∧
    ∀ hy : MemLp (fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s) p
        (volume.restrict (Ioo (0 : ℝ) T)),
      ‖hy.toLp (fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s)‖ ≤
        T ^ p.toReal⁻¹ * |c₀| + κ⁻¹ * T * ‖g‖ := by
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo 0 T) volume := (Lp.memLp g).integrable Fact.out
  let y : ℝ → ℝ := fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s
  have hy_c : ContinuousOn y (Icc 0 T) := continuousOn_const.add (continuousOn_const.mul
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hg_int
      (left_mem_Icc.mpr hT.le)))
  let B : ℝ := |c₀| + κ⁻¹ * (T ^ (1 - 1 / p.toReal) * ‖g‖)
  have hy_bd : ∀ t ∈ Ioo (0 : ℝ) T, |y t| ≤ B := fun t ht ↦ by
    have hint_le : |∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s| ≤ ∫ s in Ioo 0 T, |(g : ℝ → ℝ) s| := by
      rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hg_int.norm
        (.of_forall fun _ ↦ norm_nonneg _) (.of_forall (Ioo_subset_Ioo_right ht.2.le)))
    calc |y t| ≤ |c₀| + κ⁻¹ * |∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (inv_pos.mpr hκ)])
      _ ≤ B := add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hint_le.trans (integral_norm_Ioo_le hT g)) (inv_nonneg.mpr hκ.le))
  have hy_mem : MemLp y p (volume.restrict (Ioo (0 : ℝ) T)) :=
    MemLp.of_bound ((hy_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        rw [Real.norm_eq_abs]; exact hy_bd t ht)
  refine ⟨hy_mem, hy_c, fun hy' ↦ ?_⟩
  have h1 := Lp.norm_le_of_ae_bound (f := hy'.toLp y) (C := B) (by positivity)
    ((hy'.coeFn_toLp.and (ae_restrict_mem measurableSet_Ioo)).mono fun t ⟨h1, h2⟩ ↦ by
      rw [h1, Real.norm_eq_abs]; exact hy_bd t h2)
  rw [show (measureUnivNNReal (volume.restrict (Ioo (0 : ℝ) T)) : ℝ) = T by
    rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]] at h1
  have hrpow : T ^ (1 - 1 / p.toReal) * T ^ p.toReal⁻¹ = T := by
    rw [← Real.rpow_add hT, one_div, sub_add_cancel, Real.rpow_one]
  calc ‖hy'.toLp y‖
      ≤ |c₀| * T ^ p.toReal⁻¹ + κ⁻¹ * ‖g‖ * (T ^ (1 - 1 / p.toReal) * T ^ p.toReal⁻¹) := by
        dsimp [B] at h1; linarith
    _ = T ^ p.toReal⁻¹ * |c₀| + κ⁻¹ * T * ‖g‖ := by rw [hrpow]; ring

private lemma const_step_weakDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c₀ : ℝ) (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))) (x₁ : X)
    {y : ℝ → ℝ} (hy_def : y = fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s)
    (hy_mem : MemLp y p (volume.restrict (Ioo (0 : ℝ) T))) (hy_cont : ContinuousOn y (Icc 0 T)) :
    ∃ U_tm : BochnerW1p T p X,
      ((bochnerW1pValue U_tm : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ (hy_mem.toLp y t) • x₁) ∧
      ((bochnerW1pDeriv U_tm : ℝ → X) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ ((κ⁻¹ • g : Lp ℝ p _) t) • x₁) ∧
      bochnerW1pHasTraceZero U_tm (c₀ • x₁) ∧
      ‖U_tm‖ ≤ ‖x₁‖ * ‖hy_mem.toLp y‖ + ‖x₁‖ * (κ⁻¹ * ‖g‖) := by
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo 0 T) volume := (Lp.memLp g).integrable Fact.out
  let L_x : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x₁
  let L_op := (ContinuousLinearMap.id ℝ ℝ).smulRight L_x; let y_lp := hy_mem.toLp y
  let U_val := L_x.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) y_lp
  let U_der := L_op.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (κ⁻¹ • g)
  have hwd_y : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      y (fun t ↦ κ⁻¹ * (g : ℝ → ℝ) t) 1 := by
    rw [hy_def]
    exact ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩)
      (v := (1 : ℝ)) c₀).add
      ((TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int).const_smul κ⁻¹)).congr_ae_deriv
      (.of_forall fun _ ↦ by simp [smul_eq_mul])
  have hwd_U : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) U_val) U_der := by
    have hwf : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ (L_x ∘ y)
        (fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (L_x (κ⁻¹ * (g : ℝ → ℝ) t))) := by
      rw [TauCeti.hasWeakFDerivOn_iff]; intro v
      have hsm := (hwd_y.clm_comp L_x).smul_direction v; rw [smul_eq_mul, mul_one] at hsm
      exact hsm.congr_ae_deriv (.of_forall fun _ ↦ rfl)
    refine (hwf.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [L_x.coeFn_compLpL y_lp, hy_mem.coeFn_toLp] with t h1 h2
      rw [ContinuousLinearMap.id_apply, h1, h2]; rfl
    · filter_upwards [L_op.coeFn_compLpL (κ⁻¹ • g), Lp.coeFn_smul κ⁻¹ g] with t h1 h2
      rw [h1, h2]; ext; simp [L_op, L_x, smul_eq_mul, smul_smul]
  refine ⟨bochnerW1pMk U_val U_der hwd_U, ?_, ?_, ?_, ?_⟩
  · rw [bochnerW1pValue_mk]; exact L_x.coeFn_compLpL y_lp
  · rw [bochnerW1pDeriv_mk]
    filter_upwards [(ContinuousLinearMap.apply ℝ _ (1 : ℝ)).coeFn_compLpL U_der,
      L_op.coeFn_compLpL (κ⁻¹ • g)] with t h1 h2
    rw [h1, ContinuousLinearMap.apply_apply, h2]; simp [L_op, L_x]
  · refine bochnerW1pHasTraceZero_iff.mpr
      ⟨hT, fun t ↦ y t • x₁, L_x.continuous.comp_continuousOn hy_cont, ?_, by simp [hy_def]⟩
    rw [bochnerW1pValue_mk]
    filter_upwards [L_x.coeFn_compLpL y_lp, hy_mem.coeFn_toLp] with t h1 h2; rw [h1, h2]; rfl
  · have hL : ‖L_x‖ ≤ ‖x₁‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r ↦ by
      change ‖r • x₁‖ ≤ ‖x₁‖ * ‖r‖; rw [norm_smul, mul_comm]
    have hkg : ‖κ⁻¹ • g‖ = κ⁻¹ * ‖g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]
    exact (norm_bochnerW1pMk_le U_val U_der hwd_U).trans
      (add_le_add (norm_smulRight_compLpL_le x₁ y_lp)
        ((norm_smulRight_compLpL_le L_x (κ⁻¹ • g)).trans
          (by rw [hkg]; exact mul_le_mul_of_nonneg_right hL (by positivity))))

private lemma const_step_arith_bound {T κ r c₀ a b c o ny ng nu nf : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (ho : 0 ≤ o) (hng : 0 ≤ ng)
    (ha : a ≤ o * ny) (hb : b ≤ o * ny + o * (κ⁻¹ * ng)) (hc : c = o * (κ⁻¹ * ng))
    (hny : ny ≤ T ^ r * |c₀| + κ⁻¹ * T * ng) (hnu : nu = |c₀| * o) (hnf : nf = ng * o) :
    a + b + c ≤ (2 * T ^ r + 2 * κ⁻¹ * T + 2 * κ⁻¹ + 1) * (nu + nf) := by
  have hTr : 0 ≤ T ^ r := Real.rpow_nonneg hT.le r
  have h1 : 0 ≤ 2 * κ⁻¹ * T + 2 * κ⁻¹ + 1 := by positivity
  have h2 : 0 ≤ 2 * T ^ r + 1 := by positivity
  have h3 : o * ny ≤ o * (T ^ r * |c₀| + κ⁻¹ * T * ng) := mul_le_mul_of_nonneg_left hny ho
  have h4 : 0 ≤ o * |c₀| := mul_nonneg ho (abs_nonneg c₀)
  have h5 : 0 ≤ o * ng := mul_nonneg ho hng
  nlinarith

private lemma const_step_isStrongSolution {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (c₀ : ℝ)
    {g y_lp : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T))}
    {f u_cyl v_dt : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {one_w2p : TauCeti.Wkp volume Ω p 2}
    {one_lp : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))}
    {U_tm : BochnerW1p T p (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hone_ae : (one_lp : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun _ ↦ (1 : ℝ))
    (hone_val : TauCeti.Wkp.value 2 one_w2p = one_lp)
    (hone_nc : IsNeumannCompatibleW2p Ω p one_w2p)
    (hlap_one : wkpWeakLaplacian one_w2p = 0)
    (hc0_eq : c₀ • one_lp = TauCeti.Wkp.value 2 (wkpConst hΩ_bdd p c₀))
    (hUsp_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), U_sp t = (y_lp t) • one_w2p)
    (hU_tm_val : (bochnerW1pValue U_tm : ℝ → _)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ (y_lp t) • one_lp)
    (hU_tm_der : (bochnerW1pDeriv U_tm : ℝ → _)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ ((κ⁻¹ • g : Lp ℝ p _) t) • one_lp)
    (hU_tm_tr : bochnerW1pHasTraceZero U_tm (c₀ • one_lp))
    (hu_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x ↦ (u_cyl : _ → ℝ) (x, t)) =ᵐ[volume.restrict ↑Ω] fun x ↦ y_lp t * one_lp x)
    (hv_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x ↦ (v_dt : _ → ℝ) (x, t)) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ ((κ⁻¹ • g : Lp ℝ p _) t) * one_lp x)
    (hf_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x ↦ (f : _ → ℝ) (x, t)) =ᵐ[volume.restrict ↑Ω] fun _ ↦ (g : ℝ → ℝ) t) :
    IsStrongNeumannLpSolution Ω T κ p (wkpConst hΩ_bdd p c₀) f ⟨U_sp, U_tm, u_cyl, v_dt⟩ := by
  have htr : bochnerW1pHasTraceZero U_tm (TauCeti.Wkp.value 2 (wkpConst hΩ_bdd p c₀)) := by
    rw [← hc0_eq]; exact hU_tm_tr
  refine ⟨?_, ?_, ?_, htr, ?_, ?_⟩
  · filter_upwards [hUsp_ae, hu_slice] with t ht1 ht2
    exact slice_smul_ae (by
      rw [ht1, ← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply, hone_val]) ht2
  · filter_upwards [hU_tm_val, hu_slice] with t ht1 ht2; exact slice_smul_ae ht1 ht2
  · filter_upwards [hU_tm_der, hv_slice] with t ht1 ht2; exact slice_smul_ae ht1 ht2
  · filter_upwards [hUsp_ae] with t ht
    rw [ht]; exact isNeumannCompatibleW2p_smul (y_lp t) hone_nc
  · filter_upwards [hU_tm_der, Lp.coeFn_smul κ⁻¹ g, hUsp_ae, hf_slice]
      with t ht_d ht_sm ht_sp hft
    have hlap0 : wkpWeakLaplacian (U_sp t) = 0 :=
      (congrArg wkpWeakLaplacian ht_sp).trans
        ((wkpWeakLaplacian_smul (y_lp t) one_w2p).trans (by rw [hlap_one, smul_zero]))
    have hdt_t : κ • bochnerW1pDeriv U_tm t = (g t) • one_lp := by
      rw [ht_d, ht_sm, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_cancel_left₀ hκ.ne']
    have heq : κ • bochnerW1pDeriv U_tm t - wkpWeakLaplacian (U_sp t) = (g t) • one_lp := by
      rw [hlap0, sub_zero, hdt_t]
    exact (EventuallyEq.of_eq (congrArg (fun q : Lp ℝ p _ ↦ (q : _ → ℝ)) heq)).trans
      ((smul_one_lp_ae hone_ae (g t)).trans hft.symm)

private lemma exists_strongNeumannLpSolution_const_step {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_lt : p < ⊤) (c₀ : ℝ)
    (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T)))
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hf_ae : (f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ (g : ℝ → ℝ) z.2) :
    ∃ S : StrongNeumannLpTrajectory Ω T p,
      IsStrongNeumannLpSolution Ω T κ p (wkpConst hΩ_bdd p c₀) f S ∧
      ((S.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T]
        fun z ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..z.2, (g : ℝ → ℝ) s) ∧
      ‖S.sp‖ + ‖S.tm‖ + ‖S.dt‖ ≤ (2 * T ^ p.toReal⁻¹ + 2 * κ⁻¹ * T + 2 * κ⁻¹ + 1) *
        (‖wkpConst hΩ_bdd p c₀‖ + ‖f‖) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'; have hpt : p ≠ ⊤ := hp_lt.ne
  let one_w2p : TauCeti.Wkp volume Ω p 2 := wkpConst hΩ_bdd p 1
  let one_lp : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := Lp.const p _ 1
  have hone_ae : (one_lp : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun _ ↦ (1 : ℝ) := Lp.coeFn_const p _ 1
  have hone_val : TauCeti.Wkp.value 2 one_w2p = one_lp :=
    Lp.ext ((wkpConst_value_ae hΩ_bdd p 1).trans hone_ae.symm)
  let y : ℝ → ℝ := fun t ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..t, (g : ℝ → ℝ) s
  have hprim := norm_primitive_lp_le hT hκ p c₀ g
  have hy_mem : MemLp y p (volume.restrict (Ioo (0 : ℝ) T)) := hprim.1
  have hy_cont : ContinuousOn y (Icc 0 T) := hprim.2.1
  have hy_norm : ‖hy_mem.toLp y‖ ≤ T ^ p.toReal⁻¹ * |c₀| + κ⁻¹ * T * ‖g‖ := hprim.2.2 hy_mem
  let y_lp := hy_mem.toLp y
  let U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)) :=
    smulRightCompLpL one_w2p y_lp
  have hUtm_ex := const_step_weakDeriv hT hκ p c₀ g one_lp rfl hy_mem hy_cont
  let U_tm := hUtm_ex.choose
  have hUtm_spec := hUtm_ex.choose_spec
  have hu_cyl_mem := memLp_prod_mul_of_ne_top (T := T) hp0 hpt (Lp.memLp y_lp) (Lp.memLp one_lp)
  have hv_dt_mem := memLp_prod_mul_of_ne_top (T := T) hp0 hpt (Lp.memLp (κ⁻¹ • g))
    (Lp.memLp one_lp)
  let u_cyl := hu_cyl_mem.1.toLp _; let v_dt := hv_dt_mem.1.toLp _
  have hu_cyl_ae : (u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ y z.2 := by
    filter_upwards [hu_cyl_mem.1.coeFn_toLp, qmp_snd_cyl.ae hy_mem.coeFn_toLp,
      qmp_fst_cyl.ae hone_ae] with z h1 h2 h3; rw [h1, h2, h3, mul_one]
  have hc0_eq : c₀ • one_lp = TauCeti.Wkp.value 2 (wkpConst hΩ_bdd p c₀) :=
    Lp.ext ((smul_one_lp_ae hone_ae c₀).trans (wkpConst_value_ae hΩ_bdd p c₀).symm)
  have hsol : IsStrongNeumannLpSolution Ω T κ p (wkpConst hΩ_bdd p c₀) f
      ⟨U_sp, U_tm, u_cyl, v_dt⟩ :=
    const_step_isStrongSolution hΩ_bdd hκ c₀ hone_ae hone_val
      (isNeumannCompatibleW2p_const hΩ_bdd p 1) (wkpWeakLaplacian_wkpConst hΩ_bdd p 1) hc0_eq
      (coeFn_smulRight_compLpL one_w2p y_lp) hUtm_spec.1 hUtm_spec.2.1 hUtm_spec.2.2.1
      (slice_ae_of_ae_eq_parabolicCylinderMeasure hu_cyl_mem.1.coeFn_toLp)
      (slice_ae_of_ae_eq_parabolicCylinderMeasure hv_dt_mem.1.coeFn_toLp)
      (slice_ae_of_ae_eq_parabolicCylinderMeasure hf_ae)
  have hUsp_bd : ‖U_sp‖ ≤ ‖one_lp‖ * ‖y_lp‖ :=
    (norm_smulRight_compLpL_le one_w2p y_lp).trans_eq
      (by rw [(norm_wkpConst_eq hΩ_bdd 1).trans (congrArg norm hone_val)])
  have hvdt_bd : ‖v_dt‖ = ‖one_lp‖ * (κ⁻¹ * ‖g‖) := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq hv_dt_mem.1.coeFn_toLp, hv_dt_mem.2,
      ← Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl, ← Lp.norm_eq_lpNorm_of_ae_eq EventuallyEq.rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ), mul_comm]
  have hu₀_norm : ‖wkpConst hΩ_bdd p c₀‖ = |c₀| * ‖one_lp‖ := by
    rw [norm_wkpConst_eq, ← hc0_eq, norm_smul, Real.norm_eq_abs]
  have hf_norm : ‖f‖ = ‖g‖ * ‖one_lp‖ := norm_cylinderLp_eq_mul_of_ae_snd hp0 hpt hone_ae hf_ae
  exact ⟨⟨U_sp, U_tm, u_cyl, v_dt⟩, hsol, hu_cyl_ae,
    const_step_arith_bound hT hκ (norm_nonneg _) (norm_nonneg _) hUsp_bd hUtm_spec.2.2.2 hvdt_bd
      hy_norm hu₀_norm hf_norm⟩

private lemma ae_exp_of_primitive_neg_exp {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {T κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℝ}
    (hg_ae : g =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ -κ * Real.exp (-t))
    {u_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_cyl_ae : u_cyl =ᵐ[parabolicCylinderMeasure Ω T]
      fun z ↦ 1 + κ⁻¹ * ∫ s in (0 : ℝ)..z.2, g s) :
    u_cyl =ᵐ[parabolicCylinderMeasure Ω T] fun z ↦ Real.exp (-z.2) := by
  have hg_cont : Continuous (fun t : ℝ ↦ -κ * Real.exp (-t)) :=
    continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  filter_upwards [hu_cyl_ae, qmp_snd_cyl.ae (ae_restrict_mem measurableSet_Ioo)] with z hz1 hz2
  rw [hz1, intervalIntegral.integral_of_le hz2.1.le, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hz2.2.le) le_rfl)
      hg_ae), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz2.1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ κ * Real.exp (-s))
      (f' := fun t ↦ -κ * Real.exp (-t)) (a := 0) (b := z.2)
      (fun s _ ↦ (((hasDerivAt_id s).neg.exp).const_mul κ).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring))
      (hg_cont.intervalIntegrable 0 z.2), neg_zero, Real.exp_zero, mul_one]
  field_simp [hκ.ne']; ring

private lemma exists_exp_cyl_forcing {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (T κ : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_lt : p < ⊤) :
    ∃ (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T)))
      (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
      ((g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ -κ * Real.exp (-t)) ∧
      ((f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ (g : ℝ → ℝ) z.2) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hg_cont : Continuous (fun t : ℝ ↦ -κ * Real.exp (-t)) :=
    continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  have hg_mem : MemLp (fun t : ℝ ↦ -κ * Real.exp (-t)) p (volume.restrict (Ioo (0 : ℝ) T)) :=
    hg_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  let g := hg_mem.toLp _
  have hf_mem := memLp_prod_mul_of_ne_top (T := T) hp0 hp_lt.ne (Lp.memLp g)
    (Lp.memLp (Lp.const p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) (1 : ℝ)))
  refine ⟨g, hf_mem.1.toLp _, hg_mem.coeFn_toLp, ?_⟩
  filter_upwards [hf_mem.1.coeFn_toLp, qmp_fst_cyl.ae
    (Lp.coeFn_const p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) (1 : ℝ))]
    with z h1 h2; rw [h1, h2, Function.const_apply, mul_one]

private lemma exists_strongNeumannLpSolution_exp_witness {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_lt : p < ⊤) :
    ∃ (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T)))
      (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
      (S : StrongNeumannLpTrajectory Ω T p),
      ((g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ -κ * Real.exp (-t)) ∧
      ((f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ (g : ℝ → ℝ) z.2) ∧
      IsStrongNeumannLpSolution Ω T κ p (wkpConst hΩ_bdd p 1) f S ∧
      ((S.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ Real.exp (-z.2)) ∧
      ¬ ((S.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] 0) ∧
      ¬ ((f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] 0) := by
  have hfex := exists_exp_cyl_forcing hΩ_bdd T κ hp_lt
  let g := hfex.choose
  have hfex1 := hfex.choose_spec
  let f := hfex1.choose
  have hg_ae := hfex1.choose_spec.1
  have hf_ae := hfex1.choose_spec.2
  have hcyl_ne : Filter.NeBot
      (ae (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)) := by
    rw [ae_neBot]; intro hz
    have h1 : parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T univ = 0 := by
      rw [hz]; rfl
    rw [parabolicCylinderMeasure_apply_univ] at h1
    exact mul_ne_zero (Ω.isOpen.measure_pos volume hΩ_ne).ne' (ENNReal.ofReal_pos.mpr hT).ne' h1
  have hstep := exists_strongNeumannLpSolution_const_step hΩ_bdd hT hκ p hp_lt 1 g f hf_ae
  let S := hstep.choose
  have hstep1 := hstep.choose_spec
  have hsol := hstep1.1
  have hu_cyl_ae := hstep1.2.1
  have hu_exp := ae_exp_of_primitive_neg_exp (Ω := (Ω : Set (EuclideanSpace ℝ (Fin N))))
    hκ hg_ae hu_cyl_ae
  refine ⟨g, f, S, hg_ae, hf_ae, hsol, hu_exp, ?_, ?_⟩
  · intro hu0; obtain ⟨z, hz1, hz2⟩ := (hu_exp.and hu0).exists
    exact (Real.exp_pos (-z.2)).ne' (hz1.symm.trans hz2)
  · intro hf0; obtain ⟨z, hz1, hz2⟩ :=
      ((hf_ae.trans (qmp_snd_cyl.ae hg_ae)).and hf0).exists
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hκ) (Real.exp_pos _)).ne (hz1.symm.trans hz2)

/-- Spatially homogeneous ODE base-case witness for strong parabolic Neumann `L^p` regularity
with explicit `L^p` norm bound and non-constant witness `c₀ = 1`, `g(t) = -κ exp (-t)`. -/
theorem exists_strongNeumannLpSolution_spatiallyHomogeneous {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty) {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_lt : p < ⊤) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (c₀ : ℝ) (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T)))
        (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
        ((f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ (g : ℝ → ℝ) z.2) →
        ∃ S : StrongNeumannLpTrajectory Ω T p,
          IsStrongNeumannLpSolution Ω T κ p (wkpConst hΩ_bdd p c₀) f S ∧
          ((S.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T]
            fun z ↦ c₀ + κ⁻¹ * ∫ s in (0 : ℝ)..z.2, (g : ℝ → ℝ) s) ∧
          ‖S.sp‖ + ‖S.tm‖ + ‖S.dt‖ ≤ C * (‖wkpConst hΩ_bdd p c₀‖ + ‖f‖)) ∧
    (∃ (g : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T)))
      (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
      (S : StrongNeumannLpTrajectory Ω T p),
      ((g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ -κ * Real.exp (-t)) ∧
      ((f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ (g : ℝ → ℝ) z.2) ∧
      IsStrongNeumannLpSolution Ω T κ p (wkpConst hΩ_bdd p 1) f S ∧
      ((S.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ Real.exp (-z.2)) ∧
      ¬ ((S.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] 0) ∧
      ¬ ((f : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] 0)) :=
  ⟨⟨2 * T ^ p.toReal⁻¹ + 2 * κ⁻¹ * T + 2 * κ⁻¹ + 1, by positivity, fun c₀ g f hf ↦
    exists_strongNeumannLpSolution_const_step hΩ_bdd hT hκ p hp_lt c₀ g f hf⟩,
    exists_strongNeumannLpSolution_exp_witness hΩ_bdd hΩ_ne hT hκ hp_lt⟩

private lemma abs_ode_damped_bound {T κ y₀ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    {b g y : ℝ → ℝ} (hb_nn : ∀ t ∈ Icc 0 T, 0 ≤ b t) (hb_int : IntervalIntegrable b volume 0 T)
    (hg_int : IntegrableOn g (Ioo 0 T) volume) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, κ⁻¹ * (g s - b s * y s)) :
    ∀ t ∈ Icc 0 T, |y t| ≤ |y₀| + 2 * κ⁻¹ * ∫ s in Ioo 0 T, |g s| := by
  have hrhs_ii : IntervalIntegrable (fun s ↦ κ⁻¹ * (g s - b s * y s)) volume 0 T :=
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg_int).sub
      (hb_int.mul_continuousOn (uIcc_of_le hT.le ▸ hy_cont))).const_mul κ⁻¹
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT.le) (continuous_abs.comp_continuousOn hy_cont)
  have hsub : uIcc 0 t_max ⊆ uIcc 0 T :=
    uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht_max_mem)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 t_max :=
    (((LipschitzWith.const y₀).lipschitzOnWith.absolutelyContinuousOnInterval (a := 0)
      (b := t_max)).add ((hrhs_ii.mono_set hsub).absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc)).congr fun s hs ↦ (hy_eq s ((uIcc_of_le hT.le) ▸ (hsub hs))).symm
  have hy_der : ∀ᵐ s, s ∈ uIoc 0 t_max → HasDerivAt y (κ⁻¹ * (g s - b s * y s)) s := by
    filter_upwards [(hrhs_ii.mono_set hsub).ae_hasDerivAt_integral, volume.ae_ne t_max]
      with s hs hst hmem
    have hs_Ioc : s ∈ Ioc 0 t_max := uIoc_of_le ht_max_mem.1 ▸ hmem
    refine ((hs (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add y₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs_Ioc.1 (lt_of_le_of_ne hs_Ioc.2 hst)] with r hr
    exact hy_eq r ⟨hr.1.le, hr.2.le.trans ht_max_mem.2⟩
  have hsq_eq := hy_ac.integral_fderiv_apply_eq_sub hy_der
    (φ := fun r : ℝ ↦ r * r) (contDiff_id.mul contDiff_id)
  rw [show y 0 = y₀ by rw [hy_eq 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, add_zero]]
    at hsq_eq
  let M : ℝ := |y t_max|; let I_g : ℝ := ∫ s in Ioo 0 T, |g s|
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_le : ∫ s in (0 : ℝ)..t_max, fderiv ℝ (fun r : ℝ ↦ r * r) (y s)
      (κ⁻¹ * (g s - b s * y s)) ≤ 2 * M * (κ⁻¹ * I_g) := by
    have hfd : ∀ r v : ℝ, fderiv ℝ (fun x : ℝ ↦ x * x) r v = 2 * r * v := fun r v ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ x * x) (2 * r) r :=
        ((hasDerivAt_id r).mul (hasDerivAt_id r)).congr_deriv (by simp; ring)
      rw [hd.hasFDerivAt.fderiv]; simp [smul_eq_mul]; ring
    simp_rw [hfd]; rw [intervalIntegral.integral_of_le ht_max_mem.1, integral_Ioc_eq_integral_Ioo]
    have h1_int : IntegrableOn (fun s ↦ 2 * y s * (κ⁻¹ * (g s - b s * y s))) (Ioo 0 t_max)
        volume := (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_max_mem.1).mp
          (((hrhs_ii.mono_set hsub).continuousOn_mul
            ((uIcc_of_le hT.le ▸ hy_cont).mono hsub)).const_mul 2)).congr_fun
          (fun s _ ↦ by ring) measurableSet_Ioo)
    have h2_int : IntegrableOn (fun s ↦ 2 * M * κ⁻¹ * |g s|) (Ioo 0 T) volume :=
      hg_int.norm.const_mul (2 * M * κ⁻¹)
    refine (integral_mono_ae h1_int (h2_int.mono_set (Ioo_subset_Ioo_right ht_max_mem.2)) ?_).trans
      ((setIntegral_mono_set h2_int (.of_forall fun _ ↦ by positivity)
        (.of_forall (Ioo_subset_Ioo_right ht_max_mem.2))).trans_eq
          (by rw [integral_const_mul]; ring))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht_max_mem.2⟩
    have hterm1 : 2 * κ⁻¹ * (y s * g s) ≤ 2 * M * κ⁻¹ * |g s| :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (ht_max hsT) (abs_nonneg _)))) (by positivity)).trans_eq
        (by dsimp [M]; ring)
    have hterm2 : 0 ≤ 2 * κ⁻¹ * (b s * (y s * y s)) :=
      mul_nonneg (by positivity) (mul_nonneg (hb_nn s hsT) (mul_self_nonneg _))
    change 2 * y s * (κ⁻¹ * (g s - b s * y s)) ≤ 2 * M * κ⁻¹ * |g s|; linarith
  let A : ℝ := κ⁻¹ * I_g
  have hM_sq : M ^ 2 ≤ |y₀| ^ 2 + 2 * M * A := by
    rw [show M ^ 2 = y t_max * y t_max by rw [sq_abs, sq],
      show |y₀| ^ 2 = y₀ * y₀ by rw [sq_abs, sq]]; linarith
  have hle_M : M - A ≤ |y₀| + A := by
    by_contra! hgt; nlinarith [show 0 ≤ 2 * |y₀| * A by positivity,
      mul_pos (sub_pos.mpr hgt)
        (by linarith [show 0 ≤ |y₀| + A by positivity] : 0 < (M - A) + (|y₀| + A))]
  intro t ht; have hmt : |y t| ≤ M := ht_max ht; dsimp only [A, I_g] at hle_M; linarith

/-- Spatially homogeneous damped ODE witness with an explicit `β`-independent `L^∞` bound. -/
theorem exists_linfty_bound_damped_spatiallyHomogeneous {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y₀ : ℝ) (b : ℝ → ℝ)
        (g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) T))) (y : ℝ → ℝ)
        (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (F : Lp ℝ (ENNReal.ofReal q)
          (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
        (∀ t ∈ Icc 0 T, 0 ≤ b t) → IntervalIntegrable b volume 0 T → ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, κ⁻¹ * ((g : ℝ → ℝ) s - b s * y s)) →
        ((u₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun _ ↦ y₀) →
        ((F : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ (g : ℝ → ℝ) z.2) →
        ∃ u_top : Lp ℝ ⊤ (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T),
          ((u_top : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] fun z ↦ y z.2) ∧
          ‖u_top‖ ≤ C * (‖u₀‖ + ‖F‖) := by
  let pq : ℝ≥0∞ := ENNReal.ofReal q
  have hpq1 : 1 ≤ pq := by
    dsimp [pq]; rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
  have : Fact (1 ≤ pq) := ⟨hpq1⟩
  have hpq0 : pq ≠ 0 := (zero_lt_one.trans_le hpq1).ne'; have hpqt : pq ≠ ⊤ := ENNReal.ofReal_ne_top
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hμ_ne := ne_zero_restrict_open Ω.isOpen hΩ_ne
  let one_q : Lp ℝ pq (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := Lp.const pq _ 1
  have hone_q_ae : (one_q : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun _ ↦ (1 : ℝ) := Lp.coeFn_const pq _ 1
  have hone_q_pos : 0 < ‖one_q‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hone_q_ae, eLpNorm_const (1 : ℝ) hpq0 hμ_ne]
    simp only [eNorm_one, one_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ]
    exact Real.rpow_pos_of_pos
      (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne) _
  let K_g : ℝ := 2 * κ⁻¹ * T ^ (1 - 1 / pq.toReal) * ‖one_q‖⁻¹; let C : ℝ := max 1 K_g + 1
  refine ⟨C, by positivity, fun y₀ b g y u₀ F hb_nn hb_int hy_c hy_eq hu₀_ae hF_ae ↦ ?_⟩
  have hu₀_norm : ‖u₀‖ = |y₀| := by
    rw [Lp.norm_def, eLpNorm_congr_ae hu₀_ae, eLpNorm_const y₀ ENNReal.top_ne_zero hμ_ne]
    simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg y₀)]
  have hF_norm : ‖F‖ = ‖g‖ * ‖one_q‖ := norm_cylinderLp_eq_mul_of_ae_snd hpq0 hpqt hone_q_ae hF_ae
  have hy_bd := abs_ode_damped_bound hT hκ hb_nn hb_int ((Lp.memLp g).integrable hpq1) hy_c hy_eq
  let B_y : ℝ := |y₀| + K_g * (‖g‖ * ‖one_q‖)
  have hu_ae_bd : ∀ᵐ z : EuclideanSpace ℝ (Fin N) × ℝ ∂parabolicCylinderMeasure ↑Ω T,
      ‖y z.2‖ ≤ B_y :=
    (qmp_snd_cyl.ae (ae_restrict_mem measurableSet_Ioo)).mono fun z hz ↦ by
      rw [Real.norm_eq_abs]
      have h2 : 2 * κ⁻¹ * ∫ s in Ioo 0 T, |(g : ℝ → ℝ) s| ≤ K_g * (‖g‖ * ‖one_q‖) :=
        (mul_le_mul_of_nonneg_left (integral_norm_Ioo_le hT g) (by positivity)).trans_eq (by
          dsimp [K_g, pq]; field_simp [hone_q_pos.ne'])
      linarith [hy_bd z.2 (Ioo_subset_Icc_self hz)]
  have hu_mem : MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ y z.2) ⊤
      (parabolicCylinderMeasure ↑Ω T) :=
    MemLp.of_bound (((hy_c.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).comp_quasiMeasurePreserving qmp_snd_cyl)
      B_y hu_ae_bd
  refine ⟨hu_mem.toLp _, hu_mem.coeFn_toLp, (Lp.norm_top_le_of_ae_bound (c := B_y) (by positivity)
    ((hu_mem.coeFn_toLp.and hu_ae_bd).mono fun _ ⟨h1, h2⟩ ↦ by rwa [h1])).trans ?_⟩
  rw [hu₀_norm, hF_norm]; dsimp only [B_y]
  have h1 : |y₀| ≤ C * |y₀| :=
    le_mul_of_one_le_left (abs_nonneg _) ((le_max_left 1 K_g).trans (by linarith))
  have h2 : K_g * (‖g‖ * ‖one_q‖) ≤ C * (‖g‖ * ‖one_q‖) :=
    mul_le_mul_of_nonneg_right ((le_max_right 1 K_g).trans (by linarith))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith

private lemma integral_cyl_snd_mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) {T : ℝ} {h : ℝ → ℝ}
    (hh : Integrable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ h z.2) (parabolicCylinderMeasure Ω T))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : Continuous ψ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ z, h z.2 * ψ z.1 * g z.2 ∂parabolicCylinderMeasure Ω T =
      (∫ x in Ω, ψ x) * ∫ t in Ioo 0 T, g t * h t := by
  rw [integral_parabolicCylinderMeasure_mul hΩ hh hψ hg, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [integral_const_mul]; ring)

/-- Anti-damping blowup sharpness counterexample on `B(0, 1) ⊆ ℝ^N`: `u_m(x, t) = exp (m t / κ)`
with `β_m ≡ -m` shows `β ≥ 0` cannot be dropped for any `β`-independent `L^∞` bound. -/
theorem not_uniform_linfty_bound_antidamping_ball {N : ℕ} {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) :
    (∀ m : ℕ, ∃ (uLinftyL2 : Lp
          (Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
          ⊤ (volume.restrict (Ioo (0 : ℝ) T)))
        (uH1 : Lp (TauCeti.W1p volume ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ 2) 2
          (volume.restrict (Ioo (0 : ℝ) T))),
        MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.exp ((m : ℝ) * z.2 / κ)) 2
          (parabolicCylinderMeasure (Metric.ball 0 1) T) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (uLinftyL2 t : _ → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
            fun _ ↦ Real.exp ((m : ℝ) * t / κ)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)]
            fun _ ↦ Real.exp ((m : ℝ) * t / κ)) ∧
        ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
          ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
            -κ * (∫ z, Real.exp ((m : ℝ) * z.2 / κ) * ψ z.1 * deriv φ z.2
                ∂parabolicCylinderMeasure (Metric.ball 0 1) T) -
              κ * φ 0 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, (1 : ℝ) * ψ x) +
              (∫ t in Ioo 0 T, φ t * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
                  inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) +
              (∫ z, (-(m : ℝ)) * Real.exp ((m : ℝ) * z.2 / κ) * ψ z.1 * φ z.2
                ∂parabolicCylinderMeasure (Metric.ball 0 1) T) = 0) ∧
    (¬ ∃ C : ℝ, ∀ m : ℕ,
      lpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.exp ((m : ℝ) * z.2 / κ)) ⊤
        (parabolicCylinderMeasure (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) T) ≤
      C * lpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) ⊤
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))) := by
  let B_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let B : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  have hB_bdd : Bornology.IsBounded B := Metric.isBounded_ball
  have hB_ne : B.Nonempty := Metric.nonempty_ball.mpr zero_lt_one
  have := isFiniteMeasure_restrict_of_isBounded hB_bdd
  have := isFiniteMeasure_parabolicCylinderMeasure hB_bdd T
  have hμ_ne := ne_zero_restrict_open Metric.isOpen_ball hB_ne
  constructor
  · intro m; let em : ℝ → ℝ := fun t ↦ Real.exp ((m : ℝ) * t / κ)
    have hem_cont : Continuous em :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const κ)
    have hem_top : MemLp em ⊤ (volume.restrict (Ioo (0 : ℝ) T)) :=
      hem_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self ⊤
    have hem_2 : MemLp em 2 (volume.restrict (Ioo (0 : ℝ) T)) := hem_top.mono_exponent le_top
    let one_h1 : TauCeti.W1p volume B_open 2 := TauCeti.W1p.const 1
    let one_l2 : Lp ℝ 2 (volume.restrict B) := Lp.const 2 (volume.restrict B) 1
    have hone_ae : (one_l2 : _ → ℝ) =ᵐ[volume.restrict B] fun _ ↦ (1 : ℝ) := Lp.coeFn_const 2 _ 1
    let L_l2 := (ContinuousLinearMap.id ℝ ℝ).smulRight one_l2
    let L_h1 := (ContinuousLinearMap.id ℝ ℝ).smulRight one_h1
    let uLinftyL2 := L_l2.compLpL ⊤ (volume.restrict (Ioo (0 : ℝ) T)) (hem_top.toLp em)
    let uH1 := L_h1.compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (hem_2.toLp em)
    have h_l2 : MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ em z.2) 2
        (parabolicCylinderMeasure B T) :=
      (memLp_prod_mul_of_ne_top (Ω := B) (T := T) two_ne_zero ENNReal.ofNat_ne_top
        hem_2 (Lp.memLp one_l2)).1.ae_eq
        ((qmp_fst_cyl.ae hone_ae).mono fun z hz ↦ by dsimp only; rw [hz, mul_one])
    refine ⟨uLinftyL2, uH1, h_l2, ?_, ?_, fun φ hφ hφT ψ hψ ↦ ?_⟩
    · filter_upwards [L_l2.coeFn_compLpL (hem_top.toLp em), hem_top.coeFn_toLp] with t h1 h2
      exact (EventuallyEq.of_eq (congrArg (fun q : Lp ℝ 2 _ ↦ (q : _ → ℝ))
        (by rw [h1, h2]; rfl : uLinftyL2 t = (em t) • one_l2))).trans (smul_one_lp_ae hone_ae _)
    · filter_upwards [L_h1.coeFn_compLpL (hem_2.toLp em), hem_2.coeFn_toLp] with t h1 h2
      have hv_smul : TauCeti.W1p.value ((em t) • one_h1) = (em t) • one_l2 := by
        rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.value_const]; rfl
      exact (EventuallyEq.of_eq (congrArg (fun q : Lp ℝ 2 _ ↦ (q : _ → ℝ))
        (by rw [h1, h2]; exact hv_smul : TauCeti.W1p.value (uH1 t) = (em t) • one_l2))).trans
        (smul_one_lp_ae hone_ae _)
    · have hgrad0 : ∫ t in Ioo 0 T, φ t *
          ∫ x in B, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x) = 0 := by
        refine integral_eq_zero_of_ae ((L_h1.coeFn_compLpL (hem_2.toLp em)).mono fun t ht ↦ ?_)
        have hg0 : TauCeti.W1p.gradient (uH1 t) = 0 := by
          rw [ht]; change TauCeti.W1p.gradient ((hem_2.toLp em t) • one_h1) = 0
          rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
            TauCeti.W1p.gradient_const, smul_zero]
        have hint0 : ∫ x in B, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x) = 0 := by
          rw [hg0]
          exact integral_eq_zero_of_ae ((Lp.coeFn_zero _ 2 _).mono fun x hx ↦ by
            change inner ℝ ((0 : Lp _ 2 _) x) (gradient ψ x) = 0
            rw [hx, Pi.zero_apply, inner_zero_left])
        change φ t * _ = 0; rw [hint0, mul_zero]
      have hi1 : IntervalIntegrable (fun t ↦ deriv φ t * em t) volume 0 T :=
        ((hφ.continuous_deriv le_rfl).mul hem_cont).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun t ↦ φ t * ((m : ℝ) / κ * em t)) volume 0 T :=
        (hφ.continuous.mul (continuous_const.mul hem_cont)).intervalIntegrable 0 T
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ φ t * em t)
        (f' := fun t ↦ deriv φ t * em t + φ t * ((m : ℝ) / κ * em t)) (a := 0) (b := T)
        (fun t _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s / κ) ((m : ℝ) * 1 / κ) t :=
            ((hasDerivAt_id t).const_mul (m : ℝ)).div_const κ
          exact (hφ.differentiable one_ne_zero t).hasDerivAt.mul
            (hlin.exp.congr_deriv (by ring)))
        (hi1.add hi2)
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, hφT, zero_mul, show em 0 = 1 by simp [em], mul_one,
        zero_sub] at hftc
      let Iψ : ℝ := ∫ x in B, ψ x
      have h2_cyl : ∫ z, (-(m : ℝ)) * em z.2 * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure B T =
          Iψ * (-(m : ℝ) * ∫ t in Ioo 0 T, φ t * em t) := by
        rw [integral_cyl_snd_mul (h := fun t ↦ (-(m : ℝ)) * em t) hB_bdd
          ((h_l2.integrable one_le_two).const_mul (-(m : ℝ))) hψ.continuous hφ.continuous]
        refine congrArg (Iψ * ·) ?_
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
      have hdem : ∫ t in Ioo 0 T, φ t * ((m : ℝ) / κ * em t) =
          ((m : ℝ) / κ) * ∫ t in Ioo 0 T, φ t * em t := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
      have hcancel : κ * ((m : ℝ) / κ) = (m : ℝ) := by field_simp [hκ.ne']
      have hstep (a b c d e f g : ℝ) (h1 : a = Iψ * d) (h2 : b = Iψ) (h3 : c = 0)
          (h4 : e = Iψ * (-(m : ℝ) * f)) (h5 : g = (m : ℝ) / κ * f) (h6 : d + g = -φ 0) :
          -κ * a - κ * φ 0 * b + c + e = 0 := by
        subst h1 h2 h3 h4 h5
        calc -κ * (Iψ * d) - κ * φ 0 * Iψ + 0 + Iψ * (-(m : ℝ) * f)
            = Iψ * (κ * (-d - φ 0) - (m : ℝ) * f) := by ring
          _ = Iψ * ((κ * ((m : ℝ) / κ) - (m : ℝ)) * f) := by
              rw [show -d - φ 0 = (m : ℝ) / κ * f by linarith]; ring
          _ = 0 := by rw [hcancel, sub_self, zero_mul, mul_zero]
      exact hstep _ _ _ _ _ _ _ (integral_cyl_snd_mul hB_bdd (h_l2.integrable one_le_two)
        hψ.continuous (hφ.continuous_deriv le_rfl)) (by simp [Iψ, B]) hgrad0 h2_cyl hdem hftc
  · rintro ⟨C, hC⟩
    have h1_norm : lpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) ⊤ (volume.restrict B) = 1 :=
      by rw [lpNorm, eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hμ_ne]; simp
    have hlower (m : ℕ) : Real.exp ((m : ℝ) * T / (2 * κ)) ≤
        lpNorm (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ Real.exp ((m : ℝ) * z.2 / κ)) ⊤
          (parabolicCylinderMeasure B T) := by
      let u_m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun z ↦ Real.exp ((m : ℝ) * z.2 / κ)
      have hem_m : Continuous (fun t : ℝ ↦ Real.exp ((m : ℝ) * t / κ)) :=
        Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const κ)
      obtain ⟨M_e, hMe⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        hem_m.continuousOn
      have hum_mem : MemLp u_m ⊤ (parabolicCylinderMeasure B T) :=
        MemLp.of_bound ((hem_m.comp continuous_snd).aestronglyMeasurable) M_e
          (qmp_snd_cyl.ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            hMe t (Ioo_subset_Icc_self ht)))
      have hae_le : ∀ᵐ z ∂parabolicCylinderMeasure B T,
          |u_m z| ≤ lpNorm u_m ⊤ (parabolicCylinderMeasure B T) :=
        (ae_le_lpNorm_exponent_top hum_mem).mono fun _ hz ↦ by simpa [Real.norm_eq_abs] using hz
      let S_up : Set (EuclideanSpace ℝ (Fin N) × ℝ) := B ×ˢ Ioo (T / 2) T
      have hSup_meas : MeasurableSet S_up :=
        Metric.isOpen_ball.measurableSet.prod measurableSet_Ioo
      have hSup_pos : parabolicCylinderMeasure B T S_up ≠ 0 := by
        rw [parabolicCylinderMeasure_prod, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
          inter_self, Measure.restrict_apply measurableSet_Ioo,
          inter_eq_self_of_subset_left
            (Ioo_subset_Ioo_left (by linarith) : Ioo (T / 2) T ⊆ Ioo 0 T), Real.volume_Ioo]
        exact mul_ne_zero (Metric.isOpen_ball.measure_pos volume hB_ne).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hne_up : Filter.NeBot (ae ((parabolicCylinderMeasure B T).restrict S_up)) := by
        rw [ae_neBot]; intro hz
        have h0 : ((parabolicCylinderMeasure B T).restrict S_up) univ = 0 := by rw [hz]; rfl
        rw [Measure.restrict_apply_univ] at h0; exact hSup_pos h0
      obtain ⟨z, hz_le, hz_mem⟩ :=
        (Filter.Eventually.and (ae_mono Measure.restrict_le_self hae_le)
          (ae_restrict_mem hSup_meas)).exists
      refine (Real.exp_le_exp.mpr ?_).trans ((abs_of_pos (Real.exp_pos _)).symm.trans_le hz_le)
      calc (m : ℝ) * T / (2 * κ) = ((m : ℝ) * (T / 2)) / κ := by ring
        _ ≤ ((m : ℝ) * z.2) / κ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz_mem.2.1.le (Nat.cast_nonneg m)) hκ.le
    obtain ⟨m, hm⟩ := exists_nat_gt ((max C 0 + 1) * (2 * κ / T))
    have hm_gt : max C 0 + 1 < (m : ℝ) * T / (2 * κ) := by
      have hpos : 0 < 2 * κ / T := by positivity
      calc max C 0 + 1 = ((max C 0 + 1) * (2 * κ / T)) / (2 * κ / T) :=
            (mul_div_cancel_right₀ _ hpos.ne').symm
        _ < (m : ℝ) / (2 * κ / T) := div_lt_div_of_pos_right hm hpos
        _ = (m : ℝ) * T / (2 * κ) := by field_simp [hT.ne', hκ.ne']
    have hbd_m := hC m; rw [h1_norm, mul_one] at hbd_m
    linarith [hlower m, Real.add_one_le_exp ((m : ℝ) * T / (2 * κ)), le_max_left C 0]

end TauCeti.PDE
