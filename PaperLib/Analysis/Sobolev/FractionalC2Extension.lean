module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.RestrictionRKHS
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Classical `C²` Regularity, Directional Derivative Operators, and Canonical Domain Extensions

Develops higher-order classical `C^k` smoothness of supercritical real fractional Sobolev
reproducing kernel Hilbert spaces `TauCeti.RealFracSobolevRKHS E s` when `dim E + 2k < 2s`,
bounded first- and second-order directional derivative operators on `TauCeti.RealFracSobolevRKHS`,
uniform `L^∞(E)` bounds via orthonormal-basis expansions, and the canonical minimum-norm `C²`
extension `FractionalSobolev.c2Ext` on `TauCeti.RealFracSobolevOn E s Ω` together with closure
uniqueness on open domains, smooth cutoff lifting, and sharpness witnesses.

See H. Triebel, *Theory of Function Spaces*, Birkhäuser (1983), and P. Grisvard, *Elliptic
Problems in Nonsmooth Domains*, SIAM (2011).

## Main declarations

* Higher-order RKHS smoothness: `FractionalSobolev.coe_mem_realSobolevFunctions`,
  `FractionalSobolev.exists_rkhs_coe_eq`, `FractionalSobolev.contDiff_rkhs`,
  `FractionalSobolev.contDiff_one_rkhs`, `FractionalSobolev.contDiff_two_rkhs`.
* Bounded directional derivative operators and uniform bounds:
  `FractionalSobolev.fderivRKHS`, `FractionalSobolev.toZeroAtInftyCLM_fderivRKHS`,
  `FractionalSobolev.fderiv2RKHS`, `FractionalSobolev.exists_rkhs_sup_bound`,
  `FractionalSobolev.exists_rkhs_fderiv_bound`, `FractionalSobolev.exists_rkhs_fderiv2_bound`.
* Canonical `C²` domain extension and closure uniqueness:
  `FractionalSobolev.c2Ext`, `FractionalSobolev.c2Ext_eq_on`, `FractionalSobolev.contDiff_c2Ext`,
  `FractionalSobolev.c2Ext_unique_on_closure`, `FractionalSobolev.exists_c2Ext_sup_bounds`,
  `FractionalSobolev.exists_realFracSobolevOn_c2Ext_eq_on_closure`.
* Non-vacuity and sharpness witnesses:
  `FractionalSobolev.exists_planar_ball_c2Ext_witness`,
  `FractionalSobolev.not_contDiff_one_c2Ext_five_eighths`,
  `FractionalSobolev.not_exists_sup_bound_Ioo_of_lt_half`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology ZeroAtInfty

namespace FractionalSobolev

section CalculusHelper

private lemma continuous_fderiv2_of_contDiff_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w : E) :
    Continuous (fun x : E ↦ fderiv ℝ (fun y : E ↦ fderiv ℝ f y v) x w) := by
  have hf1 : ContDiff ℝ 1 (fun y : E ↦ fderiv ℝ f y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  exact (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma clm_apply_eq_sum_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (L : E →L[ℝ] ℝ) (v : E) : L v = ∑ i : ι, ⟪b i, v⟫_ℝ * L (b i) := by
  conv_lhs => rw [(b.sum_repr' v).symm]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul]

end CalculusHelper

section EuclideanSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Higher-Order Classical Smoothness of `RealFracSobolevRKHS` -/

section Smoothness

variable {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]

/-- The continuous function underlying any element of `TauCeti.RealFracSobolevRKHS E s`
(`dim E / 2 < s`) belongs to `TemperedDistribution.realSobolevFunctions E s 2`. -/
theorem coe_mem_realSobolevFunctions (u : TauCeti.RealFracSobolevRKHS E s) :
    (u : E → ℝ) ∈ TemperedDistribution.realSobolevFunctions E s 2 := by
  refine TemperedDistribution.mem_realSobolevFunctions.mpr ⟨u.toSobolev.toLp, ?_,
    u.toSobolev.mem_sobolev⟩
  exact (TauCeti.RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM Fact.out u.toSobolev).trans
    (.of_forall fun x ↦ (TauCeti.RealFracSobolevRKHS.coe_apply u x).symm)

/-- Every continuous function in `TemperedDistribution.realSobolevFunctions E s 2`
(`dim E / 2 < s`) is realized everywhere on `E` by an element of
`TauCeti.RealFracSobolevRKHS E s`. -/
theorem exists_rkhs_coe_eq {f : E → ℝ} (hf : f ∈ TemperedDistribution.realSobolevFunctions E s 2)
    (hcont : Continuous f) : ∃ w : TauCeti.RealFracSobolevRKHS E s, (w : E → ℝ) = f := by
  obtain ⟨v, hv_ae, hv_sob⟩ := TemperedDistribution.mem_realSobolevFunctions.mp hf
  let w : TauCeti.RealFracSobolevRKHS E s := ⟨⟨v, hv_sob⟩⟩
  have hw_ae : v =ᵐ[volume] (w : E → ℝ) :=
    (TauCeti.RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM Fact.out w.toSobolev).trans
      (.of_forall fun x ↦ (TauCeti.RealFracSobolevRKHS.coe_apply w x).symm)
  exact ⟨w, (Continuous.ae_eq_iff_eq (volume : Measure E)
    (TauCeti.RealFracSobolevRKHS.continuous w) hcont).mp (hw_ae.symm.trans hv_ae)⟩

/-- Higher-order classical Sobolev smoothness on `TauCeti.RealFracSobolevRKHS E s`: whenever
`dim E + 2k < 2s`, every element `u` is of class `C^k` on `E`. -/
theorem contDiff_rkhs {k : ℕ} (hs : (Module.finrank ℝ E : ℝ) + 2 * (k : ℝ) < 2 * s)
    (u : TauCeti.RealFracSobolevRKHS E s) : ContDiff ℝ k (u : E → ℝ) := by
  exact TemperedDistribution.contDiff_of_mem_realSobolevFunctions hs
    (coe_mem_realSobolevFunctions u) (TauCeti.RealFracSobolevRKHS.continuous u)

/-- First-order classical smoothness on `TauCeti.RealFracSobolevRKHS E s` (`dim E / 2 < s - 1`). -/
theorem contDiff_one_rkhs (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1)
    (u : TauCeti.RealFracSobolevRKHS E s) : ContDiff ℝ 1 (u : E → ℝ) := by
  have h1 : (Module.finrank ℝ E : ℝ) + 2 * ((1 : ℕ) : ℝ) < 2 * s := by push_cast; linarith
  simpa using contDiff_rkhs h1 u

/-- Second-order classical smoothness on `TauCeti.RealFracSobolevRKHS E s` (`dim E / 2 < s - 2`). -/
theorem contDiff_two_rkhs (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2)
    (u : TauCeti.RealFracSobolevRKHS E s) : ContDiff ℝ 2 (u : E → ℝ) := by
  have h2 : (Module.finrank ℝ E : ℝ) + 2 * ((2 : ℕ) : ℝ) < 2 * s := by push_cast; linarith
  simpa using contDiff_rkhs h2 u

end Smoothness

/-! ### 2. Bounded Directional Derivative Operators on `RealFracSobolevRKHS` -/

private lemma exists_fderiv_rkhs {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1) (v : E)
    (u : TauCeti.RealFracSobolevRKHS E s) :
    let _ : Fact ((Module.finrank ℝ E : ℝ) / 2 < s) := ⟨by linarith⟩
    let _ : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
    ∃ w : TauCeti.RealFracSobolevRKHS E (s - 1),
      (w : E → ℝ) = fun x ↦ fderiv ℝ (u : E → ℝ) x v := by
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s) := ⟨by linarith⟩
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
  have hcd : ContDiff ℝ 1 (u : E → ℝ) := contDiff_one_rkhs hs u
  have hs0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hmem_s : (u : E → ℝ) ∈ TemperedDistribution.realSobolevFunctions E ((s - 1) + 1) 2 := by
    simpa [sub_add_cancel] using coe_mem_realSobolevFunctions u
  exact exists_rkhs_coe_eq (TemperedDistribution.fderiv_apply_mem_realSobolevFunctions
    ENNReal.one_lt_two ENNReal.ofNat_ne_top hs0 hcd hmem_s v)
    ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private def fderivRKHSLinear {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1) (v : E) :
    TauCeti.RealFracSobolevRKHS E s →ₗ[ℝ] TauCeti.RealFracSobolevRKHS E (s - 1) where
  toFun u := (exists_fderiv_rkhs hs v u).choose
  map_add' u₁ u₂ := by
    have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s) := ⟨by linarith⟩
    have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
    apply DFunLike.coe_injective; ext x
    rw [congrFun (exists_fderiv_rkhs hs v (u₁ + u₂)).choose_spec x, RKHS.coe_add, RKHS.coe_add,
      Pi.add_apply, congrFun (exists_fderiv_rkhs hs v u₁).choose_spec x,
      congrFun (exists_fderiv_rkhs hs v u₂).choose_spec x,
      fderiv_add ((contDiff_one_rkhs hs u₁).differentiable one_ne_zero x)
        ((contDiff_one_rkhs hs u₂).differentiable one_ne_zero x), add_apply]
  map_smul' c u := by
    have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s) := ⟨by linarith⟩
    have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
    apply DFunLike.coe_injective; ext x
    rw [RingHom.id_apply, congrFun (exists_fderiv_rkhs hs v (c • u)).choose_spec x,
      RKHS.coe_smul, RKHS.coe_smul, Pi.smul_apply,
      congrFun (exists_fderiv_rkhs hs v u).choose_spec x,
      fderiv_const_smul ((contDiff_one_rkhs hs u).differentiable one_ne_zero x), smul_apply]

private lemma fderivRKHSLinear_coe {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1)] (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1)
    (v : E) (u : TauCeti.RealFracSobolevRKHS E s) :
    (fderivRKHSLinear hs v u : E → ℝ) = fun x ↦ fderiv ℝ (u : E → ℝ) x v :=
  (exists_fderiv_rkhs hs v u).choose_spec

private lemma line_ftc_rkhs {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1)] (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1)
    (v : E) (u : TauCeti.RealFracSobolevRKHS E s) (x : E) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, fderivRKHSLinear hs v u (x + τ • v) = u (x + t • v) - u x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (f := fun τ : ℝ ↦ u (x + τ • v))
    (f' := fun τ : ℝ ↦ fderivRKHSLinear hs v u (x + τ • v)) (fun τ _ ↦ ?_) ?_
  · simpa using h
  · rw [congrFun (fderivRKHSLinear_coe hs v u) (x + τ • v)]
    exact ((contDiff_one_rkhs hs u).differentiable one_ne_zero (x + τ • v)).hasFDerivAt
      |>.comp_hasDerivAt τ (by simpa using ((hasDerivAt_id τ).smul_const v).const_add x)
  · exact ((TauCeti.RealFracSobolevRKHS.continuous (fderivRKHSLinear hs v u)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 t

private lemma tendsto_apply_of_tendsto_rkhs {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {u : ℕ → TauCeti.RealFracSobolevRKHS E s} {u₀ : TauCeti.RealFracSobolevRKHS E s}
    (hu : Tendsto u atTop (𝓝 u₀)) (x : E) : Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)) := by
  let C : ℝ := ‖TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s) Fact.out‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul C)
  simpa [Real.norm_eq_abs, RKHS.coe_sub] using
    TauCeti.RealFracSobolevRKHS.abs_le_opNorm_mul_norm (u n - u₀) x

private lemma fderivRKHSLinear_closedGraph {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1)
    (v : E) (u : ℕ → TauCeti.RealFracSobolevRKHS E s)
    (u₀ : TauCeti.RealFracSobolevRKHS E s) (w : TauCeti.RealFracSobolevRKHS E (s - 1))
    (hu : Tendsto u atTop (𝓝 u₀)) (hw : Tendsto (fderivRKHSLinear hs v ∘ u) atTop (𝓝 w)) :
    w = fderivRKHSLinear hs v u₀ := by
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s) := ⟨by linarith⟩
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
  apply DFunLike.coe_injective; rw [fderivRKHSLinear_coe hs v u₀]; ext x
  let C₁ : ℝ := ‖TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s - 1) hs‖
  have hw_cont : Continuous (fun τ : ℝ ↦ w (x + τ • v)) :=
    (TauCeti.RealFracSobolevRKHS.continuous w).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hint_eq (t : ℝ) : ∫ τ in (0 : ℝ)..t, w (x + τ • v) = u₀ (x + t • v) - u₀ x := by
    have hlhs := (tendsto_apply_of_tendsto_rkhs hu (x + t • v)).sub
      (tendsto_apply_of_tendsto_rkhs hu x)
    have hrhs : Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..t, fderivRKHSLinear hs v (u n) (x + τ • v))
        atTop (𝓝 (∫ τ in (0 : ℝ)..t, w (x + τ • v))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul C₁).mul_const |t - 0|)
      have hi₁ : IntervalIntegrable (fun τ : ℝ ↦ fderivRKHSLinear hs v (u n) (x + τ • v))
          volume 0 t :=
        ((TauCeti.RealFracSobolevRKHS.continuous (fderivRKHSLinear hs v (u n))).comp
          (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_sub hi₁ (hw_cont.intervalIntegrable (μ := volume) 0 t)]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) (a := 0) (b := t)
        (C := C₁ * ‖fderivRKHSLinear hs v (u n) - w‖) fun τ _ ↦ by
          simpa [Real.norm_eq_abs, RKHS.coe_sub] using
            TauCeti.RealFracSobolevRKHS.abs_le_opNorm_mul_norm
              (fderivRKHSLinear hs v (u n) - w) (x + τ • v)
    have heq_n : (fun n ↦ ∫ τ in (0 : ℝ)..t, fderivRKHSLinear hs v (u n) (x + τ • v)) =
        fun n ↦ u n (x + t • v) - u n x := funext fun n ↦ line_ftc_rkhs hs v (u n) x t
    exact tendsto_nhds_unique hrhs (heq_n.symm ▸ hlhs)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, w (x + τ • v)) (w x) 0 := by
    simpa using (intervalIntegral.integral_hasStrictDerivAt_right
      (hw_cont.intervalIntegrable 0 0) (hw_cont.stronglyMeasurableAtFilter volume (𝓝 0))
      hw_cont.continuousAt).hasDerivAt
  have hf : HasFDerivAt (u₀ : E → ℝ) (fderiv ℝ (u₀ : E → ℝ) x) (x + (0 : ℝ) • v) := by
    simpa using ((contDiff_one_rkhs hs u₀).differentiable one_ne_zero x).hasFDerivAt
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ u₀ (x + t • v) - u₀ x)
      (fderiv ℝ (u₀ : E → ℝ) x v) 0 :=
    (hf.comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)).sub_const (u₀ x)
  exact hd_rhs.unique (hd_lhs.congr_of_eventuallyEq (.of_forall hint_eq))

/-- Bounded directional derivative operator
`TauCeti.RealFracSobolevRKHS E s →L[ℝ] TauCeti.RealFracSobolevRKHS E (s - 1)` in direction
`v : E` when `dim E / 2 < s - 1`. -/
def fderivRKHS {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1) (v : E) :
    TauCeti.RealFracSobolevRKHS E s →L[ℝ] TauCeti.RealFracSobolevRKHS E (s - 1) :=
  ContinuousLinearMap.ofSeqClosedGraph (g := fderivRKHSLinear hs v)
    (fderivRKHSLinear_closedGraph hs v)

private def rkhsCastCLM {r₁ r₂ : ℝ} (h : r₁ = r₂) :
    TauCeti.RealFracSobolevRKHS E r₁ →L[ℝ] TauCeti.RealFracSobolevRKHS E r₂ :=
  h ▸ ContinuousLinearMap.id ℝ (TauCeti.RealFracSobolevRKHS E r₁)

private lemma rkhsCastCLM_apply {r₁ r₂ : ℝ} (h : r₁ = r₂)
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r₁)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < r₂)]
    (u : TauCeti.RealFracSobolevRKHS E r₁) (x : E) :
    rkhsCastCLM h u x = u x := by subst h; rfl

/-- Bounded iterated second-order directional derivative operator
`TauCeti.RealFracSobolevRKHS E s →L[ℝ] TauCeti.RealFracSobolevRKHS E (s - 2)` in directions
`v, w : E` when `dim E / 2 < s - 2`. -/
def fderiv2RKHS {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2) (v w : E) :
    TauCeti.RealFracSobolevRKHS E s →L[ℝ] TauCeti.RealFracSobolevRKHS E (s - 2) :=
  (rkhsCastCLM (by ring : s - 1 - 1 = s - 2)).comp
    ((fderivRKHS (by linarith : (Module.finrank ℝ E : ℝ) / 2 < s - 1 - 1) w).comp
      (fderivRKHS (by linarith : (Module.finrank ℝ E : ℝ) / 2 < s - 1) v))

private lemma abs_clm_rkhs_apply_le {r s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)]
    (hr : (Module.finrank ℝ E : ℝ) / 2 < r)
    (T : TauCeti.RealFracSobolevRKHS E s →L[ℝ] TauCeti.RealFracSobolevRKHS E r)
    (u : TauCeti.RealFracSobolevRKHS E s) (x : E) :
    |T u x| ≤ ‖TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) hr‖ * ‖T‖ * ‖u‖ := by
  have h1 := TauCeti.RealFracSobolevRKHS.abs_le_opNorm_mul_norm (T u) x
  have h2 := mul_le_mul_of_nonneg_left (T.le_opNorm u)
    (norm_nonneg (TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) hr))
  exact (h1.trans h2).trans_eq (mul_assoc _ _ _).symm

section SupercriticalAPI

variable {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]

@[grind =]
theorem fderivRKHS_apply [Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1)]
    (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1) (v : E)
    (u : TauCeti.RealFracSobolevRKHS E s) (x : E) :
    fderivRKHS hs v u x = fderiv ℝ (u : E → ℝ) x v := by
  exact congrFun (fderivRKHSLinear_coe hs v u) x

/-- Pointwise evaluation of `fderivRKHS hs v u` via `toZeroAtInftyCLM`, without requiring a
separate `Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1)` typeclass instance. -/
theorem toZeroAtInftyCLM_fderivRKHS (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1) (v : E)
    (u : TauCeti.RealFracSobolevRKHS E s) (x : E) :
    TauCeti.RealFracSobolev.toZeroAtInftyCLM hs (fderivRKHS hs v u).toSobolev x =
      fderiv ℝ (u : E → ℝ) x v := by
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
  rw [← TauCeti.RealFracSobolevRKHS.coe_apply (fderivRKHS hs v u) x]
  exact fderivRKHS_apply hs v u x

@[grind =]
theorem fderiv2RKHS_apply [Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 2)]
    (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2) (v w : E)
    (u : TauCeti.RealFracSobolevRKHS E s) (x : E) :
    fderiv2RKHS hs v w u x = fderiv ℝ (fun y ↦ fderiv ℝ (u : E → ℝ) y v) x w := by
  have hs1 : (Module.finrank ℝ E : ℝ) / 2 < s - 1 := by linarith
  have hs11 : (Module.finrank ℝ E : ℝ) / 2 < s - 1 - 1 := by linarith
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs1⟩
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1 - 1) := ⟨hs11⟩
  dsimp [fderiv2RKHS]
  rw [rkhsCastCLM_apply, fderivRKHS_apply,
    show (fderivRKHS hs1 v u : E → ℝ) = fun y ↦ fderiv ℝ (u : E → ℝ) y v from
      funext fun y ↦ fderivRKHS_apply hs1 v u y]

/-- Uniform `L^∞(E)` Sobolev embedding bound on `TauCeti.RealFracSobolevRKHS E s`
(`dim E / 2 < s`) with a strictly positive constant. -/
theorem exists_rkhs_sup_bound :
    ∃ C₀ > 0, ∀ (u : TauCeti.RealFracSobolevRKHS E s) (x : E), |u x| ≤ C₀ * ‖u‖ := by
  let K : ℝ := ‖TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s) Fact.out‖
  exact ⟨1 + K, by positivity, fun u x ↦
    (TauCeti.RealFracSobolevRKHS.abs_le_opNorm_mul_norm u x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))⟩

/-- Uniform first-derivative `L^∞(E)` Sobolev bound on `TauCeti.RealFracSobolevRKHS E s` when
`dim E / 2 < s - 1`. -/
theorem exists_rkhs_fderiv_bound (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 1) :
    ∃ C₁ > 0, ∀ (u : TauCeti.RealFracSobolevRKHS E s) (v : E) (x : E),
      |fderiv ℝ (u : E → ℝ) x v| ≤ C₁ * ‖v‖ * ‖u‖ := by
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs⟩
  let b := stdOrthonormalBasis ℝ E
  let K : ℝ := ‖TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s - 1) hs‖
  have hK : 0 ≤ K := norm_nonneg _
  let C₁ : ℝ := 1 + ∑ i : Fin (Module.finrank ℝ E), K * ‖fderivRKHS (E := E) hs (b i)‖
  have hC₁ : 0 < C₁ := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg hK (norm_nonneg (fderivRKHS (E := E) hs (b i)))]
  refine ⟨C₁, hC₁, fun u v x ↦ ?_⟩
  rw [clm_apply_eq_sum_orthonormalBasis b (fderiv ℝ (u : E → ℝ) x) v]
  calc |∑ i : Fin (Module.finrank ℝ E), ⟪b i, v⟫_ℝ * fderiv ℝ (u : E → ℝ) x (b i)|
      ≤ ∑ i : Fin (Module.finrank ℝ E), |⟪b i, v⟫_ℝ| * |fderivRKHS hs (b i) u x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, fderivRKHS_apply])
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), (K * ‖fderivRKHS hs (b i)‖) * (‖v‖ * ‖u‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbi := (abs_real_inner_le_norm (b i) v).trans_eq (by rw [b.orthonormal.1 i, one_mul])
        exact (mul_le_mul hbi (abs_clm_rkhs_apply_le hs (fderivRKHS hs (b i)) u x)
          (abs_nonneg _) (norm_nonneg v)).trans_eq (by ring)
    _ ≤ C₁ * ‖v‖ * ‖u‖ := by
        rw [← Finset.sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (by positivity)

/-- Uniform second-derivative `L^∞(E)` Sobolev bound on `TauCeti.RealFracSobolevRKHS E s` when
`dim E / 2 < s - 2`. -/
theorem exists_rkhs_fderiv2_bound (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2) :
    ∃ C₂ > 0, ∀ (u : TauCeti.RealFracSobolevRKHS E s) (v w : E) (x : E),
      |fderiv ℝ (fun y ↦ fderiv ℝ (u : E → ℝ) y v) x w| ≤ C₂ * ‖v‖ * ‖w‖ * ‖u‖ := by
  have hs1 : (Module.finrank ℝ E : ℝ) / 2 < s - 1 := by linarith
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 1) := ⟨hs1⟩
  have : Fact ((Module.finrank ℝ E : ℝ) / 2 < s - 2) := ⟨hs⟩
  let b := stdOrthonormalBasis ℝ E
  let K : ℝ := ‖TauCeti.RealFracSobolev.toZeroAtInftyCLM (E := E) (s := s - 2) hs‖
  let C₂ : ℝ := 1 + ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    K * ‖fderiv2RKHS (E := E) hs (b i) (b j)‖
  have hC₂ : 0 < C₂ := by
    have hsum : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        K * ‖fderiv2RKHS (E := E) hs (b i) (b j)‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  refine ⟨C₂, hC₂, fun u v w x ↦ ?_⟩
  have hv_fun : (fun y : E ↦ fderiv ℝ (u : E → ℝ) y v) = fun y : E ↦
      ∑ i : Fin (Module.finrank ℝ E), (⟪b i, v⟫_ℝ • (fderivRKHS hs1 (b i) u : E → ℝ)) y := by
    ext y; rw [clm_apply_eq_sum_orthonormalBasis b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, fderivRKHS_apply]
  have hdiff_i (i : Fin (Module.finrank ℝ E)) :
      DifferentiableAt ℝ (fderivRKHS hs1 (b i) u : E → ℝ) x :=
    (contDiff_one_rkhs (by linarith : (Module.finrank ℝ E : ℝ) / 2 < s - 1 - 1)
      (fderivRKHS hs1 (b i) u)).differentiable one_ne_zero x
  have hexp : fderiv ℝ (fun y ↦ fderiv ℝ (u : E → ℝ) y v) x w =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ * fderiv2RKHS hs (b i) (b j) u x := by
    rw [hv_fun, fderiv_fun_sum fun i _ ↦ (hdiff_i i).const_smul _, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_const_smul (hdiff_i i), smul_apply, smul_eq_mul,
      clm_apply_eq_sum_orthonormalBasis b _ w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv2RKHS_apply, show (fderivRKHS hs1 (b i) u : E → ℝ) =
      fun y ↦ fderiv ℝ (u : E → ℝ) y (b i) from funext fun y ↦ fderivRKHS_apply hs1 (b i) u y]; ring
  rw [hexp]
  calc |∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ⟪b i, v⟫_ℝ * ⟪b j, w⟫_ℝ * fderiv2RKHS hs (b i) (b j) u x|
      ≤ ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          |⟪b i, v⟫_ℝ| * |⟪b j, w⟫_ℝ| * |fderiv2RKHS hs (b i) (b j) u x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_mul])
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (K * ‖fderiv2RKHS hs (b i) (b j)‖) * (‖v‖ * ‖w‖ * ‖u‖) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hbi := (abs_real_inner_le_norm (b i) v).trans_eq (by rw [b.orthonormal.1 i, one_mul])
        have hbj := (abs_real_inner_le_norm (b j) w).trans_eq (by rw [b.orthonormal.1 j, one_mul])
        exact (mul_le_mul (mul_le_mul hbi hbj (abs_nonneg _) (norm_nonneg v))
          (abs_clm_rkhs_apply_le hs (fderiv2RKHS hs (b i) (b j)) u x)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ C₂ * ‖v‖ * ‖w‖ * ‖u‖ := by
        simp_rw [← Finset.sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (by positivity)

/-! ### 3. Canonical `C²` Extension and Closure Uniqueness on Open Bounded Domains -/

/-- Canonical global continuous extension `E → ℝ` of `u : TauCeti.RealFracSobolevOn E s Ω`
(`dim E / 2 < s`), defined via the isometric minimum-norm reproducing-kernel extension
`TauCeti.RealFracSobolevOn.minNormExtCLM Ω`. When `dim E / 2 < s - 2`, this extension is
globally of class `C²` on `E`. -/
def c2Ext (Ω : Set E) (u : TauCeti.RealFracSobolevOn E s Ω) : E → ℝ :=
  fun x ↦ TauCeti.RealFracSobolevOn.minNormExtCLM Ω u x

theorem c2Ext_def (Ω : Set E) (u : TauCeti.RealFracSobolevOn E s Ω) :
    c2Ext Ω u = fun x ↦ TauCeti.RealFracSobolevOn.minNormExtCLM Ω u x := by rfl

/-- `c2Ext Ω u` agrees with `u` at every point `x : Ω`. -/
@[simp, grind =]
theorem c2Ext_eq_on (Ω : Set E) (u : TauCeti.RealFracSobolevOn E s Ω) (x : Ω) :
    c2Ext Ω u x.1 = u x := by
  exact TauCeti.RealFracSobolevOn.minNormExtCLM_apply Ω u x

/-- For any `x ∈ Ω`, `c2Ext Ω u x = u ⟨x, hx⟩`. -/
theorem c2Ext_eq_of_mem {Ω : Set E} (u : TauCeti.RealFracSobolevOn E s Ω) {x : E} (hx : x ∈ Ω) :
    c2Ext Ω u x = u ⟨x, hx⟩ := by exact c2Ext_eq_on Ω u ⟨x, hx⟩

@[simp]
theorem c2Ext_zero (Ω : Set E) : c2Ext Ω (0 : TauCeti.RealFracSobolevOn E s Ω) = 0 := by
  ext x; simp [c2Ext]

@[simp]
theorem c2Ext_add (Ω : Set E) (u₁ u₂ : TauCeti.RealFracSobolevOn E s Ω) :
    c2Ext Ω (u₁ + u₂) = c2Ext Ω u₁ + c2Ext Ω u₂ := by ext x; simp [c2Ext]

@[simp]
theorem c2Ext_sub (Ω : Set E) (u₁ u₂ : TauCeti.RealFracSobolevOn E s Ω) :
    c2Ext Ω (u₁ - u₂) = c2Ext Ω u₁ - c2Ext Ω u₂ := by ext x; simp [c2Ext]

@[simp]
theorem c2Ext_neg (Ω : Set E) (u : TauCeti.RealFracSobolevOn E s Ω) :
    c2Ext Ω (-u) = -c2Ext Ω u := by ext x; simp [c2Ext]

@[simp]
theorem c2Ext_smul (Ω : Set E) (c : ℝ) (u : TauCeti.RealFracSobolevOn E s Ω) :
    c2Ext Ω (c • u) = c • c2Ext Ω u := by ext x; simp [c2Ext]

/-- `c2Ext Ω u` is globally continuous on `E` whenever `dim E / 2 < s`. -/
theorem continuous_c2Ext (Ω : Set E) (u : TauCeti.RealFracSobolevOn E s Ω) :
    Continuous (c2Ext Ω u) := by
  exact TauCeti.RealFracSobolevRKHS.continuous (TauCeti.RealFracSobolevOn.minNormExtCLM Ω u)

/-- `c2Ext Ω u` is globally of class `C²` on `E` whenever `dim E / 2 < s - 2`. -/
theorem contDiff_c2Ext (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2) (Ω : Set E)
    (u : TauCeti.RealFracSobolevOn E s Ω) : ContDiff ℝ 2 (c2Ext Ω u) := by
  exact contDiff_two_rkhs hs (TauCeti.RealFracSobolevOn.minNormExtCLM Ω u)

/-- **Extension independence on `closure Ω` for open domains**: when `dim E / 2 < s - 2` and
`Ω` is open, any `C²` function `g : E → ℝ` agreeing with `c2Ext Ω u` on `Ω` has the same values,
first directional derivatives, and second directional derivatives as `c2Ext Ω u` at every point
of `closure Ω`. -/
theorem c2Ext_unique_on_closure (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2) {Ω : Set E}
    (hΩ : IsOpen Ω) (u : TauCeti.RealFracSobolevOn E s Ω) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (heq : ∀ x ∈ Ω, g x = c2Ext Ω u x) {x : E} (hx : x ∈ closure Ω) :
    g x = c2Ext Ω u x ∧
      (∀ v : E, fderiv ℝ g x v = fderiv ℝ (c2Ext Ω u) x v) ∧
      (∀ v w : E, fderiv ℝ (fun y ↦ fderiv ℝ g y v) x w =
        fderiv ℝ (fun y ↦ fderiv ℝ (c2Ext Ω u) y v) x w) := by
  have hf : ContDiff ℝ 2 (c2Ext Ω u) := contDiff_c2Ext hs Ω u
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 (c2Ext Ω u) := hf.of_le (by norm_num)
  have hfd1_on : ∀ y ∈ Ω, ∀ v : E, fderiv ℝ g y v = fderiv ℝ (c2Ext Ω u) y v := fun y hy v ↦ by
    rw [(Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) heq).fderiv_eq]
  refine ⟨closure_minimal (fun y hy ↦ heq y hy) (isClosed_eq hg.continuous hf.continuous) hx,
    fun v ↦ closure_minimal (fun y hy ↦ hfd1_on y hy v)
      (isClosed_eq ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
        ((hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const)) hx,
    fun v w ↦ closure_minimal (fun y hy ↦ ?_)
      (isClosed_eq (continuous_fderiv2_of_contDiff_two hg v w)
        (continuous_fderiv2_of_contDiff_two hf v w)) hx⟩
  change fderiv ℝ (fun z ↦ fderiv ℝ g z v) y w = fderiv ℝ (fun z ↦ fderiv ℝ (c2Ext Ω u) z v) y w
  rw [(Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) (fun z hz ↦ hfd1_on z hz v)).fderiv_eq]

/-- **Uniform `C²` Sobolev embedding bound** on `TauCeti.RealFracSobolevOn E s Ω`: when
`dim E / 2 < s - 2`, there exists `C > 0` depending only on `E` and `s` such that for every
subset `Ω : Set E`, every `u : TauCeti.RealFracSobolevOn E s Ω`, every `x : E`, and all
directions `v, w : E`, the extension `c2Ext Ω u` and its first and second directional derivatives
are bounded by `C * ‖u‖`, `C * ‖v‖ * ‖u‖`, and `C * ‖v‖ * ‖w‖ * ‖u‖`. -/
theorem exists_c2Ext_sup_bounds (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2) :
    ∃ C > 0, ∀ (Ω : Set E) (u : TauCeti.RealFracSobolevOn E s Ω) (x : E) (v w : E),
      |c2Ext Ω u x| ≤ C * ‖u‖ ∧
        |fderiv ℝ (c2Ext Ω u) x v| ≤ C * ‖v‖ * ‖u‖ ∧
        |fderiv ℝ (fun y ↦ fderiv ℝ (c2Ext Ω u) y v) x w| ≤ C * ‖v‖ * ‖w‖ * ‖u‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_rkhs_sup_bound (E := E) (s := s)
  obtain ⟨C₁, -, hC₁⟩ := exists_rkhs_fderiv_bound (E := E) (s := s) (by linarith)
  obtain ⟨C₂, -, hC₂⟩ := exists_rkhs_fderiv2_bound (E := E) (s := s) hs
  let C : ℝ := max C₀ (max C₁ C₂)
  have hle₀ : C₀ ≤ C := le_max_left C₀ (max C₁ C₂)
  have hle₁ : C₁ ≤ C := (le_max_left C₁ C₂).trans (le_max_right C₀ (max C₁ C₂))
  have hle₂ : C₂ ≤ C := (le_max_right C₁ C₂).trans (le_max_right C₀ (max C₁ C₂))
  refine ⟨C, lt_of_lt_of_le hC₀_pos hle₀, fun Ω u x v w ↦ ?_⟩
  let U := TauCeti.RealFracSobolevOn.minNormExtCLM Ω u
  have hnorm : ‖U‖ = ‖u‖ := TauCeti.RealFracSobolevOn.norm_minNormExtCLM Ω u
  have b₀ : |U x| ≤ C₀ * ‖u‖ := hnorm ▸ hC₀ U x
  have b₁ : |fderiv ℝ (U : E → ℝ) x v| ≤ C₁ * ‖v‖ * ‖u‖ := hnorm ▸ hC₁ U v x
  have b₂ : |fderiv ℝ (fun y ↦ fderiv ℝ (U : E → ℝ) y v) x w| ≤ C₂ * ‖v‖ * ‖w‖ * ‖u‖ :=
    hnorm ▸ hC₂ U v w x
  refine ⟨b₀.trans (mul_le_mul_of_nonneg_right hle₀ (norm_nonneg u)),
    b₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle₁ (norm_nonneg v)) (norm_nonneg u)),
    b₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle₂ (norm_nonneg v)) (norm_nonneg w)) (norm_nonneg u))⟩

/-- **Smooth function lifting up to `closure Ω`**: for any open bounded domain `Ω : Set E` and
smooth function `f : E → ℝ`, there exists `u : TauCeti.RealFracSobolevOn E s Ω`
(`dim E / 2 < s - 2`) whose canonical extension `c2Ext Ω u` matches `f` together with all first
and second directional derivatives on `closure Ω`. -/
theorem exists_realFracSobolevOn_c2Ext_eq_on_closure (hs : (Module.finrank ℝ E : ℝ) / 2 < s - 2)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ u : TauCeti.RealFracSobolevOn E s Ω, ∀ x ∈ closure Ω,
      c2Ext Ω u x = f x ∧
        (∀ v : E, fderiv ℝ (c2Ext Ω u) x v = fderiv ℝ f x v) ∧
        (∀ v w : E, fderiv ℝ (fun y ↦ fderiv ℝ (c2Ext Ω u) y v) x w =
          fderiv ℝ (fun y ↦ fderiv ℝ f y v) x w) := by
  obtain ⟨u, hu⟩ := TauCeti.RealFracSobolevOn.exists_eq_of_contDiff (s := s) hΩb hf
  refine ⟨u, fun x hx ↦ ?_⟩
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have heq : ∀ y ∈ Ω, f y = c2Ext Ω u y := fun y hy ↦ by rw [c2Ext_eq_of_mem u hy, hu ⟨y, hy⟩]
  obtain ⟨h0, h1, h2⟩ := c2Ext_unique_on_closure hs hΩ u hf2 heq hx
  exact ⟨h0.symm, fun v ↦ (h1 v).symm, fun v w ↦ (h2 v w).symm⟩

end SupercriticalAPI

end EuclideanSpace

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Planar non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)` at any supercritical exponent
`s = 3 + ε` (`0 < ε`): on the open unit disk `Ω = Metric.ball 0 1`, a smooth quadratic function
restricts to a nonzero element `u` of `TauCeti.RealFracSobolevOn` whose canonical extension
`c2Ext Ω u` is globally `C²` and attains exact boundary value `1`, first directional derivative
`2`, and nonzero second directional derivative `2` at `e₀ = (1, 0) ∈ closure Ω`. -/
theorem exists_planar_ball_c2Ext_witness {ε : ℝ} (hε : 0 < ε) :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let : Fact ((Module.finrank ℝ E₂ : ℝ) / 2 < 3 + ε) :=
      ⟨by rw [finrank_euclideanSpace_fin]; push_cast; linarith⟩
    let Ω : Set E₂ := Metric.ball (0 : E₂) 1
    let e₀ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 0
    ∃ u : TauCeti.RealFracSobolevOn E₂ (3 + ε) Ω,
      u ≠ 0 ∧ e₀ ∈ closure Ω ∧ ContDiff ℝ 2 (c2Ext Ω u) ∧
        c2Ext Ω u e₀ = 1 ∧ fderiv ℝ (c2Ext Ω u) e₀ e₀ = 2 ∧
        fderiv ℝ (fun y ↦ fderiv ℝ (c2Ext Ω u) y e₀) e₀ e₀ = 2 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let : Fact ((Module.finrank ℝ E₂ : ℝ) / 2 < 3 + ε) :=
    ⟨by rw [finrank_euclideanSpace_fin]; push_cast; linarith⟩
  let Ω : Set E₂ := Metric.ball (0 : E₂) 1
  let e₀ : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let p₀ : E₂ →L[ℝ] ℝ := innerSL ℝ e₀
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hp₀_e₀ : p₀ e₀ = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hs : (Module.finrank ℝ E₂ : ℝ) / 2 < (3 + ε) - 2 := by
    rw [finrank_euclideanSpace_fin]; push_cast; linarith
  obtain ⟨u, hu⟩ := exists_realFracSobolevOn_c2Ext_eq_on_closure (Ω := Ω) (s := 3 + ε)
    (f := fun x : E₂ ↦ (p₀ x) ^ 2) hs Metric.isOpen_ball Metric.isBounded_ball (p₀.contDiff.pow 2)
  have he₀_mem : e₀ ∈ closure Ω := by
    rw [closure_ball (0 : E₂) one_ne_zero, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hf_fd1 : ∀ y : E₂, fderiv ℝ (fun x : E₂ ↦ (p₀ x) ^ 2) y e₀ = 2 * p₀ y := fun y ↦ by
    have hd : HasFDerivAt (fun x : E₂ ↦ (p₀ x) ^ 2) ((2 * p₀ y) • p₀) y := by
      simpa [pow_one] using p₀.hasFDerivAt.pow 2
    rw [hd.fderiv, smul_apply, smul_eq_mul, hp₀_e₀, mul_one]
  have hf_fd2 : fderiv ℝ (fun y : E₂ ↦ fderiv ℝ (fun x : E₂ ↦ (p₀ x) ^ 2) y e₀) e₀ e₀ = 2 := by
    simp_rw [hf_fd1]
    have hd : HasFDerivAt (fun y : E₂ ↦ 2 * p₀ y) ((2 : ℝ) • p₀) e₀ := by
      simpa [smul_eq_mul] using p₀.hasFDerivAt.const_mul 2
    rw [hd.fderiv, smul_apply, smul_eq_mul, hp₀_e₀, mul_one]
  obtain ⟨hval, h1, h2⟩ := hu e₀ he₀_mem
  refine ⟨u, fun h0 ↦ ?_, he₀_mem, contDiff_c2Ext hs Ω u, ?_, ?_, ?_⟩
  · rw [h0, c2Ext_zero, Pi.zero_apply, hp₀_e₀] at hval; norm_num at hval
  · rw [hval, hp₀_e₀]; norm_num
  · rw [h1 e₀, hf_fd1, hp₀_e₀, mul_one]
  · rw [h2 e₀ e₀, hf_fd2]

/-- **Sharpness of derivative-order thresholds above `dim E / 2`**: at `s = 5 / 8 > 1 / 2` on
`ℝ` (where `dim ℝ / 2 < s` holds so `c2Ext` is well-defined and continuous, while
`s < dim ℝ / 2 + 1`), there exists `u : TauCeti.RealFracSobolevOn ℝ (5 / 8) (Set.Ioo (-1) 1)`
whose canonical extension `c2Ext` fails to be `C¹` (and hence fails to be `C²`). -/
theorem not_contDiff_one_c2Ext_five_eighths :
    let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (5 / 8 : ℝ)) := ⟨by simp; norm_num⟩
    ∃ u : TauCeti.RealFracSobolevOn ℝ (5 / 8) (Set.Ioo (-1 : ℝ) 1),
      ¬ ContDiff ℝ 1 (c2Ext (Set.Ioo (-1 : ℝ) 1) u) ∧
        ¬ ContDiff ℝ 2 (c2Ext (Set.Ioo (-1 : ℝ) 1) u) := by
  let : Fact ((Module.finrank ℝ ℝ : ℝ) / 2 < (5 / 8 : ℝ)) := ⟨by simp; norm_num⟩
  obtain ⟨u₀, -, hu₀, hndiff⟩ := TauCeti.RealFracSobolevOn.exists_holder_nonDifferentiable_mem
  let u := TauCeti.RealFracSobolevOn.restrictCLM Set.Ioo_subset_Icc_self u₀
  have hnc1 : ¬ ContDiff ℝ 1 (c2Ext (Set.Ioo (-1 : ℝ) 1) u) := fun hc1 ↦ by
    have hev : c2Ext (Set.Ioo (-1 : ℝ) 1) u =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ |x| ^ (3 / 4 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)] with x hx
      rw [c2Ext_eq_of_mem u hx, TauCeti.RealFracSobolevOn.restrictCLM_apply]
      exact hu₀ ⟨x, Set.Ioo_subset_Icc_self hx⟩
    exact hndiff ((hc1.differentiable one_ne_zero 0).congr_of_eventuallyEq hev.symm)
  exact ⟨u, hnc1, fun hc2 ↦ hnc1 (hc2.of_le (by norm_num))⟩

/-- **Sharpness of the `dim E / 2 < s` threshold on `(-1, 1) ⊆ ℝ`**: for `0 ≤ s < 1 / 2`, no
constant bounds the supremum on `closure (-1, 1)` by `C * ‖ofCompactSupport hf hc‖` over smooth
functions supported in `(-1, 1)`. -/
theorem not_exists_sup_bound_Ioo_of_lt_half {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 2) :
    ¬ ∃ C : ℝ, ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f),
      Function.support f ⊆ Set.Ioo (-1 : ℝ) 1 →
      ∀ x ∈ closure (Set.Ioo (-1 : ℝ) 1),
        |f x| ≤ C * ‖PaperLib.RealFracSobolev.ofCompactSupport (s := s) hf hc‖ := by
  rintro ⟨C, hC⟩
  exact TauCeti.RealFracSobolev.not_exists_pointwise_bound_of_lt_half hs0 hs
    ⟨C, fun f hf hc hsupp ↦
      hC f hf hc hsupp 0 (subset_closure (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1))⟩

end Witnesses

end FractionalSobolev
