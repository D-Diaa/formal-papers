module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import PaperLib.Analysis.MetricGraph.NoncompactSchrodinger

import PaperLib.Analysis.MetricGraph.Metric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Core $C^2$/$W^{2,\infty}$ Regularity, Strong Positivity, and Local Maxima on Noncompact Graphs

This module establishes classical $C^2$ and $W^{2,\infty}$ elliptic regularity, strong positivity
with $\lambda > 0$ dichotomy, and core localization of local maxima for weak core Schrödinger
solutions on noncompact metric multigraphs `G : MetricGraph V BEdge Ray`:

1. **Core $W^{2,\infty}$ and $C^2$ ODE regularity**:
   `MetricGraph.isStrongSecondOrderODEOn_edgeRep_of_memLp_top`,
   `MetricGraph.hasDerivWithinAt_edgeRep_and_edgeH2Deriv_of_continuousOn`, and
   `MetricGraph.isWeakCoreSchrodingerSolution_neg_potential_zero_of_continuousOn`.
2. **Strong positivity, $\lambda > 0$ dichotomy, and core localization of local maxima**:
   `MetricGraph.pos_toPointFun_and_lam_pos` and `MetricGraph.mem_compactCore_of_isLocalMax`.
3. **Concrete non-vacuity witness**:
   `MetricGraph.exists_oneEdgeOneRay_noncompactSchrodinger_witness`.
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Interval NNReal

section RegularityAndPositivity

variable {V BEdge Ray : Type*}

private lemma lipschitzOnWith_of_integral_memLp_top {a b : ℝ} {w' g : ℝ → ℝ}
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b)))
    (hftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w' t - w' s = -∫ τ in s..t, g τ) :
    ∃ K : ℝ≥0, LipschitzOnWith K w' (Icc a b) := by
  let K : ℝ≥0 := ⟨‖hg.toLp g‖, norm_nonneg _⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hle_pair : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      |w' t - w' s| ≤ (K : ℝ) * (t - s) := fun {s t} hs ht hst ↦ by
    rw [hftc s hs t ht hst, _root_.abs_neg, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo]
    have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
    have : IsFiniteMeasure (volume.restrict (Ioo s t)) := Real.isFiniteMeasure_restrict_Ioo s t
    have hg_int : IntegrableOn g (Ioo s t) volume :=
      (hg.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable le_top
    have hae : ∀ᵐ τ ∂volume.restrict (Ioo s t), |g τ| ≤ (K : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_le_eLpNormEssSup (f := g))]
        with τ hτ
      rw [← eLpNorm_exponent_top hg.aestronglyMeasurable, ← Lp.eNorm_toLp hg,
        eNorm_le_iff_norm_le, Real.norm_eq_abs] at hτ
      exact hτ
    calc |∫ τ in Ioo s t, g τ|
        ≤ ∫ τ in Ioo s t, |g τ| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioo s t, (K : ℝ) :=
          integral_mono_ae hg_int.abs (integrableOn_const measure_Ioo_lt_top.ne) hae
      _ = (K : ℝ) * (t - s) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul, mul_comm]
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle_pair hx hy hxy
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_pair hy hx hyx

/-- **Core $W^{2,\infty}$ ODE regularity**: when `q` and `f` are essentially bounded on each
bounded edge, every core $H^2$ lift `U` of `u` satisfies `MeasureTheory.IsStrongSecondOrderODEOn`
on every bounded edge `e`. -/
theorem isStrongSecondOrderODEOn_edgeRep_of_memLp_top [Fintype BEdge]
    {G : MetricGraph V BEdge Ray} {q f : G.boundedCore.GraphL2} {lam : ℝ}
    {u : G.NoncompactGraphH1} {α : V → ℝ} {U : G.boundedCore.OperatorDomain ∅ α}
    (hU : OperatorDomain.toFormDomain U = NoncompactGraphH1.toCoreFormDomain u)
    (heq : ∀ e : BEdge,
      (fun x ↦ -edgeH2SecondDeriv U.1 e x + (q e x + lam) * NoncompactGraphH1.edgeRep u e x) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e))] f e)
    (hq_top : ∀ e : BEdge, MemLp (q e) ⊤ (volume.restrict (Ioo 0 (G.edgeLen e))))
    (hf_top : ∀ e : BEdge, MemLp (f e) ⊤ (volume.restrict (Ioo 0 (G.edgeLen e)))) (e : BEdge) :
    MeasureTheory.IsStrongSecondOrderODEOn (NoncompactGraphH1.edgeRep u e) (edgeH2Deriv U.1 e)
      (fun x ↦ f e x - (q e x + lam) * NoncompactGraphH1.edgeRep u e x) 0 (G.edgeLen e) := by
  let g : ℝ → ℝ := fun x ↦ f e x - (q e x + lam) * NoncompactGraphH1.edgeRep u e x
  have hu_top : MemLp (NoncompactGraphH1.edgeRep u e) ⊤
      (volume.restrict (Ioo 0 (G.edgeLen e))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (NoncompactGraphH1.continuousOn_edgeRep u e)
    exact memLp_top_of_bound
      ((NoncompactGraphH1.continuousOn_edgeRep u e).mono Ioo_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioo) C
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hC x (Ioo_subset_Icc_self hx))
  have hg_top : MemLp g ⊤ (volume.restrict (Ioo 0 (G.edgeLen e))) :=
    (hf_top e).sub (((hq_top e).add (memLp_top_const lam)).mul hu_top)
  have hval_eq : ∀ x, edgeH2Val U.1 e x = NoncompactGraphH1.edgeRep u e x := fun x ↦ by
    rw [OperatorDomain.edgeH2Val_eq_edgeRep, hU, NoncompactGraphH1.edgeRep_toCoreFormDomain]
  have hftc1 : ∀ s ∈ Icc 0 (G.edgeLen e), ∀ t ∈ Icc 0 (G.edgeLen e), s ≤ t →
      NoncompactGraphH1.edgeRep u e t - NoncompactGraphH1.edgeRep u e s =
        ∫ τ in s..t, edgeH2Deriv U.1 e τ := fun s hs t ht _ ↦ by
    rw [← hval_eq t, ← hval_eq s, edgeH2Val_def, edgeH2Val_def]
    exact (TauCeti.Wkp.integral_intervalDeriv_eq_intervalVal_sub (G.boundedCore.edgeLen_pos e)
      (U.1 e) hs ht).symm
  have hftc2 : ∀ s ∈ Icc 0 (G.edgeLen e), ∀ t ∈ Icc 0 (G.edgeLen e), s ≤ t →
      edgeH2Deriv U.1 e t - edgeH2Deriv U.1 e s = -∫ τ in s..t, g τ := fun s hs t ht _ ↦ by
    rw [edgeH2Deriv_def, edgeH2Deriv_def,
      ← TauCeti.Wkp.integral_secondDeriv_eq_intervalDeriv_sub (G.boundedCore.edgeLen_pos e)
        (U.1 e) hs ht,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (heq e), volume.ae_ne 0,
      volume.ae_ne (G.edgeLen e)] with τ hτ h0 h1 hmem
    have hτIcc : τ ∈ Icc 0 (G.edgeLen e) := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hmem
    have hτ' := hτ ⟨lt_of_le_of_ne hτIcc.1 (Ne.symm h0), lt_of_le_of_ne hτIcc.2 h1⟩
    rw [edgeH2SecondDeriv_def] at hτ'
    dsimp only [g]; linarith
  exact ⟨G.edgeLen_pos e, NoncompactGraphH1.continuousOn_edgeRep u e,
    lipschitzOnWith_of_integral_memLp_top hg_top hftc2, hg_top, hftc1, hftc2⟩

/-- **Classical $C^2$ regularity on bounded edges** when $q = 0$ and the source comes from
edgewise continuous profiles `fE`: on every `e : BEdge`, `edgeRep u e` is $C^2$ on
`[0, G.edgeLen e]` with second derivative `lam * edgeRep u e - fE e` and satisfies
`IsStrongSecondOrderODEOn`. -/
theorem hasDerivWithinAt_edgeRep_and_edgeH2Deriv_of_continuousOn [Finite V] [Fintype BEdge]
    [Fintype Ray] {G : MetricGraph V BEdge Ray} {fE : BEdge → ℝ → ℝ}
    (hfE : ∀ e, ContinuousOn (fE e) (Icc 0 (G.boundedCore.edgeLen e))) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution 0 (G.boundedCore.graphL2OfContinuousOn hfE) lam u)
    {U : G.boundedCore.OperatorDomain ∅ (fun v ↦ (G.rayCountAt v : ℝ) * Real.sqrt lam)}
    (hU : OperatorDomain.toFormDomain U = NoncompactGraphH1.toCoreFormDomain u) (e : BEdge) :
    (∀ x ∈ Icc 0 (G.edgeLen e),
      HasDerivWithinAt (NoncompactGraphH1.edgeRep u e) (edgeH2Deriv U.1 e x)
        (Icc 0 (G.edgeLen e)) x) ∧
    (∀ x ∈ Icc 0 (G.edgeLen e),
      HasDerivWithinAt (edgeH2Deriv U.1 e) (lam * NoncompactGraphH1.edgeRep u e x - fE e x)
        (Icc 0 (G.edgeLen e)) x) ∧
    MeasureTheory.IsStrongSecondOrderODEOn (NoncompactGraphH1.edgeRep u e) (edgeH2Deriv U.1 e)
      (fun x ↦ fE e x - lam * NoncompactGraphH1.edgeRep u e x) 0 (G.edgeLen e) := by
  obtain ⟨U₀, ⟨hU₀f, -, hU₀eq⟩, -⟩ :=
    existsUnique_coreOperatorDomain_of_isWeakCoreSchrodingerSolution hlam hu
  have hUU₀ : U = U₀ := OperatorDomain.injective_toFormDomain (hU.trans hU₀f.symm)
  subst hUU₀
  have hsec_ae : (fun x ↦ edgeH2SecondDeriv U.1 e x) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      fun x ↦ lam * NoncompactGraphH1.edgeRep u e x - fE e x := by
    filter_upwards [hU₀eq e, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.boundedCore.edgeLen e))),
      G.boundedCore.graphL2OfContinuousOn_ae_eq hfE e] with x hx h0 hfe
    have hq0 : ((0 : G.boundedCore.GraphL2) e : ℝ → ℝ) x = 0 := by
      rw [PiLp.zero_apply, h0, Pi.zero_apply]
    rw [hq0, zero_add, hfe] at hx; linarith
  have hcont_rhs : ContinuousOn (fun x ↦ lam * NoncompactGraphH1.edgeRep u e x - fE e x)
      (Icc 0 (G.edgeLen e)) :=
    ((NoncompactGraphH1.continuousOn_edgeRep u e).const_mul lam).sub (hfE e)
  have hftc2 : ∀ s ∈ Icc 0 (G.edgeLen e), ∀ t ∈ Icc 0 (G.edgeLen e), s ≤ t →
      edgeH2Deriv U.1 e t - edgeH2Deriv U.1 e s =
        -∫ τ in s..t, (fE e τ - lam * NoncompactGraphH1.edgeRep u e τ) := fun s hs t ht _ ↦ by
    rw [edgeH2Deriv_def, edgeH2Deriv_def,
      ← TauCeti.Wkp.integral_secondDeriv_eq_intervalDeriv_sub (G.boundedCore.edgeLen_pos e)
        (U.1 e) hs ht,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsec_ae, volume.ae_ne 0,
      volume.ae_ne (G.edgeLen e)] with τ hτ h0 h1 hmem
    have hτIcc : τ ∈ Icc 0 (G.edgeLen e) := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hmem
    have hτ' := hτ ⟨lt_of_le_of_ne hτIcc.1 (Ne.symm h0), lt_of_le_of_ne hτIcc.2 h1⟩
    rw [edgeH2SecondDeriv_def] at hτ'; linarith
  have hg_top : MemLp (fun x ↦ fE e x - lam * NoncompactGraphH1.edgeRep u e x) ⊤
      (volume.restrict (Ioo 0 (G.edgeLen e))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hfE e).sub ((NoncompactGraphH1.continuousOn_edgeRep u e).const_mul lam))
    exact memLp_top_of_bound
      (((hfE e).sub ((NoncompactGraphH1.continuousOn_edgeRep u e).const_mul lam)).mono
        Ioo_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioo) C
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hC x (Ioo_subset_Icc_self hx))
  have hval_eq : ∀ x, edgeH2Val U.1 e x = NoncompactGraphH1.edgeRep u e x := fun x ↦ by
    rw [OperatorDomain.edgeH2Val_eq_edgeRep, hU, NoncompactGraphH1.edgeRep_toCoreFormDomain]
  have hftc1 : ∀ s ∈ Icc 0 (G.edgeLen e), ∀ t ∈ Icc 0 (G.edgeLen e), s ≤ t →
      NoncompactGraphH1.edgeRep u e t - NoncompactGraphH1.edgeRep u e s =
        ∫ τ in s..t, edgeH2Deriv U.1 e τ := fun s hs t ht _ ↦ by
    rw [← hval_eq t, ← hval_eq s, edgeH2Val_def, edgeH2Val_def]
    exact (TauCeti.Wkp.integral_intervalDeriv_eq_intervalVal_sub (G.boundedCore.edgeLen_pos e)
      (U.1 e) hs ht).symm
  have hode : MeasureTheory.IsStrongSecondOrderODEOn (NoncompactGraphH1.edgeRep u e)
      (edgeH2Deriv U.1 e) (fun x ↦ fE e x - lam * NoncompactGraphH1.edgeRep u e x) 0
      (G.edgeLen e) :=
    ⟨G.edgeLen_pos e, NoncompactGraphH1.continuousOn_edgeRep u e,
      lipschitzOnWith_of_integral_memLp_top hg_top hftc2, hg_top, hftc1, hftc2⟩
  refine ⟨hode.hasDerivWithinAt_Icc, fun x hx ↦ ?_, hode⟩
  have : Fact (x ∈ Icc 0 (G.edgeLen e)) := ⟨hx⟩
  have hint : IntervalIntegrable (fun τ ↦ lam * NoncompactGraphH1.edgeRep u e τ - fE e τ)
      volume 0 x :=
    (hcont_rhs.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hprim : HasDerivWithinAt
      (fun t ↦ edgeH2Deriv U.1 e 0 +
        ∫ τ in (0 : ℝ)..t, (lam * NoncompactGraphH1.edgeRep u e τ - fE e τ))
      (lam * NoncompactGraphH1.edgeRep u e x - fE e x) (Icc 0 (G.edgeLen e)) x := by
    simpa using (intervalIntegral.integral_hasDerivWithinAt_right hint
      (hcont_rhs.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hcont_rhs x hx)).const_add (edgeH2Deriv U.1 e 0)
  have hEq : ∀ t ∈ Icc 0 (G.edgeLen e), edgeH2Deriv U.1 e 0 +
      ∫ τ in (0 : ℝ)..t, (lam * NoncompactGraphH1.edgeRep u e τ - fE e τ) =
      edgeH2Deriv U.1 e t := fun t ht ↦ by
    have h := hftc2 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e)) t ht ht.1
    rw [← intervalIntegral.integral_neg] at h
    have hcongr : ∫ τ in (0 : ℝ)..t, -(fE e τ - lam * NoncompactGraphH1.edgeRep u e τ) =
        ∫ τ in (0 : ℝ)..t, (lam * NoncompactGraphH1.edgeRep u e τ - fE e τ) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr] at h; linarith
  exact HasDerivWithinAt.congr hprim (fun t ht ↦ (hEq t ht).symm) (hEq x hx).symm

/-- Rewriting a nonlinear source term `f_e(x) = V_e(x) u_e(x)` as a homogeneous potential term
`-u'' + (-V + lam) u = 0` on the bounded core when `V` is edgewise continuous. -/
theorem isWeakCoreSchrodingerSolution_neg_potential_zero_of_continuousOn [Fintype BEdge]
    [Fintype Ray] {G : MetricGraph V BEdge Ray} {Vpot : BEdge → ℝ → ℝ}
    (hV : ∀ e, ContinuousOn (Vpot e) (Icc 0 (G.boundedCore.edgeLen e))) {lam : ℝ}
    {u : G.NoncompactGraphH1}
    (hu : G.IsWeakCoreSchrodingerSolution 0
      (G.boundedCore.graphL2OfContinuousOn
        (f := fun e x ↦ Vpot e x * NoncompactGraphH1.edgeRep u e x)
        (fun e ↦ (hV e).mul (G.boundedCore_edgeLen e ▸ NoncompactGraphH1.continuousOn_edgeRep u e)))
      lam u) :
    G.IsWeakCoreSchrodingerSolution (-G.boundedCore.graphL2OfContinuousOn hV) 0 lam u := by
  rw [isWeakCoreSchrodingerSolution_iff]
  intro w
  have htest := isWeakCoreSchrodingerSolution_iff.mp hu w
  have h0_sum : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      (0 : G.boundedCore.GraphL2) e x * NoncompactGraphH1.edgeRep u e x *
        NoncompactGraphH1.edgeRep w e x) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae <|
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.boundedCore.edgeLen e)))).mono fun x hx ↦ by
        change ((0 : G.boundedCore.GraphL2) e : ℝ → ℝ) x * _ * _ = 0
        rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul, zero_mul]
  have h0_rhs : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      (0 : G.boundedCore.GraphL2) e x * NoncompactGraphH1.edgeRep w e x) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae <|
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.boundedCore.edgeLen e)))).mono fun x hx ↦ by
        change ((0 : G.boundedCore.GraphL2) e : ℝ → ℝ) x * _ = 0
        rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul]
  have hpot_eq : (∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      (-G.boundedCore.graphL2OfContinuousOn hV) e x * NoncompactGraphH1.edgeRep u e x *
        NoncompactGraphH1.edgeRep w e x) =
      -(∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
        (G.boundedCore.graphL2OfContinuousOn
          (f := fun e x ↦ Vpot e x * NoncompactGraphH1.edgeRep u e x)
          (fun e ↦ (hV e).mul
            (G.boundedCore_edgeLen e ▸ NoncompactGraphH1.continuousOn_edgeRep u e))) e x *
          NoncompactGraphH1.edgeRep w e x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (G.boundedCore.graphL2OfContinuousOn hV e),
      G.boundedCore.graphL2OfContinuousOn_ae_eq hV e,
      G.boundedCore.graphL2OfContinuousOn_ae_eq
        (f := fun e x ↦ Vpot e x * NoncompactGraphH1.edgeRep u e x)
        (fun e ↦ (hV e).mul
          (G.boundedCore_edgeLen e ▸ NoncompactGraphH1.continuousOn_edgeRep u e)) e]
      with x hneg hv hvu
    rw [PiLp.neg_apply, hneg, Pi.neg_apply, hv, hvu]; ring
  rw [h0_sum, add_zero] at htest
  rw [hpot_eq, h0_rhs]
  linarith

/-- **Strong positivity and $\lambda > 0$ dichotomy on connected noncompact metric graphs**:
if `G` is connected with at least one ray, `0 ≤ lam`, `u ≥ 0` everywhere on `G.Point`,
`toL2 u ≠ 0`, and `u` solves the homogeneous core Schrödinger equation `-u'' + (q + lam) u = 0`
with `q ∈ L^\infty` on each bounded edge, then `u > 0` everywhere on `G.Point` and `0 < lam`. -/
theorem pos_toPointFun_and_lam_pos {G : MetricGraph V BEdge Ray} [Fact G.IsConnected]
    [Fintype BEdge] [Fintype Ray] [Nonempty Ray] {q : G.boundedCore.GraphL2}
    (hq_top : ∀ e : BEdge, MemLp (q e) ⊤ (volume.restrict (Ioo 0 (G.edgeLen e))))
    {lam : ℝ} (hlam : 0 ≤ lam) {u : G.NoncompactGraphH1}
    (hu_nn : ∀ x : G.Point, 0 ≤ NoncompactGraphH1.toPointFun u x)
    (hu_ne : NoncompactGraphH1.toL2 u ≠ 0)
    (hu : G.IsWeakCoreSchrodingerSolution q 0 lam u) :
    (∀ x : G.Point, 0 < NoncompactGraphH1.toPointFun u x) ∧ 0 < lam := by
  have hfinV : Finite V := (Fact.out : G.IsConnected).finite_of_finite_edges
  obtain ⟨U, ⟨hUf, -, hUeq⟩, -⟩ :=
    existsUnique_coreOperatorDomain_of_isWeakCoreSchrodingerSolution hlam hu
  have hf_top : ∀ e : BEdge, MemLp ((0 : G.boundedCore.GraphL2) e) ⊤
      (volume.restrict (Ioo 0 (G.edgeLen e))) := fun e ↦
    (memLp_top_const (0 : ℝ)).ae_eq <| by
      rw [PiLp.zero_apply]
      exact (Lp.coeFn_zero ℝ 2 _).symm
  have hedge_dich : ∀ e : BEdge,
      (∀ t ∈ Icc 0 (G.edgeLen e), NoncompactGraphH1.edgeRep u e t = 0) ∨
      ((∀ t ∈ Ioo 0 (G.edgeLen e), 0 < NoncompactGraphH1.edgeRep u e t) ∧
        (NoncompactGraphH1.edgeRep u e 0 = 0 → 0 < edgeH2Deriv U.1 e 0) ∧
        (NoncompactGraphH1.edgeRep u e (G.edgeLen e) = 0 →
          0 < -edgeH2Deriv U.1 e (G.edgeLen e))) := fun e ↦ by
    have hode := isStrongSecondOrderODEOn_edgeRep_of_memLp_top hUf hUeq hq_top hf_top e
    have hnn : ∀ t ∈ Icc 0 (G.edgeLen e), 0 ≤ NoncompactGraphH1.edgeRep u e t := fun t ht ↦ by
      rw [← NoncompactGraphH1.toPointFun_edgeMap u e ht]; exact hu_nn _
    have hsub : ∀ᵐ t ∂volume.restrict (Ioo 0 (G.edgeLen e)),
        0 ≤ ((0 : G.boundedCore.GraphL2) e t - (q e t + lam) * NoncompactGraphH1.edgeRep u e t) +
          (q e t + lam) * NoncompactGraphH1.edgeRep u e t := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.boundedCore.edgeLen e)))]
        with t h0
      have hz : ((0 : G.boundedCore.GraphL2) e : ℝ → ℝ) t = 0 := by
        rw [PiLp.zero_apply, h0, Pi.zero_apply]
      rw [hz]; linarith
    exact hode.eq_zero_on_Icc_or_pos_Ioo_and_hopf hnn ((hq_top e).add (memLp_top_const lam)) hsub
  have hzero_prop : ∀ v : V, NoncompactGraphH1.vertexVal u v = 0 →
      (∀ e : BEdge, G.src e = v ∨ G.tgt e = v →
        ∀ t ∈ Icc 0 (G.edgeLen e), NoncompactGraphH1.edgeRep u e t = 0) := by
    intro v hv0
    let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
    have hsum0 := sum_noncompactNormalDeriv_eq_zero hlam hu hUf v
    have hnn_h : ∀ h : G.IncidHalfEdge v, 0 ≤ noncompactNormalDeriv U u lam h := fun h ↦ by
      cases h with
      | outEdge e he =>
        rw [noncompactNormalDeriv_outEdge]
        rcases hedge_dich e with h0 | ⟨_, hpos, _⟩
        · have hd := (isStrongSecondOrderODEOn_edgeRep_of_memLp_top hUf hUeq hq_top hf_top e)
            |>.hasDerivWithinAt_Icc 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e))
          have h0d := (hasDerivWithinAt_const (0 : ℝ) (Icc 0 (G.edgeLen e)) (0 : ℝ)).congr
            h0 (h0 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e)))
          have heq0 : edgeH2Deriv U.1 e 0 = 0 := by
            rw [← hd.derivWithin (uniqueDiffOn_Icc (G.edgeLen_pos e) 0
              (left_mem_Icc.mpr (G.edgeLen_nonneg e))),
              h0d.derivWithin (uniqueDiffOn_Icc (G.edgeLen_pos e) 0
                (left_mem_Icc.mpr (G.edgeLen_nonneg e)))]
          exact heq0.ge
        · exact (hpos (by rw [NoncompactGraphH1.edgeRep_at_zero, he, hv0])).le
      | inEdge e he =>
        rw [noncompactNormalDeriv_inEdge]
        rcases hedge_dich e with h0 | ⟨_, _, hpos⟩
        · have hd := (isStrongSecondOrderODEOn_edgeRep_of_memLp_top hUf hUeq hq_top hf_top e)
            |>.hasDerivWithinAt_Icc (G.edgeLen e) (right_mem_Icc.mpr (G.edgeLen_nonneg e))
          have h0d := (hasDerivWithinAt_const (G.edgeLen e) (Icc 0 (G.edgeLen e)) (0 : ℝ)).congr
            h0 (h0 (G.edgeLen e) (right_mem_Icc.mpr (G.edgeLen_nonneg e)))
          have heq0 : edgeH2Deriv U.1 e (G.edgeLen e) = 0 := by
            rw [← hd.derivWithin (uniqueDiffOn_Icc (G.edgeLen_pos e) (G.edgeLen e)
              (right_mem_Icc.mpr (G.edgeLen_nonneg e))),
              h0d.derivWithin (uniqueDiffOn_Icc (G.edgeLen_pos e) (G.edgeLen e)
                (right_mem_Icc.mpr (G.edgeLen_nonneg e)))]
          simp [heq0]
        · exact (hpos (by rw [NoncompactGraphH1.edgeRep_at_edgeLen, he, hv0])).le
      | ray r _ => rw [noncompactNormalDeriv_ray, hv0, mul_zero]
    have hall0 : ∀ h : G.IncidHalfEdge v, noncompactNormalDeriv U u lam h = 0 := fun h ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun h' _ ↦ hnn_h h')).mp hsum0 h (Finset.mem_univ h)
    intro e he
    rcases hedge_dich e with h0 | ⟨_, hpos0, hposL⟩
    · exact h0
    · exfalso
      rcases he with hs | ht
      · have h1 := hpos0 (by rw [NoncompactGraphH1.edgeRep_at_zero, hs, hv0])
        have h2 := hall0 (.outEdge e hs); rw [noncompactNormalDeriv_outEdge] at h2; linarith
      · have h1 := hposL (by rw [NoncompactGraphH1.edgeRep_at_edgeLen, ht, hv0])
        have h2 := hall0 (.inEdge e ht); rw [noncompactNormalDeriv_inEdge] at h2; linarith
  have hv_pos : ∀ v : V, 0 < NoncompactGraphH1.vertexVal u v := fun v ↦ by
    refine lt_of_le_of_ne (hu_nn (.vertex v)) (fun hv0 ↦ ?_)
    have hall_v : ∀ w : V, NoncompactGraphH1.vertexVal u w = 0 := by
      have hwalk : ∀ {a b : V}, G.Walk a b → NoncompactGraphH1.vertexVal u a = 0 →
          NoncompactGraphH1.vertexVal u b = 0 := by
        intro a b p
        induction p with
        | nil _ => exact id
        | @consFwd a b _ e hs ht _ ih =>
          intro ha0
          apply ih
          have h0 := hzero_prop a ha0 e (Or.inl hs) (G.edgeLen e)
            (right_mem_Icc.mpr (G.edgeLen_nonneg e))
          rwa [NoncompactGraphH1.edgeRep_at_edgeLen, ht] at h0
        | @consBwd a b _ e ht hs _ ih =>
          intro ha0
          apply ih
          have h0 := hzero_prop a ha0 e (Or.inr ht) 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e))
          rwa [NoncompactGraphH1.edgeRep_at_zero, hs] at h0
      intro w
      obtain ⟨p⟩ := (Fact.out : G.IsConnected).isPreconnected v w
      exact hwalk p hv0.symm
    have hu_zero : u = 0 := by
      apply NoncompactGraphH1.injective_toL2
      rw [ContinuousLinearMap.map_zero]; apply PiLp.ext; rintro (e | r)
      · rw [PiLp.zero_apply]; apply Lp.ext
        filter_upwards [NoncompactGraphH1.toL2_edge_ae_eq u e, Lp.coeFn_zero ℝ 2 _,
          ae_restrict_mem measurableSet_Ioo] with x h1 h0 hx
        rw [h1, h0, Pi.zero_apply]
        exact hzero_prop (G.src e) (hall_v _) e (Or.inl rfl) x (Ioo_subset_Icc_self hx)
      · rw [PiLp.zero_apply]; apply Lp.ext
        filter_upwards [NoncompactGraphH1.toL2_ray_ae_eq u r, Lp.coeFn_zero ℝ 2 _,
          ae_restrict_mem measurableSet_Ioi] with x h1 h0 hx
        rw [h1, h0, Pi.zero_apply, rayRep_eq_vertexVal_mul_exp hlam hu r hx.le, hall_v, zero_mul]
    exact hu_ne (by rw [hu_zero, ContinuousLinearMap.map_zero])
  have hpoint_pos : ∀ x : G.Point, 0 < NoncompactGraphH1.toPointFun u x := fun x ↦ by
    cases x with
    | vertex v => exact hv_pos v
    | edge e t =>
      rw [← G.edgeMap_coe_Ioo e t,
        NoncompactGraphH1.toPointFun_edgeMap u e (Ioo_subset_Icc_self t.2)]
      rcases hedge_dich e with h0 | ⟨hpos, _, _⟩
      · exfalso
        have h1 := h0 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e))
        rw [NoncompactGraphH1.edgeRep_at_zero] at h1
        exact (hv_pos (G.src e)).ne' h1
      · exact hpos t.1 t.2
    | ray r t =>
      rw [← G.rayMap_coe_Ioi r t, NoncompactGraphH1.toPointFun_rayMap u r t.2.le,
        rayRep_eq_vertexVal_mul_exp hlam hu r t.2.le]
      exact mul_pos (hv_pos (G.rayOrigin r)) (Real.exp_pos _)
  refine ⟨hpoint_pos, lt_of_le_of_ne hlam fun h0 ↦ ?_⟩
  subst h0
  obtain ⟨r₀⟩ := ‹Nonempty Ray›
  have hzero := rayRep_eq_zero_of_lam_eq_zero hu r₀ le_rfl
  rw [NoncompactGraphH1.rayRep_at_zero] at hzero
  exact (hv_pos (G.rayOrigin r₀)).ne' hzero

/-- **Core localization of local maxima**: if `G` is walk-preconnected with at least one bounded
edge, `0 < lam`, and `u` is a weak core Schrödinger solution with `vertexVal u (G.rayOrigin r) > 0`
on every ray `r`, then every local maximum `x₀ : G.Point` of `toPointFun u` lies in
`G.compactCore`. -/
theorem mem_compactCore_of_isLocalMax {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected]
    [Fintype BEdge] [Fintype Ray] [Nonempty BEdge] {q f : G.boundedCore.GraphL2} {lam : ℝ}
    (hlam : 0 < lam) {u : G.NoncompactGraphH1} (hu : G.IsWeakCoreSchrodingerSolution q f lam u)
    (hpos : ∀ r : Ray, 0 < NoncompactGraphH1.vertexVal u (G.rayOrigin r))
    {x₀ : G.Point} (hmax : IsLocalMax (NoncompactGraphH1.toPointFun u) x₀) :
    x₀ ∈ G.compactCore := by
  have hcov : x₀ ∈ G.compactCore ∪ ⋃ r : Ray, G.closedRaySet r := by
    rw [← univ_eq_compactCore_union (Fact.out : G.IsPreconnected)
      ⟨.inl (Classical.arbitrary BEdge)⟩]; trivial
  rcases hcov with hcore | hray
  · exact hcore
  · obtain ⟨r, t₀, ht₀, rfl⟩ := Set.mem_iUnion.mp hray
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · rw [G.rayMap_zero r]
      obtain ⟨e₀⟩ := ‹Nonempty BEdge›
      obtain ⟨p⟩ := (Fact.out : G.IsPreconnected) (G.rayOrigin r) (G.src e₀)
      generalize hsrc : G.src e₀ = v₀ at p
      cases p with
      | nil _ =>
        exact G.mem_compactCore_iff.mpr
          ⟨e₀, 0, left_mem_Icc.mpr (G.edgeLen_nonneg e₀), (G.edgeMap_zero e₀).trans (by rw [hsrc])⟩
      | consFwd e hs _ _ =>
        exact G.mem_compactCore_iff.mpr
          ⟨e, 0, left_mem_Icc.mpr (G.edgeLen_nonneg e), (G.edgeMap_zero e).trans (by rw [hs])⟩
      | consBwd e ht _ _ =>
        exact G.mem_compactCore_iff.mpr
          ⟨e, G.edgeLen e, right_mem_Icc.mpr (G.edgeLen_nonneg e),
            (G.edgeMap_edgeLen e).trans (by rw [ht])⟩
    · exfalso
      have hloc : IsLocalMax (fun t : ℝ ↦ NoncompactGraphH1.toPointFun u (G.rayMap r t)) t₀ :=
        hmax.comp_continuous (G.continuous_rayMap r).continuousAt
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hloc
      let t₁ := t₀ - min (δ / 2) (t₀ / 2)
      have ht₁_pos : 0 < t₁ := by dsimp [t₁]; linarith [min_le_right (δ / 2) (t₀ / 2)]
      have ht₁_lt : t₁ < t₀ := by
        dsimp [t₁]; linarith [lt_min (half_pos hδ_pos) (half_pos ht₀_pos)]
      have hdist : dist t₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt), neg_sub]
        dsimp [t₁]; linarith [min_le_left (δ / 2) (t₀ / 2)]
      have hle := hball hdist
      dsimp only at hle
      rw [NoncompactGraphH1.toPointFun_rayMap u r ht₁_pos.le,
        NoncompactGraphH1.toPointFun_rayMap u r ht₀_pos.le,
        rayRep_eq_vertexVal_mul_exp hlam.le hu r ht₁_pos.le,
        rayRep_eq_vertexVal_mul_exp hlam.le hu r ht₀_pos.le] at hle
      have hexp : Real.exp (-Real.sqrt lam * t₀) < Real.exp (-Real.sqrt lam * t₁) :=
        Real.exp_lt_exp.mpr (by nlinarith [Real.sqrt_pos.mpr hlam])
      linarith [mul_lt_mul_of_pos_left hexp (hpos r)]

end RegularityAndPositivity

section Witness

/-- Non-vacuity witness on a one-edge-one-ray graph: exhibiting a strictly positive weak core
Schrödinger solution `u₁` at $\lambda = 1$ with explicit exponential tail `x ↦ exp (-x)` on the
ray and verifying that its global maximum lies in `G.compactCore`. -/
theorem exists_oneEdgeOneRay_noncompactSchrodinger_witness :
    let G : MetricGraph Bool PUnit.{1} PUnit.{1} :=
      ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false)
    ∃ (u₁ : G.NoncompactGraphH1) (q : G.boundedCore.GraphL2),
      G.IsWeakCoreSchrodingerSolution q 0 1 u₁ ∧
      (∀ x : G.Point, 0 < NoncompactGraphH1.toPointFun u₁ x) ∧
      (∀ x ≥ 0, NoncompactGraphH1.rayRep u₁ ⟨⟩ x = Real.exp (-x)) := by
  let G : MetricGraph Bool PUnit.{1} PUnit.{1} :=
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false)
  have hLen : G.edgeLen PUnit.unit = 1 :=
    ofEdgeLen_edgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun _ ↦ false) PUnit.unit
  have hSrc : G.src PUnit.unit = false :=
    congrFun (ofEdgeLen_src (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun _ ↦ false)) PUnit.unit
  have hTgt : G.tgt PUnit.unit = true :=
    congrFun (ofEdgeLen_tgt (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun _ ↦ false)) PUnit.unit
  have hOrig : G.rayOrigin PUnit.unit = false :=
    congrFun (ofEdgeLen_rayOrigin (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (fun _ ↦ false)) PUnit.unit
  let h1 : (0 : ℝ) < G.edgeLen PUnit.unit := G.edgeLen_pos PUnit.unit
  let p : ℝ → ℝ := fun x ↦ 1 + x - x ^ 2 / 2
  let p' : ℝ → ℝ := fun x ↦ 1 - x
  have hp_pos : ∀ x ∈ Icc 0 (G.edgeLen PUnit.unit), 0 < p x := fun x hx ↦ by
    rw [hLen] at hx; dsimp [p]; nlinarith [hx.1, hx.2]
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (p' x) x := fun x ↦
    (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).sub
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by dsimp [p']; ring)
  have hmem_p : MemLp p 2 (volume.restrict (Ioo 0 (G.edgeLen PUnit.unit))) :=
    (by fun_prop : Continuous p).continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hmem_p' : MemLp p' 2 (volume.restrict (Ioo 0 (G.edgeLen PUnit.unit))) :=
    (by fun_prop : Continuous p').continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (G.edgeLen PUnit.unit))) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen PUnit.unit)
  have hw_p : TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 (G.edgeLen PUnit.unit), isOpen_Ioo⟩ p
      (fun x ↦ innerSL ℝ (p' x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]; intro v
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 (G.edgeLen PUnit.unit), isOpen_Ioo⟩
        p p' 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((by fun_prop : Continuous p).continuousOn.locallyIntegrableOn measurableSet_Ioo)
        ((by fun_prop : Continuous p').continuousOn.locallyIntegrableOn measurableSet_Ioo)
        fun x _ ↦ ?_
      simpa using (hp_deriv x).hasFDerivAt.hasLineDerivAt 1
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction v
  let pW1 : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen PUnit.unit), isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.mk (hmem_p.toLp p) (hmem_p'.toLp p')
      ((hw_p.congr_ae hmem_p.coeFn_toLp.symm).congr_ae_deriv
        (hmem_p'.coeFn_toLp.mono fun _ h ↦ by dsimp; rw [h]))
  have hp_rep : ∀ t : Icc 0 (G.edgeLen PUnit.unit),
      TauCeti.W1p.intervalRepresentativeL h1 pW1 t = p t.1 := fun t ↦ by
    have heq := (TauCeti.W1p.intervalRepresentativeL_eq_iff h1 pW1
      ⟨fun s ↦ p s.1, (by fun_prop : Continuous p).comp continuous_subtype_val⟩).mpr <| by
      rw [TauCeti.W1p.value_mk]
      filter_upwards [hmem_p.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      rw [hx]; change p x = p (projIcc 0 (G.edgeLen PUnit.unit) h1.le x).1
      rw [projIcc_of_mem h1.le (Ioo_subset_Icc_self hmem)]
    exact congrArg (fun f : C(Icc 0 (G.edgeLen PUnit.unit), ℝ) ↦ f t) heq
  let raw1 : G.NoncompactRawH1 := WithLp.toLp 2 fun x : PUnit.{1} ⊕ PUnit.{1} ↦ match x with
    | .inl _ => pW1 | .inr _ => TauCeti.W1p.halfLineExp
  have hmem1 : raw1 ∈ G.noncompactH1Submodule := by
    rw [mem_noncompactH1Submodule_iff]
    have htr : ∀ (v : Bool) (h : G.IncidHalfEdge v),
        G.noncompactHalfEdgeTraceL h raw1 = if v then (3 / 2 : ℝ) else 1 := by
      rintro v (⟨⟨⟩, he⟩ | ⟨⟨⟩, he⟩ | ⟨⟨⟩, hr⟩)
      · rw [noncompactHalfEdgeTraceL_outEdge]; dsimp only [raw1]
        rw [hp_rep, ← he, hSrc]; dsimp [p]; norm_num
      · rw [noncompactHalfEdgeTraceL_inEdge]; dsimp only [raw1]
        rw [hp_rep, ← he, hTgt]; change p (G.edgeLen PUnit.unit) = if true then 3 / 2 else 1
        rw [hLen]; dsimp [p]; norm_num
      · rw [noncompactHalfEdgeTraceL_ray]; dsimp only [raw1]
        rw [TauCeti.W1p.halfLineEval_halfLineExp_zero, ← hr, hOrig]; norm_num
    intro v h₁ h₂; rw [htr v h₁, htr v h₂]
  let u₁ : G.NoncompactGraphH1 := ⟨raw1, hmem1⟩
  let qFun : PUnit.{1} → ℝ → ℝ := fun _ x ↦ -1 - (p x)⁻¹
  have hqCont : ∀ e : PUnit.{1}, ContinuousOn (qFun e) (Icc 0 (G.boundedCore.edgeLen e)) :=
    fun _ ↦ continuousOn_const.sub ((by fun_prop : Continuous p).continuousOn.inv₀
      fun x hx ↦ (hp_pos x ((G.boundedCore_edgeLen PUnit.unit) ▸ hx)).ne')
  let q : G.boundedCore.GraphL2 := G.boundedCore.graphL2OfContinuousOn hqCont
  have hu₁_edgeRep : ∀ x ∈ Icc 0 (G.edgeLen PUnit.unit),
      NoncompactGraphH1.edgeRep u₁ PUnit.unit x = p x := fun x hx ↦ by
    rw [NoncompactGraphH1.edgeRep_def, NoncompactGraphH1.edgeRepMap_apply]
    change TauCeti.W1p.intervalRepresentativeL h1 pW1 (projIcc 0 (G.edgeLen PUnit.unit) h1.le x) =
      p x
    rw [hp_rep, projIcc_of_mem h1.le hx]
  have hu₁_rayRep : ∀ x ≥ 0, NoncompactGraphH1.rayRep u₁ PUnit.unit x = Real.exp (-x) :=
    fun x hx ↦ by
      rw [NoncompactGraphH1.rayRep_def]; exact TauCeti.W1p.halfLineEval_halfLineExp hx
  have hu₁_sol : G.IsWeakCoreSchrodingerSolution q 0 1 u₁ := by
    rw [isWeakCoreSchrodingerSolution_iff]
    intro w
    rw [NoncompactGraphH1.inner_toDerivL2_eq_sum, NoncompactGraphH1.inner_toL2_eq_sum]
    simp only [Fintype.sum_unique, one_mul]
    have h0_rhs : ∫ x in Ioo 0 (G.edgeLen ⟨⟩),
        (0 : G.boundedCore.GraphL2) ⟨⟩ x * NoncompactGraphH1.edgeRep w ⟨⟩ x = 0 :=
      integral_eq_zero_of_ae <|
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.boundedCore.edgeLen ⟨⟩)))).mono fun x hx ↦ by
          change ((0 : G.boundedCore.GraphL2) ⟨⟩ : ℝ → ℝ) x * _ = 0
          rw [PiLp.zero_apply, hx, Pi.zero_apply, zero_mul]
    rw [h0_rhs]
    have hEdge : ∫ x in Ioo 0 (G.edgeLen ⟨⟩),
        NoncompactGraphH1.toDerivL2 u₁ (.inl ⟨⟩) x * NoncompactGraphH1.toDerivL2 w (.inl ⟨⟩) x =
        -NoncompactGraphH1.vertexVal w false +
          ∫ x in Ioo 0 (G.edgeLen ⟨⟩), NoncompactGraphH1.edgeRep w ⟨⟩ x := by
      let p'W : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 (G.edgeLen ⟨⟩), isOpen_Ioo⟩ 2 :=
        TauCeti.W1p.const (mu := volume) (Omega := ⟨Ioo 0 (G.edgeLen ⟨⟩), isOpen_Ioo⟩) (p := 2) 1 -
          TauCeti.W1p.intervalCoord (a := 0) (b := G.edgeLen ⟨⟩) (p := 2)
      have hp'W_rep : ∀ t : Icc 0 (G.edgeLen ⟨⟩),
          TauCeti.W1p.intervalRepresentativeL h1 p'W t = p' t.1 := fun t ↦ by
        rw [show p'W = _ - _ from rfl, ContinuousLinearMap.map_sub, ContinuousMap.sub_apply,
          TauCeti.W1p.intervalRepresentativeL_const h1 1, ContinuousMap.const_apply,
          TauCeti.W1p.intervalRepresentativeL_intervalCoord h1 t]
      have hp'W_grad : (TauCeti.W1p.gradient p'W : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen ⟨⟩))] fun _ ↦ (-1 : ℝ) := by
        have hg_eq : TauCeti.W1p.gradient p'W =
            -TauCeti.W1p.gradient
              (TauCeti.W1p.intervalCoord (a := 0) (b := G.edgeLen ⟨⟩) (p := 2)) := by
          rw [show p'W = _ - _ from rfl, TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const,
            zero_sub]
        rw [hg_eq]
        filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient
            (TauCeti.W1p.intervalCoord (a := 0) (b := G.edgeLen ⟨⟩) (p := 2))),
          TauCeti.W1p.gradient_intervalCoord (a := 0) (b := G.edgeLen ⟨⟩) (p := 2)]
          with x hneg hc1
        rw [hneg, Pi.neg_apply, hc1]
      have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
        h1 p'W (w.1 (.inl ⟨⟩))
      rw [intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo] at hibp
      have hL : ∫ x in Ioo 0 (G.edgeLen ⟨⟩),
          NoncompactGraphH1.toDerivL2 u₁ (.inl ⟨⟩) x *
            NoncompactGraphH1.toDerivL2 w (.inl ⟨⟩) x =
          ∫ t in Ioo 0 (G.edgeLen ⟨⟩),
            TauCeti.W1p.intervalRepresentativeL h1 p'W (projIcc 0 (G.edgeLen ⟨⟩) h1.le t) *
              (TauCeti.W1p.gradient (w.1 (.inl ⟨⟩)) : ℝ → ℝ) t := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hmem_p'.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmem
        rw [hp'W_rep, projIcc_of_mem h1.le (Ioo_subset_Icc_self hmem),
          NoncompactGraphH1.toDerivL2_apply_edge, NoncompactGraphH1.toDerivL2_apply_edge]
        change (TauCeti.W1p.gradient pW1 : ℝ → ℝ) t * _ = _
        rw [TauCeti.W1p.gradient_mk, ht]
      have hR : ∫ t in Ioo 0 (G.edgeLen ⟨⟩), (TauCeti.W1p.gradient p'W : ℝ → ℝ) t *
            TauCeti.W1p.intervalRepresentativeL h1 (w.1 (.inl ⟨⟩))
              (projIcc 0 (G.edgeLen ⟨⟩) h1.le t) =
          -∫ x in Ioo 0 (G.edgeLen ⟨⟩), NoncompactGraphH1.edgeRep w ⟨⟩ x := by
        rw [← integral_neg]
        refine MeasureTheory.integral_congr_ae (hp'W_grad.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht, NoncompactGraphH1.edgeRep_def, NoncompactGraphH1.edgeRepMap_apply]; ring
      have htr1 : (TauCeti.W1p.intervalTraceL h1 p'W).2 = 0 := by
        rw [TauCeti.W1p.intervalTraceL_apply]
        dsimp only
        rw [hp'W_rep, Subtype.coe_mk, hLen]; dsimp [p']; ring
      have htr0 : (TauCeti.W1p.intervalTraceL h1 p'W).1 = 1 := by
        rw [TauCeti.W1p.intervalTraceL_apply]
        dsimp only
        rw [hp'W_rep]; dsimp [p']; ring
      have hw0 : (TauCeti.W1p.intervalTraceL h1 (w.1 (.inl ⟨⟩))).1 =
          NoncompactGraphH1.vertexVal w false := by
        rw [TauCeti.W1p.intervalTraceL_apply, ← hSrc, ← NoncompactGraphH1.edgeRep_at_zero w ⟨⟩,
          NoncompactGraphH1.edgeRep_def, NoncompactGraphH1.edgeRepMap_apply, projIcc_left]
      rw [hL, hibp, htr1, htr0, hw0, hR]; ring
    have hRay : (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u₁ (.inr ⟨⟩) x *
          NoncompactGraphH1.toDerivL2 w (.inr ⟨⟩) x) +
        (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toL2 u₁ (.inr ⟨⟩) x *
          NoncompactGraphH1.toL2 w (.inr ⟨⟩) x) = NoncompactGraphH1.vertexVal w false := by
      have hibp := TauCeti.W1p.integral_halfLineEval_mul_gradient TauCeti.W1p.halfLineExp
        (w.1 (.inr ⟨⟩))
      have h1 : (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toDerivL2 u₁ (.inr ⟨⟩) x *
          NoncompactGraphH1.toDerivL2 w (.inr ⟨⟩) x) =
          -∫ x in Ioi (0 : ℝ), TauCeti.W1p.halfLineEval TauCeti.W1p.halfLineExp x *
            (TauCeti.W1p.gradient (w.1 (.inr ⟨⟩)) : ℝ → ℝ) x := by
        rw [← integral_neg]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.gradient_halfLineExp_ae, ae_restrict_mem measurableSet_Ioi]
          with x hx hmem
        rw [NoncompactGraphH1.toDerivL2_apply_ray, NoncompactGraphH1.toDerivL2_apply_ray]
        change (TauCeti.W1p.gradient TauCeti.W1p.halfLineExp : ℝ → ℝ) x * _ = _
        rw [hx, TauCeti.W1p.halfLineEval_halfLineExp hmem.le]; ring
      have h2 : (∫ x in Ioi (0 : ℝ), NoncompactGraphH1.toL2 u₁ (.inr ⟨⟩) x *
          NoncompactGraphH1.toL2 w (.inr ⟨⟩) x) =
          -∫ x in Ioi (0 : ℝ), (TauCeti.W1p.gradient TauCeti.W1p.halfLineExp : ℝ → ℝ) x *
            TauCeti.W1p.halfLineEval (w.1 (.inr ⟨⟩)) x := by
        rw [← integral_neg]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [NoncompactGraphH1.toL2_ray_ae_eq u₁ ⟨⟩,
          NoncompactGraphH1.toL2_ray_ae_eq w ⟨⟩, TauCeti.W1p.gradient_halfLineExp_ae,
          ae_restrict_mem measurableSet_Ioi] with x hux hwx hg hmem
        rw [hux, hwx, hu₁_rayRep x hmem.le, hg, NoncompactGraphH1.rayRep_def]; ring
      rw [h1, hibp, h2, TauCeti.W1p.halfLineEval_halfLineExp_zero]
      have hw0 : TauCeti.W1p.halfLineEval (w.1 (.inr ⟨⟩)) 0 =
          NoncompactGraphH1.vertexVal w false := by
        rw [← hOrig, ← NoncompactGraphH1.rayRep_at_zero w ⟨⟩, NoncompactGraphH1.rayRep_def]
      rw [hw0]; ring
    have hPot : (∫ x in Ioo 0 (G.edgeLen ⟨⟩),
          NoncompactGraphH1.toL2 u₁ (.inl ⟨⟩) x * NoncompactGraphH1.toL2 w (.inl ⟨⟩) x) +
        (∫ x in Ioo 0 (G.edgeLen ⟨⟩),
          q ⟨⟩ x * NoncompactGraphH1.edgeRep u₁ ⟨⟩ x * NoncompactGraphH1.edgeRep w ⟨⟩ x) =
        -∫ x in Ioo 0 (G.edgeLen ⟨⟩), NoncompactGraphH1.edgeRep w ⟨⟩ x := by
      have hi1 : IntegrableOn (fun x ↦ NoncompactGraphH1.toL2 u₁ (.inl ⟨⟩) x *
          NoncompactGraphH1.toL2 w (.inl ⟨⟩) x) (Ioo 0 (G.edgeLen ⟨⟩)) volume :=
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      have hi2 : IntegrableOn (fun x ↦ q ⟨⟩ x * NoncompactGraphH1.edgeRep u₁ ⟨⟩ x *
          NoncompactGraphH1.edgeRep w ⟨⟩ x) (Ioo 0 (G.edgeLen ⟨⟩)) volume := by
        have hbase := integrableOn_mul_edgeRep_mul_edgeRep q (NoncompactGraphH1.toCoreFormDomain u₁)
          (NoncompactGraphH1.toCoreFormDomain w) ⟨⟩
        simpa only [NoncompactGraphH1.edgeRep_toCoreFormDomain, boundedCore_edgeLen] using hbase
      rw [← integral_add hi1 hi2, ← integral_neg]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [NoncompactGraphH1.toL2_edge_ae_eq u₁ ⟨⟩,
        NoncompactGraphH1.toL2_edge_ae_eq w ⟨⟩,
        G.boundedCore.graphL2OfContinuousOn_ae_eq hqCont ⟨⟩,
        ae_restrict_mem measurableSet_Ioo] with x hux hwx hqx hmem
      have hxIcc : x ∈ Icc 0 (G.edgeLen ⟨⟩) := Ioo_subset_Icc_self hmem
      rw [hux, hwx, hqx, hu₁_edgeRep x hxIcc]
      dsimp only [qFun]
      have hne : p x ≠ 0 := (hp_pos x hxIcc).ne'
      field_simp [hne]; ring
    linarith
  have hu₁_pos : ∀ x : G.Point, 0 < NoncompactGraphH1.toPointFun u₁ x := fun x ↦ by
    cases x with
    | vertex v =>
      cases v
      · rw [NoncompactGraphH1.toPointFun_vertex, ← hOrig, ← NoncompactGraphH1.rayRep_at_zero u₁ ⟨⟩,
          hu₁_rayRep 0 le_rfl]; norm_num
      · rw [NoncompactGraphH1.toPointFun_vertex, ← hTgt,
          ← NoncompactGraphH1.edgeRep_at_edgeLen u₁ ⟨⟩,
          hu₁_edgeRep (G.edgeLen ⟨⟩) (right_mem_Icc.mpr h1.le), hLen]; dsimp [p]; norm_num
    | edge e t =>
      cases e
      rw [← G.edgeMap_coe_Ioo ⟨⟩ t, NoncompactGraphH1.toPointFun_edgeMap u₁ ⟨⟩
        (Ioo_subset_Icc_self t.2), hu₁_edgeRep t.1 (Ioo_subset_Icc_self t.2)]
      exact hp_pos t.1 (Ioo_subset_Icc_self t.2)
    | ray r t =>
      cases r
      rw [← G.rayMap_coe_Ioi ⟨⟩ t, NoncompactGraphH1.toPointFun_rayMap u₁ ⟨⟩ t.2.le,
        hu₁_rayRep t.1 t.2.le]
      exact Real.exp_pos _
  exact ⟨u₁, q, hu₁_sol, hu₁_pos, hu₁_rayRep⟩

end Witness

end MetricGraph
