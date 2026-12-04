/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CompletelyMonotone.Subordination
public import PaperLib.Analysis.Semigroups.SectorialForm.ConvexInvariance
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

import PaperLib.Analysis.Semigroups.CommutingPerturbation
import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Complex
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.MeasureTheory.Function.Lp.Adjoint

/-!
# Subordinated Fractional Powers of Closed Accretive Forms

Fractional powers `L^α` (`α ∈ (0, 1]`) of the operator `L` associated with a closed accretive
sesquilinear form `a : ClosedAccretiveForm H`, constructed via Bochner subordination of the
contraction semigroup `a.semigroup` by the Bernstein function `s ↦ s^α`.

## Main declarations

* `PaperLib.SectorialForm.subordinateRpowSemigroup`,
  `PaperLib.SectorialForm.subordinateRpowSemigroup_one`: the subordinated contraction semigroup
  `S_t^{(α)} = ∫ S_u ∂η_t^{s ↦ s^α}` for `α ∈ (0, 1]`, with `S^{(1)} = S`.
* `PaperLib.SectorialForm.isComplexLinear_subordinate`,
  `PaperLib.SectorialForm.adjoint_subordinate_apply`,
  `PaperLib.SectorialForm.isLInfContractive_subordinate`,
  `PaperLib.SectorialForm.isL1Contractive_subordinate`: preservation of complex linearity,
  Hilbert-space adjoint commuting with Bochner subordination, and `L^∞`- and `L¹`-contractivity
  under subordination by any Bernstein function.
* `PaperLib.SectorialForm.ClosedAccretiveForm.fracSemigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracPower`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracSemigroup_one`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracPower_one`: fractional semigroup and fractional
  power `L^α` of a closed accretive form.
* `PaperLib.SectorialForm.ClosedAccretiveForm.operator_shift_domain`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.operator_shift_apply`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.semigroup_shift_apply`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_semigroup_le_exp_of_isCoercive`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_fracSemigroup_le_exp_of_isCoercive`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.re_inner_fracPower_ge_of_isCoercive`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_resolvent_neg_fracPower_le_of_isCoercive`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isL1Contractive_fracSemigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.re_inner_lpRadialTrunc_fracPower_nonneg`:
  exponential decay, coercivity `Re ⟪u, L^α u⟫ ≥ δ^α ‖u‖²`, resolvent bound, `L¹`-contractivity
  preservation, and radial truncation monotonicity for `L^α`.
* `PaperLib.SectorialForm.ClosedAccretiveForm.isSelfAdjoint_operator`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isSelfAdjoint_fracPower`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.isSelfAdjoint_fracPower_half`: self-adjointness of
  `L` and `L^α` for symmetric forms (`a.adjoint = a`).
* `PaperLib.SectorialForm.ClosedAccretiveForm.resolvent_comm_semigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.resolvent_comm_fracSemigroup`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracPower_resolvent_apply`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.fracPower_shift_domain_eq`,
  `PaperLib.SectorialForm.ClosedAccretiveForm.norm_fracPower_shift_sub_le`: resolvent commutation,
  shift domain invariance `D((L + κ I)^α) = D(L^α)`, and perturbation bound
  `‖(L + κ I)^α u - L^α u‖ ≤ κ^α ‖u‖`.
* Non-vacuity witnesses on `ℂ` for `identityForm`
  (`PaperLib.SectorialForm.norm_fracSemigroup_identityForm_le`,
  `PaperLib.SectorialForm.re_inner_fracPower_identityForm_ge`).

## References

* T. Kato, *Fractional powers of dissipative operators*, J. Math. Soc. Japan (1961),
  doi:10.2969/jmsj/01330246.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  doi:10.1007/978-3-642-66282-9.
* E. M. Ouhabaz, *Analysis of Heat Equations on Domains*, Princeton University Press, 2005,
  doi:10.1515/9781400826483.
* R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions*, De Gruyter, 2012,
  doi:10.1515/9783110269338.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.SectorialForm

/-! ### General subordination helpers -/

section SubordinationGeneral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex linearity of a contraction semigroup is preserved by Bochner subordination. -/
theorem isComplexLinear_subordinate (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSc : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) :
    (S.subordinate hf).toStronglyContinuousSemigroup.IsComplexLinear := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c x
  rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply,
    TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply]
  have hsmul : ∀ u : ℝ≥0, S u (c • x) = c • S u x := fun u ↦ hSc.map_smul u c x
  simp_rw [hsmul]
  exact integral_smul c (fun u : ℝ≥0 ↦ S u x)

/-- The Hilbert-space adjoint commutes with Bochner subordination of complex-linear contraction
semigroups: if `S*(t) = (S(t))^*` for all `t`, then `(S^f(t))^* = (S*)^f(t)`. -/
theorem adjoint_subordinate_apply
    (S Sadj : TauCeti.Semigroups.ContractionSemigroup H)
    (hSc : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hSadjc : Sadj.toStronglyContinuousSemigroup.IsComplexLinear)
    (hadj : ∀ t : ℝ≥0,
      ContinuousLinearMap.adjoint (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t) =
        Sadj.toStronglyContinuousSemigroup.complexLinearOperator hSadjc t)
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) (t : ℝ≥0) :
    ContinuousLinearMap.adjoint
        ((S.subordinate hf).toStronglyContinuousSemigroup.complexLinearOperator
          (isComplexLinear_subordinate S hSc hf) t) =
      (Sadj.subordinate hf).toStronglyContinuousSemigroup.complexLinearOperator
        (isComplexLinear_subordinate Sadj hSadjc hf) t := by
  ext y
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply]
  have hint1 : Integrable (fun u : ℝ≥0 ↦ S u x) (TauCeti.subordinatorMeasure f t) :=
    S.integrable_orbit x _
  have hint2 : Integrable (fun u : ℝ≥0 ↦ Sadj u y) (TauCeti.subordinatorMeasure f t) :=
    Sadj.integrable_orbit y _
  have h1 : ⟪y, ∫ u : ℝ≥0, S u x ∂(TauCeti.subordinatorMeasure f t)⟫_ℂ =
      ∫ u : ℝ≥0, ⟪y, S u x⟫_ℂ ∂(TauCeti.subordinatorMeasure f t) := by
    have hL := ((innerSL ℂ y).restrictScalars ℝ).integral_comp_comm hint1
    simpa only [ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply] using hL.symm
  have h2 : ⟪∫ u : ℝ≥0, Sadj u y ∂(TauCeti.subordinatorMeasure f t), x⟫_ℂ =
      ∫ u : ℝ≥0, ⟪Sadj u y, x⟫_ℂ ∂(TauCeti.subordinatorMeasure f t) := by
    let φ : H →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun v ↦ ⟪v, x⟫_ℂ
            map_add' := fun v₁ v₂ ↦ inner_add_left v₁ v₂ x
            map_smul' := fun r v ↦ by
              rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
              change (starRingEnd ℂ) (r : ℂ) * ⟪v, x⟫_ℂ = (r : ℂ) * ⟪v, x⟫_ℂ
              rw [Complex.conj_ofReal] }
        cont := continuous_id.inner continuous_const }
    exact (φ.integral_comp_comm hint2).symm
  rw [h1, h2]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hpair := ContinuousLinearMap.adjoint_inner_left
    (S.toStronglyContinuousSemigroup.complexLinearOperator hSc u) x y
  rw [hadj u] at hpair
  simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
    TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hpair.symm

/-- Every finite Borel measure on `ℝ≥0` with total mass `≤ 1` preserves membership in any closed
convex set `C` containing `0` under Bochner integration of integrable `C`-valued maps. -/
private lemma integral_mem_closed_convex_of_mass_le_one {C : Set H}
    (hC0 : (0 : H) ∈ C) (hCc : IsClosed C) (hCconv : Convex ℝ C)
    (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (hν : ν.real univ ≤ 1)
    {g : ℝ≥0 → H} (hg_int : Integrable g ν) (hg_mem : ∀ u, g u ∈ C) :
    ∫ u, g u ∂ν ∈ C := by
  by_cases hmass : ν.real univ = 0
  · have hν0 : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hfin := measure_ne_top ν univ
      rw [measureReal_def] at hmass
      exact (ENNReal.toReal_eq_zero_iff (ν univ)).mp hmass |>.resolve_right hfin
    rw [hν0, integral_zero_measure]
    exact hC0
  · have hne : ν ≠ 0 := by
      intro h0; apply hmass; simp [h0]
    have instNeZero : NeZero ν := ⟨hne⟩
    have havg : ⨍ u, g u ∂ν ∈ C :=
      hCconv.average_mem hCc (Eventually.of_forall hg_mem) hg_int
    have hpos : 0 ≤ ν.real univ := measureReal_nonneg
    have hsub : 0 ≤ 1 - ν.real univ := sub_nonneg.mpr hν
    have hcomb := hCconv havg hC0 hpos hsub (add_sub_cancel (ν.real univ) 1)
    rw [smul_zero, add_zero, average_eq, smul_smul,
      mul_inv_cancel₀ hmass, one_smul] at hcomb
    exact hcomb

/-- For a complex-linear contraction semigroup `S` on `H`, its real Hilbert adjoint
`S.hilbertAdjoint` (with respect to `InnerProductSpace.rclikeToReal ℂ H`) agrees pointwise with
the complex Hilbert adjoint `(S_ℂ(t))^*`. -/
private lemma complexLinearOperator_adjoint_eq_hilbertAdjoint
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSc : S.toStronglyContinuousSemigroup.IsComplexLinear) (t : ℝ≥0) (y : H) :
    ContinuousLinearMap.adjoint
        (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t) y =
      (@TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint H _
        (InnerProductSpace.rclikeToReal ℂ H) _ S) t y := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  refine ext_inner_right ℂ fun x ↦ ?_
  apply Complex.ext
  · rw [ContinuousLinearMap.adjoint_inner_left]
    change RCLike.re (⟪y, (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t) x⟫_ℂ) =
      RCLike.re (⟪S.hilbertAdjoint t y, x⟫_ℂ)
    rw [← real_inner_eq_re_inner, ← real_inner_eq_re_inner,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply
        S.hilbertAdjoint,
      TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint_toStronglyContinuousSemigroup]
    exact (S.toStronglyContinuousSemigroup.inner_hilbertAdjoint_left t y x).symm
  · have hre_I : (⟪ContinuousLinearMap.adjoint
        (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t) y,
        (-Complex.I) • x⟫_ℂ).re =
      (⟪S.hilbertAdjoint t y, (-Complex.I) • x⟫_ℂ).re := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change RCLike.re (⟪y, (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t)
          ((-Complex.I) • x)⟫_ℂ) =
        RCLike.re (⟪S.hilbertAdjoint t y, (-Complex.I) • x⟫_ℂ)
      rw [← real_inner_eq_re_inner, ← real_inner_eq_re_inner,
        TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
        TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply
          S.hilbertAdjoint,
        TauCeti.Semigroups.ContractionSemigroup.hilbertAdjoint_toStronglyContinuousSemigroup]
      exact (S.toStronglyContinuousSemigroup.inner_hilbertAdjoint_left t y
        ((-Complex.I) • x)).symm
    simpa only [inner_smul_right, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] using hre_I

/-- Subordination by a Bernstein function preserves `L^∞`-contractivity of a contraction semigroup
on `L²(μ; ℂ)`. -/
theorem isLInfContractive_subordinate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : @TauCeti.Semigroups.ContractionSemigroup (Lp ℂ 2 μ) _ NormedSpace.complexToReal)
    (hLinf : IsLInfContractive S)
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) :
    IsLInfContractive
      (@TauCeti.Semigroups.ContractionSemigroup.subordinate (Lp ℂ 2 μ) _
        NormedSpace.complexToReal _ S f hf) := by
  let _ : NormedSpace ℝ (Lp ℂ 2 μ) := NormedSpace.complexToReal
  rw [isLInfContractive_iff_mapsTo_lpBallSet_one] at hLinf ⊢
  intro t u hu
  rw [TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply]
  refine integral_mem_closed_convex_of_mass_le_one (C := lpBallSet μ 1) ?_
    (isClosed_lpBallSet 1) ?_ (TauCeti.subordinatorMeasure f t)
    (hf.subordinatorMeasure_real_univ_le_one t) (S.integrable_orbit u _)
    (fun r ↦ hLinf r hu)
  · rw [mem_lpBallSet_iff]
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [hx, Pi.zero_apply, norm_zero]
    exact zero_le_one
  · intro x hx y hy a b ha hb hab
    rw [mem_lpBallSet_iff] at hx hy ⊢
    change ∀ᵐ ω ∂μ, ‖((a : ℂ) • x + (b : ℂ) • y : Lp ℂ 2 μ) ω‖ ≤ 1
    filter_upwards [hx, hy, Lp.coeFn_add ((a : ℂ) • x) ((b : ℂ) • y),
      Lp.coeFn_smul (a : ℂ) x, Lp.coeFn_smul (b : ℂ) y] with ω hxω hyω hadd haω hbω
    rw [hadd, Pi.add_apply, haω, hbω, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc ‖(a : ℂ) * x ω + (b : ℂ) * y ω‖
        ≤ ‖(a : ℂ) * x ω‖ + ‖(b : ℂ) * y ω‖ := norm_add_le _ _
      _ = |a| * ‖x ω‖ + |b| * ‖y ω‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = a * ‖x ω‖ + b * ‖y ω‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith

/-- Subordination by a Bernstein function preserves `L¹`-contractivity of any complex-linear
contraction semigroup on `L²(μ; ℂ)` over a σ-finite measure space (proved by duality through
`IsLInfContractive` of the Hilbert adjoint semigroup). -/
theorem isL1Contractive_subordinate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ]
    (S : @TauCeti.Semigroups.ContractionSemigroup (Lp ℂ 2 μ) _ NormedSpace.complexToReal)
    (hSc : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (hL1 : IsL1Contractive S)
    {f : ℝ → ℝ} (hf : TauCeti.IsBernsteinFunction f) :
    IsL1Contractive
      (@TauCeti.Semigroups.ContractionSemigroup.subordinate (Lp ℂ 2 μ) _
        NormedSpace.complexToReal _ S f hf) := by
  let _ : NormedSpace ℝ (Lp ℂ 2 μ) := NormedSpace.complexToReal
  let _ : InnerProductSpace ℝ (Lp ℂ 2 μ) := InnerProductSpace.rclikeToReal ℂ (Lp ℂ 2 μ)
  rw [isL1Contractive_def] at hL1
  set Sadj : @TauCeti.Semigroups.ContractionSemigroup (Lp ℂ 2 μ) _ NormedSpace.complexToReal :=
    S.hilbertAdjoint
  have hadj_eq : ∀ t : ℝ≥0, ∀ y : Lp ℂ 2 μ,
      ContinuousLinearMap.adjoint
          (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t) y = Sadj t y :=
    fun t y ↦ complexLinearOperator_adjoint_eq_hilbertAdjoint S hSc t y
  have hSadj_c : Sadj.toStronglyContinuousSemigroup.IsComplexLinear := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff]
    intro t c y
    rw [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← hadj_eq t (c • y), ← hadj_eq t y, map_smul]
  have hadj_op : ∀ t : ℝ≥0,
      ContinuousLinearMap.adjoint (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t) =
        Sadj.toStronglyContinuousSemigroup.complexLinearOperator hSadj_c t := by
    intro t; ext y
    rw [hadj_eq t y, TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  have hSadj_Linf : IsLInfContractive Sadj := by
    rw [isLInfContractive_def]
    intro t h
    rw [← hadj_eq t h]
    exact eLpNorm_top_adjoint_le_of_l1_contractive
      (S.toStronglyContinuousSemigroup.complexLinearOperator hSc t)
      (fun g ↦ by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
          TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
        exact hL1 t g) h
  have hSadj_sub_Linf : IsLInfContractive (Sadj.subordinate hf) :=
    isLInfContractive_subordinate Sadj hSadj_Linf hf
  rw [isLInfContractive_def] at hSadj_sub_Linf
  rw [isL1Contractive_def]
  intro t g
  set T_t := (S.subordinate hf).toStronglyContinuousSemigroup.complexLinearOperator
    (isComplexLinear_subordinate S hSc hf) t
  have hT_eq : (S.subordinate hf) t g = T_t g := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  rw [hT_eq]
  have hadj_sub : ContinuousLinearMap.adjoint T_t =
      (Sadj.subordinate hf).toStronglyContinuousSemigroup.complexLinearOperator
        (isComplexLinear_subordinate Sadj hSadj_c hf) t :=
    adjoint_subordinate_apply S Sadj hSc hSadj_c hadj_op hf t
  simpa only [one_mul] using
    ContinuousLinearMap.eLpNorm_le_of_eLpNorm_adjoint_le T_t (p := 1) (p' := ∞)
      (q := 1) (q' := ∞) ENNReal.one_ne_top (C := 1) (fun h ↦ by
        rw [one_mul, hadj_sub,
          TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_apply,
          TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
        exact hSadj_sub_Linf t h) g

/-- The subordinated contraction semigroup `S^{(α)}` for `α ∈ (0, 1]`, obtained by Bochner
subordination of `S` with the Bernstein function `s ↦ s ^ α`. -/
def subordinateRpowSemigroup (S : TauCeti.Semigroups.ContractionSemigroup H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    TauCeti.Semigroups.ContractionSemigroup H :=
  S.subordinate (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2)

/-- For `α = 1`, `subordinateRpowSemigroup S` coincides with `S`. -/
@[simp]
theorem subordinateRpowSemigroup_one (S : TauCeti.Semigroups.ContractionSemigroup H) :
    subordinateRpowSemigroup S (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) = S := by
  ext t x
  rw [subordinateRpowSemigroup, TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply]
  have hmeas : TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ (1 : ℝ)) t = Measure.dirac t := by
    have hfun : (fun s : ℝ ↦ s ^ (1 : ℝ)) = (fun s : ℝ ↦ s) := funext Real.rpow_one
    rw [hfun, TauCeti.subordinatorMeasure_id]
  rw [hmeas, integral_dirac]

/-- At `t = 0`, `subordinateRpowSemigroup S hα 0` is the identity operator. -/
@[simp]
theorem subordinateRpowSemigroup_zero (S : TauCeti.Semigroups.ContractionSemigroup H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    subordinateRpowSemigroup S hα 0 = ContinuousLinearMap.id ℝ H :=
  (subordinateRpowSemigroup S hα).toStronglyContinuousSemigroup.map_zero

end SubordinationGeneral

/-! ### Fractional semigroups and powers of closed accretive forms -/

namespace ClosedAccretiveForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The subordinated fractional contraction semigroup `e^{-t L^α}` for `α ∈ (0, 1]`. -/
def fracSemigroup (a : ClosedAccretiveForm H) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    TauCeti.Semigroups.ContractionSemigroup H :=
  subordinateRpowSemigroup a.semigroup hα

/-- Identification of `a.fracSemigroup hα` with Bochner subordination by any proof of
`TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ α)`. -/
theorem fracSemigroup_eq_subordinate (a : ClosedAccretiveForm H) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hf : TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ α)) :
    a.fracSemigroup hα = a.semigroup.subordinate hf := by
  rw [fracSemigroup, subordinateRpowSemigroup]

/-- At `t = 0`, `a.fracSemigroup hα 0` is the identity operator. -/
@[simp]
theorem fracSemigroup_zero (a : ClosedAccretiveForm H) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    a.fracSemigroup hα 0 = ContinuousLinearMap.id ℝ H :=
  subordinateRpowSemigroup_zero a.semigroup hα

/-- Complex linearity of `a.fracSemigroup hα`. -/
theorem isComplexLinear_fracSemigroup (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (a.fracSemigroup hα).toStronglyContinuousSemigroup.IsComplexLinear :=
  isComplexLinear_subordinate a.semigroup a.isComplexLinear_semigroup
    (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2)

/-- The fractional power `L^α` (`α ∈ (0, 1]`) defined as the negative complex generator of
`a.fracSemigroup hα`. -/
def fracPower (a : ClosedAccretiveForm H) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    H →ₗ.[ℂ] H :=
  -((a.fracSemigroup hα).toStronglyContinuousSemigroup.complexGenerator
    (a.isComplexLinear_fracSemigroup hα))

/-- Definitional unfolding of `a.fracPower hα`. -/
theorem fracPower_def (a : ClosedAccretiveForm H) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    a.fracPower hα =
      -((a.fracSemigroup hα).toStronglyContinuousSemigroup.complexGenerator
        (a.isComplexLinear_fracSemigroup hα)) := by
  rfl

/-- Domain of `a.fracPower hα` equals the complex generator domain of `a.fracSemigroup hα`. -/
@[simp]
theorem fracPower_domain (a : ClosedAccretiveForm H) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (a.fracPower hα).domain =
      (a.fracSemigroup hα).toStronglyContinuousSemigroup.complexDomain
        (a.isComplexLinear_fracSemigroup hα) := by
  rw [fracPower_def, LinearPMap.neg_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_domain]

/-- At `α = 1`, `a.fracSemigroup` coincides with `a.semigroup`. -/
@[simp]
theorem fracSemigroup_one (a : ClosedAccretiveForm H) :
    a.fracSemigroup (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) = a.semigroup :=
  subordinateRpowSemigroup_one a.semigroup

/-- At `α = 1`, `a.fracPower` coincides with `a.operator`. -/
@[simp]
theorem fracPower_one (a : ClosedAccretiveForm H) :
    a.fracPower (by norm_num : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) = a.operator := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  have hS : (a.fracSemigroup h1).toStronglyContinuousSemigroup =
      a.semigroup.toStronglyContinuousSemigroup := by
    rw [a.fracSemigroup_one]
  have hgen : (a.fracSemigroup h1).toStronglyContinuousSemigroup.generator =
      (-a.operator).restrictScalars ℝ := by
    rw [hS, a.semigroup_generator_eq]
  have hcgen :=
    (a.fracSemigroup h1).toStronglyContinuousSemigroup
      |>.complexGenerator_eq_of_generator_eq_restrictScalars
      (a.isComplexLinear_fracSemigroup h1) hgen
  rw [fracPower_def, hcgen, neg_neg]

/-- The Hilbert-space adjoint of `a.fracSemigroup hα t` is `a.adjoint.fracSemigroup hα t`. -/
theorem adjoint_fracSemigroup_apply (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ≥0) :
    ContinuousLinearMap.adjoint
        ((a.fracSemigroup hα).toStronglyContinuousSemigroup.complexLinearOperator
          (a.isComplexLinear_fracSemigroup hα) t) =
      (a.adjoint.fracSemigroup hα).toStronglyContinuousSemigroup.complexLinearOperator
        (a.adjoint.isComplexLinear_fracSemigroup hα) t :=
  adjoint_subordinate_apply a.semigroup a.adjoint.semigroup a.isComplexLinear_semigroup
    a.adjoint.isComplexLinear_semigroup a.adjoint_semigroup_apply
    (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2) t

/-- `a.fracPower hα` is closed. -/
theorem isClosed_fracPower (a : ClosedAccretiveForm H) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (a.fracPower hα).IsClosed := by
  rw [fracPower_def]
  set G := (a.fracSemigroup hα).toStronglyContinuousSemigroup.complexGenerator
    (a.isComplexLinear_fracSemigroup hα)
  have hcl : G.IsClosed :=
    (a.fracSemigroup hα).toStronglyContinuousSemigroup.isClosed_complexGenerator
      (a.isComplexLinear_fracSemigroup hα)
  have heq : ((-G).graph : Set (H × H)) =
      (fun p : H × H ↦ (p.1, -p.2)) ⁻¹' (G.graph : Set (H × H)) := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨x', hx'⟩, rfl, hy⟩
      refine ⟨⟨x', hx'⟩, rfl, ?_⟩
      change -G ⟨x', hx'⟩ = y at hy
      rw [← hy, neg_neg]
    · rintro ⟨⟨x', hx'⟩, rfl, hy⟩
      refine ⟨⟨x', hx'⟩, rfl, ?_⟩
      change -G ⟨x', hx'⟩ = y
      rw [hy, neg_neg]
  change IsClosed ((-G).graph : Set (H × H))
  rw [heq]
  exact hcl.preimage (continuous_fst.prodMk continuous_snd.neg)

/-- `a.fracPower hα` is densely defined. -/
theorem dense_fracPower_domain (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    Dense ((a.fracPower hα).domain : Set H) := by
  rw [fracPower_def, LinearPMap.neg_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_domain]
  exact (a.fracSemigroup hα).toStronglyContinuousSemigroup.dense_complexDomain
    (a.isComplexLinear_fracSemigroup hα)

/-- The operator domain `D(L)` is contained in `D(L^α)`. -/
theorem operator_domain_le_fracPower_domain (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    a.operator.domain ≤ (a.fracPower hα).domain := by
  intro u hu
  rw [fracPower_def, LinearPMap.neg_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_domain,
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexDomain_iff]
  have huS : u ∈ a.semigroup.toStronglyContinuousSemigroup.domain := by
    rw [← a.semigroup.toStronglyContinuousSemigroup.generator_domain, a.semigroup_generator_eq]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr hu
  exact a.semigroup.mem_subordinate_domain (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2) huS

/-- `L¹`-contractivity of `a.semigroup` implies `L¹`-contractivity of `a.fracSemigroup hα`. -/
theorem isL1Contractive_fracSemigroup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] (a : ClosedAccretiveForm (Lp ℂ 2 μ)) (hL1 : IsL1Contractive a.semigroup)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsL1Contractive (a.fracSemigroup hα) :=
  isL1Contractive_subordinate a.semigroup a.isComplexLinear_semigroup hL1
    (TauCeti.isBernsteinFunction_rpow hα.1.le hα.2)

/-- Radial truncation monotonicity for `a.fracPower hα`: if `a.semigroup` is `L¹`-contractive,
then for every `α ∈ (0, 1]`, `lam > 0`, and `u ∈ D(L^α)`,
`0 ≤ Re ⟪P^lam u, a.fracPower hα u⟫_ℂ`. -/
theorem re_inner_lpRadialTrunc_fracPower_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] (a : ClosedAccretiveForm (Lp ℂ 2 μ)) (hL1 : IsL1Contractive a.semigroup)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : (a.fracPower hα).domain)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ (⟪lpRadialTrunc lam hlam.le (u : Lp ℂ 2 μ), a.fracPower hα u⟫_ℂ).re :=
  re_inner_lpRadialTrunc_neg_complexGenerator_nonneg (a.fracSemigroup hα)
    (a.isComplexLinear_fracSemigroup hα) (a.isL1Contractive_fracSemigroup hL1 hα) u hlam

/-! ### Shifts, coercivity, and exponential decay -/

/-- Shifting the form by `κ ≥ 0` shifts the associated operator by `κ • id`:
`(a.shift hκ).operator = a.operator + κ I` (same domain, value `a.operator u + κ • u`). -/
theorem operator_shift_domain (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ) :
    (a.shift hκ).operator.domain = a.operator.domain := by
  ext u
  rw [mem_operator_domain_iff, mem_operator_domain_iff]
  have hdom : (a.shift hκ).domain = a.domain := a.shift_domain hκ
  constructor
  · rintro ⟨hu, v, hv⟩
    refine ⟨hdom ▸ hu, v - (κ : ℂ) • u, fun ψ ↦ ?_⟩
    have hψ : (ψ : H) ∈ (a.shift hκ).domain := by rw [hdom]; exact ψ.2
    have h1 := hv ⟨ψ.1, hψ⟩
    rw [a.shift_form_apply hκ] at h1
    rw [inner_sub_right, inner_smul_right]
    exact eq_sub_of_add_eq h1
  · rintro ⟨hu, v, hv⟩
    refine ⟨hdom.symm ▸ hu, v + (κ : ℂ) • u, fun ψ ↦ ?_⟩
    have hψ : (ψ : H) ∈ a.domain := by rw [← hdom]; exact ψ.2
    have h1 := hv ⟨ψ.1, hψ⟩
    rw [a.shift_form_apply hκ, inner_add_right, inner_smul_right]
    exact congrArg (· + (κ : ℂ) * ⟪(ψ : H), u⟫_ℂ) h1

/-- Pointwise action of `(a.shift hκ).operator`. -/
theorem operator_shift_apply (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ)
    (u : (a.shift hκ).operator.domain) :
    (a.shift hκ).operator u =
      a.operator ⟨u, (a.operator_shift_domain hκ) ▸ u.2⟩ + (κ : ℂ) • (u : H) := by
  refine (a.shift hκ).operator_apply_eq u fun ψ ↦ ?_
  have hdom : (a.shift hκ).domain = a.domain := a.shift_domain hκ
  have huL : (u : H) ∈ a.operator.domain := (a.operator_shift_domain hκ) ▸ u.2
  have hψ : (ψ : H) ∈ a.domain := by rw [← hdom]; exact ψ.2
  rw [a.shift_form_apply hκ, inner_add_right, inner_smul_right]
  have h1 := a.form_eq_inner_operator ⟨u, huL⟩ ⟨ψ.1, hψ⟩
  exact congrArg (· + (κ : ℂ) * ⟪(ψ : H), (u : H)⟫_ℂ) h1

/-- Shifting the form by `κ ≥ 0` multiplies the semigroup by `exp (-κ t)`. -/
theorem semigroup_shift_apply (a : ClosedAccretiveForm H) {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ≥0) :
    (a.shift hκ).semigroup t = Real.exp (-(κ * (t : ℝ))) • a.semigroup t := by
  have hgen : (a.shift hκ).semigroup.toStronglyContinuousSemigroup.generator =
      (a.semigroup.toStronglyContinuousSemigroup.expShift κ).generator := by
    rw [(a.shift hκ).semigroup_generator_eq,
      TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift,
      a.semigroup_generator_eq]
    refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
    · rw [LinearPMap.subScalar_domain]
      ext u
      simp only [LinearPMap.mem_restrictScalars_domain, LinearPMap.neg_domain,
        a.operator_shift_domain hκ]
    · have hxL : x ∈ a.operator.domain := by
        simpa only [LinearPMap.subScalar_domain, LinearPMap.mem_restrictScalars_domain,
          LinearPMap.neg_domain] using hx₂
      have hxLs : x ∈ (a.shift hκ).operator.domain := (a.operator_shift_domain hκ).symm ▸ hxL
      rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply,
        LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply,
        a.operator_shift_apply hκ ⟨x, hxLs⟩, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      abel
  have heq := TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq hgen
  have ht := congrArg (fun S ↦ S t) heq
  simpa only [TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply] using ht

/-- If `a` is `δ`-coercive (`0 < δ`), then `a.semigroup` satisfies the exponential decay bound
`‖a.semigroup t‖ ≤ exp (-δ * t)` for all `t : ℝ≥0`. -/
theorem norm_semigroup_le_exp_of_isCoercive (a : ClosedAccretiveForm H) {δ : ℝ} (hδ : 0 < δ)
    (hcoerc : a.IsCoercive δ) (t : ℝ≥0) :
    ‖a.semigroup t‖ ≤ Real.exp (-(δ * (t : ℝ))) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  set S_up : TauCeti.Semigroups.StronglyContinuousSemigroup H :=
    a.semigroup.toStronglyContinuousSemigroup.expShift (-δ)
  have hgen_up : S_up.generator = LinearPMap.subScalar ((-a.operator).restrictScalars ℝ) (-δ) := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift, a.semigroup_generator_eq]
  have hdiss : TauCeti.Semigroups.IsDissipative S_up.generator := by
    rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
    intro u
    have huL : (u : H) ∈ a.operator.domain := by
      have hu2 : (u : H) ∈ (LinearPMap.subScalar ((-a.operator).restrictScalars ℝ) (-δ)).domain :=
        hgen_up ▸ u.2
      simpa only [LinearPMap.subScalar_domain, LinearPMap.mem_restrictScalars_domain,
        LinearPMap.neg_domain] using hu2
    have hval : S_up.generator u = -a.operator ⟨u, huL⟩ + (δ : ℂ) • (u : H) := by
      have h1 : S_up.generator u =
          LinearPMap.subScalar ((-a.operator).restrictScalars ℝ) (-δ)
            ⟨u, hgen_up ▸ u.2⟩ := LinearPMap.congr_fun hgen_up u.2 (hgen_up ▸ u.2)
      rw [h1, LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply,
        neg_smul, sub_neg_eq_add, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    have hself : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (u : H)).symm
    rw [hval, real_inner_eq_re_inner, RCLike.re_to_complex, inner_add_left, inner_neg_left,
      inner_smul_left, Complex.add_re, Complex.neg_re, Complex.conj_ofReal,
      Complex.re_ofReal_mul, ← inner_conj_symm (a.operator ⟨u, huL⟩) (u : H), Complex.conj_re,
      hself]
    have hge := a.re_inner_operator_ge_of_isCoercive hcoerc ⟨u, huL⟩
    linarith
  have hmdiss : TauCeti.Semigroups.IsMDissipative S_up.generator := by
    have h1δ : 0 < 1 + δ := by linarith
    refine hdiss.isMDissipative h1δ fun f ↦ ?_
    refine ⟨⟨a.resolvent one_pos f, ?_⟩, ?_⟩
    · rw [hgen_up, LinearPMap.subScalar_domain, LinearPMap.mem_restrictScalars_domain,
        LinearPMap.neg_domain]
      exact a.resolvent_mem_operator_domain one_pos f
    · have hval : S_up.generator ⟨a.resolvent one_pos f, by
          rw [hgen_up, LinearPMap.subScalar_domain, LinearPMap.mem_restrictScalars_domain,
            LinearPMap.neg_domain]
          exact a.resolvent_mem_operator_domain one_pos f⟩ =
          -a.operator ⟨a.resolvent one_pos f, a.resolvent_mem_operator_domain one_pos f⟩ +
            (δ : ℂ) • a.resolvent one_pos f := by
        have h1 := LinearPMap.congr_fun hgen_up (x := a.resolvent one_pos f) (by
          rw [hgen_up, LinearPMap.subScalar_domain, LinearPMap.mem_restrictScalars_domain,
            LinearPMap.neg_domain]
          exact a.resolvent_mem_operator_domain one_pos f) (by
          rw [LinearPMap.subScalar_domain, LinearPMap.mem_restrictScalars_domain,
            LinearPMap.neg_domain]
          exact a.resolvent_mem_operator_domain one_pos f)
        rw [h1, LinearPMap.subScalar_apply, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply,
          neg_smul, sub_neg_eq_add, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl
      dsimp only
      calc (1 + δ) • a.resolvent one_pos f -
            S_up.generator ⟨a.resolvent one_pos f, _⟩
          = a.operator ⟨a.resolvent one_pos f, a.resolvent_mem_operator_domain one_pos f⟩ +
              a.resolvent one_pos f := by
            rw [hval, add_smul, one_smul, ← algebraMap_smul ℂ δ, Complex.coe_algebraMap,
              sub_add_eq_sub_sub, sub_neg_eq_add]
            abel
        _ = f := by
            simpa only [Complex.ofReal_one, one_smul] using a.operator_resolvent_add_smul one_pos f
  have hdense : Dense (S_up.generator.domain : Set H) := by
    rw [S_up.generator_domain]
    exact S_up.dense_domain
  set C_up : TauCeti.Semigroups.ContractionSemigroup H := hmdiss.yosidaLimitSemigroup hdense
  have hS_up_eq : S_up = C_up.toStronglyContinuousSemigroup :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
      (hmdiss.yosidaLimitSemigroup_generator hdense).symm
  have hnorm_up : ‖S_up t‖ ≤ 1 := by
    rw [hS_up_eq]
    exact C_up.contracting t
  have hrel : a.semigroup t = Real.exp (-(δ * (t : ℝ))) • S_up t := by
    ext x
    simp only [S_up, TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply_apply,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      smul_apply, smul_smul, ← Real.exp_add]
    have hexp : -(δ * (t : ℝ)) + -(-δ * (t : ℝ)) = 0 := by ring
    rw [hexp, Real.exp_zero, one_smul]
  rw [hrel]
  calc ‖Real.exp (-(δ * (t : ℝ))) • S_up t‖
      ≤ ‖Real.exp (-(δ * (t : ℝ)))‖ * ‖S_up t‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ = Real.exp (-(δ * (t : ℝ))) * ‖S_up t‖ := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (-(δ * (t : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hnorm_up (Real.exp_pos _).le
    _ = Real.exp (-(δ * (t : ℝ))) := mul_one _

/-- If `a` is `δ`-coercive (`0 < δ`), then for every `α ∈ (0, 1]`, the fractional semigroup
satisfies `‖a.fracSemigroup hα t‖ ≤ exp (-δ^α * t)`. -/
theorem norm_fracSemigroup_le_exp_of_isCoercive (a : ClosedAccretiveForm H)
    {δ : ℝ} (hδ : 0 < δ) (hcoerc : a.IsCoercive δ)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ≥0) :
    ‖a.fracSemigroup hα t‖ ≤ Real.exp (-(δ ^ α * (t : ℝ))) := by
  have hf : TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ α) :=
    TauCeti.isBernsteinFunction_rpow hα.1.le hα.2
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun x ↦ ?_
  rw [fracSemigroup, subordinateRpowSemigroup,
    TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply]
  have hint_exp : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(δ * (u : ℝ))) * ‖x‖)
      (TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) := by
    refine ((integrable_const ‖x‖).mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg x))]
    have hexp : Real.exp (-(δ * (u : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [u.coe_nonneg]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (norm_nonneg x)
  calc ‖∫ u : ℝ≥0, a.semigroup u x ∂(TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t)‖
      ≤ ∫ u : ℝ≥0, ‖a.semigroup u x‖
          ∂(TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ≥0, Real.exp (-(δ * (u : ℝ))) * ‖x‖
          ∂(TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) := by
        refine integral_mono_ae (a.semigroup.integrable_orbit x _).norm hint_exp
          (Eventually.of_forall fun u ↦ ?_)
        exact ((a.semigroup u).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (a.norm_semigroup_le_exp_of_isCoercive hδ hcoerc u)
            (norm_nonneg x))
    _ = (∫ u : ℝ≥0, Real.exp (-(δ * (u : ℝ)))
          ∂(TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t)) * ‖x‖ := integral_mul_const _ _
    _ = TauCeti.laplaceTransform (TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t) δ * ‖x‖ := by
        rw [TauCeti.laplaceTransform_apply]
    _ = Real.exp (-(δ ^ α * (t : ℝ))) * ‖x‖ := by
        rw [hf.laplaceTransform_subordinatorMeasure t hδ.le, mul_comm (t : ℝ) (δ ^ α)]

/-- Coercivity preservation for fractional powers: if `a` is `δ`-coercive (`0 < δ`), then
`δ ^ α * ‖u‖² ≤ Re ⟪u, a.fracPower hα u⟫_ℂ` for every `u ∈ D(L^α)`. -/
theorem re_inner_fracPower_ge_of_isCoercive (a : ClosedAccretiveForm H)
    {δ : ℝ} (hδ : 0 < δ) (hcoerc : a.IsCoercive δ)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (u : (a.fracPower hα).domain) :
    δ ^ α * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), a.fracPower hα u⟫_ℂ).re := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  set c : ℝ := δ ^ α
  set Sα := (a.fracSemigroup hα).toStronglyContinuousSemigroup
  set T_up : TauCeti.Semigroups.ContractionSemigroup H :=
    { toStronglyContinuousSemigroup := Sα.expShift (-c)
      contracting := fun t ↦ by
        change ‖(Sα.expShift (-c)) t‖ ≤ 1
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.expShift_apply]
        calc ‖Real.exp (-(-c * (t : ℝ))) • Sα t‖
            ≤ ‖Real.exp (-(-c * (t : ℝ)))‖ * ‖Sα t‖ := ContinuousLinearMap.opNorm_smul_le _ _
          _ = Real.exp (c * (t : ℝ)) * ‖a.fracSemigroup hα t‖ := by
              rw [neg_mul, neg_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
              rfl
          _ ≤ Real.exp (c * (t : ℝ)) * Real.exp (-(c * (t : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (a.norm_fracSemigroup_le_exp_of_isCoercive hδ hcoerc hα t) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] }
  have hu_gen : (u : H) ∈ Sα.generator.domain := by
    have h1 : (u : H) ∈ (Sα.complexGenerator (a.isComplexLinear_fracSemigroup hα)).domain := u.2
    rw [Sα.complexGenerator_domain, Sα.mem_complexDomain_iff, ← Sα.generator_domain] at h1
    exact h1
  have hu_up : (u : H) ∈ T_up.toStronglyContinuousSemigroup.generator.domain := by
    change (u : H) ∈ (Sα.expShift (-c)).generator.domain
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift,
      LinearPMap.subScalar_domain]
    exact hu_gen
  have hnonpos := T_up.real_inner_generator_nonpos ⟨u, hu_up⟩
  have hgen_val : T_up.toStronglyContinuousSemigroup.generator ⟨u, hu_up⟩ =
      -(a.fracPower hα u) + (c : ℂ) • (u : H) := by
    have h1 : T_up.toStronglyContinuousSemigroup.generator ⟨u, hu_up⟩ =
        LinearPMap.subScalar Sα.generator (-c) ⟨u, by rwa [LinearPMap.subScalar_domain]⟩ :=
      LinearPMap.congr_fun
        (TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift Sα (-c))
        hu_up (by rwa [LinearPMap.subScalar_domain])
    rw [h1, LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hfp : a.fracPower hα u = -Sα.generator ⟨u, hu_gen⟩ := by
      have hu_c : (u : H) ∈ (-(Sα.complexGenerator (a.isComplexLinear_fracSemigroup hα))).domain :=
        (a.fracPower_def hα) ▸ u.2
      rw [LinearPMap.congr_fun (a.fracPower_def hα) u.2 hu_c, LinearPMap.neg_apply,
        Sα.complexGenerator_apply (a.isComplexLinear_fracSemigroup hα) ⟨u, hu_c⟩]
    rw [hfp, neg_neg]
    rfl
  have hself : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (u : H)).symm
  rw [hgen_val, real_inner_eq_re_inner, RCLike.re_to_complex, inner_add_left, inner_neg_left,
    inner_smul_left, Complex.add_re, Complex.neg_re, Complex.conj_ofReal, Complex.re_ofReal_mul,
    ← inner_conj_symm (a.fracPower hα u) (u : H), Complex.conj_re, hself] at hnonpos
  linarith

/-- For a `δ`-coercive form (`0 < δ`) and `α ∈ (0, 1]`, every `lam > 0` lies in the complex
resolvent set of `-a.fracPower hα` with operator-norm bound `(lam + δ^α)⁻¹`. -/
theorem norm_resolvent_neg_fracPower_le_of_isCoercive (a : ClosedAccretiveForm H)
    {δ : ℝ} (hδ : 0 < δ) (hcoerc : a.IsCoercive δ)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) :
    ((lam : ℂ) ∈ LinearPMap.resolventSet (-a.fracPower hα)) ∧
      ‖LinearPMap.resolvent (-a.fracPower hα) (lam : ℂ)‖ ≤ (lam + δ ^ α)⁻¹ := by
  set Sα := (a.fracSemigroup hα).toStronglyContinuousSemigroup
  set c : ℝ := δ ^ α
  have hc : 0 < c := Real.rpow_pos_of_pos hδ α
  have hneg : -a.fracPower hα = Sα.complexGenerator (a.isComplexLinear_fracSemigroup hα) := by
    rw [fracPower_def, neg_neg]
  have hgb : Sα.HasGrowthBound (-c) 1 := by
    refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl
      fun t ht ↦ ?_
    rw [one_mul, Sα.realOperator_def, neg_mul]
    have hcoe : ((t.toNNReal : ℝ)) = t := Real.coe_toNNReal t ht
    have hbd := a.norm_fracSemigroup_le_exp_of_isCoercive hδ hcoerc hα t.toNNReal
    change ‖a.fracSemigroup hα t.toNNReal‖ ≤ Real.exp (-(δ ^ α * t))
    simpa only [hcoe] using hbd
  have hlt : -c < ((lam : ℂ)).re := by rw [Complex.ofReal_re]; linarith
  rw [hneg]
  refine ⟨Sα.mem_resolventSet_complexGenerator (a.isComplexLinear_fracSemigroup hα) hgb hlt, ?_⟩
  have hbd := Sα.norm_resolvent_complexGenerator_le (a.isComplexLinear_fracSemigroup hα) hgb hlt
  simpa only [Complex.ofReal_re, sub_neg_eq_add, one_div] using hbd

/-! ### Self-adjointness for symmetric forms -/

/-- If `a` is symmetric (`a.adjoint = a`), then `a.operator` is self-adjoint. -/
theorem isSelfAdjoint_operator (a : ClosedAccretiveForm H) (hsym : a.adjoint = a) :
    IsSelfAdjoint a.operator := by
  rw [LinearPMap.isSelfAdjoint_def, a.operator_adjoint_eq, hsym]

/-- If `a` is symmetric (`a.adjoint = a`), then for every `α ∈ (0, 1]`, the fractional power
`a.fracPower hα` is self-adjoint. -/
theorem isSelfAdjoint_fracPower (a : ClosedAccretiveForm H) (hsym : a.adjoint = a)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    IsSelfAdjoint (a.fracPower hα) := by
  set Sα := (a.fracSemigroup hα).toStronglyContinuousSemigroup
  have hSα : Sα.IsComplexLinear := a.isComplexLinear_fracSemigroup hα
  have hadj_t : ∀ t : ℝ≥0,
      ContinuousLinearMap.adjoint (Sα.complexLinearOperator hSα t) =
        Sα.complexLinearOperator hSα t := by
    intro t
    have h := a.adjoint_fracSemigroup_apply hα t
    rw [hsym] at h
    exact h
  have hsym_op : (a.fracPower hα).IsFormalAdjoint (a.fracPower hα) := by
    intro u v
    set x : H := (u : H)
    set y : H := (v : H)
    have hx_dom : x ∈ Sα.domain := by
      have h : x ∈ (a.fracPower hα).domain := u.2
      rw [a.fracPower_domain hα, Sα.mem_complexDomain_iff] at h
      exact h
    have hy_dom : y ∈ Sα.domain := by
      have h : y ∈ (a.fracPower hα).domain := v.2
      rw [a.fracPower_domain hα, Sα.mem_complexDomain_iff] at h
      exact h
    have hfp_eq : ∀ (w : (a.fracPower hα).domain) (hw : (w : H) ∈ Sα.domain),
        a.fracPower hα w = -Sα.generator ⟨w, Sα.generator_domain.symm ▸ hw⟩ := fun w hw ↦ by
      have hw_c : (w : H) ∈ (-(Sα.complexGenerator hSα)).domain := (a.fracPower_def hα) ▸ w.2
      rw [LinearPMap.congr_fun (a.fracPower_def hα) w.2 hw_c, LinearPMap.neg_apply,
        Sα.complexGenerator_apply hSα ⟨w, hw_c⟩]
    have hlim_u : Tendsto
        (fun t : ℝ ↦ (1 / t) • (x - Sα.realOperator t x))
        (𝓝[>] 0) (𝓝 (a.fracPower hα u)) := by
      rw [hfp_eq u hx_dom]
      have h := (Sα.generator_tendsto ⟨x, hx_dom⟩).neg
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [← smul_neg, neg_sub]
    have hlim_v : Tendsto
        (fun t : ℝ ↦ (1 / t) • (y - Sα.realOperator t y))
        (𝓝[>] 0) (𝓝 (a.fracPower hα v)) := by
      rw [hfp_eq v hy_dom]
      have h := (Sα.generator_tendsto ⟨y, hy_dom⟩).neg
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [← smul_neg, neg_sub]
    have hinner_u := (hlim_u.inner tendsto_const_nhds : Tendsto
      (fun t : ℝ ↦ ⟪(1 / t) • (x - Sα.realOperator t x), y⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪a.fracPower hα u, y⟫_ℂ))
    have hinner_v := (tendsto_const_nhds.inner hlim_v : Tendsto
      (fun t : ℝ ↦ ⟪x, (1 / t) • (y - Sα.realOperator t y)⟫_ℂ)
      (𝓝[>] 0) (𝓝 ⟪x, a.fracPower hα v⟫_ℂ))
    have heq : (fun t : ℝ ↦ ⟪(1 / t) • (x - Sα.realOperator t x), y⟫_ℂ) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦ ⟪x, (1 / t) • (y - Sα.realOperator t y)⟫_ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal, inner_sub_left, inner_sub_right]
      congr 1
      have hpair : ⟪Sα.realOperator t x, y⟫_ℂ = ⟪x, Sα.realOperator t y⟫_ℂ := by
        have h1 := ContinuousLinearMap.adjoint_inner_right (Sα.complexLinearOperator hSα t.toNNReal)
          x y
        rw [hadj_t t.toNNReal] at h1
        simpa only [Sα.realOperator_def, Sα.complexLinearOperator_apply] using h1.symm
      rw [hpair]
    exact tendsto_nhds_unique (hinner_u.congr' heq) hinner_v
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul hsym_op (μ := -1) fun f ↦ ?_
  have hgb : Sα.HasGrowthBound 0 1 :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
      rw [one_mul, zero_mul, Real.exp_zero, Sα.realOperator_def]
      exact (a.fracSemigroup hα).contracting t.toNNReal
  have hmem : (1 : ℂ) ∈ LinearPMap.resolventSet (Sα.complexGenerator hSα) :=
    Sα.mem_resolventSet_complexGenerator hSα hgb (by norm_num)
  have hR := LinearPMap.isResolventAt_resolvent hmem
  set u : H := LinearPMap.resolvent (Sα.complexGenerator hSα) 1 f
  have hu_c : u ∈ (-(Sα.complexGenerator hSα)).domain := hR.mem_domain f
  have hu_dom : u ∈ (a.fracPower hα).domain := (a.fracPower_def hα).symm ▸ hu_c
  refine ⟨⟨u, hu_dom⟩, ?_⟩
  have h1 := hR.smul_sub_apply f
  rw [one_smul] at h1
  change a.fracPower hα ⟨u, hu_dom⟩ - ((-1 : ℝ) : ℂ) • u = f
  rw [LinearPMap.congr_fun (a.fracPower_def hα) hu_dom hu_c, LinearPMap.neg_apply,
    Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add, add_comm]
  simpa only [sub_eq_add_neg] using h1

/-- Specialization of `isSelfAdjoint_fracPower` to `α = 1 / 2`. -/
theorem isSelfAdjoint_fracPower_half (a : ClosedAccretiveForm H) (hsym : a.adjoint = a) :
    IsSelfAdjoint (a.fracPower (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)) :=
  a.isSelfAdjoint_fracPower hsym (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1)



/-! ### Shift-perturbation identity and core approximation -/

private lemma norm_semigroup_apply_le (a : ClosedAccretiveForm H) (t : ℝ≥0) (x : H) :
    ‖a.semigroup t x‖ ≤ ‖x‖ :=
  ((a.semigroup t).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (a.semigroup.contracting t))

private lemma resolvent_eq_semigroup_resolvent (a : ClosedAccretiveForm H) {lam : ℝ}
    (hlam : 0 < lam) (x : H) :
    a.resolvent hlam x = a.semigroup.resolvent lam hlam x := by
  have hu_dom : a.semigroup.resolvent lam hlam x ∈ a.operator.domain := by
    have hmem : a.semigroup.resolvent lam hlam x ∈
        a.semigroup.toStronglyContinuousSemigroup.generator.domain := by
      rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
      exact a.semigroup.resolvent_mem_domain lam hlam x
    rw [a.semigroup_generator_eq, LinearPMap.mem_restrictScalars_domain,
      LinearPMap.neg_domain] at hmem
    exact hmem
  have hri := a.semigroup.resolventRightInv lam hlam x
  have hgen_val : a.semigroup.toStronglyContinuousSemigroup.generator
      ⟨a.semigroup.resolvent lam hlam x, by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
        exact a.semigroup.resolvent_mem_domain lam hlam x⟩ =
      -a.operator ⟨a.semigroup.resolvent lam hlam x, hu_dom⟩ := by
    have h1 := LinearPMap.congr_fun a.semigroup_generator_eq
      (by rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact a.semigroup.resolvent_mem_domain lam hlam x)
      ((LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr hu_dom)
    rw [h1, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
  rw [hgen_val, sub_neg_eq_add, add_comm, RCLike.real_smul_eq_coe_smul (K := ℂ)] at hri
  calc a.resolvent hlam x
      = a.resolvent hlam (a.operator ⟨a.semigroup.resolvent lam hlam x, hu_dom⟩ +
          (lam : ℂ) • a.semigroup.resolvent lam hlam x) := congrArg (a.resolvent hlam) hri.symm
    _ = a.semigroup.resolvent lam hlam x :=
          a.resolvent_operator_add_smul hlam ⟨a.semigroup.resolvent lam hlam x, hu_dom⟩

/-- `a.resolvent hlam` commutes with `a.semigroup t`. -/
theorem resolvent_comm_semigroup (a : ClosedAccretiveForm H) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ≥0) (x : H) :
    a.semigroup t (a.resolvent hlam x) = a.resolvent hlam (a.semigroup t x) := by
  rw [a.resolvent_eq_semigroup_resolvent hlam x, a.resolvent_eq_semigroup_resolvent hlam,
    a.semigroup.resolvent_apply lam hlam x, a.semigroup.resolvent_apply lam hlam]
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s)) • a.semigroup.realOperator s x)
      (Set.Ioi 0) volume := by
    have hint_exp : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s))) (Set.Ioi 0) volume :=
      by simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0
    refine (hint_exp.mul_const ‖x‖).mono' ?_ ?_
    · have hcont : Continuous
          (fun s : ℝ ↦ Real.exp (-(lam * s)) • a.semigroup.realOperator s x) := by
        simp_rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).smul
          ((a.semigroup.continuous_orbit x).comp continuous_real_toNNReal)
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
      exact mul_le_mul_of_nonneg_left (a.norm_semigroup_apply_le _ x) (Real.exp_nonneg _)
  rw [← (a.semigroup t).integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [map_smul]
  simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  congr 1
  change a.semigroup.toStronglyContinuousSemigroup t
      (a.semigroup.toStronglyContinuousSemigroup s.toNNReal x) =
    a.semigroup.toStronglyContinuousSemigroup s.toNNReal
      (a.semigroup.toStronglyContinuousSemigroup t x)
  rw [← a.semigroup.toStronglyContinuousSemigroup.map_add_apply, add_comm,
    a.semigroup.toStronglyContinuousSemigroup.map_add_apply]

/-- `a.resolvent hlam` commutes with `a.fracSemigroup hα t`. -/
theorem resolvent_comm_fracSemigroup (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0) (x : H) :
    a.fracSemigroup hα t (a.resolvent hlam x) = a.resolvent hlam (a.fracSemigroup hα t x) := by
  rw [fracSemigroup, subordinateRpowSemigroup,
    TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply,
    TauCeti.Semigroups.ContractionSemigroup.subordinate_apply_apply]
  have hcomm := ((a.resolvent hlam).restrictScalars ℝ).integral_comp_comm
    (a.semigroup.integrable_orbit x (TauCeti.subordinatorMeasure (fun s : ℝ ↦ s ^ α) t))
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  exact a.resolvent_comm_semigroup hlam u x

/-- `a.fracPower hα` commutes with `a.resolvent hlam` on `D(L^α)`. -/
theorem fracPower_resolvent_apply (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {lam : ℝ} (hlam : 0 < lam)
    (u : (a.fracPower hα).domain) :
    a.fracPower hα ⟨a.resolvent hlam (u : H),
        a.operator_domain_le_fracPower_domain hα (a.resolvent_mem_operator_domain hlam (u : H))⟩ =
      a.resolvent hlam (a.fracPower hα u) := by
  set Sα := (a.fracSemigroup hα).toStronglyContinuousSemigroup
  have hSα := a.isComplexLinear_fracSemigroup hα
  have hu_dom : (u : H) ∈ Sα.domain := by
    have h : (u : H) ∈ Sα.complexDomain hSα := (a.fracPower_domain hα) ▸ u.2
    exact (Sα.mem_complexDomain_iff hSα _).mp h
  have hru_dom : a.resolvent hlam (u : H) ∈ Sα.domain := by
    have h : a.resolvent hlam (u : H) ∈ Sα.complexDomain hSα :=
      (a.fracPower_domain hα) ▸
        a.operator_domain_le_fracPower_domain hα (a.resolvent_mem_operator_domain hlam (u : H))
    exact (Sα.mem_complexDomain_iff hSα _).mp h
  have hfp : ∀ (w : (a.fracPower hα).domain) (hw : (w : H) ∈ Sα.domain),
      a.fracPower hα w = -Sα.generator ⟨w, Sα.generator_domain.symm ▸ hw⟩ := fun w hw ↦ by
    have hw_c : (w : H) ∈ (-(Sα.complexGenerator hSα)).domain := (a.fracPower_def hα) ▸ w.2
    rw [LinearPMap.congr_fun (a.fracPower_def hα) w.2 hw_c, LinearPMap.neg_apply,
      Sα.complexGenerator_apply hSα ⟨w, hw_c⟩]
  have hlim1 : Tendsto (fun t : ℝ ↦ (1 / t) • (Sα.realOperator t (a.resolvent hlam (u : H)) -
      a.resolvent hlam (u : H))) (𝓝[>] 0)
      (𝓝 (Sα.generator ⟨a.resolvent hlam (u : H), Sα.generator_domain.symm ▸ hru_dom⟩)) :=
    Sα.generator_tendsto ⟨a.resolvent hlam (u : H), hru_dom⟩
  have hlim2 : Tendsto
      (fun t : ℝ ↦ a.resolvent hlam ((1 / t) • (Sα.realOperator t (u : H) - (u : H))))
      (𝓝[>] 0) (𝓝 (a.resolvent hlam (Sα.generator ⟨u, Sα.generator_domain.symm ▸ hu_dom⟩))) :=
    ((a.resolvent hlam).continuous.tendsto _).comp (Sα.generator_tendsto ⟨u, hu_dom⟩)
  have heq : (fun t : ℝ ↦ (1 / t) • (Sα.realOperator t (a.resolvent hlam (u : H)) -
        a.resolvent hlam (u : H))) =ᶠ[𝓝[>] 0]
      (fun t : ℝ ↦ a.resolvent hlam ((1 / t) • (Sα.realOperator t (u : H) - (u : H)))) := by
    filter_upwards [self_mem_nhdsWithin] with t _
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Sα.realOperator_def]
    rw [map_smul, map_sub]
    congr 2
    exact a.resolvent_comm_fracSemigroup hα hlam t.toNNReal (u : H)
  have hgen := tendsto_nhds_unique (hlim1.congr' heq) hlim2
  rw [hfp ⟨a.resolvent hlam (u : H), _⟩ hru_dom, hfp u hu_dom, hgen, map_neg]

private lemma tendsto_nat_smul_resolvent (a : ClosedAccretiveForm H) (x : H) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ) • a.resolvent (Nat.cast_add_one_pos n) x)
      atTop (𝓝 x) := by
  have h := a.semigroup.toStronglyContinuousSemigroup.tendsto_smul_resolventFun_apply
    a.semigroup.hasGrowthBound x
  have hcomp := h.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine hcomp.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  rw [← a.semigroup.resolventFun_eq, a.semigroup.resolventFun_of_pos hpos,
    ← a.resolvent_eq_semigroup_resolvent hpos x, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma exists_fracPower_shift_diff (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ D : H →L[ℂ] H, ‖D‖ ≤ κ ^ α ∧
      ∀ u : a.operator.domain,
        (a.shift hκ).fracPower hα ⟨u, (a.shift hκ).operator_domain_le_fracPower_domain hα
            ((a.operator_shift_domain hκ).symm ▸ u.2)⟩ =
          a.fracPower hα ⟨u, a.operator_domain_le_fracPower_domain hα u.2⟩ + D (u : H) := by
  have hf : TauCeti.IsBernsteinFunction (fun s : ℝ ↦ s ^ α) :=
    TauCeti.isBernsteinFunction_rpow hα.1.le hα.2
  obtain ⟨a₀, b₀, ν, _, hb₀, hν, hf_eq⟩ := hf.exists_eqOn_bernsteinLevyKhintchineExponent
  have ha0 : a₀ = 0 := by
    have h0 := hf_eq (le_refl (0 : ℝ))
    dsimp only at h0
    rw [Real.zero_rpow hα.1.ne', TauCeti.bernsteinLevyKhintchineExponent_zero] at h0
    exact h0.symm
  have hker_int : Integrable (fun t : ℝ≥0 ↦ 1 - Real.exp (-(κ * (t : ℝ)))) ν :=
    TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hκ
  have hκ_eq : b₀ * κ + ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) ∂ν = κ ^ α := by
    have h1 := hf_eq hκ
    dsimp only at h1
    rw [TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply,
      ha0, zero_add] at h1
    exact h1.symm
  have hint_x : ∀ x : H, Integrable
      (fun t : ℝ≥0 ↦ (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t x) ν := fun x ↦ by
    refine (hker_int.mul_const ‖x‖).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · exact ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_subtype_val).neg)).smul
        (a.semigroup.continuous_orbit x)).aestronglyMeasurable
    · have hnn : 0 ≤ 1 - Real.exp (-(κ * (t : ℝ))) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg]))
      rw [norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (a.norm_semigroup_apply_le t x) hnn
  let D : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun x ↦ (b₀ * κ) • x +
        ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t x ∂ν
      map_add' := fun x y ↦ by
        simp_rw [map_add, smul_add]
        rw [integral_add (hint_x x) (hint_x y)]
        abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have hsmul : ∀ t : ℝ≥0,
            (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t (c • x) =
              c • ((1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t x) := fun t ↦ by
          have h1 : a.semigroup t (c • x) = c • a.semigroup t x :=
            a.isComplexLinear_semigroup.map_smul t c x
          rw [h1, smul_comm]
        simp_rw [hsmul]
        rw [integral_smul, smul_add, smul_comm] }
    (κ ^ α)
    (fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖(b₀ * κ) • x + ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t x ∂ν‖
          ≤ ‖(b₀ * κ) • x‖ + ‖∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t x ∂ν‖ :=
            norm_add_le _ _
        _ ≤ (b₀ * κ) * ‖x‖ + ∫ t : ℝ≥0, ‖(1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t x‖ ∂ν := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hb₀ hκ)]
            exact add_le_add le_rfl (norm_integral_le_integral_norm _)
        _ ≤ (b₀ * κ) * ‖x‖ + ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) * ‖x‖ ∂ν := by
            refine add_le_add le_rfl (integral_mono_ae (hint_x x).norm (hker_int.mul_const ‖x‖)
              (Eventually.of_forall fun t ↦ ?_))
            have hnn : 0 ≤ 1 - Real.exp (-(κ * (t : ℝ))) :=
              sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg]))
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (a.norm_semigroup_apply_le t x) hnn
        _ = (b₀ * κ + ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) ∂ν) * ‖x‖ := by
            rw [integral_mul_const]; ring
        _ = κ ^ α * ‖x‖ := by rw [hκ_eq])
  refine ⟨D, LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg hκ α) _, fun u ↦ ?_⟩
  have huS : (u : H) ∈ a.semigroup.toStronglyContinuousSemigroup.domain := by
    rw [← a.semigroup.toStronglyContinuousSemigroup.generator_domain, a.semigroup_generator_eq]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr u.2
  have huSκ : (u : H) ∈ (a.shift hκ).semigroup.toStronglyContinuousSemigroup.domain := by
    rw [← (a.shift hκ).semigroup.toStronglyContinuousSemigroup.generator_domain,
      (a.shift hκ).semigroup_generator_eq]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-(a.shift hκ).operator)).mpr
      ((a.operator_shift_domain hκ).symm ▸ u.2)
  have hgen1 := a.semigroup.generator_subordinate hf hb₀ hν hf_eq huS
  have hgen2 := (a.shift hκ).semigroup.generator_subordinate hf hb₀ hν hf_eq huSκ
  have hfp1 : a.fracPower hα ⟨u, a.operator_domain_le_fracPower_domain hα u.2⟩ =
      -((a.semigroup.subordinate hf).toStronglyContinuousSemigroup.generator
        ⟨u, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact a.semigroup.mem_subordinate_domain hf huS⟩) := by
    have hdom := a.operator_domain_le_fracPower_domain hα u.2
    have hdom_c : (u : H) ∈
        (-((a.fracSemigroup hα).toStronglyContinuousSemigroup.complexGenerator
          (a.isComplexLinear_fracSemigroup hα))).domain := by
      rw [← a.fracPower_def hα]; exact hdom
    rw [LinearPMap.congr_fun (a.fracPower_def hα) hdom hdom_c,
      LinearPMap.neg_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_apply]
    rfl
  have hu_sh : (u : H) ∈ (a.shift hκ).operator.domain := by
    rw [a.operator_shift_domain hκ]; exact u.2
  have hfp2 : (a.shift hκ).fracPower hα ⟨u, (a.shift hκ).operator_domain_le_fracPower_domain hα
        hu_sh⟩ =
      -(((a.shift hκ).semigroup.subordinate hf).toStronglyContinuousSemigroup.generator
        ⟨u, by
          rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
          exact (a.shift hκ).semigroup.mem_subordinate_domain hf huSκ⟩) := by
    have hdom := (a.shift hκ).operator_domain_le_fracPower_domain hα hu_sh
    have hdom_c : (u : H) ∈
        (-(((a.shift hκ).fracSemigroup hα).toStronglyContinuousSemigroup.complexGenerator
          ((a.shift hκ).isComplexLinear_fracSemigroup hα))).domain := by
      rw [← (a.shift hκ).fracPower_def hα]; exact hdom
    rw [LinearPMap.congr_fun ((a.shift hκ).fracPower_def hα) hdom hdom_c,
      LinearPMap.neg_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_apply]
    rfl
  have hg1 : a.semigroup.toStronglyContinuousSemigroup.generator
      ⟨u, by rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]⟩ =
      -a.operator u := by
    have h1 := LinearPMap.congr_fun a.semigroup_generator_eq
      (by rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain])
      ((LinearPMap.mem_restrictScalars_domain ℝ (-a.operator)).mpr u.2)
    rw [h1, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
    rfl
  have hg2 : (a.shift hκ).semigroup.toStronglyContinuousSemigroup.generator
      ⟨u, by rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]⟩ =
      -(a.operator u + (κ : ℂ) • (u : H)) := by
    have hu_sh : (u : H) ∈ (a.shift hκ).operator.domain := (a.operator_shift_domain hκ).symm ▸ u.2
    have h1 := LinearPMap.congr_fun (a.shift hκ).semigroup_generator_eq
      (by rwa [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain])
      ((LinearPMap.mem_restrictScalars_domain ℝ (-(a.shift hκ).operator)).mpr hu_sh)
    rw [h1, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, a.operator_shift_apply hκ]
  have hint_sub : Integrable (fun t : ℝ≥0 ↦ a.semigroup t (u : H) - (u : H)) ν :=
    a.semigroup.integrable_orbit_sub_of_isBernsteinLevyMeasure hν huS
  have hint_subκ : Integrable (fun t : ℝ≥0 ↦ (a.shift hκ).semigroup t (u : H) - (u : H)) ν := by
    have hfun : (fun t : ℝ≥0 ↦ (a.shift hκ).semigroup t (u : H) - (u : H)) =
        (fun t : ℝ≥0 ↦ (a.semigroup t (u : H) - (u : H)) -
          (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t (u : H)) := by
      funext t
      rw [a.semigroup_shift_apply hκ t, smul_apply, sub_smul, one_smul]
      abel
    rw [hfun]
    exact hint_sub.sub (hint_x (u : H))
  have hdiff_int : (∫ t : ℝ≥0, (a.semigroup t (u : H) - (u : H)) ∂ν) -
      (∫ t : ℝ≥0, ((a.shift hκ).semigroup t (u : H) - (u : H)) ∂ν) =
      ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t (u : H) ∂ν := by
    rw [← integral_sub hint_sub hint_subκ]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [a.semigroup_shift_apply hκ t, smul_apply, sub_smul, one_smul]
    abel
  have hD_apply : D (u : H) = (b₀ * κ) • (u : H) +
      ∫ t : ℝ≥0, (1 - Real.exp (-(κ * (t : ℝ)))) • a.semigroup t (u : H) ∂ν := by
    rw [LinearMap.mkContinuous_apply]; rfl
  have hκc : (κ : ℂ) • (u : H) = κ • (u : H) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) κ (u : H)).symm
  rw [hfp1, hfp2, hgen1, hgen2, hg1, hg2, ha0, zero_smul, neg_zero, zero_add, zero_add,
    hD_apply, ← hdiff_int, hκc, smul_neg, smul_neg, smul_add, mul_smul]
  abel

/-- Shifting the form by `κ ≥ 0` preserves the fractional-power domain:
`D((L + κ I)^α) = D(L^α)` for every `α ∈ (0, 1]`. -/
theorem fracPower_shift_domain_eq (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((a.shift hκ).fracPower hα).domain = (a.fracPower hα).domain := by
  obtain ⟨D, -, hD⟩ := a.exists_fracPower_shift_diff hα hκ
  ext u
  constructor
  · intro hu
    let seq : ℕ → H := fun n ↦ ((n + 1 : ℝ) : ℂ) • (a.shift hκ).resolvent (Nat.cast_add_one_pos n) u
    have hmemL : ∀ n, seq n ∈ a.operator.domain := fun n ↦ by
      rw [← a.operator_shift_domain hκ]
      exact (a.shift hκ).operator.domain.smul_mem _ ((a.shift hκ).resolvent_mem_operator_domain _ u)
    have hlim_u : Tendsto seq atTop (𝓝 u) := (a.shift hκ).tendsto_nat_smul_resolvent u
    have hlim_sh : Tendsto (fun n ↦ (a.shift hκ).fracPower hα
        ⟨seq n, (a.shift hκ).operator_domain_le_fracPower_domain hα
          ((a.operator_shift_domain hκ).symm ▸ hmemL n)⟩) atTop
        (𝓝 ((a.shift hκ).fracPower hα ⟨u, hu⟩)) := by
      have h1 := (a.shift hκ).tendsto_nat_smul_resolvent ((a.shift hκ).fracPower hα ⟨u, hu⟩)
      refine h1.congr fun n ↦ ?_
      have hcomm := (a.shift hκ).fracPower_resolvent_apply hα (Nat.cast_add_one_pos n) ⟨u, hu⟩
      rw [← hcomm]
      have hsmul := ((a.shift hκ).fracPower hα).map_smul ((n + 1 : ℝ) : ℂ)
        ⟨(a.shift hκ).resolvent (Nat.cast_add_one_pos n) u,
          (a.shift hκ).operator_domain_le_fracPower_domain hα
            ((a.shift hκ).resolvent_mem_operator_domain _ u)⟩
      exact hsmul.symm
    have hlim_L : Tendsto (fun n ↦ a.fracPower hα ⟨seq n, a.operator_domain_le_fracPower_domain hα
        (hmemL n)⟩) atTop (𝓝 ((a.shift hκ).fracPower hα ⟨u, hu⟩ - D u)) := by
      refine (hlim_sh.sub ((D.continuous.tendsto u).comp hlim_u)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hD ⟨seq n, hmemL n⟩, add_sub_cancel_right]
    have hcl := (a.isClosed_fracPower hα).mem_of_tendsto (hlim_u.prodMk_nhds hlim_L)
      (Eventually.of_forall fun n ↦ (LinearPMap.mem_graph_iff _).mpr
        ⟨⟨seq n, a.operator_domain_le_fracPower_domain hα (hmemL n)⟩, rfl, rfl⟩)
    rcases (LinearPMap.mem_graph_iff _).mp hcl with ⟨w, rfl, -⟩
    exact w.2
  · intro hu
    let seq : ℕ → H := fun n ↦ ((n + 1 : ℝ) : ℂ) • a.resolvent (Nat.cast_add_one_pos n) u
    have hmemL : ∀ n, seq n ∈ a.operator.domain := fun n ↦
      a.operator.domain.smul_mem _ (a.resolvent_mem_operator_domain _ u)
    have hlim_u : Tendsto seq atTop (𝓝 u) := a.tendsto_nat_smul_resolvent u
    have hlim_L : Tendsto (fun n ↦ a.fracPower hα ⟨seq n, a.operator_domain_le_fracPower_domain hα
        (hmemL n)⟩) atTop (𝓝 (a.fracPower hα ⟨u, hu⟩)) := by
      have h1 := a.tendsto_nat_smul_resolvent (a.fracPower hα ⟨u, hu⟩)
      refine h1.congr fun n ↦ ?_
      rw [← a.fracPower_resolvent_apply hα (Nat.cast_add_one_pos n) ⟨u, hu⟩]
      exact ((a.fracPower hα).map_smul ((n + 1 : ℝ) : ℂ)
        ⟨a.resolvent (Nat.cast_add_one_pos n) u,
          a.operator_domain_le_fracPower_domain hα (a.resolvent_mem_operator_domain _ u)⟩).symm
    have hlim_sh : Tendsto (fun n ↦ (a.shift hκ).fracPower hα
        ⟨seq n, (a.shift hκ).operator_domain_le_fracPower_domain hα
          ((a.operator_shift_domain hκ).symm ▸ hmemL n)⟩) atTop
        (𝓝 (a.fracPower hα ⟨u, hu⟩ + D u)) := by
      refine (hlim_L.add ((D.continuous.tendsto u).comp hlim_u)).congr fun n ↦
        (hD ⟨seq n, hmemL n⟩).symm
    have hcl := ((a.shift hκ).isClosed_fracPower hα).mem_of_tendsto (hlim_u.prodMk_nhds hlim_sh)
      (Eventually.of_forall fun n ↦ (LinearPMap.mem_graph_iff _).mpr
        ⟨⟨seq n, (a.shift hκ).operator_domain_le_fracPower_domain hα
          ((a.operator_shift_domain hκ).symm ▸ hmemL n)⟩, rfl, rfl⟩)
    rcases (LinearPMap.mem_graph_iff _).mp hcl with ⟨w, rfl, -⟩
    exact w.2

/-- Quantitative shift perturbation bound on the entire domain `D(L^α)`:
`‖(L + κ I)^α u - L^α u‖ ≤ κ^α ‖u‖` for every `α ∈ (0, 1]`, `κ ≥ 0`, and `u ∈ D(L^α)`. -/
theorem norm_fracPower_shift_sub_le (a : ClosedAccretiveForm H)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (u : (a.fracPower hα).domain) :
    ‖(a.shift hκ).fracPower hα ⟨u, by rw [a.fracPower_shift_domain_eq hα hκ]; exact u.2⟩ -
      a.fracPower hα u‖ ≤ κ ^ α * ‖(u : H)‖ := by
  obtain ⟨D, hDnorm, hD⟩ := a.exists_fracPower_shift_diff hα hκ
  let seq : ℕ → H := fun n ↦ ((n + 1 : ℝ) : ℂ) • a.resolvent (Nat.cast_add_one_pos n) (u : H)
  have hmemL : ∀ n, seq n ∈ a.operator.domain := fun n ↦
    a.operator.domain.smul_mem _ (a.resolvent_mem_operator_domain _ (u : H))
  have hlim_u : Tendsto seq atTop (𝓝 (u : H)) := a.tendsto_nat_smul_resolvent (u : H)
  have hlim_L : Tendsto (fun n ↦ a.fracPower hα ⟨seq n, a.operator_domain_le_fracPower_domain hα
      (hmemL n)⟩) atTop (𝓝 (a.fracPower hα u)) := by
    refine (a.tendsto_nat_smul_resolvent (a.fracPower hα u)).congr fun n ↦ ?_
    rw [← a.fracPower_resolvent_apply hα (Nat.cast_add_one_pos n) u]
    exact ((a.fracPower hα).map_smul ((n + 1 : ℝ) : ℂ)
      ⟨a.resolvent (Nat.cast_add_one_pos n) (u : H),
        a.operator_domain_le_fracPower_domain hα (a.resolvent_mem_operator_domain _ (u : H))⟩).symm
  have hlim_sh : Tendsto (fun n ↦ (a.shift hκ).fracPower hα
      ⟨seq n, (a.shift hκ).operator_domain_le_fracPower_domain hα
        ((a.operator_shift_domain hκ).symm ▸ hmemL n)⟩) atTop
      (𝓝 (a.fracPower hα u + D (u : H))) := by
    refine (hlim_L.add ((D.continuous.tendsto (u : H)).comp hlim_u)).congr fun n ↦
      (hD ⟨seq n, hmemL n⟩).symm
  have hcl := ((a.shift hκ).isClosed_fracPower hα).mem_of_tendsto (hlim_u.prodMk_nhds hlim_sh)
    (Eventually.of_forall fun n ↦ (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨seq n, (a.shift hκ).operator_domain_le_fracPower_domain hα
        ((a.operator_shift_domain hκ).symm ▸ hmemL n)⟩, rfl, rfl⟩)
  rcases (LinearPMap.mem_graph_iff _).mp hcl with ⟨w, hw1, hw2⟩
  have heq : (a.shift hκ).fracPower hα ⟨u, by rw [a.fracPower_shift_domain_eq hα hκ]; exact u.2⟩ =
      a.fracPower hα u + D (u : H) := by
    have : w = ⟨u, by rw [a.fracPower_shift_domain_eq hα hκ]; exact u.2⟩ := Subtype.ext hw1
    rw [← this, hw2]
  rw [heq, add_sub_cancel_left]
  exact (D.le_opNorm (u : H)).trans (mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _))

end ClosedAccretiveForm

/-! ### Non-vacuity witness on `ℂ` -/

section Witness

/-- Non-vacuity witness on `ℂ`: the fractional semigroup of `identityForm` satisfies the sharp
exponential decay bound `‖identityForm.fracSemigroup hα t‖ ≤ exp (-t)` for every `α ∈ (0, 1]`. -/
theorem norm_fracSemigroup_identityForm_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ≥0) :
    ‖identityForm.fracSemigroup hα t‖ ≤ Real.exp (-(t : ℝ)) := by
  have h := identityForm.norm_fracSemigroup_le_exp_of_isCoercive one_pos
    isCoercive_identityForm hα t
  simpa only [Real.one_rpow, one_mul] using h

/-- Non-vacuity witness on `ℂ`: `identityForm.fracPower hα` is `1`-coercive for every
`α ∈ (0, 1]`. -/
theorem re_inner_fracPower_identityForm_ge {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (u : (identityForm.fracPower hα).domain) :
    ‖(u : ℂ)‖ ^ 2 ≤ (⟪(u : ℂ), identityForm.fracPower hα u⟫_ℂ).re := by
  have h := identityForm.re_inner_fracPower_ge_of_isCoercive one_pos isCoercive_identityForm hα u
  simpa only [Real.one_rpow, one_mul] using h

end Witness

end PaperLib.SectorialForm
