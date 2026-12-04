/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.MinimalAction

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.Topology.VectorBundle.Smul

/-!
# Minimal Action Kernel, Tonelli's Theorem, and the Lax–Oleinik Semigroup

Develops `Dynamics.minimalAction`, Tonelli's existence theorem and uniform $L^1$ speed bound on
compact smooth Riemannian manifolds without boundary, min-plus convolution and uniform Lipschitz
regularity, and the backward and forward Lax–Oleinik semigroups `Dynamics.manifoldLaxOleinik` and
`Dynamics.forwardManifoldLaxOleinik` (semigroup law, monotonicity, constant equivariance,
non-expansiveness, equi-Lipschitz regularization, and joint continuity on `[0, ∞) × M`).

## Main declarations

- `Dynamics.minimalAction`: minimal action `h_t(x, y)` over action-admissible curves on `[0, t]`.
- `Dynamics.exists_minimizer_minimalAction`,
  `Dynamics.exists_integral_norm_curveVelocity_le_of_minimizer`: Tonelli existence & speed bound.
- `Dynamics.minimalAction_add`, `Dynamics.exists_minimalAction_add_eq`,
  `Dynamics.minimalAction_add_le`: min-plus convolution identity and attainment.
- `Dynamics.exists_lipschitzWith_minimalAction`, `Dynamics.continuousOn_minimalAction`: uniform
  Lipschitz regularity on `[t₀, T] × M × M` and joint continuity on `(0, ∞) × M × M`.
- `Dynamics.manifoldLaxOleinik`, `Dynamics.forwardManifoldLaxOleinik`: backward and forward
  Lax–Oleinik operators `T_t^- u` and `T_t^+ u`.
- `Dynamics.exists_minimizer_manifoldLaxOleinik`, `Dynamics.manifoldLaxOleinik_add`,
  `Dynamics.manifoldLaxOleinik_mono`, `Dynamics.manifoldLaxOleinik_add_const`,
  `Dynamics.abs_manifoldLaxOleinik_sub_le`, `Dynamics.exists_lipschitzWith_manifoldLaxOleinik`,
  `Dynamics.continuousOn_manifoldLaxOleinik`: attainment, semigroup, order/metric, and continuity.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

/-! ### Minimal action kernel -/

section MinimalActionDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- The **minimal action kernel** `h_t(x, y)` of a Lagrangian `L : TangentBundle I M → ℝ`: the
infimum of `curveAction I L γ 0 t` over all action-admissible curves `γ` on `[0, t]` joining `x`
to `y`. Guarded by `Dynamics.IsActionAdmissibleOn`. -/
def minimalAction (L : TangentBundle I M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  sInf {a : ℝ | ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧ γ t = y ∧
    a = curveAction I L γ 0 t}

/-- Definitional equality for `Dynamics.minimalAction`. -/
lemma minimalAction_def (L : TangentBundle I M → ℝ) :
    minimalAction I L = fun t x y ↦ sInf {a : ℝ | ∃ γ : ℝ → M,
      IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} :=
  rfl

/-- Pointwise evaluation of `Dynamics.minimalAction`. -/
@[simp, grind =]
lemma minimalAction_apply (L : TangentBundle I M → ℝ) (t : ℝ) (x y : M) :
    minimalAction I L t x y = sInf {a : ℝ | ∃ γ : ℝ → M,
      IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} :=
  rfl

variable {I}

/-- If `L` is globally bounded below by `B₀`, then for `0 ≤ t` the action set of admissible
curves on `[0, t]` from `x` to `y` is bounded below by `B₀ * t`. -/
theorem bddBelow_curveAction_set_of_lower_bound {L : TangentBundle I M → ℝ} {B₀ t : ℝ}
    (ht : 0 ≤ t) (hbound : ∀ z : TangentBundle I M, B₀ ≤ L z) (x y : M) :
    BddBelow {a : ℝ | ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧
      γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} := by
  refine ⟨B₀ * t, ?_⟩; rintro _ ⟨γ, hγ, _, _, rfl⟩; rw [curveAction_apply]
  have hm := intervalIntegral.integral_mono ht intervalIntegrable_const
    ((isActionAdmissibleOn_iff I).mp hγ).2 fun s ↦ hbound (curveVelocityLift I γ s)
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm

private lemma curveAction_le_mul_of_ae {L : TangentBundle I M → ℝ} {γ : ℝ → M} {t B : ℝ}
    (ht : 0 ≤ t) (hadm : IsActionAdmissibleOn I L γ 0 t)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), L (curveVelocityLift I γ s) ≤ B) :
    curveAction I L γ 0 t ≤ t * B := by
  rw [curveAction_apply, intervalIntegral.integral_of_le ht]
  have hm := setIntegral_mono_ae_restrict
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 ((isActionAdmissibleOn_iff I).mp hadm).2)
    (integrableOn_const (hs := (by simp [Real.volume_Ioc] : volume (Ioc (0 : ℝ) t) ≠ ⊤))) hae
  rwa [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ht] at hm

end MinimalActionDefs

section CompactBundleHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M]

private lemma isCompact_tangentBundle_norm_le (r : ℝ) :
    IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ r} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  convert (isCompact_univ (X := M)).norm_le_bundle (F := E)
    (E := fun x : M ↦ TangentSpace I x) r using 1
  ext; simp

private lemma exists_max_abs_tangentBundle_norm_le [Nonempty M]
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : TangentBundle I M, ‖z.2‖ ≤ r → |L z| ≤ B := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨z₀, _, hz₀⟩ :=
    (isCompact_tangentBundle_norm_le (I := I) (M := M) r).exists_isMaxOn
      ⟨TotalSpace.mk' E x₀ 0, by simp [hr]⟩ hL_cont.abs.continuousOn
  exact ⟨|L z₀|, abs_nonneg _, fun z hz ↦ hz₀ hz⟩

/-- For a continuous fiberwise superlinear Lagrangian on a compact Riemannian manifold, the action
set defining `Dynamics.minimalAction` is bounded below for all `0 ≤ t`. -/
theorem bddBelow_curveAction_set {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 ≤ t)
    (x y : M) :
    BddBelow {a : ℝ | ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧
      γ 0 = x ∧ γ t = y ∧ a = curveAction I L γ 0 t} := by
  obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
  exact bddBelow_curveAction_set_of_lower_bound ht hB₀ x y

/-- Every admissible curve on `[0, t]` (`0 ≤ t`) joining `x` to `y` has action at least
`minimalAction I L t x y`. -/
theorem minimalAction_le_curveAction {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 ≤ t)
    {x y : M} {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ 0 t) (h0 : γ 0 = x)
    (ht_eq : γ t = y) :
    minimalAction I L t x y ≤ curveAction I L γ 0 t := by
  rw [minimalAction_apply]
  exact csInf_le (bddBelow_curveAction_set hL_cont hL_sup ht x y) ⟨γ, hγ, h0, ht_eq, rfl⟩

end CompactBundleHelpers

section CompactRiemannian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- Constant-curve upper bound on the self-action: for `0 ≤ t`,
`minimalAction I L t x x ≤ t * L (TotalSpace.mk' E x 0)`. -/
theorem minimalAction_self_le {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 ≤ t)
    (x : M) :
    minimalAction I L t x x ≤ t * L (TotalSpace.mk' E x 0) := by
  let γ : ℝ → M := fun _ ↦ x
  have hadm := isActionAdmissibleOn_of_lipschitzOnWith (I := I) hL_cont ht
    ((LipschitzWith.const x).lipschitzOnWith (s := Icc 0 t))
  have hact : curveAction I L γ 0 t = t * L (TotalSpace.mk' E x 0) := by
    rw [curveAction_apply]; simp_rw [curveVelocityLift_apply, γ, curveVelocity_const]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  exact (minimalAction_le_curveAction hL_cont hL_sup ht hadm rfl rfl).trans_eq hact

include I in
private lemma exists_geodesic_lipschitzOnWith {t : ℝ} (ht : 0 < t) (x y : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ t = y ∧
      LipschitzOnWith (dist x y / t).toNNReal γ (Icc 0 t) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun z : M ↦ TangentSpace I z)
  obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (expDomain_eq_univ_of_compactSpace (I := I) x) y
  have hmin : ‖v‖ ≤ dist x (riemannianExp I M x v) := by rw [hvq, hv]
  let γ : ℝ → M := fun s ↦ riemannianExp I M x ((s / t) • v)
  refine ⟨γ, by simp [γ], by simp [γ, div_self ht.ne', hvq], ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
  have hs₁' : s₁ / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs₁.1 ht.le, (div_le_one ht).2 hs₁.2⟩
  have hs₂' : s₂ / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs₂.1 ht.le, (div_le_one ht).2 hs₂.2⟩
  rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg ht.le),
    dist_riemannianExp_smul_riemannianExp_smul hmin hs₁' hs₂', hv]
  exact le_of_eq (by rw [← sub_div, abs_div, abs_of_pos ht, Real.dist_eq]; ring)

/-- On a compact smooth Riemannian manifold without boundary, the action set defining
`Dynamics.minimalAction` is nonempty for every `0 < t` and `x y : M`. -/
theorem nonempty_curveAction_set {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    {a : ℝ | ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧ γ t = y ∧
      a = curveAction I L γ 0 t}.Nonempty := by
  obtain ⟨γ, h0, ht_eq, hLip⟩ := exists_geodesic_lipschitzOnWith (I := I) ht x y
  exact ⟨curveAction I L γ 0 t, γ, isActionAdmissibleOn_of_lipschitzOnWith hL_cont ht.le hLip,
    h0, ht_eq, rfl⟩

/-- Geodesic upper bound on the minimal action: if `L z ≤ M_L` whenever
`‖z.2‖ ≤ dist x y / t`, then `minimalAction I L t x y ≤ t * M_L` for `0 < t`. -/
theorem minimalAction_le_geodesic_bound {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t M_L : ℝ}
    (ht : 0 < t) {x y : M}
    (hbound : ∀ z : TangentBundle I M, ‖z.2‖ ≤ dist x y / t → L z ≤ M_L) :
    minimalAction I L t x y ≤ t * M_L := by
  obtain ⟨γ, h0, ht_eq, hLip⟩ := exists_geodesic_lipschitzOnWith (I := I) ht x y
  have hadm := isActionAdmissibleOn_of_lipschitzOnWith hL_cont ht.le hLip
  have hae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), L (curveVelocityLift I γ s) ≤ M_L := by
    filter_upwards [hLip.ae_norm_curveVelocity_le (I := I)] with s hs
    rw [curveVelocityLift_apply]
    exact hbound (TotalSpace.mk' E (γ s) (curveVelocity I γ s))
      (by simpa [Real.coe_toNNReal _ (div_nonneg dist_nonneg ht.le)] using hs)
  exact (minimalAction_le_curveAction hL_cont hL_sup ht.le hadm h0 ht_eq).trans
    (curveAction_le_mul_of_ae ht.le hadm hae)

private lemma mul_le_minimalAction_of_lower_bound {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) {B₀ t : ℝ} (ht : 0 < t) (hbound : ∀ z, B₀ ≤ L z) (x y : M) :
    B₀ * t ≤ minimalAction I L t x y := by
  rw [minimalAction_apply]; refine le_csInf (nonempty_curveAction_set hL_cont ht x y) ?_
  rintro _ ⟨γ, hγ, _, _, rfl⟩
  have hm := intervalIntegral.integral_mono ht.le intervalIntegrable_const
    ((isActionAdmissibleOn_iff I).mp hγ).2 fun s ↦ hbound (curveVelocityLift I γ s)
  simpa [intervalIntegral.integral_const, smul_eq_mul, ← curveAction_apply, mul_comm] using hm

private lemma exists_uniform_upper_bound_minimalAction [Nonempty M]
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M_top : ℝ, 0 ≤ M_top ∧ ∀ ⦃t : ℝ⦄, t₀ ≤ t → ∀ x y : M,
      minimalAction I L t x y ≤ t * M_top := by
  set D := Metric.diam (univ : Set M); have hD : 0 ≤ D := Metric.diam_nonneg
  obtain ⟨B, hB0, hB⟩ := exists_max_abs_tangentBundle_norm_le (I := I) (M := M) hL_cont
    (div_nonneg hD ht₀.le)
  refine ⟨B, hB0, fun t ht x y ↦ minimalAction_le_geodesic_bound hL_cont hL_sup (ht₀.trans_le ht)
    fun z hz ↦ (le_abs_self (L z)).trans (hB z <| hz.trans <| div_le_div₀ hD
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)) ht₀ ht)⟩

/-! ### Tonelli's existence theorem and uniform $L^1$ speed bound -/

/-- **Tonelli's existence theorem**: for a continuous, fiberwise convex, fiberwise superlinear
Lagrangian `L` on a compact smooth Riemannian manifold without boundary, and for any `0 < t` and
`x y : M`, there exists an action-admissible curve `γ` on `[0, t]` with `γ 0 = x`, `γ t = y`,
and `curveAction I L γ 0 t = minimalAction I L t x y`. -/
theorem exists_minimizer_minimalAction {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t) (x y : M) :
    ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧ γ t = y ∧
      curveAction I L γ 0 t = minimalAction I L t x y := by
  have hex : ∀ n : ℕ, ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧
      γ t = y ∧ curveAction I L γ 0 t < minimalAction I L t x y + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨γ, hγ, h0, ht_eq, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
      (nonempty_curveAction_set hL_cont ht x y)
      (lt_add_of_pos_right (minimalAction I L t x y) (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨γ, hγ, h0, ht_eq, ha⟩
  choose γ_n h_adm h_0 h_t h_lt using hex
  have h_le1 : ∀ n : ℕ, curveAction I L (γ_n n) 0 t ≤ minimalAction I L t x y + 1 := fun n ↦ by
    linarith [h_lt n, div_le_self zero_le_one
      (by exact_mod_cast Nat.le_add_left 1 n : (1 : ℝ) ≤ (n : ℝ) + 1)]
  obtain ⟨φ, hφ, γ, -, hunif⟩ :=
    exists_tendstoUniformlyOn_of_curveAction_le hL_cont hL_sup ht.le h_adm h_le1
  have hγ_0 : γ 0 = x := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.2 ht.le))
    (tendsto_const_nhds.congr fun k ↦ (h_0 (φ k)).symm)
  have hγ_t : γ t = y := tendsto_nhds_unique (hunif.tendsto_at (right_mem_Icc.2 ht.le))
    (tendsto_const_nhds.congr fun k ↦ (h_t (φ k)).symm)
  have h_bound_m : ∀ m : ℕ, IsActionAdmissibleOn I L γ 0 t ∧
      curveAction I L γ 0 t ≤ minimalAction I L t x y + 1 / ((m : ℝ) + 1) := fun m ↦ by
    refine isActionAdmissibleOn_and_curveAction_le_of_tendstoUniformlyOn hL_conv hL_cont hL_sup
      ht.le (fun k ↦ h_adm (φ (k + m))) (fun k ↦ ?_)
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif ε hε)
        exact eventually_atTop.2
          ⟨N, fun k hk r hr ↦ hN (k + m) (hk.trans (Nat.le_add_right k m)) r hr⟩)
    have hkm : m ≤ φ (k + m) := (Nat.le_add_left m k).trans (hφ.id_le (k + m))
    have hdiv : 1 / ((φ (k + m) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkm 1)
    exact (h_lt (φ (k + m))).le.trans (by gcongr)
  refine ⟨γ, (h_bound_m 0).1, hγ_0, hγ_t, le_antisymm ?_
    (minimalAction_le_curveAction hL_cont hL_sup ht.le (h_bound_m 0).1 hγ_0 hγ_t)⟩
  have hlim := (tendsto_const_nhds (x := minimalAction I L t x y)).add
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦ (h_bound_m m).2)

/-- **Uniform $L^1$ speed bound** for minimizers on `[t₀, T]` (`0 < t₀ ≤ T`): there exists
`C₁ > 0` such that every admissible curve `γ` on `[0, t]` (`t ∈ [t₀, T]`) minimizing the
action from `x` to `y` satisfies `∫ s in (0 : ℝ)..t, ‖curveVelocity I γ s‖ ≤ C₁`. -/
theorem exists_integral_norm_curveVelocity_le_of_minimizer {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ C₁ > 0, ∀ t ∈ Icc t₀ T, ∀ x y : M, ∀ γ : ℝ → M,
      IsActionAdmissibleOn I L γ 0 t → γ 0 = x → γ t = y →
      curveAction I L γ 0 t = minimalAction I L t x y →
      ∫ s in (0 : ℝ)..t, ‖curveVelocity I γ s‖ ≤ C₁ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, fun _ _ x ↦ (hM.false x).elim⟩
  · have hT : 0 < T := ht₀.trans_le ht₀T
    obtain ⟨M_top, hM_top0, hM_top⟩ := exists_uniform_upper_bound_minimalAction hL_cont hL_sup ht₀
    obtain ⟨B₁, hB₁⟩ := hL_sup.exists_bound hL_cont 1
    refine ⟨T * M_top + T * max 0 B₁ + 1, by positivity, fun t ht x y γ hγ _ _ hmin ↦ ?_⟩
    have ht_pos : 0 < t := ht₀.trans_le ht.1
    have hsub := sub_le_curveAction_integral_norm_of_bound hB₁ ht_pos.le hγ
    rw [one_mul, sub_zero, hmin] at hsub
    have hact_le := (hM_top ht.1 x y).trans (mul_le_mul_of_nonneg_right ht.2 hM_top0)
    have h1 : B₁ * t ≤ t * max 0 B₁ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht_pos.le
    linarith [mul_le_mul_of_nonneg_right ht.2 (le_max_left 0 B₁)]

/-! ### Min-plus convolution and uniform Lipschitz regularity -/

/-- **Triangle inequality** for the minimal action kernel:
`minimalAction I L (t + s) x y ≤ minimalAction I L t x z + minimalAction I L s z y`
for all `0 < t`, `0 < s`, and `x y z : M`. -/
theorem minimalAction_add_le {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (x y z : M) :
    minimalAction I L (t + s) x y ≤ minimalAction I L t x z + minimalAction I L s z y := by
  let S₁ := {a : ℝ | ∃ γ : ℝ → M,
    IsActionAdmissibleOn I L γ 0 t ∧ γ 0 = x ∧ γ t = z ∧ a = curveAction I L γ 0 t}
  let S₂ := {a : ℝ | ∃ γ : ℝ → M,
    IsActionAdmissibleOn I L γ 0 s ∧ γ 0 = z ∧ γ s = y ∧ a = curveAction I L γ 0 s}
  have hle : ∀ a₁ ∈ S₁, ∀ a₂ ∈ S₂, minimalAction I L (t + s) x y ≤ a₁ + a₂ := by
    rintro _ ⟨γ₁, hγ₁, h10, h1t, rfl⟩ _ ⟨γ₂, hγ₂, h20, h2s, rfl⟩
    let γ₂' : ℝ → M := fun r ↦ γ₂ (r + (-t))
    have hγ₂' : IsActionAdmissibleOn I L γ₂' t (t + s) := isActionAdmissibleOn_comp_add_right
      (by simpa [add_neg_cancel, add_neg_cancel_comm] using hγ₂)
    have hjoin : γ₁ t = γ₂' t := by simp [γ₂', h1t, h20]
    have hadm := isActionAdmissibleOn_piecewise ht.le (le_add_of_nonneg_right hs.le) hγ₁ hγ₂' hjoin
    refine (minimalAction_le_curveAction hL_cont hL_sup (add_pos ht hs).le hadm
      (by simp [ht.le, h10])
      (by simp [γ₂', not_le.2 (lt_add_of_pos_right t hs), h2s])).trans_eq ?_
    rw [curveAction_piecewise ht.le (le_add_of_nonneg_right hs.le) hγ₁ hγ₂' hjoin]
    simpa [γ₂', add_neg_cancel, add_neg_cancel_comm] using
      congrArg (curveAction I L γ₁ 0 t + ·) (curveAction_comp_add_right L γ₂ t (t + s) (-t))
  have h1 : ∀ a₁ ∈ S₁, minimalAction I L (t + s) x y - a₁ ≤ minimalAction I L s z y :=
    fun a₁ ha₁ ↦ le_csInf (nonempty_curveAction_set hL_cont hs z y) fun a₂ ha₂ ↦
      sub_le_iff_le_add'.2 (hle a₁ ha₁ a₂ ha₂)
  have h2 : minimalAction I L (t + s) x y - minimalAction I L s z y ≤ minimalAction I L t x z :=
    le_csInf (nonempty_curveAction_set hL_cont ht x z) fun a₁ ha₁ ↦
      sub_le_iff_le_add.2 (by linarith [h1 a₁ ha₁])
  linarith

/-- **Attainment in min-plus convolution**: for `0 < t`, `0 < s`, and `x y : M`, there exists
`z : M` attaining
`minimalAction I L (t + s) x y = minimalAction I L t x z + minimalAction I L s z y`. -/
theorem exists_minimalAction_add_eq {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : M) :
    ∃ z : M,
      minimalAction I L (t + s) x y = minimalAction I L t x z + minimalAction I L s z y := by
  obtain ⟨γ, hγ, h0, hts, hmin⟩ :=
    exists_minimizer_minimalAction hL_conv hL_cont hL_sup (add_pos ht hs) x y
  let z := γ t
  have hsub₁ : uIcc 0 t ⊆ uIcc 0 (t + s) := by
    rw [uIcc_of_le ht.le, uIcc_of_le (add_pos ht hs).le]; exact Icc_subset_Icc_right (by linarith)
  have hsub₂ : uIcc t (t + s) ⊆ uIcc 0 (t + s) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (add_pos ht hs).le]; exact Icc_subset_Icc_left ht.le
  have hγ₁ : IsActionAdmissibleOn I L γ 0 t := isActionAdmissibleOn_mono hγ hsub₁
  let γ₂ : ℝ → M := fun r ↦ γ (r + t)
  have hγ₂ : IsActionAdmissibleOn I L γ₂ 0 s := isActionAdmissibleOn_comp_add_right
    (by rw [zero_add, add_comm s t]; exact isActionAdmissibleOn_mono hγ hsub₂)
  have hact₁ := minimalAction_le_curveAction (y := z) hL_cont hL_sup ht.le hγ₁ h0 (by simp [z])
  have hact₂ := minimalAction_le_curveAction (x := z) hL_cont hL_sup hs.le hγ₂
    (by dsimp [γ₂, z]; rw [zero_add]) (by simpa [γ₂, add_comm] using hts)
  have hsplit : curveAction I L γ 0 (t + s) = curveAction I L γ 0 t + curveAction I L γ₂ 0 s := by
    dsimp only [γ₂]; rw [curveAction_comp_add_right L γ 0 s t, zero_add, add_comm s t]
    exact (intervalIntegral.integral_add_adjacent_intervals ((isActionAdmissibleOn_iff I).mp hγ₁).2
      ((isActionAdmissibleOn_iff I).mp (isActionAdmissibleOn_mono hγ hsub₂)).2).symm
  refine ⟨z, le_antisymm (minimalAction_add_le hL_cont hL_sup ht hs x y z) ?_⟩; linarith [hmin]

/-- **Min-plus convolution identity**: for `0 < t`, `0 < s`, and `x y : M`,
`minimalAction I L (t + s) x y =
sInf ((fun z ↦ minimalAction I L t x z + minimalAction I L s z y) '' univ)`. -/
theorem minimalAction_add {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y : M) :
    minimalAction I L (t + s) x y =
      sInf ((fun z ↦ minimalAction I L t x z + minimalAction I L s z y) '' univ) := by
  obtain ⟨z₀, hz₀⟩ := exists_minimalAction_add_eq hL_conv hL_cont hL_sup ht hs x y
  refine le_antisymm (le_csInf ⟨_, mem_image_of_mem _ (mem_univ x)⟩ ?_) ?_
  · rintro _ ⟨z, -, rfl⟩; exact minimalAction_add_le hL_cont hL_sup ht hs x y z
  · rw [hz₀]; refine csInf_le ⟨minimalAction I L (t + s) x y, ?_⟩
      (mem_image_of_mem _ (mem_univ z₀))
    rintro _ ⟨z, -, rfl⟩; exact minimalAction_add_le hL_cont hL_sup ht hs x y z

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma fiber_lipschitz_of_isFiberConvex [Nonempty M]
    {L : TangentBundle I M → ℝ} (hL_conv : IsFiberConvexLagrangian I L)
    (hL_cont : Continuous L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K_L : ℝ, 0 ≤ K_L ∧ ∀ (x : M) (v₁ v₂ : TangentSpace I x),
      ‖v₁‖ ≤ R → ‖v₂‖ ≤ R →
      |L (TotalSpace.mk' E x v₂) - L (TotalSpace.mk' E x v₁)| ≤ K_L * ‖v₂ - v₁‖ := by
  obtain ⟨B, _, hB⟩ := exists_max_abs_tangentBundle_norm_le (I := I) (M := M) hL_cont
    (r := R + 1) (by linarith)
  refine ⟨2 * B, by positivity, fun x v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  have hside : ∀ (u₁ u₂ : TangentSpace I x), ‖u₁‖ ≤ R → ‖u₂‖ ≤ R →
      L (TotalSpace.mk' E x u₂) - L (TotalSpace.mk' E x u₁) ≤ 2 * B * ‖u₂ - u₁‖ := by
    intro u₁ u₂ hu₁ hu₂; by_cases heq : u₂ = u₁; · simp [heq]
    set d := ‖u₂ - u₁‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let u₃ : TangentSpace I x := u₂ + d⁻¹ • (u₂ - u₁)
    have hu₃ : ‖u₃‖ ≤ R + 1 := (norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd.le), inv_mul_cancel₀ hd.ne']; linarith)
    let θ : ℝ := d / (1 + d); have hθ0 : 0 ≤ θ := div_nonneg hd.le (by positivity)
    have h1θ0 : 0 ≤ 1 - θ := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by positivity))
    have hcomb : (1 - θ) • u₁ + θ • u₃ = u₂ := by
      have h1θ : 1 - θ = 1 / (1 + d) := by dsimp [θ]; field_simp; ring
      have hc1 : θ * d⁻¹ = 1 / (1 + d) := by dsimp [θ]; field_simp
      simp only [u₃, h1θ, smul_add, smul_smul, hc1]
      rw [← add_assoc, add_comm ((1 / (1 + d)) • u₁) _, add_assoc, ← smul_add, add_sub_cancel,
        ← add_smul, show θ + 1 / (1 + d) = 1 from (by dsimp [θ]; field_simp; ring), one_smul]
    have hconv := (hL_conv x).2 (mem_univ u₁) (mem_univ u₃) h1θ0 hθ0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have hL₁ := (abs_le.1 (hB (TotalSpace.mk' E x u₁) (by simpa using hu₁.trans (by linarith)))).1
    have hL₃ := (abs_le.1 (hB (TotalSpace.mk' E x u₃) (by simpa using hu₃))).2
    calc L (TotalSpace.mk' E x u₂) - L (TotalSpace.mk' E x u₁)
        ≤ θ * (2 * B) := (by linarith : _ ≤ θ * (L (TotalSpace.mk' E x u₃) -
            L (TotalSpace.mk' E x u₁))).trans (mul_le_mul_of_nonneg_left (by linarith) hθ0)
      _ ≤ 2 * B * ‖u₂ - u₁‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (div_le_self hd.le (by linarith)) (by positivity)
  have h_other := hside v₂ v₁ hv₂ hv₁; rw [norm_sub_rev] at h_other
  exact abs_le.2 ⟨by linarith, hside v₁ v₂ hv₁ hv₂⟩

private lemma indicator_reparam_bilip {t : ℝ} (ht : 0 < t) {E_set : Set ℝ}
    (hE_meas : MeasurableSet E_set) (hE_sub : E_set ⊆ Ioc 0 t) {μE c : ℝ}
    (hμE_eq : μE = (volume E_set).toReal) (hc : |c| ≤ 1 / 2) :
    let β : ℝ → ℝ := fun r ↦ 1 - c * E_set.indicator (fun _ ↦ (1 : ℝ)) r
    let θ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, β r
    ∃ φ : ℝ → ℝ, θ 0 = 0 ∧ θ t = t - c * μE ∧ StrictMono θ ∧
      LipschitzWith (3 / 2 : ℝ≥0) θ ∧ (∀ s, φ (θ s) = s) ∧ (∀ u, θ (φ u) = u) ∧
      Monotone φ ∧ LipschitzWith 2 φ ∧ (∀ r, 1 / 2 ≤ β r ∧ β r ≤ 3 / 2) ∧
      (∀ᵐ r ∂volume, HasDerivAt θ (β r) r) := by
  intro β θ
  have hβ_bounds : ∀ r, 1 / 2 ≤ β r ∧ β r ≤ 3 / 2 := fun r ↦ by
    by_cases hr : r ∈ E_set
    · simp only [β, indicator_of_mem hr, mul_one]
      exact ⟨by linarith [(abs_le.1 hc).2], by linarith [(abs_le.1 hc).1]⟩
    · simp only [β, indicator_of_notMem hr, mul_zero, sub_zero]; constructor <;> norm_num
  have hE_fin : volume E_set < ⊤ := (measure_mono hE_sub).trans_lt (by simp [Real.volume_Ioc])
  have h_ind_int : Integrable (fun r ↦ c * E_set.indicator (fun _ ↦ (1 : ℝ)) r) volume :=
    ((integrable_indicator_iff hE_meas).2 (integrableOn_const (hs := hE_fin.ne))).const_mul c
  have hβ_ii (a b : ℝ) : IntervalIntegrable β volume a b :=
    intervalIntegrable_const.sub h_ind_int.intervalIntegrable
  have hθ0 : θ 0 = 0 := intervalIntegral.integral_same
  have hθt : θ t = t - c * μE := by
    have h_ind : ∫ r in (0 : ℝ)..t, E_set.indicator (fun _ ↦ (1 : ℝ)) r = μE := by
      rw [intervalIntegral.integral_of_le ht.le, setIntegral_indicator hE_meas,
        inter_eq_right.2 hE_sub, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        hμE_eq]
    dsimp [θ, β]
    rw [intervalIntegral.integral_sub intervalIntegrable_const h_ind_int.intervalIntegrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, h_ind]
  have hθ_diff : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ →
      (1 / 2 : ℝ) * (s₂ - s₁) ≤ θ s₂ - θ s₁ ∧
        θ s₂ - θ s₁ ≤ (3 / 2 : ℝ) * (s₂ - s₁) := fun {s₁ s₂} hs ↦ by
    dsimp only [θ]
    have hsplit :=
      intervalIntegral.integral_add_adjacent_intervals (hβ_ii 0 s₁) (hβ_ii s₁ s₂)
    have hi_lo := intervalIntegral.integral_mono hs intervalIntegrable_const (hβ_ii _ _)
      fun r ↦ (hβ_bounds r).1
    have hi_hi := intervalIntegral.integral_mono hs (hβ_ii _ _) intervalIntegrable_const
      fun r ↦ (hβ_bounds r).2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi_lo hi_hi
    exact ⟨by linarith, by linarith⟩
  have hθ_strict : StrictMono θ := fun s₁ s₂ hlt ↦
    by linarith [(hθ_diff hlt.le).1, sub_pos.2 hlt]
  have hθ_lip : LipschitzWith (3 / 2 : ℝ≥0) θ :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
      · simpa only [dist_comm] using this s₂ s₁ (not_le.1 hle).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hθ_strict.monotone hle)),
        Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      exact (hθ_diff hle).2
  have hθ_anti : AntilipschitzWith 2 θ := AntilipschitzWith.of_le_mul_dist fun s₁ s₂ ↦ by
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · simpa only [dist_comm] using this s₂ s₁ (not_le.1 hle).le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle),
      Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hθ_strict.monotone hle))]
    norm_num; linarith [(hθ_diff hle).1]
  have hθ_surj : Function.Surjective θ := by
    have hbot : Tendsto θ atBot atBot :=
      tendsto_atBot.2 fun b ↦ eventually_atBot.2 ⟨min 0 (2 * b), fun s hs ↦ by
        have := (hθ_diff (hs.trans (min_le_left _ _))).1; rw [hθ0] at this
        linarith [hs.trans (min_le_right _ _)]⟩
    have htop : Tendsto θ atTop atTop :=
      tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨max 0 (2 * b), fun s hs ↦ by
        have := (hθ_diff ((le_max_left _ _).trans hs)).1; rw [hθ0] at this
        linarith [(le_max_right _ _).trans hs]⟩
    exact hθ_lip.continuous.surjective htop hbot
  let e := Equiv.ofBijective θ ⟨hθ_strict.injective, hθ_surj⟩
  have hθφ : ∀ u, θ (e.symm u) = u := e.right_inv
  refine ⟨e.symm, hθ0, hθt, hθ_strict, hθ_lip, e.left_inv, hθφ,
    fun u₁ u₂ hu ↦ by_contra fun hlt ↦ (hθ_strict (not_le.1 hlt)).not_ge
      (by rw [hθφ, hθφ]; exact hu),
    LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      have h := hθ_anti.le_mul_dist (e.symm u₁) (e.symm u₂); rwa [hθφ, hθφ] at h,
    hβ_bounds, ?_⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    ((locallyIntegrable_const (1 : ℝ)).sub h_ind_int.locallyIntegrable)] with r hr
  exact hr 0

private lemma exists_reparam_action_le [Nonempty M]
    {L : TangentBundle I M → ℝ} (hL_conv : IsFiberConvexLagrangian I L)
    (hL_cont : Continuous L) {t₀ C₁ : ℝ} (ht₀ : 0 < t₀) (hC₁ : 0 < C₁) :
    ∃ C_res : ℝ, 0 ≤ C_res ∧ ∀ ⦃t : ℝ⦄, t₀ ≤ t → ∀ {γ : ℝ → M},
      IsActionAdmissibleOn I L γ 0 t →
      (∫ s in (0 : ℝ)..t, ‖curveVelocity I γ s‖ ≤ C₁) →
      ∀ {δ : ℝ}, |δ| ≤ t₀ / 4 →
      ∃ γ' : ℝ → M, IsActionAdmissibleOn I L γ' 0 (t - δ) ∧
        γ' 0 = γ 0 ∧ γ' (t - δ) = γ t ∧
        curveAction I L γ' 0 (t - δ) ≤ curveAction I L γ 0 t + C_res * |δ| := by
  let M₀ : ℝ := 2 * C₁ / t₀; have hM₀ : 0 < M₀ := by positivity
  obtain ⟨K_L, hKL0, hKL⟩ :=
    fiber_lipschitz_of_isFiberConvex hL_conv hL_cont (R := 2 * M₀) (by positivity)
  obtain ⟨B_L, hBL0, hBL⟩ :=
    exists_max_abs_tangentBundle_norm_le (I := I) (M := M) hL_cont (r := M₀) hM₀.le
  refine ⟨K_L * M₀ + B_L, by positivity, fun t ht γ hγ hvel δ hδ ↦ ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hint_vel : IntegrableOn (fun s ↦ ‖curveVelocity I γ s‖) (Ioc 0 t) volume :=
    (((isActionAdmissibleOn_iff I).mp hγ).1.intervalIntegrable_norm_curveVelocity (I := I)).1
  let v_rep : ℝ → ℝ := hint_vel.aestronglyMeasurable.mk (fun s ↦ ‖curveVelocity I γ s‖)
  have hv_meas : Measurable v_rep := hint_vel.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv_ae : (fun s ↦ ‖curveVelocity I γ s‖) =ᵐ[volume.restrict (Ioc 0 t)] v_rep :=
    hint_vel.aestronglyMeasurable.ae_eq_mk
  let E_set : Set ℝ := Ioc 0 t ∩ {s | v_rep s ≤ M₀}
  have hE_meas : MeasurableSet E_set := measurableSet_Ioc.inter (hv_meas measurableSet_Iic)
  have hE_sub : E_set ⊆ Ioc 0 t := inter_subset_left
  have h_fin_sdiff : volume (Ioc 0 t \ E_set) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt (by simp [Real.volume_Ioc])
  have h_diff_vol : (volume (Ioc 0 t \ E_set)).toReal ≤ t₀ / 2 := by
    have h_markov : M₀ * (volume (Ioc 0 t \ E_set)).toReal ≤ C₁ := by
      have hae :
          ∀ᵐ s ∂(volume.restrict (Ioc 0 t \ E_set)), M₀ ≤ ‖curveVelocity I γ s‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hv_ae,
          ae_restrict_mem (measurableSet_Ioc.diff hE_meas)] with s hs1 hs2
        have hgt : M₀ < v_rep s := by by_contra hle; exact hs2.2 ⟨hs2.1, not_lt.1 hle⟩
        linarith
      calc M₀ * (volume (Ioc 0 t \ E_set)).toReal = ∫ _ in Ioc 0 t \ E_set, M₀ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ s in Ioc 0 t \ E_set, ‖curveVelocity I γ s‖ :=
            setIntegral_mono_ae_restrict (integrableOn_const (hs := h_fin_sdiff.ne))
              (hint_vel.mono_set sdiff_subset) hae
        _ ≤ ∫ s in Ioc 0 t, ‖curveVelocity I γ s‖ := setIntegral_mono_set hint_vel
            (Eventually.of_forall fun _ ↦ norm_nonneg _) sdiff_subset.eventuallySubset
        _ ≤ C₁ := by rwa [← intervalIntegral.integral_of_le ht_pos.le]
    have h1 := (le_div_iff₀' hM₀).2 h_markov
    have h2 : C₁ / M₀ = t₀ / 2 := by dsimp [M₀]; field_simp [ht₀.ne', hC₁.ne']
    linarith
  let μE : ℝ := (volume E_set).toReal
  have hμE_ge : t₀ / 2 ≤ μE := by
    have hsum : volume E_set + volume (Ioc 0 t \ E_set) = volume (Ioc 0 t) := by
      have h := measure_inter_add_sdiff (Ioc 0 t) hE_meas (μ := volume)
      rwa [inter_eq_right.2 hE_sub] at h
    have hreal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_mono hE_sub |>.trans_lt (by simp [Real.volume_Ioc])).ne
      h_fin_sdiff.ne, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht_pos.le] at hreal
    change μE + (volume (Ioc 0 t \ E_set)).toReal = t at hreal; linarith
  have hμE_pos : 0 < μE := by linarith
  let c : ℝ := δ / μE
  have hc_abs : |c| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hμE_pos, div_le_iff₀ hμE_pos]; linarith
  let β : ℝ → ℝ := fun r ↦ 1 - c * E_set.indicator (fun _ ↦ (1 : ℝ)) r
  let θ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, β r
  obtain ⟨φ, hθ0, hθt_raw, hθ_strict, hθ_lip, hφθ, hθφ,
      hφ_mono, hφ_lip, hβ_bounds, hae_θ⟩ :=
    indicator_reparam_bilip ht_pos hE_meas hE_sub rfl hc_abs
  change θ 0 = 0 at hθ0; change θ t = t - c * μE at hθt_raw
  change StrictMono θ at hθ_strict; change LipschitzWith (3 / 2 : ℝ≥0) θ at hθ_lip
  change ∀ s, φ (θ s) = s at hφθ; change ∀ u, θ (φ u) = u at hθφ
  have hθt : θ t = t - δ := by rw [hθt_raw]; dsimp [c]; rw [div_mul_cancel₀ _ hμE_pos.ne']
  have hφ0 : φ 0 = 0 := by simpa [hθ0] using hφθ 0
  have hφt : φ (t - δ) = t := by simpa [hθt] using hφθ t
  have htd : 0 ≤ t - δ := by linarith [(abs_le.1 hδ).2]
  let γ' : ℝ → M := γ ∘ φ
  have hγ'_ac : AbsolutelyContinuousOnInterval γ' 0 (t - δ) := by
    refine ((isActionAdmissibleOn_iff I).mp hγ).1.comp_monotoneOn
      hφ_lip.lipschitzOnWith.absolutelyContinuousOnInterval (hφ_mono.monotoneOn _) fun u hu ↦ ?_
    rw [uIcc_of_le htd] at hu; rw [uIcc_of_le ht_pos.le, ← hφ0, ← hφt]
    exact ⟨hφ_mono hu.1, hφ_mono hu.2⟩
  have hae_full : ∀ᵐ r ∂(volume.restrict (Ioo 0 t)),
      HasDerivAt θ (β r) r ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I γ r ∧
        ‖curveVelocity I γ r‖ = v_rep r :=
    (ae_restrict_of_ae hae_θ).and ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
      ((isActionAdmissibleOn_iff I).mp hγ).1.ae_mdifferentiableAt).and
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hv_ae))
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.1 hae_full)
  let S₀ : Set ℝ := Ioo 0 t \ N
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ioo.diff hN_meas
  have hS₀_good : ∀ r ∈ S₀, HasDerivAt θ (β r) r ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ r ∧ ‖curveVelocity I γ r‖ = v_rep r :=
    fun r hr ↦ by_contra fun hbad ↦ hr.2 (hN_sub hbad)
  have hθ_img_Ioo : θ '' Ioo 0 t = Ioo 0 (t - δ) := by
    ext u; refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩; exact ⟨hθ0 ▸ hθ_strict hr.1, hθt ▸ hθ_strict hr.2⟩
    · intro hu
      refine ⟨φ u, ⟨by_contra fun hle ↦ (hθ_strict.monotone (not_lt.1 hle)).not_gt
        (by simpa [hθ0, hθφ] using hu.1), by_contra fun hle ↦ (hθ_strict.monotone
        (not_lt.1 hle)).not_gt (by simpa [hθt, hθφ] using hu.2)⟩, hθφ u⟩
  have hN_inter_vol : volume (Ioo 0 t ∩ N) = 0 := by
    rwa [Measure.restrict_apply hN_meas, inter_comm] at hN_vol
  have hN_img_vol : volume (θ '' (Ioo 0 t ∩ N)) = 0 := by
    rw [← MeasureTheory.hausdorffMeasure_real]; refine le_antisymm ?_ bot_le
    calc μH[1] (θ '' (Ioo 0 t ∩ N))
        ≤ ((3 / 2 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (Ioo 0 t ∩ N) :=
          hθ_lip.hausdorffMeasure_image_le zero_le_one _
      _ = 0 := by rw [MeasureTheory.hausdorffMeasure_real, hN_inter_vol, mul_zero]
  let T₀ : Set ℝ := θ '' S₀
  have hT₀_ae : (Ioo 0 (t - δ) : Set ℝ) =ᵐ[volume] T₀ := ae_eq_set.2
    ⟨measure_mono_null (fun u hu ↦ by
      rw [← hθ_img_Ioo] at hu; obtain ⟨r, hr, rfl⟩ := hu.1
      exact mem_image_of_mem θ
        ⟨hr, by_contra fun hN ↦ hu.2 (mem_image_of_mem θ ⟨hr, hN⟩)⟩) hN_img_vol,
    by rw [sdiff_eq_empty.2 (hθ_img_Ioo ▸ image_mono sdiff_subset), measure_empty]⟩
  have hS₀_ae : (Ioo 0 t : Set ℝ) =ᵐ[volume] S₀ := ae_eq_set.2
    ⟨measure_mono_null (t := Ioo 0 t ∩ N) (fun r hr ↦
      ⟨hr.1, by_contra fun (hrN : r ∉ N) ↦ hr.2 ⟨hr.1, hrN⟩⟩) hN_inter_vol,
    by rw [sdiff_eq_empty.2 sdiff_subset, measure_empty]⟩
  have hvel_γ' : ∀ r ∈ S₀,
      curveVelocity I γ' (θ r) = (β r)⁻¹ • curveVelocity I γ r := fun r hr ↦ by
    have hφ_deriv : HasDerivAt φ (β r)⁻¹ (θ r) := HasDerivAt.of_local_left_inverse
      hφ_lip.continuous.continuousAt (by simpa [hφθ] using (hS₀_good r hr).1)
      (by linarith [(hβ_bounds r).1]) (Eventually.of_forall hθφ)
    have hcomp :=
      TauCeti.Manifold.curveVelocity_comp hφ_deriv (by simpa [hφθ] using (hS₀_good r hr).2.1)
    rwa [hφθ] at hcomp
  let g : ℝ → ℝ := fun u ↦ L (curveVelocityLift I γ' u)
  let h₁ : ℝ → ℝ := fun r ↦ (1 - c) * L (TotalSpace.mk' E (curveVelocityLift I γ r).1
    ((1 - c)⁻¹ • (curveVelocityLift I γ r).2))
  let h₂ : ℝ → ℝ := fun r ↦ L (curveVelocityLift I γ r)
  let f_cmp : ℝ → ℝ := E_set.piecewise h₁ h₂
  have hf_eq : ∀ r ∈ S₀, β r • g (θ r) = f_cmp r := fun r hr ↦ by
    have hg_eq : g (θ r) = L (TotalSpace.mk' E (γ r) ((β r)⁻¹ • curveVelocity I γ r)) := by
      dsimp [g]; rw [curveVelocityLift_apply, hvel_γ' r hr]
      exact congrArg L (TotalSpace.ext (by simp [γ', hφθ]) HEq.rfl)
    by_cases hrE : r ∈ E_set
    · dsimp [f_cmp, h₁]; rw [piecewise_eq_of_mem _ _ _ hrE, curveVelocityLift_apply, hg_eq,
        show β r = 1 - c by simp [β, hrE]]
    · simp only [f_cmp, piecewise_eq_of_notMem _ _ _ hrE, h₂, curveVelocityLift_apply,
        smul_eq_mul, hg_eq, show β r = 1 by simp [β, hrE], one_mul, inv_one, one_smul]
  have hf_diff : ∀ r ∈ S₀, |f_cmp r - h₂ r| ≤
      E_set.indicator (fun _ ↦ |c| * (K_L * M₀ + B_L)) r := fun r hr ↦ by
    by_cases hrE : r ∈ E_set
    · set v := curveVelocity I γ r
      have hrM : ‖v‖ ≤ M₀ := by rw [(hS₀_good r hr).2.2]; exact hrE.2
      have h1c : 0 < 1 - c := by linarith [(abs_le.1 hc_abs).2]
      have hv_norm : ‖(1 - c)⁻¹ • v‖ ≤ 2 * M₀ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1c.le)]
        gcongr; exact inv_le_of_inv_le₀ (by positivity) (by linarith [(abs_le.1 hc_abs).2])
      have hv_diff : ‖(1 - c)⁻¹ • v - v‖ = (|c| / (1 - c)) * ‖v‖ := by
        conv_lhs => arg 1; arg 2; rw [← one_smul ℝ v]
        rw [← sub_smul, norm_smul, Real.norm_eq_abs, show (1 - c)⁻¹ - 1 = c / (1 - c) from
          (by field_simp [h1c.ne']; ring), abs_div, abs_of_pos h1c]
      have hLip_L : |L (TotalSpace.mk' E (γ r) ((1 - c)⁻¹ • v)) -
          L (TotalSpace.mk' E (γ r) v)| ≤ K_L * ((|c| / (1 - c)) * M₀) :=
        (hKL (γ r) v ((1 - c)⁻¹ • v) (by linarith) hv_norm).trans (by rw [hv_diff]; gcongr)
      have hBL_v :=
        hBL (curveVelocityLift I γ r) (by rw [curveVelocityLift_apply]; simpa using hrM)
      have h_alg : h₁ r - h₂ r = (1 - c) * (L (TotalSpace.mk' E (γ r) ((1 - c)⁻¹ • v)) -
          L (TotalSpace.mk' E (γ r) v)) - c * L (curveVelocityLift I γ r) := by
        dsimp [h₁, h₂]; rw [curveVelocityLift_apply]; ring
      dsimp [f_cmp]; rw [piecewise_eq_of_mem _ _ _ hrE, indicator_of_mem hrE, h_alg]
      calc |(1 - c) * (L (TotalSpace.mk' E (γ r) ((1 - c)⁻¹ • v)) -
              L (TotalSpace.mk' E (γ r) v)) - c * L (curveVelocityLift I γ r)|
          ≤ (1 - c) * |L (TotalSpace.mk' E (γ r) ((1 - c)⁻¹ • v)) -
              L (TotalSpace.mk' E (γ r) v)| + |c| * |L (curveVelocityLift I γ r)| := by
            refine (abs_sub _ _).trans_eq ?_; rw [abs_mul, abs_of_pos h1c, abs_mul]
        _ ≤ (1 - c) * (K_L * ((|c| / (1 - c)) * M₀)) + |c| * B_L := by gcongr
        _ = |c| * (K_L * M₀ + B_L) := by field_simp [h1c.ne']
    · dsimp [f_cmp]
      rw [piecewise_eq_of_notMem _ _ _ hrE, indicator_of_notMem hrE, sub_self, abs_zero]
  have hf_asm : AEStronglyMeasurable f_cmp (volume.restrict (Ioc 0 t)) := by
    have hlift_asm :=
      ((isActionAdmissibleOn_iff I).mp hγ).1.aestronglyMeasurable_curveVelocityLift (I := I)
    have hh1_cont : Continuous (fun z : TangentBundle I M ↦
        (1 - c) * L (TotalSpace.mk' E z.1 ((1 - c)⁻¹ • z.2))) :=
      continuous_const.mul (hL_cont.comp ((TauCeti.VectorBundle.continuous_smul ℝ E
        (TangentSpace I)).comp (continuous_const.prodMk continuous_id)))
    exact (hh1_cont.comp_aestronglyMeasurable
      (hlift_asm.mono_measure Measure.restrict_le_self)).piecewise hE_meas.nullMeasurableSet
      (hL_cont.comp_aestronglyMeasurable (hlift_asm.mono_measure Measure.restrict_le_self))
  have hh2_int : IntegrableOn h₂ (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).1
      ((isActionAdmissibleOn_iff I).mp hγ).2
  have hS₀_Ioc : S₀ ⊆ Ioc 0 t := sdiff_subset.trans Ioo_subset_Ioc_self
  have hf_int_S₀ : IntegrableOn f_cmp S₀ volume := by
    refine Integrable.mono' ((hh2_int.mono_set hS₀_Ioc).abs.add (integrableOn_const
      (C := |c| * (K_L * M₀ + B_L))
      (hs := ((measure_mono hS₀_Ioc).trans_lt (by simp [Real.volume_Ioc])).ne)))
      (hf_asm.mono_measure (Measure.restrict_mono hS₀_Ioc le_rfl)) ?_
    filter_upwards [ae_restrict_mem hS₀_meas] with r hr
    have h2 : E_set.indicator (fun _ ↦ |c| * (K_L * M₀ + B_L)) r ≤
        |c| * (K_L * M₀ + B_L) := by
      by_cases hrE : r ∈ E_set
      · rw [indicator_of_mem hrE]
      · rw [indicator_of_notMem hrE]; positivity
    rw [Real.norm_eq_abs, Pi.add_apply]
    linarith [abs_sub_abs_le_abs_sub (f_cmp r) (h₂ r), hf_diff r hr, h2]
  have hθ_deriv_S₀ : ∀ r ∈ S₀, HasDerivWithinAt θ (β r) S₀ r :=
    fun r hr ↦ (hS₀_good r hr).1.hasDerivWithinAt
  have hT₀_Ioc : (Ioc 0 (t - δ) : Set ℝ) =ᵐ[volume] T₀ := Ioo_ae_eq_Ioc.symm.trans hT₀_ae
  have hg_int_T₀ : IntegrableOn g T₀ volume :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hS₀_meas hθ_deriv_S₀
      (hθ_strict.monotone.monotoneOn _) g).2
      (hf_int_S₀.congr_fun (fun r hr ↦ (hf_eq r hr).symm) hS₀_meas)
  refine ⟨γ', ⟨hγ'_ac, (intervalIntegrable_iff_integrableOn_Ioc_of_le htd).2
    (hg_int_T₀.congr_set_ae hT₀_Ioc)⟩, by simp [γ', hφ0], by simp [γ', hφt], ?_⟩
  have h_act_γ' : curveAction I L γ' 0 (t - δ) = ∫ r in S₀, f_cmp r := by
    rw [curveAction_apply, intervalIntegral.integral_of_le htd, setIntegral_congr_set hT₀_Ioc,
      integral_image_eq_integral_deriv_smul_of_monotoneOn hS₀_meas hθ_deriv_S₀
        (hθ_strict.monotone.monotoneOn _) g]
    exact setIntegral_congr_fun hS₀_meas fun r hr ↦ hf_eq r hr
  have h_act_γ : curveAction I L γ 0 t = ∫ r in S₀, h₂ r := by
    rw [curveAction_apply, intervalIntegral.integral_of_le ht_pos.le,
      setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans hS₀_ae)]
  have hind_Ioc :
      IntegrableOn (E_set.indicator fun _ ↦ |c| * (K_L * M₀ + B_L)) (Ioc 0 t) volume :=
    ((integrable_indicator_iff hE_meas).2 (integrableOn_const
      (hs := (measure_mono hE_sub |>.trans_lt (by simp [Real.volume_Ioc])).ne))).integrableOn
  have h_sub_le : (∫ r in S₀, f_cmp r) - ∫ r in S₀, h₂ r ≤
      ∫ r in S₀, E_set.indicator (fun _ ↦ |c| * (K_L * M₀ + B_L)) r := by
    rw [← integral_sub hf_int_S₀ (hh2_int.mono_set hS₀_Ioc)]
    refine integral_mono_ae
      (hf_int_S₀.sub (hh2_int.mono_set hS₀_Ioc)) (hind_Ioc.mono_set hS₀_Ioc) ?_
    filter_upwards [ae_restrict_mem hS₀_meas] with r hr; exact (abs_le.1 (hf_diff r hr)).2
  have h_mono := setIntegral_mono_set hind_Ioc
    (Eventually.of_forall fun r ↦ indicator_nonneg (fun _ _ ↦ by positivity) r)
    (EventuallySubset.of_subset hS₀_Ioc)
  have heq_E : ∫ r in Ioc 0 t, E_set.indicator (fun _ ↦ |c| * (K_L * M₀ + B_L)) r =
      (K_L * M₀ + B_L) * |δ| := by
    rw [setIntegral_indicator hE_meas, inter_eq_right.2 hE_sub, setIntegral_const, smul_eq_mul,
      Measure.real_def]; dsimp [c]; rw [abs_div, abs_of_pos hμE_pos]
    field_simp [hμE_pos.ne']; ring
  linarith

private lemma dist_le_mul_of_one_side {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {C : ℝ}
    (h : ∀ a b : α, f a - f b ≤ C * dist a b) (a b : α) :
    dist (f a) (f b) ≤ C * dist a b := by
  have h1 := h a b; have h2 := h b a; rw [dist_comm b a] at h2
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma sub_le_mul_of_abs_le {x y M_h r d C : ℝ} (hx : |x| ≤ M_h) (hy : |y| ≤ M_h)
    (hr : 0 < r) (hrd : r < d) (hC : 2 * M_h / r ≤ C) : y - x ≤ C * d := by
  have hM : 0 ≤ M_h := (abs_nonneg x).trans hx
  have h1 : 2 * M_h ≤ (2 * M_h / r) * d :=
    (div_mul_cancel₀ _ hr.ne').symm.le.trans (mul_le_mul_of_nonneg_left hrd.le (by positivity))
  have h2 : (2 * M_h / r) * d ≤ C * d := mul_le_mul_of_nonneg_right hC (hr.trans hrd).le
  linarith [(abs_le.1 hx).1, (abs_le.1 hy).2]

private lemma exists_uniform_bounds_minimalAction [Nonempty M] {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ M_h : ℝ, 0 ≤ M_h ∧
      ∀ ⦃t : ℝ⦄, t ∈ Icc t₀ T → ∀ x y : M, |minimalAction I L t x y| ≤ M_h := by
  have hT : 0 ≤ T := ht₀.le.trans ht₀T
  obtain ⟨M_top, hM_top0, hM_top⟩ := exists_uniform_upper_bound_minimalAction hL_cont hL_sup ht₀
  obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
  refine ⟨max (T * M_top) (T * |B₀|), by positivity, fun t ht x y ↦ ?_⟩
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have hup := (hM_top ht.1 x y).trans (mul_le_mul_of_nonneg_right ht.2 hM_top0)
  have h1 := mul_le_minimalAction_of_lower_bound hL_cont ht_pos hB₀ x y
  have h2 : -(T * |B₀|) ≤ B₀ * t := by nlinarith [neg_abs_le B₀, ht_pos.le, ht.2, abs_nonneg B₀]
  exact abs_le.2 ⟨by linarith [le_max_right (T * M_top) (T * |B₀|)], hup.trans (le_max_left _ _)⟩

/-- **Uniform spatial Lipschitz regularity (second endpoint)** of `minimalAction` on `[t₀, T]`:
for any `0 < t₀ ≤ T`, there exists `K : ℝ≥0` such that `y ↦ minimalAction I L t x y` is
`K`-Lipschitz uniformly for all `t ∈ Icc t₀ T` and `x : M`. -/
theorem exists_lipschitzWith_minimalAction_snd {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, ∀ x : M,
      LipschitzWith K (fun y ↦ minimalAction I L t x y) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun _ _ x ↦ (hM.false x).elim⟩
  · obtain ⟨C₁, hC₁, hvel⟩ :=
      exists_integral_norm_curveVelocity_le_of_minimizer hL_cont hL_sup ht₀ ht₀T
    obtain ⟨C_res, hCres0, hreparam⟩ := exists_reparam_action_le hL_conv hL_cont ht₀ hC₁
    obtain ⟨B_geo, hBgeo0, hBgeo⟩ :=
      exists_max_abs_tangentBundle_norm_le (I := I) (M := M) hL_cont zero_le_one
    obtain ⟨M_h, hMh0, hMh⟩ := exists_uniform_bounds_minimalAction hL_cont hL_sup ht₀ ht₀T
    let C_y : ℝ := max (C_res + B_geo) (2 * M_h / (t₀ / 4))
    refine ⟨C_y.toNNReal, fun t ht x ↦ LipschitzWith.of_dist_le_mul fun y y' ↦ ?_⟩
    rw [Real.coe_toNNReal C_y (by positivity)]
    have h_one_side : ∀ a b : M,
        minimalAction I L t x b - minimalAction I L t x a ≤ C_y * dist a b := fun a b ↦ by
      by_cases hab : a = b; · simp [hab]
      set τ := dist a b; have hτ : 0 < τ := dist_pos.2 hab
      by_cases hτ_le : τ ≤ t₀ / 4
      · have ht_pos : 0 < t := ht₀.trans_le ht.1
        obtain ⟨γ, hγ, h0, ha, hmin⟩ :=
          exists_minimizer_minimalAction hL_conv hL_cont hL_sup ht_pos x a
        obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁t, hγ₁_act⟩ :=
          hreparam ht.1 hγ (hvel t ht x a γ hγ h0 ha hmin) (abs_of_pos hτ ▸ hτ_le)
        obtain ⟨σ, hσ0, hστ, hσLip⟩ := exists_geodesic_lipschitzOnWith (I := I) hτ a b
        have hσLip1 : LipschitzOnWith 1 σ (Icc 0 τ) := by
          rwa [show (dist a b / τ).toNNReal = 1 by
            dsimp [τ]; rw [div_self hτ.ne', Real.toNNReal_one]] at hσLip
        have hσ_adm := isActionAdmissibleOn_of_lipschitzOnWith hL_cont hτ.le hσLip1
        have hσ_act : curveAction I L σ 0 τ ≤ τ * B_geo := curveAction_le_mul_of_ae hτ.le hσ_adm <|
          by filter_upwards [hσLip1.ae_norm_curveVelocity_le (I := I)] with s hs
             rw [curveVelocityLift_apply]
             exact (le_abs_self _).trans (hBgeo _ (by simpa using hs))
        let σ' : ℝ → M := fun r ↦ σ (r + (-(t - τ)))
        have hσ'_adm : IsActionAdmissibleOn I L σ' (t - τ) t :=
          isActionAdmissibleOn_comp_add_right (by simpa [sub_add_cancel] using hσ_adm)
        have hjoin : γ₁ (t - τ) = σ' (t - τ) := by simp [σ', hγ₁t, ha, hσ0]
        have htτ : 0 ≤ t - τ := by linarith [ht.1]
        have hγ₂_adm := isActionAdmissibleOn_piecewise htτ (sub_le_self t hτ.le) hγ₁ hσ'_adm hjoin
        have hγ₂_act : curveAction I L (fun r ↦ if r ≤ t - τ then γ₁ r else σ' r) 0 t =
            curveAction I L γ₁ 0 (t - τ) + curveAction I L σ 0 τ := by
          rw [curveAction_piecewise htτ (sub_le_self t hτ.le) hγ₁ hσ'_adm hjoin]
          simpa [σ', sub_add_cancel] using congrArg (curveAction I L γ₁ 0 (t - τ) + ·)
            (curveAction_comp_add_right L σ (t - τ) t (-(t - τ)))
        have hle_b := (minimalAction_le_curveAction (x := x) (y := b) hL_cont hL_sup ht_pos.le
          hγ₂_adm (by simp [htτ, hγ₁0, h0])
          (by simp [σ', (by linarith : ¬ t ≤ t - τ), hστ])).trans_eq hγ₂_act
        rw [abs_of_pos hτ] at hγ₁_act
        have hle_Cy : (C_res + B_geo) * τ ≤ C_y * τ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le
        linarith [show (C_res + B_geo) * τ = C_res * τ + τ * B_geo by ring]
      · exact sub_le_mul_of_abs_le (hMh ht x a) (hMh ht x b) (by positivity)
          (lt_of_not_ge hτ_le) (le_max_right _ _)
    exact dist_le_mul_of_one_side (fun a b ↦ by rw [dist_comm]; exact h_one_side b a) y y'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
private lemma isActionAdmissibleOn_comp_sub_left {L : TangentBundle I M → ℝ}
    {γ : ℝ → M} {t : ℝ} (ht : 0 ≤ t) (hγ : IsActionAdmissibleOn I L γ 0 t) :
    let L_rev : TangentBundle I M → ℝ := fun z ↦ L (TotalSpace.mk' E z.1 (-z.2))
    IsActionAdmissibleOn I L_rev (fun s ↦ γ (t - s)) 0 t ∧
      curveAction I L_rev (fun s ↦ γ (t - s)) 0 t = curveAction I L γ 0 t := by
  intro L_rev; let γ_rev : ℝ → M := fun s ↦ γ (t - s)
  have hAC : AbsolutelyContinuousOnInterval γ_rev 0 t := by
    have hmap : MapsTo (fun s : ℝ ↦ (-1 : ℝ) * s + t) (uIcc 0 t) (uIcc 0 t) := fun s hs ↦ by
      rw [uIcc_of_le ht] at hs ⊢; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [γ_rev, neg_one_mul, add_comm, sub_eq_add_neg, Function.comp_def] using
      ((isActionAdmissibleOn_iff I).mp hγ).1.comp_affine (-1) t hmap
  have hvel_eq : ∀ s : ℝ,
      L_rev (curveVelocityLift I γ_rev s) = L (curveVelocityLift I γ (t - s)) := fun s ↦ by
    dsimp [L_rev]; rw [curveVelocityLift_apply, curveVelocityLift_apply]
    have hback : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ t - r) (t - s) :=
      (contDiff_const.sub contDiff_id).contMDiff.mdifferentiableAt one_ne_zero
    have hrev : curveVelocity I γ_rev s = -curveVelocity I γ (t - s) := by
      by_cases hγs : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t - s)
      · simpa [γ_rev, Function.comp_def, neg_one_smul] using
          TauCeti.Manifold.curveVelocity_comp ((hasDerivAt_id s).const_sub t) hγs
      · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I γ_rev s := fun hc ↦ hγs <| by
          simpa [show γ_rev ∘ (fun r ↦ t - r) = γ by ext r; simp [γ_rev]] using
            hc.comp_of_eq (t - s) hback (sub_sub_cancel t s)
        rw [curveVelocity_apply, curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hγs,
          mfderiv_zero_of_not_mdifferentiableAt hnot]
        exact (zero_apply _).trans (neg_zero.symm.trans (congrArg Neg.neg (zero_apply _).symm))
    rw [hrev, neg_neg]
  have hint : IntervalIntegrable (fun s ↦ L_rev (curveVelocityLift I γ_rev s)) volume 0 t := by
    simp_rw [hvel_eq]
    simpa [sub_zero] using (((isActionAdmissibleOn_iff I).mp hγ).2.comp_sub_left t).symm
  refine ⟨⟨hAC, hint⟩, ?_⟩; change curveAction I L_rev γ_rev 0 t = curveAction I L γ 0 t
  rw [curveAction_apply, curveAction_apply]; simp_rw [hvel_eq]
  simpa [sub_zero] using intervalIntegral.integral_comp_sub_left
    (fun s ↦ L (curveVelocityLift I γ s)) t (a := 0) (b := t)

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
private lemma continuous_L_rev {L : TangentBundle I M → ℝ} (hL : Continuous L) :
    Continuous (fun z : TangentBundle I M ↦ L (TotalSpace.mk' E z.1 (-z.2))) :=
  hL.comp ((TauCeti.VectorBundle.continuous_smul ℝ E (TangentSpace I)).comp
    (continuous_const (y := (-1 : ℝ)) |>.prodMk continuous_id) |>.congr fun z ↦ by simp)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] in
private lemma isFiberSuperlinear_L_rev {L : TangentBundle I M → ℝ}
    (hL : IsFiberSuperlinearLagrangian I L) :
    IsFiberSuperlinearLagrangian I
      (fun z : TangentBundle I M ↦ L (TotalSpace.mk' E z.1 (-z.2))) := fun K ↦ by
  obtain ⟨R, hR, h⟩ := hL K
  exact ⟨R, hR, fun z hz ↦ by simpa using h (TotalSpace.mk' E z.1 (-z.2)) (by simpa)⟩

private lemma minimalAction_rev {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t)
    (x y : M) :
    let L_rev : TangentBundle I M → ℝ := fun z ↦ L (TotalSpace.mk' E z.1 (-z.2))
    minimalAction I L t x y = minimalAction I L_rev t y x := by
  intro L_rev
  have h_le : ∀ {L₁ L₂ : TangentBundle I M → ℝ}
      (_ : L₂ = fun z ↦ L₁ (TotalSpace.mk' E z.1 (-z.2))) (_ : Continuous L₁)
      (_ : Continuous L₂) (_ : IsFiberSuperlinearLagrangian I L₂) (a b : M),
      minimalAction I L₂ t b a ≤ minimalAction I L₁ t a b := by
    intro L₁ L₂ hEq h1_cont h2_cont h2_sup a b
    rw [minimalAction_apply]; refine le_csInf (nonempty_curveAction_set h1_cont ht a b) ?_
    rintro _ ⟨γ, hγ, h0, ht_eq, rfl⟩
    obtain ⟨hγ_rev, hact_rev⟩ := isActionAdmissibleOn_comp_sub_left ht.le hγ
    rw [← hEq] at hγ_rev hact_rev
    exact (minimalAction_le_curveAction h2_cont h2_sup ht.le hγ_rev
      (by simpa using ht_eq) (by simpa using h0)).trans_eq hact_rev
  exact le_antisymm
    (h_le (by ext z; simp) (continuous_L_rev hL_cont) hL_cont hL_sup y x)
    (h_le rfl hL_cont (continuous_L_rev hL_cont) (isFiberSuperlinear_L_rev hL_sup) x y)

/-- **Uniform spatial Lipschitz regularity (first endpoint)** of `minimalAction` on `[t₀, T]`:
for any `0 < t₀ ≤ T`, there exists `K : ℝ≥0` such that `x ↦ minimalAction I L t x y` is
`K`-Lipschitz uniformly for all `t ∈ Icc t₀ T` and `y : M`. -/
theorem exists_lipschitzWith_minimalAction_fst {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc t₀ T, ∀ y : M,
      LipschitzWith K (fun x ↦ minimalAction I L t x y) := by
  let L_rev : TangentBundle I M → ℝ := fun z ↦ L (TotalSpace.mk' E z.1 (-z.2))
  have hL_rev_conv : IsFiberConvexLagrangian I L_rev := fun x ↦
    ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ by
      dsimp only [L_rev]; rw [neg_add, ← smul_neg, ← smul_neg]
      exact (hL_conv x).2 (mem_univ (-v₁)) (mem_univ (-v₂)) ha hb hab⟩
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_snd hL_rev_conv
    (continuous_L_rev hL_cont) (isFiberSuperlinear_L_rev hL_sup) ht₀ ht₀T
  refine ⟨K, fun t ht y ↦ ?_⟩
  rw [show (fun x ↦ minimalAction I L t x y) = fun x ↦ minimalAction I L_rev t y x from
    funext fun x ↦ minimalAction_rev hL_cont hL_sup (ht₀.trans_le ht.1) x y]
  exact hK t ht y

/-- **Uniform temporal Lipschitz regularity** of `minimalAction` on `[t₀, T]`:
for any `0 < t₀ ≤ T`, there exists `K : ℝ≥0` such that `t ↦ minimalAction I L t x y` is
`K`-Lipschitz on `Icc t₀ T` uniformly for all `x y : M`. -/
theorem exists_lipschitzOnWith_minimalAction_time {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ K : ℝ≥0, ∀ x y : M,
      LipschitzOnWith K (fun t ↦ minimalAction I L t x y) (Icc t₀ T) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun x ↦ (hM.false x).elim⟩
  · obtain ⟨C₁, hC₁, hvel⟩ :=
      exists_integral_norm_curveVelocity_le_of_minimizer hL_cont hL_sup ht₀ ht₀T
    obtain ⟨C_res, hCres0, hreparam⟩ := exists_reparam_action_le hL_conv hL_cont ht₀ hC₁
    obtain ⟨M_h, hMh0, hMh⟩ := exists_uniform_bounds_minimalAction hL_cont hL_sup ht₀ ht₀T
    let C_t : ℝ := max C_res (2 * M_h / (t₀ / 4))
    refine ⟨C_t.toNNReal, fun x y ↦ LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [Real.coe_toNNReal C_t (by positivity)]
    have h_one_side : ∀ {a b : ℝ}, a ∈ Icc t₀ T → b ∈ Icc t₀ T →
        minimalAction I L b x y - minimalAction I L a x y ≤ C_t * dist a b := by
      intro a b ha hb; by_cases hab : dist a b ≤ t₀ / 4
      · obtain ⟨γ, hγ, h0, ha_eq, hmin⟩ :=
          exists_minimizer_minimalAction hL_conv hL_cont hL_sup (ht₀.trans_le ha.1) x y
        obtain ⟨γ', hγ', hγ'0, hγ'b, hγ'_act⟩ :=
          hreparam ha.1 hγ (hvel a ha x y γ hγ h0 ha_eq hmin) (by rwa [← Real.dist_eq])
        rw [show a - (a - b) = b by ring] at hγ' hγ'b hγ'_act
        have hle_b := (minimalAction_le_curveAction hL_cont hL_sup (ht₀.trans_le hb.1).le hγ'
          (hγ'0.trans h0) (hγ'b.trans ha_eq)).trans hγ'_act
        have h_mul : C_res * |a - b| ≤ C_t * dist a b := by
          rw [Real.dist_eq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        linarith
      · exact sub_le_mul_of_abs_le (hMh ha x y) (hMh hb x y) (by positivity)
          (lt_of_not_ge hab) (le_max_right _ _)
    have h1 := h_one_side ht₁ ht₂; have h2 := h_one_side ht₂ ht₁
    rw [dist_comm t₂ t₁] at h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Uniform joint Lipschitz regularity** of `minimalAction` on `Icc t₀ T ×ˢ (univ ×ˢ univ)`:
for any `0 < t₀ ≤ T`, `(t, x, y) ↦ minimalAction I L t x y` is uniformly Lipschitz on
`[t₀, T] × M × M`. -/
theorem exists_lipschitzWith_minimalAction {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun p : ℝ × M × M ↦ minimalAction I L p.1 p.2.1 p.2.2)
      (Icc t₀ T ×ˢ (univ ×ˢ univ)) := by
  obtain ⟨K_t, hKt⟩ := exists_lipschitzOnWith_minimalAction_time hL_conv hL_cont hL_sup ht₀ ht₀T
  obtain ⟨K_x, hKx⟩ := exists_lipschitzWith_minimalAction_fst hL_conv hL_cont hL_sup ht₀ ht₀T
  obtain ⟨K_y, hKy⟩ := exists_lipschitzWith_minimalAction_snd hL_conv hL_cont hL_sup ht₀ ht₀T
  refine ⟨K_t + K_x + K_y, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have h1 := (hKt p₁.2.1 p₁.2.2).dist_le_mul p₁.1 hp₁.1 p₂.1 hp₂.1
  have h2 := (hKx p₂.1 hp₂.1 p₁.2.2).dist_le_mul p₁.2.1 p₂.2.1
  have h3 := (hKy p₂.1 hp₂.1 p₂.2.1).dist_le_mul p₁.2.2 p₂.2.2
  have dt1 := dist_triangle (minimalAction I L p₁.1 p₁.2.1 p₁.2.2)
    (minimalAction I L p₂.1 p₁.2.1 p₁.2.2) (minimalAction I L p₂.1 p₂.2.1 p₂.2.2)
  have dt2 := dist_triangle (minimalAction I L p₂.1 p₁.2.1 p₁.2.2)
    (minimalAction I L p₂.1 p₂.2.1 p₁.2.2) (minimalAction I L p₂.1 p₂.2.1 p₂.2.2)
  push_cast; rw [add_mul, add_mul, add_assoc]
  refine (dt1.trans (add_le_add h1 (dt2.trans (add_le_add h2 h3)))).trans ?_
  have hd1 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := le_max_left _ _
  have hd2 : dist p₁.2.1 p₂.2.1 ≤ dist p₁ p₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : dist p₁.2.2 p₂.2.2 ≤ dist p₁ p₂ := (le_max_right _ _).trans (le_max_right _ _)
  gcongr

/-- **Joint continuity** of `minimalAction` on `(0, ∞) × M × M`. -/
theorem continuousOn_minimalAction {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) :
    ContinuousOn (fun p : ℝ × M × M ↦ minimalAction I L p.1 p.2.1 p.2.2)
      (Ioi (0 : ℝ) ×ˢ (univ ×ˢ univ)) := by
  intro p hp; have hp1 : 0 < p.1 := hp.1
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction hL_conv hL_cont hL_sup
    (t₀ := p.1 / 2) (T := p.1 + 1) (half_pos hp1) (by linarith)
  exact ((hK.continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt
    ((isOpen_Ioo.prod (isOpen_univ.prod isOpen_univ)).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨mem_univ _, mem_univ _⟩⟩)).continuousWithinAt

end CompactRiemannian

/-! ### Backward and forward Lax–Oleinik semigroups -/

section LaxOleinikDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- The **backward Lax–Oleinik semigroup** `(T_t^- u)(x)` of a Lagrangian
`L : TangentBundle I M → ℝ`: for `t ≤ 0` it equals `u x`, and for `0 < t` it is the infimum
`sInf {r : ℝ | ∃ y : M, r = u y + minimalAction I L t y x}`. -/
def manifoldLaxOleinik (L : TangentBundle I M → ℝ) (t : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  if t ≤ 0 then u x else sInf {r : ℝ | ∃ y : M, r = u y + minimalAction I L t y x}

/-- Definitional equality for `Dynamics.manifoldLaxOleinik`. -/
lemma manifoldLaxOleinik_def (L : TangentBundle I M → ℝ) :
    manifoldLaxOleinik I L = fun t u x ↦
      if t ≤ 0 then u x else sInf {r : ℝ | ∃ y : M, r = u y + minimalAction I L t y x} := rfl

/-- For `t ≤ 0`, `manifoldLaxOleinik I L t u x` equals `u x`. -/
@[simp, grind =]
lemma manifoldLaxOleinik_of_nonpos (L : TangentBundle I M → ℝ) {t : ℝ} (ht : t ≤ 0)
    (u : M → ℝ) (x : M) : manifoldLaxOleinik I L t u x = u x := by
  simp [manifoldLaxOleinik_def, ht]

/-- At `t = 0`, `manifoldLaxOleinik I L 0 u x` equals `u x`. -/
lemma manifoldLaxOleinik_zero (L : TangentBundle I M → ℝ) (u : M → ℝ) (x : M) :
    manifoldLaxOleinik I L 0 u x = u x :=
  manifoldLaxOleinik_of_nonpos I L le_rfl u x

/-- For `0 < t`, `manifoldLaxOleinik I L t u x` equals the variational infimum over initial points
`y : M`. -/
lemma manifoldLaxOleinik_of_pos (L : TangentBundle I M → ℝ) {t : ℝ} (ht : 0 < t)
    (u : M → ℝ) (x : M) :
    manifoldLaxOleinik I L t u x =
      sInf {r : ℝ | ∃ y : M, r = u y + minimalAction I L t y x} := by
  simp [manifoldLaxOleinik_def, ht.not_ge]

/-- The **forward Lax–Oleinik semigroup** `(T_t^+ u)(x)` of a Lagrangian
`L : TangentBundle I M → ℝ`: for `t ≤ 0` it equals `u x`, and for `0 < t` it is the supremum
`sSup {r : ℝ | ∃ y : M, r = u y - minimalAction I L t x y}`. -/
def forwardManifoldLaxOleinik (L : TangentBundle I M → ℝ) (t : ℝ) (u : M → ℝ) (x : M) : ℝ :=
  if t ≤ 0 then u x else sSup {r : ℝ | ∃ y : M, r = u y - minimalAction I L t x y}

/-- Definitional equality for `Dynamics.forwardManifoldLaxOleinik`. -/
lemma forwardManifoldLaxOleinik_def (L : TangentBundle I M → ℝ) :
    forwardManifoldLaxOleinik I L = fun t u x ↦
      if t ≤ 0 then u x else sSup {r : ℝ | ∃ y : M, r = u y - minimalAction I L t x y} := rfl

/-- For `t ≤ 0`, `forwardManifoldLaxOleinik I L t u x` equals `u x`. -/
@[simp, grind =]
lemma forwardManifoldLaxOleinik_of_nonpos (L : TangentBundle I M → ℝ) {t : ℝ} (ht : t ≤ 0)
    (u : M → ℝ) (x : M) : forwardManifoldLaxOleinik I L t u x = u x := by
  simp [forwardManifoldLaxOleinik_def, ht]

/-- At `t = 0`, `forwardManifoldLaxOleinik I L 0 u x` equals `u x`. -/
lemma forwardManifoldLaxOleinik_zero (L : TangentBundle I M → ℝ) (u : M → ℝ) (x : M) :
    forwardManifoldLaxOleinik I L 0 u x = u x :=
  forwardManifoldLaxOleinik_of_nonpos I L le_rfl u x

/-- For `0 < t`, `forwardManifoldLaxOleinik I L t u x` equals the variational supremum over
terminal points `y : M`. -/
lemma forwardManifoldLaxOleinik_of_pos (L : TangentBundle I M → ℝ) {t : ℝ} (ht : 0 < t)
    (u : M → ℝ) (x : M) :
    forwardManifoldLaxOleinik I L t u x =
      sSup {r : ℝ | ∃ y : M, r = u y - minimalAction I L t x y} := by
  simp [forwardManifoldLaxOleinik_def, ht.not_ge]

end LaxOleinikDefs

section LaxOleinikProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- For a bounded-below function `u` and `0 < t`, the set defining `Dynamics.manifoldLaxOleinik`
is bounded below. -/
theorem bddBelow_laxOleinik_set {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 < t) {u : M → ℝ} (hu : BddBelow (range u)) (x : M) :
    BddBelow {r : ℝ | ∃ y : M, r = u y + minimalAction I L t y x} := by
  obtain ⟨m_u, hm_u⟩ := hu; obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
  refine ⟨m_u + B₀ * t, ?_⟩; rintro _ ⟨y, rfl⟩
  linarith [hm_u (mem_range_self y), mul_le_minimalAction_of_lower_bound hL_cont ht hB₀ y x]

/-- Variational upper bound: `manifoldLaxOleinik I L t u x ≤ u y + minimalAction I L t y x`
for `0 < t` and bounded-below `u`. -/
theorem manifoldLaxOleinik_le_add_minimalAction {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 < t) {u : M → ℝ} (hu : BddBelow (range u)) (x y : M) :
    manifoldLaxOleinik I L t u x ≤ u y + minimalAction I L t y x := by
  rw [manifoldLaxOleinik_of_pos I L ht]
  exact csInf_le (bddBelow_laxOleinik_set hL_cont hL_sup ht hu x) ⟨y, rfl⟩

/-- For a bounded-above function `u` and `0 < t`, the set defining
`Dynamics.forwardManifoldLaxOleinik` is bounded above. -/
theorem bddAbove_forwardLaxOleinik_set {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 < t) {u : M → ℝ} (hu : BddAbove (range u)) (x : M) :
    BddAbove {r : ℝ | ∃ y : M, r = u y - minimalAction I L t x y} := by
  obtain ⟨M_u, hM_u⟩ := hu; obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
  refine ⟨M_u - B₀ * t, ?_⟩; rintro _ ⟨y, rfl⟩
  linarith [hM_u (mem_range_self y), mul_le_minimalAction_of_lower_bound hL_cont ht hB₀ x y]

/-- Variational lower bound: `u y - minimalAction I L t x y ≤ forwardManifoldLaxOleinik I L t u x`
for `0 < t` and bounded-above `u`. -/
theorem sub_minimalAction_le_forwardManifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 < t) {u : M → ℝ} (hu : BddAbove (range u)) (x y : M) :
    u y - minimalAction I L t x y ≤ forwardManifoldLaxOleinik I L t u x := by
  rw [forwardManifoldLaxOleinik_of_pos I L ht]
  exact le_csSup (bddAbove_forwardLaxOleinik_set hL_cont hL_sup ht hu x) ⟨y, rfl⟩

/-- Variational upper bound along an action-admissible curve `γ` on `[0, t]` (`0 ≤ t`) ending at
`x`: `manifoldLaxOleinik I L t u x ≤ u (γ 0) + curveAction I L γ 0 t`. -/
theorem manifoldLaxOleinik_le_add_curveAction {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 ≤ t) {u : M → ℝ} (hu : BddBelow (range u)) {x : M} {γ : ℝ → M}
    (hγ : IsActionAdmissibleOn I L γ 0 t) (hγt : γ t = x) :
    manifoldLaxOleinik I L t u x ≤ u (γ 0) + curveAction I L γ 0 t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hγt, curveAction_apply]
  · refine (manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht_pos hu x (γ 0)).trans ?_
    gcongr; exact minimalAction_le_curveAction hL_cont hL_sup ht_pos.le hγ rfl hγt

private lemma bddBelow_range_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 ≤ t) {u : M → ℝ} (hu : BddBelow (range u)) :
    BddBelow (range (manifoldLaxOleinik I L t u)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [show manifoldLaxOleinik I L 0 u = u from
      funext (manifoldLaxOleinik_zero I L u)] using hu
  · obtain ⟨m_u, hm_u⟩ := hu; obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
    refine ⟨m_u + B₀ * t, ?_⟩; rintro _ ⟨x, rfl⟩
    rw [manifoldLaxOleinik_of_pos I L ht_pos]
    refine le_csInf ⟨_, ⟨x, rfl⟩⟩ ?_; rintro _ ⟨y, rfl⟩
    linarith [hm_u (mem_range_self y), mul_le_minimalAction_of_lower_bound hL_cont ht_pos hB₀ y x]

/-- **Monotonicity** of `Dynamics.manifoldLaxOleinik`: if `u ≤ w` pointwise and `u` is bounded
below, then `manifoldLaxOleinik I L t u x ≤ manifoldLaxOleinik I L t w x` for all `t : ℝ`. -/
theorem manifoldLaxOleinik_mono {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) (t : ℝ)
    {u w : M → ℝ} (hu : BddBelow (range u)) (huw : ∀ y : M, u y ≤ w y) (x : M) :
    manifoldLaxOleinik I L t u x ≤ manifoldLaxOleinik I L t w x := by
  rcases le_or_gt t 0 with ht | ht
  · simpa [manifoldLaxOleinik_of_nonpos I L ht] using huw x
  · rw [manifoldLaxOleinik_of_pos I L ht (u := w)]
    exact le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦ by
      rw [hy]; linarith [manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht hu x y, huw y]

/-- **Constant equivariance** of `Dynamics.manifoldLaxOleinik`:
`manifoldLaxOleinik I L t (fun y ↦ u y + a) x = manifoldLaxOleinik I L t u x + a`. -/
theorem manifoldLaxOleinik_add_const {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) (t a : ℝ)
    {u : M → ℝ} (hu : BddBelow (range u)) (x : M) :
    manifoldLaxOleinik I L t (fun y ↦ u y + a) x = manifoldLaxOleinik I L t u x + a := by
  rcases le_or_gt t 0 with ht | ht
  · simp [manifoldLaxOleinik_of_nonpos I L ht]
  · obtain ⟨m, hm⟩ := hu
    have hua : BddBelow (range fun y ↦ u y + a) :=
      ⟨m + a, by rintro _ ⟨y, rfl⟩; linarith [hm (mem_range_self y)]⟩
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add, manifoldLaxOleinik_of_pos I L ht (u := u)]
      exact le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦ by
        rw [hy]; linarith [manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht hua x y]
    · rw [manifoldLaxOleinik_of_pos I L ht (u := fun y ↦ u y + a)]
      exact le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦ by
        rw [hy]; linarith [manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht ⟨m, hm⟩ x y]

/-- **Uniform non-expansiveness** of `Dynamics.manifoldLaxOleinik`: if `|u y - w y| ≤ C` for all
`y : M` and `u` is bounded below, then
`|manifoldLaxOleinik I L t u x - manifoldLaxOleinik I L t w x| ≤ C` for all `t : ℝ`, `x : M`. -/
theorem abs_manifoldLaxOleinik_sub_le {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) (t : ℝ)
    {u w : M → ℝ} (hu : BddBelow (range u)) {C : ℝ} (hC : ∀ y : M, |u y - w y| ≤ C)
    (x : M) :
    |manifoldLaxOleinik I L t u x - manifoldLaxOleinik I L t w x| ≤ C := by
  obtain ⟨m, hm⟩ := hu
  have hw : BddBelow (range w) :=
    ⟨m - C, by rintro _ ⟨y, rfl⟩; linarith [hm (mem_range_self y), (abs_le.1 (hC y)).2]⟩
  have h1 := (manifoldLaxOleinik_mono hL_cont hL_sup t ⟨m, hm⟩
    (fun y ↦ by linarith [(abs_le.1 (hC y)).2]) x).trans_eq
    (manifoldLaxOleinik_add_const hL_cont hL_sup t C hw x)
  have h2 := (manifoldLaxOleinik_mono hL_cont hL_sup t hw
    (fun y ↦ by linarith [(abs_le.1 (hC y)).1]) x).trans_eq
    (manifoldLaxOleinik_add_const hL_cont hL_sup t C ⟨m, hm⟩ x)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma bddBelow_range_of_continuous {u : M → ℝ} (hu : Continuous u) (x : M) :
    BddBelow (range u) := by
  obtain ⟨y₁, _, hy₁⟩ := (isCompact_univ (X := M)).exists_isMinOn ⟨x, mem_univ x⟩ hu.continuousOn
  exact ⟨u y₁, by rintro _ ⟨y, rfl⟩; exact hy₁ (mem_univ y)⟩

/-- **Endpoint attainment** for `Dynamics.manifoldLaxOleinik`: for a continuous function `u` and
`0 < t`, `x : M`, there exists `y : M` attaining
`manifoldLaxOleinik I L t u x = u y + minimalAction I L t y x`. -/
theorem exists_eq_add_minimalAction_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t)
    {u : M → ℝ} (hu : Continuous u) (x : M) :
    ∃ y : M, manifoldLaxOleinik I L t u x = u y + minimalAction I L t y x := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_fst hL_conv hL_cont hL_sup ht le_rfl
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_univ (X := M)).exists_isMinOn ⟨x, mem_univ x⟩
    (hu.add (hK t ⟨le_rfl, le_rfl⟩ x).continuous).continuousOn
  refine ⟨y₀, le_antisymm (manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht
    (bddBelow_range_of_continuous hu x) x y₀) ?_⟩
  rw [manifoldLaxOleinik_of_pos I L ht]
  exact le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ hy₀ (mem_univ y)

/-- **Curve attainment** for `Dynamics.manifoldLaxOleinik`: for a continuous function `u` and
`0 < t`, `x : M`, there exists an action-admissible curve `γ` on `[0, t]` ending at `x` with
`manifoldLaxOleinik I L t u x = u (γ 0) + curveAction I L γ 0 t`. -/
theorem exists_minimizer_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t : ℝ} (ht : 0 < t)
    {u : M → ℝ} (hu : Continuous u) (x : M) :
    ∃ γ : ℝ → M, IsActionAdmissibleOn I L γ 0 t ∧ γ t = x ∧
      manifoldLaxOleinik I L t u x = u (γ 0) + curveAction I L γ 0 t := by
  obtain ⟨y₀, hy₀⟩ := exists_eq_add_minimalAction_manifoldLaxOleinik hL_conv hL_cont hL_sup ht hu x
  obtain ⟨γ, hγ, h0, ht_eq, hmin⟩ := exists_minimizer_minimalAction hL_conv hL_cont hL_sup ht y₀ x
  exact ⟨γ, hγ, ht_eq, by rw [hy₀, h0, hmin]⟩

/-- **Semigroup law** for the backward Lax–Oleinik operator on bounded-below functions:
`manifoldLaxOleinik I L t (manifoldLaxOleinik I L s u) x = manifoldLaxOleinik I L (t + s) u x`
for all `0 ≤ t` and `0 ≤ s`. -/
theorem manifoldLaxOleinik_add {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {u : M → ℝ} (hu : BddBelow (range u)) (x : M) :
    manifoldLaxOleinik I L t (manifoldLaxOleinik I L s u) x =
      manifoldLaxOleinik I L (t + s) u x := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [show manifoldLaxOleinik I L 0 u = u from funext (manifoldLaxOleinik_zero I L u)]
  have hts_pos : 0 < t + s := add_pos ht_pos hs_pos
  have hs_bdd := bddBelow_range_manifoldLaxOleinik hL_cont hL_sup hs_pos.le hu
  refine le_antisymm ?_ ?_
  · rw [manifoldLaxOleinik_of_pos I L hts_pos]; refine le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦ ?_
    obtain ⟨z, hz⟩ := exists_minimalAction_add_eq hL_conv hL_cont hL_sup hs_pos ht_pos y x
    rw [hy, add_comm t s]
    linarith [manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht_pos hs_bdd x z,
      manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup hs_pos hu z y]
  · rw [manifoldLaxOleinik_of_pos I L ht_pos]; refine le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨z, hz⟩ ↦ ?_
    rw [hz, ← sub_le_iff_le_add, manifoldLaxOleinik_of_pos I L hs_pos]
    refine le_csInf ⟨_, ⟨z, rfl⟩⟩ fun _ ⟨y, hy⟩ ↦ ?_
    have h2 := minimalAction_add_le hL_cont hL_sup hs_pos ht_pos y x z
    rw [hy]; rw [add_comm s t] at h2
    linarith [manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup hts_pos hu x y]

/-- **Uniform equi-Lipschitz regularization**: for every `t₀ > 0`, there exists `K : ℝ≥0`
(independent of `t ≥ t₀` and `u`) such that `manifoldLaxOleinik I L t u` is `K`-Lipschitz for
every `t ≥ t₀` and every bounded-below `u : M → ℝ`. -/
theorem exists_lipschitzWith_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℝ≥0, ∀ t ≥ t₀, ∀ u : M → ℝ, BddBelow (range u) →
      LipschitzWith K (manifoldLaxOleinik I L t u) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_snd hL_conv hL_cont hL_sup ht₀ le_rfl
  have hKt0 : ∀ w : M → ℝ, BddBelow (range w) →
      LipschitzWith K (manifoldLaxOleinik I L t₀ w) := fun w hw ↦
    LipschitzWith.of_dist_le_mul fun x x' ↦ dist_le_mul_of_one_side (fun a b ↦ by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', manifoldLaxOleinik_of_pos I L ht₀ (x := b)]
      refine le_csInf ⟨_, ⟨b, rfl⟩⟩ ?_; rintro _ ⟨y, rfl⟩
      have h1 := manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht₀ hw a y
      have h2 := (hK t₀ ⟨le_rfl, le_rfl⟩ y).dist_le_mul a b
      linarith [(abs_le.1 (Real.dist_eq _ _ ▸ h2)).2]) x x'
  refine ⟨K, fun t ht u hu ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_gt
  · exact hKt0 u hu
  · have h_sub : 0 ≤ t - t₀ := sub_nonneg.2 ht
    have heq : manifoldLaxOleinik I L t u =
        manifoldLaxOleinik I L t₀ (manifoldLaxOleinik I L (t - t₀) u) := by
      ext x; simpa [add_sub_cancel] using
        (manifoldLaxOleinik_add hL_conv hL_cont hL_sup ht₀.le h_sub hu x).symm
    rw [heq]; exact hKt0 _ (bddBelow_range_manifoldLaxOleinik hL_cont hL_sup h_sub hu)

private lemma mul_lt_of_lt_div {t η A r : ℝ} (ht0 : 0 ≤ t) (htη : t < η)
    (hη : η ≤ r / (|A| + 1)) : A * t < r := by
  have hlt : (|A| + 1) * t < (|A| + 1) * (r / (|A| + 1)) :=
    mul_lt_mul_of_pos_left (htη.trans_le hη) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity)] at hlt
  exact (mul_le_mul_of_nonneg_right ((le_abs_self A).trans (by linarith)) ht0).trans_lt hlt

/-- **Joint continuity** of `(t, x) ↦ manifoldLaxOleinik I L t u x` on `[0, ∞) × M` for any
continuous `u : M → ℝ`. -/
theorem continuousOn_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {u : M → ℝ} (hu : Continuous u) :
    ContinuousOn (fun p : ℝ × M ↦ manifoldLaxOleinik I L p.1 u p.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  intro ⟨t, x₀⟩ ⟨ht, _⟩; have hne : Nonempty M := ⟨x₀⟩
  have hu_bdd := bddBelow_range_of_continuous hu x₀
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [ContinuousWithinAt, manifoldLaxOleinik_zero, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨y₂, _, hy₂⟩ :=
      (isCompact_univ (X := M)).exists_isMaxOn ⟨x₀, mem_univ x₀⟩ hu.abs.continuousOn
    let M_u : ℝ := |u y₂|; have hMu : ∀ y : M, |u y| ≤ M_u := fun y ↦ hy₂ (mem_univ y)
    have hMu0 : 0 ≤ M_u := abs_nonneg _
    obtain ⟨δ_u, hδu_pos, hδu⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hu) (ε / 4) (by positivity)
    let K : ℝ := (2 * M_u + 1) / δ_u; obtain ⟨C_K, hCK⟩ := hL_sup.exists_bound hL_cont K
    obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
    obtain ⟨M₀, -, hM₀⟩ :=
      exists_max_abs_tangentBundle_norm_le (I := I) (M := M) hL_cont zero_le_one
    let η : ℝ := min (1 / (|C_K| + 1)) (min (ε / 4 / (|M₀| + 1)) (ε / 4 / (|B₀| + 1)))
    refine ⟨min η δ_u, lt_min (by positivity) hδu_pos, fun ⟨t', x⟩ hp hdist ↦ ?_⟩
    have ht'_nonneg : 0 ≤ t' := hp.1
    have ht'_lt : t' < η := by
      have h1 : |t' - 0| < min η δ_u := (le_max_left _ _).trans_lt hdist
      rw [sub_zero, abs_of_nonneg ht'_nonneg] at h1; exact h1.trans_le (min_le_left _ _)
    have hux : |u x - u x₀| < ε / 4 := by
      rw [← Real.dist_eq]
      exact hδu (((le_max_right _ _).trans_lt hdist).trans_le (min_le_right _ _))
    rcases ht'_nonneg.eq_or_lt with rfl | ht'_pos
    · simpa [manifoldLaxOleinik_zero, Real.dist_eq] using hux.trans (by linarith)
    · have h_up : manifoldLaxOleinik I L t' u x ≤ u x + ε / 4 := by
        have h1 := manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ht'_pos hu_bdd x x
        have h2 := minimalAction_self_le hL_cont hL_sup ht'_pos.le x
        have hL0 := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hM₀ (TotalSpace.mk' E x 0) (by simp))) ht'_pos.le
        have h4 := mul_lt_of_lt_div ht'_pos.le ht'_lt
          ((min_le_right _ _).trans (min_le_left _ _))
        linarith [mul_comm M₀ t']
      have h_lo : u x - ε / 2 ≤ manifoldLaxOleinik I L t' u x := by
        rw [manifoldLaxOleinik_of_pos I L ht'_pos]; refine le_csInf ⟨_, ⟨x, rfl⟩⟩ ?_
        rintro _ ⟨y, rfl⟩; by_cases hyx : dist y x < δ_u
        · have huy : |u y - u x| < ε / 4 := by rw [← Real.dist_eq]; exact hδu hyx
          have hB_le := mul_le_minimalAction_of_lower_bound hL_cont ht'_pos hB₀ y x
          have h1 : -(|B₀| * t') ≤ B₀ * t' := by nlinarith [neg_abs_le B₀, ht'_pos.le]
          have h2 : |B₀| * t' < ε / 4 := mul_lt_of_lt_div ht'_pos.le ht'_lt
            (by rw [abs_abs]; exact (min_le_right _ _).trans (min_le_right _ _))
          linarith [(abs_lt.1 huy).1]
        · have hge : δ_u ≤ dist y x := le_of_not_gt hyx
          have h_act : 2 * M_u ≤ minimalAction I L t' y x := by
            rw [minimalAction_apply]
            refine le_csInf (nonempty_curveAction_set hL_cont ht'_pos y x) ?_
            rintro _ ⟨γ, hγ, h0, ht_eq, rfl⟩
            have h1 := sub_le_curveAction_dist_of_bound (by positivity : 0 ≤ K) hCK ht'_pos.le hγ
            rw [h0, ht_eq, sub_zero] at h1
            have hKδ : 2 * M_u + 1 ≤ K * dist y x :=
              (div_mul_cancel₀ (2 * M_u + 1) hδu_pos.ne').symm.le.trans
                (mul_le_mul_of_nonneg_left hge (by positivity))
            linarith [mul_lt_of_lt_div ht'_pos.le ht'_lt (min_le_left _ _)]
          linarith [(abs_le.1 (hMu y)).1, (abs_le.1 (hMu x)).2]
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(abs_lt.1 hux).1], by linarith [(abs_lt.1 hux).2]⟩
  · obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction hL_conv hL_cont hL_sup
      (t₀ := t / 2) (T := t + 1) (half_pos ht_pos) (by linarith)
    have hLip_lo : LipschitzOnWith K (fun p : ℝ × M ↦ manifoldLaxOleinik I L p.1 u p.2)
        (Icc (t / 2) (t + 1) ×ˢ univ) := by
      refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
      have h_side : ∀ a b : ℝ × M, a ∈ Icc (t / 2) (t + 1) ×ˢ univ →
          b ∈ Icc (t / 2) (t + 1) ×ˢ univ →
          manifoldLaxOleinik I L a.1 u a.2 - manifoldLaxOleinik I L b.1 u b.2 ≤ K * dist a b := by
        intro a b ha hb
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', manifoldLaxOleinik_of_pos I L
          ((half_pos ht_pos).trans_le hb.1.1) (x := b.2)]
        refine le_csInf ⟨_, ⟨b.2, rfl⟩⟩ ?_; rintro _ ⟨y, rfl⟩
        have h1 := manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup
          ((half_pos ht_pos).trans_le ha.1.1) hu_bdd a.2 y
        have h2 := hK.dist_le_mul (a.1, y, a.2) ⟨ha.1, mem_univ y, mem_univ a.2⟩
          (b.1, y, b.2) ⟨hb.1, mem_univ y, mem_univ b.2⟩
        have hd : dist (a.1, y, a.2) (b.1, y, b.2) ≤ dist a b := by
          simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact le_rfl
        linarith [(abs_le.1 (Real.dist_eq _ _ ▸ h2)).2, mul_le_mul_of_nonneg_left hd K.coe_nonneg]
      have h1 := h_side p₁ p₂ hp₁ hp₂; have h2 := h_side p₂ p₁ hp₂ hp₁
      rw [dist_comm p₂ p₁] at h2; rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact ((hLip_lo.continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)).continuousWithinAt

end LaxOleinikProperties

section Witnesses

/-- Concrete non-vacuity witness on the unit circle `Metric.sphere (0 : ℂ) 1` with kinetic
Lagrangian `L(z) = (1 / 2) * ‖z.2‖ ^ 2` and `u = 0`: Tonelli minimizers, min-plus convolution,
Lax–Oleinik attainment, and joint continuity all hold non-vacuously. -/
theorem witness_circle_laxOleinik :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M) (_ : PreconnectedSpace M)
      (L : TangentBundle (𝓡 1) M → ℝ) (x₀ : M),
      IsFiberConvexLagrangian (𝓡 1) L ∧ Continuous L ∧
      IsFiberSuperlinearLagrangian (𝓡 1) L ∧
      (∃ γ : ℝ → M, IsActionAdmissibleOn (𝓡 1) L γ 0 1 ∧ γ 0 = x₀ ∧
        γ 1 = x₀ ∧ curveAction (𝓡 1) L γ 0 1 = minimalAction (𝓡 1) L 1 x₀ x₀) ∧
      ContinuousOn
        (fun p : ℝ × M ↦ manifoldLaxOleinik (𝓡 1) L p.1 (fun _ ↦ (0 : ℝ)) p.2)
        (Ici (0 : ℝ) ×ˢ univ) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 <| IsConnected.isPreconnected <| isConnected_sphere
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
      (0 : ℂ) zero_le_one
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  have hBdl : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have hContBdl := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 1)
    (n := ∞) (F := EuclideanSpace ℝ (Fin 1))
    (V := fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x)
  let L : TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hL_cont : Continuous L := continuous_const.mul
    ((TauCeti.continuous_norm_bundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x)).pow 2)
  let x₀ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  exact ⟨Metric.sphere (0 : ℂ) 1, inferInstance, inferInstance, inferInstance, inferInstance,
    hBdl, inferInstance, inferInstance, inferInstance, L, x₀,
    isFiberConvexLagrangian_half_norm_sq _, hL_cont, isFiberSuperlinearLagrangian_half_norm_sq _,
    exists_minimizer_minimalAction (isFiberConvexLagrangian_half_norm_sq _) hL_cont
      (isFiberSuperlinearLagrangian_half_norm_sq _) one_pos x₀ x₀,
    continuousOn_manifoldLaxOleinik (isFiberConvexLagrangian_half_norm_sq _) hL_cont
      (isFiberSuperlinearLagrangian_half_norm_sq _) continuous_const⟩

end Witnesses

end Dynamics

end
