/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Calibration
public import PaperLib.Dynamics.WeakKAM.Evolutive
public import PaperLib.Dynamics.WeakKAM.LagrangianHamiltonian
public import PaperLib.Dynamics.WeakKAM.MinimalAction
public import PaperLib.Dynamics.WeakKAM.Peierls
public import PaperLib.Dynamics.WeakKAM.Viscosity

import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Weak KAM Synthesis, Mañé's Potential, and Global Minimizing Curves

Develops the Weak KAM synthesis, Mañé's critical potential, and global minimizing curves on compact
finite-dimensional smooth Riemannian manifolds without boundary for continuous, fiberwise convex,
fiberwise superlinear Hamiltonians:
- synthesis of stationary viscosity subsolutions, domination subsolutions, backward infinite
  calibrated curves, Lax–Oleinik invariance, and Peierls barrier / Aubry compactness;
- Mañé's critical potential `Dynamics.manePotential` with subsolution domination, triangle
  inequality, Peierls domination, diagonal vanishing, Lipschitz continuity, and subsolution
  regularity;
- globally calibrated, semi-static, and static curves together with `Dynamics.projectedManeSet`
  and the inclusion `Dynamics.projectedAubrySet I H ⊆ Dynamics.projectedManeSet I H`.

## Main declarations

- `Dynamics.weakKam_calibration_subsolution`, `Dynamics.weakKam_subsolution_domination_iff`,
  `Dynamics.peierlsBarrier_triangle_and_aubry_compact`: Weak KAM synthesis theorems.
- `Dynamics.manePotential`, `Dynamics.manePotential_def`, `Dynamics.manePotential_apply`,
  `Dynamics.sub_le_manePotential_of_isStationaryHJSubsolution`,
  `Dynamics.manePotential_le_minimalAction_add`, `Dynamics.manePotential_triangle`,
  `Dynamics.manePotential_le_peierlsBarrier`, `Dynamics.manePotential_nonneg_self`,
  `Dynamics.manePotential_self_eq_zero`, `Dynamics.manePotential_lipschitzWith`,
  `Dynamics.continuous_manePotential`, `Dynamics.isStationaryHJSubsolution_manePotential`:
  Mañé's critical action potential and its regularity and domination properties.
- `Dynamics.IsGlobalCalibratedCurve`, `Dynamics.isGlobalCalibratedCurve_def`,
  `Dynamics.isGlobalCalibratedCurve_iff`, `Dynamics.IsSemiStaticCurve`,
  `Dynamics.isSemiStaticCurve_def`, `Dynamics.isSemiStaticCurve_iff`, `Dynamics.IsStaticCurve`,
  `Dynamics.isStaticCurve_def`, `Dynamics.isStaticCurve_iff`, `Dynamics.projectedManeSet`,
  `Dynamics.projectedManeSet_def`, `Dynamics.mem_projectedManeSet_iff`,
  `Dynamics.IsGlobalCalibratedCurve.isSemiStaticCurve`, `Dynamics.IsStaticCurve.isSemiStaticCurve`,
  `Dynamics.IsStaticCurve.isGlobalCalibratedCurve`, `Dynamics.IsStaticCurve.mem_projectedAubrySet`,
  `Dynamics.exists_isStaticCurve_of_mem_projectedAubrySet`,
  `Dynamics.projectedAubrySet_subset_projectedManeSet`, `Dynamics.projectedManeSet_nonempty`:
  global minimizing curves and the projected Mañé set.
-/

public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold NNReal

noncomputable section

namespace Dynamics

section Helpers

private lemma fenchelLagrangianBundle_props
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (fenchelLagrangianBundle I H) ∧
      IsFiberConvexLagrangian I (fenchelLagrangianBundle I H) ∧
      IsFiberSuperlinearLagrangian I (fenchelLagrangianBundle I H) :=
  ⟨continuous_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup⟩

private lemma minimalAction_le_curveAction_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsActionAdmissibleOn I L γ a b) :
    minimalAction I L (b - a) (γ a) (γ b) ≤ curveAction I L γ a b := by
  have hadm' := isActionAdmissibleOn_comp_add_right (a := 0) (b := b - a) (τ := a)
    (by simpa only [zero_add, sub_add_cancel] using hγ)
  have hact' : curveAction I L (fun s ↦ γ (s + a)) 0 (b - a) = curveAction I L γ a b := by
    simpa only [zero_add, sub_add_cancel] using curveAction_comp_add_right L γ 0 (b - a) a
  exact (minimalAction_le_curveAction hL_cont hL_sup (sub_nonneg.mpr hab) hadm'
    (by simp) (by simp [sub_add_cancel])).trans_eq hact'

private lemma lipschitzWith_of_one_side {α : Type*} [PseudoMetricSpace α] {f : α → ℝ}
    {K : ℝ≥0} (h : ∀ a b : α, f a - f b ≤ K * dist a b) : LipschitzWith K f :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, abs_le]; have h2 := h b a; rw [dist_comm] at h2; exact ⟨by linarith, h a b⟩

end Helpers

/-! ### Weak KAM calibration, domination, and Peierls synthesis -/

section WeakKAMSynthesis

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Weak KAM calibration and domination synthesis.** Unites the domination characterization of
critical viscosity subsolutions with both the backward-calibrated-curve and Lax–Oleinik
invariance characterizations of critical viscosity solutions. -/
theorem weakKam_calibration_subsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (u : M → ℝ) :
    (IsStationaryHJSubsolution I H (criticalValue I H) u ↔
        Continuous u ∧ ∀ a b : ℝ, a ≤ b → ∀ γ : ℝ → M,
          IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b →
            u (γ b) - u (γ a) ≤
              curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a)) ∧
      (IsStationaryHJSolution I H (criticalValue I H) u ↔
        IsStationaryHJSubsolution I H (criticalValue I H) u ∧ ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
          IsBackwardCalibratedCurve I (fenchelLagrangianBundle I H) (criticalValue I H) u γ) ∧
      (IsStationaryHJSolution I H (criticalValue I H) u ↔ Continuous u ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : M,
        manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + criticalValue I H * t = u x) :=
  ⟨isStationaryHJSubsolution_iff_domination hH_cont hH_conv hH_sup,
    isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve hH_cont hH_conv hH_sup,
    isStationaryHJSolution_iff_manifoldLaxOleinik hH_cont hH_conv hH_sup⟩

/-- **Subsolution–domination bundle equivalence.** For any energy level `c : ℝ`, stationary
viscosity subsolutions of `H (x, d_x u) = c` coincide with domination subsolutions for
`fenchelLagrangianBundle I H + c`. -/
theorem weakKam_subsolution_domination_iff
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (c : ℝ) (u : M → ℝ) :
    IsStationaryHJSubsolution I H c u ↔
      IsDominationSubsolution I (fenchelLagrangianBundle I H) c u :=
  isStationaryHJSubsolution_iff_isDominationSubsolution hH_cont hH_conv hH_sup

/-- **Peierls barrier and projected Aubry synthesis.** Collects the triangle inequality, diagonal
nonnegativity, non-emptiness and compactness of the projected Aubry set, and the Aubry comparison
principle. -/
theorem peierlsBarrier_triangle_and_aubry_compact [Nonempty M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    (∀ x y z : M, peierlsBarrier I H x z ≤ peierlsBarrier I H x y + peierlsBarrier I H y z) ∧
      (∀ x : M, 0 ≤ peierlsBarrier I H x x) ∧ (projectedAubrySet I H).Nonempty ∧
      IsCompact (projectedAubrySet I H) ∧
      (∀ {wSub wSup : M → ℝ}, IsStationaryHJSubsolution I H (criticalValue I H) wSub →
        IsStationaryHJSupersolution I H (criticalValue I H) wSup →
        (∀ x ∈ projectedAubrySet I H, wSub x ≤ wSup x) → ∀ x : M, wSub x ≤ wSup x) :=
  ⟨peierlsBarrier_triangle hH_cont hH_conv hH_sup,
    peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup,
    projectedAubrySet_nonempty hH_cont hH_conv hH_sup,
    isCompact_projectedAubrySet hH_cont hH_conv hH_sup,
    fun hwSub hwSup hle ↦ le_of_le_on_projectedAubrySet hH_cont hH_conv hH_sup hwSub hwSup hle⟩

end WeakKAMSynthesis

/-! ### Mañé's critical action potential -/

section ManePotentialDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- **Mañé's potential** $\phi_c(x, y) := \inf_{t > 0} (h_t(x, y) + c(H) t)$ at the critical
level $c(H) = \mathrm{criticalValue}\ I\ H$. -/
def manePotential (H : CotangentBundle I M → ℝ) (x y : M) : ℝ :=
  sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
    r = minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t}

lemma manePotential_def (H : CotangentBundle I M → ℝ) :
    manePotential I H = fun x y ↦ sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t} := by rfl

@[simp, grind =]
lemma manePotential_apply (H : CotangentBundle I M → ℝ) (x y : M) :
    manePotential I H x y = sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t} := by rfl

private lemma nonempty_manePotential_set (H : CotangentBundle I M → ℝ) (x y : M) :
    {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t}.Nonempty :=
  ⟨_, 1, one_pos, rfl⟩

end ManePotentialDefs

section ManePotentialProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma sub_le_minimalAction_add_critical
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    u y - u x ≤ minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨γ, hγ, h0, hgt, hmin⟩ := exists_minimizer_minimalAction hL_conv hL_cont hL_sup ht x y
  have hdom := hu.sub_le_curveAction_add hH_cont hH_conv hH_sup ht.le hγ
  rwa [h0, hgt, sub_zero, hmin] at hdom

/-- Every critical stationary viscosity subsolution `u` satisfies
`u y - u x ≤ manePotential I H x y`. -/
theorem sub_le_manePotential_of_isStationaryHJSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u) (x y : M) :
    u y - u x ≤ manePotential I H x y :=
  le_csInf (nonempty_manePotential_set I H x y) <| by
    rintro _ ⟨t, ht, rfl⟩; exact sub_le_minimalAction_add_critical hH_cont hH_conv hH_sup hu ht x y

/-- Upper bound on Mañé's potential by the normalized minimal action at any time `t > 0`. -/
theorem manePotential_le_minimalAction_add
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    manePotential I H x y ≤
      minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  refine csInf_le ⟨u y - u x, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩; exact sub_le_minimalAction_add_critical hH_cont hH_conv hH_sup hu.1 hs x y

/-- **Triangle inequality for Mañé's potential.** -/
theorem manePotential_triangle
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y z : M) :
    manePotential I H x z ≤ manePotential I H x y + manePotential I H y z := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  have h1 : ∀ s > (0 : ℝ), manePotential I H x z -
      (minimalAction I (fenchelLagrangianBundle I H) s y z + criticalValue I H * s) ≤
      manePotential I H x y := fun s hs ↦
    le_csInf (nonempty_manePotential_set I H x y) <| by
      rintro _ ⟨t, ht, rfl⟩
      linarith [manePotential_le_minimalAction_add hH_cont hH_conv hH_sup (add_pos ht hs) x z,
        minimalAction_add_le hL_cont hL_sup ht hs x z y]
  rw [← sub_le_iff_le_add', manePotential_apply (x := y) (y := z)]
  refine le_csInf (nonempty_manePotential_set I H y z) ?_
  rintro _ ⟨s, hs, rfl⟩; linarith [h1 s hs]

/-- Mañé's potential is pointwise bounded above by the Peierls barrier. -/
theorem manePotential_le_peierlsBarrier
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y : M) : manePotential I H x y ≤ peierlsBarrier I H x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfreq := frequently_lt_of_liminf_lt
    (isCoboundedUnder_ge_minimalAction_add_criticalValue hH_cont hH_conv hH_sup x y)
    (show Filter.liminf (fun t : ℝ ↦
        minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t) atTop <
        peierlsBarrier I H x y + ε by rw [← peierlsBarrier_apply]; linarith)
  obtain ⟨t, _, ht1⟩ := (hfreq.and_eventually (eventually_ge_atTop (1 : ℝ))).exists
  linarith [manePotential_le_minimalAction_add hH_cont hH_conv hH_sup (one_pos.trans_le ht1) x y]

/-- Nonnegativity of Mañé's potential on the diagonal: `0 ≤ manePotential I H x x`. -/
theorem manePotential_nonneg_self
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x : M) : 0 ≤ manePotential I H x x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  simpa using sub_le_manePotential_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu.1 x x

/-- Vanishing of Mañé's potential on the diagonal: `manePotential I H x x = 0`. -/
theorem manePotential_self_eq_zero
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x : M) : manePotential I H x x = 0 := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (manePotential_nonneg_self hH_cont hH_conv hH_sup x)
  let M₀ : ℝ := |fenchelLagrangianBundle I H (TotalSpace.mk' E x 0) + criticalValue I H| + 1
  have ht_pos : 0 < ε / M₀ := div_pos hε (by positivity)
  have h1 := manePotential_le_minimalAction_add hH_cont hH_conv hH_sup ht_pos x x
  have h2 := minimalAction_self_le hL_cont hL_sup ht_pos.le x
  have hmul : (ε / M₀) * (fenchelLagrangianBundle I H (TotalSpace.mk' E x 0) +
      criticalValue I H) ≤ (ε / M₀) * M₀ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by dsimp [M₀]; linarith)) ht_pos.le
  rw [div_mul_cancel₀ ε (by positivity)] at hmul; linarith

/-- Global Lipschitz continuity of Mañé's potential `manePotential I H` on `M × M`. -/
theorem manePotential_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ K : ℝ≥0, LipschitzWith K (Function.uncurry (manePotential I H)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, LipschitzWith.of_dist_le_mul fun p ↦ (hM.false p.1).elim⟩
  obtain ⟨z₁, _, hz₁⟩ := (isCompact_tangentBundle_norm_le (I := I) (M := M) 1).exists_isMaxOn
    ⟨TotalSpace.mk' E x₀ 0, by simp⟩ hL_cont.continuousOn
  let C₀ : ℝ := max (fenchelLagrangianBundle I H z₁ + criticalValue I H) 0
  have hbd : ∀ a b : M, manePotential I H a b ≤ C₀ * dist a b := fun a b ↦ by
    rcases eq_or_ne a b with rfl | hab
    · rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup a, dist_self, mul_zero]
    · have hdp : 0 < dist a b := dist_pos.mpr hab
      have hg := minimalAction_le_geodesic_bound hL_cont hL_sup hdp (x := a) (y := b)
        (M_L := fenchelLagrangianBundle I H z₁) fun z hz ↦ by
          rw [div_self hdp.ne'] at hz; exact hz₁ hz
      have hle := manePotential_le_minimalAction_add hH_cont hH_conv hH_sup hdp a b
      nlinarith [le_max_left (fenchelLagrangianBundle I H z₁ + criticalValue I H) 0]
  refine ⟨C₀.toNNReal + C₀.toNNReal, lipschitzWith_of_one_side fun p₁ p₂ ↦ ?_⟩
  have ht1 := manePotential_triangle hH_cont hH_conv hH_sup p₁.1 p₂.1 p₁.2
  have ht2 := manePotential_triangle hH_cont hH_conv hH_sup p₂.1 p₂.2 p₁.2
  have hC0 : 0 ≤ C₀ := le_max_right _ _
  have hd1 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist p₂.2 p₁.2 ≤ dist p₁ p₂ := by
    rw [Prod.dist_eq, dist_comm p₂.2 p₁.2]; exact le_max_right _ _
  change manePotential I H p₁.1 p₁.2 - manePotential I H p₂.1 p₂.2 ≤ _
  rw [NNReal.coe_add, Real.coe_toNNReal C₀ hC0, add_mul]
  linarith [hbd p₁.1 p₂.1, hbd p₂.2 p₁.2,
    mul_le_mul_of_nonneg_left hd1 hC0, mul_le_mul_of_nonneg_left hd2 hC0]

/-- Joint continuity of Mañé's potential `manePotential I H` on `M × M`. -/
theorem continuous_manePotential
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (Function.uncurry (manePotential I H)) :=
  let ⟨_, hK⟩ := manePotential_lipschitzWith hH_cont hH_conv hH_sup; hK.continuous

/-- For every fixed `y : M`, `x ↦ manePotential I H y x` is a stationary viscosity subsolution
at `criticalValue I H`. -/
theorem isStationaryHJSubsolution_manePotential
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (y : M) : IsStationaryHJSubsolution I H (criticalValue I H) (manePotential I H y) := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  refine isStationaryHJSubsolution_of_domination hH_cont hH_conv hH_sup
    ((continuous_manePotential hH_cont hH_conv hH_sup).comp (continuous_const.prodMk continuous_id))
    fun a b hab γ hγ ↦ ?_
  rcases hab.eq_or_lt with rfl | hlt
  · simp [curveAction_apply]
  linarith [manePotential_triangle hH_cont hH_conv hH_sup y (γ a) (γ b),
    manePotential_le_minimalAction_add hH_cont hH_conv hH_sup (sub_pos.mpr hlt) (γ a) (γ b),
    minimalAction_le_curveAction_of_le hL_cont hL_sup hlt.le hγ]

end ManePotentialProperties

/-! ### Global calibrated, semi-static, and static curves; projected Mañé set -/

section GlobalCurvesDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- A curve `γ : ℝ → M` is **globally `u`-calibrated for `L + c`** if it is `u`-calibrated on
every compact interval `[a, b]` (`a ≤ b`). -/
def IsGlobalCalibratedCurve (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) (γ : ℝ → M) : Prop :=
  ∀ a b : ℝ, a ≤ b → IsCalibratedCurveOn I L c u γ a b

lemma isGlobalCalibratedCurve_def (L : TangentBundle I M → ℝ) (c : ℝ) (u : M → ℝ) (γ : ℝ → M) :
    IsGlobalCalibratedCurve I L c u γ =
      (∀ a b : ℝ, a ≤ b → IsCalibratedCurveOn I L c u γ a b) := by rfl

/-- A curve `γ : ℝ → M` is **semi-static** if on every `[a, b]` (`a ≤ b`), `γ` is admissible
and `curveAction I L γ a b + c(H) * (b - a) = manePotential I H (γ a) (γ b)`. -/
def IsSemiStaticCurve (H : CotangentBundle I M → ℝ) (γ : ℝ → M) : Prop :=
  ∀ a b : ℝ, a ≤ b → IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b ∧
    curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a) =
      manePotential I H (γ a) (γ b)

lemma isSemiStaticCurve_def (H : CotangentBundle I M → ℝ) (γ : ℝ → M) :
    IsSemiStaticCurve I H γ = (∀ a b : ℝ, a ≤ b →
      IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b ∧
        curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a) =
          manePotential I H (γ a) (γ b)) := by rfl

/-- A curve `γ : ℝ → M` is **static** if on every `[a, b]` (`a ≤ b`), `γ` is admissible and
`curveAction I L γ a b + c(H) * (b - a) = -manePotential I H (γ b) (γ a)`. -/
def IsStaticCurve (H : CotangentBundle I M → ℝ) (γ : ℝ → M) : Prop :=
  ∀ a b : ℝ, a ≤ b → IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b ∧
    curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a) =
      -manePotential I H (γ b) (γ a)

lemma isStaticCurve_def (H : CotangentBundle I M → ℝ) (γ : ℝ → M) :
    IsStaticCurve I H γ = (∀ a b : ℝ, a ≤ b →
      IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b ∧
        curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a) =
          -manePotential I H (γ b) (γ a)) := by rfl

/-- The **projected Mañé set** $\mathcal{N}_L \subseteq M$, basepoints of semi-static curves. -/
def projectedManeSet (H : CotangentBundle I M → ℝ) : Set M :=
  {x : M | ∃ γ : ℝ → M, IsSemiStaticCurve I H γ ∧ γ 0 = x}

lemma projectedManeSet_def (H : CotangentBundle I M → ℝ) :
    projectedManeSet I H = {x : M | ∃ γ : ℝ → M, IsSemiStaticCurve I H γ ∧ γ 0 = x} := by rfl

variable {I}

@[simp, grind =]
lemma isGlobalCalibratedCurve_iff {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M} :
    IsGlobalCalibratedCurve I L c u γ ↔
      ∀ a b : ℝ, a ≤ b → IsCalibratedCurveOn I L c u γ a b := Iff.rfl

@[simp, grind =]
lemma isSemiStaticCurve_iff {H : CotangentBundle I M → ℝ} {γ : ℝ → M} :
    IsSemiStaticCurve I H γ ↔ ∀ a b : ℝ, a ≤ b →
      IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b ∧
        curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a) =
          manePotential I H (γ a) (γ b) := Iff.rfl

@[simp, grind =]
lemma isStaticCurve_iff {H : CotangentBundle I M → ℝ} {γ : ℝ → M} :
    IsStaticCurve I H γ ↔ ∀ a b : ℝ, a ≤ b →
      IsActionAdmissibleOn I (fenchelLagrangianBundle I H) γ a b ∧
        curveAction I (fenchelLagrangianBundle I H) γ a b + criticalValue I H * (b - a) =
          -manePotential I H (γ b) (γ a) := Iff.rfl

@[simp, grind =]
lemma mem_projectedManeSet_iff {H : CotangentBundle I M → ℝ} {x : M} :
    x ∈ projectedManeSet I H ↔ ∃ γ : ℝ → M, IsSemiStaticCurve I H γ ∧ γ 0 = x := Iff.rfl

end GlobalCurvesDefs

section GlobalCurvesProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Any curve globally calibrated by a critical viscosity subsolution is semi-static. -/
theorem IsGlobalCalibratedCurve.isSemiStaticCurve
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u) {γ : ℝ → M}
    (hγ : IsGlobalCalibratedCurve I (fenchelLagrangianBundle I H) (criticalValue I H) u γ) :
    IsSemiStaticCurve I H γ := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  intro a b hab; have hcal := hγ a b hab; refine ⟨hcal.admissible, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup]; simp [curveAction_apply]
  linarith [sub_le_manePotential_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu (γ a) (γ b),
    manePotential_le_minimalAction_add hH_cont hH_conv hH_sup (sub_pos.mpr hlt) (γ a) (γ b),
    minimalAction_le_curveAction_of_le hL_cont hL_sup hlt.le hcal.admissible, hcal.action_eq]

/-- Every static curve is semi-static. -/
theorem IsStaticCurve.isSemiStaticCurve
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {γ : ℝ → M} (hγ : IsStaticCurve I H γ) : IsSemiStaticCurve I H γ := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  intro a b hab; obtain ⟨hadm, hstat⟩ := hγ a b hab; refine ⟨hadm, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup]; simp [curveAction_apply]
  have htri := manePotential_triangle hH_cont hH_conv hH_sup (γ a) (γ b) (γ a)
  rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup] at htri
  linarith [manePotential_le_minimalAction_add hH_cont hH_conv hH_sup (sub_pos.mpr hlt) (γ a) (γ b),
    minimalAction_le_curveAction_of_le hL_cont hL_sup hlt.le hadm]

/-- Every static curve is globally calibrated by every critical viscosity subsolution. -/
theorem IsStaticCurve.isGlobalCalibratedCurve
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {γ : ℝ → M} (hγ : IsStaticCurve I H γ)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u) :
    IsGlobalCalibratedCurve I (fenchelLagrangianBundle I H) (criticalValue I H) u γ := by
  intro a b hab; obtain ⟨hadm, hstat⟩ := hγ a b hab
  refine ⟨hadm, le_antisymm (hu.sub_le_curveAction_add hH_cont hH_conv hH_sup hab hadm) ?_⟩
  linarith [sub_le_manePotential_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu (γ b) (γ a)]

/-- Every point on a static curve belongs to `projectedAubrySet I H`. -/
theorem IsStaticCurve.mem_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {γ : ℝ → M} (hγ : IsStaticCurve I H γ) (t : ℝ) : γ t ∈ projectedAubrySet I H := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup (γ t))
  rw [peierlsBarrier_apply, Filter.liminf_eq]; refine csSup_le ?_ fun b hb ↦ ?_
  · obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
    exact ⟨-C, eventually_atTop.mpr ⟨1, fun r hr ↦ (abs_le.mp (hC r hr (γ t) (γ t))).1⟩⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hb
  let T : ℝ := max T₀ 1; have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨hadm1, hstat1⟩ := hγ t (t + T) (by linarith)
  obtain ⟨_, ⟨s, hs_pos, rfl⟩, hs_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_manePotential_set I H (γ (t + T)) (γ t))
      (show sInf _ < manePotential I H (γ (t + T)) (γ t) + ε by
        rw [← manePotential_apply]; linarith)
  have hmin_add := minimalAction_add_le hL_cont hL_sup hT_pos hs_pos (γ t) (γ t) (γ (t + T))
  have hmin_1 := minimalAction_le_curveAction_of_le hL_cont hL_sup (by linarith) hadm1
  have hb_le := hT₀ (T + s) (by linarith [le_max_left T₀ 1])
  rw [add_sub_cancel_left] at hstat1 hmin_1; linarith

private lemma exists_diagonal_tendstoUniformlyOn
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    (γ_seq : ℕ → ℝ → M) (B_bd : ℕ → ℝ)
    (hadm : ∀ k n : ℕ, k ≤ n → IsActionAdmissibleOn I L (γ_seq n) (-(k : ℝ)) k)
    (hbd : ∀ k n : ℕ, k ≤ n → curveAction I L (γ_seq n) (-(k : ℝ)) k ≤ B_bd k) :
    ∃ (diag : ℕ → ℕ) (γ : ℝ → M), StrictMono diag ∧ (∀ k m, k ≤ diag (k + m)) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun m ↦ γ_seq (diag (k + m))) γ atTop (Icc (-(k : ℝ)) k)) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun k φ ↦ StrictMono φ ∧ (∀ m, k ≤ φ m) ∧
    ∃ g : ℝ → M, TendstoUniformlyOn (fun m ↦ γ_seq (φ m)) g atTop (Icc (-(k : ℝ)) k)
  have h0 : ∃ φ, P 0 φ := by
    obtain ⟨ψ, hψ, g, -, hg⟩ := exists_tendstoUniformlyOn_of_curveAction_le hL_cont hL_sup
      (by norm_num : (-(0 : ℕ) : ℝ) ≤ (0 : ℕ))
      (fun m ↦ hadm 0 m (Nat.zero_le m)) (fun m ↦ hbd 0 m (Nat.zero_le m))
    exact ⟨ψ, hψ, fun _ ↦ Nat.zero_le _, g, hg⟩
  have hstep : ∀ k φ, P k φ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ P (k + 1) (φ ∘ ρ) :=
    fun k φ ⟨hφ_m, hφ_ge, _⟩ ↦ by
      have hge : ∀ m, k + 1 ≤ φ (m + 1) :=
        fun m ↦ Nat.succ_le_of_lt (lt_of_le_of_lt (hφ_ge 0) (hφ_m (Nat.succ_pos m)))
      obtain ⟨ρ₀, hρ₀, g, -, hg⟩ := exists_tendstoUniformlyOn_of_curveAction_le hL_cont hL_sup
        (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        (fun m ↦ hadm (k + 1) (φ (m + 1)) (hge m)) (fun m ↦ hbd (k + 1) (φ (m + 1)) (hge m))
      exact ⟨fun m ↦ ρ₀ m + 1, hρ₀.add_const 1, hφ_m.comp (hρ₀.add_const 1),
        fun m ↦ hge (ρ₀ m), g, hg⟩
  let recSeq : ∀ k : ℕ, {φ : ℕ → ℕ // P k φ} := Nat.rec ⟨h0.choose, h0.choose_spec⟩
    fun k prev ↦ ⟨prev.1 ∘ (hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec.2⟩
  have hlink : ∀ k d : ℕ, ∃ ι : ℕ → ℕ, StrictMono ι ∧ (recSeq (k + d)).1 = (recSeq k).1 ∘ ι := by
    intro k d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ι, hι, hcomp⟩ := ih; let s := hstep (k + d) (recSeq (k + d)).1 (recSeq (k + d)).2
      exact ⟨ι ∘ s.choose, hι.comp s.choose_spec.1, congrArg (· ∘ s.choose) hcomp⟩
  let diag : ℕ → ℕ := fun n ↦ (recSeq n).1 n
  have hdiag_strict : StrictMono diag := strictMono_nat_of_lt_succ fun n ↦ (recSeq n).2.1
    ((Nat.lt_succ_self n).trans_le
      ((hstep n (recSeq n).1 (recSeq n).2).choose_spec.1.id_le (n + 1)))
  have hdiag_ge : ∀ k m, k ≤ diag (k + m) := fun k m ↦ by
    change k ≤ (recSeq (k + m)).1 (k + m); rw [(hlink k m).choose_spec.2]; exact (recSeq k).2.2.1 _
  have hdiag_unif : ∀ k : ℕ, ∃ g : ℝ → M,
      TendstoUniformlyOn (fun m ↦ γ_seq (diag (k + m))) g atTop (Icc (-(k : ℝ)) k) := fun k ↦ by
    obtain ⟨g, hg⟩ := (recSeq k).2.2.2; let ι : ℕ → ℕ := fun m ↦ (hlink k m).choose (k + m)
    have hι_eq : ∀ m, diag (k + m) = (recSeq k).1 (ι m) := fun m ↦ by
      change (recSeq (k + m)).1 (k + m) = _; rw [(hlink k m).choose_spec.2]; rfl
    have hι_strict : StrictMono ι := fun a b hab ↦
      (recSeq k).2.1.lt_iff_lt.mp (by rw [← hι_eq a, ← hι_eq b]; exact hdiag_strict (by omega))
    refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hg ε hε)
    exact eventually_atTop.mpr
      ⟨N, fun m hm s hs ↦ hι_eq m ▸ hN (ι m) (hm.trans (hι_strict.id_le m)) s hs⟩
  choose g_lim hg_lim using hdiag_unif
  have hg_compat : ∀ k₁ k₂ : ℕ, ∀ s ∈ Icc (-(k₁ : ℝ)) k₁, s ∈ Icc (-(k₂ : ℝ)) k₂ →
      g_lim k₁ s = g_lim k₂ s := fun k₁ k₂ s hs₁ hs₂ ↦ tendsto_nhds_unique
    (show Tendsto (fun m ↦ γ_seq (diag (k₁ + k₂ + m)) s) atTop (𝓝 (g_lim k₁ s)) from
      (((hg_lim k₁).tendsto_at hs₁).comp (tendsto_add_atTop_nat k₂)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; congr 2; omega)
    (show Tendsto (fun m ↦ γ_seq (diag (k₁ + k₂ + m)) s) atTop (𝓝 (g_lim k₂ s)) from
      (((hg_lim k₂).tendsto_at hs₂).comp (tendsto_add_atTop_nat k₁)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; congr 2; omega)
  let γ : ℝ → M := fun s ↦ g_lim (Nat.ceil |s|) s
  refine ⟨diag, γ, hdiag_strict, hdiag_ge, fun k ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.1 (hg_lim k) ε hε)
  exact eventually_atTop.mpr ⟨N, fun m hm s hs ↦ by
    simpa [γ, hg_compat (Nat.ceil |s|) k s (abs_le.mp (Nat.le_ceil |s|)) hs] using hN m hm s hs⟩

/-- Every point `x₀ ∈ projectedAubrySet I H` lies on a static curve `γ : ℝ → M` with
`γ 0 = x₀`. -/
theorem exists_isStaticCurve_of_mem_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {x₀ : M} (hx₀ : x₀ ∈ projectedAubrySet I H) :
    ∃ γ : ℝ → M, IsStaticCurve I H γ ∧ γ 0 = x₀ := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  set c := criticalValue I H; set L := fenchelLagrangianBundle I H
  have hex_t : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) + 1 ≤ t ∧
      minimalAction I L t x₀ x₀ + c * t < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hfreq := frequently_lt_of_liminf_lt
      (isCoboundedUnder_ge_minimalAction_add_criticalValue hH_cont hH_conv hH_sup x₀ x₀)
      (show Filter.liminf (fun t : ℝ ↦ minimalAction I L t x₀ x₀ + c * t) atTop <
          1 / ((n : ℝ) + 1) by
            rw [← peierlsBarrier_apply, mem_projectedAubrySet_iff.mp hx₀]; positivity)
    obtain ⟨t, ht1, ht2⟩ := (hfreq.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
    exact ⟨t, ht2, ht1⟩
  choose t_seq ht_ge ht_lt using hex_t
  have ht_pos : ∀ n : ℕ, 0 < t_seq n :=
    fun n ↦ by linarith [ht_ge n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  choose σ_seq hσ_adm hσ0 hσt hσ_min using fun n : ℕ ↦
    exists_minimizer_minimalAction hL_conv hL_cont hL_sup (ht_pos n) x₀ x₀
  let γ_seq : ℕ → ℝ → M := fun n s ↦ if s ≤ 0 then σ_seq n (s + t_seq n) else σ_seq n s
  have hsh_adm : ∀ n : ℕ, IsActionAdmissibleOn I L (fun s ↦ σ_seq n (s + t_seq n)) (-t_seq n) 0 :=
    fun n ↦ isActionAdmissibleOn_comp_add_right (by simpa [neg_add_cancel] using hσ_adm n)
  have hγ_adm : ∀ (n : ℕ) {a b : ℝ}, -t_seq n ≤ a → a ≤ b → b ≤ t_seq n →
      IsActionAdmissibleOn I L (γ_seq n) a b := fun n a b ha hab hb ↦
    isActionAdmissibleOn_mono (isActionAdmissibleOn_piecewise (neg_nonpos.mpr (ht_pos n).le)
      (ht_pos n).le (hsh_adm n) (hσ_adm n) (by simp [hσt n, hσ0 n]))
      (by rw [uIcc_of_le hab, uIcc_of_le (by linarith [ht_pos n])]; exact Icc_subset_Icc ha hb)
  have hγ_total : ∀ n : ℕ,
      curveAction I L (γ_seq n) (-t_seq n) (t_seq n) + c * (2 * t_seq n) < 2 / ((n : ℝ) + 1) :=
    fun n ↦ by
      have hp := curveAction_piecewise (neg_nonpos.mpr (ht_pos n).le) (ht_pos n).le
        (hsh_adm n) (hσ_adm n) (by simp [hσt n, hσ0 n])
      have hsh := curveAction_comp_add_right L (σ_seq n) (-t_seq n) 0 (t_seq n)
      rw [neg_add_cancel, zero_add] at hsh; change curveAction I L (γ_seq n) _ _ = _ at hp
      rw [hp, hsh, hσ_min n]
      have hmul : minimalAction I L (t_seq n) x₀ x₀ + minimalAction I L (t_seq n) x₀ x₀ +
          c * (2 * t_seq n) = 2 * (minimalAction I L (t_seq n) x₀ x₀ + c * t_seq n) := by ring
      rw [hmul]; linarith [ht_lt n, show (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring]
  have hmp_seg : ∀ (n : ℕ) {a b : ℝ}, -t_seq n ≤ a → a ≤ b → b ≤ t_seq n →
      manePotential I H (γ_seq n a) (γ_seq n b) ≤ curveAction I L (γ_seq n) a b + c * (b - a) :=
    fun n a b ha hab hb ↦ by
      rcases hab.eq_or_lt with rfl | hlt
      · rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup]; simp [curveAction_apply]
      · linarith [manePotential_le_minimalAction_add hH_cont hH_conv hH_sup
            (sub_pos.mpr hlt) (γ_seq n a) (γ_seq n b),
          minimalAction_le_curveAction_of_le hL_cont hL_sup hlt.le (hγ_adm n ha hab hb)]
  have hγ_sub_le : ∀ (n : ℕ) {a b : ℝ}, -t_seq n ≤ a → a ≤ b → b ≤ t_seq n →
      curveAction I L (γ_seq n) a b + c * (b - a) ≤
        -manePotential I H (γ_seq n b) (γ_seq n a) + 2 / ((n : ℝ) + 1) := fun n a b ha hab hb ↦ by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hγ_adm n le_rfl ha (hab.trans hb)).2 (hγ_adm n ha hab hb).2
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      ((hγ_adm n le_rfl ha (hab.trans hb)).2.trans (hγ_adm n ha hab hb).2)
      (hγ_adm n (ha.trans hab) hb le_rfl).2
    rw [← curveAction_apply, ← curveAction_apply, ← curveAction_apply] at h12 h123
    have hγ_neg : γ_seq n (-t_seq n) = x₀ := by simp [γ_seq, neg_nonpos.mpr (ht_pos n).le, hσ0 n]
    have hγ_pos : γ_seq n (t_seq n) = x₀ := by simp [γ_seq, (ht_pos n).not_ge, hσt n]
    have hmp1 := hmp_seg n le_rfl ha (hab.trans hb); rw [hγ_neg] at hmp1
    have hmp2 := hmp_seg n (ha.trans hab) hb le_rfl; rw [hγ_pos] at hmp2
    linarith [manePotential_triangle hH_cont hH_conv hH_sup (γ_seq n b) x₀ (γ_seq n a), hγ_total n]
  obtain ⟨B_mp, hB_mp⟩ := (isCompact_univ (X := M × M)).bddAbove_image
    (continuous_manePotential hH_cont hH_conv hH_sup).norm.continuousOn
  have hact_bd : ∀ {n : ℕ} {a b : ℝ}, -t_seq n ≤ a → a ≤ b → b ≤ t_seq n →
      curveAction I L (γ_seq n) a b ≤ max B_mp 0 + |c| * (b - a) + 2 := fun {n a b} ha hab hb ↦ by
    have hsub := hγ_sub_le n ha hab hb
    have hmp_norm := hB_mp ⟨(γ_seq n b, γ_seq n a), mem_univ _, rfl⟩
    dsimp only [Function.uncurry] at hmp_norm; rw [Real.norm_eq_abs] at hmp_norm
    have hdiv2 : 2 / ((n : ℝ) + 1) ≤ 2 :=
      div_le_self zero_le_two (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hc_abs : -(c * (b - a)) ≤ |c| * (b - a) :=
      (neg_le_abs _).trans_eq (by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)])
    linarith [(abs_le.mp hmp_norm).1, le_max_left B_mp 0]
  obtain ⟨diag, γ, hdiag_strict, hdiag_ge, hg_lim⟩ := exists_diagonal_tendstoUniformlyOn
    hL_cont hL_sup γ_seq (fun k ↦ max B_mp 0 + |c| * (2 * (k : ℝ)) + 2)
    (fun k n hkn ↦ hγ_adm n (by have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn; linarith [ht_ge n])
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (by have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn; linarith [ht_ge n]))
    fun k n hkn ↦ by
      have hk1 : (k : ℝ) ≤ t_seq n := by
        have : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn; linarith [ht_ge n]
      simpa [show (k : ℝ) - -(k : ℝ) = 2 * (k : ℝ) by ring] using
        hact_bd (neg_le_neg hk1) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hk1
  have hγ0 : γ 0 = x₀ := tendsto_nhds_unique
    ((hg_lim 0).tendsto_at (by simp : (0 : ℝ) ∈ Icc (-(0 : ℕ) : ℝ) (0 : ℕ)) |>.congr fun m ↦ by
      simp only [γ_seq, zero_add, le_refl, ↓reduceIte]; exact hσt (diag m)) tendsto_const_nhds
  refine ⟨γ, fun a b hab ↦ ?_, hγ0⟩
  let k : ℕ := Nat.ceil (max |a| |b|)
  have ha_k := abs_le.mp ((le_max_left |a| |b|).trans (Nat.le_ceil _))
  have hb_k := abs_le.mp ((le_max_right |a| |b|).trans (Nat.le_ceil _))
  have hunif_ab : TendstoUniformlyOn (fun m ↦ γ_seq (diag (k + m))) γ atTop (Icc a b) :=
    (hg_lim k).mono (Icc_subset_Icc ha_k.1 hb_k.2)
  have hdiag_t_ge : ∀ m, (k : ℝ) ≤ t_seq (diag (k + m)) := fun m ↦ by
    have h1 : (k : ℝ) ≤ diag (k + m) := Nat.cast_le.mpr (hdiag_ge k m)
    linarith [ht_ge (diag (k + m))]
  have hadm_m : ∀ m, IsActionAdmissibleOn I L (γ_seq (diag (k + m))) a b := fun m ↦
    hγ_adm (diag (k + m)) (by linarith [hdiag_t_ge m, ha_k.1]) hab
      (by linarith [hdiag_t_ge m, hb_k.2])
  have hadm_γ : IsActionAdmissibleOn I L γ a b :=
    (isActionAdmissibleOn_and_curveAction_le_of_tendstoUniformlyOn hL_conv hL_cont hL_sup hab
      hadm_m (C := max B_mp 0 + |c| * (b - a) + 2)
      (fun m ↦ hact_bd (by linarith [hdiag_t_ge m, ha_k.1]) hab
        (by linarith [hdiag_t_ge m, hb_k.2])) hunif_ab).1
  refine ⟨hadm_γ, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hdiag_top : Tendsto (fun m ↦ (diag (k + m) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (hdiag_strict.tendsto_atTop.comp
        (tendsto_add_atTop_nat k))).congr fun m ↦ by
          dsimp only [Function.comp_apply]; rw [Nat.add_comm]
    have hmp_lim : Tendsto (fun m ↦ -manePotential I H (γ_seq (diag (k + m)) b)
        (γ_seq (diag (k + m)) a) + 2 / ((diag (k + m) : ℝ) + 1)) atTop
        (𝓝 (-manePotential I H (γ b) (γ a) + 0)) :=
      (((continuous_manePotential hH_cont hH_conv hH_sup).continuousAt.tendsto.comp
        ((hunif_ab.tendsto_at (right_mem_Icc.mpr hab)).prodMk_nhds
          (hunif_ab.tendsto_at (left_mem_Icc.mpr hab)))).neg).add
        (tendsto_const_nhds.div_atTop (hdiag_top.atTop_add tendsto_const_nhds))
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hmp_lim ε hε)
    have hunif_tail : TendstoUniformlyOn (fun m ↦ γ_seq (diag (k + (m + M₀)))) γ atTop (Icc a b) :=
      Metric.tendstoUniformlyOn_iff.2 fun ε' hε' ↦
        let ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif_ab ε' hε')
        eventually_atTop.2 ⟨N, fun m hm s hs ↦ hN (m + M₀) (by omega) s hs⟩
    have hle_tail : ∀ m, curveAction I L (γ_seq (diag (k + (m + M₀)))) a b ≤
        -manePotential I H (γ b) (γ a) - c * (b - a) + ε := fun m ↦ by
      have h1 := hγ_sub_le (diag (k + (m + M₀)))
        (by linarith [hdiag_t_ge (m + M₀), ha_k.1]) hab (by linarith [hdiag_t_ge (m + M₀), hb_k.2])
      have h2 := hM₀ (m + M₀) (Nat.le_add_left M₀ m); rw [Real.dist_eq, add_zero] at h2
      linarith [(abs_lt.mp h2).2]
    linarith [(isActionAdmissibleOn_and_curveAction_le_of_tendstoUniformlyOn
      hL_conv hL_cont hL_sup hab (fun m ↦ hadm_m (m + M₀)) hle_tail hunif_tail).2]
  · rcases hab.eq_or_lt with rfl | hlt
    · rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup]; simp [curveAction_apply]
    · have htri := manePotential_triangle hH_cont hH_conv hH_sup (γ a) (γ b) (γ a)
      rw [manePotential_self_eq_zero hH_cont hH_conv hH_sup] at htri
      linarith [manePotential_le_minimalAction_add hH_cont hH_conv hH_sup
          (sub_pos.mpr hlt) (γ a) (γ b),
        minimalAction_le_curveAction_of_le hL_cont hL_sup hlt.le hadm_γ]

/-- Every point of the projected Aubry set belongs to the projected Mañé set. -/
theorem projectedAubrySet_subset_projectedManeSet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    projectedAubrySet I H ⊆ projectedManeSet I H := fun _ hx ↦
  let ⟨γ, hstat, hγ0⟩ := exists_isStaticCurve_of_mem_projectedAubrySet hH_cont hH_conv hH_sup hx
  ⟨γ, hstat.isSemiStaticCurve hH_cont hH_conv hH_sup, hγ0⟩

/-- On a nonempty compact manifold, the projected Mañé set `projectedManeSet I H` is nonempty. -/
theorem projectedManeSet_nonempty [Nonempty M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    (projectedManeSet I H).Nonempty :=
  let ⟨x, hx⟩ := projectedAubrySet_nonempty hH_cont hH_conv hH_sup
  ⟨x, projectedAubrySet_subset_projectedManeSet hH_cont hH_conv hH_sup hx⟩

end GlobalCurvesProperties

end Dynamics

end
