/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.FirstOrder.BregmanIteration

import PaperLib.Analysis.ODE.FilippovSignum
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Continuous-Time Subgradient Differential Inclusions and Asymptotic Convergence

This module develops autonomous continuous-time subgradient differential inclusions
`y'(t) ∈ -k₀ • ∂φ(y(t))` on real inner product and finite-dimensional Hilbert spaces, reusing
`Optimization.hilbertSubdiff` and `ODE.IsDiffInclusionSol` under standard Lean axioms:

1. **Convex subdifferential regularity & conservative fields**: for `ConvexOn ℝ Set.univ φ` on a
   finite-dimensional real inner product space, `hilbertSubdiff φ` has nonempty compact convex
   values, closed graph, local boundedness (`ODE.IsMarchaudMap`), local Lipschitz continuity on
   balls, and forms a conservative set-valued field
   (`ODE.IsConservativeField φ (hilbertSubdiff φ)`).
2. **Subgradient inclusion solutions, contraction, and uniqueness**
   (`Optimization.IsSubgradientFlowSolOn`, `Optimization.IsSubgradientFlowSol`): finite-horizon and
   global solutions, an a.e. selector constructor, contraction `‖y₁ t - y₂ t‖ ≤ ‖y₁ 0 - y₂ 0‖` for
   `0 ≤ k₀`, and forward trajectory uniqueness.
3. **Set-valued lower Lie derivative and Cortés descent** (`Optimization.subgradLowerLieSet`):
   nonemptiness, boundedness above by `0`, `sSup = 0 ↔ 0 ∈ hilbertSubdiff φ y`, exact integral
   identity `φ (y t) - φ (y s) = ∫ u in s..t, sSup (subgradLowerLieSet φ k₀ (y u))`, energy
   dissipation `-k₀ * ∫ u in s..t, ‖ζ u‖ ^ 2`, monotonicity of `φ ∘ y`, strict descent away from
   `{z | 0 ∈ hilbertSubdiff φ z}`, and `limsup_{t → ∞} sSup (...) = 0` when `BddBelow (range φ)`.
4. **Fejér monotonicity, `O(1/t)` rate, and Brézis–Bruck convergence**: distance antitonicity
   toward global minimizers, integrated suboptimality bound, `O(1/t)` objective decay, and state
   convergence `y t → yBar` with `0 ∈ hilbertSubdiff φ yBar` whenever `{z | 0 ∈ ∂φ(z)}.Nonempty`.
5. **Non-vacuity and sharpness witnesses**: quadratic flow convergence to `0` and the runaway
   exponential counterexample `φ x = exp (x 0)`, `y t = -log (1 + t)` on `EuclideanSpace ℝ (Fin 1)`.

## References

- H. Brézis, *Opérateurs maximaux monotones et semi-groupes de contractions dans les espaces de
  Hilbert*, North-Holland, 1973.
- R. E. Bruck, *Asymptotic convergence of nonlinear contraction semigroups in Hilbert space*,
  J. Funct. Anal. 18 (1975), 15–26.
- F. H. Clarke, Yu. S. Ledyaev, R. J. Stern, and P. R. Wolenski, *Nonsmooth Analysis and Control
  Theory*, Graduate Texts in Mathematics 178, Springer, 1998.
- J. Cortés, *Discontinuous dynamical systems*, IEEE Control Systems Magazine 28 (2008), 36–73.

## Main declarations

- `Optimization.nonempty_hilbertSubdiff_of_convexOn_univ`,
  `Optimization.isCompact_hilbertSubdiff_of_convexOn_univ`,
  `Optimization.isMarchaudMap_hilbertSubdiff_of_convexOn_univ`,
  `Optimization.exists_lipschitzOnWith_ball_of_convexOn_univ`,
  `Optimization.isConservativeField_hilbertSubdiff_of_convexOn_univ`.
- `Optimization.IsSubgradientFlowSolOn`, `Optimization.IsSubgradientFlowSol`,
  `Optimization.isSubgradientFlowSol_of_ae_selector`,
  `Optimization.norm_sub_le_of_isSubgradientFlowSolOn`,
  `Optimization.eq_of_isSubgradientFlowSolOn`, `Optimization.eq_of_isSubgradientFlowSol`.
- `Optimization.subgradLowerLieSet`, `Optimization.sSup_subgradLowerLieSet_nonpos`,
  `Optimization.sSup_subgradLowerLieSet_lt_zero_of_zero_notMem`,
  `Optimization.sSup_subgradLowerLieSet_eq_zero_iff`,
  `Optimization.obj_sub_eq_integral_sSup_subgradLowerLieSet`,
  `Optimization.obj_sub_le_integral_sSup_subgradLowerLieSet`,
  `Optimization.obj_sub_eq_neg_mul_integral_norm_sq`,
  `Optimization.antitoneOn_of_isSubgradientFlowSol`,
  `Optimization.strict_descent_of_zero_notMem_hilbertSubdiff`,
  `Optimization.limsup_sSup_subgradLowerLieSet_eq_zero_of_bddBelow`.
- `Optimization.antitoneOn_norm_sub_of_zero_mem_hilbertSubdiff`,
  `Optimization.mul_integral_obj_sub_le_of_continuous`,
  `Optimization.mul_integral_obj_sub_le_of_convexOn_univ`,
  `Optimization.obj_sub_le_div_time_of_isSubgradientFlowSol`,
  `Optimization.tendsto_obj_of_zero_mem_hilbertSubdiff`,
  `Optimization.exists_tendsto_zero_mem_hilbertSubdiff_of_isSubgradientFlowSol`,
  `Optimization.tendsto_infDist_zero_mem_hilbertSubdiff`.
- `Optimization.exists_isSubgradientFlowSol_quad_fin_one`,
  `Optimization.subgradientFlow_exp_sharpness_fin_one`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Optimization

/-! ### 1. Local Lipschitz continuity, Marchaud property, and conservative field -/

section FiniteDimConvexRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma convex_epigraph_coe_of_convexOn_univ {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : H × ℝ | (φ p.1 : EReal) ≤ p.2} := by
  simpa using TauCeti.convexOn_iff_convex_epigraph_ite.mp hφ

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma mem_interior_coe_ne_top (φ : H → ℝ) (x : H) :
    x ∈ interior {z : H | (φ z : EReal) ≠ ⊤} := by simp [EReal.coe_ne_top]

private lemma continuous_of_convexOn_univ {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Continuous φ :=
  continuousOn_univ.mp (hφ.continuousOn isOpen_univ)

/-- On a finite-dimensional real inner product space, every globally finite convex function `φ`
has nonempty Hilbert subdifferential at every point. -/
theorem nonempty_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x : H) : (hilbertSubdiff φ x).Nonempty := by
  rw [hilbertSubdiff_def]
  exact TauCeti.nonempty_subdifferential_of_mem_interior
    (convex_epigraph_coe_of_convexOn_univ hφ) (fun z ↦ EReal.coe_ne_bot (φ z))
    (mem_interior_coe_ne_top φ x)

/-- On a finite-dimensional real inner product space, every Hilbert subdifferential
`hilbertSubdiff φ x` of a globally finite convex function `φ` is compact. -/
theorem isCompact_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x : H) : IsCompact (hilbertSubdiff φ x) := by
  rw [hilbertSubdiff_def, ← TauCeti.subgradientImage_singleton]
  exact TauCeti.isCompact_subgradientImage (convex_epigraph_coe_of_convexOn_univ hφ)
    (fun z ↦ EReal.coe_ne_bot (φ z)) isCompact_singleton (fun z _ ↦ mem_interior_coe_ne_top φ z)

/-- On a finite-dimensional real inner product space, `hilbertSubdiff φ` has a closed graph for
every globally finite convex function `φ`. -/
theorem hasClosedGraphSetValued_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : ODE.HasClosedGraphSetValued (hilbertSubdiff φ) := by
  rw [ODE.hasClosedGraphSetValued_iff]
  have hcl := TauCeti.isClosed_setOf_mem_subdifferential (E := H)
    (f := fun z ↦ (φ z : EReal)) (fun z ↦ EReal.coe_ne_bot (φ z)) isClosed_univ
    (fun z _ ↦ EReal.coe_ne_top (φ z))
    (by simpa using continuous_of_convexOn_univ hφ)
  simpa [hilbertSubdiff_def] using hcl

/-- On a finite-dimensional real inner product space, `hilbertSubdiff φ` is locally bounded for
every globally finite convex function `φ`. -/
theorem isLocallyBoundedSetValued_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : ODE.IsLocallyBoundedSetValued (hilbertSubdiff φ) := by
  rw [ODE.isLocallyBoundedSetValued_iff]
  intro x
  obtain ⟨R, hR⟩ := TauCeti.exists_norm_le_of_mem_subdifferential (E := H)
    (convex_epigraph_coe_of_convexOn_univ hφ) (fun z ↦ EReal.coe_ne_bot (φ z))
    (isCompact_closedBall x 1) (fun z _ ↦ mem_interior_coe_ne_top φ z)
  exact ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, R, fun y hy v hv ↦
    hR y hy v (by rwa [← hilbertSubdiff_def])⟩

/-- On a finite-dimensional real inner product space, `hilbertSubdiff φ` is a Marchaud map for
every globally finite convex function `φ`. -/
theorem isMarchaudMap_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : ODE.IsMarchaudMap (hilbertSubdiff φ) :=
  ⟨nonempty_hilbertSubdiff_of_convexOn_univ hφ, convex_hilbertSubdiff φ,
    hasClosedGraphSetValued_hilbertSubdiff_of_convexOn_univ hφ,
    isLocallyBoundedSetValued_hilbertSubdiff_of_convexOn_univ hφ⟩

/-- The global minimizer set `{z : H | 0 ∈ hilbertSubdiff φ z}` is closed for every globally
finite convex function `φ` on a finite-dimensional real inner product space. -/
theorem isClosed_zero_mem_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : IsClosed {z : H | (0 : H) ∈ hilbertSubdiff φ z} :=
  (hasClosedGraphSetValued_hilbertSubdiff_of_convexOn_univ hφ).isClosed_zeroSet

/-- On a finite-dimensional real inner product space, every globally finite convex function `φ`
is Lipschitz on a positive-radius ball around each point `x : H`. -/
theorem exists_lipschitzOnWith_ball_of_convexOn_univ {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∀ x : H, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L φ (Metric.ball x r) := by
  intro x
  obtain ⟨M, hM⟩ := (isCompact_closedBall x 2).exists_bound_of_continuousOn
    (continuous_of_convexOn_univ hφ).continuousOn
  set B : ℝ := max 0 (2 * M)
  have hsub_bdd : ∀ z ∈ closedBall x 1, ∀ p ∈ hilbertSubdiff φ z, ‖p‖ ≤ B := fun z hz p hp ↦ by
    have hsub : closedBall z 1 ⊆ closedBall x 2 :=
      closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz])
    have hnorm := TauCeti.mul_norm_le_of_forall_add_inner_le (Ω := Set.univ) (u := φ)
      (x := z) (y := p) (δ := 1) (M := M) zero_le_one (subset_univ _)
      (fun w hw ↦ by simpa [Real.norm_eq_abs] using hM w (hsub hw))
      (fun w _ ↦ by rw [real_inner_comm]; exact mem_hilbertSubdiff_iff.mp hp w)
    exact (by linarith : ‖p‖ ≤ 2 * M).trans (le_max_right _ _)
  have hstep : ∀ u ∈ ball x 1, ∀ w : H, φ u - φ w ≤ B * dist u w := fun u hu w ↦ by
    obtain ⟨pu, hpu⟩ := nonempty_hilbertSubdiff_of_convexOn_univ hφ u
    have h1 : φ u - φ w ≤ ⟪pu, u - w⟫_ℝ := by
      have h := mem_hilbertSubdiff_iff.mp hpu w
      rw [← neg_sub u w, inner_neg_right] at h; linarith
    calc φ u - φ w ≤ ⟪pu, u - w⟫_ℝ := h1
      _ ≤ ‖pu‖ * ‖u - w‖ := real_inner_le_norm pu (u - w)
      _ ≤ B * dist u w := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hsub_bdd u (ball_subset_closedBall hu) pu hpu)
          dist_nonneg
  refine ⟨1, zero_lt_one, ⟨B, le_max_left _ _⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨hstep y hy z, dist_comm z y ▸ hstep z hz y⟩

/-- On a finite-dimensional real inner product space, `hilbertSubdiff φ` is a conservative
set-valued field for every globally finite convex function `φ`. -/
theorem isConservativeField_hilbertSubdiff_of_convexOn_univ {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : ODE.IsConservativeField φ (hilbertSubdiff φ) :=
  ODE.isConservativeField_subdifferential_of_convex
    (exists_lipschitzOnWith_ball_of_convexOn_univ hφ)

end FiniteDimConvexRegularity

/-! ### 2. Subgradient differential inclusion solutions and uniqueness -/

section SubgradientFlowSolutions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finite-horizon solution of `y'(t) ∈ -k₀ • hilbertSubdiff φ (y(t))` on `[0, T]`. -/
def IsSubgradientFlowSolOn (φ : H → ℝ) (k₀ T : ℝ) (y : ℝ → H) : Prop :=
  ODE.IsDiffInclusionSolOn (fun z ↦ k₀ • hilbertSubdiff φ z) T y

theorem isSubgradientFlowSolOn_def (φ : H → ℝ) (k₀ T : ℝ) (y : ℝ → H) :
    IsSubgradientFlowSolOn φ k₀ T y ↔
      ODE.IsDiffInclusionSolOn (fun z ↦ k₀ • hilbertSubdiff φ z) T y := Iff.rfl

@[simp, grind =]
theorem isSubgradientFlowSolOn_iff {φ : H → ℝ} {k₀ T : ℝ} {y : ℝ → H} :
    IsSubgradientFlowSolOn φ k₀ T y ↔
      ODE.IsDiffInclusionSolOn (fun z ↦ k₀ • hilbertSubdiff φ z) T y := Iff.rfl

/-- Global forward solution of `y'(t) ∈ -k₀ • hilbertSubdiff φ (y(t))` on `[0, ∞)`. -/
def IsSubgradientFlowSol (φ : H → ℝ) (k₀ : ℝ) (y : ℝ → H) : Prop :=
  ODE.IsDiffInclusionSol (fun z ↦ k₀ • hilbertSubdiff φ z) y

theorem isSubgradientFlowSol_def (φ : H → ℝ) (k₀ : ℝ) (y : ℝ → H) :
    IsSubgradientFlowSol φ k₀ y ↔
      ODE.IsDiffInclusionSol (fun z ↦ k₀ • hilbertSubdiff φ z) y := Iff.rfl

@[simp, grind =]
theorem isSubgradientFlowSol_iff {φ : H → ℝ} {k₀ : ℝ} {y : ℝ → H} :
    IsSubgradientFlowSol φ k₀ y ↔
      ODE.IsDiffInclusionSol (fun z ↦ k₀ • hilbertSubdiff φ z) y := Iff.rfl

private lemma intervalIntegrable_inner_of_continuousOn {γ w : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hw : IntervalIntegrable w volume a b) :
    IntervalIntegrable (fun s ↦ ⟪γ s, w s⟫_ℝ) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hw_Icc := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hw
  refine (hw_Icc.norm.const_mul (max 0 C)).mono'
    ((hγ.aestronglyMeasurable measurableSet_Icc).inner hw_Icc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_right _ _)) (norm_nonneg _))

/-- Constructor for `IsSubgradientFlowSol` on a complete inner product space from continuity on
`[0, ∞)`, Bochner absolute continuity on every `[0, T]` (`T > 0`), and an a.e. subgradient
selector `ζ` driving `HasDerivAt y (-k₀ • ζ t) t`. -/
theorem isSubgradientFlowSol_of_ae_selector [CompleteSpace H] {φ : H → ℝ} {k₀ : ℝ}
    {y ζ : ℝ → H} (hy_cont : ContinuousOn y (Set.Ici 0))
    (hy_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn y 0 T)
    (hζ : ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ζ t ∈ hilbertSubdiff φ (y t) ∧ HasDerivAt y (-k₀ • ζ t) t) :
    IsSubgradientFlowSol φ k₀ y := by
  refine ⟨hy_cont, fun T hT ↦ ?_⟩
  obtain ⟨v, hv, hrep⟩ := hy_ac T hT
  refine ⟨v, hv, hrep, ?_⟩
  filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hζ T hT]
    with t hdt ⟨hζ_mem, hdt_ζ⟩
  rw [hdt.unique hdt_ζ, neg_smul, neg_neg]
  exact Set.smul_mem_smul_set hζ_mem

/-- **Contraction (nonexpansiveness)** of finite-horizon subgradient flow solutions for `0 ≤ k₀`. -/
theorem norm_sub_le_of_isSubgradientFlowSolOn [CompleteSpace H] {φ : H → ℝ} {k₀ T : ℝ}
    (hk₀ : 0 ≤ k₀) {y₁ y₂ : ℝ → H} (h₁ : IsSubgradientFlowSolOn φ k₀ T y₁)
    (h₂ : IsSubgradientFlowSolOn φ k₀ T y₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖y₁ t - y₂ t‖ ≤ ‖y₁ 0 - y₂ 0‖ := by
  obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁
  obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub_uIcc : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
  have hv_diff : IntervalIntegrable (fun s ↦ v₁ s - v₂ s) volume 0 t :=
    (hv₁.mono_set hsub_uIcc).sub (hv₂.mono_set hsub_uIcc)
  have hrep_diff : ∀ u ∈ Set.Icc 0 t,
      (y₁ u - y₂ u) = (y₁ 0 - y₂ 0) + ∫ s in (0 : ℝ)..u, (v₁ s - v₂ s) := fun u hu ↦ by
    have huT : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    have hu_sub : Set.uIcc 0 u ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT])
    rw [hrep₁ u huT, hrep₂ u huT,
      intervalIntegral.integral_sub (hv₁.mono_set hu_sub) (hv₂.mono_set hu_sub)]; abel
  obtain ⟨_, hsq_eq⟩ := ODE.norm_sq_sub_eq_intervalIntegral ht.1 hv_diff hrep_diff
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
      ⟪y₁ s - y₂ s, v₁ s - v₂ s⟫_ℝ ≤ 0 := by
    have hsub_Icc : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc hae₁,
      ae_restrict_of_ae_restrict_of_subset hsub_Icc hae₂] with s hs₁ hs₂
    obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := Set.mem_smul_set.mp hs₁
    obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := Set.mem_smul_set.mp hs₂
    have hv_eq : v₁ s - v₂ s = -(k₀ • (ξ₁ - ξ₂)) := by
      rw [← neg_neg (v₁ s), ← hξ₁_eq, ← neg_neg (v₂ s), ← hξ₂_eq, smul_sub]; abel
    rw [hv_eq, inner_neg_right, real_inner_smul_right, real_inner_comm]
    exact neg_nonpos.mpr (mul_nonneg hk₀ (inner_sub_nonneg_of_mem_hilbertSubdiff hξ₂ hξ₁))
  have hint_int := intervalIntegrable_inner_of_continuousOn ht.1
    (ODE.IsAbsolutelyContinuousOn.continuousOn ht.1 ⟨_, hv_diff, hrep_diff⟩) hv_diff
  have hint_le : ∫ s in (0 : ℝ)..t, ⟪y₁ s - y₂ s, v₁ s - v₂ s⟫_ℝ ≤ 0 :=
    (intervalIntegral.integral_mono_ae_restrict ht.1 hint_int intervalIntegrable_const
      hae_nonpos).trans_eq intervalIntegral.integral_zero
  nlinarith [norm_nonneg (y₁ t - y₂ t), norm_nonneg (y₁ 0 - y₂ 0)]

/-- **Finite-horizon uniqueness** of subgradient flow solutions for `0 ≤ k₀`. -/
theorem eq_of_isSubgradientFlowSolOn [CompleteSpace H] {φ : H → ℝ} {k₀ T : ℝ}
    (hk₀ : 0 ≤ k₀) {y₁ y₂ : ℝ → H} (h₁ : IsSubgradientFlowSolOn φ k₀ T y₁)
    (h₂ : IsSubgradientFlowSolOn φ k₀ T y₂) (h0 : y₁ 0 = y₂ 0) :
    ∀ t ∈ Set.Icc 0 T, y₁ t = y₂ t := fun t ht ↦ by
  have hle := norm_sub_le_of_isSubgradientFlowSolOn hk₀ h₁ h₂ ht
  rw [h0, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Global forward uniqueness** of subgradient flow solutions on `[0, ∞)` for `0 ≤ k₀`. -/
theorem eq_of_isSubgradientFlowSol [CompleteSpace H] {φ : H → ℝ} {k₀ : ℝ}
    (hk₀ : 0 ≤ k₀) {y₁ y₂ : ℝ → H} (h₁ : IsSubgradientFlowSol φ k₀ y₁)
    (h₂ : IsSubgradientFlowSol φ k₀ y₂) (h0 : y₁ 0 = y₂ 0) :
    ∀ t ≥ 0, y₁ t = y₂ t := fun t ht ↦
  ht.eq_or_lt.elim (fun h ↦ h ▸ h0) fun hlt ↦
    eq_of_isSubgradientFlowSolOn hk₀ (h₁.2 t hlt) (h₂.2 t hlt) h0 t ⟨ht, le_rfl⟩

end SubgradientFlowSolutions

/-! ### 3. Set-valued lower Lie derivative and Cortés monotone / strict descent -/

section LowerLieDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **set-valued lower Lie derivative** (Cortés 2008) of `φ : H → ℝ` along
`-k₀ • hilbertSubdiff φ` at `y : H`. -/
def subgradLowerLieSet (φ : H → ℝ) (k₀ : ℝ) (y : H) : Set ℝ :=
  {a : ℝ | ∃ ξ ∈ hilbertSubdiff φ y,
    IsLeast ((fun v ↦ ⟪ξ, v⟫_ℝ) '' (-(k₀ • hilbertSubdiff φ y))) a}

theorem subgradLowerLieSet_def (φ : H → ℝ) (k₀ : ℝ) (y : H) :
    subgradLowerLieSet φ k₀ y =
      {a : ℝ | ∃ ξ ∈ hilbertSubdiff φ y,
        IsLeast ((fun v ↦ ⟪ξ, v⟫_ℝ) '' (-(k₀ • hilbertSubdiff φ y))) a} := by rfl

@[simp, grind =]
theorem mem_subgradLowerLieSet_iff {φ : H → ℝ} {k₀ : ℝ} {y : H} {a : ℝ} :
    a ∈ subgradLowerLieSet φ k₀ y ↔
      ∃ ξ ∈ hilbertSubdiff φ y,
        IsLeast ((fun v ↦ ⟪ξ, v⟫_ℝ) '' (-(k₀ • hilbertSubdiff φ y))) a := by rfl

/-- Every element `a ∈ subgradLowerLieSet φ k₀ y` witnessed by `ξ ∈ hilbertSubdiff φ y`
satisfies `a ≤ -k₀ * ‖ξ‖ ^ 2`. -/
theorem le_neg_mul_norm_sq_of_mem_subgradLowerLieSet {φ : H → ℝ} {k₀ : ℝ} {y ξ : H} {a : ℝ}
    (hξ : ξ ∈ hilbertSubdiff φ y)
    (ha : IsLeast ((fun v ↦ ⟪ξ, v⟫_ℝ) '' (-(k₀ • hilbertSubdiff φ y))) a) :
    a ≤ -k₀ * ‖ξ‖ ^ 2 := by
  have hle := ha.2 ⟨-(k₀ • ξ), Set.neg_mem_neg.mpr (Set.smul_mem_smul_set hξ), rfl⟩
  dsimp only at hle
  rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle; linarith

/-- For `0 ≤ k₀`, `subgradLowerLieSet φ k₀ y` is bounded above by `0`. -/
theorem bddAbove_subgradLowerLieSet {φ : H → ℝ} {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (y : H) :
    BddAbove (subgradLowerLieSet φ k₀ y) :=
  ⟨0, fun _ ⟨ξ, hξ, ha⟩ ↦ by
    nlinarith [le_neg_mul_norm_sq_of_mem_subgradLowerLieSet hξ ha, sq_nonneg ‖ξ‖]⟩

section FiniteDimLowerLie

variable [FiniteDimensional ℝ H]

/-- On a finite-dimensional real inner product space, `subgradLowerLieSet φ k₀ y` is nonempty for
every globally finite convex function `φ`. -/
theorem subgradLowerLieSet_nonempty {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (k₀ : ℝ) (y : H) :
    (subgradLowerLieSet φ k₀ y).Nonempty := by
  obtain ⟨ξ, hξ⟩ := nonempty_hilbertSubdiff_of_convexOn_univ hφ y
  have heq : -(k₀ • hilbertSubdiff φ y) = (fun w ↦ -(k₀ • w)) '' hilbertSubdiff φ y := by
    ext v; simp only [Set.mem_neg, Set.mem_smul_set, Set.mem_image]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← neg_neg v, ← h]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h, neg_neg]⟩⟩
  have hK : IsCompact ((fun v ↦ ⟪ξ, v⟫_ℝ) '' (-(k₀ • hilbertSubdiff φ y))) := by
    rw [heq]
    exact ((isCompact_hilbertSubdiff_of_convexOn_univ hφ y).image
      ((continuous_const.smul continuous_id).neg)).image (continuous_const.inner continuous_id)
  have hne : ((fun v ↦ ⟪ξ, v⟫_ℝ) '' (-(k₀ • hilbertSubdiff φ y))).Nonempty :=
    ⟨⟪ξ, -(k₀ • ξ)⟫_ℝ, -(k₀ • ξ), Set.neg_mem_neg.mpr (Set.smul_mem_smul_set hξ), rfl⟩
  exact ⟨sInf _, ξ, hξ, hK.isLeast_sInf hne⟩

/-- For `0 ≤ k₀` and globally finite convex `φ`, `sSup (subgradLowerLieSet φ k₀ y) ≤ 0`. -/
theorem sSup_subgradLowerLieSet_nonpos {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (y : H) : sSup (subgradLowerLieSet φ k₀ y) ≤ 0 :=
  csSup_le (subgradLowerLieSet_nonempty hφ k₀ y) fun _ ⟨ξ, hξ, ha⟩ ↦ by
    nlinarith [le_neg_mul_norm_sq_of_mem_subgradLowerLieSet hξ ha, sq_nonneg ‖ξ‖]

/-- If `0 ∉ hilbertSubdiff φ y` and `0 < k₀`, then `sSup (subgradLowerLieSet φ k₀ y) < 0`. -/
theorem sSup_subgradLowerLieSet_lt_zero_of_zero_notMem {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {k₀ : ℝ} (hk₀ : 0 < k₀) {y : H}
    (h0 : (0 : H) ∉ hilbertSubdiff φ y) :
    sSup (subgradLowerLieSet φ k₀ y) < 0 := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := (isCompact_hilbertSubdiff_of_convexOn_univ hφ y).exists_isMinOn
    (nonempty_hilbertSubdiff_of_convexOn_univ hφ y) continuous_norm.continuousOn
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr fun h ↦ h0 (h ▸ hξ₀)
  have hle : sSup (subgradLowerLieSet φ k₀ y) ≤ -k₀ * ‖ξ₀‖ ^ 2 :=
    csSup_le (subgradLowerLieSet_nonempty hφ k₀ y) fun a ⟨ξ, hξ, ha⟩ ↦ by
      have hsq : ‖ξ₀‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [isMinOn_iff.mp hmin ξ hξ, norm_nonneg ξ₀]
      linarith [le_neg_mul_norm_sq_of_mem_subgradLowerLieSet hξ ha,
        mul_le_mul_of_nonneg_left hsq hk₀.le]
  linarith [mul_pos hk₀ (sq_pos_of_pos hξ₀_pos)]

/-- Stationarity characterization: for `0 < k₀` and globally finite convex `φ`,
`sSup (subgradLowerLieSet φ k₀ y) = 0 ↔ 0 ∈ hilbertSubdiff φ y`. -/
theorem sSup_subgradLowerLieSet_eq_zero_iff {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) (y : H) :
    sSup (subgradLowerLieSet φ k₀ y) = 0 ↔ (0 : H) ∈ hilbertSubdiff φ y := by
  refine ⟨fun heq ↦ by_contra fun h0 ↦
    (sSup_subgradLowerLieSet_lt_zero_of_zero_notMem hφ hk₀ h0).ne heq, fun h0 ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ subgradLowerLieSet φ k₀ y :=
    ⟨0, h0, ⟨⟨0, by simpa using Set.neg_mem_neg.mpr (Set.smul_mem_smul_set (a := k₀) h0),
      by simp⟩, by rintro _ ⟨v, _, rfl⟩; simp⟩⟩
  exact le_antisymm (sSup_subgradLowerLieSet_nonpos hφ hk₀.le y)
    (le_csSup (bddAbove_subgradLowerLieSet hk₀.le y) h0_mem)

private lemma isLocallyBounded_smul_hilbertSubdiff {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (k₀ : ℝ) : ODE.IsLocallyBoundedSetValued (fun z ↦ k₀ • hilbertSubdiff φ z) := by
  rw [ODE.isLocallyBoundedSetValued_iff]
  intro x
  obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedSetValued_hilbertSubdiff_of_convexOn_univ hφ x
  refine ⟨U, hU, |k₀| * max 0 M, fun y hy v hv ↦ ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := Set.mem_smul_set.mp hv
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hM y hy ξ hξ).trans (le_max_right _ _)) (abs_nonneg k₀)

private lemma ae_chain_rule_of_isSubgradientFlowSolOn {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ T : ℝ} (hk₀ : 0 ≤ k₀) (hT : 0 < T) {y : ℝ → H}
    (hy : IsSubgradientFlowSolOn φ k₀ T y) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, φ (y t) = φ (y 0) + ∫ u in (0 : ℝ)..t, g u) ∧
      ∀ᵐ u ∂(volume.restrict (Set.Icc 0 T)),
        g u = sSup (subgradLowerLieSet φ k₀ (y u)) := by
  obtain ⟨v, hv, hrep, hae_v⟩ := hy
  have hcont_y := ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
  obtain ⟨M, _, hM_map⟩ := (isLocallyBounded_smul_hilbertSubdiff hφ k₀).exists_bound_on_isCompact
    (isCompact_Icc.image_of_continuousOn hcont_y)
  have hM_v : ∃ M : ℝ, ∀ᵐ u ∂(volume.restrict (Set.Icc 0 T)), ‖v u‖ ≤ M :=
    ⟨M, by filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc] with u hu humem
           rw [← norm_neg]; exact hM_map (y u) (Set.mem_image_of_mem y humem) (-v u) hu⟩
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ :=
    isConservativeField_hilbertSubdiff_of_convexOn_univ hφ T hT y v hM_v hv hrep
  refine ⟨g, hg_int, hg_rep, ?_⟩
  filter_upwards [hg_ae, hae_v] with u hgu hvu
  obtain ⟨ζ, hζ, hζ_eq⟩ := Set.mem_smul_set.mp hvu
  have hv_eq : v u = -(k₀ • ζ) := by rw [← neg_neg (v u), ← hζ_eq]
  have hv_mem : v u ∈ -(k₀ • hilbertSubdiff φ (y u)) :=
    hv_eq ▸ Set.neg_mem_neg.mpr (Set.smul_mem_smul_set hζ)
  have h_le : sSup (subgradLowerLieSet φ k₀ (y u)) ≤ g u :=
    csSup_le (subgradLowerLieSet_nonempty hφ k₀ (y u)) fun _ ⟨ξ, hξ, ha⟩ ↦
      (ha.2 ⟨v u, hv_mem, rfl⟩).trans_eq (hgu ξ hξ).symm
  have h_mem : g u ∈ subgradLowerLieSet φ k₀ (y u) := by
    refine ⟨ζ, hζ, ⟨⟨v u, hv_mem, (hgu ζ hζ).symm⟩, ?_⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨η, hη, hη_eq⟩ := Set.mem_smul_set.mp (Set.mem_neg.mp hw)
    have hw_eq : w = -(k₀ • η) := by rw [← neg_neg w, ← hη_eq]
    dsimp only
    rw [hw_eq, hgu η hη, hv_eq, inner_neg_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm]
  exact le_antisymm (le_csSup (bddAbove_subgradLowerLieSet hk₀ (y u)) h_mem) h_le

/-- **Exact integral Lie-derivative identity** along any global subgradient flow solution `y`. -/
theorem obj_sub_eq_integral_sSup_subgradLowerLieSet {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun u ↦ sSup (subgradLowerLieSet φ k₀ (y u))) volume s t ∧
      φ (y t) - φ (y s) = ∫ u in s..t, sSup (subgradLowerLieSet φ k₀ (y u)) := by
  have hT : 0 < t + 1 := by linarith
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ :=
    ae_chain_rule_of_isSubgradientFlowSolOn hφ hk₀ hT (hy.2 (t + 1) hT)
  have hg_0s : IntervalIntegrable g volume 0 s := hg_int.mono_set
    (by rw [uIcc_of_le hs, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right (by linarith))
  have hg_st : IntervalIntegrable g volume s t := hg_int.mono_set
    (by rw [uIcc_of_le hst, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hs (by linarith))
  have hae_uIoc : g =ᵐ[volume.restrict (Set.uIoc s t)]
      fun u ↦ sSup (subgradLowerLieSet φ k₀ (y u)) := by
    rw [Set.uIoc_of_le hst]
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hs (by linarith))) hg_ae
  refine ⟨hg_st.congr_ae hae_uIoc, ?_⟩
  rw [hg_rep t ⟨hs.trans hst, by linarith⟩, hg_rep s ⟨hs, by linarith⟩, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hg_0s hg_st, add_sub_cancel_left]
  exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_uIoc)

/-- **Cortés dissipation inequality** along any global subgradient flow solution `y`. -/
theorem obj_sub_le_integral_sSup_subgradLowerLieSet {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    φ (y t) - φ (y s) ≤ ∫ u in s..t, sSup (subgradLowerLieSet φ k₀ (y u)) :=
  (obj_sub_eq_integral_sSup_subgradLowerLieSet hφ hk₀ hy hs hst).2.le

/-- **Energy dissipation identity** along a finite-horizon subgradient velocity selector `-k₀ • ζ`.
-/
theorem obj_sub_eq_neg_mul_integral_norm_sq {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ T : ℝ} (hk₀ : 0 < k₀) (hT : 0 < T) {y v ζ : ℝ → H}
    (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, y t = y 0 + ∫ u in (0 : ℝ)..t, v u)
    (hζ : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 T)),
      ζ u ∈ hilbertSubdiff φ (y u) ∧ v u = -k₀ • ζ u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    IntervalIntegrable (fun u ↦ ‖ζ u‖ ^ 2) volume s t ∧
      φ (y t) - φ (y s) = -k₀ * ∫ u in s..t, ‖ζ u‖ ^ 2 := by
  have hcont_y := ODE.IsAbsolutelyContinuousOn.continuousOn hT.le ⟨v, hv, hrep⟩
  obtain ⟨M, _, hM_map⟩ := (isLocallyBounded_smul_hilbertSubdiff hφ k₀).exists_bound_on_isCompact
    (isCompact_Icc.image_of_continuousOn hcont_y)
  have hM_v : ∃ M : ℝ, ∀ᵐ u ∂(volume.restrict (Set.Icc 0 T)), ‖v u‖ ≤ M :=
    ⟨M, by filter_upwards [hζ, ae_restrict_mem measurableSet_Icc] with u ⟨hζm, hv_eq⟩ hum
           rw [← norm_neg, hv_eq, neg_smul, neg_neg]
           exact hM_map (y u) (Set.mem_image_of_mem y hum) (k₀ • ζ u) (Set.smul_mem_smul_set hζm)⟩
  obtain ⟨g_int, hg_rep⟩ := (isConservativeField_hilbertSubdiff_of_convexOn_univ hφ).integral_eq_sub
    hT hM_v hv hrep (hζ.mono fun _ hu ↦ hu.1)
  have hg_0s := g_int.mono_set
    (by rw [uIcc_of_le hs, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right (hst.trans ht))
  have hg_st := g_int.mono_set
    (by rw [uIcc_of_le hst, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hs ht)
  have hk_ne : -k₀ ≠ 0 := neg_ne_zero.mpr hk₀.ne'
  have hae_sq : (fun u ↦ (-k₀)⁻¹ * ⟪ζ u, v u⟫_ℝ) =ᵐ[volume.restrict (Set.uIoc s t)]
      fun u ↦ ‖ζ u‖ ^ 2 := by
    rw [Set.uIoc_of_le hst]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hs ht)) hζ] with u ⟨_, hv_eq⟩
    rw [hv_eq, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hk_ne]
  refine ⟨(hg_st.const_mul (-k₀)⁻¹).congr_ae hae_sq, ?_⟩
  rw [hg_rep t ⟨hs.trans hst, ht⟩, hg_rep s ⟨hs, hst.trans ht⟩, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hg_0s hg_st, add_sub_cancel_left,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp hae_sq] with u hu humem
  calc ⟪ζ u, v u⟫_ℝ = (-k₀) * ((-k₀)⁻¹ * ⟪ζ u, v u⟫_ℝ) := by field_simp [hk_ne]
    _ = -k₀ * ‖ζ u‖ ^ 2 := by rw [hu humem]

/-- **Monotonicity of objective values** along any global subgradient flow solution `y` (`0 ≤ k₀`).
-/
theorem antitoneOn_of_isSubgradientFlowSol {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y) :
    AntitoneOn (φ ∘ y) (Set.Ici 0) := fun s hs t _ hst ↦ by
  obtain ⟨hint, heq⟩ := obj_sub_eq_integral_sSup_subgradLowerLieSet hφ hk₀ hy hs hst
  have hle := (intervalIntegral.integral_mono_on hst hint intervalIntegrable_const fun u _ ↦
    sSup_subgradLowerLieSet_nonpos hφ hk₀ (y u)).trans_eq intervalIntegral.integral_zero
  simp only [Function.comp_apply]; linarith

/-- **Strict objective descent** away from global minimizers: if `0 < k₀`, `0 ≤ s < t`, and
`0 ∉ hilbertSubdiff φ (y s)`, then `φ (y t) < φ (y s)`. -/
theorem strict_descent_of_zero_notMem_hilbertSubdiff {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h0 : (0 : H) ∉ hilbertSubdiff φ (y s)) :
    φ (y t) < φ (y s) := by
  obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp
    (isClosed_zero_mem_hilbertSubdiff_of_convexOn_univ hφ).isOpen_compl (y s) h0
  set r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hK_no_zero : ∀ z ∈ closedBall (y s) r, (0 : H) ∉ hilbertSubdiff φ z := fun z hz ↦
    hR_ball (closedBall_subset_ball (half_lt_self hR_pos) hz)
  have himg_comp := TauCeti.isCompact_subgradientImage (convex_epigraph_coe_of_convexOn_univ hφ)
    (fun z ↦ EReal.coe_ne_bot (φ z)) (isCompact_closedBall (y s) r)
    (fun z _ ↦ mem_interior_coe_ne_top φ z)
  obtain ⟨p₀, hp₀⟩ := nonempty_hilbertSubdiff_of_convexOn_univ hφ (y s)
  have himg_ne :
      (TauCeti.subgradientImage (innerₗ H) (fun z ↦ (φ z : EReal)) (closedBall (y s) r)).Nonempty :=
    ⟨p₀, by rw [TauCeti.mem_subgradientImage_iff]; exact
      ⟨y s, mem_closedBall_self hr_pos.le, by rwa [← hilbertSubdiff_def]⟩⟩
  obtain ⟨ξ₀, hξ₀, hmin⟩ := himg_comp.exists_isMinOn himg_ne continuous_norm.continuousOn
  have hξ₀_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr fun hzero ↦ by
    rw [TauCeti.mem_subgradientImage_iff] at hξ₀
    obtain ⟨z₁, hz₁, hξ₁⟩ := hξ₀
    exact hK_no_zero z₁ hz₁ (by rwa [hilbertSubdiff_def, ← hzero])
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousWithinAt_iff.mp (hy.1 s hs) r hr_pos
  set δ : ℝ := min ((t - s) / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hst)) (half_pos hη_pos)
  have hy_in_ball : ∀ u ∈ Set.Icc s (s + δ), y u ∈ closedBall (y s) r := fun u hu ↦ by
    have hdist : dist u s < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2, min_le_right ((t - s) / 2) (η / 2), half_lt_self hη_pos]
    exact ball_subset_closedBall (hη_ball (hs.trans hu.1) hdist)
  have hsSup_le : ∀ u ∈ Set.Icc s (s + δ),
      sSup (subgradLowerLieSet φ k₀ (y u)) ≤ -k₀ * ‖ξ₀‖ ^ 2 := fun u hu ↦
    csSup_le (subgradLowerLieSet_nonempty hφ k₀ (y u)) fun a ⟨ξ, hξ, ha⟩ ↦ by
      have hξ_img : ξ ∈
          TauCeti.subgradientImage (innerₗ H) (fun z ↦ (φ z : EReal)) (closedBall (y s) r) := by
        rw [TauCeti.mem_subgradientImage_iff]
        exact ⟨y u, hy_in_ball u hu, by rwa [← hilbertSubdiff_def]⟩
      have hsq : ‖ξ₀‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        nlinarith [isMinOn_iff.mp hmin ξ hξ_img, norm_nonneg ξ₀]
      linarith [le_neg_mul_norm_sq_of_mem_subgradLowerLieSet hξ ha,
        mul_le_mul_of_nonneg_left hsq hk₀.le]
  obtain ⟨hint, heq⟩ :=
    obj_sub_eq_integral_sSup_subgradLowerLieSet hφ hk₀.le hy hs (by linarith : s ≤ s + δ)
  have hint_le := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
    hsSup_le
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_le
  have hstrict : φ (y (s + δ)) < φ (y s) := by
    linarith [mul_pos hδ_pos (mul_pos hk₀ (sq_pos_of_pos hξ₀_pos))]
  exact (antitoneOn_of_isSubgradientFlowSol hφ hk₀.le hy (by linarith : 0 ≤ s + δ)
    (hs.trans hst.le) (by linarith [min_le_left ((t - s) / 2) (η / 2)] : s + δ ≤ t)).trans_lt
    hstrict

/-- **Asymptotic vanishing of the upper Lie derivative** (Cortés 2008) when `BddBelow (range φ)`. -/
theorem limsup_sSup_subgradLowerLieSet_eq_zero_of_bddBelow {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (hbdd : BddBelow (Set.range φ))
    {k₀ : ℝ} (hk₀ : 0 < k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y) :
    Filter.limsup (fun t ↦ sSup (subgradLowerLieSet φ k₀ (y t))) Filter.atTop = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  set h : ℝ → ℝ := fun t ↦ sSup (subgradLowerLieSet φ k₀ (y t))
  set S : Set ℝ := {a : ℝ | ∀ᶠ t in atTop, h t ≤ a}
  have h0_mem : (0 : ℝ) ∈ S :=
    Eventually.of_forall fun t ↦ sSup_subgradLowerLieSet_nonpos hφ hk₀.le (y t)
  have hlb : ∀ a ∈ S, 0 ≤ a := fun a ha ↦ by
    by_contra hlt; push Not at hlt
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp ha
    set T₀ : ℝ := max 0 T₁
    have hneg_pos : 0 < -a := neg_pos.mpr hlt
    set Δ : ℝ := (max 0 (φ (y T₀) - B) + 1) / (-a)
    have hΔ_pos : 0 < Δ := div_pos (by positivity) hneg_pos
    obtain ⟨hint, heq⟩ := obj_sub_eq_integral_sSup_subgradLowerLieSet hφ hk₀.le hy
      (le_max_left 0 T₁) (by linarith : T₀ ≤ T₀ + Δ)
    have hint_le := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
      fun u hu ↦ hT₁ u ((le_max_right 0 T₁).trans hu.1)
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_le
    have hΔa : Δ * a = -(max 0 (φ (y T₀) - B) + 1) := by
      dsimp only [Δ]; have ha0 : a ≠ 0 := hlt.ne; field_simp
    linarith [hB ⟨y (T₀ + Δ), rfl⟩, le_max_right 0 (φ (y T₀) - B)]
  rw [Filter.limsup_eq]
  exact le_antisymm (csInf_le ⟨0, hlb⟩ h0_mem) (le_csInf ⟨0, h0_mem⟩ hlb)

end FiniteDimLowerLie

end LowerLieDerivative

/-! ### 4. Fejér monotonicity, `O(1/t)` objective rate, and Brézis–Bruck convergence -/

section FejerAndBrezisBruck

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Fejér monotonicity** of subgradient flow trajectories on any complete inner product space. -/
theorem antitoneOn_norm_sub_of_zero_mem_hilbertSubdiff [CompleteSpace H] {φ : H → ℝ} {k₀ : ℝ}
    (hk₀ : 0 ≤ k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y) {yStar : H}
    (hyStar : (0 : H) ∈ hilbertSubdiff φ yStar) :
    AntitoneOn (fun t ↦ ‖y t - yStar‖) (Set.Ici 0) := by
  have hconst : ∀ T > 0, IsSubgradientFlowSolOn φ k₀ T (fun _ ↦ yStar) := fun _ _ ↦
    ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp,
      Eventually.of_forall fun _ ↦ by simpa using Set.smul_mem_smul_set (a := k₀) hyStar⟩
  intro s hs t _ hst
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hle := norm_sub_le_of_isSubgradientFlowSolOn hk₀
      ((hy.shift hs).2 (t - s) (sub_pos.mpr hlt)) (hconst (t - s) (sub_pos.mpr hlt))
      (t := t - s) ⟨sub_nonneg.mpr hlt.le, le_rfl⟩
    simpa [sub_add_cancel] using hle

/-- **Integrated objective suboptimality bound** on complete inner product spaces for continuous
`φ`: `k₀ * ∫ s in 0..T, (φ (y s) - φ yStar) ≤ (1 / 2) * ‖y 0 - yStar‖ ^ 2` for any reference point
`yStar : H`. -/
theorem mul_integral_obj_sub_le_of_continuous [CompleteSpace H] {φ : H → ℝ}
    (hcont : Continuous φ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {y : ℝ → H}
    (hy : IsSubgradientFlowSol φ k₀ y) (yStar : H) {T : ℝ} (hT : 0 < T) :
    k₀ * ∫ s in (0 : ℝ)..T, (φ (y s) - φ yStar) ≤ (1 / 2 : ℝ) * ‖y 0 - yStar‖ ^ 2 := by
  obtain ⟨v, hv, hrep, hae⟩ := hy.2 T hT
  have hrep_sub : ∀ t ∈ Set.Icc 0 T,
      (y t - yStar) = (y 0 - yStar) + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by rw [hrep t ht]; abel
  obtain ⟨_, hsq_eq⟩ := ODE.norm_sq_sub_eq_intervalIntegral hT.le hv hrep_sub
  have hint_inner : IntervalIntegrable (fun s ↦ ⟪y s - yStar, v s⟫_ℝ) volume 0 T :=
    intervalIntegrable_inner_of_continuousOn hT.le
      ((hy.1.mono Set.Icc_subset_Ici_self).sub (continuousOn_const (c := yStar))) hv
  have hint_obj : IntervalIntegrable (fun s ↦ φ (y s) - φ yStar) volume 0 T := by
    have hc : ContinuousOn (fun s ↦ φ (y s) - φ yStar) (Set.uIcc 0 T) := by
      rw [uIcc_of_le hT.le]
      exact (hcont.comp_continuousOn (hy.1.mono Set.Icc_subset_Ici_self)).sub continuousOn_const
    exact hc.intervalIntegrable
  have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
      k₀ * (φ (y s) - φ yStar) ≤ -⟪y s - yStar, v s⟫_ℝ := by
    filter_upwards [hae] with s hs
    obtain ⟨ζ, hζ, hζ_eq⟩ := Set.mem_smul_set.mp hs
    have hv_eq : v s = -(k₀ • ζ) := by rw [← neg_neg (v s), ← hζ_eq]
    have hinner : φ (y s) - φ yStar ≤ ⟪y s - yStar, ζ⟫_ℝ := by
      have hsubg := mem_hilbertSubdiff_iff.mp hζ yStar
      rw [← neg_sub (y s) yStar, inner_neg_right, real_inner_comm] at hsubg; linarith
    rw [hv_eq, inner_neg_right, real_inner_smul_right, neg_neg]
    exact mul_le_mul_of_nonneg_left hinner hk₀
  have hint_le :=
    intervalIntegral.integral_mono_ae_restrict hT.le (hint_obj.const_mul k₀)
      (by convert hint_inner.neg using 1 :
        IntervalIntegrable (fun s ↦ -⟪y s - yStar, v s⟫_ℝ) volume 0 T) hae_le
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg] at hint_le
  linarith [sq_nonneg ‖y T - yStar‖]

section FiniteDimConvergence

variable [FiniteDimensional ℝ H]

/-- **Integrated objective suboptimality bound** for finite-dimensional convex subgradient flows. -/
theorem mul_integral_obj_sub_le_of_convexOn_univ {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    (yStar : H) {T : ℝ} (hT : 0 < T) :
    k₀ * ∫ s in (0 : ℝ)..T, (φ (y s) - φ yStar) ≤ (1 / 2 : ℝ) * ‖y 0 - yStar‖ ^ 2 :=
  mul_integral_obj_sub_le_of_continuous (continuous_of_convexOn_univ hφ) hk₀ hy yStar hT

/-- **`O(1/t)` objective convergence rate** along finite-dimensional convex subgradient flows. -/
theorem obj_sub_le_div_time_of_isSubgradientFlowSol {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    {yStar : H} (hyStar : (0 : H) ∈ hilbertSubdiff φ yStar) {t : ℝ} (ht : 0 < t) :
    0 ≤ φ (y t) - φ yStar ∧ φ (y t) - φ yStar ≤ ‖y 0 - yStar‖ ^ 2 / (2 * k₀ * t) := by
  refine ⟨sub_nonneg.mpr (zero_mem_hilbertSubdiff_iff.mp hyStar (y t)), ?_⟩
  have hint_obj : IntervalIntegrable (fun s ↦ φ (y s) - φ yStar) volume 0 t := by
    have hc : ContinuousOn (fun s ↦ φ (y s) - φ yStar) (Set.uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      exact ((continuous_of_convexOn_univ hφ).comp_continuousOn
        (hy.1.mono Set.Icc_subset_Ici_self)).sub continuousOn_const
    exact hc.intervalIntegrable
  have hanti := antitoneOn_of_isSubgradientFlowSol hφ hk₀.le hy
  have hconst_le := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hint_obj
    fun s hs ↦ sub_le_sub_right (hanti hs.1 ht.le hs.2) (φ yStar)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hconst_le
  dsimp only [Function.comp_apply] at hconst_le
  have hdiss := mul_integral_obj_sub_le_of_convexOn_univ hφ hk₀.le hy yStar ht
  have hmul : (2 * k₀ * t) * (φ (y t) - φ yStar) ≤ ‖y 0 - yStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hconst_le hk₀.le
    linarith
  exact (le_div_iff₀ (by positivity : 0 < 2 * k₀ * t)).mpr
    (by rwa [mul_comm (φ (y t) - φ yStar)])

/-- **Objective value convergence** `φ (y t) → φ yStar` as `t → +∞`. -/
theorem tendsto_obj_of_zero_mem_hilbertSubdiff {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    {yStar : H} (hyStar : (0 : H) ∈ hilbertSubdiff φ yStar) :
    Tendsto (φ ∘ y) atTop (𝓝 (φ yStar)) := by
  have h_upper : Tendsto
      (fun t : ℝ ↦ φ yStar + (‖y 0 - yStar‖ ^ 2 / (2 * k₀)) * t⁻¹) atTop (𝓝 (φ yStar)) := by
    simpa using (tendsto_const_nhds (x := φ yStar)).add
      (tendsto_inv_atTop_zero.const_mul (‖y 0 - yStar‖ ^ 2 / (2 * k₀)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun t ↦ zero_mem_hilbertSubdiff_iff.mp hyStar (y t)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hrate := (obj_sub_le_div_time_of_isSubgradientFlowSol hφ hk₀ hy hyStar ht).2
  simp only [Function.comp_apply]
  have heq : ‖y 0 - yStar‖ ^ 2 / (2 * k₀ * t) = (‖y 0 - yStar‖ ^ 2 / (2 * k₀)) * t⁻¹ := by
    field_simp [hk₀.ne', ht.ne']
  linarith

/-- **Brézis–Bruck convergence theorem** in finite dimensions: if `{z | 0 ∈ hilbertSubdiff φ z}`
is nonempty and `0 < k₀`, every global subgradient flow solution `y` converges as `t → +∞` to a
global minimizer `yBar`. -/
theorem exists_tendsto_zero_mem_hilbertSubdiff_of_isSubgradientFlowSol {φ : H → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {k₀ : ℝ} (hk₀ : 0 < k₀) {y : ℝ → H}
    (hy : IsSubgradientFlowSol φ k₀ y)
    (hne : ({z : H | (0 : H) ∈ hilbertSubdiff φ z}).Nonempty) :
    ∃ yBar : H, (0 : H) ∈ hilbertSubdiff φ yBar ∧ Tendsto y atTop (𝓝 yBar) := by
  obtain ⟨y₀Star, hy₀Star⟩ := hne
  have hanti₀ := antitoneOn_norm_sub_of_zero_mem_hilbertSubdiff hk₀.le hy hy₀Star
  have hseq_ball : ∀ n : ℕ, y (n : ℝ) ∈ closedBall y₀Star ‖y 0 - y₀Star‖ := fun n ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact hanti₀ le_rfl (Nat.cast_nonneg n) (Nat.cast_nonneg n)
  obtain ⟨yBar, _, ns, hns_mono, hyBar_lim⟩ :=
    (isCompact_closedBall y₀Star ‖y 0 - y₀Star‖).tendsto_subseq hseq_ball
  have hφ_lim₁ : Tendsto (fun k : ℕ ↦ φ (y (ns k : ℝ))) atTop (𝓝 (φ yBar)) :=
    (continuous_of_convexOn_univ hφ).continuousAt.tendsto.comp hyBar_lim
  have hφ_lim₂ : Tendsto (fun k : ℕ ↦ φ (y (ns k : ℝ))) atTop (𝓝 (φ y₀Star)) :=
    (tendsto_obj_of_zero_mem_hilbertSubdiff hφ hk₀ hy hy₀Star).comp
      (tendsto_natCast_atTop_atTop.comp hns_mono.tendsto_atTop)
  have hyBar_min : (0 : H) ∈ hilbertSubdiff φ yBar := by
    rw [zero_mem_hilbertSubdiff_iff, tendsto_nhds_unique hφ_lim₁ hφ_lim₂]
    exact zero_mem_hilbertSubdiff_iff.mp hy₀Star
  refine ⟨yBar, hyBar_min, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hanti_bar := antitoneOn_norm_sub_of_zero_mem_hilbertSubdiff hk₀.le hy hyBar_min
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hyBar_lim ε hε
  refine ⟨(ns K : ℝ), fun t ht ↦ ?_⟩
  rw [dist_eq_norm]
  have hK' : ‖y (ns K : ℝ) - yBar‖ < ε := by simpa [dist_eq_norm] using hK K le_rfl
  exact (hanti_bar (Nat.cast_nonneg (ns K)) ((Nat.cast_nonneg (ns K)).trans ht) ht).trans_lt hK'

/-- **Distance-to-`argmin` convergence** along finite-dimensional convex subgradient flows. -/
theorem tendsto_infDist_zero_mem_hilbertSubdiff {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {y : ℝ → H} (hy : IsSubgradientFlowSol φ k₀ y)
    (hne : ({z : H | (0 : H) ∈ hilbertSubdiff φ z}).Nonempty) :
    Tendsto (fun t ↦ Metric.infDist (y t) {z : H | (0 : H) ∈ hilbertSubdiff φ z})
      atTop (𝓝 0) := by
  obtain ⟨yBar, hyBar, hlim⟩ :=
    exists_tendsto_zero_mem_hilbertSubdiff_of_isSubgradientFlowSol hφ hk₀ hy hne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_dist_tendsto_zero.mp hlim) (fun _ ↦ Metric.infDist_nonneg)
    (fun _ ↦ Metric.infDist_le_dist_of_mem hyBar)

end FiniteDimConvergence

end FejerAndBrezisBruck

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def unitVecFinOne : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

private lemma norm_unitVecFinOne : ‖unitVecFinOne‖ = 1 := by
  have hsq : ‖unitVecFinOne‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [unitVecFinOne]
  nlinarith [norm_nonneg unitVecFinOne]

/-- **Non-vacuity witness**: on `EuclideanSpace ℝ (Fin 1)`, `φ x = (1 / 2) * ‖x‖ ^ 2` and
`y t = exp (-t) • e₁` solve `IsSubgradientFlowSol φ 1 y` and converge to `0`. -/
theorem exists_isSubgradientFlowSol_quad_fin_one :
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-t))
    ConvexOn ℝ Set.univ φ ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ hilbertSubdiff φ 0 ∧
      y 0 ≠ 0 ∧
      IsSubgradientFlowSol φ 1 y ∧
      Tendsto y atTop (𝓝 0) := by
  intro φ y
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    rw [show φ = linearRegObj (fun _ ↦ 0) LinearMap.id 0 by ext x; simp [φ, linearRegObj_def]]
    exact convexOn_linearRegObj LinearMap.id 0 (convexOn_const 0 convex_univ)
  have hsub_self : ∀ x : EuclideanSpace ℝ (Fin 1), x ∈ hilbertSubdiff φ x := fun x ↦ by
    rw [mem_hilbertSubdiff_iff_forall_subgradBregmanDiv_nonneg]
    intro u; rw [subgradBregmanDiv_half_norm_sq]; positivity
  have hy_eq : ∀ t : ℝ, y t = Real.exp (-t) • unitVecFinOne := fun t ↦ by
    ext i; fin_cases i; simp [y, unitVecFinOne]
  have hy0_ne : y 0 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h; norm_num [y] at this
  have hderiv : ∀ t : ℝ, HasDerivAt y (-y t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hsmul := hexp.smul_const unitVecFinOne
    rw [neg_smul, ← hy_eq t] at hsmul
    exact hsmul.congr_of_eventuallyEq (Eventually.of_forall hy_eq)
  have hy_cont : Continuous y := by
    rw [show y = fun t ↦ Real.exp (-t) • unitVecFinOne from funext hy_eq]
    exact (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hy_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn y 0 T := fun T _ ↦
    ⟨fun s ↦ -y s, hy_cont.neg.intervalIntegrable 0 T, fun t _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hy_cont.neg.intervalIntegrable 0 t), add_sub_cancel]⟩
  have hy_sol : IsSubgradientFlowSol φ 1 y :=
    isSubgradientFlowSol_of_ae_selector hy_cont.continuousOn hy_ac fun _ _ ↦
      Eventually.of_forall fun t ↦ ⟨hsub_self (y t), by simpa using hderiv t⟩
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    rw [show y = fun t ↦ Real.exp (-t) • unitVecFinOne from funext hy_eq,
      show (0 : EuclideanSpace ℝ (Fin 1)) = (0 : ℝ) • unitVecFinOne by simp]
    exact (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul_const unitVecFinOne
  exact ⟨hφ_conv, hsub_self 0, hy0_ne, hy_sol, hy_lim⟩

/-- **Sharpness witness (`argmin φ = ∅` runaway counterexample)**: on `EuclideanSpace ℝ (Fin 1)`,
`φ x = Real.exp (x 0)` is convex and bounded below, `y t = -log (1 + t) • e₁` solves
`IsSubgradientFlowSol φ 1 y`, and `limsup sSup (subgradLowerLieSet φ 1 (y t)) = 0`, yet
`{z | 0 ∈ hilbertSubdiff φ z} = ∅` and `‖y t‖ → +∞`. -/
theorem subgradientFlow_exp_sharpness_fin_one :
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x 0)
    let y : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ -Real.log (1 + t))
    ConvexOn ℝ Set.univ φ ∧
      BddBelow (Set.range φ) ∧
      IsSubgradientFlowSol φ 1 y ∧
      Filter.limsup (fun t ↦ sSup (subgradLowerLieSet φ 1 (y t))) Filter.atTop = 0 ∧
      {z : EuclideanSpace ℝ (Fin 1) | (0 : EuclideanSpace ℝ (Fin 1)) ∈ hilbertSubdiff φ z} = ∅ ∧
      Tendsto (fun t ↦ ‖y t‖) atTop atTop := by
  intro φ y
  have hφ_conv : ConvexOn ℝ Set.univ φ := ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ by
    simpa [φ] using convexOn_exp.2 (mem_univ (x 0)) (mem_univ (z 0)) ha hb hab⟩
  have hφ_bdd : BddBelow (Set.range φ) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact (Real.exp_pos (x 0)).le⟩
  have hsub_exp : ∀ x : EuclideanSpace ℝ (Fin 1),
      Real.exp (x 0) • unitVecFinOne ∈ hilbertSubdiff φ x := fun x ↦ by
    rw [mem_hilbertSubdiff_iff]
    intro z
    have hinner : ⟪Real.exp (x 0) • unitVecFinOne, z - x⟫_ℝ = Real.exp (x 0) * (z 0 - x 0) := by
      rw [PiLp.inner_apply]; simp [unitVecFinOne, mul_comm]
    rw [hinner]
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z 0 - x 0))
      (Real.exp_pos (x 0)).le
    have hprod : Real.exp (x 0) * Real.exp (z 0 - x 0) = Real.exp (z 0) := by
      rw [← Real.exp_add, add_sub_cancel]
    dsimp only [φ]; linarith
  have hy_eq : ∀ t : ℝ, y t = (-Real.log (1 + t)) • unitVecFinOne := fun t ↦ by
    ext i; fin_cases i; simp [y, unitVecFinOne]
  have hy_cont : ContinuousOn y (Set.Ici 0) := by
    rw [show y = fun t ↦ (-Real.log (1 + t)) • unitVecFinOne from funext hy_eq]
    exact ((ContinuousOn.log (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ by dsimp; linarith [mem_Ici.mp ht]).neg).smul continuousOn_const
  have hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (-((1 + t)⁻¹ • unitVecFinOne)) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (1 + s)) (-(1 + t)⁻¹) t := by
      convert (h1.log hpos.ne').neg using 1; ring
    have hsmul := hlog.smul_const unitVecFinOne
    rw [neg_smul] at hsmul
    exact hsmul.congr_of_eventuallyEq (Eventually.of_forall hy_eq)
  have hy_ac : ∀ T > 0, ODE.IsAbsolutelyContinuousOn y 0 T := fun T hT ↦ by
    let v : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ -((1 + s)⁻¹ • unitVecFinOne)
    have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
      (((continuous_const.add continuous_id).continuousOn.inv₀
        fun s hs ↦ by dsimp; linarith [hs.1]).smul continuousOn_const).neg
    have hv_int : IntervalIntegrable v volume 0 T :=
      (by rwa [uIcc_of_le hT.le] : ContinuousOn v (Set.uIcc 0 T)).intervalIntegrable
    refine ⟨v, hv_int, fun t ht ↦ ?_⟩
    have hsub_u : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hderiv s (hsub_u hs).1)
      (hv_int.mono_set (by rw [uIcc_of_le hT.le]; exact hsub_u)), add_sub_cancel]
  have hy_sol : IsSubgradientFlowSol φ 1 y := by
    refine isSubgradientFlowSol_of_ae_selector (ζ := fun t ↦ (1 + t)⁻¹ • unitVecFinOne)
      hy_cont hy_ac fun _ _ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hexp_yt : Real.exp ((y t) 0) = (1 + t)⁻¹ := by
      have hyt0 : (y t) 0 = -Real.log (1 + t) := rfl
      rw [hyt0, Real.exp_neg, Real.exp_log (by linarith [ht.1] : 0 < 1 + t)]
    exact ⟨by simpa [hexp_yt] using hsub_exp (y t), by simpa [hexp_yt] using hderiv t ht.1⟩
  have hlimsup :
      Filter.limsup (fun t ↦ sSup (subgradLowerLieSet φ 1 (y t))) Filter.atTop = 0 :=
    limsup_sSup_subgradLowerLieSet_eq_zero_of_bddBelow hφ_conv hφ_bdd zero_lt_one hy_sol
  have hempty :
      {z : EuclideanSpace ℝ (Fin 1) |
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ hilbertSubdiff φ z} = ∅ := by
    ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hz
    have hle := zero_mem_hilbertSubdiff_iff.mp hz (WithLp.toLp 2 (fun _ ↦ z 0 - 1))
    exact (Real.exp_lt_exp.mpr (by linarith : z 0 - 1 < z 0)).not_ge hle
  have hnorm_top : Tendsto (fun t ↦ ‖y t‖) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b - 1, fun t ht ↦ by linarith⟩
    refine (Real.tendsto_log_atTop.comp h1).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply]
    rw [hy_eq t, norm_smul, norm_unitVecFinOne, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact ⟨hφ_conv, hφ_bdd, hy_sol, hlimsup, hempty, hnorm_top⟩

end Witnesses

end Optimization
