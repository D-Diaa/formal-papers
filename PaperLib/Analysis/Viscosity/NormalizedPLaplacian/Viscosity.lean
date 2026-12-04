/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.ConeComparison
public import PaperLib.Analysis.Viscosity.NormalizedPLaplacian.Jet
public import PaperLib.Geometry.Euclidean.SmoothBoundary

import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Viscosity Solutions, Armstrong–Smart Equivalence, and Boundary Conditions for $\Delta_p^N$

Viscosity solution theory for the normalized $p$-Laplace equation $-\Delta_p^N u = f$
($1 \le p \le \infty$) on real inner product spaces:
1. **Viscosity subsolutions, supersolutions, and solutions**: `IsNormPLaplaceSubsolOn`,
   `IsNormPLaplaceSupersolOn`, `IsNormPLaplaceSolOn`, local-$C^2$ and semijet equivalences,
   closed-semijet transfer, structural invariances, and $C^2$ bridges.
2. **Armstrong–Smart equivalence (`p = ⊤, f = 0`)**: equivalence with `IsInftySubharmonicOn`
   and `IsInftySuperharmonicOn`.
3. **Boundary predicates and witnesses**: `IsNormPLaplaceDirichletSubsol`,
   `IsNormPLaplaceDirichletSupersol`, `IsNormPLaplaceDirichletSol`, `SatisfiesViscNeumannOn`,
   and concrete positive/negative benchmark witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.PDE.IsNormPLaplaceSubsolOn`, `TauCeti.PDE.IsNormPLaplaceSupersolOn`,
  `TauCeti.PDE.IsNormPLaplaceSolOn`, `TauCeti.PDE.IsInftySubharmonicOn`.
* `TauCeti.PDE.IsNormPLaplaceDirichletSubsol`, `TauCeti.PDE.IsNormPLaplaceDirichletSupersol`,
  `TauCeti.PDE.IsNormPLaplaceDirichletSol`, `TauCeti.PDE.SatisfiesViscNeumannOn`.
* `TauCeti.PDE.radialQuad_isNormPLaplaceDirichletSol_and_neumann`.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE

/-! ### Section 3: Viscosity Subsolutions, Supersolutions, Solutions, and Boundary Conditions -/

section ViscositySolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution, supersolution, and solution of $-\Delta_p^N u = f$ on `Ω`. -/
def IsNormPLaplaceSubsolOn (p : ℝ≥0∞) (Ω : Set E) (f u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
      IsLocalMaxOn (fun y ↦ u y - φ y) Ω x₀ → -upperNormPLaplacian p φ x₀ ≤ f x₀

/-- Viscosity supersolution of $-\Delta_p^N u = f$ on `Ω`. -/
def IsNormPLaplaceSupersolOn (p : ℝ≥0∞) (Ω : Set E) (f u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
      IsLocalMinOn (fun y ↦ u y - φ y) Ω x₀ → f x₀ ≤ -lowerNormPLaplacian p φ x₀

/-- Viscosity solution of $-\Delta_p^N u = f$ on `Ω` (both subsolution and supersolution). -/
def IsNormPLaplaceSolOn (p : ℝ≥0∞) (Ω : Set E) (f u : E → ℝ) : Prop :=
  IsNormPLaplaceSubsolOn p Ω f u ∧ IsNormPLaplaceSupersolOn p Ω f u

theorem isNormPLaplaceSubsolOn_def (p : ℝ≥0∞) (Ω : Set E) (f u : E → ℝ) :
    IsNormPLaplaceSubsolOn p Ω f u = (UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun y ↦ u y - φ y) Ω x₀ →
        -upperNormPLaplacian p φ x₀ ≤ f x₀) := by rw [IsNormPLaplaceSubsolOn]

theorem isNormPLaplaceSupersolOn_def (p : ℝ≥0∞) (Ω : Set E) (f u : E → ℝ) :
    IsNormPLaplaceSupersolOn p Ω f u = (LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun y ↦ u y - φ y) Ω x₀ →
        f x₀ ≤ -lowerNormPLaplacian p φ x₀) := by rw [IsNormPLaplaceSupersolOn]

theorem isNormPLaplaceSolOn_def (p : ℝ≥0∞) (Ω : Set E) (f u : E → ℝ) :
    IsNormPLaplaceSolOn p Ω f u =
      (IsNormPLaplaceSubsolOn p Ω f u ∧ IsNormPLaplaceSupersolOn p Ω f u) := by
  rw [IsNormPLaplaceSolOn]

@[simp, grind =]
theorem isNormPLaplaceSubsolOn_iff {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSubsolOn p Ω f u ↔ UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun y ↦ u y - φ y) Ω x₀ →
        -upperNormPLaplacian p φ x₀ ≤ f x₀ := by rw [isNormPLaplaceSubsolOn_def]

@[simp, grind =]
theorem isNormPLaplaceSupersolOn_iff {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSupersolOn p Ω f u ↔ LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun y ↦ u y - φ y) Ω x₀ →
        f x₀ ≤ -lowerNormPLaplacian p φ x₀ := by rw [isNormPLaplaceSupersolOn_def]

@[grind =]
theorem isNormPLaplaceSolOn_iff {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSolOn p Ω f u ↔
      IsNormPLaplaceSubsolOn p Ω f u ∧ IsNormPLaplaceSupersolOn p Ω f u := by
  rw [isNormPLaplaceSolOn_def]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma isLocalMaxOn_sub_of_touchesFromAboveOn {Ω : Set E} {u φ : E → ℝ} {x₀ : E}
    (ht : TouchesFromAboveOn Ω u φ x₀) : IsLocalMaxOn (fun y ↦ u y - φ y) Ω x₀ := by
  rw [touchesFromAboveOn_iff] at ht; rw [IsLocalMaxOn, IsMaxFilter]
  exact ht.2.2.mono fun _ _ ↦ by linarith [ht.2.1]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma touchesFromAboveOn_add_const_of_isLocalMaxOn {Ω : Set E} {u φ : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hmax : IsLocalMaxOn (fun y ↦ u y - φ y) Ω x₀) :
    TouchesFromAboveOn Ω u (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ := by
  rw [IsLocalMaxOn, IsMaxFilter] at hmax
  exact touchesFromAboveOn_iff.mpr ⟨hx₀, by ring, hmax.mono fun _ _ ↦ by linarith⟩

/-- Negation duality for `IsNormPLaplaceSubsolOn`, `SupersolOn`, and `SolOn`. -/
theorem isNormPLaplaceSubsolOn_neg_iff {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSubsolOn p Ω f u ↔ IsNormPLaplaceSupersolOn p Ω (-f) (-u) := by
  simp only [isNormPLaplaceSubsolOn_iff, isNormPLaplaceSupersolOn_iff,
    lowerSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ hmin ↦ ?_, fun h x₀ hx₀ φ hφ hmax ↦ ?_⟩
  · have hmax : IsLocalMaxOn (fun y ↦ u y - (-φ) y) Ω x₀ := by
      rw [IsLocalMinOn, IsMinFilter] at hmin; rw [IsLocalMaxOn, IsMaxFilter]
      exact hmin.mono fun _ hy ↦ by dsimp only [Pi.neg_apply] at hy ⊢; linarith
    have hres := h x₀ hx₀ (-φ) hφ.neg hmax
    rw [upperNormPLaplacian_neg] at hres; dsimp only [Pi.neg_apply]; linarith
  · have hmin : IsLocalMinOn (fun y ↦ (-u) y - (-φ) y) Ω x₀ := by
      rw [IsLocalMaxOn, IsMaxFilter] at hmax; rw [IsLocalMinOn, IsMinFilter]
      exact hmax.mono fun _ hy ↦ by dsimp only [Pi.neg_apply] at hy ⊢; linarith
    have hres := h x₀ hx₀ (-φ) hφ.neg hmin
    rw [lowerNormPLaplacian_neg] at hres; dsimp only [Pi.neg_apply] at hres; linarith

theorem isNormPLaplaceSupersolOn_neg_iff {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSupersolOn p Ω f u ↔ IsNormPLaplaceSubsolOn p Ω (-f) (-u) := by
  rw [isNormPLaplaceSubsolOn_neg_iff, neg_neg, neg_neg]

theorem isNormPLaplaceSolOn_neg_iff {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSolOn p Ω f u ↔ IsNormPLaplaceSolOn p Ω (-f) (-u) := by
  rw [isNormPLaplaceSolOn_iff, isNormPLaplaceSolOn_iff]
  exact (and_congr isNormPLaplaceSubsolOn_neg_iff isNormPLaplaceSupersolOn_neg_iff).trans and_comm

end ViscositySolutions

section ViscositySolutionsFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma upperNormPLaplaceJet_le_of_strictQuad {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    {x₀ q : E} {X : E →L[ℝ] E} (hq : (q, X) ∈ upperSemijet Ω u x₀)
    (hstep : ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ → StrictTouchesFromAboveOn Ω u φ x₀ →
      -upperNormPLaplacian p φ x₀ ≤ f x₀) :
    -upperNormPLaplaceJet p q X ≤ f x₀ := by
  have hseq : ∀ n : ℕ,
      -upperNormPLaplaceJet p q (X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) ≤ f x₀ :=
    fun n ↦ by
      obtain ⟨hcd, hst, hgrad, hhess⟩ := strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      have hres := hstep _ hcd hst; rwa [upperNormPLaplacian_def, hgrad, hhess] at hres
  have hlim_X : Tendsto (fun n : ℕ ↦ X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
      atTop (𝓝 X) := by
    have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hlim_δ.smul_const (ContinuousLinearMap.id ℝ E))
  exact le_of_tendsto
    (((continuous_upperNormPLaplaceJet_snd p q).neg.tendsto X).comp hlim_X) (.of_forall hseq)

/-- Semijet and local-$C^2$ equivalences for `IsNormPLaplaceSubsolOn` and `SupersolOn`. -/
theorem isNormPLaplaceSubsolOn_iff_upperSemijet {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} :
    IsNormPLaplaceSubsolOn p Ω f u ↔ UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (q : E)
      (X : E →L[ℝ] E), (q, X) ∈ upperSemijet Ω u x₀ → -upperNormPLaplaceJet p q X ≤ f x₀ := by
  rw [isNormPLaplaceSubsolOn_iff]; refine and_congr_right fun _ ↦
    ⟨fun h x₀ hx₀ q X hq ↦ upperNormPLaplaceJet_le_of_strictQuad hq fun φ hcd hst ↦ h x₀ hx₀ φ
      (hcd.contDiffOn.of_le le_top)
      (isLocalMaxOn_sub_of_touchesFromAboveOn hst.touchesFromAboveOn),
    fun h x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hmem := mem_upperSemijet_of_touchesFromAboveOn
    ((hφ.contDiffAt (hΩ.mem_nhds hx₀)).add contDiffAt_const)
    (touchesFromAboveOn_add_const_of_isLocalMaxOn hx₀ hmax)
  have hgrad_add : ∇ (fun y ↦ φ y + (u x₀ - φ x₀)) = ∇ φ := by
    funext y; simp [gradient, fderiv_add_const]
  have hhess_add : hessianOperator (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ = hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_add]
  rw [show ∇ (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ = ∇ φ x₀ from congrFun hgrad_add x₀,
    hhess_add] at hmem
  rw [upperNormPLaplacian_def]
  exact h x₀ hx₀ _ _ hmem

theorem isNormPLaplaceSubsolOn_iff_touchesFromAboveOn {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} :
    IsNormPLaplaceSubsolOn p Ω f u ↔ UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ → -upperNormPLaplacian p φ x₀ ≤ f x₀ := by
  rw [isNormPLaplaceSubsolOn_iff_upperSemijet hΩ]
  exact and_congr_right fun _ ↦
    ⟨fun h x₀ hx₀ φ hφ ht ↦ by
        rw [upperNormPLaplacian_def]
        exact h x₀ hx₀ _ _ (mem_upperSemijet_of_touchesFromAboveOn hφ ht),
     fun h x₀ hx₀ q X hq ↦ upperNormPLaplaceJet_le_of_strictQuad hq fun φ hcd hst ↦
       h x₀ hx₀ φ (hcd.contDiffAt.of_le le_top) hst.touchesFromAboveOn⟩

theorem isNormPLaplaceSupersolOn_iff_lowerSemijet {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} :
    IsNormPLaplaceSupersolOn p Ω f u ↔ LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ (q : E)
      (X : E →L[ℝ] E), (q, X) ∈ lowerSemijet Ω u x₀ → f x₀ ≤ -lowerNormPLaplaceJet p q X := by
  rw [isNormPLaplaceSupersolOn_neg_iff, isNormPLaplaceSubsolOn_iff_upperSemijet hΩ,
    upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ q X hq ↦ ?_, fun h x₀ hx₀ q X hq ↦ ?_⟩
  · have hres := h x₀ hx₀ (-q) (-X) (mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hq)
    rw [upperNormPLaplaceJet_neg, Pi.neg_apply] at hres; linarith
  · have hres := h x₀ hx₀ (-q) (-X)
      (by simpa using mem_upperSemijet_iff_neg_mem_lowerSemijet.mp hq)
    rw [lowerNormPLaplaceJet_neg] at hres; rw [Pi.neg_apply]; linarith

theorem isNormPLaplaceSupersolOn_iff_touchesFromBelowOn {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} :
    IsNormPLaplaceSupersolOn p Ω f u ↔ LowerSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      ContDiffAt ℝ 2 φ x₀ → TouchesFromBelowOn Ω u φ x₀ → f x₀ ≤ -lowerNormPLaplacian p φ x₀ := by
  rw [isNormPLaplaceSupersolOn_neg_iff, isNormPLaplaceSubsolOn_iff_touchesFromAboveOn hΩ,
    upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ ht ↦ ?_, fun h x₀ hx₀ φ hφ ht ↦ ?_⟩
  · have hres := h x₀ hx₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mp ht)
    rw [upperNormPLaplacian_neg, Pi.neg_apply] at hres; linarith
  · have hres := h x₀ hx₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mpr (by simpa using ht))
    rw [lowerNormPLaplacian_neg] at hres; rw [Pi.neg_apply]; linarith

/-- Closed-semijet transfer for `IsNormPLaplaceSubsolOn` and `IsNormPLaplaceSupersolOn`. -/
theorem le_upperNormPLaplaceJet_of_mem_closedUpperSemijet {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} (hu : IsNormPLaplaceSubsolOn p Ω f u) {x₀ q : E} {X : E →L[ℝ] E}
    (hq : (q, X) ∈ closedUpperSemijet Ω u x₀) (hf : ContinuousAt f x₀) :
    -upperNormPLaplaceJet p q X ≤ f x₀ := by
  rw [mem_closedUpperSemijet_iff] at hq
  rcases hq with ⟨_, _, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
  have hjet := (isNormPLaplaceSubsolOn_iff_upperSemijet hΩ).mp hu |>.2
  by_cases hq0 : q = 0
  · subst hq0; exact le_of_tendsto_of_tendsto'
      (((continuous_upperNormPLaplaceJet_snd p 0).neg.tendsto X).comp hXs) (hf.tendsto.comp hxs)
      fun k ↦ (neg_le_neg (upperNormPLaplaceJet_le_zero p (ps k) (Xs k))).trans
        (hjet (xs k) (mem_upperSemijet_iff.mp (hmem k)).1 (ps k) (Xs k) (hmem k))
  · have hev_ne : ∀ᶠ k in atTop, ps k ≠ 0 := by
      filter_upwards [Metric.tendsto_nhds.mp hps (‖q‖ / 2)
        (half_pos (norm_pos_iff.mpr hq0))] with k hk
      intro hpk; rw [hpk, dist_zero_left] at hk; linarith [norm_pos_iff.mpr hq0]
    have hle_ev : ∀ᶠ k in atTop, 0 ≤ f (xs k) - (-normPLaplaceJet p (ps k) (Xs k)) :=
      hev_ne.mono fun k hk ↦ sub_nonneg.mpr <| by
        rw [← upperNormPLaplaceJet_of_ne_zero p hk]
        exact hjet (xs k) (mem_upperSemijet_iff.mp (hmem k)).1 (ps k) (Xs k) (hmem k)
    have hlim := ge_of_tendsto ((hf.tendsto.comp hxs).sub
      (((continuousAt_normPLaplaceJet p hq0 X).neg.tendsto).comp (hps.prodMk_nhds hXs))) hle_ev
    change 0 ≤ f x₀ - (-normPLaplaceJet p q X) at hlim
    rw [upperNormPLaplaceJet_of_ne_zero p hq0]; linarith

theorem le_of_mem_closedUpperSemijet_of_isNormPLaplaceSubsolOn {p : ℝ≥0∞} {Ω : Set E}
    (hΩ : IsOpen Ω) {f u : E → ℝ} (hu : IsNormPLaplaceSubsolOn p Ω f u) {x₀ q : E}
    {X : E →L[ℝ] E} (hq : (q, X) ∈ closedUpperSemijet Ω u x₀) (hq0 : q ≠ 0)
    (hf : ContinuousAt f x₀) : -normPLaplaceJet p q X ≤ f x₀ := by
  rw [← upperNormPLaplaceJet_of_ne_zero p hq0]
  exact le_upperNormPLaplaceJet_of_mem_closedUpperSemijet hΩ hu hq hf

theorem lowerNormPLaplaceJet_le_of_mem_closedLowerSemijet {p : ℝ≥0∞} {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} (hu : IsNormPLaplaceSupersolOn p Ω f u) {x₀ q : E} {Y : E →L[ℝ] E}
    (hq : (q, Y) ∈ closedLowerSemijet Ω u x₀) (hf : ContinuousAt f x₀) :
    f x₀ ≤ -lowerNormPLaplaceJet p q Y := by
  have h := le_upperNormPLaplaceJet_of_mem_closedUpperSemijet hΩ
    (isNormPLaplaceSupersolOn_neg_iff.mp hu)
    (mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hq) hf.neg
  rw [upperNormPLaplaceJet_neg, Pi.neg_apply] at h; linarith

theorem le_of_mem_closedLowerSemijet_of_isNormPLaplaceSupersolOn {p : ℝ≥0∞} {Ω : Set E}
    (hΩ : IsOpen Ω) {f u : E → ℝ} (hu : IsNormPLaplaceSupersolOn p Ω f u) {x₀ q : E}
    {Y : E →L[ℝ] E} (hq : (q, Y) ∈ closedLowerSemijet Ω u x₀) (hq0 : q ≠ 0)
    (hf : ContinuousAt f x₀) : f x₀ ≤ -normPLaplaceJet p q Y := by
  rw [← lowerNormPLaplaceJet_of_ne_zero p hq0]
  exact lowerNormPLaplaceJet_le_of_mem_closedLowerSemijet hΩ hu hq hf

/-- Restriction to open subsets, additive constant shifts, and positive scaling. -/
theorem IsNormPLaplaceSubsolOn.mono {p : ℝ≥0∞} {Ω U : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSubsolOn p Ω f u) (hΩ : IsOpen Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsNormPLaplaceSubsolOn p U f u := by
  rw [isNormPLaplaceSubsolOn_iff_touchesFromAboveOn hU]
  have hu' := (isNormPLaplaceSubsolOn_iff_touchesFromAboveOn hΩ).mp hu
  refine ⟨hu'.1.mono hsub, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rw [touchesFromAboveOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hu'.2 x₀ (hsub hx₀) φ hφ
    (touchesFromAboveOn_iff.mpr ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

theorem IsNormPLaplaceSupersolOn.mono {p : ℝ≥0∞} {Ω U : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSupersolOn p Ω f u) (hΩ : IsOpen Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsNormPLaplaceSupersolOn p U f u :=
  isNormPLaplaceSupersolOn_neg_iff.mpr ((isNormPLaplaceSupersolOn_neg_iff.mp hu).mono hΩ hU hsub)

theorem IsNormPLaplaceSolOn.mono {p : ℝ≥0∞} {Ω U : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSolOn p Ω f u) (hΩ : IsOpen Ω) (hU : IsOpen U) (hsub : U ⊆ Ω) :
    IsNormPLaplaceSolOn p U f u := ⟨hu.1.mono hΩ hU hsub, hu.2.mono hΩ hU hsub⟩

theorem IsNormPLaplaceSubsolOn.add_const {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSubsolOn p Ω f u) (c : ℝ) :
    IsNormPLaplaceSubsolOn p Ω f (fun x ↦ u x + c) := by
  rw [isNormPLaplaceSubsolOn_iff] at hu ⊢
  refine ⟨hu.1.add upperSemicontinuousOn_const, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  rw [IsLocalMaxOn, IsMaxFilter] at hmax
  exact hu.2 x₀ hx₀ φ hφ (hmax.mono fun y hy ↦ by dsimp only at hy ⊢; linarith)

theorem IsNormPLaplaceSupersolOn.add_const {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSupersolOn p Ω f u) (c : ℝ) :
    IsNormPLaplaceSupersolOn p Ω f (fun x ↦ u x + c) := by
  rw [isNormPLaplaceSupersolOn_neg_iff] at hu ⊢
  simpa only [show -(fun x ↦ u x + c) = fun x ↦ (-u) x + (-c) by ext x; simp; ring] using
    hu.add_const (-c)

theorem IsNormPLaplaceSolOn.add_const {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSolOn p Ω f u) (c : ℝ) :
    IsNormPLaplaceSolOn p Ω f (fun x ↦ u x + c) := ⟨hu.1.add_const c, hu.2.add_const c⟩

theorem IsNormPLaplaceSubsolOn.const_smul_of_pos {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSubsolOn p Ω f u) {c : ℝ} (hc : 0 < c) :
    IsNormPLaplaceSubsolOn p Ω (fun x ↦ c * f x) (fun x ↦ c * u x) := by
  rw [isNormPLaplaceSubsolOn_iff] at hu ⊢
  refine ⟨(continuous_const.mul continuous_id).comp_upperSemicontinuousOn hu.1
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le), fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hmax' : IsLocalMaxOn (fun y ↦ u y - (c⁻¹ • φ) y) Ω x₀ := by
    rw [IsLocalMaxOn, IsMaxFilter] at hmax ⊢; refine hmax.mono fun y hy ↦ ?_
    have h1 : u y - (c⁻¹ • φ) y = c⁻¹ * (c * u y - φ y) := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']
    have h2 : u x₀ - (c⁻¹ • φ) x₀ = c⁻¹ * (c * u x₀ - φ x₀) := by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hc.le)
  have hres := hu.2 x₀ hx₀ (c⁻¹ • φ) (hφ.const_smul c⁻¹) hmax'
  rw [upperNormPLaplacian_smul_of_pos p (inv_pos.mpr hc)] at hres
  have hmul := mul_le_mul_of_nonneg_left hres hc.le
  rwa [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul

theorem IsNormPLaplaceSupersolOn.const_smul_of_pos {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSupersolOn p Ω f u) {c : ℝ} (hc : 0 < c) :
    IsNormPLaplaceSupersolOn p Ω (fun x ↦ c * f x) (fun x ↦ c * u x) := by
  rw [isNormPLaplaceSupersolOn_neg_iff] at hu ⊢
  simpa only [show -(fun x ↦ c * f x) = fun x ↦ c * (-f) x by ext x; simp,
    show -(fun x ↦ c * u x) = fun x ↦ c * (-u) x by ext x; simp] using hu.const_smul_of_pos hc

theorem IsNormPLaplaceSolOn.const_smul_of_pos {p : ℝ≥0∞} {Ω : Set E} {f u : E → ℝ}
    (hu : IsNormPLaplaceSolOn p Ω f u) {c : ℝ} (hc : 0 < c) :
    IsNormPLaplaceSolOn p Ω (fun x ↦ c * f x) (fun x ↦ c * u x) :=
  ⟨hu.1.const_smul_of_pos hc, hu.2.const_smul_of_pos hc⟩

/-- Classical $C^2$ bridges for viscosity subsolutions, supersolutions, solutions, and
constants. -/
theorem isNormPLaplaceSubsolOn_of_contDiffOn {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set E}
    (hΩ : IsOpen Ω) {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hsub : ∀ x ∈ Ω, -upperNormPLaplacian p u x ≤ f x) :
    IsNormPLaplaceSubsolOn p Ω f u := by
  rw [isNormPLaplaceSubsolOn_iff_touchesFromAboveOn hΩ]
  refine ⟨hu.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  obtain ⟨hgrad, hhess⟩ := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
    (hu.contDiffAt (hΩ.mem_nhds hx₀)) (mem_upperSemijet_of_touchesFromAboveOn hφ ht)
  by_cases hE : Nontrivial E
  · have hmono := upperNormPLaplaceJet_mono hp1 (∇ u x₀) hhess
    rw [upperNormPLaplacian_def, hgrad]; linarith [hsub x₀ hx₀, upperNormPLaplacian_def p u x₀]
  · rw [not_nontrivial_iff_subsingleton] at hE
    rw [upperNormPLaplacian_def, hgrad, Subsingleton.elim (∇ u x₀) 0,
      Subsingleton.elim (hessianOperator φ x₀) 0]
    have h0 := upperNormPLaplacian_def p u x₀
    rw [Subsingleton.elim (∇ u x₀) 0, Subsingleton.elim (hessianOperator u x₀) 0] at h0
    linarith [hsub x₀ hx₀]

theorem isNormPLaplaceSupersolOn_of_contDiffOn {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set E}
    (hΩ : IsOpen Ω) {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hsup : ∀ x ∈ Ω, f x ≤ -lowerNormPLaplacian p u x) :
    IsNormPLaplaceSupersolOn p Ω f u := by
  rw [isNormPLaplaceSupersolOn_neg_iff]
  refine isNormPLaplaceSubsolOn_of_contDiffOn hp1 hΩ hu.neg fun x hx ↦ ?_
  rw [upperNormPLaplacian_neg]; simp only [Pi.neg_apply]; linarith [hsup x hx]

theorem isNormPLaplaceSolOn_of_contDiffOn_of_upper_lower {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set E}
    (hΩ : IsOpen Ω) {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hsub : ∀ x ∈ Ω, -upperNormPLaplacian p u x ≤ f x)
    (hsup : ∀ x ∈ Ω, f x ≤ -lowerNormPLaplacian p u x) :
    IsNormPLaplaceSolOn p Ω f u :=
  ⟨isNormPLaplaceSubsolOn_of_contDiffOn hp1 hΩ hu hsub,
   isNormPLaplaceSupersolOn_of_contDiffOn hp1 hΩ hu hsup⟩

theorem isNormPLaplaceSolOn_of_contDiffOn {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {f u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hgrad : ∀ x ∈ Ω, ∇ u x ≠ 0)
    (hsol : ∀ x ∈ Ω, -normPLaplacian p u x = f x) :
    IsNormPLaplaceSolOn p Ω f u :=
  isNormPLaplaceSolOn_of_contDiffOn_of_upper_lower hp1 hΩ hu
    (fun x hx ↦ by rw [upperNormPLaplacian_of_gradient_ne_zero p (hgrad x hx), hsol x hx])
    (fun x hx ↦ by rw [lowerNormPLaplacian_of_gradient_ne_zero p (hgrad x hx), hsol x hx])

theorem isNormPLaplaceSolOn_const {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) :
    IsNormPLaplaceSolOn p Ω (fun _ ↦ 0) (fun _ ↦ c) :=
  isNormPLaplaceSolOn_of_contDiffOn_of_upper_lower hp1 hΩ contDiffOn_const
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

omit [FiniteDimensional ℝ E] in
private lemma isLocalMaxOn_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {Ω : Set E}
    {g : E → ℝ} {x₀ : E} :
    IsLocalMaxOn (g ∘ T) (T ⁻¹' Ω) x₀ ↔ IsLocalMaxOn g Ω (T x₀) := by
  have ht1 : Tendsto T (𝓝[T ⁻¹' Ω] x₀) (𝓝[Ω] (T x₀)) :=
    T.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ h ↦ h
  have ht2 : Tendsto T.symm (𝓝[Ω] (T x₀)) (𝓝[T ⁻¹' Ω] x₀) := by
    simpa only [T.symm_apply_apply] using (T.symm.continuous.continuousWithinAt
      (s := Ω) (x := T x₀)).tendsto_nhdsWithin fun z hz ↦ by simpa using hz
  exact ⟨fun h ↦ (ht2.eventually h).mono fun z hz ↦ by simpa using hz,
    fun h ↦ (ht1.eventually h).mono fun y hy ↦ hy⟩

omit [FiniteDimensional ℝ E] in
private lemma upperSemicontinuousOn_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {Ω : Set E}
    {u : E → ℝ} :
    UpperSemicontinuousOn (u ∘ T) (T ⁻¹' Ω) ↔ UpperSemicontinuousOn u Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp T.continuous.continuousOn fun _ hx ↦ hx⟩
  simpa only [Function.comp_def, T.apply_symm_apply] using
    h.comp T.symm.continuous.continuousOn (fun _ hx ↦ by simpa using hx)

/-- Linear-isometry equivariance of `IsNormPLaplaceSubsolOn`, `SupersolOn`, and `SolOn`. -/
theorem isNormPLaplaceSubsolOn_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {p : ℝ≥0∞}
    {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSubsolOn p (T ⁻¹' Ω) (f ∘ T) (u ∘ T) ↔ IsNormPLaplaceSubsolOn p Ω f u := by
  rw [isNormPLaplaceSubsolOn_iff, isNormPLaplaceSubsolOn_iff,
    upperSemicontinuousOn_comp_linearIsometryEquiv_iff T]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ hmax ↦ ?_, fun h x₀ hx₀ φ hφ hmax ↦ ?_⟩
  · have hmaxT : IsLocalMaxOn ((fun z ↦ u z - φ z) ∘ T) (T ⁻¹' Ω) (T.symm x₀) :=
      (isLocalMaxOn_comp_linearIsometryEquiv_iff T).mpr
      (by simpa only [T.apply_symm_apply] using hmax)
    have hres := h (T.symm x₀) (by simpa using hx₀) (φ ∘ T)
      (hφ.comp T.toContinuousLinearEquiv.contDiff.contDiffOn fun _ hx ↦ hx) hmaxT
    rwa [upperNormPLaplacian_comp_linearIsometryEquiv, Function.comp_apply,
      T.apply_symm_apply] at hres
  · have hmaxT : IsLocalMaxOn (fun z ↦ u z - (φ ∘ T.symm) z) Ω (T x₀) :=
      (isLocalMaxOn_comp_linearIsometryEquiv_iff T).mp
        (by simpa only [Function.comp_def, T.symm_apply_apply] using hmax)
    have hres := h (T x₀) hx₀ (φ ∘ T.symm)
      (hφ.comp T.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun _ hx ↦ by simpa using hx)
      hmaxT
    have hlap := upperNormPLaplacian_comp_linearIsometryEquiv T p (φ ∘ T.symm) x₀
    simp only [Function.comp_def, T.symm_apply_apply] at hlap; exact hlap ▸ hres

theorem isNormPLaplaceSupersolOn_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {p : ℝ≥0∞}
    {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSupersolOn p (T ⁻¹' Ω) (f ∘ T) (u ∘ T) ↔ IsNormPLaplaceSupersolOn p Ω f u := by
  rw [isNormPLaplaceSupersolOn_neg_iff, isNormPLaplaceSupersolOn_neg_iff]
  exact isNormPLaplaceSubsolOn_comp_linearIsometryEquiv_iff T (f := -f) (u := -u)

theorem isNormPLaplaceSolOn_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {p : ℝ≥0∞}
    {Ω : Set E} {f u : E → ℝ} :
    IsNormPLaplaceSolOn p (T ⁻¹' Ω) (f ∘ T) (u ∘ T) ↔ IsNormPLaplaceSolOn p Ω f u := by
  rw [isNormPLaplaceSolOn_iff, isNormPLaplaceSolOn_iff,
    isNormPLaplaceSubsolOn_comp_linearIsometryEquiv_iff T,
    isNormPLaplaceSupersolOn_comp_linearIsometryEquiv_iff T]

/-! #### Armstrong–Smart Equivalence (`p = ⊤, f = 0`) -/

/-- Viscosity $\infty$-subharmonicity on `Ω ⊆ E`. -/
def IsInftySubharmonicOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TouchesFromAboveOn Ω u φ x₀ →
    -infinityLaplacian φ x₀ ≤ 0

theorem isInftySubharmonicOn_def (Ω : Set E) (u : E → ℝ) :
    IsInftySubharmonicOn Ω u = (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TouchesFromAboveOn Ω u φ x₀ → -infinityLaplacian φ x₀ ≤ 0) := by rw [IsInftySubharmonicOn]

@[grind =]
theorem isInftySubharmonicOn_iff {Ω : Set E} {u : E → ℝ} :
    IsInftySubharmonicOn Ω u ↔ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TouchesFromAboveOn Ω u φ x₀ → -infinityLaplacian φ x₀ ≤ 0 := by rw [isInftySubharmonicOn_def]

/-- **Armstrong–Smart equivalence**: for upper/lower semicontinuous `u` on open `Ω`,
`IsNormPLaplaceSubsolOn ⊤ Ω (fun _ ↦ 0) u ↔ IsInftySubharmonicOn Ω u` and symmetrically for
supersolutions. -/
theorem isNormPLaplaceSubsolOn_top_zero_iff_isInftySubharmonicOn [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (hu : UpperSemicontinuousOn u Ω) :
    IsNormPLaplaceSubsolOn ⊤ Ω (fun _ ↦ 0) u ↔ IsInftySubharmonicOn Ω u := by
  classical
  rw [isNormPLaplaceSubsolOn_iff_touchesFromAboveOn hΩ, isInftySubharmonicOn_iff]
  refine ⟨fun h x₀ hx₀ φ hφ ht ↦ ?_, fun h ↦ ⟨hu, fun x₀ hx₀ φ hφ ht ↦ ?_⟩⟩
  · have hres := h.2 x₀ hx₀ φ hφ ht
    by_cases hgrad : ∇ φ x₀ = 0; · simp [infinityLaplacian_def, hgrad]
    rw [upperNormPLaplacian_of_gradient_ne_zero ⊤ hgrad, normPLaplacian_top_eq_div hgrad,
      ← infinityLaplacian_def, neg_le] at hres
    by_contra hlt; push Not at hlt
    have hdiv : infinityLaplacian φ x₀ / ‖∇ φ x₀‖ ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hgrad))
    linarith
  · by_cases hgrad : ∇ φ x₀ = 0
    · by_contra hneg; push Not at hneg
      rw [upperNormPLaplacian_def, upperNormPLaplaceJet_def, hgrad] at hneg
      simp only [↓reduceIte] at hneg
      set m : ℝ := -symmMaxEigenvalue (hessianOperator φ x₀); set η : ℝ := m / 8
      have hm_pos : 0 < m := by linarith
      have hη_pos : 0 < η := by positivity
      have hjet := (mem_upperSemijet_iff.mp (mem_upperSemijet_of_touchesFromAboveOn hφ ht)).2.2
        (m / 4) (by positivity)
      rw [hΩ.nhdsWithin_eq hx₀] at hjet
      have hquad : ∀ᶠ y in 𝓝 x₀, u y ≤ u x₀ - 2 * η * ‖y - x₀‖ ^ 2 := hjet.mono fun y hy ↦ by
        have hray := inner_le_symmMaxEigenvalue_mul_norm_sq (hessianOperator φ x₀) (y - x₀)
        rw [hgrad, inner_zero_left, add_zero] at hy
        rw [show symmMaxEigenvalue (hessianOperator φ x₀) = -m from by dsimp [m]; ring] at hray
        have hlin : (1 / 2 : ℝ) * (-m * ‖y - x₀‖ ^ 2) + (m / 4) * ‖y - x₀‖ ^ 2 =
            -(2 * η * ‖y - x₀‖ ^ 2) := by dsimp [η]; ring
        linarith [mul_le_mul_of_nonneg_left hray (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (Filter.inter_mem (hΩ.mem_nhds hx₀) hquad)
      have hK_Ω : closedBall x₀ r ⊆ Ω := fun _ hy ↦ (hr_sub hy).1
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); set e : E := ‖v₀‖⁻¹ • v₀
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
      set δ : ℝ := η * r / 2; have hδ_pos : 0 < δ := by positivity
      set g : E → ℝ := fun y ↦ η * ‖y - x₀‖ ^ 2 - δ * ⟪e, y - x₀⟫_ℝ
      obtain ⟨z, hzK, hz_max⟩ :=
        (hu.mono hK_Ω |>.add (by fun_prop : Continuous g).continuousOn.upperSemicontinuousOn)
          |>.exists_isMaxOn ⟨x₀, mem_closedBall_self hr_pos.le⟩ (isCompact_closedBall x₀ r)
      have hz_ball : z ∈ ball x₀ r := by
        rw [mem_ball, dist_eq_norm]
        refine lt_of_le_of_ne (by simpa [mem_closedBall, dist_eq_norm] using hzK) fun hzr ↦ ?_
        have hle_z : u z ≤ u x₀ - 2 * η * ‖z - x₀‖ ^ 2 := (hr_sub hzK).2
        have hcs : |⟪e, z - x₀⟫_ℝ| ≤ r := by
          simpa [he_norm, hzr] using abs_real_inner_le_norm e (z - x₀)
        have h0 : u x₀ ≤ u z + (η * ‖z - x₀‖ ^ 2 - δ * ⟪e, z - x₀⟫_ℝ) := by
          simpa [g] using hz_max (mem_closedBall_self hr_pos.le)
        rw [hzr] at h0 hle_z
        nlinarith [(abs_le.mp hcs).1, sq_pos_of_pos hr_pos, show δ = η * r / 2 from rfl]
      set ψ : E → ℝ := fun y ↦ (u z + g z) - g y
      have hψ_cd : ContDiff ℝ ⊤ ψ :=
        contDiff_const.sub ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp
          (contDiff_id.sub contDiff_const))).sub
          (contDiff_const.mul ((innerSL ℝ e).contDiff.comp (contDiff_id.sub contDiff_const))))
      have hinf_z := h z (hK_Ω hzK) ψ (hψ_cd.contDiffAt.of_le le_top)
        (touchesFromAboveOn_iff.mpr ⟨hK_Ω hzK, by dsimp [ψ]; ring, by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz_ball)] with y hy
          have hle : u y + g y ≤ u z + g z := hz_max (ball_subset_closedBall hy)
          dsimp only [ψ]; linarith⟩)
      have hψ_grad : ∀ y, ∇ ψ y = δ • e - (2 * η) • (y - x₀) := fun y ↦ by
        have hg_fd : HasFDerivAt g (toDual ℝ E ((2 * η) • (y - x₀) - δ • e)) y := by
          have h1 := ((hasStrictFDerivAt_norm_sq (y - x₀)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).sub_const x₀)).const_mul η
          have h2 :=
            ((innerSL ℝ e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).const_mul δ
          refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
          simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, innerSL_apply_apply, toDual_apply_apply,
            inner_sub_left, real_inner_smul_left,
            smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
        exact (hasGradientAt_iff_hasFDerivAt.mpr (((hasFDerivAt_const (u z + g z) y).sub
          hg_fd).congr_fderiv (ContinuousLinearMap.ext fun _ ↦
            by simp [toDual_apply_apply]))).gradient
      have hψ_hess : hessianOperator ψ z = -(2 * η) • ContinuousLinearMap.id ℝ E := by
        rw [← TauCeti.fderiv_gradient, show ∇ ψ = fun y ↦ δ • e - (2 * η) • (y - x₀) from
          funext hψ_grad]
        exact (((hasFDerivAt_const (δ • e) z).sub (((hasFDerivAt_id z).sub_const x₀).const_smul
          (2 * η))).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [neg_smul])).fderiv
      rw [infinityLaplacian_def, hψ_hess, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_self_eq_norm_sq] at hinf_z
      have hgrad_z0 : ∇ ψ z = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
      have h_eq_dir : δ • e = (2 * η) • (z - x₀) := sub_eq_zero.mp (hψ_grad z ▸ hgrad_z0)
      have h0 : u x₀ ≤ u z + (η * ‖z - x₀‖ ^ 2 - δ * ⟪e, z - x₀⟫_ℝ) := by
        simpa [g] using hz_max (mem_closedBall_self hr_pos.le)
      have h_inner_dir : δ * ⟪e, z - x₀⟫_ℝ = 2 * η * ‖z - x₀‖ ^ 2 := by
        rw [← real_inner_smul_left, h_eq_dir, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hle_z : u z ≤ u x₀ - 2 * η * ‖z - x₀‖ ^ 2 := (hr_sub hzK).2
      have hnorm0 : ‖z - x₀‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))
      have hbad : ‖δ • e‖ = 0 := by rw [h_eq_dir, norm_eq_zero.mp hnorm0, smul_zero, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, he_norm, mul_one] at hbad; linarith
    · rw [upperNormPLaplacian_of_gradient_ne_zero ⊤ hgrad, normPLaplacian_top_eq_div hgrad,
        ← infinityLaplacian_def, show -(infinityLaplacian φ x₀ / ‖∇ φ x₀‖ ^ 2) =
          (-infinityLaplacian φ x₀) / ‖∇ φ x₀‖ ^ 2 from by ring]
      exact div_nonpos_of_nonpos_of_nonneg (h x₀ hx₀ φ hφ ht) (sq_nonneg _)

theorem isNormPLaplaceSupersolOn_top_zero_iff_isInftySuperharmonicOn [Nontrivial E] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LowerSemicontinuousOn u Ω) :
    IsNormPLaplaceSupersolOn ⊤ Ω (fun _ ↦ 0) u ↔ IsInftySuperharmonicOn Ω u := by
  have hsup : IsInftySuperharmonicOn Ω u ↔ IsInftySubharmonicOn Ω (-u) := by
    rw [isInftySuperharmonicOn_iff, isInftySubharmonicOn_iff]
    refine ⟨fun h x₀ hx₀ φ hφ ht ↦ ?_, fun h x₀ hx₀ φ hφ ht ↦ ?_⟩
    · simpa [infinityLaplacian_neg] using
        h x₀ hx₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mpr (by simpa using ht))
    · simpa [infinityLaplacian_neg] using
        h x₀ hx₀ (-φ) hφ.neg (touchesFromBelowOn_iff_neg.mp ht)
  rw [isNormPLaplaceSupersolOn_neg_iff, hsup, show -(fun _ : E ↦ (0 : ℝ)) = fun _ ↦ 0 by ext; simp]
  exact isNormPLaplaceSubsolOn_top_zero_iff_isInftySubharmonicOn hΩ
    (upperSemicontinuousOn_neg_iff.mpr hu)

/-! #### Dirichlet and Viscosity Neumann Boundary Predicates -/

/-- Viscosity Dirichlet subsolution of $-\Delta_p^N u = f$ in `Ω`,
$u \le g$ on $\partial\Omega$. -/
def IsNormPLaplaceDirichletSubsol (p : ℝ≥0∞) (Ω : Set E) (f g u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u (closure Ω) ∧ IsNormPLaplaceSubsolOn p Ω f u ∧
    ∀ x ∈ frontier Ω, u x ≤ g x

/-- Viscosity Dirichlet supersolution of $-\Delta_p^N u = f$ in `Ω`,
$u \ge g$ on $\partial\Omega$. -/
def IsNormPLaplaceDirichletSupersol (p : ℝ≥0∞) (Ω : Set E) (f g u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u (closure Ω) ∧ IsNormPLaplaceSupersolOn p Ω f u ∧
    ∀ x ∈ frontier Ω, g x ≤ u x

/-- Viscosity Dirichlet solution of $-\Delta_p^N u = f$ in `Ω`, $u = g$ on $\partial\Omega$. -/
def IsNormPLaplaceDirichletSol (p : ℝ≥0∞) (Ω : Set E) (f g u : E → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ IsNormPLaplaceSolOn p Ω f u ∧
    ∀ x ∈ frontier Ω, u x = g x

theorem isNormPLaplaceDirichletSubsol_def (p : ℝ≥0∞) (Ω : Set E) (f g u : E → ℝ) :
    IsNormPLaplaceDirichletSubsol p Ω f g u = (UpperSemicontinuousOn u (closure Ω) ∧
      IsNormPLaplaceSubsolOn p Ω f u ∧ ∀ x ∈ frontier Ω, u x ≤ g x) := by
  rw [IsNormPLaplaceDirichletSubsol]

theorem isNormPLaplaceDirichletSupersol_def (p : ℝ≥0∞) (Ω : Set E) (f g u : E → ℝ) :
    IsNormPLaplaceDirichletSupersol p Ω f g u = (LowerSemicontinuousOn u (closure Ω) ∧
      IsNormPLaplaceSupersolOn p Ω f u ∧ ∀ x ∈ frontier Ω, g x ≤ u x) := by
  rw [IsNormPLaplaceDirichletSupersol]

theorem isNormPLaplaceDirichletSol_def (p : ℝ≥0∞) (Ω : Set E) (f g u : E → ℝ) :
    IsNormPLaplaceDirichletSol p Ω f g u = (ContinuousOn u (closure Ω) ∧
      IsNormPLaplaceSolOn p Ω f u ∧ ∀ x ∈ frontier Ω, u x = g x) := by
  rw [IsNormPLaplaceDirichletSol]

@[grind =]
theorem isNormPLaplaceDirichletSubsol_iff {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSubsol p Ω f g u ↔ UpperSemicontinuousOn u (closure Ω) ∧
      IsNormPLaplaceSubsolOn p Ω f u ∧ ∀ x ∈ frontier Ω, u x ≤ g x := by
  rw [isNormPLaplaceDirichletSubsol_def]

@[grind =]
theorem isNormPLaplaceDirichletSupersol_iff {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSupersol p Ω f g u ↔ LowerSemicontinuousOn u (closure Ω) ∧
      IsNormPLaplaceSupersolOn p Ω f u ∧ ∀ x ∈ frontier Ω, g x ≤ u x := by
  rw [isNormPLaplaceDirichletSupersol_def]

@[grind =]
theorem isNormPLaplaceDirichletSol_iff {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSol p Ω f g u ↔ ContinuousOn u (closure Ω) ∧
      IsNormPLaplaceSolOn p Ω f u ∧ ∀ x ∈ frontier Ω, u x = g x := by
  rw [isNormPLaplaceDirichletSol_def]

/-- Equivalence between `IsNormPLaplaceDirichletSol` and subsolution ∧ supersolution. -/
theorem isNormPLaplaceDirichletSol_iff_sub_and_super {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSol p Ω f g u ↔
      IsNormPLaplaceDirichletSubsol p Ω f g u ∧ IsNormPLaplaceDirichletSupersol p Ω f g u := by
  rw [isNormPLaplaceDirichletSol_iff, isNormPLaplaceDirichletSubsol_iff,
    isNormPLaplaceDirichletSupersol_iff, continuousOn_iff_lower_upperSemicontinuousOn,
    isNormPLaplaceSolOn_iff]
  exact ⟨fun ⟨⟨hl, hu⟩, ⟨hsub, hsup⟩, hbd⟩ ↦
      ⟨⟨hu, hsub, fun x hx ↦ (hbd x hx).le⟩, ⟨hl, hsup, fun x hx ↦ (hbd x hx).ge⟩⟩,
    fun ⟨⟨hu, hsub, hle⟩, ⟨hl, hsup, hge⟩⟩ ↦
      ⟨⟨hl, hu⟩, ⟨hsub, hsup⟩, fun x hx ↦ le_antisymm (hle x hx) (hge x hx)⟩⟩

/-- Negation duality and linear-isometry equivariance for Dirichlet predicates. -/
theorem isNormPLaplaceDirichletSubsol_neg_iff {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSubsol p Ω f g u ↔
      IsNormPLaplaceDirichletSupersol p Ω (-f) (-g) (-u) := by
  rw [isNormPLaplaceDirichletSubsol_iff, isNormPLaplaceDirichletSupersol_iff,
    lowerSemicontinuousOn_neg_iff, isNormPLaplaceSubsolOn_neg_iff]
  simp only [Pi.neg_apply, neg_le_neg_iff]

theorem isNormPLaplaceDirichletSupersol_neg_iff {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSupersol p Ω f g u ↔
      IsNormPLaplaceDirichletSubsol p Ω (-f) (-g) (-u) := by
  rw [isNormPLaplaceDirichletSubsol_neg_iff, neg_neg, neg_neg, neg_neg]

theorem isNormPLaplaceDirichletSol_neg_iff {p : ℝ≥0∞} {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSol p Ω f g u ↔ IsNormPLaplaceDirichletSol p Ω (-f) (-g) (-u) := by
  rw [isNormPLaplaceDirichletSol_iff_sub_and_super, isNormPLaplaceDirichletSol_iff_sub_and_super]
  exact (and_congr isNormPLaplaceDirichletSubsol_neg_iff
    isNormPLaplaceDirichletSupersol_neg_iff).trans and_comm

theorem isNormPLaplaceDirichletSubsol_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {p : ℝ≥0∞}
    {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSubsol p (T ⁻¹' Ω) (f ∘ T) (g ∘ T) (u ∘ T) ↔
      IsNormPLaplaceDirichletSubsol p Ω f g u := by
  rw [isNormPLaplaceDirichletSubsol_iff, isNormPLaplaceDirichletSubsol_iff,
    show closure (T ⁻¹' Ω) = T ⁻¹' closure Ω from (T.toHomeomorph.preimage_closure Ω).symm,
    show frontier (T ⁻¹' Ω) = T ⁻¹' frontier Ω from (T.toHomeomorph.preimage_frontier Ω).symm,
    upperSemicontinuousOn_comp_linearIsometryEquiv_iff T,
    isNormPLaplaceSubsolOn_comp_linearIsometryEquiv_iff T]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x hx ↦ by simpa using h (T.symm x) (by simpa using hx), fun h x hx ↦ h (T x) hx⟩

theorem isNormPLaplaceDirichletSupersol_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {p : ℝ≥0∞}
    {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSupersol p (T ⁻¹' Ω) (f ∘ T) (g ∘ T) (u ∘ T) ↔
      IsNormPLaplaceDirichletSupersol p Ω f g u := by
  rw [isNormPLaplaceDirichletSupersol_neg_iff, isNormPLaplaceDirichletSupersol_neg_iff]
  exact isNormPLaplaceDirichletSubsol_comp_linearIsometryEquiv_iff T (f := -f) (g := -g) (u := -u)

theorem isNormPLaplaceDirichletSol_comp_linearIsometryEquiv_iff (T : E ≃ₗᵢ[ℝ] E) {p : ℝ≥0∞}
    {Ω : Set E} {f g u : E → ℝ} :
    IsNormPLaplaceDirichletSol p (T ⁻¹' Ω) (f ∘ T) (g ∘ T) (u ∘ T) ↔
      IsNormPLaplaceDirichletSol p Ω f g u := by
  rw [isNormPLaplaceDirichletSol_iff_sub_and_super, isNormPLaplaceDirichletSol_iff_sub_and_super,
    isNormPLaplaceDirichletSubsol_comp_linearIsometryEquiv_iff T,
    isNormPLaplaceDirichletSupersol_comp_linearIsometryEquiv_iff T]

/-- Viscosity Neumann boundary condition `-∂u/∂ν = gN` on `frontier Ω`. -/
def SatisfiesViscNeumannOn (Ω : Set E) (gN u : E → ℝ) : Prop :=
  ∀ x₀ ∈ frontier Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
    (IsLocalMaxOn (fun y ↦ u y - φ y) (closure Ω) x₀ →
      gN x₀ ≤ -⟪∇ φ x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ) ∧
    (IsLocalMinOn (fun y ↦ u y - φ y) (closure Ω) x₀ →
      -⟪∇ φ x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ ≤ gN x₀)

theorem satisfiesViscNeumannOn_def (Ω : Set E) (gN u : E → ℝ) :
    SatisfiesViscNeumannOn Ω gN u = (∀ x₀ ∈ frontier Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      (IsLocalMaxOn (fun y ↦ u y - φ y) (closure Ω) x₀ →
        gN x₀ ≤ -⟪∇ φ x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ) ∧
      (IsLocalMinOn (fun y ↦ u y - φ y) (closure Ω) x₀ →
        -⟪∇ φ x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ ≤ gN x₀)) := by
  rw [SatisfiesViscNeumannOn]

@[simp, grind =]
theorem satisfiesViscNeumannOn_iff {Ω : Set E} {gN u : E → ℝ} :
    SatisfiesViscNeumannOn Ω gN u ↔ ∀ x₀ ∈ frontier Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      (IsLocalMaxOn (fun y ↦ u y - φ y) (closure Ω) x₀ →
        gN x₀ ≤ -⟪∇ φ x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ) ∧
      (IsLocalMinOn (fun y ↦ u y - φ y) (closure Ω) x₀ →
        -⟪∇ φ x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ ≤ gN x₀) := by
  rw [satisfiesViscNeumannOn_def]

/-- Classical-to-viscosity Neumann consistency on open domains with $C^1$ boundary. -/
theorem satisfiesViscNeumannOn_of_differentiableAt {Ω : Set E} (hΩ : IsOpen Ω)
    (hsm : ∀ x₀ ∈ frontier Ω, EuclideanGeometry.HasSmoothBoundaryAt 1 Ω x₀)
    {gN u : E → ℝ} (hu : ∀ x₀ ∈ frontier Ω, DifferentiableAt ℝ u x₀)
    (hN : ∀ x₀ ∈ frontier Ω, -⟪∇ u x₀, EuclideanGeometry.boundaryOuterNormal Ω x₀⟫_ℝ = gN x₀) :
    SatisfiesViscNeumannOn Ω gN u := fun x₀ hx₀ φ hφ ↦ by
  set ν := EuclideanGeometry.boundaryOuterNormal Ω x₀
  have hν_neg : ⟪ν, -ν⟫_ℝ < 0 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq,
      EuclideanGeometry.norm_boundaryOuterNormal hΩ (hsm x₀ hx₀)]; norm_num
  have hmem_cone : -ν ∈ posTangentConeAt (closure Ω) x₀ := posTangentConeAt_mono subset_closure
    ((EuclideanGeometry.inner_boundaryOuterNormal_nonpos_of_mem_posTangentConeAt
      hΩ (hsm x₀ hx₀)).2 hν_neg)
  have hfd : HasFDerivWithinAt (fun y ↦ u y - φ y) (fderiv ℝ u x₀ - fderiv ℝ φ x₀)
      (closure Ω) x₀ :=
    ((hu x₀ hx₀).hasFDerivAt.sub (hφ.differentiableAt (by norm_num)).hasFDerivAt).hasFDerivWithinAt
  have heval : (fderiv ℝ u x₀ - fderiv ℝ φ x₀) (-ν) = ⟪∇ φ x₀, ν⟫_ℝ - ⟪∇ u x₀, ν⟫_ℝ := by
    simp only [sub_apply, ← inner_gradient_left, inner_neg_right]; ring
  exact ⟨fun hm ↦ by
      have hle := hm.hasFDerivWithinAt_nonpos hfd hmem_cone; rw [heval] at hle
      linarith [hN x₀ hx₀],
    fun hm ↦ by
      have hge := hm.hasFDerivWithinAt_nonneg hfd hmem_cone; rw [heval] at hge
      linarith [hN x₀ hx₀]⟩

end ViscositySolutionsFiniteDim

/-! ### Section 4: Concrete Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma gradient_radialQuad_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2) x = -x := by
  have h : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2) (-x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_const (1 : ℝ) x).sub
      (HasFDerivAt.norm_sq (hasFDerivAt_id x))).mul_const (2⁻¹ : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [toDual_apply_apply])
  exact h.gradient

private lemma hessianOperator_radialQuad_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    hessianOperator (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2) x =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← TauCeti.fderiv_gradient, show ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦
    (1 - ‖y‖ ^ 2) / 2) = fun y ↦ -y from funext gradient_radialQuad_fin2]
  exact (hasFDerivAt_id x).neg.fderiv

private lemma normPLaplacian_radialQuad_fin2 {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 2)) :
    upperNormPLaplacian p (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2) x = -1 ∧
      lowerNormPLaplacian p (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2) x = -1 := by
  classical
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap = -2 := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (-LinearMap.id) = -2
    rw [map_neg, LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  have hmin : symmMinEigenvalue (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = -1 := by
    rw [symmMinEigenvalue_neg, ← one_smul ℝ (ContinuousLinearMap.id ℝ _),
      symmMaxEigenvalue_smul_id]
  have hmax : symmMaxEigenvalue (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = -1 := by
    rw [symmMaxEigenvalue_neg, ← one_smul ℝ (ContinuousLinearMap.id ℝ _),
      symmMinEigenvalue_smul_id]
  rw [upperNormPLaplacian_def, lowerNormPLaplacian_def, gradient_radialQuad_fin2,
    hessianOperator_radialQuad_fin2]
  by_cases hp_top : p = ⊤
  · subst hp_top; by_cases hx : x = 0
    · subst hx; simp [upperNormPLaplaceJet_def, lowerNormPLaplaceJet_def, hmin, hmax]
    · have hnx := neg_ne_zero.mpr hx
      rw [upperNormPLaplaceJet_of_ne_zero ⊤ hnx, lowerNormPLaplaceJet_of_ne_zero ⊤ hnx,
        normPLaplaceJet_def]
      simp only [hnx, ↓reduceIte, neg_apply, ContinuousLinearMap.id_apply, neg_neg,
        inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
      exact ⟨by field_simp [norm_ne_zero_iff.mpr hx], by field_simp [norm_ne_zero_iff.mpr hx]⟩
  · have hpr : p.toReal ≠ 0 := (ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hp_top).ne'
    by_cases hx : x = 0
    · subst hx; rw [neg_zero, upperNormPLaplaceJet_def, lowerNormPLaplaceJet_def]
      by_cases hp2 : p ≤ 2 <;> · simp only [hp_top, hp2, ↓reduceIte, hmin, hmax, htr]
                                 exact ⟨by field_simp [hpr]; ring, by field_simp [hpr]; ring⟩
    · have hnx := neg_ne_zero.mpr hx
      rw [upperNormPLaplaceJet_of_ne_zero p hnx, lowerNormPLaplaceJet_of_ne_zero p hnx,
        normPLaplaceJet_def]
      simp only [hp_top, hnx, ↓reduceIte, neg_apply, ContinuousLinearMap.id_apply, neg_neg,
        inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, htr]
      exact ⟨by field_simp [hpr, norm_ne_zero_iff.mpr hx]; ring,
        by field_simp [hpr, norm_ne_zero_iff.mpr hx]; ring⟩

/-- Positive benchmark witness: for every `1 ≤ p ≤ ∞`, `u(x) = (1 - ‖x‖ ^ 2) / 2` is a
viscosity Dirichlet solution of `-Δ_p^N u = 1` on `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)`
with zero Dirichlet trace and constant Neumann datum `1`. -/
theorem radialQuad_isNormPLaplaceDirichletSol_and_neumann {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 2
    IsNormPLaplaceDirichletSol p Ω (fun _ ↦ 1) (fun _ ↦ 0) u ∧
      SatisfiesViscNeumannOn Ω (fun _ ↦ 1) u := by
  intro Ω u; dsimp only [Ω]
  have hu_cd : ContDiff ℝ ⊤ u := (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2
  refine ⟨?_, ?_⟩
  · rw [isNormPLaplaceDirichletSol_iff]
    refine ⟨hu_cd.continuous.continuousOn, isNormPLaplaceSolOn_of_contDiffOn_of_upper_lower hp1
      isOpen_ball (hu_cd.contDiffOn.of_le le_top)
      (fun x _ ↦ by rw [(normPLaplacian_radialQuad_fin2 hp1 x).1]; norm_num)
      (fun x _ ↦ by rw [(normPLaplacian_radialQuad_fin2 hp1 x).2]; norm_num), fun x hx ↦ ?_⟩
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hx; simp [u, hx]
  · refine satisfiesViscNeumannOn_of_differentiableAt isOpen_ball
      (fun x hx ↦ (EuclideanGeometry.hasSmoothBoundaryAt_ball ⊤ (0 : EuclideanSpace ℝ (Fin 2))
        zero_lt_one hx).of_le le_top)
      (fun x _ ↦ (hu_cd.differentiable (by simp)).differentiableAt) fun x hx ↦ by
        have hν := EuclideanGeometry.boundaryOuterNormal_ball (0 : EuclideanSpace ℝ (Fin 2))
          zero_lt_one hx
        rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
          dist_zero_right] at hx
        rw [gradient_radialQuad_fin2, hν, inv_one, one_smul, sub_zero, inner_neg_left, neg_neg,
          real_inner_self_eq_norm_sq, hx, one_pow]

/-- Negative benchmark witnesses on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isNormPLaplaceSubsolOn_radialQuad_zero {p : ℝ≥0∞} (hp1 : 1 ≤ p) :
    ¬ IsNormPLaplaceSubsolOn p (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ ↦ 0) (fun x ↦ (1 - ‖x‖ ^ 2) / 2) := fun hsub ↦ by
  have hmax : IsLocalMaxOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2 - (1 - ‖y‖ ^ 2) / 2)
      (Metric.ball 0 1) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter]; exact .of_forall fun _ ↦ by simp only [sub_self, le_refl]
  have hle := hsub.2 0 (Metric.mem_ball_self zero_lt_one) _
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2).contDiffOn hmax
  rw [(normPLaplacian_radialQuad_fin2 hp1 0).1] at hle; norm_num at hle

theorem not_isNormPLaplaceSupersolOn_zero_one (p : ℝ≥0∞) :
    ¬ IsNormPLaplaceSupersolOn p (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ ↦ 1) (fun _ ↦ 0) := fun hsup ↦ by
  have hmin : IsLocalMinOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) - 0)
      (Metric.ball 0 1) 0 := by rw [IsLocalMinOn, IsMinFilter]; exact .of_forall fun _ ↦ le_rfl
  have hge := hsup.2 0 (Metric.mem_ball_self zero_lt_one) (fun _ ↦ 0) contDiffOn_const hmin
  rw [lowerNormPLaplacian_const] at hge; norm_num at hge

theorem not_satisfiesViscNeumannOn_radialQuad_two :
    ¬ SatisfiesViscNeumannOn (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (fun _ ↦ 2) (fun x ↦ (1 - ‖x‖ ^ 2) / 2) := fun hN ↦ by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp [x₀]
  have hmax : IsLocalMaxOn
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖y‖ ^ 2) / 2 - (1 - ‖y‖ ^ 2) / 2)
      (closure (Metric.ball 0 1)) x₀ := by
    rw [IsLocalMaxOn, IsMaxFilter]; exact .of_forall fun _ ↦ by simp only [sub_self, le_refl]
  have hle := (hN x₀ hx₀ _
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 2).contDiffAt).1 hmax
  have hν := EuclideanGeometry.boundaryOuterNormal_ball (0 : EuclideanSpace ℝ (Fin 2))
    zero_lt_one hx₀
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
    dist_zero_right] at hx₀
  rw [gradient_radialQuad_fin2, hν, inv_one, one_smul, sub_zero, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq, hx₀, one_pow] at hle; norm_num at hle

end Witnesses

end TauCeti.PDE
