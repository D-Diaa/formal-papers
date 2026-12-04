/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Pointwise De Giorgi--Nash--Moser Harnack Theory and Moser's Liouville Theorem

This file develops the local $H^1_{\mathrm{loc}}$ weak divergence-form solution theory for
second-order uniformly elliptic equations $-\mathrm{div}(a \nabla u) = 0$ with measurable bounded
matrix coefficients $a : \mathbb{R}^n \to \mathbb{R}^{n \times n}$, upgrades Moser's essential
Harnack inequality to a pointwise Harnack inequality on canonical concentric balls
$B_r(x_0) \subset B_{2r}(x_0) \subseteq \Omega$ for the canonical precise representative via
ball chaining, and deduces strong positivity dichotomy, interior oscillation contraction, and
Moser's one-sided and two-sided Liouville theorems on $\mathbb{R}^n$ under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.IsLocallyWeakSolution`: locally $H^1_{\mathrm{loc}}$ weak solutions of
  $-\mathrm{div}(a \nabla u) = 0$ on an arbitrary subset $\Omega \subseteq \mathbb{R}^n$
  (quantified over compactly contained balls $\overline{B_R(x_0)} \subseteq \Omega$).
* `PaperLib.PDE.isLocallyWeakSolution_of_energyFormH1_eq_zero`: global $W^{1,2}(\Omega)$ weak
  solutions induce locally $H^1_{\mathrm{loc}}$ weak solutions.
* `PaperLib.PDE.IsLocallyWeakSolution.continuousOn_preciseRepresentative` and
  `PaperLib.PDE.IsLocallyWeakSolution.ae_eq_preciseRepresentative`: De Giorgi continuity and
  almost-everywhere agreement of the precise representative on open domains.
* `PaperLib.PDE.moserHarnackConstant`,
  `PaperLib.PDE.preciseRepresentative_le_moserHarnackConstant_mul`, and
  `PaperLib.PDE.exists_preciseRepresentative_le_mul_preciseRepresentative`: scale-invariant
  pointwise Moser Harnack inequality on $B_r(x_0) \subset B_{2r}(x_0) \subseteq \Omega$ for
  continuous precise representatives.
* `PaperLib.PDE.IsLocallyWeakSolution.eq_zero_or_pos_preciseRepresentative` and
  `PaperLib.PDE.sSup_sub_sInf_preciseRepresentative_le`: strong Harnack positivity dichotomy on
  preconnected open domains and Moser's interior oscillation contraction.
* `PaperLib.PDE.preciseRepresentative_eq_const_and_ae_eq_of_bddBelow_ae`,
  `PaperLib.PDE.preciseRepresentative_eq_const_and_ae_eq_of_bddAbove_ae`, and
  `PaperLib.PDE.preciseRepresentative_eq_const_and_ae_eq_of_abs_le_ae`: Moser's sharp one-sided and
  two-sided Liouville theorems on $\mathbb{R}^n$ in arbitrary finite dimension.
* `PaperLib.PDE.isLocallyWeakSolution_inner_const`,
  `PaperLib.PDE.exists_unbounded_nonconst_locallyWeakSolution_harmonic`, and
  `PaperLib.PDE.not_isLocallyWeakSolution_norm_sq`: unbounded nonconstant linear harmonic
  solutions showing that the one-sided bound in Moser's Liouville theorem cannot be omitted, and
  non-harmonicity of `x ↦ ‖x‖²`.

## References

* J. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. 80 (1958),
  931--954.
* J. Moser, *A new proof of de Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math. 13 (1960), 457--468.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math. 14
  (1961), 577--591.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Chapter 8.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
  TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.PDE

/-! ### Locally $H^1_{\mathrm{loc}}$ weak divergence solutions and vector-space closure -/

section DefsAndClosure

variable {ι : Type*} [Fintype ι]

/-- A function `u : EuclideanSpace ℝ ι → ℝ` is a **locally $H^1$ weak divergence solution** of
`-div(a ∇u) = 0` on `Ω` with respect to an additive Haar measure `mu` if on every compactly
contained ball `closedBall x₀ R ⊆ Ω` (`R > 0`) it agrees `mu`-almost everywhere on `ball x₀ R` with
a Sobolev function `w ∈ W^{1,2}(B_R(x₀), mu)` whose principal energy form vanishes against
`W^{1,2}_0(B_R(x₀), mu)`. -/
def IsLocallyWeakSolution (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Ω : Set (EuclideanSpace ℝ ι)) (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ ι, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
    ∃ w : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2,
      (W1p.value w : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x₀ R)] u ∧
      ∀ v : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2,
        energyFormH1 a 0 0 w (v : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) = 0

variable {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- Logical equivalence unfolding `IsLocallyWeakSolution`. -/
lemma isLocallyWeakSolution_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ} :
    IsLocallyWeakSolution mu Ω a u ↔
      ∀ x₀ : EuclideanSpace ℝ ι, ∀ R : ℝ, 0 < R → closedBall x₀ R ⊆ Ω →
        ∃ w : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2,
          (W1p.value w : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x₀ R)] u ∧
          ∀ v : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2,
            energyFormH1 a 0 0 w (v : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) = 0 :=
  Iff.rfl

/-- Every global weak solution `u ∈ W^{1,2}(Ω, mu)` of `energyFormH1 a 0 0 u v = 0` for all
`v ∈ W^{1,2}_0(Ω, mu)` induces a locally $H^1$ weak divergence solution on `Ω`. -/
theorem isLocallyWeakSolution_of_energyFormH1_eq_zero {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) :
    IsLocallyWeakSolution mu (Omega : Set (EuclideanSpace ℝ ι)) a (W1p.value u) := by
  rw [isLocallyWeakSolution_iff]
  intro x₀ R _ hsub
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have hB : B ≤ Omega := ball_subset_closedBall.trans hsub
  refine ⟨W1p.restrictL hB u, W1p.value_restrictL_ae hB u, fun v ↦ ?_⟩
  rw [energyFormH1_restrictL a 0 0 hB u v]
  exact hu (W1p0.extendByZeroL hB v)

/-- Vacuously, every function is a locally $H^1$ weak divergence solution on the empty set. -/
@[simp]
theorem isLocallyWeakSolution_empty (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) :
    IsLocallyWeakSolution mu ∅ a u := by
  rw [isLocallyWeakSolution_iff]
  intro x₀ R hR hsub
  exact False.elim (hsub (mem_closedBall_self hR.le))

/-- Every constant function is a locally $H^1$ weak divergence solution on any set `Ω`. -/
@[simp]
theorem isLocallyWeakSolution_const (Ω : Set (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (c : ℝ) :
    IsLocallyWeakSolution mu Ω a (fun _ ↦ c) := by
  rw [isLocallyWeakSolution_iff]
  intro x₀ R _ _
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨W1p.const c, ?_, fun v ↦ ?_⟩
  · rw [W1p.value_const]
    exact Lp.coeFn_const 2 (mu.restrict (ball x₀ R)) c
  · have h0 : W1p.const (mu := mu) (Omega := B) (p := 2) c = 0 + W1p.const c := (zero_add _).symm
    rw [h0, energyFormH1_add_const_left, energyFormH1_zero_left]

/-- The zero function `0` is a locally $H^1$ weak divergence solution on any set `Ω`. -/
@[simp]
theorem isLocallyWeakSolution_zero (Ω : Set (EuclideanSpace ℝ ι))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :
    IsLocallyWeakSolution mu Ω a 0 :=
  isLocallyWeakSolution_const Ω a 0

/-- Locally $H^1$ weak divergence solutions are closed under `mu`-almost-everywhere congruence on
`Ω`. -/
theorem IsLocallyWeakSolution.congr_ae {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u₁ u₂ : EuclideanSpace ℝ ι → ℝ}
    (hu₁ : IsLocallyWeakSolution mu Ω a u₁) (h : u₁ =ᵐ[mu.restrict Ω] u₂) :
    IsLocallyWeakSolution mu Ω a u₂ := by
  rw [isLocallyWeakSolution_iff] at hu₁ ⊢
  intro x₀ R hR hsub
  obtain ⟨w, hw, heq⟩ := hu₁ x₀ R hR hsub
  exact ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hsub) h),
    heq⟩

/-- Locally $H^1$ weak divergence solutions restrict to smaller subsets. -/
theorem IsLocallyWeakSolution.mono {Ω₁ Ω₂ : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω₂ a u) (hΩ : Ω₁ ⊆ Ω₂) :
    IsLocallyWeakSolution mu Ω₁ a u := by
  rw [isLocallyWeakSolution_iff] at hu ⊢
  intro x₀ R hR hsub
  exact hu x₀ R hR (hsub.trans hΩ)

/-- Locally $H^1$ weak divergence solutions are closed under scalar multiplication. -/
theorem IsLocallyWeakSolution.smul {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) (r : ℝ) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ r * u x) := by
  rw [isLocallyWeakSolution_iff] at hu ⊢
  intro x₀ R hR hsub
  obtain ⟨w, hw, heq⟩ := hu x₀ R hR hsub
  refine ⟨r • w, ?_, fun v ↦ ?_⟩
  · filter_upwards [W1p.value_smul_ae r w, hw] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  · rw [energyFormH1_smul_left, heq v, mul_zero]

/-- Locally $H^1$ weak divergence solutions are closed under negation. -/
theorem IsLocallyWeakSolution.neg {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ -u x) := by
  simpa only [neg_one_mul] using hu.smul (-1)

/-- Locally $H^1$ weak divergence solutions are closed under adding a constant. -/
theorem IsLocallyWeakSolution.add_const {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) (c : ℝ) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ u x + c) := by
  rw [isLocallyWeakSolution_iff] at hu ⊢
  intro x₀ R hR hsub
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  have : IsFiniteMeasure (mu.restrict (B : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨w, hw, heq⟩ := hu x₀ R hR hsub
  refine ⟨w + W1p.const c, ?_, fun v ↦ ?_⟩
  · filter_upwards [W1p.value_add_const_ae w c, hw] with x hx1 hx2
    rw [hx1, hx2]
  · rw [energyFormH1_add_const_left, heq v]

/-- Locally $H^1$ weak divergence solutions are closed under subtracting a constant. -/
theorem IsLocallyWeakSolution.sub_const {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) (c : ℝ) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ u x - c) := by
  simpa only [sub_eq_add_neg] using hu.add_const (-c)

/-- Locally $H^1$ weak divergence solutions are closed under affine reflection `x ↦ c - u x`. -/
theorem IsLocallyWeakSolution.const_sub {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) (c : ℝ) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ c - u x) := by
  simpa only [sub_eq_neg_add] using hu.neg.add_const c

/-- Locally $H^1$ weak divergence solutions are closed under addition whenever `a` is
`mu`-measurable and essentially bounded as a bilinear form on every compactly contained ball
`closedBall x₀ R ⊆ Ω`. -/
theorem IsLocallyWeakSolution.add {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u₁ u₂ : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (ha_bound : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω →
      ∃ Lam : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ R),
        ∀ η ξ : EuclideanSpace ℝ ι, |dotProduct η ((a x).mulVec ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hu₁ : IsLocallyWeakSolution mu Ω a u₁) (hu₂ : IsLocallyWeakSolution mu Ω a u₂) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ u₁ x + u₂ x) := by
  rw [isLocallyWeakSolution_iff] at hu₁ hu₂ ⊢
  intro x₀ R hR hsub
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  obtain ⟨w₁, hw₁, heq₁⟩ := hu₁ x₀ R hR hsub
  obtain ⟨w₂, hw₂, heq₂⟩ := hu₂ x₀ R hR hsub
  obtain ⟨Lam, hLam_ae⟩ := ha_bound x₀ R hR hsub
  refine ⟨w₁ + w₂, ?_, fun v ↦ ?_⟩
  · filter_upwards [W1p.value_add_ae w₁ w₂, hw₁, hw₂] with x hx hx₁ hx₂
    rw [hx, Pi.add_apply, hx₁, hx₂]
  · have hcoeff : MemLp
        (fun x ↦ energyIntegrand (a x)
          ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x))
        ⊤ (mu.restrict B) := by
      refine memLp_top_of_bound (f := fun x ↦ energyIntegrand (a x) 0 0)
        (aestronglyMeasurable_energyIntegrand (ha x₀ R hR hsub) aestronglyMeasurable_const
          aestronglyMeasurable_const)
        (max Lam 0) ?_
      filter_upwards [hLam_ae] with x hx
      simpa only [add_zero] using opNorm_energyIntegrand_le_of_bounds (le_max_right Lam 0)
        (fun η ξ ↦ (hx η ξ).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Lam 0) (norm_nonneg η)) (norm_nonneg ξ)))
        (beta := 0) (gamma := 0) norm_zero.le norm_zero.le
    rw [energyFormH1_add_left hcoeff, heq₁ v, heq₂ v, add_zero]

/-- Locally $H^1$ weak divergence solutions are closed under subtraction whenever `a` is
`mu`-measurable and essentially bounded as a bilinear form on every compactly contained ball
`closedBall x₀ R ⊆ Ω`. -/
theorem IsLocallyWeakSolution.sub {Ω : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u₁ u₂ : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (ha_bound : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω →
      ∃ Lam : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ R),
        ∀ η ξ : EuclideanSpace ℝ ι, |dotProduct η ((a x).mulVec ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hu₁ : IsLocallyWeakSolution mu Ω a u₁) (hu₂ : IsLocallyWeakSolution mu Ω a u₂) :
    IsLocallyWeakSolution mu Ω a (fun x ↦ u₁ x - u₂ x) := by
  simpa only [sub_eq_add_neg] using hu₁.add ha ha_bound hu₂.neg

/-- Every locally $H^1$ weak divergence solution on an open set `Ω` is locally integrable on `Ω`. -/
theorem IsLocallyWeakSolution.locallyIntegrableOn {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) :
    LocallyIntegrableOn u Ω mu := by
  intro x hx
  obtain ⟨R, hR, hBΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hhalf_pos : 0 < R / 2 := half_pos hR
  have hclosed : closedBall x (R / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hBΩ
  obtain ⟨w, hw, -⟩ := (isLocallyWeakSolution_iff.1 hu) x (R / 2) hhalf_pos hclosed
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x (R / 2), isOpen_ball⟩
  obtain ⟨s, hs, hint⟩ := W1p.integrableAtFilter_value_of_mem (Omega := B) w
    (mem_ball_self hhalf_pos)
  refine ⟨s ∩ ball x (R / 2), mem_nhdsWithin_of_mem_nhds (inter_mem hs (ball_mem_nhds x hhalf_pos)),
    ?_⟩
  exact (hint.mono_set inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right hw)

end DefsAndClosure

/-! ### Continuity and almost-everywhere agreement of the precise representative -/

section PreciseRepresentativeBasic

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- Pointwise upgrade of an almost-everywhere inequality between functions continuous on an open
set under an additive Haar measure. -/
private lemma le_on_of_continuousOn_of_ae_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {mu : Measure X} [mu.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U)
    {f g : X → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hle : ∀ᵐ z ∂mu.restrict U, f z ≤ g z) :
    ∀ z ∈ U, f z ≤ g z := by
  intro z hz
  by_contra! hgt
  have hcont : ContinuousAt (fun w ↦ f w - g w) z := (hf.sub hg).continuousAt (hU.mem_nhds hz)
  have hnhds : {w | w ∈ U ∧ 0 < f w - g w} ∈ 𝓝 z :=
    inter_mem (hU.mem_nhds hz) (hcont.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.2 hgt)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have : NeBot (ae (mu.restrict (ball z δ))) :=
    ae_restrict_neBot.2 (isOpen_ball.measure_ne_zero mu ⟨z, mem_ball_self hδ⟩)
  have hae : ∀ᵐ w ∂mu.restrict (ball z δ), f w ≤ g w ∧ w ∈ ball z δ :=
    (ae_restrict_of_ae_restrict_of_subset (fun w hw ↦ (hball hw).1) hle).and
      (self_mem_ae_restrict measurableSet_ball)
  obtain ⟨w, hfw, hw⟩ := hae.exists
  linarith [(hball hw).2]

/-- Every locally $H^1$ weak divergence solution on an open set `Ω` agrees `mu`-almost everywhere on
`Ω` with its precise representative. -/
theorem IsLocallyWeakSolution.ae_eq_preciseRepresentative {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) :
    u =ᵐ[mu.restrict Ω] preciseRepresentative mu u :=
  ae_eq_restrict_preciseRepresentative hΩ (hu.locallyIntegrableOn hΩ)

/-- On an open set `Ω` where `preciseRepresentative mu u` is continuous, subtracting a constant `c`
commutes pointwise on `Ω` with taking the precise representative. -/
theorem IsLocallyWeakSolution.eqOn_preciseRepresentative_sub_const {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) (hcont : ContinuousOn (preciseRepresentative mu u) Ω)
    (c : ℝ) :
    EqOn (preciseRepresentative mu (fun x ↦ u x - c))
      (fun x ↦ preciseRepresentative mu u x - c) Ω :=
  eqOn_preciseRepresentative_of_continuousOn hΩ
    ((hu.locallyIntegrableOn hΩ).sub (locallyIntegrableOn_const c))
    ((hu.ae_eq_preciseRepresentative hΩ).mono fun _ hx ↦ congrArg (· - c) hx)
    (hcont.sub continuousOn_const)

/-- On an open set `Ω` where `preciseRepresentative mu u` is continuous, affine reflection
`x ↦ c - u x` commutes pointwise on `Ω` with taking the precise representative. -/
theorem IsLocallyWeakSolution.eqOn_preciseRepresentative_const_sub {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsLocallyWeakSolution mu Ω a u) (hcont : ContinuousOn (preciseRepresentative mu u) Ω)
    (c : ℝ) :
    EqOn (preciseRepresentative mu (fun x ↦ c - u x))
      (fun x ↦ c - preciseRepresentative mu u x) Ω :=
  eqOn_preciseRepresentative_of_continuousOn hΩ
    ((locallyIntegrableOn_const c).sub (hu.locallyIntegrableOn hΩ))
    ((hu.ae_eq_preciseRepresentative hΩ).mono fun _ hx ↦ congrArg (c - ·) hx)
    (continuousOn_const.sub hcont)

end PreciseRepresentativeBasic

/-! ### Pointwise Moser Harnack inequality, strong positivity, and oscillation contraction -/

section MoserConstant

/-- Scale-invariant constant `C_H ≥ 1` for the pointwise Moser Harnack inequality on canonical
concentric balls `B_r(x₀) ⊂ B_{2r}(x₀) ⊆ Ω` in dimension `n ≥ 1`, depending only on the index type
`ι`, the Haar measure `mu`, and the ellipticity constants `lam, Lam`. -/
def moserHarnackConstant (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure] (lam Lam : ℝ) : ℝ :=
  (max (TauCeti.PDE.exists_ae_ae_value_le_mul_value (ι := ι) (mu := mu) (lam := lam)
    (Lam := Lam)).choose 1) ^ Nat.ceil (64 * √(Fintype.card ι : ℝ))

/-- The Moser Harnack constant satisfies `1 ≤ C_H`. -/
theorem one_le_moserHarnackConstant (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure] (lam Lam : ℝ) :
    1 ≤ moserHarnackConstant ι mu lam Lam :=
  one_le_pow₀ (le_max_right _ 1)

end MoserConstant

section HarnackAndLiouville

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {lam Lam : ℝ}

/-- **De Giorgi continuity for locally $H^1$ weak solutions.** In any finite dimension `n ≥ 0`,
if `a` is uniformly elliptic on an open set `Ω` and `mu`-measurable on compactly contained balls
in `Ω`, then the precise representative of every locally $H^1$ weak divergence solution `u` is
continuous on `Ω`. -/
theorem IsLocallyWeakSolution.continuousOn_preciseRepresentative
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) :
    ContinuousOn (preciseRepresentative mu u) Ω := by
  intro x hx
  obtain ⟨R, hR, hBΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hhalf_pos : 0 < R / 2 := half_pos hR
  have hclosed : closedBall x (R / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hBΩ
  have hopen : ball x (R / 2) ⊆ Ω := ball_subset_closedBall.trans hclosed
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x (R / 2), isOpen_ball⟩
  obtain ⟨w, hw, heq⟩ := (isLocallyWeakSolution_iff.1 hu) x (R / 2) hhalf_pos hclosed
  have hcontB : ContinuousOn (preciseRepresentative mu (W1p.value w)) B :=
    TauCeti.PDE.continuousOn_preciseRepresentative (h.mono_set hopen)
      (ha x (R / 2) hhalf_pos hclosed) heq
  have heqOn : EqOn (preciseRepresentative mu u) (preciseRepresentative mu (W1p.value w))
      (ball x (R / 2)) := fun y hy ↦
    preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds hy) hw.symm
  exact ((hcontB.congr heqOn).continuousAt (ball_mem_nhds x hhalf_pos)).continuousWithinAt

/-- Single-ball pointwise Moser Harnack inequality at the raw `16√n` dilation factor on a compactly
contained ball `closedBall x₀ (16√n r) ⊆ Ω`. -/
private lemma preciseRepresentative_le_baseMoser_mul [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ (16 * √(Fintype.card ι) * r) ⊆ Ω)
    (hu0 : ∀ᵐ z ∂mu.restrict (ball x₀ (16 * √(Fintype.card ι) * r)), 0 ≤ u z) :
    ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      preciseRepresentative mu u y ≤
        max (TauCeti.PDE.exists_ae_ae_value_le_mul_value (ι := ι) (mu := mu) (lam := lam)
          (Lam := Lam)).choose 1 * preciseRepresentative mu u x := by
  set C₀ := (TauCeti.PDE.exists_ae_ae_value_le_mul_value (ι := ι) (mu := mu) (lam := lam)
    (Lam := Lam)).choose
  obtain ⟨_, hC₀_spec⟩ := (TauCeti.PDE.exists_ae_ae_value_le_mul_value (ι := ι) (mu := mu)
    (lam := lam) (Lam := Lam)).choose_spec
  set C₁ := max C₀ 1
  have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
  set R := 16 * √(Fintype.card ι) * r
  have hsqrt_pos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hsqrt_ge : 1 ≤ √(Fintype.card ι : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hR : 0 < R := by positivity
  have hball_open : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hball
  have hrR : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (by nlinarith)
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  obtain ⟨w, hw, heq⟩ := (isLocallyWeakSolution_iff.1 hu) x₀ R hR hball
  have hu_cont : ContinuousOn (preciseRepresentative mu u) Ω :=
    hu.continuousOn_preciseRepresentative hΩ h ha
  have hu_ae_R : u =ᵐ[mu.restrict (ball x₀ R)] preciseRepresentative mu u :=
    ae_restrict_of_ae_restrict_of_subset hball_open (hu.ae_eq_preciseRepresentative hΩ)
  have hw_pr : (W1p.value w : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x₀ R)]
      preciseRepresentative mu u := hw.trans hu_ae_R
  have hw0 : ∀ᵐ z ∂mu.restrict U, 0 ≤ W1p.value w z := by
    filter_upwards [hw, hu0] with z hzw hzu
    rwa [hzw]
  have hpr_nonneg_R : ∀ z ∈ ball x₀ R, 0 ≤ preciseRepresentative mu u z :=
    le_on_of_continuousOn_of_ae_le (mu := mu) isOpen_ball continuousOn_const
      (hu_cont.mono hball_open)
      (by filter_upwards [hu0, hu_ae_R] with z hz hzu; rwa [← hzu])
  have hae := hC₀_spec (Omega := U) (h.mono_set hball_open) (ha x₀ R hR hball) heq hw0 subset_rfl
  have hw_pr_r : (W1p.value w : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict (ball x₀ r)]
      preciseRepresentative mu u := ae_restrict_of_ae_restrict_of_subset hrR hw_pr
  have hae_y : ∀ᵐ x ∂mu.restrict (ball x₀ r), ∀ y ∈ ball x₀ r,
      preciseRepresentative mu u y ≤ C₁ * preciseRepresentative mu u x := by
    filter_upwards [hae, hw_pr_r, self_mem_ae_restrict measurableSet_ball] with x hx hwx hxr
    refine le_on_of_continuousOn_of_ae_le (mu := mu) isOpen_ball
      (hu_cont.mono (hrR.trans hball_open)) continuousOn_const ?_
    filter_upwards [hx, hw_pr_r] with y hxy hwy
    have hux_nonneg : 0 ≤ preciseRepresentative mu u x := hpr_nonneg_R x (hrR hxr)
    rw [hwy, hwx] at hxy
    exact hxy.trans (mul_le_mul_of_nonneg_right hC₀_le hux_nonneg)
  intro x hx y hy
  exact le_on_of_continuousOn_of_ae_le (mu := mu) isOpen_ball continuousOn_const
    ((hu_cont.mono (hrR.trans hball_open)).const_smul C₁)
    (hae_y.mono fun z hz ↦ hz y hy) x hx

/-- **Pointwise Moser Harnack inequality (pointwise form).** On any ball `B_r(x₀)` whose concentric
double `B_{2r}(x₀)` lies in `Ω` and where `u ≥ 0` almost everywhere, the continuous precise
representative satisfies `0 ≤ ũ(y) ≤ C_H ũ(x)` for all `x, y ∈ B_r(x₀)`. -/
theorem preciseRepresentative_le_moserHarnackConstant_mul [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ (2 * r) ⊆ Ω)
    (hu0 : ∀ᵐ z ∂mu.restrict (ball x₀ (2 * r)), 0 ≤ u z) :
    ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      0 ≤ preciseRepresentative mu u y ∧
        preciseRepresentative mu u y ≤
          moserHarnackConstant ι mu lam Lam * preciseRepresentative mu u x := by
  have hu_cont : ContinuousOn (preciseRepresentative mu u) Ω :=
    hu.continuousOn_preciseRepresentative hΩ h ha
  have hu_ae_2r : u =ᵐ[mu.restrict (ball x₀ (2 * r))] preciseRepresentative mu u :=
    ae_restrict_of_ae_restrict_of_subset hball (hu.ae_eq_preciseRepresentative hΩ)
  have hpr_nonneg_2r : ∀ z ∈ ball x₀ (2 * r), 0 ≤ preciseRepresentative mu u z :=
    le_on_of_continuousOn_of_ae_le (mu := mu) isOpen_ball continuousOn_const (hu_cont.mono hball)
      (by filter_upwards [hu0, hu_ae_2r] with z hz hzu; rwa [← hzu])
  have hr2r : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  set C₁ := max (TauCeti.PDE.exists_ae_ae_value_le_mul_value (ι := ι) (mu := mu) (lam := lam)
    (Lam := Lam)).choose 1
  have hC₁_nonneg : 0 ≤ C₁ := zero_le_one.trans (le_max_right _ 1)
  have hsqrt_pos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hsqrt_ge : 1 ≤ √(Fintype.card ι : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  set N : ℕ := Nat.ceil (64 * √(Fintype.card ι : ℝ))
  have hN_ge : 64 * √(Fintype.card ι : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set ρ : ℝ := r / (32 * √(Fintype.card ι : ℝ))
  have hρ : 0 < ρ := by positivity
  have h16ρ : 16 * √(Fintype.card ι : ℝ) * ρ = r / 2 := by
    dsimp only [ρ]
    field_simp [hsqrt_pos.ne']
    ring
  intro x hx y hy
  refine ⟨hpr_nonneg_2r y (hr2r hy), ?_⟩
  let z : ℕ → EuclideanSpace ℝ ι := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) • x + ((k : ℝ) / (N : ℝ)) • y
  have hz_ball : ∀ k ≤ N, z k ∈ ball x₀ r := by
    intro k hk
    set t : ℝ := (k : ℝ) / (N : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hN_pos.le
    have ht1 : t ≤ 1 := (div_le_one hN_pos).2 (Nat.cast_le.2 hk)
    have hx' : ‖x - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hy
    rw [mem_ball, dist_eq_norm]
    have hsub : z k - x₀ = (1 - t) • (x - x₀) + t • (y - x₀) := by
      dsimp only [z, t]
      module
    rw [hsub]
    calc ‖(1 - t) • (x - x₀) + t • (y - x₀)‖
        ≤ ‖(1 - t) • (x - x₀)‖ + ‖t • (y - x₀)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x - x₀‖ + t * ‖y - x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1), Real.norm_of_nonneg ht0]
      _ < (1 - t) * r + t * r := by
          rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
          · rw [← ht_eq]; linarith
          · nlinarith
      _ = r := by ring
  have hstep : ∀ k < N,
      preciseRepresentative mu u (z (k + 1)) ≤ C₁ * preciseRepresentative mu u (z k) := by
    intro k hk
    have hzk : z k ∈ ball x₀ r := hz_ball k hk.le
    have hclosed_2r : closedBall (z k) (16 * √(Fintype.card ι) * ρ) ⊆ ball x₀ (2 * r) := by
      intro w hw
      rw [h16ρ, mem_closedBall] at hw
      rw [mem_ball] at hzk ⊢
      linarith [dist_triangle w (z k) x₀]
    have hnext : z (k + 1) ∈ ball (z k) ρ := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : z (k + 1) - z k = ((1 : ℝ) / (N : ℝ)) • (y - x) := by
        dsimp only [z]
        rw [Nat.cast_add, Nat.cast_one]
        have h1 : (1 - ((k : ℝ) + 1) / (N : ℝ)) - (1 - (k : ℝ) / (N : ℝ)) = -((1 : ℝ) / (N : ℝ)) :=
          by ring
        have h2 : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (1 : ℝ) / (N : ℝ) := by ring
        calc (1 - ((k : ℝ) + 1) / (N : ℝ)) • x + (((k : ℝ) + 1) / (N : ℝ)) • y -
              ((1 - (k : ℝ) / (N : ℝ)) • x + ((k : ℝ) / (N : ℝ)) • y)
            = ((1 - ((k : ℝ) + 1) / (N : ℝ)) - (1 - (k : ℝ) / (N : ℝ))) • x +
                (((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ)) • y := by module
          _ = (-((1 : ℝ) / (N : ℝ))) • x + ((1 : ℝ) / (N : ℝ)) • y := by rw [h1, h2]
          _ = ((1 : ℝ) / (N : ℝ)) • (y - x) := by module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have hdist_yx : dist y x < 2 * r := by
        have hx' : dist x₀ x < r := by rwa [dist_comm, ← mem_ball]
        have hy' : dist y x₀ < r := mem_ball.1 hy
        linarith [dist_triangle y x₀ x]
      calc (1 / (N : ℝ)) * dist y x
          < (1 / (N : ℝ)) * (2 * r) := mul_lt_mul_of_pos_left hdist_yx (by positivity)
        _ = 2 * r / (N : ℝ) := by ring
        _ ≤ 2 * r / (64 * √(Fintype.card ι : ℝ)) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
        _ = ρ := by dsimp only [ρ]; ring
    exact preciseRepresentative_le_baseMoser_mul hΩ h ha hu hρ (hclosed_2r.trans hball)
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hclosed_2r) hu0)
      (z k) (mem_ball_self hρ) (z (k + 1)) hnext
  have hind :
      ∀ k ≤ N, preciseRepresentative mu u (z k) ≤ C₁ ^ k * preciseRepresentative mu u x := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz0 : z 0 = x := by simp [z]
      rw [hz0, pow_zero, one_mul]
    | succ k ih =>
      intro hk
      calc preciseRepresentative mu u (z (k + 1))
          ≤ C₁ * preciseRepresentative mu u (z k) := hstep k (Nat.lt_of_succ_le hk)
        _ ≤ C₁ * (C₁ ^ k * preciseRepresentative mu u x) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hC₁_nonneg
        _ = C₁ ^ (k + 1) * preciseRepresentative mu u x := by rw [pow_succ', mul_assoc]
  have hzN : z N = y := by
    dsimp only [z]
    rw [div_self hN_pos.ne', sub_self, zero_smul, zero_add, one_smul]
  simpa only [hzN, moserHarnackConstant] using hind N le_rfl

/-- Under the hypotheses of `preciseRepresentative_le_moserHarnackConstant_mul`, the image of
`B_r(x₀)` under `preciseRepresentative mu u` is bounded below by `0`. -/
theorem bddBelow_image_preciseRepresentative_ball [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ (2 * r) ⊆ Ω)
    (hu0 : ∀ᵐ z ∂mu.restrict (ball x₀ (2 * r)), 0 ≤ u z) :
    BddBelow (preciseRepresentative mu u '' ball x₀ r) := by
  have hpt := preciseRepresentative_le_moserHarnackConstant_mul hΩ h ha hu hr hball hu0
  refine ⟨0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hpt x₀ (mem_ball_self hr) y hy).1

/-- Under the hypotheses of `preciseRepresentative_le_moserHarnackConstant_mul`, the image of
`B_r(x₀)` under `preciseRepresentative mu u` is bounded above. -/
theorem bddAbove_image_preciseRepresentative_ball [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ (2 * r) ⊆ Ω)
    (hu0 : ∀ᵐ z ∂mu.restrict (ball x₀ (2 * r)), 0 ≤ u z) :
    BddAbove (preciseRepresentative mu u '' ball x₀ r) := by
  have hpt := preciseRepresentative_le_moserHarnackConstant_mul hΩ h ha hu hr hball hu0
  refine ⟨moserHarnackConstant ι mu lam Lam * preciseRepresentative mu u x₀, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hpt x₀ (mem_ball_self hr) y hy).2

/-- **Pointwise Moser Harnack inequality (supremum-infimum form).** Under the hypotheses of
`preciseRepresentative_le_moserHarnackConstant_mul`,
`sup_{B_r(x₀)} ũ ≤ C_H inf_{B_r(x₀)} ũ`. -/
theorem sSup_preciseRepresentative_le_moserHarnackConstant_mul_sInf [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ (2 * r) ⊆ Ω)
    (hu0 : ∀ᵐ z ∂mu.restrict (ball x₀ (2 * r)), 0 ≤ u z) :
    sSup (preciseRepresentative mu u '' ball x₀ r) ≤
      moserHarnackConstant ι mu lam Lam * sInf (preciseRepresentative mu u '' ball x₀ r) := by
  have hpt := preciseRepresentative_le_moserHarnackConstant_mul hΩ h ha hu hr hball hu0
  have hCH_pos : 0 < moserHarnackConstant ι mu lam Lam :=
    lt_of_lt_of_le zero_lt_one (one_le_moserHarnackConstant ι mu lam Lam)
  set S := preciseRepresentative mu u '' ball x₀ r
  have hSne : S.Nonempty := ⟨preciseRepresentative mu u x₀, x₀, mem_ball_self hr, rfl⟩
  refine csSup_le hSne ?_
  rintro _ ⟨y, hy, rfl⟩
  have hdiv : preciseRepresentative mu u y / moserHarnackConstant ι mu lam Lam ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [div_le_iff₀ hCH_pos, mul_comm]
    exact (hpt x hx y hy).2
  rw [mul_comm]
  exact (div_le_iff₀ hCH_pos).1 hdiv

/-- **Pointwise Moser Harnack inequality for continuous precise representatives.** There exists a
scale-invariant constant `C_H ≥ 1` depending only on `ι, mu, lam, Lam` such that for every open set
`Ω`, uniformly elliptic ball-measurable matrix field `a`, locally $H^1$ weak divergence solution
`u`, and concentric ball `B_{2r}(x₀) ⊆ Ω` (`r > 0`) on which `u ≥ 0` almost everywhere, both the
pointwise bound `0 ≤ ũ(y) ≤ C_H ũ(x)` (`x, y ∈ B_r(x₀)`) and
`sup_{B_r(x₀)} ũ ≤ C_H inf_{B_r(x₀)} ũ` hold. -/
theorem exists_preciseRepresentative_le_mul_preciseRepresentative [Nonempty ι] :
    ∃ C_H : ℝ, 1 ≤ C_H ∧
      ∀ {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
        IsOpen Ω →
        UniformlyEllipticOn Ω a lam Lam →
        (∀ z R, 0 < R → closedBall z R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball z R))) →
        IsLocallyWeakSolution mu Ω a u →
        0 < r → ball x₀ (2 * r) ⊆ Ω →
        (∀ᵐ z ∂mu.restrict (ball x₀ (2 * r)), 0 ≤ u z) →
        (∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
          0 ≤ preciseRepresentative mu u y ∧
            preciseRepresentative mu u y ≤ C_H * preciseRepresentative mu u x) ∧
          sSup (preciseRepresentative mu u '' ball x₀ r) ≤
            C_H * sInf (preciseRepresentative mu u '' ball x₀ r) := by
  refine ⟨moserHarnackConstant ι mu lam Lam, one_le_moserHarnackConstant ι mu lam Lam, ?_⟩
  intro Ω a u x₀ r hΩ h ha hu hr hball hu0
  exact ⟨preciseRepresentative_le_moserHarnackConstant_mul hΩ h ha hu hr hball hu0,
    sSup_preciseRepresentative_le_moserHarnackConstant_mul_sInf hΩ h ha hu hr hball hu0⟩

/-- **Strong Harnack positivity dichotomy.** On a preconnected open set `Ω` (in particular, any
connected open set) in dimension `n ≥ 1`, a locally $H^1$ weak divergence solution `u ≥ 0` almost
everywhere on `Ω` either has `ũ ≡ 0` everywhere on `Ω` (and `u = 0` almost everywhere on `Ω`), or
satisfies `ũ(x) > 0` at every point `x ∈ Ω`. -/
theorem IsLocallyWeakSolution.eq_zero_or_pos_preciseRepresentative [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) (hu0 : ∀ᵐ z ∂mu.restrict Ω, 0 ≤ u z) :
    ((∀ x ∈ Ω, preciseRepresentative mu u x = 0) ∧ u =ᵐ[mu.restrict Ω] 0) ∨
      ∀ x ∈ Ω, 0 < preciseRepresentative mu u x := by
  have hu_cont : ContinuousOn (preciseRepresentative mu u) Ω :=
    hu.continuousOn_preciseRepresentative hΩ h ha
  have hu_ae : u =ᵐ[mu.restrict Ω] preciseRepresentative mu u := hu.ae_eq_preciseRepresentative hΩ
  have hu_nonneg : ∀ x ∈ Ω, 0 ≤ preciseRepresentative mu u x :=
    le_on_of_continuousOn_of_ae_le (mu := mu) hΩ continuousOn_const hu_cont
      (by filter_upwards [hu0, hu_ae] with z hz hzu; rwa [← hzu])
  set Z : Set (EuclideanSpace ℝ ι) := {x ∈ Ω | preciseRepresentative mu u x = 0}
  have hZo : IsOpen Z := by
    refine Metric.isOpen_iff.2 fun x₀ ⟨hx₀Ω, hx₀0⟩ ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
    set r := R / 2
    have hr : 0 < r := half_pos hR
    have hball : ball x₀ (2 * r) ⊆ Ω := by
      simpa only [r, mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] using hRΩ
    have hpt := preciseRepresentative_le_moserHarnackConstant_mul hΩ h ha hu hr hball
      (ae_restrict_of_ae_restrict_of_subset hball hu0)
    refine ⟨r, hr, fun y hy ↦ ⟨?_, ?_⟩⟩
    · exact ((ball_subset_ball (by linarith)).trans hball) hy
    · have hy0 := hpt x₀ (mem_ball_self hr) y hy
      rw [hx₀0, mul_zero] at hy0
      exact le_antisymm hy0.2 hy0.1
  have hcl : closure Z ∩ Ω ⊆ Z := by
    rintro z ⟨hzcl, hzΩ⟩
    refine ⟨hzΩ, ?_⟩
    by_contra hne
    have hcont_z : ContinuousAt (preciseRepresentative mu u) z :=
      hu_cont.continuousAt (hΩ.mem_nhds hzΩ)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1 hcont_z |preciseRepresentative mu u z|
      (abs_pos.2 hne)
    obtain ⟨w, hwZ, hzw⟩ := Metric.mem_closure_iff.1 hzcl δ hδ
    have hlt := hδ_lt (by rwa [dist_comm])
    rw [hwZ.2, dist_zero_left, Real.norm_eq_abs] at hlt
    exact lt_irrefl _ hlt
  by_cases hZne : (Ω ∩ Z).Nonempty
  · left
    have hΩZ : Ω ⊆ Z := hconn.subset_of_closure_inter_subset hZo hZne hcl
    have hzero : ∀ x ∈ Ω, preciseRepresentative mu u x = 0 := fun x hx ↦ (hΩZ hx).2
    refine ⟨hzero, ?_⟩
    filter_upwards [hu_ae, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    exact hx.trans (hzero x hxΩ)
  · right
    intro x hx
    have hxZ : x ∉ Z := fun h ↦ hZne ⟨x, hx, h⟩
    have hne : preciseRepresentative mu u x ≠ 0 := fun h0 ↦ hxZ ⟨hx, h0⟩
    exact lt_of_le_of_ne (hu_nonneg x hx) hne.symm

/-- **Moser interior oscillation contraction.** On concentric balls
`B_r(x₀) ⊆ B_{2r}(x₀) ⊆ Ω` (`r > 0`, `n ≥ 1`), if `ũ` is bounded above and below on `B_{2r}(x₀)`,
its oscillation contracts by `(C_H - 1) / (C_H + 1) < 1`. -/
theorem sSup_sub_sInf_preciseRepresentative_le [Nonempty ι] {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn Ω a lam Lam)
    (ha : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : ball x₀ (2 * r) ⊆ Ω)
    (hbddAbove : BddAbove (preciseRepresentative mu u '' ball x₀ (2 * r)))
    (hbddBelow : BddBelow (preciseRepresentative mu u '' ball x₀ (2 * r))) :
    sSup (preciseRepresentative mu u '' ball x₀ r) -
        sInf (preciseRepresentative mu u '' ball x₀ r) ≤
      (moserHarnackConstant ι mu lam Lam - 1) / (moserHarnackConstant ι mu lam Lam + 1) *
        (sSup (preciseRepresentative mu u '' ball x₀ (2 * r)) -
          sInf (preciseRepresentative mu u '' ball x₀ (2 * r))) := by
  set C_H := moserHarnackConstant ι mu lam Lam
  have hCH1 : 1 ≤ C_H := one_le_moserHarnackConstant ι mu lam Lam
  have hCH_pos : 0 < C_H := lt_of_lt_of_le zero_lt_one hCH1
  set R := 2 * r
  have hrR : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (by linarith)
  set M_R := sSup (preciseRepresentative mu u '' ball x₀ R)
  set m_R := sInf (preciseRepresentative mu u '' ball x₀ R)
  set M_r := sSup (preciseRepresentative mu u '' ball x₀ r)
  set m_r := sInf (preciseRepresentative mu u '' ball x₀ r)
  have hSr_ne : (preciseRepresentative mu u '' ball x₀ r).Nonempty :=
    ⟨preciseRepresentative mu u x₀, x₀, mem_ball_self hr, rfl⟩
  have hu_cont : ContinuousOn (preciseRepresentative mu u) Ω :=
    hu.continuousOn_preciseRepresentative hΩ h ha
  have hu_ae_R : u =ᵐ[mu.restrict (ball x₀ R)] preciseRepresentative mu u :=
    ae_restrict_of_ae_restrict_of_subset hball (hu.ae_eq_preciseRepresentative hΩ)
  have ha_R : ∀ z ρ, 0 < ρ → closedBall z ρ ⊆ ball x₀ R →
      AEStronglyMeasurable a (mu.restrict (ball z ρ)) :=
    fun z ρ hρ hsub ↦ ha z ρ hρ (hsub.trans hball)
  set u₁ : EuclideanSpace ℝ ι → ℝ := fun x ↦ M_R - u x
  set u₂ : EuclideanSpace ℝ ι → ℝ := fun x ↦ u x - m_R
  have hu₁_sol : IsLocallyWeakSolution mu (ball x₀ R) a u₁ := (hu.mono hball).const_sub M_R
  have hu₂_sol : IsLocallyWeakSolution mu (ball x₀ R) a u₂ := (hu.mono hball).sub_const m_R
  have hu₁_pr : EqOn (preciseRepresentative mu u₁)
      (fun x ↦ M_R - preciseRepresentative mu u x) (ball x₀ R) :=
    (hu.mono hball).eqOn_preciseRepresentative_const_sub isOpen_ball (hu_cont.mono hball) M_R
  have hu₂_pr : EqOn (preciseRepresentative mu u₂)
      (fun x ↦ preciseRepresentative mu u x - m_R) (ball x₀ R) :=
    (hu.mono hball).eqOn_preciseRepresentative_sub_const isOpen_ball (hu_cont.mono hball) m_R
  have hu₁_nonneg : ∀ᵐ z ∂mu.restrict (ball x₀ R), 0 ≤ u₁ z := by
    filter_upwards [hu_ae_R, self_mem_ae_restrict measurableSet_ball] with z hzu hzR
    exact sub_nonneg.2 (hzu.trans_le (le_csSup hbddAbove ⟨z, hzR, rfl⟩))
  have hu₂_nonneg : ∀ᵐ z ∂mu.restrict (ball x₀ R), 0 ≤ u₂ z := by
    filter_upwards [hu_ae_R, self_mem_ae_restrict measurableSet_ball] with z hzu hzR
    exact sub_nonneg.2 ((csInf_le hbddBelow ⟨z, hzR, rfl⟩).trans_eq hzu.symm)
  have hH₁ := preciseRepresentative_le_moserHarnackConstant_mul isOpen_ball (h.mono_set hball)
    ha_R hu₁_sol hr subset_rfl hu₁_nonneg
  have hH₂ := preciseRepresentative_le_moserHarnackConstant_mul isOpen_ball (h.mono_set hball)
    ha_R hu₂_sol hr subset_rfl hu₂_nonneg
  have hineq₁ : M_R - m_r ≤ C_H * (M_R - M_r) := by
    have hMr : M_r ≤ M_R - (M_R - m_r) / C_H := by
      refine csSup_le hSr_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hmr_le : M_R - C_H * (M_R - preciseRepresentative mu u x) ≤ m_r := by
        refine le_csInf hSr_ne ?_
        rintro _ ⟨y, hy, rfl⟩
        have hxy := (hH₁ x hx y hy).2
        rw [hu₁_pr (hrR hy), hu₁_pr (hrR hx)] at hxy
        linarith
      have hdiv : (M_R - m_r) / C_H ≤ M_R - preciseRepresentative mu u x := by
        rw [div_le_iff₀ hCH_pos]
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hMr hCH_pos.le
    have hcancel : C_H * (M_R - (M_R - m_r) / C_H) = C_H * M_R - (M_R - m_r) := by
      rw [mul_sub, mul_div_cancel₀ _ hCH_pos.ne']
    linarith
  have hineq₂ : M_r - m_R ≤ C_H * (m_r - m_R) := by
    have hmr : m_R + (M_r - m_R) / C_H ≤ m_r := by
      refine le_csInf hSr_ne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hMr_le : M_r ≤ m_R + C_H * (preciseRepresentative mu u x - m_R) := by
        refine csSup_le hSr_ne ?_
        rintro _ ⟨y, hy, rfl⟩
        have hxy := (hH₂ x hx y hy).2
        rw [hu₂_pr (hrR hy), hu₂_pr (hrR hx)] at hxy
        linarith
      have hdiv : (M_r - m_R) / C_H ≤ preciseRepresentative mu u x - m_R := by
        rw [div_le_iff₀ hCH_pos]
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmr hCH_pos.le
    have hcancel : C_H * (m_R + (M_r - m_R) / C_H) = C_H * m_R + (M_r - m_R) := by
      rw [mul_add, mul_div_cancel₀ _ hCH_pos.ne']
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-! ### Moser's one-sided and two-sided Liouville theorems on $\mathbb{R}^n$ -/

/-- **Moser's one-sided Liouville theorem (lower-bounded form).** In any finite dimension `n ≥ 0`,
if `a` is uniformly elliptic on `ℝⁿ` and `mu`-measurable on open balls, and `u` is a locally $H^1$
weak divergence solution on `ℝⁿ` that is essentially bounded below (`∃ m, ∀ᵐ x ∂mu, m ≤ u x`), then
its precise representative is constant everywhere (`ũ(x) = ũ(0)`) and `u = ũ(0)` `mu`-almost
everywhere. -/
theorem preciseRepresentative_eq_const_and_ae_eq_of_bddBelow_ae
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn Set.univ a lam Lam)
    (ha : ∀ x₀ R, 0 < R → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Set.univ a u) (hbdd : ∃ m : ℝ, ∀ᵐ x ∂mu, m ≤ u x) :
    (∀ x, preciseRepresentative mu u x = preciseRepresentative mu u 0) ∧
      u =ᵐ[mu] fun _ ↦ preciseRepresentative mu u 0 := by
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    let : IsEmpty ι := hEmpty
    have hu_const : u = fun _ ↦ u 0 := funext fun x ↦ congrArg u (Subsingleton.elim x 0)
    have hpr : preciseRepresentative mu u = u :=
      hu_const ▸ preciseRepresentative_eq_self_of_continuous (locallyIntegrable_const (u 0))
        continuous_const
    exact ⟨fun x ↦ congrArg (preciseRepresentative mu u) (Subsingleton.elim x 0),
      Eventually.of_forall fun x ↦ by rw [hpr]; exact congrArg u (Subsingleton.elim x 0)⟩
  | inr hNonempty =>
    let : Nonempty ι := hNonempty
    obtain ⟨m, hm⟩ := hbdd
    have ha' : ∀ x₀ R, 0 < R → closedBall x₀ R ⊆ Set.univ →
        AEStronglyMeasurable a (mu.restrict (ball x₀ R)) := fun x₀ R hR _ ↦ ha x₀ R hR
    have hu_cont : ContinuousOn (preciseRepresentative mu u) Set.univ :=
      hu.continuousOn_preciseRepresentative isOpen_univ h ha'
    have hu_cont_glob : Continuous (preciseRepresentative mu u) := continuousOn_univ.1 hu_cont
    have hu_ae : u =ᵐ[mu] preciseRepresentative mu u := by
      simpa only [Measure.restrict_univ] using hu.ae_eq_preciseRepresentative isOpen_univ
    have hm_pt : ∀ z, m ≤ preciseRepresentative mu u z :=
      (Continuous.ae_le_iff_le mu continuous_const hu_cont_glob).1
        (by filter_upwards [hm, hu_ae] with z hz hzu; rwa [← hzu])
    set S := Set.range (preciseRepresentative mu u)
    have hSne : S.Nonempty := ⟨preciseRepresentative mu u 0, 0, rfl⟩
    have hSbdd : BddBelow S := ⟨m, by rintro _ ⟨z, rfl⟩; exact hm_pt z⟩
    set m_star := sInf S
    have hm_star_le : ∀ z, m_star ≤ preciseRepresentative mu u z := fun z ↦ csInf_le hSbdd ⟨z, rfl⟩
    set v : EuclideanSpace ℝ ι → ℝ := fun x ↦ u x - m_star
    have hv_sol : IsLocallyWeakSolution mu Set.univ a v := hu.sub_const m_star
    have hv_pr : ∀ z, preciseRepresentative mu v z = preciseRepresentative mu u z - m_star :=
      fun z ↦ hu.eqOn_preciseRepresentative_sub_const isOpen_univ hu_cont m_star (mem_univ z)
    have hv_nonneg_ae : ∀ᵐ z ∂mu, 0 ≤ v z := by
      filter_upwards [hu_ae] with z hzu
      exact sub_nonneg.2 ((hm_star_le z).trans_eq hzu.symm)
    set C_H := moserHarnackConstant ι mu lam Lam
    have hCH_pos : 0 < C_H := lt_of_lt_of_le zero_lt_one (one_le_moserHarnackConstant ι mu lam Lam)
    have hconst_mstar : ∀ x, preciseRepresentative mu u x = m_star := by
      intro x
      have hvx_nonneg : 0 ≤ preciseRepresentative mu v x := by
        rw [hv_pr x]
        exact sub_nonneg.2 (hm_star_le x)
      have hvx_nonpos : preciseRepresentative mu v x ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hSne
          (lt_add_of_pos_right m_star (div_pos hε hCH_pos))
        set r := max ‖x‖ ‖y‖ + 1
        have hr : 0 < r := by positivity
        have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ ι) r := by
          rw [mem_ball_zero_iff]
          linarith [le_max_left ‖x‖ ‖y‖]
        have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ ι) r := by
          rw [mem_ball_zero_iff]
          linarith [le_max_right ‖x‖ ‖y‖]
        have hH := preciseRepresentative_le_moserHarnackConstant_mul isOpen_univ h ha' hv_sol hr
          (subset_univ _) (ae_restrict_of_ae hv_nonneg_ae) y hy_ball x hx_ball
        have hvy : preciseRepresentative mu v y < ε / C_H := by
          rw [hv_pr y]
          linarith
        calc preciseRepresentative mu v x
            ≤ C_H * preciseRepresentative mu v y := hH.2
          _ ≤ C_H * (ε / C_H) := mul_le_mul_of_nonneg_left hvy.le hCH_pos.le
          _ = 0 + ε := by rw [mul_div_cancel₀ ε hCH_pos.ne', zero_add]
      have hvx0 : preciseRepresentative mu v x = 0 := le_antisymm hvx_nonpos hvx_nonneg
      rw [hv_pr x] at hvx0
      linarith
    have h0 : m_star = preciseRepresentative mu u 0 := (hconst_mstar 0).symm
    refine ⟨fun x ↦ (hconst_mstar x).trans h0, ?_⟩
    filter_upwards [hu_ae] with x hx
    exact hx.trans ((hconst_mstar x).trans h0)

/-- **Moser's one-sided Liouville theorem (upper-bounded form).** In any finite dimension `n ≥ 0`,
if a locally $H^1$ weak divergence solution `u` on `ℝⁿ` is essentially bounded above
(`∃ M, ∀ᵐ x ∂mu, u x ≤ M`), then its precise representative is constant everywhere and
`u = ũ(0)` `mu`-almost everywhere. -/
theorem preciseRepresentative_eq_const_and_ae_eq_of_bddAbove_ae
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn Set.univ a lam Lam)
    (ha : ∀ x₀ R, 0 < R → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Set.univ a u) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂mu, u x ≤ M) :
    (∀ x, preciseRepresentative mu u x = preciseRepresentative mu u 0) ∧
      u =ᵐ[mu] fun _ ↦ preciseRepresentative mu u 0 := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨_, hneg_ae⟩ := preciseRepresentative_eq_const_and_ae_eq_of_bddBelow_ae h ha hu.neg
    ⟨-M, hM.mono fun x hx ↦ neg_le_neg hx⟩
  set c := -preciseRepresentative mu (fun x ↦ -u x) 0
  have hu_c : u =ᵐ[mu] fun _ ↦ c := hneg_ae.mono fun x hx ↦ by dsimp only [c]; linarith
  have hpr_c : preciseRepresentative mu u = fun _ ↦ c :=
    (preciseRepresentative_congr_ae hu_c).trans
      (preciseRepresentative_eq_self_of_continuous (locallyIntegrable_const c) continuous_const)
  have hc0 : c = preciseRepresentative mu u 0 := (congrFun hpr_c 0).symm
  exact ⟨fun x ↦ (congrFun hpr_c x).trans hc0, hu_c.mono fun _ hx ↦ hx.trans hc0⟩

/-- **Moser's two-sided Liouville theorem.** In any finite dimension `n ≥ 0`, every essentially
bounded locally $H^1$ weak divergence solution (`∃ M, ∀ᵐ x ∂mu, |u x| ≤ M`) on `ℝⁿ` has constant
precise representative everywhere and is `mu`-almost everywhere constant. -/
theorem preciseRepresentative_eq_const_and_ae_eq_of_abs_le_ae
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ}
    (h : UniformlyEllipticOn Set.univ a lam Lam)
    (ha : ∀ x₀ R, 0 < R → AEStronglyMeasurable a (mu.restrict (ball x₀ R)))
    (hu : IsLocallyWeakSolution mu Set.univ a u) (hbdd : ∃ M : ℝ, ∀ᵐ x ∂mu, |u x| ≤ M) :
    (∀ x, preciseRepresentative mu u x = preciseRepresentative mu u 0) ∧
      u =ᵐ[mu] fun _ ↦ preciseRepresentative mu u 0 := by
  obtain ⟨M, hM⟩ := hbdd
  exact preciseRepresentative_eq_const_and_ae_eq_of_bddBelow_ae h ha hu
    ⟨-M, hM.mono fun _ hx ↦ neg_le_of_abs_le hx⟩

end HarnackAndLiouville

/-! ### Linear harmonic solutions and sharpness of Moser's Liouville theorem -/

section LinearHarmonicSolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- Every linear inner-product function `x ↦ ⟪e, x⟫_ℝ` is a global locally $H^1$ weak harmonic
solution (`a ≡ 1`) on `ℝⁿ`. -/
theorem isLocallyWeakSolution_inner_const (e : EuclideanSpace ℝ ι) :
    IsLocallyWeakSolution mu Set.univ (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun x ↦ ⟪e, x⟫_ℝ) := by
  rw [isLocallyWeakSolution_iff]
  intro x₀ R _ _
  let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ R, isOpen_ball⟩
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ e
  obtain ⟨w, hw, -⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := mu) (Omega := B) (p := 2) isBounded_ball ℓ
  have hΔ : Δ (ℓ : EuclideanSpace ℝ ι → ℝ) = 0 := by
    ext x
    have hf1 : fderiv ℝ (ℓ : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ ℓ := funext fun _ ↦ ℓ.fderiv
    rw [laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero, Pi.zero_apply]
  refine ⟨w, hw.mono fun x hx ↦ hx.trans (innerSL_apply_apply ℝ e x), fun v ↦ ?_⟩
  have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    ℓ.contDiff.contDiffOn hw (by rw [hΔ]; exact MemLp.zero) v
  simpa only [hΔ, Pi.zero_apply, neg_zero, zero_mul, integral_zero] using hgreen

end LinearHarmonicSolution

section LinearUnbounded

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- A nonzero linear function `x ↦ ⟪e, x⟫_ℝ` (`e ≠ 0`) is not `mu`-essentially bounded below on
`ℝⁿ`. -/
theorem not_exists_ae_le_inner_const {e : EuclideanSpace ℝ ι} (he : e ≠ 0) :
    ¬ ∃ m : ℝ, ∀ᵐ x ∂mu, m ≤ ⟪e, x⟫_ℝ := by
  rintro ⟨m, hm⟩
  have hpt : ∀ x, m ≤ ⟪e, x⟫_ℝ :=
    (Continuous.ae_le_iff_le mu continuous_const (innerSL ℝ e).continuous).1 hm
  have hnorm_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 he)
  have hval := hpt (((m - 1) / ‖e‖ ^ 2) • e)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm_pos.ne'] at hval
  linarith

/-- A nonzero linear function `x ↦ ⟪e, x⟫_ℝ` (`e ≠ 0`) is not `mu`-almost-everywhere constant on
`ℝⁿ`. -/
theorem not_exists_inner_const_ae_eq_const {e : EuclideanSpace ℝ ι} (he : e ≠ 0) :
    ¬ ∃ c : ℝ, (fun x : EuclideanSpace ℝ ι ↦ ⟪e, x⟫_ℝ) =ᵐ[mu] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  exact not_exists_ae_le_inner_const (mu := mu) he ⟨c, hc.symm.le⟩

end LinearUnbounded

section Sharpness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **Existence of unbounded nonconstant linear harmonic solutions.** In dimension `n ≥ 1`, there
exists a globally defined locally $H^1$ weak harmonic solution (`a ≡ 1`) on `ℝⁿ` that is neither
essentially bounded below nor essentially constant, showing that the one-sided bound in Moser's
Liouville theorem cannot be omitted. -/
theorem exists_unbounded_nonconst_locallyWeakSolution_harmonic [Nonempty ι] :
    ∃ u : EuclideanSpace ℝ ι → ℝ,
      IsLocallyWeakSolution mu Set.univ (fun _ ↦ (1 : Matrix ι ι ℝ)) u ∧
      (¬ ∃ m : ℝ, ∀ᵐ x ∂mu, m ≤ u x) ∧
      (¬ ∃ c : ℝ, u =ᵐ[mu] fun _ ↦ c) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he : e ≠ 0 := by
    intro h0
    have h1 : (e : ι → ℝ) i₀ = 0 := by rw [h0]; rfl
    simp [e] at h1
  exact ⟨fun x ↦ ⟪e, x⟫_ℝ, isLocallyWeakSolution_inner_const e,
    not_exists_ae_le_inner_const he, not_exists_inner_const_ae_eq_const he⟩

/-- In dimension `n ≥ 1`, the squared norm `x ↦ ‖x‖²` is not a locally $H^1$ weak harmonic solution
on `ℝⁿ`. -/
theorem not_isLocallyWeakSolution_norm_sq [Nonempty ι] :
    ¬ IsLocallyWeakSolution mu Set.univ (fun _ ↦ (1 : Matrix ι ι ℝ))
        (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) := by
  intro hquad
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he : e ≠ 0 := by
    intro h0
    have h1 : (e : ι → ℝ) i₀ = 0 := by rw [h0]; rfl
    simp [e] at h1
  have hpr_quad : ∀ x : EuclideanSpace ℝ ι,
      preciseRepresentative mu (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) x = ‖x‖ ^ 2 :=
    congrFun <| preciseRepresentative_eq_self_of_continuous
      (continuous_norm.pow 2).locallyIntegrable (continuous_norm.pow 2)
  obtain ⟨hconst, -⟩ := preciseRepresentative_eq_const_and_ae_eq_of_bddBelow_ae
    (uniformlyEllipticOn_const_one_one Set.univ) (fun _ _ _ ↦ aestronglyMeasurable_const) hquad
    ⟨0, Eventually.of_forall fun x ↦ sq_nonneg ‖x‖⟩
  have hval := hconst e
  rw [hpr_quad e, hpr_quad 0, norm_zero, zero_pow two_ne_zero] at hval
  linarith [sq_pos_of_pos (norm_pos_iff.2 he)]

end Sharpness

end PaperLib.PDE

end
