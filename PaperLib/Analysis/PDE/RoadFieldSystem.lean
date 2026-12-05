module

public import PaperLib.Analysis.PDE.FisherKPP.Nonlinearity
public import PaperLib.Analysis.PDE.HalfPlaneBesselGreen.Basic
public import PaperLib.Analysis.PDE.PeriodicElliptic.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Topology.MetricSpace.ProperSpace

/-!
# Linearized Operators, Sobolev Subsolutions, and Eigenvalues for Road-Field Systems

This module formalizes geometric domains, local `W^{k,p}` spaces, differential and coupling
operators, weak subsolution classes, generalized principal and periodic eigenvalues, truncated
domain eigenpairs, and KPP-type line nonlinearities for coupled road-field reaction-diffusion
systems on the planar upper half-plane under standard Lean axioms.
-/

public section

noncomputable section

namespace PDE

open MeasureTheory Set Filter TopologicalSpace Bornology InnerProductSpace Laplacian
open scoped ENNReal NNReal InnerProductSpace Real Distributions Topology

/-- Canonical witness that `1 ≤ (3 : ℝ≥0∞)` for `W^{2,3}_{loc}` spaces. -/
scoped instance instFactOneLeThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Geometric Domains -/

/-- The open upper half-ball of radius `R` centered at the origin in `ℝ²`. -/
def halfBall2D (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 R ∩ upperHalfPlane

theorem halfBall2D_def (R : ℝ) :
    halfBall2D R = Metric.ball 0 R ∩ upperHalfPlane := by rw [halfBall2D]

@[simp, grind =] theorem mem_halfBall2D_iff {R : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ halfBall2D R ↔ ‖p‖ < R ∧ 0 < p 1 := by
  rw [halfBall2D_def, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_upperHalfPlane_iff]

theorem isOpen_halfBall2D (R : ℝ) : IsOpen (halfBall2D R) :=
  Metric.isOpen_ball.inter isOpen_upperHalfPlane

theorem measurableSet_halfBall2D (R : ℝ) : MeasurableSet (halfBall2D R) :=
  (isOpen_halfBall2D R).measurableSet

theorem halfBall2D_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) : halfBall2D R₁ ⊆ halfBall2D R₂ :=
  inter_subset_inter_left _ (Metric.ball_subset_ball hR)

theorem isBounded_halfBall2D (R : ℝ) : IsBounded (halfBall2D R) :=
  Metric.isBounded_ball.subset inter_subset_left

theorem halfBall2D_subset_upperHalfPlane (R : ℝ) : halfBall2D R ⊆ upperHalfPlane :=
  inter_subset_right

theorem nonempty_halfBall2D {R : ℝ} (hR : 0 < R) : (halfBall2D R).Nonempty := by
  refine ⟨!₂[0, R / 2], ?_⟩; rw [mem_halfBall2D_iff, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq (half_pos hR).le, half_pos hR, half_lt_self hR]

/-- The closure of the open upper half-plane in `ℝ²` is `{p | 0 ≤ p 1}`. -/
theorem closure_upperHalfPlane :
    closure upperHalfPlane = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1} := by
  refine Subset.antisymm (closure_minimal (fun p hp => (mem_upperHalfPlane_iff.mp hp).le)
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
    fun p hp => ?_
  rw [mem_ofPred_eq] at hp; rcases hp.eq_or_lt with h0 | hpos
  · rw [Metric.mem_closure_iff]; intro ε hε
    refine ⟨!₂[p 0, ε / 2], mem_upperHalfPlane_iff.mpr (by simpa using half_pos hε), ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, ← h0, Real.sqrt_sq (half_pos hε).le, half_lt_self hε]
  · exact subset_closure (mem_upperHalfPlane_iff.mpr hpos)

/-- The interior of the closed upper half-plane in `ℝ²` is `upperHalfPlane`. -/
theorem interior_closure_upperHalfPlane :
    interior (closure upperHalfPlane) = upperHalfPlane := by
  rw [closure_upperHalfPlane]; refine Subset.antisymm (fun p hp => ?_)
    (interior_maximal (fun p hp => (mem_upperHalfPlane_iff.mp hp).le) isOpen_upperHalfPlane)
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_interior.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen p hpU
  by_contra hle; rw [mem_upperHalfPlane_iff, not_lt] at hle
  have hge : 0 ≤ (p - !₂[0, ε / 2]) 1 := hUsub (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq (half_pos hε).le, half_lt_self hε]))
  simp [le_antisymm hle (hUsub hpU)] at hge; linarith

/-- The open half-strip `ℝ × (0, r)` in `ℝ²`. -/
def halfStrip2D (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 1 ∧ p 1 < r}

theorem halfStrip2D_def (r : ℝ) : halfStrip2D r = {p | 0 < p 1 ∧ p 1 < r} := by rw [halfStrip2D]

@[simp, grind =] theorem mem_halfStrip2D_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ halfStrip2D r ↔ 0 < p 1 ∧ p 1 < r := by rw [halfStrip2D_def, mem_ofPred_eq]

theorem isOpen_halfStrip2D (r : ℝ) : IsOpen (halfStrip2D r) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)

theorem halfStrip2D_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : halfStrip2D r₁ ⊆ halfStrip2D r₂ :=
  fun _ hp => mem_halfStrip2D_iff.mpr
    ⟨(mem_halfStrip2D_iff.mp hp).1, (mem_halfStrip2D_iff.mp hp).2.trans_le hr⟩

theorem halfStrip2D_subset_upperHalfPlane (r : ℝ) : halfStrip2D r ⊆ upperHalfPlane :=
  fun _ hp => mem_upperHalfPlane_iff.mpr (mem_halfStrip2D_iff.mp hp).1

/-- The open symmetric horizontal strip `ℝ × (-r, r)` in `ℝ²`. -/
def fullStrip2D (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {p | -r < p 1 ∧ p 1 < r}

theorem fullStrip2D_def (r : ℝ) : fullStrip2D r = {p | -r < p 1 ∧ p 1 < r} := by rw [fullStrip2D]

@[simp, grind =] theorem mem_fullStrip2D_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ fullStrip2D r ↔ -r < p 1 ∧ p 1 < r := by rw [fullStrip2D_def, mem_ofPred_eq]

theorem isOpen_fullStrip2D (r : ℝ) : IsOpen (fullStrip2D r) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)

theorem reflectSecond_mem_fullStrip2D_iff {r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    reflectSecond p ∈ fullStrip2D r ↔ p ∈ fullStrip2D r := by
  simp only [mem_fullStrip2D_iff, reflectSecond_apply_one]
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩

/-- The open road interval `(-R, R)` in `ℝ`. -/
def roadInterval (R : ℝ) : Set ℝ := Set.Ioo (-R) R

theorem roadInterval_def (R : ℝ) : roadInterval R = Set.Ioo (-R) R := by rw [roadInterval]

@[simp, grind =] theorem mem_roadInterval_iff {R x : ℝ} :
    x ∈ roadInterval R ↔ -R < x ∧ x < R := by rw [roadInterval_def, mem_Ioo]

theorem isOpen_roadInterval (R : ℝ) : IsOpen (roadInterval R) := isOpen_Ioo

theorem isBounded_roadInterval (R : ℝ) : IsBounded (roadInterval R) := Metric.isBounded_Ioo (-R) R

/-! ### Local Sobolev Spaces -/

section LocalSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [BorelSpace E]

/-- Local Sobolev membership `W^{k,p}_{loc}(U)`: on every bounded open `V` with `closure V ⊆ U`,
`u` agrees a.e. with an element of `W^{k,p}(V)`. -/
def MemWkpLocOn (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (U : Set E) (u : E → ℝ) : Prop :=
  ∀ V : Opens E, IsBounded (V : Set E) → closure (V : Set E) ⊆ U →
    ∃ w : TauCeti.Wkp (volume : Measure E) V p k,
      (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (V : Set E)] u

@[simp, grind =] theorem memWkpLocOn_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Set E}
    {u : E → ℝ} : MemWkpLocOn p k U u ↔ ∀ V : Opens E, IsBounded (V : Set E) →
      closure (V : Set E) ⊆ U → ∃ w : TauCeti.Wkp (volume : Measure E) V p k,
        (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (V : Set E)] u := by rw [MemWkpLocOn]

theorem MemWkpLocOn.mono {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U₁ U₂ : Set E} {u : E → ℝ}
    (hsub : U₁ ⊆ U₂) (hu : MemWkpLocOn p k U₂ u) : MemWkpLocOn p k U₁ u :=
  fun V hVb hVc => (memWkpLocOn_iff.mp hu) V hVb (hVc.trans hsub)

theorem MemWkpLocOn.congr_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Set E} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict U] v) (hu : MemWkpLocOn p k U u) : MemWkpLocOn p k U v :=
  fun V hVb hVc => let ⟨w, hw⟩ := hu V hVb hVc
  ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVc) huv)⟩

theorem memWkpLocOn_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (U : Set E) :
    MemWkpLocOn p k U (0 : E → ℝ) := fun _ _ _ => ⟨0, by
  rw [← TauCeti.Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ p _⟩

theorem MemWkpLocOn.add {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Set E} {u v : E → ℝ}
    (hu : MemWkpLocOn p k U u) (hv : MemWkpLocOn p k U v) : MemWkpLocOn p k U (u + v) := by
  intro V hVb hVc; obtain ⟨wu, hwu⟩ := hu V hVb hVc; obtain ⟨wv, hwv⟩ := hv V hVb hVc
  refine ⟨wu + wv, ?_⟩; rw [TauCeti.Wkp.value_add]
  filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value k wu) (TauCeti.Wkp.value k wv), hwu, hwv] with
    x hx hxu hxv; simp only [Pi.add_apply] at hx ⊢; rw [hx, hxu, hxv]

theorem MemWkpLocOn.smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemWkpLocOn p k U u) : MemWkpLocOn p k U (c • u) := by
  intro V hVb hVc; obtain ⟨w, hw⟩ := hu V hVb hVc
  refine ⟨c • w, ?_⟩; rw [TauCeti.Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value k w), hw] with x hx hxu
  simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx, hxu]

theorem memWkpLocOn_of_contDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Set E} {u : E → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ k u U) : MemWkpLocOn p k U u := fun _ hVb hVc =>
  TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k hU hu
    hVb.isCompact_closure subset_closure hVc

theorem memWkpLocOn_of_contDiff {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} (U : Set E) {u : E → ℝ}
    (hu : ContDiff ℝ k u) : MemWkpLocOn p k U u :=
  (memWkpLocOn_of_contDiffOn isOpen_univ hu.contDiffOn).mono (subset_univ _)

theorem MemWkpLocOn.comp_linearIsometryEquiv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {U : Set E} {u : E → ℝ} (e : E ≃ₗᵢ[ℝ] E) (hu : MemWkpLocOn p 2 U u) :
    MemWkpLocOn p 2 (e ⁻¹' U) (u ∘ e) := by
  intro V hVb hVc
  let W : Opens E := ⟨e '' (V : Set E), e.toHomeomorph.isOpenMap _ V.isOpen⟩
  have hWb : IsBounded (W : Set E) := by
    obtain ⟨C, hC⟩ := hVb.subset_closedBall 0
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨C + ‖e 0‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖e x‖ = ‖(e x - e 0) + e 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖e x - e 0‖ + ‖e 0‖ := norm_add_le _ _
      _ = ‖x‖ + ‖e 0‖ := by rw [← map_sub, e.norm_map, sub_zero]
      _ ≤ C + ‖e 0‖ := by gcongr; simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
  have hWc : closure (W : Set E) ⊆ U := by
    rw [show closure (W : Set E) = e '' closure (V : Set E) from
      (e.toHomeomorph.image_closure (V : Set E)).symm]
    rintro _ ⟨x, hx, rfl⟩; exact hVc hx
  obtain ⟨wW, hwW⟩ := hu W hWb hWc
  have hVW : (V : Set E) = e.toContinuousLinearEquiv ⁻¹' (W : Set E) := by
    ext x; exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, hyx⟩ => e.injective hyx ▸ hy⟩
  obtain ⟨wV, hwV, _, _⟩ := TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv
    hp e.toContinuousLinearEquiv hVW wW
  have hdet : ((e.toContinuousLinearEquiv : E →L[ℝ] E)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toContinuousLinearEquiv.toLinearEquiv).ne_zero
  have hmaps : MapsTo (e.toContinuousLinearEquiv : E →L[ℝ] E) (V : Set E) (W : Set E) :=
    fun x hx => ⟨x, hx, rfl⟩
  exact ⟨wV, hwV.trans (((Measure.ContinuousLinearMap.quasiMeasurePreserving volume
    (e.toContinuousLinearEquiv : E →L[ℝ] E) hdet).restrict hmaps).ae hwW)⟩

/-- Local Sobolev membership `W^{k,p}_{loc}(S)` up to the boundary of `S`. -/
def MemWkpLocClosed (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (S : Set E) (u : E → ℝ) : Prop :=
  ∀ U : Opens E, IsBounded (U : Set E) →
    ∃ g : E → ℝ, MemWkpLocOn p k (U : Set E) g ∧ g =ᵐ[volume.restrict (S ∩ (U : Set E))] u

@[simp, grind =] theorem memWkpLocClosed_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S : Set E}
    {u : E → ℝ} : MemWkpLocClosed p k S u ↔ ∀ U : Opens E, IsBounded (U : Set E) →
      ∃ g : E → ℝ, MemWkpLocOn p k (U : Set E) g ∧
        g =ᵐ[volume.restrict (S ∩ (U : Set E))] u := by rw [MemWkpLocClosed]

theorem MemWkpLocClosed.exists_wkp_of_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S : Set E}
    {u : E → ℝ} (hu : MemWkpLocClosed p k S u) {V : Opens E} (hVb : IsBounded (V : Set E))
    (hVS : (V : Set E) ⊆ S) : ∃ w : TauCeti.Wkp (volume : Measure E) V p k,
      (TauCeti.Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (V : Set E)] u := by
  obtain ⟨R, hR⟩ := hVb.subset_closedBall 0
  let U : Opens E := ⟨Metric.ball 0 (max R 1 + 1), Metric.isOpen_ball⟩
  obtain ⟨g, hg, hgu⟩ := hu U Metric.isBounded_ball
  have hVc : closure (V : Set E) ⊆ (U : Set E) :=
    (closure_minimal (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)))
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨w, hw⟩ := hg V hVb hVc
  exact ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset
    (subset_inter hVS (subset_closure.trans hVc)) hgu)⟩

theorem MemWkpLocClosed.memWkpLocOn_of_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S T : Set E}
    {u : E → ℝ} (hTS : T ⊆ S) (hu : MemWkpLocClosed p k S u) : MemWkpLocOn p k T u :=
  fun _ hVb hVc => hu.exists_wkp_of_subset hVb (subset_closure.trans (hVc.trans hTS))

theorem MemWkpLocClosed.memWkpLocOn_interior {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S : Set E}
    {u : E → ℝ} (hu : MemWkpLocClosed p k S u) : MemWkpLocOn p k (interior S) u :=
  hu.memWkpLocOn_of_subset interior_subset

theorem MemWkpLocClosed.mono {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S₁ S₂ : Set E} {u : E → ℝ}
    (hsub : S₁ ⊆ S₂) (hu : MemWkpLocClosed p k S₂ u) : MemWkpLocClosed p k S₁ u := fun U hUb =>
  let ⟨g, hg, hgu⟩ := hu U hUb
  ⟨g, hg, ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ hsub) hgu⟩

theorem memWkpLocClosed_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (S : Set E) :
    MemWkpLocClosed p k S (0 : E → ℝ) :=
  fun U _ => ⟨0, memWkpLocOn_zero p k (U : Set E), Filter.EventuallyEq.rfl⟩

theorem MemWkpLocClosed.add {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S : Set E} {u v : E → ℝ}
    (hu : MemWkpLocClosed p k S u) (hv : MemWkpLocClosed p k S v) :
    MemWkpLocClosed p k S (u + v) := fun U hUb => by
  obtain ⟨g₁, hg₁, hgu₁⟩ := hu U hUb; obtain ⟨g₂, hg₂, hgu₂⟩ := hv U hUb
  exact ⟨g₁ + g₂, hg₁.add hg₂, hgu₁.add hgu₂⟩

theorem MemWkpLocClosed.smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {S : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemWkpLocClosed p k S u) : MemWkpLocClosed p k S (c • u) := fun U hUb => by
  obtain ⟨g, hg, hgu⟩ := hu U hUb; exact ⟨c • g, hg.smul c, hgu.const_smul c⟩

theorem memWkpLocClosed_of_contDiff {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} (S : Set E) {u : E → ℝ}
    (hu : ContDiff ℝ k u) : MemWkpLocClosed p k S u :=
  fun U _ => ⟨u, memWkpLocOn_of_contDiff (U : Set E) hu, Filter.EventuallyEq.rfl⟩

theorem memWkpLocClosed_univ_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {u : E → ℝ} :
    MemWkpLocClosed p k univ u ↔ MemWkpLocOn p k univ u :=
  ⟨fun h => h.memWkpLocOn_of_subset (subset_refl univ),
    fun h _ _ => ⟨u, h.mono (subset_univ _), Filter.EventuallyEq.rfl⟩⟩
end LocalSobolev

/-! ### Road, Field, and Coupling Operators -/

private theorem hasDerivAt_vert_comp {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : ℝ}
    (hψ : DifferentiableAt ℝ ψ !₂[x, 0]) :
    HasDerivAt (fun y => ψ !₂[x, y]) (fderiv ℝ ψ !₂[x, 0] !₂[0, 1]) 0 := by
  have hv : HasDerivAt (fun y : ℝ => (!₂[x, y] : EuclideanSpace ℝ (Fin 2))) !₂[0, 1] 0 := by
    rw [show (fun y : ℝ => (!₂[x, y] : EuclideanSpace ℝ (Fin 2))) =
      fun y => !₂[x, 0] + y • !₂[0, 1] from funext fun y => by ext i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).const_add !₂[x, 0]
  exact hψ.hasFDerivAt.comp_hasDerivAt 0 hv

/-- The linearized 1D road operator `R(φ, ψ)(x) = D φ''(x) + c φ'(x) + ν ψ(x, 0) - μ φ(x)`. -/
def roadOp (D c mu nu : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) : ℝ :=
  D * deriv (deriv φ) x + c * deriv φ x + nu * ψ !₂[x, 0] - mu * φ x

theorem roadOp_def (D c mu nu : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) :
    roadOp D c mu nu φ ψ x =
      D * deriv (deriv φ) x + c * deriv φ x + nu * ψ !₂[x, 0] - mu * φ x := by rw [roadOp]

@[simp, grind =] theorem roadOp_apply (D c mu nu : ℝ) (φ : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) : roadOp D c mu nu φ ψ x =
      D * deriv (deriv φ) x + c * deriv φ x + nu * ψ !₂[x, 0] - mu * φ x := by rw [roadOp]

theorem roadOp_zero (D c mu nu x : ℝ) : roadOp D c mu nu 0 0 x = 0 := by simp

theorem roadOp_const (D c mu nu a b x : ℝ) :
    roadOp D c mu nu (fun _ => a) (fun _ => b) x = nu * b - mu * a := by simp

theorem roadOp_neg (D c mu nu : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) :
    roadOp D c mu nu (-φ) (-ψ) x = -roadOp D c mu nu φ ψ x := by
  have h1 : deriv (-φ) = -deriv φ := funext fun _ => deriv.neg
  have h2 : deriv (-deriv φ) x = -deriv (deriv φ) x := deriv.neg
  simp only [roadOp_apply, Pi.neg_apply, h1, h2]; ring

theorem roadOp_smul (D c mu nu a : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) :
    roadOp D c mu nu (a • φ) (a • ψ) x = a * roadOp D c mu nu φ ψ x := by
  have h1 : deriv (a • φ) = fun y => a * deriv φ y := funext fun _ => deriv_const_mul_field a
  have h2 : deriv (fun y => a * deriv φ y) x = a * deriv (deriv φ) x := deriv_const_mul_field a
  simp only [roadOp_apply, Pi.smul_apply, smul_eq_mul, h1, h2]; ring

theorem roadOp_add (D c mu nu : ℝ) {φ₁ φ₂ : ℝ → ℝ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : ℝ} (hφ₁ : ContDiffAt ℝ 2 φ₁ x) (hφ₂ : ContDiffAt ℝ 2 φ₂ x) :
    roadOp D c mu nu (φ₁ + φ₂) (ψ₁ + ψ₂) x =
      roadOp D c mu nu φ₁ ψ₁ x + roadOp D c mu nu φ₂ ψ₂ x := by
  have hdd₁ := (hφ₁.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdd₂ := (hφ₂.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : deriv (φ₁ + φ₂) =ᶠ[nhds x] fun y => deriv φ₁ y + deriv φ₂ y := by
    filter_upwards [hφ₁.eventually (by simp), hφ₂.eventually (by simp)] with y hy₁ hy₂
    exact deriv_fun_add (hy₁.differentiableAt two_ne_zero) (hy₂.differentiableAt two_ne_zero)
  have h2 := (EventuallyEq.hasDerivAt_iff hev).mpr (hdd₁.hasDerivAt.add hdd₂.hasDerivAt)
  simp only [roadOp_apply, Pi.add_apply,
    deriv_add (hφ₁.differentiableAt two_ne_zero) (hφ₂.differentiableAt two_ne_zero), h2.deriv]
  ring

theorem roadOp_sub (D c mu nu : ℝ) {φ₁ φ₂ : ℝ → ℝ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : ℝ} (hφ₁ : ContDiffAt ℝ 2 φ₁ x) (hφ₂ : ContDiffAt ℝ 2 φ₂ x) :
    roadOp D c mu nu (φ₁ - φ₂) (ψ₁ - ψ₂) x =
      roadOp D c mu nu φ₁ ψ₁ x - roadOp D c mu nu φ₂ ψ₂ x := by
  rw [sub_eq_add_neg, sub_eq_add_neg,
    roadOp_add (φ₂ := -φ₂) D c mu nu ψ₁ (-ψ₂) hφ₁ hφ₂.neg, roadOp_neg, sub_eq_add_neg]

theorem roadOp_comp_add (D c mu nu s : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ) : roadOp D c mu nu (fun t => φ (t + s)) (fun p => ψ (p + !₂[s, 0])) x =
      roadOp D c mu nu φ ψ (x + s) := by
  have h1 : deriv (fun t => φ (t + s)) = fun y => deriv φ (y + s) :=
    funext fun y => deriv_comp_add_const φ s y
  have h2 : deriv (fun y => deriv (fun t => φ (t + s)) y) x = deriv (deriv φ) (x + s) := by
    rw [h1]; exact deriv_comp_add_const (deriv φ) s x
  have hvec : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[s, 0] = !₂[x + s, 0] := by
    ext i; fin_cases i <;> simp
  simp only [roadOp_apply, deriv_comp_add_const, h2, hvec]

/-- The linearized 2D field operator `L(ψ)(p) = d Δψ(p) + c ∂_x ψ(p) + q(p₀) ψ(p)`. -/
def fieldLinearOp (d c : ℝ) (q : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  d * Δ ψ p + c * fderiv ℝ ψ p !₂[1, 0] + q (p 0) * ψ p

theorem fieldLinearOp_def (d c : ℝ) (q : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : fieldLinearOp d c q ψ p =
      d * Δ ψ p + c * fderiv ℝ ψ p !₂[1, 0] + q (p 0) * ψ p := by rw [fieldLinearOp]

@[simp, grind =] theorem fieldLinearOp_apply (d c : ℝ) (q : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fieldLinearOp d c q ψ p =
      d * Δ ψ p + c * fderiv ℝ ψ p !₂[1, 0] + q (p 0) * ψ p := by rw [fieldLinearOp]

theorem fieldLinearOp_zero (d c : ℝ) (q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fieldLinearOp d c q 0 p = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ => (0 : ℝ) := rfl; simp [h0]

theorem fieldLinearOp_const (d c : ℝ) (q : ℝ → ℝ) (b : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fieldLinearOp d c q (fun _ => b) p = q (p 0) * b := by simp

theorem fieldLinearOp_smul (d c : ℝ) (q : ℝ → ℝ) (a : ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ p) :
    fieldLinearOp d c q (a • ψ) p = a * fieldLinearOp d c q ψ p := by
  simp only [fieldLinearOp_apply, Pi.smul_apply, smul_eq_mul, InnerProductSpace.laplacian_smul a hψ,
    fderiv_const_smul (hψ.differentiableAt two_ne_zero) a, smul_apply]; ring

theorem fieldLinearOp_neg (d c : ℝ) (q : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    fieldLinearOp d c q (-ψ) p = -fieldLinearOp d c q ψ p := by
  have hΔ : Δ (-ψ) p = -Δ ψ p := by rw [InnerProductSpace.laplacian_neg, Pi.neg_apply]
  simp only [fieldLinearOp_apply, Pi.neg_apply, hΔ, fderiv_neg, neg_apply]; ring

theorem fieldLinearOp_add (d c : ℝ) (q : ℝ → ℝ) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h₁ : ContDiffAt ℝ 2 ψ₁ p) (h₂ : ContDiffAt ℝ 2 ψ₂ p) :
    fieldLinearOp d c q (ψ₁ + ψ₂) p = fieldLinearOp d c q ψ₁ p + fieldLinearOp d c q ψ₂ p := by
  simp only [fieldLinearOp_apply, Pi.add_apply, h₁.laplacian_add h₂,
    fderiv_add (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero), add_apply]
  ring

theorem fieldLinearOp_sub (d c : ℝ) (q : ℝ → ℝ) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h₁ : ContDiffAt ℝ 2 ψ₁ p) (h₂ : ContDiffAt ℝ 2 ψ₂ p) :
    fieldLinearOp d c q (ψ₁ - ψ₂) p = fieldLinearOp d c q ψ₁ p - fieldLinearOp d c q ψ₂ p := by
  rw [sub_eq_add_neg, fieldLinearOp_add (ψ₂ := -ψ₂) d c q h₁ h₂.neg, fieldLinearOp_neg,
    sub_eq_add_neg]

theorem fieldLinearOp_comp_reflectSecond (d c : ℝ) (q : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fieldLinearOp d c q (ψ ∘ reflectSecond) p = fieldLinearOp d c q ψ (reflectSecond p) := by
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    reflectSecond.toContinuousLinearEquiv
  have hΔ : Δ (ψ ∘ reflectSecond) p = Δ ψ (reflectSecond p) := by
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right reflectSecond ψ]; rfl
  have hf : fderiv ℝ (ψ ∘ reflectSecond) p = (fderiv ℝ ψ (reflectSecond p)).comp e :=
    reflectSecond.toContinuousLinearEquiv.comp_right_fderiv (f := ψ)
  have hr : e !₂[1, 0] = !₂[1, 0] := by ext i; fin_cases i <;> simp [e, reflectSecond_def]
  simp only [fieldLinearOp_apply, Function.comp_apply, hΔ, hf, ContinuousLinearMap.comp_apply,
    hr, reflectSecond_apply_zero]

theorem fieldLinearOp_comp_add_horiz (d c s : ℝ) (q : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fieldLinearOp d c (fun x => q (x + s)) (fun z => ψ (z + !₂[s, 0])) p =
      fieldLinearOp d c q ψ (p + !₂[s, 0]) := by
  simp only [fieldLinearOp_apply, TauCeti.laplacian_comp_add_right ψ !₂[s, 0],
    fderiv_comp_add_right !₂[s, 0], show (p + !₂[s, 0]) 0 = p 0 + s by simp]

private theorem laplacian_comp_proj_zero (u : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u (p 0)) :
    Δ (fun z : EuclideanSpace ℝ (Fin 2) => u (z 0)) p = deriv (deriv u) (p 0) := by
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdf : DifferentiableAt ℝ (fderiv ℝ (u ∘ proj)) p :=
    ((hu.comp p proj.contDiff.contDiffAt).fderiv_right
      (by norm_num)).differentiableAt one_ne_zero
  have hnb : ∀ᶠ y in nhds p, DifferentiableAt ℝ u (proj y) :=
    proj.continuous.continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hy => hy.differentiableAt two_ne_zero)
  have h0ev : (fun y => fderiv ℝ (u ∘ proj) y (b 0)) =ᶠ[nhds p] fun y => deriv u (proj y) := by
    filter_upwards [hnb] with y hy
    rw [fderiv_comp y hy proj.differentiableAt, ContinuousLinearMap.comp_apply, proj.fderiv,
      show proj (b 0) = 1 by simp [proj, b], fderiv_apply_one_eq_deriv]
  have h1ev : (fun y => fderiv ℝ (u ∘ proj) y (b 1)) =ᶠ[nhds p] 0 := by
    filter_upwards [hnb] with y hy
    rw [fderiv_comp y hy proj.differentiableAt, ContinuousLinearMap.comp_apply, proj.fderiv,
      show proj (b 1) = 0 by simp [proj, b], map_zero, Pi.zero_apply]
  have hdu' := (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change Δ (u ∘ proj) p = deriv (deriv u) (p 0)
  have hf0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) p = 0 := fderiv_const_apply (0 : ℝ)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf, Fin.sum_univ_two, h0ev.fderiv_eq,
    h1ev.fderiv_eq, show (fun y => deriv u (proj y)) = deriv u ∘ proj from rfl,
    fderiv_comp p hdu' proj.differentiableAt, ContinuousLinearMap.comp_apply, proj.fderiv,
    show proj (b 0) = 1 by simp [proj, b], fderiv_apply_one_eq_deriv, hf0]
  simp; rfl

theorem fieldLinearOp_eq_periodicEllipticOp (d c : ℝ) (q u : ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u (p 0)) :
    fieldLinearOp d c q (fun z => u (z 0)) p =
      PeriodicElliptic.periodicEllipticOp (fun _ => d) (fun _ => c) q u (p 0) := by
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hf : fderiv ℝ (u ∘ proj) p !₂[1, 0] = deriv u (p 0) := by
    rw [fderiv_comp p (hu.differentiableAt two_ne_zero) proj.differentiableAt,
      ContinuousLinearMap.comp_apply, proj.fderiv, show proj !₂[1, 0] = 1 by simp [proj],
      fderiv_apply_one_eq_deriv]; rfl
  rw [fieldLinearOp_apply, laplacian_comp_proj_zero u hu,
    show fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) => u (z 0)) p !₂[1, 0] =
      deriv u (p 0) from hf, PeriodicElliptic.periodicEllipticOp_apply]

/-- The road-field boundary exchange operator
`B(φ, ψ)(x) = d ∂_y^+ ψ(x, 0) + μ φ(x) - ν ψ(x, 0)`. -/
def roadFieldCoupling (d mu nu : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ) : ℝ :=
  d * derivWithin (fun y => ψ !₂[x, y]) (Ici 0) 0 + mu * φ x - nu * ψ !₂[x, 0]

theorem roadFieldCoupling_def (d mu nu : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : ℝ) : roadFieldCoupling d mu nu φ ψ x =
      d * derivWithin (fun y => ψ !₂[x, y]) (Ici 0) 0 + mu * φ x - nu * ψ !₂[x, 0] := by
  rw [roadFieldCoupling]

@[simp, grind =] theorem roadFieldCoupling_apply (d mu nu : ℝ) (φ : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) : roadFieldCoupling d mu nu φ ψ x =
      d * derivWithin (fun y => ψ !₂[x, y]) (Ici 0) 0 + mu * φ x - nu * ψ !₂[x, 0] := by
  rw [roadFieldCoupling]

theorem roadFieldCoupling_eq_deriv (d mu nu : ℝ) (φ : ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : ℝ} (hψ : DifferentiableAt ℝ (fun y => ψ !₂[x, y]) 0) :
    roadFieldCoupling d mu nu φ ψ x =
      d * deriv (fun y => ψ !₂[x, y]) 0 + mu * φ x - nu * ψ !₂[x, 0] := by
  rw [roadFieldCoupling_apply,
    hψ.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]

theorem roadFieldCoupling_eq_fderiv (d mu nu : ℝ) (φ : ℝ → ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : ℝ} (hψ : DifferentiableAt ℝ ψ !₂[x, 0]) :
    roadFieldCoupling d mu nu φ ψ x =
      d * fderiv ℝ ψ !₂[x, 0] !₂[0, 1] + mu * φ x - nu * ψ !₂[x, 0] := by
  have hc := hasDerivAt_vert_comp hψ
  rw [roadFieldCoupling_eq_deriv d mu nu φ hc.differentiableAt, hc.deriv]

theorem roadFieldCoupling_zero (d mu nu x : ℝ) :
    roadFieldCoupling d mu nu 0 0 x = 0 := by simp

theorem roadFieldCoupling_const (d mu nu a b x : ℝ) :
    roadFieldCoupling d mu nu (fun _ => a) (fun _ => b) x = mu * a - nu * b := by simp

theorem roadFieldCoupling_comp_add_horiz (d mu nu s : ℝ) (φ : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℝ) :
    roadFieldCoupling d mu nu (fun t => φ (t + s)) (fun p => ψ (p + !₂[s, 0])) x =
      roadFieldCoupling d mu nu φ ψ (x + s) := by
  have hvec : ∀ y : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) + !₂[s, 0] = !₂[x + s, y] :=
    fun y => by ext i; fin_cases i <;> simp
  simp only [roadFieldCoupling_apply, hvec]

/-! ### Weak PDE Predicates, Subsolutions, and Generalized Eigenvalues -/

/-- Weak `W^{2,3}_{loc}` differential inequality `R(φ, ψ) + λ φ ≤ 0` on `ℝ`. -/
def WeakRoadLe (D c mu nu lam : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (U : Opens ℝ) (w : TauCeti.Wkp (volume : Measure ℝ) U 3 2),
    (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (U : Set ℝ)] φ →
      ∀ᵐ x ∂volume.restrict (U : Set ℝ), D * LinearMap.trace ℝ ℝ
        (TauCeti.Wkp.iteratedGradient 1 w x) + c * deriv φ x + nu * ψ !₂[x, 0] +
        (lam - mu) * φ x ≤ 0

theorem weakRoadLe_iff {D c mu nu lam : ℝ} {φ : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    WeakRoadLe D c mu nu lam φ ψ ↔ ∀ (U : Opens ℝ) (w : TauCeti.Wkp (volume : Measure ℝ) U 3 2),
      (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (U : Set ℝ)] φ →
        ∀ᵐ x ∂volume.restrict (U : Set ℝ), D * LinearMap.trace ℝ ℝ
          (TauCeti.Wkp.iteratedGradient 1 w x) + c * deriv φ x + nu * ψ !₂[x, 0] +
          (lam - mu) * φ x ≤ 0 := by rw [WeakRoadLe]

theorem WeakRoadLe.of_contDiff {D c mu nu lam : ℝ} {φ : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hR : ∀ x : ℝ, roadOp D c mu nu φ ψ x + lam * φ x ≤ 0) : WeakRoadLe D c mu nu lam φ ψ := by
  rw [weakRoadLe_iff]; intro U w hw
  filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hφ.contDiffOn hw] with x hx
  rw [show LinearMap.trace ℝ ℝ (TauCeti.Wkp.iteratedGradient 1 w x) = deriv (deriv φ) x by
    rw [hx, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]]
  have hRx := hR x; rw [roadOp_apply] at hRx; linarith

/-- Weak `W^{2,3}_{loc}` differential equality `R(φ, ψ) + λ φ = 0` on `ℝ`. -/
def WeakRoadEq (D c mu nu lam : ℝ) (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (U : Opens ℝ) (w : TauCeti.Wkp (volume : Measure ℝ) U 3 2),
    (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (U : Set ℝ)] φ →
      ∀ᵐ x ∂volume.restrict (U : Set ℝ), D * LinearMap.trace ℝ ℝ
        (TauCeti.Wkp.iteratedGradient 1 w x) + c * deriv φ x + nu * ψ !₂[x, 0] +
        (lam - mu) * φ x = 0

theorem weakRoadEq_iff {D c mu nu lam : ℝ} {φ : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    WeakRoadEq D c mu nu lam φ ψ ↔ ∀ (U : Opens ℝ) (w : TauCeti.Wkp (volume : Measure ℝ) U 3 2),
      (TauCeti.Wkp.value 2 w : ℝ → ℝ) =ᵐ[volume.restrict (U : Set ℝ)] φ →
        ∀ᵐ x ∂volume.restrict (U : Set ℝ), D * LinearMap.trace ℝ ℝ
          (TauCeti.Wkp.iteratedGradient 1 w x) + c * deriv φ x + nu * ψ !₂[x, 0] +
          (lam - mu) * φ x = 0 := by rw [WeakRoadEq]

/-- Weak `W^{2,3}_{loc}` differential inequality `L(ψ) + λ ψ ≤ 0` on `S ⊆ ℝ²`. -/
def WeakFieldLe (d c : ℝ) (q : ℝ → ℝ) (lam : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (V : Opens (EuclideanSpace ℝ (Fin 2))) (w : TauCeti.Wkp (volume : Measure _) V 3 2),
    (V : Set _) ⊆ S → (TauCeti.Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] ψ →
      ∀ᵐ p ∂volume.restrict (V : Set _), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] +
        (q (p 0) + lam) * ψ p ≤ 0

theorem weakFieldLe_iff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} : WeakFieldLe d c q lam S ψ ↔
      ∀ (V : Opens (EuclideanSpace ℝ (Fin 2))) (w : TauCeti.Wkp (volume : Measure _) V 3 2),
        (V : Set _) ⊆ S → (TauCeti.Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] ψ →
          ∀ᵐ p ∂volume.restrict (V : Set _), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
            (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] +
            (q (p 0) + lam) * ψ p ≤ 0 := by rw [WeakFieldLe]

theorem WeakFieldLe.mono_set {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsub : S₁ ⊆ S₂) (h : WeakFieldLe d c q lam S₂ ψ) : WeakFieldLe d c q lam S₁ ψ :=
  fun V w hV hw => h V w (hV.trans hsub) hw

theorem WeakFieldLe.of_contDiff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hL : ∀ p ∈ S, fieldLinearOp d c q ψ p + lam * ψ p ≤ 0) :
    WeakFieldLe d c q lam S ψ := by
  rw [weakFieldLe_iff]; intro V w hVS hw
  filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hψ.contDiffOn hw,
    ae_restrict_mem V.isOpen.measurableSet] with p hp hpV
  rw [show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w p) =
      Δ ψ p by rw [hp, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one]]
  have hLp := hL p (hVS hpV); rw [fieldLinearOp_apply] at hLp; linarith

theorem WeakFieldLe.comp_reflectSecond {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : WeakFieldLe d c q lam (reflectSecond ⁻¹' S) ψ) :
    WeakFieldLe d c q lam S (ψ ∘ reflectSecond) := by
  rw [weakFieldLe_iff] at h ⊢; intro V w hVS hw
  let W : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨reflectSecond '' (V : Set _), reflectSecond.toHomeomorph.isOpenMap _ V.isOpen⟩
  have hWS : (W : Set _) ⊆ reflectSecond ⁻¹' S := by
    rintro _ ⟨p, hp, rfl⟩; simpa [reflectSecond_reflectSecond] using hVS hp
  have hWV : (W : Set _) = reflectSecond.toContinuousLinearEquiv ⁻¹' (V : Set _) := by
    ext p; refine ⟨?_, fun hp => ⟨reflectSecond p, hp, reflectSecond_reflectSecond p⟩⟩
    rintro ⟨q, hq, rfl⟩; simpa [reflectSecond_reflectSecond] using hq
  obtain ⟨u, hu_val, hu_grad, _⟩ := TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv
    (by norm_num) reflectSecond.toContinuousLinearEquiv hWV w
  have hmapsW : MapsTo reflectSecond (W : Set _) (V : Set _) := fun p hp => by
    simpa [hWV] using hp
  have hmapsV : MapsTo reflectSecond (V : Set _) (W : Set _) := fun p hp => ⟨p, hp, rfl⟩
  have hmpW := measurePreserving_reflectSecond.quasiMeasurePreserving.restrict hmapsW
  have hmpV := measurePreserving_reflectSecond.quasiMeasurePreserving.restrict hmapsV
  have hu_eq : (TauCeti.Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (W : Set _)] ψ := by
    filter_upwards [hu_val, hmpW.ae hw] with p hp₁ hp₂
    simpa [Function.comp_apply, reflectSecond_reflectSecond] using hp₁.trans hp₂
  filter_upwards [hmpV.ae (h W u hWS hu_eq), hmpV.ae hu_grad] with p hpW hpg
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    reflectSecond.toContinuousLinearEquiv
  have hadj : ContinuousLinearMap.adjoint e = e := ContinuousLinearMap.ext fun x =>
    ext_inner_right ℝ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two]; simp [e, reflectSecond_apply_zero, reflectSecond_apply_one]
  have hcomp : e.toLinearMap * (TauCeti.Wkp.iteratedGradient 1 w p).toLinearMap * e.toLinearMap =
      (ContinuousLinearMap.adjoint e ∘SL TauCeti.Wkp.iteratedGradient 1 w p ∘SL e).toLinearMap := by
    ext v; simp [e, hadj]
  have hee : e.toLinearMap * e.toLinearMap = 1 := by ext v; simp [e, reflectSecond_reflectSecond]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.Wkp.iteratedGradient 1 u (reflectSecond p)) =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w p) := by
    rw [show TauCeti.Wkp.iteratedGradient 1 u (reflectSecond p) = ContinuousLinearMap.adjoint e ∘SL
      TauCeti.Wkp.iteratedGradient 1 w p ∘SL e by simpa [e, reflectSecond_reflectSecond] using hpg,
      ← hcomp, LinearMap.trace_mul_comm, ← mul_assoc, hee, one_mul]
  have hr : e !₂[1, 0] = !₂[1, 0] := by ext i; fin_cases i <;> simp [e, reflectSecond_def]
  have hf : fderiv ℝ (ψ ∘ reflectSecond) p = (fderiv ℝ ψ (reflectSecond p)).comp e :=
    reflectSecond.toContinuousLinearEquiv.comp_right_fderiv (f := ψ)
  rw [htr] at hpW
  simpa [Function.comp_apply, reflectSecond_apply_zero, hf, ContinuousLinearMap.comp_apply, hr]
    using hpW

theorem WeakFieldLe.add {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsOpen S)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : WeakFieldLe d c q lam S ψ₁) (h₂ : WeakFieldLe d c q lam S ψ₂)
    (hm₁ : MemWkpLocOn 3 2 S ψ₁) (hm₂ : MemWkpLocOn 3 2 S ψ₂)
    (hc₁ : ContDiffOn ℝ 1 ψ₁ S) (hc₂ : ContDiffOn ℝ 1 ψ₂ S) :
    WeakFieldLe d c q lam S (ψ₁ + ψ₂) := by
  rw [weakFieldLe_iff]; intro V w hVS hw
  obtain ⟨B, hBo, hBcomp, hBc, _, hBu⟩ := IsOpen.exists_iUnion_isOpen_isCompact_closure V.isOpen
  suffices h : ∀ n, ∀ᵐ p ∂volume.restrict (B n),
      d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w p) +
        c * fderiv ℝ (ψ₁ + ψ₂) p !₂[1, 0] + (q (p 0) + lam) * (ψ₁ + ψ₂) p ≤ 0 by
    have hU := (ae_restrict_iUnion_iff B _).mpr h; rwa [hBu] at hU
  intro n; let Bn : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨B n, hBo n⟩
  have hBV : Bn ≤ V := subset_closure.trans (hBc n)
  have hBcs : closure (Bn : Set _) ⊆ S := (hBc n).trans hVS
  obtain ⟨w₁, hw₁⟩ := hm₁ Bn ((hBcomp n).isBounded.subset subset_closure) hBcs
  obtain ⟨w₂, hw₂⟩ := hm₂ Bn ((hBcomp n).isBounded.subset subset_closure) hBcs
  have hweq : TauCeti.Wkp.restrictL hBV 2 w = w₁ + w₂ := by
    apply TauCeti.Wkp.ext 2; rw [TauCeti.Wkp.value_add]; ext1
    filter_upwards [TauCeti.Wkp.value_restrictL_ae hBV 2 w,
      ae_restrict_of_ae_restrict_of_subset hBV hw, hw₁, hw₂,
      Lp.coeFn_add (TauCeti.Wkp.value 2 w₁) (TauCeti.Wkp.value 2 w₂)] with p h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢; rw [h1, h2, h5, h3, h4]
  have hgrad_sum : TauCeti.Wkp.iteratedGradient 1 w =ᵐ[volume.restrict (Bn : Set _)]
      fun p => TauCeti.Wkp.iteratedGradient 1 w₁ p + TauCeti.Wkp.iteratedGradient 1 w₂ p := by
    have hres := TauCeti.Wkp.iteratedGradient_restrictL_ae hBV 1 w; rw [hweq] at hres
    filter_upwards [hres, Lp.coeFn_add (TauCeti.Wkp.iteratedGradient 1 w₁)
      (TauCeti.Wkp.iteratedGradient 1 w₂)] with p hp1 hp2
    rw [show TauCeti.Wkp.iteratedGradient 1 (w₁ + w₂) =
        TauCeti.Wkp.iteratedGradient 1 w₁ + TauCeti.Wkp.iteratedGradient 1 w₂ by
      simp only [← TauCeti.Wkp.iteratedGradientL_apply, map_add]] at hp1
    exact hp1.symm.trans hp2
  have hBsub : (Bn : Set _) ⊆ S := subset_closure.trans hBcs
  filter_upwards [hgrad_sum, h₁ Bn w₁ hBsub hw₁, h₂ Bn w₂ hBsub hw₂,
    ae_restrict_mem Bn.isOpen.measurableSet] with p hp hp₁ hp₂ hpB
  have hf : fderiv ℝ (ψ₁ + ψ₂) p !₂[1, 0] = fderiv ℝ ψ₁ p !₂[1, 0] + fderiv ℝ ψ₂ p !₂[1, 0] := by
    rw [fderiv_add ((hc₁.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds (hBsub hpB)))
      ((hc₂.differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds (hBsub hpB))), add_apply]
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w p) =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w₁ p) +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w₂ p) := by
    rw [hp]; exact map_add (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.Wkp.iteratedGradient 1 w₁ p).toLinearMap
      (TauCeti.Wkp.iteratedGradient 1 w₂ p).toLinearMap
  simp only [Pi.add_apply, htr, hf]; linarith

/-- Weak `W^{2,3}_{loc}` differential equality `L(ψ) + λ ψ = 0` on `S ⊆ ℝ²`. -/
def WeakFieldEq (d c : ℝ) (q : ℝ → ℝ) (lam : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (V : Opens (EuclideanSpace ℝ (Fin 2))) (w : TauCeti.Wkp (volume : Measure _) V 3 2),
    (V : Set _) ⊆ S → (TauCeti.Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] ψ →
      ∀ᵐ p ∂volume.restrict (V : Set _), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] +
        (q (p 0) + lam) * ψ p = 0

theorem weakFieldEq_iff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} : WeakFieldEq d c q lam S ψ ↔
      ∀ (V : Opens (EuclideanSpace ℝ (Fin 2))) (w : TauCeti.Wkp (volume : Measure _) V 3 2),
        (V : Set _) ⊆ S → (TauCeti.Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (V : Set _)] ψ →
          ∀ᵐ p ∂volume.restrict (V : Set _), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
            (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] +
            (q (p 0) + lam) * ψ p = 0 := by rw [WeakFieldEq]

/-- A `W^{2,3}_{loc}` test subsolution `(φ, ψ)` for the coupled road-field eigenvalue problem. -/
def IsRoadFieldLinearSubsol (D d c mu nu : ℝ) (q : ℝ → ℝ) (lam : ℝ)
    (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ MemWkpLocOn 3 2 univ φ ∧ ContDiffOn ℝ 1 ψ (closure upperHalfPlane) ∧
  MemWkpLocClosed 3 2 (closure upperHalfPlane) ψ ∧ (∀ x : ℝ, 0 ≤ φ x) ∧
  (∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p) ∧
  ((∃ x : ℝ, φ x ≠ 0) ∨ (∃ p ∈ upperHalfPlane, ψ p ≠ 0)) ∧ WeakRoadLe D c mu nu lam φ ψ ∧
  WeakFieldLe d c q lam upperHalfPlane ψ ∧
  (∀ᵐ x ∂(volume : Measure ℝ), roadFieldCoupling d mu nu φ ψ x ≤ 0)

theorem isRoadFieldLinearSubsol_iff {D d c mu nu : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ ↔
      ContDiff ℝ 1 φ ∧ MemWkpLocOn 3 2 univ φ ∧ ContDiffOn ℝ 1 ψ (closure upperHalfPlane) ∧
      MemWkpLocClosed 3 2 (closure upperHalfPlane) ψ ∧ (∀ x : ℝ, 0 ≤ φ x) ∧
      (∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p) ∧
      ((∃ x : ℝ, φ x ≠ 0) ∨ (∃ p ∈ upperHalfPlane, ψ p ≠ 0)) ∧ WeakRoadLe D c mu nu lam φ ψ ∧
      WeakFieldLe d c q lam upperHalfPlane ψ ∧
      (∀ᵐ x ∂(volume : Measure ℝ), roadFieldCoupling d mu nu φ ψ x ≤ 0) := by
  rw [IsRoadFieldLinearSubsol]

theorem IsRoadFieldLinearSubsol.of_contDiff {D d c mu nu : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    (hψ_cd : ContDiff ℝ 2 ψ) (hφ_nn : ∀ x : ℝ, 0 ≤ φ x)
    (hψ_nn : ∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p)
    (hnt : (∃ x : ℝ, φ x ≠ 0) ∨ (∃ p ∈ upperHalfPlane, ψ p ≠ 0))
    (hR : ∀ x : ℝ, roadOp D c mu nu φ ψ x + lam * φ x ≤ 0)
    (hL : ∀ p ∈ upperHalfPlane, fieldLinearOp d c q ψ p + lam * ψ p ≤ 0)
    (hB : ∀ x : ℝ, roadFieldCoupling d mu nu φ ψ x ≤ 0) :
    IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ :=
  isRoadFieldLinearSubsol_iff.mpr ⟨hφ_cd.of_le (by norm_num), memWkpLocOn_of_contDiff univ hφ_cd,
    hψ_cd.contDiffOn.of_le (by norm_num),
      memWkpLocClosed_of_contDiff (closure upperHalfPlane) hψ_cd,
    hφ_nn, hψ_nn, hnt, WeakRoadLe.of_contDiff hφ_cd hR, WeakFieldLe.of_contDiff hψ_cd hL,
    ae_of_all _ hB⟩

/-- The generalized principal eigenvalue `λ₁(Ω)` for the linearized road-field system. -/
def roadFieldPrincipalEigenvalue (D d c mu nu : ℝ) (q : ℝ → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ φ ψ, IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ}

theorem roadFieldPrincipalEigenvalue_def (D d c mu nu : ℝ) (q : ℝ → ℝ) :
    roadFieldPrincipalEigenvalue D d c mu nu q =
      sSup {lam : ℝ | ∃ φ ψ, IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ} := by
  rw [roadFieldPrincipalEigenvalue]

/-- A `W^{2,3}_{loc}` Neumann-type test subsolution `ψ` on `upperHalfPlane`
(`∂_y ψ|_{y=0} ≥ 0`). -/
def IsHalfPlaneNeumannSubsol (d c : ℝ) (q : ℝ → ℝ) (lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 1 ψ (closure upperHalfPlane) ∧ MemWkpLocClosed 3 2 (closure upperHalfPlane) ψ ∧
  (∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p) ∧ (∃ p ∈ upperHalfPlane, ψ p ≠ 0) ∧
  WeakFieldLe d c q lam upperHalfPlane ψ ∧
  (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ derivWithin (fun y => ψ !₂[x, y]) (Ici 0) 0)

theorem isHalfPlaneNeumannSubsol_iff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} : IsHalfPlaneNeumannSubsol d c q lam ψ ↔
      ContDiffOn ℝ 1 ψ (closure upperHalfPlane) ∧ MemWkpLocClosed 3 2 (closure upperHalfPlane) ψ ∧
      (∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p) ∧ (∃ p ∈ upperHalfPlane, ψ p ≠ 0) ∧
      WeakFieldLe d c q lam upperHalfPlane ψ ∧
      (∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ derivWithin (fun y => ψ !₂[x, y]) (Ici 0) 0) := by
  rw [IsHalfPlaneNeumannSubsol]

theorem IsHalfPlaneNeumannSubsol.of_contDiff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_nn : ∀ p ∈ closure upperHalfPlane, 0 ≤ ψ p) (hnt : ∃ p ∈ upperHalfPlane, ψ p ≠ 0)
    (hL : ∀ p ∈ upperHalfPlane, fieldLinearOp d c q ψ p + lam * ψ p ≤ 0)
    (hN : ∀ x : ℝ, 0 ≤ fderiv ℝ ψ !₂[x, 0] !₂[0, 1]) : IsHalfPlaneNeumannSubsol d c q lam ψ := by
  refine isHalfPlaneNeumannSubsol_iff.mpr ⟨hψ_cd.contDiffOn.of_le (by norm_num),
    memWkpLocClosed_of_contDiff (closure upperHalfPlane) hψ_cd, hψ_nn, hnt,
    WeakFieldLe.of_contDiff hψ_cd hL, ae_of_all _ fun x => ?_⟩
  have hd := hasDerivAt_vert_comp (hψ_cd.differentiable two_ne_zero !₂[x, 0])
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]; exact hN x

/-- The generalized principal eigenvalue `λ₁(-L, Ω)` for the Neumann problem without road. -/
def halfPlaneNeumannEigenvalue (d c : ℝ) (q : ℝ → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ ψ, IsHalfPlaneNeumannSubsol d c q lam ψ}

theorem halfPlaneNeumannEigenvalue_def (d c : ℝ) (q : ℝ → ℝ) :
    halfPlaneNeumannEigenvalue d c q =
      sSup {lam : ℝ | ∃ ψ, IsHalfPlaneNeumannSubsol d c q lam ψ} := by
  rw [halfPlaneNeumannEigenvalue]

/-- A `W^{2,3}_{loc}(ℝ²)` test subsolution `ψ` for the whole-plane generalized eigenvalue. -/
def IsWholePlaneSubsol (d c : ℝ) (q : ℝ → ℝ) (lam : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ MemWkpLocOn 3 2 univ ψ ∧ (∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ ψ p) ∧
  (∃ p : EuclideanSpace ℝ (Fin 2), ψ p ≠ 0) ∧ WeakFieldLe d c q lam univ ψ

theorem isWholePlaneSubsol_iff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsWholePlaneSubsol d c q lam ψ ↔ ContDiff ℝ 1 ψ ∧ MemWkpLocOn 3 2 univ ψ ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ ψ p) ∧ (∃ p : EuclideanSpace ℝ (Fin 2), ψ p ≠ 0) ∧
      WeakFieldLe d c q lam univ ψ := by rw [IsWholePlaneSubsol]

theorem IsWholePlaneSubsol.of_contDiff {d c : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_nn : ∀ p : EuclideanSpace ℝ (Fin 2), 0 ≤ ψ p) (hnt : ∃ p, ψ p ≠ 0)
    (hL : ∀ p : EuclideanSpace ℝ (Fin 2), fieldLinearOp d c q ψ p + lam * ψ p ≤ 0) :
    IsWholePlaneSubsol d c q lam ψ :=
  isWholePlaneSubsol_iff.mpr ⟨hψ_cd.of_le (by norm_num), memWkpLocOn_of_contDiff univ hψ_cd,
    hψ_nn, hnt, WeakFieldLe.of_contDiff hψ_cd (fun p _ => hL p)⟩

/-- The whole-plane generalized principal eigenvalue `λ₁(-L, ℝ²)`. -/
def wholePlaneEigenvalue (d c : ℝ) (q : ℝ → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ ψ, IsWholePlaneSubsol d c q lam ψ}

theorem wholePlaneEigenvalue_def (d c : ℝ) (q : ℝ → ℝ) :
    wholePlaneEigenvalue d c q = sSup {lam : ℝ | ∃ ψ, IsWholePlaneSubsol d c q lam ψ} := by
  rw [wholePlaneEigenvalue]

/-- A horizontally `ell`-periodic `W^{2,3}_{loc}` test subsolution `(φ, ψ)` for the
road-field system. -/
def IsRoadFieldPeriodicSubsol (D d c mu nu ell : ℝ) (q : ℝ → ℝ) (lam : ℝ)
    (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < ell ∧ IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ ∧
  Function.Periodic φ ell ∧ (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[ell, 0]) = ψ p)

theorem isRoadFieldPeriodicSubsol_iff {D d c mu nu ell : ℝ} {q : ℝ → ℝ} {lam : ℝ}
    {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsRoadFieldPeriodicSubsol D d c mu nu ell q lam φ ψ ↔
      0 < ell ∧ IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ ∧
      Function.Periodic φ ell ∧ (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[ell, 0]) = ψ p) := by
  rw [IsRoadFieldPeriodicSubsol]

theorem IsRoadFieldPeriodicSubsol.to_isRoadFieldLinearSubsol {D d c mu nu ell : ℝ}
    {q : ℝ → ℝ} {lam : ℝ} {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsRoadFieldPeriodicSubsol D d c mu nu ell q lam φ ψ) :
    IsRoadFieldLinearSubsol D d c mu nu q lam φ ψ := (isRoadFieldPeriodicSubsol_iff.mp h).2.1

/-- The periodic generalized principal eigenvalue `λ_p(Ω)` of the road-field system. -/
def roadFieldPeriodicEigenvalue (D d c mu nu ell : ℝ) (q : ℝ → ℝ) : ℝ :=
  sSup {lam : ℝ | ∃ φ ψ, IsRoadFieldPeriodicSubsol D d c mu nu ell q lam φ ψ}

theorem roadFieldPeriodicEigenvalue_def (D d c mu nu ell : ℝ) (q : ℝ → ℝ) :
    roadFieldPeriodicEigenvalue D d c mu nu ell q =
      sSup {lam : ℝ | ∃ φ ψ, IsRoadFieldPeriodicSubsol D d c mu nu ell q lam φ ψ} := by
  rw [roadFieldPeriodicEigenvalue]

/-! ### Truncated-Domain and Periodic Eigenpairs -/

/-- A `W^{2,3}` principal eigenpair `(λ, φ, ψ)` on `halfBall2D R` and `roadInterval R`. -/
def HasHalfBallRoadFieldEigenpair (D d c mu nu : ℝ) (q : ℝ → ℝ) (R lam : ℝ)
    (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < R ∧ ContDiffOn ℝ 1 φ (closure (roadInterval R)) ∧
  (∃ wφ : TauCeti.Wkp (volume : Measure ℝ) ⟨roadInterval R, isOpen_roadInterval R⟩ 3 2,
    (TauCeti.Wkp.value 2 wφ : ℝ → ℝ) =ᵐ[volume.restrict (roadInterval R)] φ ∧
    ∀ᵐ x ∂volume.restrict (roadInterval R), D * LinearMap.trace ℝ ℝ
      (TauCeti.Wkp.iteratedGradient 1 wφ x) + c * deriv φ x + nu * ψ !₂[x, 0] +
      (lam - mu) * φ x = 0) ∧ ContDiffOn ℝ 1 ψ (closure (halfBall2D R)) ∧
  (∃ wψ : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ⟨halfBall2D R, isOpen_halfBall2D R⟩ 3 2,
    (TauCeti.Wkp.value 2 wψ : _ → ℝ) =ᵐ[volume.restrict (halfBall2D R)] ψ ∧
    ∀ᵐ p ∂volume.restrict (halfBall2D R), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (TauCeti.Wkp.iteratedGradient 1 wψ p) + c * fderiv ℝ ψ p !₂[1, 0] +
      (q (p 0) + lam) * ψ p = 0) ∧
  (∀ x ∈ roadInterval R, roadFieldCoupling d mu nu φ ψ x = 0) ∧
  (∀ x ∈ roadInterval R, 0 < φ x) ∧ (∀ p ∈ halfBall2D R, 0 < ψ p) ∧
  (∀ p ∈ frontier (halfBall2D R) \ {p | p 0 ∈ roadInterval R ∧ p 1 = 0}, ψ p = 0) ∧
  φ R = 0 ∧ φ (-R) = 0

theorem hasHalfBallRoadFieldEigenpair_iff {D d c mu nu : ℝ} {q : ℝ → ℝ} {R lam : ℝ}
    {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    HasHalfBallRoadFieldEigenpair D d c mu nu q R lam φ ψ ↔
      0 < R ∧ ContDiffOn ℝ 1 φ (closure (roadInterval R)) ∧
      (∃ wφ : TauCeti.Wkp (volume : Measure ℝ) ⟨roadInterval R, isOpen_roadInterval R⟩ 3 2,
        (TauCeti.Wkp.value 2 wφ : ℝ → ℝ) =ᵐ[volume.restrict (roadInterval R)] φ ∧
        ∀ᵐ x ∂volume.restrict (roadInterval R), D * LinearMap.trace ℝ ℝ
          (TauCeti.Wkp.iteratedGradient 1 wφ x) + c * deriv φ x + nu * ψ !₂[x, 0] +
          (lam - mu) * φ x = 0) ∧ ContDiffOn ℝ 1 ψ (closure (halfBall2D R)) ∧
      (∃ wψ : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          ⟨halfBall2D R, isOpen_halfBall2D R⟩ 3 2,
        (TauCeti.Wkp.value 2 wψ : _ → ℝ) =ᵐ[volume.restrict (halfBall2D R)] ψ ∧
        ∀ᵐ p ∂volume.restrict (halfBall2D R), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (TauCeti.Wkp.iteratedGradient 1 wψ p) + c * fderiv ℝ ψ p !₂[1, 0] +
          (q (p 0) + lam) * ψ p = 0) ∧
      (∀ x ∈ roadInterval R, roadFieldCoupling d mu nu φ ψ x = 0) ∧
      (∀ x ∈ roadInterval R, 0 < φ x) ∧ (∀ p ∈ halfBall2D R, 0 < ψ p) ∧
      (∀ p ∈ frontier (halfBall2D R) \ {p | p 0 ∈ roadInterval R ∧ p 1 = 0}, ψ p = 0) ∧
      φ R = 0 ∧ φ (-R) = 0 := by rw [HasHalfBallRoadFieldEigenpair]

/-- A `W^{2,3}` Dirichlet principal eigenpair `(λ, ψ)` for `L` on `Metric.ball P R`. -/
def HasDirichletBallEigenpair (d c : ℝ) (q : ℝ → ℝ) (P : EuclideanSpace ℝ (Fin 2))
    (R lam : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < R ∧ ContDiffOn ℝ 1 ψ (Metric.closedBall P R) ∧
  (∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ⟨Metric.ball P R, Metric.isOpen_ball⟩ 3 2,
    (TauCeti.Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (Metric.ball P R)] ψ ∧
    ∀ᵐ p ∂volume.restrict (Metric.ball P R), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] +
      (q (p 0) + lam) * ψ p = 0) ∧
  (∀ p ∈ Metric.sphere P R, ψ p = 0) ∧ (∀ p ∈ Metric.ball P R, 0 < ψ p)

theorem hasDirichletBallEigenpair_iff {d c : ℝ} {q : ℝ → ℝ} {P : EuclideanSpace ℝ (Fin 2)}
    {R lam : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    HasDirichletBallEigenpair d c q P R lam ψ ↔
      0 < R ∧ ContDiffOn ℝ 1 ψ (Metric.closedBall P R) ∧
      (∃ w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          ⟨Metric.ball P R, Metric.isOpen_ball⟩ 3 2,
        (TauCeti.Wkp.value 2 w : _ → ℝ) =ᵐ[volume.restrict (Metric.ball P R)] ψ ∧
        ∀ᵐ p ∂volume.restrict (Metric.ball P R), d * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (TauCeti.Wkp.iteratedGradient 1 w p) + c * fderiv ℝ ψ p !₂[1, 0] +
          (q (p 0) + lam) * ψ p = 0) ∧
      (∀ p ∈ Metric.sphere P R, ψ p = 0) ∧ (∀ p ∈ Metric.ball P R, 0 < ψ p) := by
  rw [HasDirichletBallEigenpair]

/-- Vertical translation preserves Dirichlet ball eigenpairs because `q` depends only on `p₀`. -/
theorem HasDirichletBallEigenpair.translate_vert {d c : ℝ} {q : ℝ → ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} {R lam : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : HasDirichletBallEigenpair d c q P R lam ψ) (τ : ℝ) :
    HasDirichletBallEigenpair d c q (P + !₂[0, τ]) R lam (fun p => ψ (p - !₂[0, τ])) := by
  rw [hasDirichletBallEigenpair_iff] at h ⊢
  rcases h with ⟨hR, hcd, ⟨w, hw_val, hw_eq⟩, hsphere, hpos⟩
  let v : EuclideanSpace ℝ (Fin 2) := !₂[0, τ]; let P' := P + v
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball P R, Metric.isOpen_ball⟩
  let B' : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball P' R, Metric.isOpen_ball⟩
  have hmaps : MapsTo (· + (-v)) (B' : Set (EuclideanSpace ℝ (Fin 2))) (B : Set _) := fun p hp => by
    change p ∈ Metric.ball P' R at hp; change p + (-v) ∈ Metric.ball P R
    rw [Metric.mem_ball, dist_eq_norm] at hp ⊢; rwa [show p + (-v) - P = p - (P + v) by abel]
  have hmaps_cb : MapsTo (fun p : EuclideanSpace ℝ (Fin 2) => p - v)
      (Metric.closedBall P' R) (Metric.closedBall P R) := fun p hp => by
    rw [Metric.mem_closedBall] at hp ⊢; simpa [P', dist_eq_norm, sub_add_eq_sub_sub_swap] using hp
  let w₁' : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) B' 3 1 :=
    TauCeti.W1p.translate hmaps (TauCeti.Wkp.lowerOrder 1 w)
  let D_mem := MeasureTheory.MemLp.comp_add_right_restrict_of_mapsTo
    (Lp.memLp (TauCeti.Wkp.iteratedGradient 1 w)) hmaps
  let D' := D_mem.toLp (fun p => TauCeti.Wkp.iteratedGradient 1 w (p + (-v)))
  have hgrad_eq : (TauCeti.Wkp.iteratedGradient 0 w₁' : _ → _) =ᵐ[volume.restrict (B' : Set _)]
      fun p => TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) (p + (-v)) := by
    rw [TauCeti.Wkp.iteratedGradient_zero w₁']
    refine (TauCeti.W1p.gradient_translate_ae hmaps (TauCeti.Wkp.lowerOrder 1 w)).trans ?_
    filter_upwards with p; rw [TauCeti.Wkp.iteratedGradient_zero]
  have hweak : TauCeti.HasWeakFDerivOn volume B' (TauCeti.Wkp.iteratedGradient 0 w₁') D' :=
    ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 w).comp_add_right hmaps |>.congr_ae
      hgrad_eq.symm).congr_ae_deriv D_mem.coeFn_toLp.symm
  let w' := TauCeti.Wkp.mk 0 w₁' D' hweak
  have hqmp :=
    (MeasureTheory.measurePreserving_add_right volume (-v)).quasiMeasurePreserving.restrict hmaps
  refine ⟨hR, hcd.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps_cb, ⟨w', ?_, ?_⟩, ?_, ?_⟩
  · rw [(TauCeti.Wkp.value_mk 0 w₁' D' hweak).trans (TauCeti.Wkp.value_one w₁')]
    refine (TauCeti.W1p.value_translate_ae hmaps _).trans ?_; rw [TauCeti.Wkp.value_lowerOrder_one]
    exact (hqmp.ae hw_val).mono fun p hp => by simpa [sub_eq_add_neg] using hp
  · have hD' : TauCeti.Wkp.iteratedGradient 1 w' =ᵐ[volume.restrict (B' : Set _)]
        fun p => TauCeti.Wkp.iteratedGradient 1 w (p - v) := by
      rw [TauCeti.Wkp.iteratedGradient_mk 0 w₁' D' hweak]
      filter_upwards [D_mem.coeFn_toLp] with p hp; simpa [sub_eq_add_neg] using hp
    filter_upwards [hD', hqmp.ae hw_eq] with p hpD hpeq
    have hf : fderiv ℝ (fun z => ψ (z - v)) p = fderiv ℝ ψ (p - v) := by
      simp only [sub_eq_add_neg]; rw [fderiv_comp_add_right]
    rw [hpD, hf, ← show (p - v) 0 = p 0 by simp [v]]; exact hpeq
  · intro p hp; refine hsphere (p - v) ?_; rw [Metric.mem_sphere] at hp ⊢
    simpa [P', dist_eq_norm, sub_add_eq_sub_sub_swap] using hp
  · intro p hp; refine hpos (p - v) ?_; rw [sub_eq_add_neg]; exact hmaps hp

/-- A `W^{2,3}_{loc}` horizontally `ell`-periodic principal eigenpair `(λ, φ, ψ)` on
`halfStrip2D r`. -/
def HasStripPeriodicEigenpair (D d c mu nu ell r lam : ℝ) (q : ℝ → ℝ)
    (φ : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < ell ∧ 0 < r ∧ ContDiff ℝ 1 φ ∧ MemWkpLocOn 3 2 univ φ ∧
  ContDiffOn ℝ 1 ψ (closure (halfStrip2D r)) ∧ MemWkpLocClosed 3 2 (closure (halfStrip2D r)) ψ ∧
  Function.Periodic φ ell ∧ (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[ell, 0]) = ψ p) ∧
  (∀ x : ℝ, 0 < φ x) ∧ (∀ p ∈ halfStrip2D r, 0 < ψ p) ∧ (∀ x : ℝ, ψ !₂[x, r] = 0) ∧
  WeakRoadEq D c mu nu lam φ ψ ∧ WeakFieldEq d c q lam (halfStrip2D r) ψ ∧
  (∀ x : ℝ, roadFieldCoupling d mu nu φ ψ x = 0)

theorem hasStripPeriodicEigenpair_iff {D d c mu nu ell r lam : ℝ} {q : ℝ → ℝ}
    {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    HasStripPeriodicEigenpair D d c mu nu ell r lam q φ ψ ↔
      0 < ell ∧ 0 < r ∧ ContDiff ℝ 1 φ ∧ MemWkpLocOn 3 2 univ φ ∧
      ContDiffOn ℝ 1 ψ (closure (halfStrip2D r)) ∧
      MemWkpLocClosed 3 2 (closure (halfStrip2D r)) ψ ∧ Function.Periodic φ ell ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[ell, 0]) = ψ p) ∧ (∀ x : ℝ, 0 < φ x) ∧
      (∀ p ∈ halfStrip2D r, 0 < ψ p) ∧ (∀ x : ℝ, ψ !₂[x, r] = 0) ∧
      WeakRoadEq D c mu nu lam φ ψ ∧ WeakFieldEq d c q lam (halfStrip2D r) ψ ∧
      (∀ x : ℝ, roadFieldCoupling d mu nu φ ψ x = 0) := by rw [HasStripPeriodicEigenpair]

/-- A normalized 1D periodic principal eigenpair `(λ, ψ)` solving
`d ψ'' + q(x) ψ + λ ψ = 0` with `ψ > 0`, `‖ψ‖_∞ = 1`, and period `ell`. -/
def HasPeriodicLineEigenpair (d ell lam : ℝ) (q : ℝ → ℝ) (ψ : ℝ → ℝ) : Prop :=
  0 < ell ∧ ContDiff ℝ 2 ψ ∧ Function.Periodic ψ ell ∧ (∀ x : ℝ, 0 < ψ x) ∧
  sSup (Set.range ψ) = 1 ∧ (∀ x : ℝ, d * deriv (deriv ψ) x + (q x + lam) * ψ x = 0)

@[simp, grind =] theorem hasPeriodicLineEigenpair_iff {d ell lam : ℝ} {q : ℝ → ℝ} {ψ : ℝ → ℝ} :
    HasPeriodicLineEigenpair d ell lam q ψ ↔
      0 < ell ∧ ContDiff ℝ 2 ψ ∧ Function.Periodic ψ ell ∧ (∀ x : ℝ, 0 < ψ x) ∧
      sSup (Set.range ψ) = 1 ∧ (∀ x : ℝ, d * deriv (deriv ψ) x + (q x + lam) * ψ x = 0) := by
  rw [HasPeriodicLineEigenpair]

theorem HasPeriodicLineEigenpair.to_isPeriodicEllipticEigenpair {d ell lam : ℝ} {q : ℝ → ℝ}
    {ψ : ℝ → ℝ} (h : HasPeriodicLineEigenpair d ell lam q ψ) :
    PeriodicElliptic.IsPeriodicEllipticEigenpair ell (fun _ => d) 0 q (-lam) ψ := by
  rcases (hasPeriodicLineEigenpair_iff.mp h) with ⟨hell, hcd, hper, hpos, _, heq⟩
  rw [PeriodicElliptic.isPeriodicEllipticEigenpair_iff]; refine ⟨hell, hcd, hper, hpos, fun x => ?_⟩
  rw [PeriodicElliptic.periodicEllipticOp_apply]; simp only [Pi.zero_apply, zero_mul, add_zero]
  linarith [heq x]

theorem HasPeriodicLineEigenpair.of_isPeriodicEllipticEigenpair {d ell lam : ℝ} {q : ℝ → ℝ}
    {ψ : ℝ → ℝ} (h : PeriodicElliptic.IsPeriodicEllipticEigenpair ell (fun _ => d) 0 q (-lam) ψ) :
    HasPeriodicLineEigenpair d ell lam q (fun x => (sSup (Set.range ψ))⁻¹ * ψ x) := by
  have hrange : Set.range ψ = ψ '' Set.Icc 0 ell := Subset.antisymm
    (by rintro _ ⟨x, rfl⟩; obtain ⟨y, hy, hyx⟩ := h.periodic.exists_mem_Ico₀ h.period_pos x
        exact ⟨y, Set.Ico_subset_Icc_self hy, hyx.symm⟩) (Set.image_subset_range _ _)
  have hcomp : IsCompact (Set.range ψ) := by rw [hrange]; exact isCompact_Icc.image h.continuous
  have hne : (Set.range ψ).Nonempty := ⟨ψ 0, Set.mem_range_self 0⟩
  obtain ⟨_, ⟨x₀, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  have hm : sSup (Set.range ψ) = ψ x₀ :=
    le_antisymm (csSup_le hne fun _ hy => hmax hy) (le_csSup hcomp.bddAbove (Set.mem_range_self x₀))
  have hsup_pos : 0 < sSup (Set.range ψ) := hm ▸ h.pos x₀
  let C := (sSup (Set.range ψ))⁻¹; have hC : 0 < C := inv_pos.mpr hsup_pos
  rw [hasPeriodicLineEigenpair_iff]
  refine ⟨h.period_pos, contDiff_const.mul h.contDiff, fun x => by simp [h.periodic x],
    fun x => mul_pos hC (h.pos x), ?_, fun x => ?_⟩
  · have hr_sc : Set.range (fun x => C * ψ x) = (fun t => C * t) '' Set.range ψ := by
      ext z; simp [Set.mem_image]
    have hsm : sSup ((fun t => C * t) '' Set.range ψ) = C * sSup (Set.range ψ) := le_antisymm
      (csSup_le (hne.image _) fun _ ⟨y, hy, hyr⟩ =>
        hyr ▸ mul_le_mul_of_nonneg_left (le_csSup hcomp.bddAbove hy) hC.le)
      (le_csSup (hcomp.image (continuous_const.mul continuous_id)).bddAbove
        ⟨ψ x₀, Set.mem_range_self x₀, by rw [← hm]⟩)
    rw [hr_sc, hsm]; simp [C, hsup_pos.ne']
  · rw [show deriv (deriv (fun y => C * ψ y)) x = C * deriv (deriv ψ) x by
      rw [show deriv (fun y => C * ψ y) = fun y => C * deriv ψ y from
        funext fun _ => deriv_const_mul_field C]; exact deriv_const_mul_field C]
    have hx := h.eigen_eq x; rw [PeriodicElliptic.periodicEllipticOp_apply] at hx
    simp only [Pi.zero_apply, zero_mul, add_zero] at hx; nlinarith [hx]

theorem hasPeriodicLineEigenpair_const {d ell : ℝ} (hell : 0 < ell) :
    HasPeriodicLineEigenpair d ell 0 (fun _ => 0) (fun _ => 1) := by
  rw [hasPeriodicLineEigenpair_iff]
  refine ⟨hell, contDiff_const, fun _ => rfl, fun _ => zero_lt_one, ?_, fun _ => by simp⟩
  simp [show Set.range (fun _ : ℝ => (1 : ℝ)) = {1} from by ext z; simp]

/-- A normalized `(ell, ell')`-periodic principal eigenpair `(λ, ψ)` on `ℝ²`. -/
def HasPeriodicPlaneEigenpair (d c ell ell' lam : ℝ) (q : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  0 < ell ∧ 0 < ell' ∧ ContDiff ℝ 1 ψ ∧ MemWkpLocOn 3 2 univ ψ ∧
  (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[ell, 0]) = ψ p) ∧
  (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[0, ell']) = ψ p) ∧
  (∀ p : EuclideanSpace ℝ (Fin 2), 0 < ψ p) ∧ sSup (Set.range ψ) = 1 ∧
  WeakFieldEq d c q lam univ ψ

theorem hasPeriodicPlaneEigenpair_iff {d c ell ell' lam : ℝ} {q : ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} : HasPeriodicPlaneEigenpair d c ell ell' lam q ψ ↔
      0 < ell ∧ 0 < ell' ∧ ContDiff ℝ 1 ψ ∧ MemWkpLocOn 3 2 univ ψ ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[ell, 0]) = ψ p) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), ψ (p + !₂[0, ell']) = ψ p) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), 0 < ψ p) ∧ sSup (Set.range ψ) = 1 ∧
      WeakFieldEq d c q lam univ ψ := by rw [HasPeriodicPlaneEigenpair]

theorem HasPeriodicPlaneEigenpair.of_hasPeriodicLineEigenpair {d ell ell' lam : ℝ} {q : ℝ → ℝ}
    {ψ : ℝ → ℝ} (hell' : 0 < ell') (h : HasPeriodicLineEigenpair d ell lam q ψ) :
    HasPeriodicPlaneEigenpair d 0 ell ell' lam q (fun p => ψ (p 0)) := by
  rcases (hasPeriodicLineEigenpair_iff.mp h) with ⟨hell, hcd, hper, hpos, hsup, heq⟩
  have hcd2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) => ψ (p 0)) :=
    hcd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hr : Set.range (fun p : EuclideanSpace ℝ (Fin 2) => ψ (p 0)) = Set.range ψ := by
    ext z; exact ⟨fun ⟨p, hp⟩ => ⟨p 0, hp⟩, fun ⟨x, hx⟩ => ⟨!₂[x, 0], by simpa using hx⟩⟩
  rw [hasPeriodicPlaneEigenpair_iff]
  refine ⟨hell, hell', hcd2.of_le (by norm_num), memWkpLocOn_of_contDiff univ hcd2,
    fun p => by simp [hper (p 0)], fun _ => by simp, fun p => hpos (p 0), by rw [hr, hsup], ?_⟩
  rw [weakFieldEq_iff]; intro V w _ hw
  filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hcd2.contDiffOn hw] with p hp
  rw [show LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (TauCeti.Wkp.iteratedGradient 1 w p) =
      Δ (fun z : EuclideanSpace ℝ (Fin 2) => ψ (z 0)) p by
    rw [hp, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one],
    laplacian_comp_proj_zero ψ hcd.contDiffAt, zero_mul, add_zero]; exact heq (p 0)

theorem hasPeriodicPlaneEigenpair_const {d c ell ell' : ℝ} (hell : 0 < ell) (hell' : 0 < ell') :
    HasPeriodicPlaneEigenpair d c ell ell' 0 (fun _ => 0) (fun _ => 1) := by
  rw [hasPeriodicPlaneEigenpair_iff]
  have hcd : ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ)) := contDiff_const
  refine ⟨hell, hell', hcd.of_le (by norm_num), memWkpLocOn_of_contDiff univ hcd,
    fun _ => rfl, fun _ => rfl, fun _ => zero_lt_one, ?_, ?_⟩
  · simp [show Set.range (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ)) = {1} from by ext z; simp]
  · rw [weakFieldEq_iff]; intro V w _ hw
    filter_upwards
      [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hcd.contDiffOn hw] with p hp
    have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (TauCeti.Wkp.iteratedGradient 1 w p) = 0 := by
      rw [hp, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
        InnerProductSpace.laplacian_const]; simp
    simp [htr]

/-! ### Heterogeneous Road-Field Nonlinearities -/

/-- General regularity, equilibrium, and saturation assumptions for `f : ℝ → ℝ → ℝ`. -/
def HasRoadFieldLineNonlinearity (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ v ∈ Ici (0 : ℝ), ContDiff ℝ 1 (fun x => f x v)) ∧ (∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Ici 0)) ∧
  (∀ R : ℝ, 0 < R → ∃ L : ℝ≥0, ∀ x : ℝ, LipschitzOnWith L (f x) (Icc 0 R)) ∧
  (∀ x : ℝ, f x 0 = 0) ∧ (∃ M > 0, ∀ x : ℝ, ∀ v > M, f x v < 0)

@[simp, grind =] theorem hasRoadFieldLineNonlinearity_iff {f : ℝ → ℝ → ℝ} :
    HasRoadFieldLineNonlinearity f ↔ (∀ v ∈ Ici (0 : ℝ), ContDiff ℝ 1 (fun x => f x v)) ∧
      (∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Ici 0)) ∧
      (∀ R : ℝ, 0 < R → ∃ L : ℝ≥0, ∀ x : ℝ, LipschitzOnWith L (f x) (Icc 0 R)) ∧
      (∀ x : ℝ, f x 0 = 0) ∧ (∃ M > 0, ∀ x : ℝ, ∀ v > M, f x v < 0) := by
  rw [HasRoadFieldLineNonlinearity]

theorem HasRoadFieldLineNonlinearity.differentiableWithinAt_zero {f : ℝ → ℝ → ℝ}
    (hf : HasRoadFieldLineNonlinearity f) (x : ℝ) : DifferentiableWithinAt ℝ (f x) (Ici 0) 0 :=
  ((hf.2.1 x).differentiableOn one_ne_zero) 0 (mem_Ici.mpr le_rfl)

theorem HasRoadFieldLineNonlinearity.continuousOn {f : ℝ → ℝ → ℝ}
    (hf : HasRoadFieldLineNonlinearity f) (x : ℝ) : ContinuousOn (f x) (Ici 0) :=
  (hf.2.1 x).continuousOn

/-- Periodic heterogeneous KPP assumptions for `f` of period `ell` and saturation `M`. -/
def IsRoadFieldKPPNonlinearity (ell M : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  HasRoadFieldLineNonlinearity f ∧ 0 < ell ∧ 0 < M ∧ (∀ x : ℝ, ∀ v > M, f x v < 0) ∧
  (∀ x : ℝ, ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → f x s₂ / s₂ < f x s₁ / s₁) ∧
  (∀ x : ℝ, ∀ s ∈ Ici (0 : ℝ), f (x + ell) s = f x s)

@[simp, grind =] theorem isRoadFieldKPPNonlinearity_iff {ell M : ℝ} {f : ℝ → ℝ → ℝ} :
    IsRoadFieldKPPNonlinearity ell M f ↔ HasRoadFieldLineNonlinearity f ∧ 0 < ell ∧ 0 < M ∧
      (∀ x : ℝ, ∀ v > M, f x v < 0) ∧
      (∀ x : ℝ, ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → f x s₂ / s₂ < f x s₁ / s₁) ∧
      (∀ x : ℝ, ∀ s ∈ Ici (0 : ℝ), f (x + ell) s = f x s) := by
  rw [IsRoadFieldKPPNonlinearity]

theorem IsRoadFieldKPPNonlinearity.antitoneOn_div {ell M : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsRoadFieldKPPNonlinearity ell M f) (x : ℝ) :
    AntitoneOn (fun s => f x s / s) (Ioc 0 1) := fun s₁ hs₁ s₂ _ h12 =>
  h12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun hlt => (hf.2.2.2.2.1 x s₁ s₂ hs₁.1 hlt).le

theorem IsRoadFieldKPPNonlinearity.isFisherKPP_slice {ell M : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsRoadFieldKPPNonlinearity ell M f) (x : ℝ) (h1 : f x 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 1, 0 < f x s) : TauCeti.PDE.IsFisherKPP (f x) := by
  rw [TauCeti.PDE.isFisherKPP_iff]
  exact ⟨(hf.1.2.1 x).mono Icc_subset_Ici_self, hf.1.2.2.2.1 x, h1, hpos, hf.antitoneOn_div x⟩

theorem isRoadFieldKPPNonlinearity_logistic :
    IsRoadFieldKPPNonlinearity 1 1 (fun x v => (2 + Real.cos (2 * π * x)) * v * (1 - v)) := by
  rw [isRoadFieldKPPNonlinearity_iff, hasRoadFieldLineNonlinearity_iff]
  have hcos : ∀ x : ℝ, 1 ≤ 2 + Real.cos (2 * π * x) ∧ 2 + Real.cos (2 * π * x) ≤ 3 := fun x =>
    ⟨by linarith [Real.neg_one_le_cos (2 * π * x)], by linarith [Real.cos_le_one (2 * π * x)]⟩
  have hneg : ∀ x v : ℝ, 1 < v → (2 + Real.cos (2 * π * x)) * v * (1 - v) < 0 := fun x v hv =>
    mul_neg_of_pos_of_neg (mul_pos (by linarith [(hcos x).1]) (by linarith)) (by linarith)
  refine ⟨⟨fun _ _ => ((contDiff_const.add (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id))).mul contDiff_const).mul contDiff_const,
    fun _ => ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).contDiffOn,
    ?_, fun _ => by ring, ⟨1, zero_lt_one, hneg⟩⟩, zero_lt_one, zero_lt_one, hneg, ?_, ?_⟩
  · intro R hR; refine ⟨⟨3 * (1 + 2 * R), by positivity⟩, fun x =>
      lipschitzOnWith_iff_norm_sub_le.mpr fun v₁ hv₁ v₂ hv₂ => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show
      (2 + Real.cos (2 * π * x)) * v₁ * (1 - v₁) - (2 + Real.cos (2 * π * x)) * v₂ * (1 - v₂) =
        (2 + Real.cos (2 * π * x)) * (1 - (v₁ + v₂)) * (v₁ - v₂) by ring, abs_mul, abs_mul]
    have hc : |2 + Real.cos (2 * π * x)| ≤ 3 := by
      rw [abs_of_nonneg (by linarith [(hcos x).1])]; exact (hcos x).2
    have hl : |1 - (v₁ + v₂)| ≤ 1 + 2 * R := by
      rw [abs_le]; constructor <;> linarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
    change _ ≤ 3 * (1 + 2 * R) * |v₁ - v₂|; gcongr
  · intro x s₁ s₂ hs₁ h12; have hc : 0 < 2 + Real.cos (2 * π * x) := by linarith [(hcos x).1]
    have hs₂ : 0 < s₂ := hs₁.trans h12
    rw [show (2 + Real.cos (2 * π * x)) * s₁ * (1 - s₁) / s₁ = (2 + Real.cos (2 * π * x)) * (1 - s₁)
      by field_simp [hs₁.ne'], show (2 + Real.cos (2 * π * x)) * s₂ * (1 - s₂) / s₂ =
      (2 + Real.cos (2 * π * x)) * (1 - s₂) by field_simp [hs₂.ne']]; nlinarith
  · intro x s _; rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, Real.cos_add_two_pi]

/-- Negative witness: the identically zero nonlinearity violates high-density saturation. -/
theorem not_hasRoadFieldLineNonlinearity_zero :
    ¬ HasRoadFieldLineNonlinearity (fun _ _ => 0) := by
  rw [hasRoadFieldLineNonlinearity_iff]
  rintro ⟨_, _, _, _, M, _, hneg⟩
  exact (hneg 0 (max M 0 + 1) (by linarith [le_max_left M 0])).false

/-- Negative witness: the identically zero nonlinearity is not a road-field KPP nonlinearity. -/
theorem not_isRoadFieldKPPNonlinearity_zero (ell M : ℝ) :
    ¬ IsRoadFieldKPPNonlinearity ell M (fun _ _ => 0) :=
  fun h => not_hasRoadFieldLineNonlinearity_zero h.1

end PDE
