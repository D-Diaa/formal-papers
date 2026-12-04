/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Homogenization.DifferenceOperators
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Stationary Hilbert-Space Corrector Theory for Elliptic Difference Operators

Stationary potential-field Hilbert spaces, bounded shift-difference operators, coercivity of the
stationary Dirichlet energy on the closed potential subspace, Lax--Milgram existence and uniqueness
of stationary correctors, symmetry and uniform ellipticity of the homogenized matrix, exact
divergence-free stationary fluxes, and bounded measurable approximate correctors on a probability
space equipped with a measure-preserving $\mathbb{Z}^d$-action.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.EllipticHomogenization.StationaryField`: stencil-indexed product Hilbert space
  $\ell^2(\Lambda; L^2(\Omega, \mu))$.
* `PaperLib.EllipticHomogenization.stationaryShiftDiff`: bounded shift-difference operator
  $D_k u = u \circ T_k - u$ on $L^2(\Omega, \mu)$.
* `PaperLib.EllipticHomogenization.stationaryDiffOp`: bounded stationary gradient operator
  $D : L^2(\Omega, \mu) \to H_\Lambda$.
* `PaperLib.EllipticHomogenization.potentialSubspace`: closed potential subspace
  $V_{\mathrm{pot}} = \overline{\mathrm{range}(D)} \subseteq H_\Lambda$.
* `PaperLib.EllipticHomogenization.stationaryEnergyForm`: continuous bilinear stationary Dirichlet
  energy form on $H_\Lambda$.
* `PaperLib.EllipticHomogenization.stationaryConstField`: constant stationary field
  $(c_\xi)_i = \sum_r i_r \xi_r$.

## Main results

* `PaperLib.EllipticHomogenization.inner_stationaryShiftDiff_left`,
  `PaperLib.EllipticHomogenization.integral_stationaryShiftDiff`.
* `PaperLib.EllipticHomogenization.isClosed_potentialSubspace`,
  `PaperLib.EllipticHomogenization.stationaryDiffOp_mem_potentialSubspace`,
  `PaperLib.EllipticHomogenization.integral_eq_zero_of_mem_potentialSubspace`,
  `PaperLib.EllipticHomogenization.exists_bounded_measurable_approx_potentialSubspace`.
* `PaperLib.EllipticHomogenization.stationaryEnergyForm_symm`,
  `PaperLib.EllipticHomogenization.stationaryEnergyForm_coercive_on_potentialSubspace`.
* `PaperLib.EllipticHomogenization.existsUnique_stationaryCorrector`,
  `PaperLib.EllipticHomogenization.exists_stationary_corrector_homogenized_matrix`.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
-/

public section
open EllipticHomogenization
namespace PaperLib.EllipticHomogenization
noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

section PrivateHelpers

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coeFn_sum_lp {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → Lp ℝ p μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ p μ] with ω hω; simpa using hω
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma sum_mul_piSingle_one {d : ℕ} (z : Fin d → ℤ) (s : Fin d) :
    ∑ r : Fin d, (z r : ℝ) * (Pi.single s (1 : ℝ) : Fin d → ℝ) r = (z s : ℝ) := by
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs; simp [Pi.single_eq_of_ne hrs]
  · intro hs; exact absurd (Finset.mem_univ s) hs

end PrivateHelpers

section StationaryDifference

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Product Hilbert space $H_\Lambda = \ell^2(\Lambda; L^2(\Omega, \mu))$ of stationary
stencil-indexed $L^2$ fields. -/
abbrev StationaryField (Λ : Finset (Fin d → ℤ)) (μ : Measure Ω) : Type _ :=
  PiLp 2 (fun _ : Λ ↦ Lp ℝ 2 μ)

/-- Bounded stationary shift-difference operator $D_k u = u \circ T_k - u$ on $L^2(\Omega, \mu)$. -/
def stationaryShiftDiff (T : (Fin d → ℤ) → Ω → Ω) {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (k : Fin d → ℤ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (T k) (hmp k)).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)

@[simp] theorem stationaryShiftDiff_apply (T : (Fin d → ℤ) → Ω → Ω) {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (k : Fin d → ℤ) (u : Lp ℝ 2 μ) :
    stationaryShiftDiff T hmp k u = Lp.compMeasurePreserving (T k) (hmp k) u - u := by
  exact congr_arg (· - u) (Lp.compMeasurePreservingₗᵢ_apply ℝ (hmp k) u)

/-- Almost-everywhere pointwise formula for `stationaryShiftDiff`. -/
theorem coeFn_stationaryShiftDiff {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (k : Fin d → ℤ) (u : Lp ℝ 2 μ) :
    (stationaryShiftDiff T hmp k u : Ω → ℝ) =ᵐ[μ] fun ω ↦ u (T k ω) - u ω := by
  rw [stationaryShiftDiff_apply]
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (T k) (hmp k) u) u,
    Lp.coeFn_compMeasurePreserving u (hmp k)] with ω hsub hcomp
  rw [hsub, Pi.sub_apply, hcomp, Function.comp_apply]

/-- Adjoint identity $\langle D_k u, v \rangle = \langle u, D_{-k} v \rangle$ in $L^2(\Omega, \mu)$
for a measure-preserving $\mathbb{Z}^d$-action. -/
theorem inner_stationaryShiftDiff_left {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (k : Fin d → ℤ) (u v : Lp ℝ 2 μ) :
    ⟪stationaryShiftDiff T hmp k u, v⟫_ℝ = ⟪u, stationaryShiftDiff T hmp (-k) v⟫_ℝ := by
  have hfg : T k ∘ T (-k) =ᵐ[μ] id := Filter.Eventually.of_forall fun ω ↦ by
    simp only [Function.comp_apply, id_eq, ← hTadd, add_neg_cancel, hT0]
  let U := Lp.compMeasurePreservingₗᵢEquiv ℝ (E := ℝ) (p := 2) (hmp k) (hmp (-k)) hfg
  have hcomp : ⟪Lp.compMeasurePreserving (T k) (hmp k) u, v⟫_ℝ =
      ⟪u, Lp.compMeasurePreserving (T (-k)) (hmp (-k)) v⟫_ℝ := by
    calc ⟪Lp.compMeasurePreserving (T k) (hmp k) u, v⟫_ℝ
        = ⟪U u, U (U.symm v)⟫_ℝ := by
          rw [Lp.compMeasurePreservingₗᵢEquiv_apply, U.apply_symm_apply]
      _ = ⟪u, U.symm v⟫_ℝ := U.inner_map_map u (U.symm v)
      _ = ⟪u, Lp.compMeasurePreserving (T (-k)) (hmp (-k)) v⟫_ℝ := by
          rw [Lp.compMeasurePreservingₗᵢEquiv_symm_apply]
  simp only [stationaryShiftDiff_apply, inner_sub_left, inner_sub_right, hcomp]

private lemma compMeasurePreserving_const {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hmp : ∀ k, MeasurePreserving (T k) μ μ) (k : Fin d → ℤ) (c : ℝ) :
    Lp.compMeasurePreserving (T k) (hmp k)
        ((memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) c).toLp fun _ ↦ c) =
      (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) c).toLp fun _ ↦ c := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      ((memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) c).toLp fun _ ↦ c) (hmp k),
    (hmp k).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) c)),
    MemLp.coeFn_toLp (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) c)] with ω h1 h2 h3
  rw [h1, h2, h3]; rfl

/-- Every stationary shift-difference has zero expectation on a finite measure space. -/
theorem integral_stationaryShiftDiff {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (k : Fin d → ℤ) (u : Lp ℝ 2 μ) :
    ∫ ω, stationaryShiftDiff T hmp k u ω ∂μ = 0 := by
  let oneLp : Lp ℝ 2 μ := (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) (1 : ℝ)).toLp fun _ ↦ 1
  have hinner : ∫ ω, stationaryShiftDiff T hmp k u ω ∂μ =
      ⟪stationaryShiftDiff T hmp k u, oneLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) (1 : ℝ))] with ω h1
    change stationaryShiftDiff T hmp k u ω = ⟪stationaryShiftDiff T hmp k u ω, oneLp ω⟫_ℝ
    rw [h1, RCLike.inner_apply, conj_trivial, one_mul]
  rw [hinner, inner_stationaryShiftDiff_left hT0 hTadd hmp, stationaryShiftDiff_apply,
    compMeasurePreserving_const hmp (-k) 1, sub_self, inner_zero_right]

/-- Bounded stationary gradient operator $D : L^2(\Omega, \mu) \to_L H_\Lambda$ sending
$u \mapsto (D_i u)_{i \in \Lambda}$. -/
def stationaryDiffOp (Λ : Finset (Fin d → ℤ)) (T : (Fin d → ℤ) → Ω → Ω) {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) : Lp ℝ 2 μ →L[ℝ] StationaryField Λ μ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Λ ↦ Lp ℝ 2 μ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Λ ↦ stationaryShiftDiff T hmp i.1)

@[simp] theorem stationaryDiffOp_apply (Λ : Finset (Fin d → ℤ)) (T : (Fin d → ℤ) → Ω → Ω)
    {μ : Measure Ω} (hmp : ∀ k, MeasurePreserving (T k) μ μ) (u : Lp ℝ 2 μ) (i : Λ) :
    stationaryDiffOp Λ T hmp u i = stationaryShiftDiff T hmp i.1 u := by rfl

/-- Almost-everywhere pointwise formula for each component of `stationaryDiffOp`. -/
theorem coeFn_stationaryDiffOp {Λ : Finset (Fin d → ℤ)} {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (u : Lp ℝ 2 μ) (i : Λ) :
    (stationaryDiffOp Λ T hmp u i : Ω → ℝ) =ᵐ[μ] fun ω ↦ u (T i.1 ω) - u ω :=
  coeFn_stationaryShiftDiff hmp i.1 u

/-- Closed subspace $V_{\mathrm{pot}} = \overline{\mathrm{range}(D)} \subseteq H_\Lambda$ of
stationary potential fields. -/
def potentialSubspace (Λ : Finset (Fin d → ℤ)) (T : (Fin d → ℤ) → Ω → Ω) {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) : Submodule ℝ (StationaryField Λ μ) :=
  (LinearMap.range (stationaryDiffOp Λ T hmp).toLinearMap).topologicalClosure

/-- `potentialSubspace` is closed in `StationaryField Λ μ`. -/
theorem isClosed_potentialSubspace (Λ : Finset (Fin d → ℤ)) (T : (Fin d → ℤ) → Ω → Ω)
    {μ : Measure Ω} (hmp : ∀ k, MeasurePreserving (T k) μ μ) :
    IsClosed (potentialSubspace Λ T hmp : Set (StationaryField Λ μ)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every stationary gradient `stationaryDiffOp Λ T hmp u` belongs to `potentialSubspace`. -/
theorem stationaryDiffOp_mem_potentialSubspace {Λ : Finset (Fin d → ℤ)} {T : (Fin d → ℤ) → Ω → Ω}
    {μ : Measure Ω} (hmp : ∀ k, MeasurePreserving (T k) μ μ) (u : Lp ℝ 2 μ) :
    stationaryDiffOp Λ T hmp u ∈ potentialSubspace Λ T hmp :=
  Submodule.le_topologicalClosure _ ⟨u, rfl⟩

/-- Every component of a potential field in `potentialSubspace` has zero expectation. -/
theorem integral_eq_zero_of_mem_potentialSubspace {Λ : Finset (Fin d → ℤ)}
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) {v : StationaryField Λ μ}
    (hv : v ∈ potentialSubspace Λ T hmp) (i : Λ) :
    ∫ ω, v i ω ∂μ = 0 := by
  let oneLp : Lp ℝ 2 μ := (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) (1 : ℝ)).toLp fun _ ↦ 1
  have hrepr : ∀ w : StationaryField Λ μ, ∫ ω, w i ω ∂μ = ⟪oneLp, w i⟫_ℝ := fun w ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) (1 : ℝ))] with ω h1
    change w i ω = ⟪oneLp ω, w i ω⟫_ℝ; rw [h1, RCLike.inner_apply, conj_trivial, mul_one]
  have hclosed : IsClosed {w : StationaryField Λ μ | ⟪oneLp, w i⟫_ℝ = 0} :=
    isClosed_eq ((innerSL ℝ oneLp).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : Λ ↦ Lp ℝ 2 μ) i)) continuous_const
  have hsub : (LinearMap.range (stationaryDiffOp Λ T hmp).toLinearMap :
      Set (StationaryField Λ μ)) ⊆ {w | ⟪oneLp, w i⟫_ℝ = 0} := by
    rintro _ ⟨u, rfl⟩
    change ⟪oneLp, stationaryDiffOp Λ T hmp u i⟫_ℝ = 0
    rw [← hrepr, stationaryDiffOp_apply]; exact integral_stationaryShiftDiff hT0 hTadd hmp i.1 u
  rw [hrepr]; exact closure_minimal hsub hclosed hv

/-- Gradients of bounded measurable functions are dense in `potentialSubspace`. -/
theorem exists_bounded_measurable_approx_potentialSubspace {Λ : Finset (Fin d → ℤ)}
    {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) {v : StationaryField Λ μ}
    (hv : v ∈ potentialSubspace Λ T hmp) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Ω → ℝ) (M : ℝ) (hΦ : MemLp Φ 2 μ),
      Measurable Φ ∧ (∀ ω, |Φ ω| ≤ M) ∧
        ‖stationaryDiffOp Λ T hmp (hΦ.toLp Φ) - v‖ < ε := by
  obtain ⟨_, ⟨u, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv (ε / 2) (half_pos hε)
  have hdu : ‖stationaryDiffOp Λ T hmp u - v‖ < ε / 2 := by
    rw [dist_comm, dist_eq_norm] at hdist; exact hdist
  let u₀ : Ω → ℝ := (Lp.aestronglyMeasurable u).mk u
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hu₀_ae : (u : Ω → ℝ) =ᵐ[μ] u₀ := (Lp.aestronglyMeasurable u).ae_eq_mk
  have hu₀_memLp : MemLp u₀ 2 μ := (Lp.memLp u).ae_eq hu₀_ae
  let trunc (n : ℕ) (ω : Ω) : ℝ := max (-(n : ℝ)) (min (n : ℝ) (u₀ ω))
  have htrunc_meas : ∀ n, Measurable (trunc n) := fun n ↦
    measurable_const.max (measurable_const.min hu₀_meas)
  have htrunc_bdd : ∀ n ω, |trunc n ω| ≤ (n : ℝ) := fun n ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htrunc_memLp : ∀ n, MemLp (trunc n) 2 μ := fun n ↦
    MemLp.of_bound (htrunc_meas n).aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using htrunc_bdd n ω)
  have hdiff_le : ∀ n ω, (trunc n ω - u₀ ω) ^ 2 ≤ (u₀ ω) ^ 2 := fun n ω ↦ by
    dsimp only [trunc]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    by_cases h1 : u₀ ω ≤ (n : ℝ)
    · rw [min_eq_right h1]
      by_cases h2 : -(n : ℝ) ≤ u₀ ω
      · rw [max_eq_right h2, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left (le_of_not_ge h2)]; have := lt_of_not_ge h2; nlinarith
    · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by linarith)]
      have := lt_of_not_ge h1; nlinarith
  have htrunc_pt : ∀ ω, Tendsto (fun n : ℕ ↦ (trunc n ω - u₀ ω) ^ 2) atTop (𝓝 0) := fun ω ↦
    tendsto_atTop_of_eventually_const (i₀ := ⌈|u₀ ω|⌉₊) fun n hn ↦ by
      have hle := abs_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
      simp [trunc, min_eq_right hle.2, max_eq_right hle.1]
  have hint_zero : Tendsto (fun n : ℕ ↦ ∫ ω, (trunc n ω - u₀ ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ (u₀ ω) ^ 2)
      (fun n ↦ (((htrunc_meas n).sub hu₀_meas).pow_const 2).aestronglyMeasurable)
      (by simpa [Real.norm_eq_abs, sq_abs] using hu₀_memLp.integrable_sq)
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_le n ω)
      (Filter.Eventually.of_forall htrunc_pt)
  have hlp_tendsto : Tendsto (fun n : ℕ ↦ (htrunc_memLp n).toLp (trunc n)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n, ‖(htrunc_memLp n).toLp (trunc n) - u‖ ^ 2 =
        ∫ ω, (trunc n ω - u₀ ω) ^ 2 ∂μ := fun n ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((htrunc_memLp n).toLp (trunc n)) u,
        (htrunc_memLp n).coeFn_toLp, hu₀_ae] with ω hsub htr hu_eq
      rw [hsub, Pi.sub_apply, htr, hu_eq, Real.norm_eq_abs, sq_abs]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hint_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by simp [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp
    (((stationaryDiffOp Λ T hmp).continuous.tendsto u).comp hlp_tendsto) (ε / 2) (half_pos hε)
  refine ⟨trunc n, (n : ℝ), htrunc_memLp n, htrunc_meas n, htrunc_bdd n, ?_⟩
  have h1 : ‖stationaryDiffOp Λ T hmp ((htrunc_memLp n).toLp (trunc n)) -
      stationaryDiffOp Λ T hmp u‖ < ε / 2 := by simpa [dist_eq_norm] using hn n le_rfl
  calc ‖stationaryDiffOp Λ T hmp ((htrunc_memLp n).toLp (trunc n)) - v‖
      = ‖(stationaryDiffOp Λ T hmp ((htrunc_memLp n).toLp (trunc n)) -
          stationaryDiffOp Λ T hmp u) + (stationaryDiffOp Λ T hmp u - v)‖ := by abel_nf
    _ ≤ ‖stationaryDiffOp Λ T hmp ((htrunc_memLp n).toLp (trunc n)) -
          stationaryDiffOp Λ T hmp u‖ + ‖stationaryDiffOp Λ T hmp u - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hdu
    _ = ε := add_halves ε

end StationaryDifference

section EnergyAndCorrector

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_matrix_entry_mul {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (v w : StationaryField Λ μ) (i j : Λ) :
    Integrable (fun ω ↦ A_st ω i j * v j ω * w i ω) μ := by
  have hmul : Integrable (fun ω ↦ A_st ω i j * (v j ω * w i ω)) μ :=
    ((Lp.memLp (v j)).integrable_mul (Lp.memLp (w i))).bdd_mul
      (hA_meas i j).aestronglyMeasurable
      (hA_bound.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω i j)
  exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ by ring)

private lemma abs_integral_matrix_entry_mul_le {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (v w : StationaryField Λ μ) (i j : Λ) :
    |∫ ω, A_st ω i j * v j ω * w i ω ∂μ| ≤ c₁ * ‖v‖ * ‖w‖ := by
  have h1 : |∫ ω, A_st ω i j * v j ω * w i ω ∂μ| ≤
      ∫ ω, |A_st ω i j * v j ω * w i ω| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun ω ↦ A_st ω i j * v j ω * w i ω)
  have hvw_abs : Integrable (fun ω ↦ |v j ω| * |w i ω|) μ := by
    simpa [abs_mul] using ((Lp.memLp (v j)).integrable_mul (Lp.memLp (w i))).abs
  have h2 : ∫ ω, |A_st ω i j * v j ω * w i ω| ∂μ ≤
      ∫ ω, c₁ * (|v j ω| * |w i ω|) ∂μ := by
    refine integral_mono_ae (integrable_matrix_entry_mul hA_meas hA_bound v w i j).abs
      (hvw_abs.const_mul c₁) ?_
    filter_upwards [hA_bound] with ω hω
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hω i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs : ∫ ω, |v j ω| * |w i ω| ∂μ ≤ ‖v j‖ * ‖w i‖ := by
    have hv_abs : MemLp (fun ω ↦ |v j ω|) 2 μ := (Lp.memLp (v j)).norm
    have hw_abs : MemLp (fun ω ↦ |w i ω|) 2 μ := (Lp.memLp (w i)).norm
    have hinner : ∫ ω, |v j ω| * |w i ω| ∂μ =
        ⟪hv_abs.toLp (fun ω ↦ |v j ω|), hw_abs.toLp (fun ω ↦ |w i ω|)⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hv_abs.coeFn_toLp, hw_abs.coeFn_toLp] with ω hv hw
      simp [hv, hw, mul_comm]
    have hnorm : ∀ (f : Lp ℝ 2 μ), ‖(Lp.memLp f).norm.toLp (fun ω ↦ |f ω|)‖ = ‖f‖ := fun f ↦ by
      have hf_abs : MemLp (fun ω ↦ |f ω|) 2 μ := (Lp.memLp f).norm
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq,
        ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae <| hf_abs.coeFn_toLp.mono fun ω hω ↦ by
        dsimp only at hω ⊢; rw [hω]; simp [Real.norm_eq_abs]
    calc ∫ ω, |v j ω| * |w i ω| ∂μ
        ≤ |⟪hv_abs.toLp (fun ω ↦ |v j ω|), hw_abs.toLp (fun ω ↦ |w i ω|)⟫_ℝ| :=
          hinner ▸ le_abs_self _
      _ ≤ ‖hv_abs.toLp (fun ω ↦ |v j ω|)‖ * ‖hw_abs.toLp (fun ω ↦ |w i ω|)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖v j‖ * ‖w i‖ := by rw [hnorm (v j), hnorm (w i)]
  refine h1.trans (h2.trans ?_)
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (PiLp.norm_apply_le v j)
    (PiLp.norm_apply_le w i) (norm_nonneg _) (norm_nonneg _))) hc₁

/-- Continuous bilinear stationary energy form
$a(v, w) = \int_\Omega \sum_{i, j \in \Lambda} A_{\mathrm{st}}(\omega)_{ij} v_j(\omega)
w_i(\omega)\,d\mu(\omega)$ on `StationaryField Λ μ`. -/
def stationaryEnergyForm {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁) :
    StationaryField Λ μ →L[ℝ] StationaryField Λ μ →L[ℝ] ℝ := by
  let B : StationaryField Λ μ →ₗ[ℝ] StationaryField Λ μ →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        { toFun := fun w ↦ ∫ ω, ∑ i : Λ, ∑ j : Λ, A_st ω i j * v j ω * w i ω ∂μ
          map_add' := fun w₁ w₂ ↦ by
            rw [← integral_add
              (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
                integrable_matrix_entry_mul hA_meas hA_bound v w₁ i j)
              (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
                integrable_matrix_entry_mul hA_meas hA_bound v w₂ i j)]
            refine integral_congr_ae ?_
            have hae : ∀ᵐ ω ∂μ, ∀ i : Λ, (w₁ + w₂) i ω = w₁ i ω + w₂ i ω :=
              ae_all_iff.mpr fun i ↦ Lp.coeFn_add (w₁ i) (w₂ i)
            filter_upwards [hae] with ω hω; simp only [hω, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            have hae : ∀ᵐ ω ∂μ, ∀ i : Λ, (r • w) i ω = r * w i ω :=
              ae_all_iff.mpr fun i ↦ Lp.coeFn_smul r (w i)
            filter_upwards [hae] with ω hω
            simp only [hω, Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring }
      map_add' := fun v₁ v₂ ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add
          (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
            integrable_matrix_entry_mul hA_meas hA_bound v₁ w i j)
          (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
            integrable_matrix_entry_mul hA_meas hA_bound v₂ w i j)]
        refine integral_congr_ae ?_
        have hae : ∀ᵐ ω ∂μ, ∀ j : Λ, (v₁ + v₂) j ω = v₁ j ω + v₂ j ω :=
          ae_all_iff.mpr fun j ↦ Lp.coeFn_add (v₁ j) (v₂ j)
        filter_upwards [hae] with ω hω; simp only [hω, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hae : ∀ᵐ ω ∂μ, ∀ j : Λ, (r • v) j ω = r * v j ω :=
          ae_all_iff.mpr fun j ↦ Lp.coeFn_smul r (v j)
        filter_upwards [hae] with ω hω
        simp only [hω, Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring }
  refine LinearMap.mkContinuous₂ B (c₁ * (Λ.card : ℝ) ^ 2) fun v w ↦ ?_
  change |∫ ω, ∑ i : Λ, ∑ j : Λ, A_st ω i j * v j ω * w i ω ∂μ| ≤
    c₁ * (Λ.card : ℝ) ^ 2 * ‖v‖ * ‖w‖
  rw [integral_finsetSum _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
      integrable_matrix_entry_mul hA_meas hA_bound v w i j]
  calc |∑ i : Λ, ∫ ω, ∑ j : Λ, A_st ω i j * v j ω * w i ω ∂μ|
      ≤ ∑ i : Λ, |∫ ω, ∑ j : Λ, A_st ω i j * v j ω * w i ω ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Λ, ∑ j : Λ, |∫ ω, A_st ω i j * v j ω * w i ω ∂μ| := Finset.sum_le_sum fun i _ ↦ by
        rw [integral_finsetSum _ fun j _ ↦ integrable_matrix_entry_mul hA_meas hA_bound v w i j]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Λ, ∑ _j : Λ, c₁ * ‖v‖ * ‖w‖ := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ abs_integral_matrix_entry_mul_le hA_meas hc₁ hA_bound v w i j
    _ = c₁ * (Λ.card : ℝ) ^ 2 * ‖v‖ * ‖w‖ := by simp [Finset.sum_const]; ring

/-- Explicit integral formula for `stationaryEnergyForm`. -/
theorem stationaryEnergyForm_apply {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (v w : StationaryField Λ μ) :
    stationaryEnergyForm hA_meas hc₁ hA_bound v w =
      ∫ ω, ∑ i : Λ, ∑ j : Λ, A_st ω i j * v j ω * w i ω ∂μ := by rfl

/-- Symmetry of `stationaryEnergyForm` under pointwise symmetry of `A_st`. -/
theorem stationaryEnergyForm_symm {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    (hA_symm : ∀ ω, (A_st ω).IsSymm)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (v w : StationaryField Λ μ) :
    stationaryEnergyForm hA_meas hc₁ hA_bound v w =
      stationaryEnergyForm hA_meas hc₁ hA_bound w v := by
  rw [stationaryEnergyForm_apply, stationaryEnergyForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym := congr_fun (congr_fun (hA_symm ω) i) j
  simp only [Matrix.transpose_apply] at hsym; rw [← hsym]; ring

private lemma compMeasurePreserving_add {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (x y : Fin d → ℤ) (u : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving (T (x + y)) (hmp (x + y)) u =
      Lp.compMeasurePreserving (T y) (hmp y) (Lp.compMeasurePreserving (T x) (hmp x) u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (hmp (x + y)),
    Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (T x) (hmp x) u) (hmp y),
    (hmp y).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving u (hmp x))] with ω h1 h2 h3
  rw [h1, h2, Function.comp_apply, h3, Function.comp_apply, Function.comp_apply, hTadd]

private lemma norm_stationaryShiftDiff_list_sum_le {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (L : List (Fin d → ℤ)) (u : Lp ℝ 2 μ) :
    ‖stationaryShiftDiff T hmp L.sum u‖ ≤
      ∑ idx : Fin L.length, ‖stationaryShiftDiff T hmp (L.get idx) u‖ := by
  induction L with
  | nil =>
    have hzero : stationaryShiftDiff T hmp 0 u = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_stationaryShiftDiff hmp 0 u, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
      rw [h1, hT0, sub_self, h2]; rfl
    simp [hzero]
  | cons w ws ih =>
    have hsplit : stationaryShiftDiff T hmp (w + ws.sum) u =
        Lp.compMeasurePreserving (T w) (hmp w) (stationaryShiftDiff T hmp ws.sum u) +
          stationaryShiftDiff T hmp w u := by
      simp only [stationaryShiftDiff_apply, map_sub]
      rw [add_comm w ws.sum, compMeasurePreserving_add hTadd hmp ws.sum w u]; abel
    have hisom : ‖Lp.compMeasurePreserving (T w) (hmp w) (stationaryShiftDiff T hmp ws.sum u)‖ =
        ‖stationaryShiftDiff T hmp ws.sum u‖ := by
      rw [← Lp.compMeasurePreservingₗᵢ_apply ℝ (hmp w)]
      exact (Lp.compMeasurePreservingₗᵢ ℝ (T w) (hmp w)).norm_map _
    have hsum_cons :
        ∑ idx : Fin (w :: ws).length, ‖stationaryShiftDiff T hmp ((w :: ws).get idx) u‖ =
          ‖stationaryShiftDiff T hmp w u‖ +
            ∑ idx : Fin ws.length, ‖stationaryShiftDiff T hmp (ws.get idx) u‖ :=
      Fin.sum_univ_succ (fun idx : Fin (ws.length + 1) ↦
        ‖stationaryShiftDiff T hmp ((w :: ws).get idx) u‖)
    calc ‖stationaryShiftDiff T hmp (w :: ws).sum u‖
        ≤ ‖Lp.compMeasurePreserving (T w) (hmp w) (stationaryShiftDiff T hmp ws.sum u)‖ +
            ‖stationaryShiftDiff T hmp w u‖ := by rw [List.sum_cons, hsplit]; exact norm_add_le _ _
      _ = ‖stationaryShiftDiff T hmp w u‖ + ‖stationaryShiftDiff T hmp ws.sum u‖ := by
          rw [hisom, add_comm]
      _ ≤ ‖stationaryShiftDiff T hmp w u‖ +
            ∑ idx : Fin ws.length, ‖stationaryShiftDiff T hmp (ws.get idx) u‖ :=
          add_le_add_right ih _
      _ = ∑ idx : Fin (w :: ws).length, ‖stationaryShiftDiff T hmp ((w :: ws).get idx) u‖ :=
          hsum_cons.symm

private lemma stationaryEnergyForm_ge_nearestNeighbor {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i)
    (v : StationaryField Λ μ) :
    c₂ * ∑ r : Fin d, (‖v ⟨Pi.single r 1, (hΛ_basis r).1⟩‖ ^ 2 +
        ‖v ⟨Pi.single r (-1), (hΛ_basis r).2⟩‖ ^ 2) ≤
      stationaryEnergyForm hA_meas hc₁ hA_bound v v := by
  have hint_sq : ∀ i : Λ, Integrable (fun ω ↦ v i ω ^ 2) μ := fun i ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (v i)).integrable_sq
  have hint_r : ∀ r : Fin d, Integrable (fun ω ↦
      v ⟨Pi.single r 1, (hΛ_basis r).1⟩ ω ^ 2 + v ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ω ^ 2) μ :=
    fun r ↦ (hint_sq _).add (hint_sq _)
  have hmono : ∫ ω, c₂ * ∑ r : Fin d, (v ⟨Pi.single r 1, (hΛ_basis r).1⟩ ω ^ 2 +
        v ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ω ^ 2) ∂μ ≤
      stationaryEnergyForm hA_meas hc₁ hA_bound v v := by
    rw [stationaryEnergyForm_apply]
    refine integral_mono_ae ((integrable_sum_finset _ fun r _ ↦ hint_r r).const_mul c₂)
      (integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
        integrable_matrix_entry_mul hA_meas hA_bound v v i j) ?_
    filter_upwards [hA_coerc] with ω hω; exact hω (fun i ↦ v i ω)
  have hlhs_eq : ∫ ω, c₂ * ∑ r : Fin d, (v ⟨Pi.single r 1, (hΛ_basis r).1⟩ ω ^ 2 +
        v ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ω ^ 2) ∂μ =
      c₂ * ∑ r : Fin d, (‖v ⟨Pi.single r 1, (hΛ_basis r).1⟩‖ ^ 2 +
        ‖v ⟨Pi.single r (-1), (hΛ_basis r).2⟩‖ ^ 2) := by
    rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ hint_r r]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_add (hint_sq _) (hint_sq _)]
    simp only [← Lp.integral_norm_sq_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  exact hlhs_eq ▸ hmono

private lemma norm_stationaryShiftDiff_sq_le_nearestNeighbor {T : (Fin d → ℤ) → Ω → Ω}
    {μ : Measure Ω} (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (u : Lp ℝ 2 μ) (z : Fin d → ℤ) :
    ‖stationaryShiftDiff T hmp z u‖ ^ 2 ≤
      ((∑ r : Fin d, (z r).natAbs : ℕ) : ℝ) ^ 2 *
        ∑ r : Fin d, (‖stationaryShiftDiff T hmp (Pi.single r 1) u‖ ^ 2 +
          ‖stationaryShiftDiff T hmp (Pi.single r (-1)) u‖ ^ 2) := by
  let NN : ℝ := ∑ r : Fin d, (‖stationaryShiftDiff T hmp (Pi.single r 1) u‖ ^ 2 +
    ‖stationaryShiftDiff T hmp (Pi.single r (-1)) u‖ ^ 2)
  have hNN_nn : 0 ≤ NN := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  let step (r : Fin d) : Fin d → ℤ := if 0 ≤ z r then Pi.single r 1 else Pi.single r (-1)
  let L : List (Fin d → ℤ) :=
    (List.finRange d).flatMap fun r ↦ List.replicate (z r).natAbs (step r)
  have hflat : ∀ l : List (Fin d),
      (l.flatMap fun r ↦ List.replicate (z r).natAbs (step r)).sum =
        (l.map fun r ↦ (z r).natAbs • step r).sum := fun l ↦ by
    induction l with | nil => simp | cons a as ih => simp [List.flatMap_cons, ih]
  have hsum : L.sum = z := by
    ext j; rw [hflat, ← Fin.sum_univ_def, Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, nsmul_eq_mul, step]
      by_cases hz : 0 ≤ z j <;> [simp [hz, abs_of_nonneg hz]; simp [hz, abs_of_neg (not_le.mp hz)]]
    · intro r _ hrj; by_cases hz : 0 ≤ z r <;> simp [step, hz, Pi.single_eq_of_ne hrj.symm]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hlen : L.length = ∑ r : Fin d, (z r).natAbs := by
    simp [L, List.length_flatMap, ← Fin.sum_univ_def]
  have hterm : ∀ idx : Fin L.length,
      ‖stationaryShiftDiff T hmp (L.get idx) u‖ ≤ Real.sqrt NN := fun idx ↦ by
    rcases List.mem_flatMap.mp (List.get_mem L idx) with ⟨r, _, hwr⟩
    rcases List.mem_replicate.mp hwr with ⟨_, hget⟩
    refine Real.le_sqrt_of_sq_le (hget ▸ le_trans ?_ (Finset.single_le_sum
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ r)))
    by_cases hz : 0 ≤ z r
    · simp only [step, hz, ↓reduceIte]; exact le_add_of_nonneg_right (sq_nonneg _)
    · simp only [step, hz, ↓reduceIte]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hnorm : ‖stationaryShiftDiff T hmp z u‖ ≤ (L.length : ℝ) * Real.sqrt NN := by
    rw [← hsum]
    calc ‖stationaryShiftDiff T hmp L.sum u‖
        ≤ ∑ idx : Fin L.length, ‖stationaryShiftDiff T hmp (L.get idx) u‖ :=
          norm_stationaryShiftDiff_list_sum_le hT0 hTadd hmp L u
      _ ≤ ∑ _idx : Fin L.length, Real.sqrt NN := Finset.sum_le_sum fun idx _ ↦ hterm idx
      _ = (L.length : ℝ) * Real.sqrt NN := by simp
  calc ‖stationaryShiftDiff T hmp z u‖ ^ 2
      ≤ ((L.length : ℝ) * Real.sqrt NN) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (L.length : ℝ) ^ 2 * NN := by rw [mul_pow, Real.sq_sqrt hNN_nn]
    _ = ((∑ r : Fin d, (z r).natAbs : ℕ) : ℝ) ^ 2 * NN := by rw [hlen]

private lemma stationaryEnergyForm_coercive_on_range {T : (Fin d → ℤ) → Ω → Ω}
    {μ : Measure Ω} (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {Λ : Finset (Fin d → ℤ)} (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i)
    (u : Lp ℝ 2 μ) :
    (c₂ / (1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2)) *
        ‖stationaryDiffOp Λ T hmp u‖ ^ 2 ≤
      stationaryEnergyForm hA_meas hc₁ hA_bound
        (stationaryDiffOp Λ T hmp u) (stationaryDiffOp Λ T hmp u) := by
  let M : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let NN : ℝ := ∑ r : Fin d, (‖stationaryShiftDiff T hmp (Pi.single r 1) u‖ ^ 2 +
    ‖stationaryShiftDiff T hmp (Pi.single r (-1)) u‖ ^ 2)
  have hNN_nn : 0 ≤ NN := Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnorm_le : ‖stationaryDiffOp Λ T hmp u‖ ^ 2 ≤ M * NN := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Λ, ‖stationaryDiffOp Λ T hmp u i‖ ^ 2
        ≤ ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2 * NN :=
          Finset.sum_le_sum fun i _ ↦
            norm_stationaryShiftDiff_sq_le_nearestNeighbor hT0 hTadd hmp u i.1
      _ = (∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2) * NN :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ M * NN := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hNN_nn
  have hscale : (c₂ / M) * ‖stationaryDiffOp Λ T hmp u‖ ^ 2 ≤ c₂ * NN := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    calc c₂ * ‖stationaryDiffOp Λ T hmp u‖ ^ 2
        ≤ c₂ * (M * NN) := mul_le_mul_of_nonneg_left hnorm_le hc₂.le
      _ = c₂ * NN * M := by ring
  exact hscale.trans (stationaryEnergyForm_ge_nearestNeighbor hΛ_basis hA_meas hc₁ hA_bound
    hA_coerc (stationaryDiffOp Λ T hmp u))

/-- Coercivity of `stationaryEnergyForm` on `potentialSubspace` with explicit positive constant
$c_2 / (1 + \sum_{i \in \Lambda} (\sum_r |i_r|)^2)$. -/
theorem stationaryEnergyForm_coercive_on_potentialSubspace {T : (Fin d → ℤ) → Ω → Ω}
    {μ : Measure Ω} (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {Λ : Finset (Fin d → ℤ)} (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i) :
    let M : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
    0 < c₂ / M ∧ ∀ v ∈ potentialSubspace Λ T hmp,
      (c₂ / M) * ‖v‖ ^ 2 ≤ stationaryEnergyForm hA_meas hc₁ hA_bound v v := by
  intro M
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨div_pos hc₂ hM_pos, ?_⟩
  let a := stationaryEnergyForm hA_meas hc₁ hA_bound
  have hclosed : IsClosed {v : StationaryField Λ μ | (c₂ / M) * ‖v‖ ^ 2 ≤ a v v} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (a.continuous.clm_apply continuous_id)
  have hrange : (LinearMap.range (stationaryDiffOp Λ T hmp).toLinearMap :
      Set (StationaryField Λ μ)) ⊆ {v | (c₂ / M) * ‖v‖ ^ 2 ≤ a v v} := by
    rintro _ ⟨u, rfl⟩
    exact stationaryEnergyForm_coercive_on_range hT0 hTadd hmp hΛ_basis hA_meas hc₁ hc₂
      hA_bound hA_coerc u
  exact fun v hv ↦ closure_minimal hrange hclosed hv

/-- Constant stationary field $c_\xi \in H_\Lambda$ with component
$(c_\xi)_i = \sum_{r} i_r \xi_r$ for $\xi \in \mathbb{R}^d$. -/
def stationaryConstField (Λ : Finset (Fin d → ℤ)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (ξ : Fin d → ℝ) : StationaryField Λ μ :=
  WithLp.toLp 2 fun i : Λ ↦
    (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) (∑ r : Fin d, (i.1 r : ℝ) * ξ r)).toLp fun _ ↦
      ∑ r : Fin d, (i.1 r : ℝ) * ξ r

/-- Almost-everywhere pointwise value of `stationaryConstField`. -/
theorem coeFn_stationaryConstField {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω} [IsFiniteMeasure μ]
    (ξ : Fin d → ℝ) (i : Λ) :
    (stationaryConstField Λ μ ξ i : Ω → ℝ) =ᵐ[μ] fun _ ↦ ∑ r : Fin d, (i.1 r : ℝ) * ξ r :=
  (memLp_const (p := (2 : ℝ≥0∞)) (μ := μ) (∑ r : Fin d, (i.1 r : ℝ) * ξ r)).coeFn_toLp

private lemma stationaryConstField_sum_basis {Λ : Finset (Fin d → ℤ)} {μ : Measure Ω}
    [IsFiniteMeasure μ] (ξ : Fin d → ℝ) :
    stationaryConstField Λ μ ξ =
      ∑ s : Fin d, ξ s • stationaryConstField Λ μ (Pi.single s 1) := by
  refine WithLp.ofLp_injective 2 (funext fun i ↦ ?_)
  have hsum_apply :
      (∑ s : Fin d, ξ s • stationaryConstField Λ μ (Pi.single s 1)) i =
        ∑ s : Fin d, ξ s • stationaryConstField Λ μ (Pi.single s 1) i := by simp
  change stationaryConstField Λ μ ξ i =
    (∑ s : Fin d, ξ s • stationaryConstField Λ μ (Pi.single s 1)) i
  rw [hsum_apply]
  apply Lp.ext
  have hfin : (⇑(∑ s : Fin d, ξ s • stationaryConstField Λ μ (Pi.single s 1) i) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ s : Fin d, ξ s * (stationaryConstField Λ μ (Pi.single s 1) i ω) := by
    have h1 := coeFn_sum_lp (Finset.univ : Finset (Fin d))
      (fun s ↦ ξ s • stationaryConstField Λ μ (Pi.single s 1) i)
    have h2 : ∀ᵐ ω ∂μ, ∀ s : Fin d, (ξ s • stationaryConstField Λ μ (Pi.single s 1) i) ω =
        ξ s * stationaryConstField Λ μ (Pi.single s 1) i ω :=
      ae_all_iff.mpr fun s ↦ Lp.coeFn_smul (ξ s) (stationaryConstField Λ μ (Pi.single s 1) i)
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1]; exact Finset.sum_congr rfl fun s _ ↦ hω2 s
  have hbasis : ∀ᵐ ω ∂μ, ∀ s : Fin d, stationaryConstField Λ μ (Pi.single s 1) i ω = (i.1 s : ℝ) :=
    ae_all_iff.mpr fun s ↦ (coeFn_stationaryConstField (μ := μ) (Pi.single s 1) i).mono
      fun _ hω ↦ hω.trans (sum_mul_piSingle_one i.1 s)
  filter_upwards [coeFn_stationaryConstField (μ := μ) ξ i, hfin, hbasis] with ω hξ hsum hb
  rw [hξ, hsum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hb s, mul_comm]

private def restrictEnergyForm {Λ : Finset (Fin d → ℤ)} {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁) :
    potentialSubspace Λ T hmp →L[ℝ] potentialSubspace Λ T hmp →L[ℝ] ℝ :=
  let a := stationaryEnergyForm hA_meas hc₁ hA_bound
  let B : potentialSubspace Λ T hmp →ₗ[ℝ] potentialSubspace Λ T hmp →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦
        { toFun := fun w ↦ a v.1 w.1
          map_add' := fun w₁ w₂ ↦ map_add (a v.1) w₁.1 w₂.1
          map_smul' := fun r w ↦ map_smul (a v.1) r w.1 }
      map_add' := fun v₁ v₂ ↦ by ext w; exact congr_arg (· w.1) (map_add a v₁.1 v₂.1)
      map_smul' := fun r v ↦ by ext w; exact congr_arg (· w.1) (map_smul a r v.1) }
  LinearMap.mkContinuous₂ B ‖a‖ fun v w ↦ by
    change ‖a v.1 w.1‖ ≤ ‖a‖ * ‖v‖ * ‖w‖; exact a.le_opNorm₂ v.1 w.1

private lemma restrictEnergyForm_apply {Λ : Finset (Fin d → ℤ)} {T : (Fin d → ℤ) → Ω → Ω}
    {μ : Measure Ω} (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (v w : potentialSubspace Λ T hmp) :
    restrictEnergyForm hmp hA_meas hc₁ hA_bound v w =
      stationaryEnergyForm hA_meas hc₁ hA_bound v.1 w.1 := rfl

private lemma isCoercive_restrictEnergyForm {Λ : Finset (Fin d → ℤ)} {T : (Fin d → ℤ) → Ω → Ω}
    {μ : Measure Ω} (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i) :
    IsCoercive (restrictEnergyForm hmp hA_meas hc₁ hA_bound) := by
  have h := stationaryEnergyForm_coercive_on_potentialSubspace hT0 hTadd hmp hΛ_basis hA_meas hc₁
    hc₂ hA_bound hA_coerc
  refine ⟨c₂ / (1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2), h.1, fun v ↦ ?_⟩
  rw [restrictEnergyForm_apply, mul_assoc, ← sq]; exact h.2 v.1 v.2

/-- Existence and uniqueness of the stationary corrector $v_\xi \in V_{\mathrm{pot}}$ satisfying
$a(c_\xi + v_\xi, w) = 0$ for all $w \in V_{\mathrm{pot}}$ via Lax--Milgram. -/
theorem existsUnique_stationaryCorrector {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {Λ : Finset (Fin d → ℤ)} (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i)
    (ξ : Fin d → ℝ) :
    ∃! v : potentialSubspace Λ T hmp, ∀ w : potentialSubspace Λ T hmp,
      stationaryEnergyForm hA_meas hc₁ hA_bound (stationaryConstField Λ μ ξ + v.1) w.1 = 0 := by
  have : CompleteSpace (potentialSubspace Λ T hmp) :=
    (isClosed_potentialSubspace Λ T hmp).completeSpace_coe
  have hcoerc := isCoercive_restrictEnergyForm hT0 hTadd hmp hΛ_basis hA_meas hc₁ hc₂
    hA_bound hA_coerc
  let ℓ : StrongDual ℝ (potentialSubspace Λ T hmp) :=
    -((stationaryEnergyForm hA_meas hc₁ hA_bound (stationaryConstField Λ μ ξ)).comp
      (potentialSubspace Λ T hmp).subtypeL)
  obtain ⟨v, hv, huniq⟩ := hcoerc.existsUnique_forall_eq ℓ
  refine ⟨v, fun w ↦ ?_, fun v' hv' ↦ huniq v' fun w ↦ ?_⟩
  · have hw := hv w; rw [restrictEnergyForm_apply] at hw
    change stationaryEnergyForm hA_meas hc₁ hA_bound v.1 w.1 =
      -(stationaryEnergyForm hA_meas hc₁ hA_bound (stationaryConstField Λ μ ξ) w.1) at hw
    rw [map_add, add_apply, hw, add_neg_cancel]
  · have hw := hv' w; rw [map_add, add_apply] at hw; rw [restrictEnergyForm_apply]
    change stationaryEnergyForm hA_meas hc₁ hA_bound v'.1 w.1 =
      -(stationaryEnergyForm hA_meas hc₁ hA_bound (stationaryConstField Λ μ ξ) w.1)
    linarith

private lemma homogenizedMatrix_elliptic {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {Λ : Finset (Fin d → ℤ)} (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i)
    (v_b : Fin d → potentialSubspace Λ T hmp)
    (hv_b : ∀ (s : Fin d) (w : potentialSubspace Λ T hmp),
      stationaryEnergyForm hA_meas hc₁ hA_bound
        (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1) w.1 = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (2 * c₂) * ‖ξ‖ ^ 2 ≤
      ξ ⬝ᵥ ((Matrix.of fun r s ↦ stationaryEnergyForm hA_meas hc₁ hA_bound
        (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1)
        (stationaryConstField Λ μ (Pi.single r 1))) *ᵥ ξ) := by
  let a := stationaryEnergyForm hA_meas hc₁ hA_bound
  let A₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦
    a (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1)
      (stationaryConstField Λ μ (Pi.single r 1))
  let v_ξ : potentialSubspace Λ T hmp := ∑ s : Fin d, ξ s • v_b s
  let w : StationaryField Λ μ := stationaryConstField Λ μ ξ + v_ξ.1
  have hw_eq : w = ∑ s : Fin d, ξ s • (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1) := by
    simp only [w, v_ξ, stationaryConstField_sum_basis (μ := μ) (ξ : Fin d → ℝ),
      Submodule.coe_sum, SetLike.val_smul, smul_add, Finset.sum_add_distrib]
  have hv_orth : a w v_ξ.1 = 0 := by
    rw [hw_eq, map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [map_smul, smul_apply, hv_b s v_ξ, smul_zero]
  have hquad : ξ ⬝ᵥ (A₀ *ᵥ ξ) = a w w := by
    have h1 : a w w = a w (stationaryConstField Λ μ ξ) := by
      dsimp only [w]; rw [map_add, hv_orth, add_zero]
    rw [h1, hw_eq, stationaryConstField_sum_basis (μ := μ) (ξ : Fin d → ℝ)]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, A₀, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hmean_bound : ∀ (r : Fin d) (sgn : ℤ) (hsgn : Pi.single r sgn ∈ Λ),
      ((sgn : ℝ) * ξ r) ^ 2 ≤ ‖w ⟨Pi.single r sgn, hsgn⟩‖ ^ 2 := fun r sgn hsgn ↦ by
    let i : Λ := ⟨Pi.single r sgn, hsgn⟩
    have hint_w : ∫ ω, w i ω ∂μ = (sgn : ℝ) * ξ r := by
      have hwi : w i = stationaryConstField Λ μ ξ i + v_ξ.1 i := rfl
      rw [hwi, integral_congr_ae (Lp.coeFn_add (stationaryConstField Λ μ ξ i) (v_ξ.1 i))]
      simp only [Pi.add_apply]
      rw [integral_add ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two),
        integral_eq_zero_of_mem_potentialSubspace hT0 hTadd hmp v_ξ.2 i, add_zero,
        integral_congr_ae (coeFn_stationaryConstField (μ := μ) (ξ : Fin d → ℝ) i),
        integral_const, Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
        one_smul, Finset.sum_eq_single r]
      · simp [i]
      · intro k _ hkr; simp [i, Pi.single_eq_of_ne hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have habs : |(sgn : ℝ) * ξ r| ≤ ‖w i‖ := by
      rw [← hint_w]
      calc |∫ ω, w i ω ∂μ| ≤ ∫ ω, ‖w i ω‖ ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ w i ω)
        _ ≤ (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * ‖w i‖ :=
            Lp.integral_norm_le_mul_norm (w i)
        _ = ‖w i‖ := by simp
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have hsum_ge : 2 * ‖ξ‖ ^ 2 ≤ ∑ r : Fin d,
      (‖w ⟨Pi.single r 1, (hΛ_basis r).1⟩‖ ^ 2 + ‖w ⟨Pi.single r (-1), (hΛ_basis r).2⟩‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc 2 * ∑ r : Fin d, ‖ξ r‖ ^ 2 = ∑ r : Fin d, ((ξ r) ^ 2 + (ξ r) ^ 2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, two_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ by
          have hp := hmean_bound r 1 (hΛ_basis r).1
          have hm := hmean_bound r (-1) (hΛ_basis r).2
          simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, neg_sq] at hp hm
          exact add_le_add hp hm
  rw [hquad]
  calc (2 * c₂) * ‖ξ‖ ^ 2 = c₂ * (2 * ‖ξ‖ ^ 2) := by ring
    _ ≤ c₂ * ∑ r : Fin d, (‖w ⟨Pi.single r 1, (hΛ_basis r).1⟩‖ ^ 2 +
          ‖w ⟨Pi.single r (-1), (hΛ_basis r).2⟩‖ ^ 2) := mul_le_mul_of_nonneg_left hsum_ge hc₂.le
    _ ≤ a w w := stationaryEnergyForm_ge_nearestNeighbor hΛ_basis hA_meas hc₁ hA_bound hA_coerc w

private lemma stationary_flux_div_free {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ) {Λ : Finset (Fin d → ℤ)}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (s : Fin d) (v : potentialSubspace Λ T hmp)
    (hv : ∀ w : potentialSubspace Λ T hmp,
      stationaryEnergyForm hA_meas hc₁ hA_bound
        (stationaryConstField Λ μ (Pi.single s 1) + v.1) w.1 = 0)
    (v_rep : Λ → Ω → ℝ) (hv_ae : ∀ j, (v.1 j : Ω → ℝ) =ᵐ[μ] v_rep j)
    (q : Λ → Ω → ℝ) (hq_def : ∀ i ω, q i ω = ∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + v_rep j ω))
    (hq_memLp : ∀ i, MemLp (q i) 2 μ) :
    ∀ᵐ ω ∂μ, ∑ i : Λ, (q i (T (-i.1) ω) - q i ω) = 0 := by
  let g : Ω → ℝ := fun ω ↦ ∑ i : Λ, (q i (T (-i.1) ω) - q i ω)
  have hg_memLp : MemLp g 2 μ :=
    memLp_sum_finset _ fun i _ ↦ ((hq_memLp i).comp_measurePreserving (hmp (-i.1))).sub (hq_memLp i)
  let u : Lp ℝ 2 μ := hg_memLp.toLp g
  have hu_eq : u = ∑ i : Λ, stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)) := by
    apply Lp.ext
    have h1 := coeFn_sum_lp (Finset.univ : Finset Λ)
      (fun i ↦ stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)))
    have h2 : ∀ᵐ ω ∂μ, ∀ i : Λ,
        stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)) ω = q i (T (-i.1) ω) - q i ω :=
      ae_all_iff.mpr fun i ↦ by
        filter_upwards [coeFn_stationaryShiftDiff hmp (-i.1) ((hq_memLp i).toLp (q i)),
          (hmp (-i.1)).quasiMeasurePreserving.ae_eq_comp (hq_memLp i).coeFn_toLp,
          (hq_memLp i).coeFn_toLp] with ω ha hb hc
        have hb' : (hq_memLp i).toLp (q i) (T (-i.1) ω) = q i (T (-i.1) ω) := hb
        rw [ha, hb', hc]
    filter_upwards [hg_memLp.coeFn_toLp, h1, h2] with ω hgω hω1 hω2
    rw [hgω, hω1]; exact Finset.sum_congr rfl fun i _ ↦ (hω2 i).symm
  have hcw_ae : ∀ᵐ ω ∂μ, ∀ j : Λ,
      (stationaryConstField Λ μ (Pi.single s 1) + v.1) j ω = (j.1 s : ℝ) + v_rep j ω :=
    ae_all_iff.mpr fun j ↦ by
      have hlp : (stationaryConstField Λ μ (Pi.single s 1) + v.1) j =
          stationaryConstField Λ μ (Pi.single s 1) j + v.1 j := rfl
      rw [hlp]
      filter_upwards [Lp.coeFn_add (stationaryConstField Λ μ (Pi.single s 1) j) (v.1 j),
        coeFn_stationaryConstField (μ := μ) (Pi.single s 1) j, hv_ae j] with ω hadd hc hvr
      rw [hadd, Pi.add_apply, hc, hvr, sum_mul_piSingle_one]
  have hstep : ∑ i : Λ, ⟪stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)), u⟫_ℝ =
      stationaryEnergyForm hA_meas hc₁ hA_bound
        (stationaryConstField Λ μ (Pi.single s 1) + v.1) (stationaryDiffOp Λ T hmp u) := by
    have hadj : ∀ i : Λ, ⟪stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)), u⟫_ℝ =
        ∫ ω, (hq_memLp i).toLp (q i) ω * stationaryDiffOp Λ T hmp u i ω ∂μ := fun i ↦ by
      rw [inner_stationaryShiftDiff_left hT0 hTadd hmp, neg_neg, stationaryDiffOp_apply,
        L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    simp_rw [hadj]
    rw [← integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_mul (Lp.memLp _),
      stationaryEnergyForm_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun i ↦ (hq_memLp i).coeFn_toLp, hcw_ae] with ω hqω hcw
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [hqω i, hcw, hq_def i ω, Finset.sum_mul]
  have hnorm_sq : ‖u‖ ^ 2 = 0 := by
    calc ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
      _ = ⟪∑ i : Λ, stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)), u⟫_ℝ :=
          congr_arg (⟪·, u⟫_ℝ) hu_eq
      _ = ∑ i : Λ, ⟪stationaryShiftDiff T hmp (-i.1) ((hq_memLp i).toLp (q i)), u⟫_ℝ :=
          sum_inner _ _ _
      _ = stationaryEnergyForm hA_meas hc₁ hA_bound
            (stationaryConstField Λ μ (Pi.single s 1) + v.1) (stationaryDiffOp Λ T hmp u) := hstep
      _ = 0 := hv ⟨stationaryDiffOp Λ T hmp u, stationaryDiffOp_mem_potentialSubspace hmp u⟩
  have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  filter_upwards [hg_memLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ] with ω h1 h2
  change g ω = 0; rw [← h1]; change u ω = 0; rw [hu0, h2]; rfl

private lemma exists_approx_corrector_flux {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hmp : ∀ k, MeasurePreserving (T k) μ μ) {Λ : Finset (Fin d → ℤ)}
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (s : Fin d) (v : potentialSubspace Λ T hmp) (v_rep : Λ → Ω → ℝ)
    (hv_meas : ∀ j, Measurable (v_rep j)) (hv_ae : ∀ j, (v.1 j : Ω → ℝ) =ᵐ[μ] v_rep j)
    (hv_memLp : ∀ j, MemLp (v_rep j) 2 μ)
    (q : Λ → Ω → ℝ) (hq_def : ∀ i ω, q i ω = ∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + v_rep j ω))
    (m : ℕ) :
    ∃ (φ : Ω → ℝ) (M : ℝ), Measurable φ ∧ (∀ ω, |φ ω| ≤ M) ∧
      (∀ i : Λ, MemLp
        (fun ω ↦ (∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω) 2 μ) ∧
      ∫ ω, ∑ i : Λ,
        ((∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω) ^ 2 ∂μ ≤
        (1 / ((m : ℝ) + 1)) ^ 2 := by
  have hden_pos : 0 < ((m : ℝ) + 1) * (c₁ * (Λ.card : ℝ) + 1) := by positivity
  obtain ⟨φ, M, hφ_memLp, hφ_meas, hφ_bdd, hφ_close⟩ :=
    exists_bounded_measurable_approx_potentialSubspace hmp v.2 (div_pos one_pos hden_pos)
  have hR_eq : ∀ (i : Λ) (ω : Ω),
      (∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω =
        ∑ j : Λ, A_st ω i j * ((φ (T j.1 ω) - φ ω) - v_rep j ω) := fun i ω ↦ by
    simp only [hq_def i ω, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR_memLp : ∀ i : Λ, MemLp
      (fun ω ↦ (∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω) 2 μ :=
    fun i ↦ by
      simp_rw [hR_eq]
      refine memLp_sum_finset _ fun j _ ↦ ?_
      have hd_meas : Measurable fun ω ↦ (φ (T j.1 ω) - φ ω) - v_rep j ω :=
        ((hφ_meas.comp (hmp j.1).measurable).sub hφ_meas).sub (hv_meas j)
      have hd_abs : MemLp (fun ω ↦ |(φ (T j.1 ω) - φ ω) - v_rep j ω|) 2 μ :=
        (((hφ_memLp.comp_measurePreserving (hmp j.1)).sub hφ_memLp).sub (hv_memLp j)).norm
      refine (hd_abs.const_mul c₁).mono' ((hA_meas i j).mul hd_meas).aestronglyMeasurable ?_
      filter_upwards [hA_bound] with ω hω
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc₁] using
        mul_le_mul_of_nonneg_right (hω i j) (abs_nonneg ((φ (T j.1 ω) - φ ω) - v_rep j ω))
  refine ⟨φ, M, hφ_meas, hφ_bdd, hR_memLp, ?_⟩
  have hpt : ∀ᵐ ω ∂μ, ∑ i : Λ,
      ((∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω) ^ 2 ≤
      c₁ ^ 2 * (Λ.card : ℝ) ^ 2 * ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2 := by
    filter_upwards [hA_bound] with ω hω
    have hi_le : ∀ i : Λ,
        ((∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω) ^ 2 ≤
        c₁ ^ 2 * (Λ.card : ℝ) * ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2 := fun i ↦ by
      rw [hR_eq i ω]
      have habs : |∑ j : Λ, A_st ω i j * ((φ (T j.1 ω) - φ ω) - v_rep j ω)| ≤
          c₁ * ∑ j : Λ, |(φ (T j.1 ω) - φ ω) - v_rep j ω| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hω i j) (abs_nonneg _)).trans_eq
          (Finset.mul_sum ..).symm
      have hcs : (∑ j : Λ, |(φ (T j.1 ω) - φ ω) - v_rep j ω|) ^ 2 ≤
          (Λ.card : ℝ) * ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2 := by
        simpa [Fintype.card_coe, sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Λ) (fun _ ↦ (1 : ℝ))
            (fun j ↦ |(φ (T j.1 ω) - φ ω) - v_rep j ω|)
      calc (∑ j : Λ, A_st ω i j * ((φ (T j.1 ω) - φ ω) - v_rep j ω)) ^ 2
          = |∑ j : Λ, A_st ω i j * ((φ (T j.1 ω) - φ ω) - v_rep j ω)| ^ 2 := (sq_abs _).symm
        _ ≤ (c₁ * ∑ j : Λ, |(φ (T j.1 ω) - φ ω) - v_rep j ω|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = c₁ ^ 2 * (∑ j : Λ, |(φ (T j.1 ω) - φ ω) - v_rep j ω|) ^ 2 := mul_pow _ _ 2
        _ ≤ c₁ ^ 2 * ((Λ.card : ℝ) * ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg c₁)
        _ = c₁ ^ 2 * (Λ.card : ℝ) * ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2 := by ring
    exact (Finset.sum_le_sum fun i _ ↦ hi_le i).trans_eq (by simp [Finset.sum_const]; ring)
  have hd_sq_int : ∀ j : Λ, Integrable (fun ω ↦ ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2) μ :=
    fun j ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using
        (((hφ_memLp.comp_measurePreserving (hmp j.1)).sub hφ_memLp).sub (hv_memLp j)).integrable_sq
  have hint_rhs_eq : ∫ ω, c₁ ^ 2 * (Λ.card : ℝ) ^ 2 *
        ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2 ∂μ =
      c₁ ^ 2 * (Λ.card : ℝ) ^ 2 * ‖stationaryDiffOp Λ T hmp (hφ_memLp.toLp φ) - v.1‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hd_sq_int j, PiLp.norm_sq_eq_of_L2]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlp_sub : (stationaryDiffOp Λ T hmp (hφ_memLp.toLp φ) - v.1) j =
        stationaryDiffOp Λ T hmp (hφ_memLp.toLp φ) j - v.1 j := rfl
    rw [hlp_sub, ← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (stationaryDiffOp Λ T hmp (hφ_memLp.toLp φ) j) (v.1 j),
      coeFn_stationaryDiffOp hmp (hφ_memLp.toLp φ) j,
      (hmp j.1).quasiMeasurePreserving.ae_eq_comp hφ_memLp.coeFn_toLp,
      hφ_memLp.coeFn_toLp, hv_ae j] with ω hsub hD hTφ hφ hv
    have hTφ' : hφ_memLp.toLp φ (T j.1 ω) = φ (T j.1 ω) := hTφ
    rw [hsub, Pi.sub_apply, hD, hTφ', hφ, hv, Real.norm_eq_abs, sq_abs]
  have hmul_le : c₁ * (Λ.card : ℝ) * ‖stationaryDiffOp Λ T hmp (hφ_memLp.toLp φ) - v.1‖ ≤
      1 / ((m : ℝ) + 1) :=
    (mul_le_mul (show c₁ * (Λ.card : ℝ) ≤ c₁ * (Λ.card : ℝ) + 1 by linarith) hφ_close.le
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp)
  calc ∫ ω, ∑ i : Λ,
        ((∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (φ (T j.1 ω) - φ ω))) - q i ω) ^ 2 ∂μ
      ≤ ∫ ω, c₁ ^ 2 * (Λ.card : ℝ) ^ 2 * ∑ j : Λ, ((φ (T j.1 ω) - φ ω) - v_rep j ω) ^ 2 ∂μ :=
        integral_mono_ae (integrable_sum_finset _ fun i _ ↦ by
            simpa [Real.norm_eq_abs, sq_abs] using (hR_memLp i).integrable_sq)
          ((integrable_sum_finset _ fun j _ ↦ hd_sq_int j).const_mul _) hpt
    _ = (c₁ * (Λ.card : ℝ) * ‖stationaryDiffOp Λ T hmp (hφ_memLp.toLp φ) - v.1‖) ^ 2 := by
        rw [hint_rhs_eq]; ring
    _ ≤ (1 / ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hmul_le 2

/-- Complete stationary corrector package: homogenized matrix $A_0$, uniform ellipticity constants,
exact divergence-free stationary fluxes $q_s$, macroscopic fluxes $F_{rs}$ with expectation
$(A_0)_{rs}$, and bounded measurable approximate correctors $\Phi_{s, m}$ whose flux residuals
converge to $0$ in $L^2(\Omega, \mu)$ at rate $1 / (m + 1)$. -/
theorem exists_stationary_corrector_homogenized_matrix {T : (Fin d → ℤ) → Ω → Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hT0 : ∀ ω, T 0 ω = ω) (hTadd : ∀ x y ω, T (x + y) ω = T x (T y ω))
    (hmp : ∀ k, MeasurePreserving (T k) μ μ)
    {Λ : Finset (Fin d → ℤ)} (hΛ_basis : ContainsCoordBasis Λ)
    {A_st : Ω → Matrix Λ Λ ℝ} (hA_meas : ∀ i j : Λ, Measurable fun ω ↦ A_st ω i j)
    (hA_symm : ∀ ω, (A_st ω).IsSymm)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂)
    (hA_bound : ∀ᵐ ω ∂μ, ∀ i j : Λ, |A_st ω i j| ≤ c₁)
    (hA_coerc : ∀ᵐ ω ∂μ, ∀ η : Λ → ℝ,
      c₂ * ∑ r : Fin d, (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 +
          η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
        ∑ i : Λ, ∑ j : Λ, A_st ω i j * η j * η i) :
    ∃ (A₀ : Matrix (Fin d) (Fin d) ℝ) (lam Lam : ℝ)
      (q : Fin d → Λ → Ω → ℝ) (F : Fin d → Fin d → Ω → ℝ)
      (Φ : Fin d → ℕ → Ω → ℝ) (M_Φ : Fin d → ℕ → ℝ),
      A₀.IsSymm ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d), (2 * c₂) * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A₀ *ᵥ ξ)) ∧
      0 < lam ∧ lam ≤ Lam ∧
      (∀ Q : Set (EuclideanSpace ℝ (Fin d)),
        TauCeti.PDE.UniformlyEllipticOn Q (fun _ ↦ A₀) lam Lam) ∧
      (∀ s i, Measurable (q s i)) ∧
      (∀ s i, MemLp (q s i) 2 μ) ∧
      (∀ s, ∀ᵐ ω ∂μ, ∑ i : Λ, (q s i (T (-i.1) ω) - q s i ω) = 0) ∧
      (∀ r s ω, F r s ω = ∑ i : Λ, (i.1 r : ℝ) * q s i ω) ∧
      (∀ r s, MemLp (F r s) 2 μ) ∧
      (∀ r s, ∫ ω, F r s ω ∂μ = A₀ r s) ∧
      (∀ s m, Measurable (Φ s m)) ∧
      (∀ s m ω, |Φ s m ω| ≤ M_Φ s m) ∧
      (∀ s m i, MemLp
        (fun ω ↦ (∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (Φ s m (T j.1 ω) - Φ s m ω))) - q s i ω)
        2 μ) ∧
      (∀ s m, ∫ ω, ∑ i : Λ,
        ((∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + (Φ s m (T j.1 ω) - Φ s m ω))) - q s i ω) ^ 2 ∂μ ≤
        (1 / ((m : ℝ) + 1)) ^ 2) := by
  let a := stationaryEnergyForm hA_meas hc₁ hA_bound
  have hex : ∀ s : Fin d, ∃ v : potentialSubspace Λ T hmp, ∀ w : potentialSubspace Λ T hmp,
      a (stationaryConstField Λ μ (Pi.single s 1) + v.1) w.1 = 0 := fun s ↦
    (existsUnique_stationaryCorrector hT0 hTadd hmp hΛ_basis hA_meas hc₁ hc₂ hA_bound hA_coerc
      (Pi.single s 1)).exists
  choose v_b hv_b using hex
  let A₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦
    a (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1)
      (stationaryConstField Λ μ (Pi.single r 1))
  have hA₀_symm : A₀.IsSymm := by
    ext r s; simp only [Matrix.transpose_apply, A₀, Matrix.of_apply]
    have h1 := map_add (a (stationaryConstField Λ μ (Pi.single r 1) + (v_b r).1))
      (stationaryConstField Λ μ (Pi.single s 1)) (v_b s).1
    have h2 := map_add (a (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1))
      (stationaryConstField Λ μ (Pi.single r 1)) (v_b r).1
    rw [hv_b r (v_b s), add_zero] at h1; rw [hv_b s (v_b r), add_zero] at h2
    rw [← h1, ← h2]; exact stationaryEnergyForm_symm hA_meas hA_symm hc₁ hA_bound _ _
  have hA₀_ell : ∀ ξ : EuclideanSpace ℝ (Fin d), (2 * c₂) * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (A₀ *ᵥ ξ) :=
    homogenizedMatrix_elliptic hT0 hTadd hmp hΛ_basis hA_meas hc₁ hc₂ hA_bound hA_coerc v_b hv_b
  let lam : ℝ := 2 * c₂
  let Lam : ℝ := max lam ‖TauCeti.PDE.matrixBilinearForm A₀‖
  let v_rep (s : Fin d) (j : Λ) : Ω → ℝ := (Lp.aestronglyMeasurable ((v_b s).1 j)).mk _
  have hv_meas : ∀ s j, Measurable (v_rep s j) := fun s j ↦
    (Lp.aestronglyMeasurable ((v_b s).1 j)).stronglyMeasurable_mk.measurable
  have hv_ae : ∀ s j, ((v_b s).1 j : Ω → ℝ) =ᵐ[μ] v_rep s j := fun s j ↦
    (Lp.aestronglyMeasurable ((v_b s).1 j)).ae_eq_mk
  have hv_memLp : ∀ s j, MemLp (v_rep s j) 2 μ := fun s j ↦
    (Lp.memLp ((v_b s).1 j)).ae_eq (hv_ae s j)
  let q (s : Fin d) (i : Λ) (ω : Ω) : ℝ := ∑ j : Λ, A_st ω i j * ((j.1 s : ℝ) + v_rep s j ω)
  have hq_meas : ∀ s i, Measurable (q s i) := fun s i ↦
    Finset.measurable_sum _ fun j _ ↦ (hA_meas i j).mul (measurable_const.add (hv_meas s j))
  have hq_memLp : ∀ s i, MemLp (q s i) 2 μ := fun s i ↦
    memLp_sum_finset _ fun j _ ↦ by
      refine (((memLp_const (p := 2) (μ := μ) (j.1 s : ℝ)).add (hv_memLp s j)).norm.const_mul
          c₁).mono'
        ((hA_meas i j).mul (measurable_const.add (hv_meas s j))).aestronglyMeasurable ?_
      filter_upwards [hA_bound] with ω hω
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc₁] using
        mul_le_mul_of_nonneg_right (hω i j) (abs_nonneg ((j.1 s : ℝ) + v_rep s j ω))
  have hq_div_free : ∀ s, ∀ᵐ ω ∂μ, ∑ i : Λ, (q s i (T (-i.1) ω) - q s i ω) = 0 := fun s ↦
    stationary_flux_div_free hT0 hTadd hmp hA_meas hc₁ hA_bound s (v_b s) (hv_b s)
      (v_rep s) (hv_ae s) (q s) (fun _ _ ↦ rfl) (hq_memLp s)
  let F (r s : Fin d) (ω : Ω) : ℝ := ∑ i : Λ, (i.1 r : ℝ) * q s i ω
  have hF_memLp : ∀ r s, MemLp (F r s) 2 μ := fun r s ↦
    memLp_sum_finset _ fun i _ ↦ (hq_memLp s i).const_mul _
  have hF_int : ∀ r s, ∫ ω, F r s ω ∂μ = A₀ r s := fun r s ↦ by
    change ∫ ω, F r s ω ∂μ = a (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1)
      (stationaryConstField Λ μ (Pi.single r 1))
    rw [stationaryEnergyForm_apply]; refine integral_congr_ae ?_
    have hcw_ae : ∀ᵐ ω ∂μ, ∀ j : Λ,
        (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1) j ω =
          (j.1 s : ℝ) + v_rep s j ω := ae_all_iff.mpr fun j ↦ by
      have hlp : (stationaryConstField Λ μ (Pi.single s 1) + (v_b s).1) j =
          stationaryConstField Λ μ (Pi.single s 1) j + (v_b s).1 j := rfl
      rw [hlp]
      filter_upwards [Lp.coeFn_add (stationaryConstField Λ μ (Pi.single s 1) j) ((v_b s).1 j),
        coeFn_stationaryConstField (μ := μ) (Pi.single s 1) j, hv_ae s j] with ω hadd hc hv
      rw [hadd, Pi.add_apply, hc, hv, sum_mul_piSingle_one]
    have hcr_ae : ∀ᵐ ω ∂μ, ∀ i : Λ, stationaryConstField Λ μ (Pi.single r 1) i ω = (i.1 r : ℝ) :=
      ae_all_iff.mpr fun i ↦ (coeFn_stationaryConstField (μ := μ) (Pi.single r 1) i).mono
        fun _ hω ↦ hω.trans (sum_mul_piSingle_one i.1 r)
    filter_upwards [hcw_ae, hcr_ae] with ω hcw hcr
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [q, hcw, hcr, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  choose Φ M_Φ hΦ_meas hΦ_bdd hR_memLp hR_bound using fun s m ↦
    exists_approx_corrector_flux hmp hA_meas hc₁ hA_bound s (v_b s) (v_rep s) (hv_meas s)
      (hv_ae s) (hv_memLp s) (q s) (fun _ _ ↦ rfl) m
  exact ⟨A₀, lam, Lam, q, F, Φ, M_Φ, hA₀_symm, hA₀_ell, mul_pos two_pos hc₂, le_max_left _ _,
    fun Q ↦ TauCeti.PDE.uniformlyEllipticOn_const Q (mul_pos two_pos hc₂) hA₀_ell,
    hq_meas, hq_memLp, hq_div_free, fun _ _ _ ↦ rfl, hF_memLp, hF_int,
    hΦ_meas, hΦ_bdd, hR_memLp, hR_bound⟩

end EnergyAndCorrector

end
end PaperLib.EllipticHomogenization
end
