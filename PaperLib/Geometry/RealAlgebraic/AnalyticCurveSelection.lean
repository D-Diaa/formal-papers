module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Analysis.AnalyticOMinimality.PowerField.Puiseux
import PaperLib.Geometry.RealAlgebraic.NashGerm
import PaperLib.Geometry.RealAlgebraic.OneDim
import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Real-Analytic Curve Selection for Semialgebraic Sets

Proves the **Real-Analytic Curve Selection Lemma** (Bruhat–Whitney; Milnor, *Singular Points of
Complex Hypersurfaces*, Lemma 3.1; Bochnak–Coste–Roy, *Real Algebraic Geometry*, Theorem 2.5.5)
for semialgebraic sets over `ℝ`, together with `[0, 1]`-neighborhood rescalings, canonical bridges
to `EuclideanSpace ℝ ι`, `ι → ℂ`, and `EuclideanSpace ℂ ι`, and concrete singular-cusp and
oscillatory sharpness witnesses.

Given a semialgebraic set `S ⊆ (ι → ℝ)` (`[Fintype ι]`) and a frontier point
`x₀ ∈ closure S \ S` (or an accumulation point `x₀ ∈ closure (S \ {x₀})`), o-minimal definable
curve selection produces a semialgebraic curve `γ₀ : (0, δ₀) → S` converging to `x₀` as
`t → 0⁺`. Each coordinate `t ↦ γ₀ t i` admits a convergent real Puiseux expansion at `0⁺`. Passing
to a common ramification exponent `P = ∏ i, p_i > 0` makes every reparametrized coordinate
`τ ↦ γ₀ (τ ^ P) i` Laurent-analytic at `0`, while boundedness (`γ₀ (τ ^ P) → x₀` as `τ → 0⁺`)
eliminates negative powers of `τ`, yielding a genuine real-analytic curve `γ : ℝ → (ι → ℝ)` at `0`
with `γ 0 = x₀` and `γ((0, δ)) ⊆ S`.

## Main declarations

- `RealAlgebraic.exists_analyticAt_curve_selection`,
  `RealAlgebraic.exists_analyticAt_curve_selection_of_mem_closure_diff`: germ-level real-analytic
  curve selection at `0` for semialgebraic subsets of `ι → ℝ` (`[Fintype ι]`).
- `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection`,
  `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_of_mem_closure_diff`: rescaled curve
  selection producing `c : ℝ → (ι → ℝ)` real-analytic on a neighborhood of `Set.Icc 0 1` with
  `c 0 = x₀` and `c((0, 1]) ⊆ S` (respectively `S \ {x₀}`).
- `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_euclidean`,
  `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_euclidean_diff`,
  `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_complexPi`,
  `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_complexEuclidean`,
  `RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_complexEuclidean_diff`: canonical bridges
  to `EuclideanSpace ℝ ι`, `ι → ℂ`, and `EuclideanSpace ℂ ι` via `EuclideanSpace.equiv` and
  `TauCeti.complexToRealPi`.
- `RealAlgebraic.cuspArc`, `RealAlgebraic.isSemialgebraic_cuspArc`,
  `RealAlgebraic.zero_mem_closure_sdiff_cuspArc`, `RealAlgebraic.exists_analyticOnNhd_Icc_cuspArc`,
  `RealAlgebraic.deriv_coord_zero_eq_zero_of_analyticAt_cuspArc`: singular semicubical cusp witness
  demonstrating non-vacuity and forced Puiseux ramification (`(γ · 0)'(0) = 0`).
- `RealAlgebraic.topologistSineArc`, `RealAlgebraic.zero_mem_closure_sdiff_topologistSineArc`,
  `RealAlgebraic.not_exists_continuousOn_Icc_topologistSineArc`,
  `RealAlgebraic.not_exists_analyticOnNhd_Icc_topologistSineArc`,
  `RealAlgebraic.not_isSemialgebraic_topologistSineArc`: oscillatory sharpness witness showing that
  semialgebraicity cannot be dropped even for continuous curve selection.
-/

public section

open Filter Set Topology

namespace RealAlgebraic

/-! ### 1. Germ-Level Real-Analytic Curve Selection -/

section GermCurveSelection

private lemma isUnarySemialgebraicOn_univ_of_definableFun {f : ℝ → ℝ}
    (hf :
      let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
      let _ := FirstOrder.Language.orderStructure ℝ
      (Set.univ : Set ℝ).DefinableFun
        (FirstOrder.Language.ring.sum FirstOrder.Language.order)
        (fun v : Fin 1 → ℝ ↦ f (v 0))) :
    TauCeti.IsUnarySemialgebraicOn f Set.univ := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  let L := FirstOrder.Language.ring.sum FirstOrder.Language.order
  have h_tuple : TauCeti.IsSemialgebraic (Function.tupleGraph (fun v : Fin 1 → ℝ ↦ f (v 0))) :=
    TauCeti.isSemialgebraic_iff_definable.mpr hf
  have h_graph : TauCeti.IsSemialgebraic
      (Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        (Set.univ : Set (Fin 1 → ℝ)).graphOn (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ f (x 0))) := by
    convert h_tuple.preimage_comp
      (fun | none => Sum.inr () | some j => Sum.inl j) using 1
    ext z
    rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [mem_univ, true_and]
    rfl
  exact TauCeti.isUnarySemialgebraicOn_iff.mpr
    (TauCeti.isSemialgebraicOn_def.mpr ⟨TauCeti.isSemialgebraic_univ, h_graph⟩)

private lemma eventually_pow_mem_Ioo_nhdsGT_zero {P : ℕ} (hP : 0 < P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ^ P ∈ Set.Ioo 0 δ₀ := by
  have htend0 : Tendsto (fun τ : ℝ ↦ τ ^ P) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hP.ne'] using
      ((continuous_pow P : Continuous fun τ : ℝ ↦ τ ^ P).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [htend0.eventually (Iio_mem_nhds hδ₀), self_mem_nhdsWithin] with τ hlt hpos
  exact ⟨pow_pos hpos P, hlt⟩

/-- **Real-Analytic Curve Selection Lemma (germ form)**: let `S ⊆ (ι → ℝ)` (`[Fintype ι]`) be
semialgebraic and let `x₀ ∈ closure S \ S`. Then there exist `δ > 0` and a curve
`γ : ℝ → (ι → ℝ)` real-analytic at `0` (both jointly and coordinatewise) such that `γ 0 = x₀`
and `γ τ ∈ S` for all `τ ∈ Set.Ioo 0 δ`. -/
theorem exists_analyticAt_curve_selection {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ closure S \ S) :
    ∃ (δ : ℝ) (γ : ℝ → (ι → ℝ)), 0 < δ ∧
      AnalyticAt ℝ γ 0 ∧
      (∀ i : ι, AnalyticAt ℝ (fun τ ↦ γ τ i) 0) ∧
      γ 0 = x₀ ∧
      ∀ τ ∈ Set.Ioo 0 δ, γ τ ∈ S := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ
  let _ := FirstOrder.Language.orderStructure ℝ
  have _ : (FirstOrder.Language.ring.sum FirstOrder.Language.order).IsOMinimal ℝ :=
    FirstOrder.Language.isOMinimal_real_ring_sum_order
  have hS_def :
      (Set.univ : Set ℝ).Definable (FirstOrder.Language.ring.sum FirstOrder.Language.order) S :=
    TauCeti.isSemialgebraic_iff_definable.mp hS
  obtain ⟨δ₀, γ₀, hδ₀_pos, hγ₀_def, _, hγ₀_mem, hγ₀_lim⟩ :=
    FirstOrder.Language.exists_continuousOn_definable_curve_selection_orderedField hS_def hx₀
  have hpuis : ∀ i : ι, Real.IsPuiseuxAtZero (fun t ↦ γ₀ t i) := fun i ↦
    (isUnarySemialgebraicOn_univ_of_definableFun (hγ₀_def i)).isPuiseuxAtZero univ_mem
  choose p hp_with using fun i : ι ↦
    Real.isPuiseuxAtZero_iff_exists_isPuiseuxWith.mp (hpuis i)
  let P : ℕ := ∏ i : ι, p i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ (hp_with i).pos
  have hP_with : ∀ i : ι, Real.IsPuiseuxWith P (fun t ↦ γ₀ t i) := fun i ↦
    (hp_with i).of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hP_pos
  have htend_coord : ∀ i : ι, Tendsto (fun t ↦ γ₀ t i) (𝓝[>] 0) (𝓝 (x₀ i)) := fun i ↦
    (tendsto_pi_nhds.mp hγ₀_lim) i
  choose u hu_an hu0 hu_ev using fun i : ι ↦
    (hP_with i).exists_analyticAt_pow_of_tendsto (htend_coord i)
  let γ : ℝ → (ι → ℝ) := fun τ i ↦ u i τ
  have hγ_an : AnalyticAt ℝ γ 0 := analyticAt_pi_iff.mpr hu_an
  have hγ0 : γ 0 = x₀ := funext hu0
  have hev_S : ∀ᶠ τ : ℝ in 𝓝[>] 0, γ τ ∈ S := by
    filter_upwards [Filter.eventually_all.mpr hu_ev,
      eventually_pow_mem_Ioo_nhdsGT_zero hP_pos hδ₀_pos] with τ hτ_eq hτ_pow
    have hγ_eq : γ τ = γ₀ (τ ^ P) := funext fun i ↦ (hτ_eq i).symm
    rw [hγ_eq]
    exact hγ₀_mem (τ ^ P) hτ_pow
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_S
  exact ⟨δ, γ, hδ_pos, hγ_an, hu_an, hγ0, fun τ hτ ↦ hδ_sub hτ⟩

/-- **Real-Analytic Curve Selection Lemma (punctured-closure form)**: if `S ⊆ (ι → ℝ)`
(`[Fintype ι]`) is semialgebraic and `x₀ ∈ closure (S \ {x₀})` (allowing `x₀ ∈ S`), then there
exist `δ > 0` and `γ : ℝ → (ι → ℝ)` real-analytic at `0` such that `γ 0 = x₀` and
`γ τ ∈ S` with `γ τ ≠ x₀` for all `τ ∈ Set.Ioo 0 δ`. -/
theorem exists_analyticAt_curve_selection_of_mem_closure_diff {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ closure (S \ {x₀})) :
    ∃ (δ : ℝ) (γ : ℝ → (ι → ℝ)), 0 < δ ∧
      AnalyticAt ℝ γ 0 ∧
      (∀ i : ι, AnalyticAt ℝ (fun τ ↦ γ τ i) 0) ∧
      γ 0 = x₀ ∧
      ∀ τ ∈ Set.Ioo 0 δ, γ τ ∈ S ∧ γ τ ≠ x₀ := by
  have hS' : TauCeti.IsSemialgebraic (S \ {x₀}) :=
    hS.sdiff (TauCeti.isSemialgebraic_singleton x₀)
  have hx₀' : x₀ ∈ closure (S \ {x₀}) \ (S \ {x₀}) := ⟨hx₀, fun h ↦ h.2 rfl⟩
  obtain ⟨δ, γ, hδ, hγ_an, hγ_coord, hγ0, hγ_mem⟩ :=
    exists_analyticAt_curve_selection hS' hx₀'
  refine ⟨δ, γ, hδ, hγ_an, hγ_coord, hγ0, fun τ hτ ↦ ?_⟩
  obtain ⟨hmemS, hne⟩ := hγ_mem τ hτ
  exact ⟨hmemS, mem_singleton_iff.not.mp hne⟩

end GermCurveSelection

/-! ### 2. Neighborhood Rescaling to `[0, 1]` and Canonical Carrier Bridges -/

section UnitIntervalAndBridges

/-- **Real-Analytic Curve Selection on `[0, 1]`**: let `S ⊆ (ι → ℝ)` (`[Fintype ι]`) be
semialgebraic and let `x₀ ∈ closure S \ S`. Then there exists a curve `c : ℝ → (ι → ℝ)`
real-analytic on an open neighborhood of `Set.Icc 0 1` (both jointly and coordinatewise) such
that `c 0 = x₀` and `c τ ∈ S` for all `τ ∈ Set.Ioc 0 1`. -/
theorem exists_analyticOnNhd_Icc_curve_selection {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ closure S \ S) :
    ∃ c : ℝ → (ι → ℝ),
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ i : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ i) (Set.Icc 0 1)) ∧
      c 0 = x₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := by
  obtain ⟨δ, γ, hδ, hγ_an, _, hγ0, hγ_mem⟩ := exists_analyticAt_curve_selection hS hx₀
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hγ_an.eventually_analyticAt
  let η : ℝ := min (δ / 2) (r / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hr)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη_lt_r : η < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let c : ℝ → (ι → ℝ) := fun τ ↦ γ (η * τ)
  have hc_an : AnalyticOnNhd ℝ c (Set.Icc 0 1) := fun τ hτ ↦ by
    have hdist : dist (η * τ) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hη_pos.le hτ.1)]
      exact (mul_le_of_le_one_right hη_pos.le hτ.2).trans_lt hη_lt_r
    exact (hball hdist).comp (analyticAt_const.mul analyticAt_id)
  have hc_coord : ∀ i : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ i) (Set.Icc 0 1) := fun i τ hτ ↦
    analyticAt_pi_iff.mp (hc_an τ hτ) i
  have hc0 : c 0 = x₀ := by simp [c, hγ0]
  have hc_mem : ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := fun τ hτ ↦
    hγ_mem (η * τ) ⟨mul_pos hη_pos hτ.1, (mul_le_of_le_one_right hη_pos.le hτ.2).trans_lt hη_lt_δ⟩
  exact ⟨c, hc_an, hc_coord, hc0, hc_mem⟩

/-- **Real-Analytic Curve Selection on `[0, 1]` (punctured-closure form)**: if `S ⊆ (ι → ℝ)`
(`[Fintype ι]`) is semialgebraic and `x₀ ∈ closure (S \ {x₀})`, there exists `c : ℝ → (ι → ℝ)`
real-analytic on a neighborhood of `Set.Icc 0 1` with `c 0 = x₀` and `c τ ∈ S`, `c τ ≠ x₀` for
all `τ ∈ Set.Ioc 0 1`. -/
theorem exists_analyticOnNhd_Icc_curve_selection_of_mem_closure_diff {ι : Type*} [Fintype ι]
    {S : Set (ι → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ closure (S \ {x₀})) :
    ∃ c : ℝ → (ι → ℝ),
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ i : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ i) (Set.Icc 0 1)) ∧
      c 0 = x₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S ∧ c τ ≠ x₀ := by
  have hS' : TauCeti.IsSemialgebraic (S \ {x₀}) :=
    hS.sdiff (TauCeti.isSemialgebraic_singleton x₀)
  have hx₀' : x₀ ∈ closure (S \ {x₀}) \ (S \ {x₀}) := ⟨hx₀, fun h ↦ h.2 rfl⟩
  obtain ⟨c, hc_an, hc_coord, hc0, hc_mem⟩ := exists_analyticOnNhd_Icc_curve_selection hS' hx₀'
  refine ⟨c, hc_an, hc_coord, hc0, fun τ hτ ↦ ?_⟩
  obtain ⟨hmemS, hne⟩ := hc_mem τ hτ
  exact ⟨hmemS, mem_singleton_iff.not.mp hne⟩

private lemma exists_analyticOnNhd_Icc_of_continuousLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Finite κ] (e : E ≃L[ℝ] (κ → ℝ))
    {S : Set E} (hS : TauCeti.IsSemialgebraic (e '' S))
    {x₀ : E} (hx₀ : x₀ ∈ closure S \ S) :
    ∃ c : ℝ → E,
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      c 0 = x₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hex₀ : e x₀ ∈ closure (e '' S) \ (e '' S) :=
    ⟨image_closure_subset_closure_image e.continuous (mem_image_of_mem e hx₀.1),
      fun hmem ↦ hx₀.2 (e.injective.mem_set_image.mp hmem)⟩
  obtain ⟨c₀, hc₀_an, _, hc₀0, hc₀_mem⟩ := exists_analyticOnNhd_Icc_curve_selection hS hex₀
  let c : ℝ → E := fun τ ↦ e.symm (c₀ τ)
  have hc_an : AnalyticOnNhd ℝ c (Set.Icc 0 1) := fun τ hτ ↦ by
    change AnalyticAt ℝ (e.symm.toContinuousLinearMap ∘ c₀) τ
    exact (e.symm.toContinuousLinearMap.analyticAt (c₀ τ)).comp (hc₀_an τ hτ)
  have hc0 : c 0 = x₀ := by simp [c, hc₀0]
  have hc_mem : ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := fun τ hτ ↦ by
    obtain ⟨y, hyS, hy_eq⟩ := hc₀_mem τ hτ
    simpa [c, ← hy_eq] using hyS
  exact ⟨c, hc_an, hc0, hc_mem⟩

/-- **Real-Analytic Curve Selection on `EuclideanSpace ℝ ι`**: if `S : Set (EuclideanSpace ℝ ι)`
(`[Fintype ι]`) has semialgebraic coordinate image `(EuclideanSpace.equiv ι ℝ) '' S` and
`x₀ ∈ closure S \ S`, there exists `c : ℝ → EuclideanSpace ℝ ι` real-analytic on a neighborhood
of `Set.Icc 0 1` (jointly and coordinatewise) with `c 0 = x₀` and `c τ ∈ S` on `Set.Ioc 0 1`. -/
theorem exists_analyticOnNhd_Icc_curve_selection_euclidean {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)}
    (hS : TauCeti.IsSemialgebraic ((EuclideanSpace.equiv ι ℝ) '' S))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ closure S \ S) :
    ∃ c : ℝ → EuclideanSpace ℝ ι,
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ i : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ i) (Set.Icc 0 1)) ∧
      c 0 = x₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := by
  obtain ⟨c, hc_an, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_of_continuousLinearEquiv (EuclideanSpace.equiv ι ℝ) hS hx₀
  have hc_coord : ∀ i : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ i) (Set.Icc 0 1) := fun i τ hτ ↦ by
    let proj_i : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap
    change AnalyticAt ℝ (proj_i ∘ c) τ
    exact (proj_i.analyticAt (c τ)).comp (hc_an τ hτ)
  exact ⟨c, hc_an, hc_coord, hc0, hc_mem⟩

/-- Punctured-closure variant of `exists_analyticOnNhd_Icc_curve_selection_euclidean` for
`x₀ ∈ closure (S \ {x₀})`. -/
theorem exists_analyticOnNhd_Icc_curve_selection_euclidean_diff {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)}
    (hS : TauCeti.IsSemialgebraic ((EuclideanSpace.equiv ι ℝ) '' S))
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ closure (S \ {x₀})) :
    ∃ c : ℝ → EuclideanSpace ℝ ι,
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ i : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ i) (Set.Icc 0 1)) ∧
      c 0 = x₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S ∧ c τ ≠ x₀ := by
  have himg : (EuclideanSpace.equiv ι ℝ) '' (S \ {x₀}) =
      ((EuclideanSpace.equiv ι ℝ) '' S) \ {EuclideanSpace.equiv ι ℝ x₀} := by
    rw [image_sdiff (EuclideanSpace.equiv ι ℝ).injective, image_singleton]
  have hS' : TauCeti.IsSemialgebraic ((EuclideanSpace.equiv ι ℝ) '' (S \ {x₀})) :=
    himg ▸ hS.sdiff (TauCeti.isSemialgebraic_singleton _)
  obtain ⟨c, hc_an, hc_coord, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_curve_selection_euclidean hS' ⟨hx₀, fun h ↦ h.2 rfl⟩
  refine ⟨c, hc_an, hc_coord, hc0, fun τ hτ ↦ ?_⟩
  obtain ⟨hmemS, hne⟩ := hc_mem τ hτ
  exact ⟨hmemS, mem_singleton_iff.not.mp hne⟩

/-- **Real-Analytic Curve Selection on `ι → ℂ`**: if `S : Set (ι → ℂ)` (`[Fintype ι]`) is
semialgebraic in real coordinates (`TauCeti.IsSemialgebraic (TauCeti.complexToRealPi ι '' S)`)
and `z₀ ∈ closure S \ S`, there exists a real-analytic curve `c : ℝ → (ι → ℂ)` on a neighborhood
of `Set.Icc 0 1` (jointly and coordinatewise over `ℝ`) with `c 0 = z₀` and `c τ ∈ S` for all
`τ ∈ Set.Ioc 0 1`. -/
theorem exists_analyticOnNhd_Icc_curve_selection_complexPi {ι : Type*} [Fintype ι]
    {S : Set (ι → ℂ)}
    (hS : TauCeti.IsSemialgebraic (TauCeti.complexToRealPi ι '' S))
    {z₀ : ι → ℂ} (hz₀ : z₀ ∈ closure S \ S) :
    ∃ c : ℝ → (ι → ℂ),
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ j : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ j) (Set.Icc 0 1)) ∧
      c 0 = z₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := by
  obtain ⟨c, hc_an, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_of_continuousLinearEquiv (TauCeti.complexToRealPi ι) hS hz₀
  have hc_coord : ∀ j : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ j) (Set.Icc 0 1) := fun j τ hτ ↦
    analyticAt_pi_iff.mp (hc_an τ hτ) j
  exact ⟨c, hc_an, hc_coord, hc0, hc_mem⟩

/-- **Real-Analytic Curve Selection on `EuclideanSpace ℂ ι`**: if `S : Set (EuclideanSpace ℂ ι)`
(`[Fintype ι]`) is semialgebraic under real coordinate splitting `TauCeti.complexToRealPi ι` and
`z₀ ∈ closure S \ S`, there exists a real-analytic curve `c : ℝ → EuclideanSpace ℂ ι` on a
neighborhood of `Set.Icc 0 1` (jointly and coordinatewise over `ℝ`) with `c 0 = z₀` and
`c τ ∈ S` for all `τ ∈ Set.Ioc 0 1`. -/
theorem exists_analyticOnNhd_Icc_curve_selection_complexEuclidean {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℂ ι)}
    (hS : TauCeti.IsSemialgebraic ((fun z : EuclideanSpace ℂ ι ↦ TauCeti.complexToRealPi ι z) '' S))
    {z₀ : EuclideanSpace ℂ ι} (hz₀ : z₀ ∈ closure S \ S) :
    ∃ c : ℝ → EuclideanSpace ℂ ι,
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ j : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ j) (Set.Icc 0 1)) ∧
      c 0 = z₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S := by
  let e : EuclideanSpace ℂ ι ≃L[ℝ] (ι ⊕ ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).trans (TauCeti.complexToRealPi ι)
  obtain ⟨c, hc_an, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_of_continuousLinearEquiv e hS hz₀
  have hc_coord : ∀ j : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ j) (Set.Icc 0 1) := fun j τ hτ ↦ by
    let proj_j : EuclideanSpace ℂ ι →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j).comp
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).toContinuousLinearMap
    change AnalyticAt ℝ (proj_j ∘ c) τ
    exact (proj_j.analyticAt (c τ)).comp (hc_an τ hτ)
  exact ⟨c, hc_an, hc_coord, hc0, hc_mem⟩

/-- Punctured-closure variant of `exists_analyticOnNhd_Icc_curve_selection_complexEuclidean` for
`z₀ ∈ closure (S \ {z₀})`. -/
theorem exists_analyticOnNhd_Icc_curve_selection_complexEuclidean_diff {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℂ ι)}
    (hS : TauCeti.IsSemialgebraic ((fun z : EuclideanSpace ℂ ι ↦ TauCeti.complexToRealPi ι z) '' S))
    {z₀ : EuclideanSpace ℂ ι} (hz₀ : z₀ ∈ closure (S \ {z₀})) :
    ∃ c : ℝ → EuclideanSpace ℂ ι,
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      (∀ j : ι, AnalyticOnNhd ℝ (fun τ ↦ c τ j) (Set.Icc 0 1)) ∧
      c 0 = z₀ ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ S ∧ c τ ≠ z₀ := by
  let e : EuclideanSpace ℂ ι ≃L[ℝ] (ι ⊕ ι → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).trans (TauCeti.complexToRealPi ι)
  have himg : (e '' (S \ {z₀})) = (e '' S) \ {e z₀} := by
    rw [image_sdiff e.injective, image_singleton]
  have hS' : TauCeti.IsSemialgebraic
      ((fun z : EuclideanSpace ℂ ι ↦ TauCeti.complexToRealPi ι z) '' (S \ {z₀})) :=
    himg ▸ hS.sdiff (TauCeti.isSemialgebraic_singleton _)
  obtain ⟨c, hc_an, hc_coord, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_curve_selection_complexEuclidean hS' ⟨hz₀, fun h ↦ h.2 rfl⟩
  refine ⟨c, hc_an, hc_coord, hc0, fun τ hτ ↦ ?_⟩
  obtain ⟨hmemS, hne⟩ := hc_mem τ hτ
  exact ⟨hmemS, mem_singleton_iff.not.mp hne⟩

end UnitIntervalAndBridges

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Punctured semicubical cusp `{x : Fin 2 → ℝ | 0 < x 0 ∧ x 1 ^ 2 = x 0 ^ 3}`, a singular
semialgebraic curve whose origin branch requires Puiseux ramification. -/
@[expose] def cuspArc : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ x 1 ^ 2 = x 0 ^ 3}

/-- Definitional equality for `RealAlgebraic.cuspArc`. -/
theorem cuspArc_def :
    cuspArc = {x : Fin 2 → ℝ | 0 < x 0 ∧ x 1 ^ 2 = x 0 ^ 3} :=
  rfl

/-- Membership characterization for `RealAlgebraic.cuspArc`. -/
@[simp, grind =]
theorem mem_cuspArc_iff {x : Fin 2 → ℝ} :
    x ∈ cuspArc ↔ 0 < x 0 ∧ x 1 ^ 2 = x 0 ^ 3 :=
  Iff.rfl

/-- The punctured semicubical cusp `RealAlgebraic.cuspArc` is semialgebraic. -/
theorem isSemialgebraic_cuspArc : TauCeti.IsSemialgebraic cuspArc := by
  have h1 : TauCeti.IsSemialgebraic {x : Fin 2 → ℝ | 0 < x 0} := by
    convert TauCeti.isSemialgebraic_eval_pos (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) using 1
    ext x
    simp
  have h2 : TauCeti.IsSemialgebraic {x : Fin 2 → ℝ | x 1 ^ 2 = x 0 ^ 3} := by
    convert TauCeti.isSemialgebraic_eval_eq
      (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) (MvPolynomial.X 0 ^ 3) using 1
    ext x
    simp
  exact h1.inter h2

/-- The origin `(0 : Fin 2 → ℝ)` lies in `closure cuspArc \ cuspArc`. -/
theorem zero_mem_closure_sdiff_cuspArc :
    (0 : Fin 2 → ℝ) ∈ closure cuspArc \ cuspArc := by
  refine ⟨?_, by simp⟩
  let ψ : ℝ → (Fin 2 → ℝ) := fun τ ↦ ![τ ^ 2, τ ^ 3]
  have hcont : Continuous ψ :=
    continuous_pi fun i ↦ by fin_cases i <;> simp [ψ] <;> continuity
  have h0 : ψ 0 = 0 := by ext i; fin_cases i <;> simp [ψ]
  have htend : Tendsto ψ (𝓝[>] 0) (𝓝 0) :=
    h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  refine ⟨pow_pos hτ 2, ?_⟩
  simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Non-vacuity witness: `exists_analyticOnNhd_Icc_curve_selection` produces a real-analytic curve
into the singular semicubical cusp `RealAlgebraic.cuspArc` starting at the origin. -/
theorem exists_analyticOnNhd_Icc_cuspArc :
    ∃ c : ℝ → (Fin 2 → ℝ),
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      c 0 = 0 ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ cuspArc := by
  obtain ⟨c, hc_an, _, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_curve_selection isSemialgebraic_cuspArc zero_mem_closure_sdiff_cuspArc
  exact ⟨c, hc_an, hc0, hc_mem⟩

/-- **Forced Puiseux ramification on the semicubical cusp**: every curve `γ : ℝ → (Fin 2 → ℝ)`
real-analytic at `0` with `γ 0 = 0` that maps `Set.Ioo 0 δ` (`δ > 0`) into `cuspArc` has vanishing
initial first-coordinate velocity `deriv (fun τ ↦ γ τ 0) 0 = 0` (in particular, no unramified
parametrization `γ τ 0 = τ` exists). -/
theorem deriv_coord_zero_eq_zero_of_analyticAt_cuspArc {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → (Fin 2 → ℝ)} (hγ : AnalyticAt ℝ γ 0) (hγ0 : γ 0 = 0)
    (hmem : ∀ τ ∈ Set.Ioo 0 δ, γ τ ∈ cuspArc) :
    deriv (fun τ ↦ γ τ 0) 0 = 0 := by
  let x : ℝ → ℝ := fun τ ↦ γ τ 0
  let y : ℝ → ℝ := fun τ ↦ γ τ 1
  have hx_an : AnalyticAt ℝ x 0 := analyticAt_pi_iff.mp hγ 0
  have hy_an : AnalyticAt ℝ y 0 := analyticAt_pi_iff.mp hγ 1
  let g : ℝ → ℝ := fun τ ↦ y τ ^ 2 - x τ ^ 3
  have hg_an : AnalyticAt ℝ g 0 := (hy_an.pow 2).sub (hx_an.pow 3)
  have hg_freq : ∃ᶠ τ in 𝓝[≠] (0 : ℝ), g τ = 0 := by
    have hIoo_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), g τ = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ
      exact sub_eq_zero.mpr (hmem τ hτ).2
    exact (hIoo_ev.frequently).filter_mono (nhdsWithin_mono 0 fun _ hpos ↦ ne_of_gt hpos)
  have hg_ev : g =ᶠ[𝓝 0] 0 := hg_an.frequently_zero_iff_eventually_zero.mp hg_freq
  have hx0 : x 0 = 0 := by simp [x, hγ0]
  have hmin : IsLocalMin x 0 := by
    refine hg_ev.mono fun τ hτ ↦ ?_
    rw [hx0]
    have hcube : 0 ≤ x τ ^ 3 := by
      have hsq : 0 ≤ y τ ^ 2 := sq_nonneg (y τ)
      linarith [show y τ ^ 2 - x τ ^ 3 = 0 from hτ]
    by_contra hneg
    push Not at hneg
    have hcube_neg : x τ ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    linarith
  exact hmin.deriv_eq_zero

/-- Oscillatory topologist's sine arc `{x : Fin 2 → ℝ | 0 < x 0 ∧ x 1 = Real.sin (1 / x 0)}`. -/
@[expose] noncomputable def topologistSineArc : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ x 1 = Real.sin (1 / x 0)}

/-- Definitional equality for `RealAlgebraic.topologistSineArc`. -/
theorem topologistSineArc_def :
    topologistSineArc = {x : Fin 2 → ℝ | 0 < x 0 ∧ x 1 = Real.sin (1 / x 0)} :=
  rfl

/-- Membership characterization for `RealAlgebraic.topologistSineArc`. -/
@[simp, grind =]
theorem mem_topologistSineArc_iff {x : Fin 2 → ℝ} :
    x ∈ topologistSineArc ↔ 0 < x 0 ∧ x 1 = Real.sin (1 / x 0) :=
  Iff.rfl

/-- The origin `(0 : Fin 2 → ℝ)` lies in `closure topologistSineArc \ topologistSineArc`. -/
theorem zero_mem_closure_sdiff_topologistSineArc :
    (0 : Fin 2 → ℝ) ∈ closure topologistSineArc \ topologistSineArc := by
  refine ⟨?_, by simp⟩
  let a : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * Real.pi)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have hdenom : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.pi) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
    exact (tendsto_inv_atTop_zero.comp hdenom).congr fun k ↦ by simp [a, one_div]
  let pt : ℕ → (Fin 2 → ℝ) := fun k ↦ ![a k, 0]
  have hpt_tend : Tendsto pt atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    fin_cases i
    · simpa [pt] using ha_tend
    · simp [pt]
  refine mem_closure_of_tendsto hpt_tend (Eventually.of_forall fun k ↦ ?_)
  have hk_pos : 0 < ((k : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
  have ha_pos : 0 < a k := div_pos one_pos hk_pos
  refine ⟨ha_pos, ?_⟩
  simp only [pt, a, Matrix.cons_val_zero, Matrix.cons_val_one, one_div_one_div]
  have hcast : ((k : ℝ) + 1) * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
  rw [hcast, Real.sin_nat_mul_pi]

/-- **Sharpness of semialgebraicity (continuous failure)**: although `(0 : Fin 2 → ℝ)` lies in
`closure topologistSineArc \ topologistSineArc`, no curve `c : ℝ → (Fin 2 → ℝ)` continuous on
`Set.Icc 0 1` satisfies `c 0 = 0` and `c τ ∈ topologistSineArc` for all `τ ∈ Set.Ioc 0 1`. -/
theorem not_exists_continuousOn_Icc_topologistSineArc :
    ¬ ∃ c : ℝ → (Fin 2 → ℝ),
      ContinuousOn c (Set.Icc 0 1) ∧
      c 0 = 0 ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ topologistSineArc := by
  rintro ⟨c, hc_cont, hc0, hc_mem⟩
  let x : ℝ → ℝ := fun τ ↦ c τ 0
  let y : ℝ → ℝ := fun τ ↦ c τ 1
  have hx_cont : ContinuousOn x (Set.Icc 0 1) := (continuous_apply 0).comp_continuousOn hc_cont
  have hy_cont : ContinuousOn y (Set.Icc 0 1) := (continuous_apply 1).comp_continuousOn hc_cont
  have hx0 : x 0 = 0 := by simp [x, hc0]
  have hy0 : y 0 = 0 := by simp [y, hc0]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hy_cont 0 ⟨le_rfl, zero_le_one⟩) 1 one_pos
  let τ₀ : ℝ := min 1 (δ / 2)
  have hτ₀_pos : 0 < τ₀ := lt_min one_pos (half_pos hδ_pos)
  have hτ₀_le1 : τ₀ ≤ 1 := min_le_left _ _
  have hτ₀_Ioc : τ₀ ∈ Set.Ioc 0 1 := ⟨hτ₀_pos, hτ₀_le1⟩
  have hxτ₀_pos : 0 < x τ₀ := (hc_mem τ₀ hτ₀_Ioc).1
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x τ₀ * Real.pi))
  have hdenom_pos : 0 < (2 * (k : ℝ) + 1 / 2) * Real.pi :=
    mul_pos (by positivity) Real.pi_pos
  let v : ℝ := 1 / ((2 * (k : ℝ) + 1 / 2) * Real.pi)
  have hv_pos : 0 < v := div_pos one_pos hdenom_pos
  have hv_lt : v < x τ₀ := by
    rw [div_lt_iff₀ hdenom_pos]
    have hk' : 1 < (k : ℝ) * (x τ₀ * Real.pi) :=
      (div_lt_iff₀ (mul_pos hxτ₀_pos Real.pi_pos)).mp hk
    have hle : (k : ℝ) * (x τ₀ * Real.pi) ≤ x τ₀ * ((2 * (k : ℝ) + 1 / 2) * Real.pi) := by
      have : (k : ℝ) ≤ 2 * (k : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [mul_pos hxτ₀_pos Real.pi_pos]
    linarith
  have hv_Icc : v ∈ Set.Icc (x 0) (x τ₀) := by
    rw [hx0]
    exact ⟨hv_pos.le, hv_lt.le⟩
  obtain ⟨s, hs_Icc, hxs⟩ := intermediate_value_Icc hτ₀_pos.le
    (hx_cont.mono (Icc_subset_Icc_right hτ₀_le1)) hv_Icc
  have hs_pos : 0 < s := lt_of_le_of_ne hs_Icc.1 fun hs0 ↦ by
    rw [← hs0, hx0] at hxs
    exact hv_pos.ne hxs
  have hs_Ioc : s ∈ Set.Ioc 0 1 := ⟨hs_pos, hs_Icc.2.trans hτ₀_le1⟩
  have hys_eq1 : y s = 1 := by
    change c s 1 = 1
    rw [(hc_mem s hs_Ioc).2]
    change Real.sin (1 / x s) = 1
    rw [hxs]
    simp only [v, one_div_one_div]
    have harg : (2 * (k : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hs_dist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact hs_Icc.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
  have hys_lt1 : dist (y s) (y 0) < 1 :=
    hδ_ball ⟨hs_pos.le, hs_Icc.2.trans hτ₀_le1⟩ hs_dist
  rw [hys_eq1, hy0, Real.dist_eq, sub_zero, abs_one] at hys_lt1
  exact lt_irrefl 1 hys_lt1

/-- No real-analytic curve on `Set.Icc 0 1` starts at `0` and maps `Set.Ioc 0 1` into
`topologistSineArc`. -/
theorem not_exists_analyticOnNhd_Icc_topologistSineArc :
    ¬ ∃ c : ℝ → (Fin 2 → ℝ),
      AnalyticOnNhd ℝ c (Set.Icc 0 1) ∧
      c 0 = 0 ∧
      ∀ τ ∈ Set.Ioc 0 1, c τ ∈ topologistSineArc := by
  rintro ⟨c, hc_an, hc0, hc_mem⟩
  exact not_exists_continuousOn_Icc_topologistSineArc ⟨c, hc_an.continuousOn, hc0, hc_mem⟩

/-- Geometric corollary of curve selection: `RealAlgebraic.topologistSineArc` is not
semialgebraic. -/
theorem not_isSemialgebraic_topologistSineArc :
    ¬ TauCeti.IsSemialgebraic topologistSineArc := fun hS ↦ by
  obtain ⟨c, hc_an, _, hc0, hc_mem⟩ :=
    exists_analyticOnNhd_Icc_curve_selection hS zero_mem_closure_sdiff_topologistSineArc
  exact not_exists_analyticOnNhd_Icc_topologistSineArc ⟨c, hc_an, hc0, hc_mem⟩

end Witnesses

end RealAlgebraic
