/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Analysis.Complex.InnerFunction.Singularity
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.FilledHull

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Equivalence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Topology.ConnectedComponents

/-!
# Sublevel Components of Inner Functions on the Unit Disk

This module proves Tsuji's sublevel-component theorem and its singular-homology consequences for
holomorphic self-maps and inner functions on the open unit disk $\mathbb{D} = B(0, 1) \subset
\mathbb{C}$ under standard Lean axioms.

For a function `u : ℂ → ℂ` and level `θ : ℝ`, the sublevel set is
`Complex.innerSublevel u θ := {z ∈ Metric.ball (0 : ℂ) 1 | ‖u z‖ < θ}`. When `u` is holomorphic on
`ball 0 1`, every connected component `Ω₀` of `innerSublevel u θ` has no holes
(`TauCeti.filledHull Ω₀ ⊆ Ω₀`), is simply connected (`IsSimplyConnected Ω₀`), and is contractible
(`ContractibleSpace Ω₀`). Consequently, the singular homology of `innerSublevel u θ` with
coefficients in any ring `F` vanishes in every positive degree (`k + 1`) and is isomorphic in
degree `0` to the coproduct of copies of `F` indexed by `ConnectedComponents (innerSublevel u θ)`.

When `u` is an inner function and `θ ∈ Set.Ioo (0 : ℝ) 1`, the maximum/subharmonic Poisson
comparison principle combined with Fatou's radial boundary theorem (`‖innerRadialMap u ξ‖ = 1`
almost everywhere) proves Tsuji's infimum theorem:
`sInf ((fun w ↦ ‖u w‖) '' Ω₀) = 0` on every nonempty sublevel component `Ω₀`. In particular, if
`closure Ω₀ ⊆ ball 0 1`, then `u` must vanish at some point of `Ω₀`. Concrete witnesses on `id`,
`z ↦ z ^ n`, and `Complex.atomicSingularInner` demonstrate both interior zeros and boundary
components where `closure Ω₀ ⊈ ball 0 1`.

## Main declarations

- `Complex.innerSublevel`, `Complex.innerSublevel_def`, `Complex.mem_innerSublevel_iff`,
  `Complex.innerSublevel_subset_ball`, `Complex.innerSublevel_mono`,
  `Complex.innerSublevel_eq_empty_of_nonpos`, `Complex.isOpen_innerSublevel`,
  `Complex.IsInnerFunction.isOpen_innerSublevel`,
  `Complex.IsInnerFunction.innerSublevel_eq_ball_of_one_le`.
- `Complex.filledHull_connectedComponentIn_innerSublevel_subset`,
  `Complex.IsInnerFunction.filledHull_connectedComponentIn_innerSublevel_subset`,
  `Complex.isSimplyConnected_connectedComponentIn_innerSublevel`,
  `Complex.IsInnerFunction.isSimplyConnected_connectedComponentIn_sublevel`,
  `Complex.contractibleSpace_connectedComponentIn_innerSublevel`,
  `Complex.IsInnerFunction.contractibleSpace_connectedComponentIn_sublevel`.
- `Complex.IsInnerFunction.sInf_norm_image_connectedComponentIn_sublevel_eq_zero`,
  `Complex.IsInnerFunction.exists_eq_zero_of_closure_connectedComponentIn_sublevel_subset`.
- `Complex.isZero_singularHomologyFunctor_innerSublevel_succ`,
  `Complex.IsInnerFunction.isZero_singularHomologyFunctor_sublevel_succ`,
  `Complex.singularHomologyZeroIsoInnerSublevel`,
  `Complex.IsInnerFunction.singularHomologyZeroIsoSublevel`.
- Concrete witnesses: `Complex.innerSublevel_id`,
  `Complex.connectedComponentIn_innerSublevel_id`, `Complex.innerSublevel_pow`,
  `Complex.connectedComponentIn_innerSublevel_pow`,
  `Complex.nonempty_innerSublevel_atomicSingular`,
  `Complex.not_closure_connectedComponentIn_innerSublevel_atomicSingular_subset`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Filter InnerProductSpace Limits MeasureTheory Metric Set
  Topology
open scoped Real

namespace Complex

/-! ### Inner Sublevel Sets and Basic Structural API -/

section SublevelDefs

/-- The sublevel set `{z ∈ ball (0 : ℂ) 1 | ‖u z‖ < θ}` of `u : ℂ → ℂ` at level `θ : ℝ`
inside the open unit disk. -/
def innerSublevel (u : ℂ → ℂ) (θ : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖u z‖ < θ}

/-- Explicit set comprehension formula for `Complex.innerSublevel`. -/
theorem innerSublevel_def (u : ℂ → ℂ) (θ : ℝ) :
    innerSublevel u θ = {z ∈ ball (0 : ℂ) 1 | ‖u z‖ < θ} := rfl

/-- Membership characterization for `Complex.innerSublevel`. -/
@[simp, grind =]
theorem mem_innerSublevel_iff {u : ℂ → ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ innerSublevel u θ ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖u z‖ < θ := Iff.rfl

/-- Every inner sublevel set is contained in the open unit disk `ball (0 : ℂ) 1`. -/
theorem innerSublevel_subset_ball (u : ℂ → ℂ) (θ : ℝ) :
    innerSublevel u θ ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- Monotonicity of `Complex.innerSublevel` in the threshold `θ`. -/
theorem innerSublevel_mono {u : ℂ → ℂ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    innerSublevel u θ₁ ⊆ innerSublevel u θ₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans_le hθ⟩

/-- Sublevel sets at nonpositive thresholds `θ ≤ 0` are empty. -/
theorem innerSublevel_eq_empty_of_nonpos (u : ℂ → ℂ) {θ : ℝ} (hθ : θ ≤ 0) :
    innerSublevel u θ = ∅ := by
  ext z
  simp only [mem_innerSublevel_iff, mem_empty_iff_false, iff_false, not_and]
  intro _
  exact not_lt.mpr (hθ.trans (norm_nonneg _))

/-- If `u` is continuous on `ball (0 : ℂ) 1`, then `innerSublevel u θ` is open for every
`θ : ℝ`. -/
theorem isOpen_innerSublevel {u : ℂ → ℂ} (hu : ContinuousOn u (ball (0 : ℂ) 1)) (θ : ℝ) :
    IsOpen (innerSublevel u θ) := by
  have heq : innerSublevel u θ = ball (0 : ℂ) 1 ∩ (fun z ↦ ‖u z‖) ⁻¹' Iio θ := by
    ext z
    simp [mem_innerSublevel_iff]
  rw [heq]
  exact hu.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio

/-- For any disk inner function `u`, every sublevel set `innerSublevel u θ` is open. -/
theorem IsInnerFunction.isOpen_innerSublevel {u : ℂ → ℂ} (hu : IsInnerFunction u) (θ : ℝ) :
    IsOpen (innerSublevel u θ) :=
  Complex.isOpen_innerSublevel hu.differentiableOn.continuousOn θ

/-- For a disk inner function `u` and threshold `1 ≤ θ`, the sublevel set `innerSublevel u θ`
coincides with the entire unit disk `ball (0 : ℂ) 1`. -/
theorem IsInnerFunction.innerSublevel_eq_ball_of_one_le {u : ℂ → ℂ} (hu : IsInnerFunction u)
    {θ : ℝ} (hθ : 1 ≤ θ) :
    innerSublevel u θ = ball (0 : ℂ) 1 := by
  ext z
  simp only [mem_innerSublevel_iff, and_iff_left_iff_imp]
  intro hz
  exact (hu.norm_lt_one hz).trans_le hθ

end SublevelDefs

/-! ### Simple Connectedness and Contractibility of Sublevel Components -/

section TopologicalComponents

/-- Every connected component of a sublevel set `innerSublevel u θ` of a function holomorphic on
`ball (0 : ℂ) 1` contains its filled hull (has no bounded complementary holes). -/
theorem filledHull_connectedComponentIn_innerSublevel_subset {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (θ : ℝ) (z : ℂ) :
    TauCeti.filledHull (connectedComponentIn (innerSublevel u θ) z) ⊆
      connectedComponentIn (innerSublevel u θ) z := by
  set Ω := innerSublevel u θ
  set Ω₀ := connectedComponentIn Ω z
  have hΩ_open : IsOpen Ω := isOpen_innerSublevel hu.continuousOn θ
  have hΩ₀_open : IsOpen Ω₀ := hΩ_open.connectedComponentIn
  intro a ha
  by_contra ha_not
  have ha_bdd : Bornology.IsBounded (connectedComponentIn Ω₀ᶜ a) :=
    TauCeti.mem_filledHull_iff.mp ha
  have hK_compact : IsCompact (connectedComponentIn Ω₀ᶜ a) :=
    Metric.isCompact_of_isClosed_isBounded hΩ₀_open.isClosed_compl.connectedComponentIn ha_bdd
  obtain ⟨V, hV_open, hKV, hV_compact, hV_disj⟩ :=
    hΩ₀_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hK_compact
  have hfrV_sub : frontier V ⊆ Ω₀ := fun w hw ↦ by
    by_contra hw0
    exact disjoint_left.mp hV_disj hw hw0
  have haV : a ∈ V := hKV (mem_connectedComponentIn ha_not)
  have hV_bdd : Bornology.IsBounded V := hV_compact.isBounded.subset subset_closure
  have hV_ne_univ : V ≠ univ := fun h ↦ NormedSpace.unbounded_univ ℝ ℂ (h ▸ hV_bdd)
  have hfrV_ne : (frontier V).Nonempty := nonempty_iff_ne_empty.mpr fun hfr ↦
    hV_ne_univ ((isClopen_iff_frontier_eq_empty.mpr hfr).eq_univ ⟨a, haV⟩)
  have hfrV_compact : IsCompact (frontier V) :=
    hV_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨w₀, hw₀_fr, hw₀_max⟩ :=
    hfrV_compact.exists_isMaxOn hfrV_ne continuous_norm.continuousOn
  have hw₀_lt : ‖w₀‖ < 1 :=
    mem_ball_zero_iff.mp (innerSublevel_subset_ball u θ (connectedComponentIn_subset Ω z
      (hfrV_sub hw₀_fr)))
  have hclV_ball : closure V ⊆ ball (0 : ℂ) 1 := fun w hw ↦ mem_ball_zero_iff.mpr <|
    (norm_le_of_forall_mem_frontier_norm_le hV_bdd differentiable_id.diffContOnCl
      (fun y hy ↦ hw₀_max hy) hw).trans_lt hw₀_lt
  obtain ⟨z₀, hz₀_fr, hz₀_max⟩ := hfrV_compact.exists_isMaxOn hfrV_ne
    (hu.continuousOn.mono (hfrV_sub.trans ((connectedComponentIn_subset Ω z).trans
      (innerSublevel_subset_ball u θ)))).norm
  have hz₀_lt : ‖u z₀‖ < θ :=
    (mem_innerSublevel_iff.mp (connectedComponentIn_subset Ω z (hfrV_sub hz₀_fr))).2
  have hu_diff_cl : DiffContOnCl ℂ u V :=
    ⟨hu.mono (subset_closure.trans hclV_ball), hu.continuousOn.mono hclV_ball⟩
  have hV_sub_Ω : V ⊆ Ω := fun w hw ↦ mem_innerSublevel_iff.mpr
    ⟨hclV_ball (subset_closure hw),
      (norm_le_of_forall_mem_frontier_norm_le hV_bdd hu_diff_cl (fun y hy ↦ hz₀_max hy)
        (subset_closure hw)).trans_lt hz₀_lt⟩
  set Va := connectedComponentIn V a
  have hVa_open : IsOpen Va := hV_open.connectedComponentIn
  have hVa_bdd : Bornology.IsBounded Va := hV_bdd.subset (connectedComponentIn_subset V a)
  have hVa_ne_univ : Va ≠ univ := fun h ↦ NormedSpace.unbounded_univ ℝ ℂ (h ▸ hVa_bdd)
  have hfrVa_ne : (frontier Va).Nonempty := nonempty_iff_ne_empty.mpr fun hfr ↦
    hVa_ne_univ
      ((isClopen_iff_frontier_eq_empty.mpr hfr).eq_univ ⟨a, mem_connectedComponentIn haV⟩)
  have hfrVa_sub : frontier Va ⊆ frontier V := fun x hx ↦ by
    refine ⟨closure_mono (connectedComponentIn_subset V a) hx.1, ?_⟩
    rw [hV_open.interior_eq]
    exact TauCeti.frontier_connectedComponentIn_subset_compl hV_open a hx
  obtain ⟨x, hx_fr⟩ := hfrVa_ne
  obtain ⟨y, hy_Ω₀, hy_Va⟩ :=
    mem_closure_iff.mp hx_fr.1 Ω₀ hΩ₀_open (hfrV_sub (hfrVa_sub hx_fr))
  have h_preconn : IsPreconnected (Va ∪ Ω₀) :=
    isPreconnected_connectedComponentIn.union' ⟨y, hy_Va, hy_Ω₀⟩
      isPreconnected_connectedComponentIn
  have h_sub_Ω : Va ∪ Ω₀ ⊆ Ω :=
    union_subset ((connectedComponentIn_subset V a).trans hV_sub_Ω)
      (connectedComponentIn_subset Ω z)
  have h_sub_Ω₀ : Va ∪ Ω₀ ⊆ Ω₀ := by
    have hΩ₀_eq : Ω₀ = connectedComponentIn Ω y := connectedComponentIn_eq hy_Ω₀
    exact (h_preconn.subset_connectedComponentIn (Or.inr hy_Ω₀) h_sub_Ω).trans hΩ₀_eq.ge
  exact ha_not (h_sub_Ω₀ (Or.inl (mem_connectedComponentIn haV)))

/-- Every connected component of a sublevel set `innerSublevel u θ` of a disk inner function `u`
contains its filled hull. -/
theorem IsInnerFunction.filledHull_connectedComponentIn_innerSublevel_subset
    {u : ℂ → ℂ} (hu : IsInnerFunction u) (θ : ℝ) (z : ℂ) :
    TauCeti.filledHull (connectedComponentIn (innerSublevel u θ) z) ⊆
      connectedComponentIn (innerSublevel u θ) z :=
  Complex.filledHull_connectedComponentIn_innerSublevel_subset hu.differentiableOn θ z

/-- Every connected component of `innerSublevel u θ` of a holomorphic function on `ball 0 1` is
simply connected. -/
theorem isSimplyConnected_connectedComponentIn_innerSublevel {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) {θ : ℝ} {z : ℂ} (hz : z ∈ innerSublevel u θ) :
    IsSimplyConnected (connectedComponentIn (innerSublevel u θ) z) :=
  TauCeti.isSimplyConnected_of_filledHull_subset
    (isOpen_innerSublevel hu.continuousOn θ).connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hz)
    (filledHull_connectedComponentIn_innerSublevel_subset hu θ z)

/-- Every connected component of `innerSublevel u θ` for a disk inner function `u` is simply
connected. -/
theorem IsInnerFunction.isSimplyConnected_connectedComponentIn_sublevel {u : ℂ → ℂ}
    (hu : IsInnerFunction u) {θ : ℝ} {z : ℂ} (hz : z ∈ innerSublevel u θ) :
    IsSimplyConnected (connectedComponentIn (innerSublevel u θ) z) :=
  Complex.isSimplyConnected_connectedComponentIn_innerSublevel hu.differentiableOn hz

/-- Every connected component of `innerSublevel u θ` of a holomorphic function on `ball 0 1` is a
contractible topological space (being homeomorphic to `ball (0 : ℂ) 1`). -/
theorem contractibleSpace_connectedComponentIn_innerSublevel {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) {θ : ℝ} {z : ℂ} (hz : z ∈ innerSublevel u θ) :
    ContractibleSpace (connectedComponentIn (innerSublevel u θ) z) := by
  have hsc := isSimplyConnected_connectedComponentIn_innerSublevel hu hz
  have hopen : IsOpen (connectedComponentIn (innerSublevel u θ) z) :=
    (isOpen_innerSublevel hu.continuousOn θ).connectedComponentIn
  have hball_c : ContractibleSpace (ball (0 : ℂ) 1) := Metric.contractibleSpace_ball one_pos
  have hball_sc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    SimplyConnectedSpace.ofContractible (ball (0 : ℂ) 1)
  obtain ⟨e⟩ := TauCeti.nonempty_homeomorph_of_isSimplyConnected hopen hsc isOpen_ball hball_sc
  exact e.contractibleSpace

/-- Every connected component of `innerSublevel u θ` for a disk inner function `u` is
contractible. -/
theorem IsInnerFunction.contractibleSpace_connectedComponentIn_sublevel {u : ℂ → ℂ}
    (hu : IsInnerFunction u) {θ : ℝ} {z : ℂ} (hz : z ∈ innerSublevel u θ) :
    ContractibleSpace (connectedComponentIn (innerSublevel u θ) z) :=
  Complex.contractibleSpace_connectedComponentIn_innerSublevel hu.differentiableOn hz

end TopologicalComponents

/-! ### Tsuji's Sublevel Infimum Theorem via Subharmonic Poisson Comparison -/

section SublevelInfimum

private lemma restrict_unitCircleMeasure_unitCircleSet :
    unitCircleMeasure.restrict unitCircleSet = unitCircleMeasure := by
  ext s hs
  rw [Measure.restrict_apply hs]
  exact measure_congr (ae_mem_unitCircleSet.mono fun x hx ↦ by simp [hx])

private lemma poissonKernel_harnack_le {w ξ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hξ : ξ ∈ unitCircleSet) :
    poissonKernel 0 w ξ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hξn : ‖ξ‖ = 1 := mem_unitCircleSet_iff.mp hξ
  rw [poissonKernel_def, sub_zero, sub_zero, hξn, one_pow]
  have hden_ge : 1 - ‖w‖ ≤ ‖ξ - w‖ := by
    have htri := norm_sub_norm_le ξ w
    rwa [hξn] at htri
  have hden_sq : (1 - ‖w‖) ^ 2 ≤ ‖ξ - w‖ ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hw1.le) hden_ge 2
  calc (1 - ‖w‖ ^ 2) / ‖ξ - w‖ ^ 2
      ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w])
          (sq_pos_of_pos (sub_pos.mpr hw1)) hden_sq
    _ = (1 + ‖w‖) / (1 - ‖w‖) := by
        have hne : 1 - ‖w‖ ≠ 0 := (sub_pos.mpr hw1).ne'
        field_simp [hne]; ring

private lemma subharmonicOn_comp_real_smul {v : ℂ → ℝ} (hv : TauCeti.SubharmonicOn v (ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    TauCeti.SubharmonicOn (fun w ↦ v ((r : ℂ) * w)) (ball (0 : ℂ) 1) := by
  have hmaps : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le]
    nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w, hr.1, hr.2]
  refine ⟨hv.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps, ?_⟩
  intro w hw
  have hfreq := hv.frequently_le_setAverage ((r : ℂ) * w) (hmaps hw)
  rw [Filter.frequently_iff]
  intro U hU
  have htend : Tendsto (fun ρ : ℝ ↦ ρ / r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_id.div_const r).mono_left nhdsWithin_le_nhds |>.trans_eq (by rw [zero_div]))
      (eventually_mem_nhdsWithin.mono fun ρ (hρ : 0 < ρ) ↦ div_pos hρ hr.1)
  obtain ⟨ρ, hρ_le, ⟨hρU, _⟩⟩ :=
    (hfreq.and_eventually (Filter.inter_mem (htend hU) eventually_mem_nhdsWithin)).exists
  refine ⟨ρ / r, hρU, ?_⟩
  let e := MeasurableEquiv.smul₀ (α := ℂ) r hr.1.ne'
  have he_map : (volume : Measure ℂ).map e = ENNReal.ofReal |(r ^ Module.finrank ℝ ℂ)⁻¹| •
      (volume : Measure ℂ) := Measure.map_addHaar_smul volume hr.1.ne'
  have ha0 : ENNReal.ofReal |(r ^ Module.finrank ℝ ℂ)⁻¹| ≠ 0 := by
    simp [hr.1.ne']
  have hpre : e ⁻¹' ball ((r : ℂ) * w) ρ = ball w (ρ / r) := by
    ext y
    change dist (r • y) ((r : ℂ) * w) < ρ ↔ dist y w < ρ / r
    rw [← Complex.real_smul, dist_smul₀, Real.norm_of_nonneg hr.1.le, lt_div_iff₀ hr.1, mul_comm]
  have havg := TauCeti.setAverage_comp_preimage_of_map_eq_smul he_map ha0 ENNReal.ofReal_ne_top v
    (ball ((r : ℂ) * w) ρ)
  rw [hpre] at havg
  have hfun : (fun x ↦ v (e x)) = fun x ↦ v ((r : ℂ) * x) := by
    funext x
    change v (r • x) = v ((r : ℂ) * x)
    rw [Complex.real_smul]
  rw [hfun] at havg
  simpa only [havg] using hρ_le

private lemma continuousOn_closedBall_piecewise_planarPoissonIntegral
    [DecidablePred (· ∈ ball (0 : ℂ) 1)] {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    ContinuousOn
      (fun w ↦ if w ∈ ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral g 0 1 w else g w)
      (closedBall (0 : ℂ) 1) := by
  let H : ℂ → ℝ := fun w ↦
    if w ∈ ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral g 0 1 w else g w
  have hg_sph : ContinuousOn g (sphere (0 : ℂ) |1|) := by
    simpa [abs_one] using hg.mono sphere_subset_closedBall
  have hharm := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_sph.circleIntegrable'
  rw [← ball_union_sphere]
  intro w hw
  rcases hw with hw | hw
  · have hP : ContinuousAt (TauCeti.planarPoissonIntegral g 0 1) w :=
      (hharm w (by simpa [abs_one, mem_sphere_zero_iff_norm] using
        (mem_ball_zero_iff.mp hw).ne)).1.continuousAt
    have heq : H =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hy h
    exact (hP.congr heq.symm).continuousWithinAt
  · have hHw : H w = g w :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (sphere_disjoint_ball.notMem_of_mem_left hw)
    refine continuousWithinAt_union.mpr ⟨?_, ?_⟩
    · change Tendsto H (𝓝[ball (0 : ℂ) 1] w) (𝓝 (H w))
      rw [hHw]
      have ht :
          Tendsto (TauCeti.planarPoissonIntegral g 0 1) (𝓝[ball (0 : ℂ) 1] w) (𝓝 (g w)) := by
        simpa [abs_one] using
          TauCeti.tendsto_planarPoissonIntegral hg_sph (by simpa [abs_one] using hw)
      have heq : H =ᶠ[𝓝[ball (0 : ℂ) 1] w] TauCeti.planarPoissonIntegral g 0 1 :=
        eventually_mem_nhdsWithin.mono fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact ht.congr' heq.symm
    · have heq : H =ᶠ[𝓝[sphere (0 : ℂ) 1] w] g :=
        eventually_mem_nhdsWithin.mono fun y hy ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (sphere_disjoint_ball.notMem_of_mem_left hy)
      exact (hg.mono sphere_subset_closedBall w hw).congr_of_eventuallyEq heq hHw

/-- **Tsuji's sublevel infimum theorem**: if `u` is a disk inner function and `θ ∈ (0, 1)`, then
on every nonempty connected component `Ω₀` of `innerSublevel u θ`, `‖u‖` has infimum `0`:
`sInf ((fun w ↦ ‖u w‖) '' Ω₀) = 0`. -/
theorem IsInnerFunction.sInf_norm_image_connectedComponentIn_sublevel_eq_zero
    {u : ℂ → ℂ} (hu : IsInnerFunction u) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ innerSublevel u θ) :
    sInf ((fun w ↦ ‖u w‖) '' connectedComponentIn (innerSublevel u θ) z) = 0 := by
  classical
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  set Ω := innerSublevel u θ
  set Ω₀ := connectedComponentIn Ω z
  set S : Set ℝ := (fun w ↦ ‖u w‖) '' Ω₀
  have hS_ne : S.Nonempty := ⟨‖u z‖, z, mem_connectedComponentIn hz, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _⟩
  have hc_nonneg : 0 ≤ sInf S := le_csInf hS_ne (by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _)
  by_contra hne
  have hc_pos : 0 < sInf S := lt_of_le_of_ne hc_nonneg (Ne.symm hne)
  set c := sInf S
  have hc_le : ∀ w ∈ Ω₀, c ≤ ‖u w‖ := fun w hw ↦ csInf_le hS_bdd ⟨w, hw, rfl⟩
  have hc_lt_θ : c < θ :=
    (csInf_le hS_bdd ⟨z, mem_connectedComponentIn hz, rfl⟩).trans_lt
      (mem_innerSublevel_iff.mp hz).2
  have hΩ_open : IsOpen Ω := hu.isOpen_innerSublevel θ
  have hΩ₀_open : IsOpen Ω₀ := hΩ_open.connectedComponentIn
  let v₀ : ℂ → ℝ := fun w ↦ if w ∈ Ω₀ then Real.log (θ / ‖u w‖) else 0
  have hv₀_nonneg : ∀ w, 0 ≤ v₀ w := fun w ↦ by
    dsimp only [v₀]
    split_ifs with hw
    · have hw_lt : ‖u w‖ < θ := (mem_innerSublevel_iff.mp (connectedComponentIn_subset Ω z hw)).2
      have hpos : 0 < ‖u w‖ := hc_pos.trans_le (hc_le w hw)
      exact Real.log_nonneg ((one_le_div hpos).mpr hw_lt.le)
    · exact le_rfl
  have hv₀_le : ∀ w, v₀ w ≤ Real.log (θ / c) := fun w ↦ by
    dsimp only [v₀]
    split_ifs with hw
    · have hpos : 0 < ‖u w‖ := hc_pos.trans_le (hc_le w hw)
      exact Real.log_le_log (div_pos hθ.1 hpos) (div_le_div_of_nonneg_left hθ.1.le hc_pos
        (hc_le w hw))
    · exact Real.log_nonneg ((one_le_div hc_pos).mpr hc_lt_θ.le)
  have hfr_norm : ∀ w ∈ frontier Ω₀, w ∈ ball (0 : ℂ) 1 → ‖u w‖ = θ := fun w hw_fr hw_ball ↦ by
    have hw_not_Ω : w ∉ Ω := TauCeti.frontier_connectedComponentIn_subset_compl hΩ_open z hw_fr
    have hw_ge : θ ≤ ‖u w‖ := by
      by_contra hlt
      exact hw_not_Ω ⟨hw_ball, not_le.mp hlt⟩
    have hw_le : ‖u w‖ ≤ θ := by
      have hcont : ContinuousAt (fun y ↦ ‖u y‖) w :=
        (hu.differentiableOn.continuousOn.norm).continuousAt (isOpen_ball.mem_nhds hw_ball)
      have hne_bot : (𝓝[Ω₀] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw_fr.1
      exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun y hy ↦
          (mem_innerSublevel_iff.mp (connectedComponentIn_subset Ω z hy)).2.le)
    exact le_antisymm hw_le hw_ge
  have hv₀_contAt : ∀ w ∈ ball (0 : ℂ) 1, ContinuousAt v₀ w := fun w hw_ball ↦ by
    by_cases hw_Ω₀ : w ∈ Ω₀
    · have hcont : ContinuousAt (fun y ↦ Real.log (θ / ‖u y‖)) w := by
        have hu_c : ContinuousAt u w :=
          hu.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_ball)
        have hdiv : θ / ‖u w‖ ≠ 0 :=
          div_ne_zero hθ.1.ne' (hc_pos.trans_le (hc_le w hw_Ω₀)).ne'
        have hdiv_c : ContinuousAt (fun y ↦ θ / ‖u y‖) w :=
          continuousAt_const.div hu_c.norm (hc_pos.trans_le (hc_le w hw_Ω₀)).ne'
        exact ContinuousAt.comp (f := fun y : ℂ ↦ θ / ‖u y‖)
          (Real.continuousAt_log hdiv) hdiv_c
      have heq : v₀ =ᶠ[𝓝 w] fun y ↦ Real.log (θ / ‖u y‖) :=
        eventually_of_mem (hΩ₀_open.mem_nhds hw_Ω₀) fun y hy ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact hcont.congr heq.symm
    · by_cases hw_cl : w ∈ closure Ω₀
      · have hw_fr : w ∈ frontier Ω₀ := ⟨hw_cl, by rwa [hΩ₀_open.interior_eq]⟩
        have hw_norm : ‖u w‖ = θ := hfr_norm w hw_fr hw_ball
        have hv₀_w : v₀ w = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hw_Ω₀
        have hu_c : ContinuousAt u w :=
          hu.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_ball)
        have hlog_lim : Tendsto (fun y ↦ |Real.log (θ / ‖u y‖)|) (𝓝 w) (𝓝 0) := by
          have hdiv : θ / ‖u w‖ ≠ 0 := by rw [hw_norm]; exact div_ne_zero hθ.1.ne' hθ.1.ne'
          have hdiv_c : ContinuousAt (fun y ↦ θ / ‖u y‖) w :=
            continuousAt_const.div hu_c.norm (by rw [hw_norm]; exact hθ.1.ne')
          have hc : ContinuousAt (fun y ↦ |Real.log (θ / ‖u y‖)|) w :=
            (ContinuousAt.comp (f := fun y : ℂ ↦ θ / ‖u y‖)
              (Real.continuousAt_log hdiv) hdiv_c).abs
          simpa [hw_norm, div_self hθ.1.ne'] using hc.tendsto
        rw [ContinuousAt, hv₀_w]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlog_lim hv₀_nonneg
          fun y ↦ ?_
        dsimp only [v₀]
        split_ifs
        · exact le_abs_self _
        · exact abs_nonneg _
      · have heq : v₀ =ᶠ[𝓝 w] 0 :=
          eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hw_cl) fun y hy ↦
            ite_eq_right_iff.mpr fun hy₀ ↦ absurd (subset_closure hy₀) hy
        exact continuousAt_const.congr heq.symm
  have hv₀_cont : ContinuousOn v₀ (ball (0 : ℂ) 1) :=
    fun w hw ↦ (hv₀_contAt w hw).continuousWithinAt
  have hv₀_sub : TauCeti.SubharmonicOn v₀ (ball (0 : ℂ) 1) := by
    refine ⟨hv₀_cont, fun w hw_ball ↦ ?_⟩
    by_cases hw_Ω₀ : w ∈ Ω₀
    · have hu_an : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1) :=
        hu.differentiableOn.analyticOnNhd isOpen_ball
      have hharm : HarmonicOnNhd v₀ Ω₀ := fun y hy ↦ by
        have hy_ball : y ∈ ball (0 : ℂ) 1 :=
          innerSublevel_subset_ball u θ (connectedComponentIn_subset Ω z hy)
        have huy_ne : u y ≠ 0 := norm_pos_iff.mp (hc_pos.trans_le (hc_le y hy))
        have h_at : HarmonicAt (fun x ↦ Real.log θ - Real.log ‖u x‖) y :=
          (harmonicAt_const (Real.log θ)).sub ((hu_an y hy_ball).harmonicAt_log_norm huy_ne)
        have heq : v₀ =ᶠ[𝓝 y] fun x ↦ Real.log θ - Real.log ‖u x‖ :=
          eventually_of_mem (hΩ₀_open.mem_nhds hy) fun x hx ↦ by
            have hux_pos : 0 < ‖u x‖ := hc_pos.trans_le (hc_le x hx)
            dsimp only [v₀]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Real.log_div hθ.1.ne' hux_pos.ne']
        exact (harmonicAt_congr_nhds heq).mpr h_at
      obtain ⟨ε, hε, hε_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hΩ₀_open.mem_nhds hw_Ω₀)
      have h_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
      refine Filter.Frequently.mono (Filter.Eventually.frequently h_ev) fun ρ hρ ↦ ?_
      rw [(hharm.mono ((closedBall_subset_closedBall hρ.2.le).trans hε_sub)).setAverage_ball_eq
        hρ.1]
    · have h_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
      refine Filter.Frequently.mono (Filter.Eventually.frequently h_ev) fun ρ _ ↦ ?_
      change v₀ w ≤ ⨍ y, v₀ y ∂(volume.restrict (ball w ρ))
      dsimp only [v₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_Ω₀]
      exact average_nonneg hv₀_nonneg
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_mem : ∀ n : ℕ, rseq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨by dsimp [rseq]; linarith, sub_lt_self 1 (by positivity)⟩
  have hrseq_tend : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto rseq atTop (𝓝 (1 - 0)) := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
      (Eventually.of_forall fun n ↦ (hrseq_mem n).2)
  have h_ineq : ∀ n : ℕ, v₀ ((rseq n : ℂ) * z) ≤
      ∫ ξ, poissonKernel 0 z ξ * v₀ ((rseq n : ℂ) * ξ) ∂unitCircleMeasure := fun n ↦ by
    let vr : ℂ → ℝ := fun w ↦ v₀ ((rseq n : ℂ) * w)
    let H : ℂ → ℝ := fun w ↦
      if w ∈ ball (0 : ℂ) 1 then TauCeti.planarPoissonIntegral vr 0 1 w else vr w
    have hm_cont : ContinuousOn (fun w : ℂ ↦ (rseq n : ℂ) * w) (closedBall (0 : ℂ) 1) :=
      (continuous_const.mul continuous_id).continuousOn
    have hvr_cont : ContinuousOn vr (closedBall (0 : ℂ) 1) :=
      hv₀_cont.comp hm_cont fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hrseq_mem n).1.le]
        nlinarith [mem_closedBall_zero_iff.mp hw, (hrseq_mem n).1, (hrseq_mem n).2, norm_nonneg w]
    have hvr_sub := subharmonicOn_comp_real_smul hv₀_sub (hrseq_mem n)
    have hH_harm : HarmonicOnNhd H (ball (0 : ℂ) 1) := by
      have hvr_sph : ContinuousOn vr (sphere (0 : ℂ) |1|) := by
        simpa [abs_one] using hvr_cont.mono sphere_subset_closedBall
      have hP := TauCeti.harmonicOnNhd_planarPoissonIntegral hvr_sph.circleIntegrable'
      intro w hw
      have heq : H =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral vr 0 1 :=
        eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact (harmonicAt_congr_nhds heq).mpr
        (hP w (by simpa [abs_one, mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hw).ne))
    have hH_cont := continuousOn_closedBall_piecewise_planarPoissonIntegral hvr_cont
    have hz_ball : z ∈ ball (0 : ℂ) 1 := innerSublevel_subset_ball u θ hz
    have hle := hvr_sub.le_of_le_sphere hvr_cont hH_harm hH_cont (fun w hw ↦ by
      dsimp only [H]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (sphere_disjoint_ball.notMem_of_mem_left hw)])
      z (ball_subset_closedBall hz_ball)
    have hHz : H z = TauCeti.planarPoissonIntegral vr 0 1 z :=
      ite_eq_left_iff.mpr fun h ↦ absurd hz_ball h
    rw [hHz, TauCeti.planarPoissonIntegral_def,
      ← integral_unitCircleMeasure_eq_circleAverage] at hle
    exact hle
  have hz_ball : z ∈ ball (0 : ℂ) 1 := innerSublevel_subset_ball u θ hz
  have hlim_L : Tendsto (fun n : ℕ ↦ v₀ ((rseq n : ℂ) * z)) atTop (𝓝 (v₀ z)) := by
    have hpath : Tendsto (fun n : ℕ ↦ (rseq n : ℂ) * z) atTop (𝓝 z) := by
      have h1 := hrseq_tend.mono_right nhdsWithin_le_nhds
      simpa using (continuous_ofReal.continuousAt.tendsto.comp h1).mul_const z
    exact (hv₀_contAt z hz_ball).tendsto.comp hpath
  have hlim_R : Tendsto (fun n : ℕ ↦
      ∫ ξ, poissonKernel 0 z ξ * v₀ ((rseq n : ℂ) * ξ) ∂unitCircleMeasure) atTop (𝓝 0) := by
    have hbound_int : Integrable
        (fun _ : ℂ ↦ ((1 + ‖z‖) / (1 - ‖z‖)) * Real.log (θ / c)) unitCircleMeasure :=
      integrable_const _
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun ξ ↦ poissonKernel 0 z ξ * v₀ ((rseq n : ℂ) * ξ)) unitCircleMeasure := fun n ↦ by
      have hK := TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := unitCircleSet)
        fun h ↦ (mem_ball_zero_iff.mp hz_ball).ne (mem_unitCircleSet_iff.mp h)
      have hm_cont : ContinuousOn (fun ξ : ℂ ↦ (rseq n : ℂ) * ξ) unitCircleSet :=
        (continuous_const.mul continuous_id).continuousOn
      have hv_c : ContinuousOn (fun ξ : ℂ ↦ v₀ ((rseq n : ℂ) * ξ)) unitCircleSet :=
        hv₀_cont.comp hm_cont fun ξ hξ ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hrseq_mem n).1.le,
            mem_unitCircleSet_iff.mp hξ, mul_one]
          exact (hrseq_mem n).2
      exact restrict_unitCircleMeasure_unitCircleSet ▸
        ((hK.mul hv_c).aestronglyMeasurable measurableSet_unitCircleSet)
    have hbd : ∀ n : ℕ, ∀ᵐ ξ ∂unitCircleMeasure,
        ‖poissonKernel 0 z ξ * v₀ ((rseq n : ℂ) * ξ)‖ ≤
          ((1 + ‖z‖) / (1 - ‖z‖)) * Real.log (θ / c) := fun n ↦ by
      filter_upwards [ae_mem_unitCircleSet] with ξ hξ
      have hKnn : 0 ≤ poissonKernel 0 z ξ := TauCeti.poissonKernel_nonneg (by
        rw [sub_zero, sub_zero, mem_unitCircleSet_iff.mp hξ]
        exact (mem_ball_zero_iff.mp hz_ball).le)
      rw [norm_mul, Real.norm_of_nonneg hKnn,
        Real.norm_of_nonneg (hv₀_nonneg ((rseq n : ℂ) * ξ))]
      exact mul_le_mul (poissonKernel_harnack_le hz_ball hξ) (hv₀_le ((rseq n : ℂ) * ξ))
        (hv₀_nonneg ((rseq n : ℂ) * ξ))
        (div_nonneg (by linarith [norm_nonneg z])
          (sub_nonneg.mpr (mem_ball_zero_iff.mp hz_ball).le))
    have hlim_ae : ∀ᵐ ξ ∂unitCircleMeasure,
        Tendsto (fun n : ℕ ↦ poissonKernel 0 z ξ * v₀ ((rseq n : ℂ) * ξ)) atTop (𝓝 0) := by
      filter_upwards [hu.ae_tendsto_innerRadialMap, hu.ae_norm_innerRadialMap_eq_one] with
        ξ hrad hnorm
      have htend : Tendsto (fun n : ℕ ↦ ‖u ((rseq n : ℂ) * ξ)‖) atTop (𝓝 1) := by
        simpa [hnorm] using (hrad.comp hrseq_tend).norm
      have hev : ∀ᶠ n : ℕ in atTop, θ < ‖u ((rseq n : ℂ) * ξ)‖ :=
        htend.eventually (Ioi_mem_nhds hθ.2)
      have hev0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) = poissonKernel 0 z ξ * v₀ ((rseq n : ℂ) * ξ) :=
        Filter.Eventually.mono hev fun n hn ↦ by
          have hnot : (rseq n : ℂ) * ξ ∉ Ω₀ := fun hmem ↦
            hn.not_ge (mem_innerSublevel_iff.mp (connectedComponentIn_subset Ω z hmem)).2.le
          dsimp only [v₀]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
      exact tendsto_const_nhds.congr' hev0
    simpa using tendsto_integral_of_dominated_convergence _ hmeas hbound_int hbd hlim_ae
  have hv₀_le_zero : v₀ z ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall h_ineq)
  have hz_Ω₀ : z ∈ Ω₀ := mem_connectedComponentIn hz
  have hv₀_pos : 0 < v₀ z := by
    dsimp only [v₀]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hz_Ω₀ h]
    have hpos : 0 < ‖u z‖ := hc_pos.trans_le (hc_le z hz_Ω₀)
    exact Real.log_pos ((one_lt_div hpos).mpr (mem_innerSublevel_iff.mp hz).2)
  linarith

/-- If a connected component `Ω₀` of `innerSublevel u θ` (`θ ∈ (0, 1)`) for a disk inner function
`u` has closure strictly inside `ball (0 : ℂ) 1`, then `u` vanishes at some point of `Ω₀`. -/
theorem IsInnerFunction.exists_eq_zero_of_closure_connectedComponentIn_sublevel_subset
    {u : ℂ → ℂ} (hu : IsInnerFunction u) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ innerSublevel u θ)
    (hcl : closure (connectedComponentIn (innerSublevel u θ) z) ⊆ ball (0 : ℂ) 1) :
    ∃ w ∈ connectedComponentIn (innerSublevel u θ) z, u w = 0 := by
  set Ω := innerSublevel u θ
  set Ω₀ := connectedComponentIn Ω z
  have hΩ_open : IsOpen Ω := hu.isOpen_innerSublevel θ
  have hΩ₀_open : IsOpen Ω₀ := hΩ_open.connectedComponentIn
  have hΩ₀_ne : Ω₀.Nonempty := ⟨z, mem_connectedComponentIn hz⟩
  have hcl_compact : IsCompact (closure Ω₀) :=
    (isBounded_ball.subset ((connectedComponentIn_subset Ω z).trans
      (innerSublevel_subset_ball u θ))).isCompact_closure
  obtain ⟨w, hw_cl, hw_min⟩ :=
    hcl_compact.exists_isMinOn hΩ₀_ne.closure (hu.differentiableOn.continuousOn.mono hcl).norm
  have hw_norm_zero : ‖u w‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hle_sInf : ‖u w‖ ≤ sInf ((fun y ↦ ‖u y‖) '' Ω₀) := by
      refine le_csInf ⟨‖u z‖, z, mem_connectedComponentIn hz, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hw_min (subset_closure hy)
    rw [hu.sInf_norm_image_connectedComponentIn_sublevel_eq_zero hθ hz] at hle_sInf
    linarith
  have hw_mem : w ∈ Ω₀ := by
    by_contra hw_not
    have hw_fr : w ∈ frontier Ω₀ := ⟨hw_cl, by rwa [hΩ₀_open.interior_eq]⟩
    have hw_not_Ω : w ∉ Ω := TauCeti.frontier_connectedComponentIn_subset_compl hΩ_open z hw_fr
    exact hw_not_Ω ⟨hcl hw_cl, by rw [hw_norm_zero]; exact hθ.1⟩
  exact ⟨w, hw_mem, norm_eq_zero.mp hw_norm_zero⟩

end SublevelInfimum

/-! ### Singular Homology of Inner Sublevel Sets -/

section SublevelHomology

universe u

/-- For any holomorphic function `u` on `ball (0 : ℂ) 1`, any `θ : ℝ`, any ring `F : Type u`,
and every `k : ℕ`, the `(k + 1)`-st singular homology of `innerSublevel u θ` with coefficients in
`F` vanishes. -/
theorem isZero_singularHomologyFunctor_innerSublevel_succ {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1)) (θ : ℝ) (F : Type u) [Ring F] (k : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} F) (k + 1)).obj
      (ModuleCat.of F F)).obj (TopCat.of (innerSublevel u θ))) := by
  set Ω := innerSublevel u θ
  have hΩ_open : IsOpen Ω := isOpen_innerSublevel hu.continuousOn θ
  have : LocallyConnectedSpace Ω := hΩ_open.locallyConnectedSpace
  let X : ConnectedComponents Ω → TopCat.{0} :=
    fun C ↦ TopCat.of (ConnectedComponents.mk ⁻¹' {C} : Set Ω)
  have hX_contract : ∀ C : ConnectedComponents Ω, ContractibleSpace (X C) := fun C ↦ by
    obtain ⟨z₀, rfl⟩ := ConnectedComponents.surjective_coe C
    have hpre : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z₀} : Set Ω) =
        connectedComponent z₀ := connectedComponents_preimage_singleton
    have hcomp_eq : (Subtype.val : Ω → ℂ) '' connectedComponent z₀ =
        connectedComponentIn Ω z₀.1 := (connectedComponentIn_eq_image z₀.2).symm
    have hhomeo : (X (ConnectedComponents.mk z₀)) ≃ₜ
        connectedComponentIn Ω z₀.1 :=
      (Homeomorph.setCongr hpre).trans
        ((Topology.IsEmbedding.subtypeVal.homeomorphImage (connectedComponent z₀)).trans
          (Homeomorph.setCongr hcomp_eq))
    have : ContractibleSpace (connectedComponentIn Ω z₀.1) :=
      contractibleSpace_connectedComponentIn_innerSublevel hu z₀.2
    exact hhomeo.contractibleSpace
  have hSigma_homeo : (Σ C : ConnectedComponents Ω, X C) ≃ₜ Ω :=
    TauCeti.connectedComponentsSigmaHomeomorph
  have hSigma_iso : TopCat.of (Σ C : ConnectedComponents Ω, X C) ≅ TopCat.of Ω :=
    TopCat.isoOfHomeo hSigma_homeo
  have : HasExactColimitsOfShape (Discrete (ConnectedComponents Ω)) (ModuleCat.{u} F) :=
    HasExactColimitsOfShape.of_domain_equivalence (ModuleCat.{u} F)
      (Discrete.equivalence Equiv.ulift :
        Discrete (ULift.{u} (ConnectedComponents Ω)) ≌ _)
  have hcol := TauCeti.isColimitCofanSingularHomology
    X (ModuleCat.{u} F) (ModuleCat.of F F) (k + 1)
  have hzero_summands : ∀ C : ConnectedComponents Ω,
      IsZero (((singularHomologyFunctor (ModuleCat.{u} F) (k + 1)).obj
        (ModuleCat.of F F)).obj (X C)) := fun C ↦ by
    have : ContractibleSpace (X C) := hX_contract C
    exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of F F) (X C) (Nat.succ_ne_zero k)
  have hzero_sigma : IsZero (((singularHomologyFunctor (ModuleCat.{u} F) (k + 1)).obj
      (ModuleCat.of F F)).obj (TopCat.of (Σ C : ConnectedComponents Ω, X C))) :=
    hcol.isZero_pt (Functor.isZero _ fun ⟨C⟩ ↦ hzero_summands C)
  exact hzero_sigma.of_iso
    (((singularHomologyFunctor (ModuleCat.{u} F) (k + 1)).obj (ModuleCat.of F F)).mapIso
      hSigma_iso).symm

/-- For any disk inner function `u`, any `θ : ℝ`, any ring `F : Type u`, and every `k : ℕ`, the
`(k + 1)`-st singular homology of `innerSublevel u θ` with coefficients in `F` vanishes. -/
theorem IsInnerFunction.isZero_singularHomologyFunctor_sublevel_succ {u : ℂ → ℂ}
    (hu : IsInnerFunction u) (θ : ℝ) (F : Type u) [Ring F] (k : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} F) (k + 1)).obj
      (ModuleCat.of F F)).obj (TopCat.of (innerSublevel u θ))) :=
  Complex.isZero_singularHomologyFunctor_innerSublevel_succ hu.differentiableOn θ F k

/-- For any continuous `u` on `ball (0 : ℂ) 1`, any `θ : ℝ`, and any ring `F : Type u`, the
zeroth singular homology of `innerSublevel u θ` with coefficients in `F` is isomorphic to the
coproduct of copies of `F` indexed by `ConnectedComponents (innerSublevel u θ)`. -/
def singularHomologyZeroIsoInnerSublevel {u : ℂ → ℂ}
    (hu : ContinuousOn u (ball (0 : ℂ) 1)) (θ : ℝ) (F : Type u) [Ring F] :
    ((singularHomologyFunctor (ModuleCat.{u} F) 0).obj (ModuleCat.of F F)).obj
      (TopCat.of (innerSublevel u θ)) ≅
      ∐ fun _ : ConnectedComponents (innerSublevel u θ) ↦ ModuleCat.of F F :=
  have : LocallyPathConnectedSpace (innerSublevel u θ) :=
    (isOpen_innerSublevel hu θ).locallyPathConnectedSpace
  TopCat.singularHomology₀Iso (TopCat.of (innerSublevel u θ)) (ModuleCat.of F F) ≪≫
    (sigmaConst.obj (ModuleCat.of F F)).mapIso
      (connectedComponentsEquivZerothHomotopy (X := innerSublevel u θ)).symm.toIso

/-- For any disk inner function `u`, any `θ : ℝ`, and any ring `F : Type u`, the zeroth singular
homology of `innerSublevel u θ` with coefficients in `F` is isomorphic to the coproduct of copies
of `F` indexed by `ConnectedComponents (innerSublevel u θ)`. -/
def IsInnerFunction.singularHomologyZeroIsoSublevel {u : ℂ → ℂ}
    (hu : IsInnerFunction u) (θ : ℝ) (F : Type u) [Ring F] :
    ((singularHomologyFunctor (ModuleCat.{u} F) 0).obj (ModuleCat.of F F)).obj
      (TopCat.of (innerSublevel u θ)) ≅
      ∐ fun _ : ConnectedComponents (innerSublevel u θ) ↦ ModuleCat.of F F :=
  Complex.singularHomologyZeroIsoInnerSublevel hu.differentiableOn.continuousOn θ F

end SublevelHomology

/-! ### Non-Vacuous Concrete Witnesses -/

section SublevelWitnesses

/-- Sublevel set of the identity inner function `id : ℂ → ℂ` at threshold `θ`. -/
theorem innerSublevel_id (θ : ℝ) :
    innerSublevel (id : ℂ → ℂ) θ = ball (0 : ℂ) (min 1 θ) := by
  ext z
  simp [mem_innerSublevel_iff, lt_min_iff]

/-- For `θ ∈ (0, 1)`, the sublevel `innerSublevel id θ` is the single connected disk `ball 0 θ`
containing `0`, where `id 0 = 0`. -/
theorem connectedComponentIn_innerSublevel_id {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    connectedComponentIn (innerSublevel (id : ℂ → ℂ) θ) 0 = ball (0 : ℂ) θ := by
  rw [innerSublevel_id, min_eq_right hθ.2.le]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    ((convex_ball (0 : ℂ) θ).isPreconnected.subset_connectedComponentIn (mem_ball_self hθ.1)
      subset_rfl)

/-- For `1 ≤ n` and `θ ∈ (0, 1)`, the sublevel set of `z ↦ z ^ n` is `ball 0 (θ ^ (1 / n))`. -/
theorem innerSublevel_pow {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    innerSublevel (fun z : ℂ ↦ z ^ n) θ = ball (0 : ℂ) (θ ^ ((n : ℝ)⁻¹)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrad_lt : θ ^ ((n : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one hθ.1.le hθ.2 (inv_pos.mpr hn_pos)
  ext z
  simp only [mem_innerSublevel_iff, mem_ball_zero_iff, norm_pow]
  constructor
  · intro ⟨_, hz_pow⟩
    calc ‖z‖ = (‖z‖ ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) := by
          rw [← Real.rpow_mul (norm_nonneg z), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
      _ < θ ^ ((n : ℝ)⁻¹) := by
          rw [Real.rpow_natCast]
          exact Real.rpow_lt_rpow (pow_nonneg (norm_nonneg z) n) hz_pow (inv_pos.mpr hn_pos)
  · intro hz
    refine ⟨hz.trans hrad_lt, ?_⟩
    calc ‖z‖ ^ n < (θ ^ ((n : ℝ)⁻¹)) ^ n := pow_lt_pow_left₀ hz (norm_nonneg z) (by omega)
      _ = θ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.1.le, inv_mul_cancel₀ hn_pos.ne',
            Real.rpow_one]

/-- For `1 ≤ n` and `θ ∈ (0, 1)`, the connected component of `0` in
`innerSublevel (fun z ↦ z ^ n) θ` is `ball 0 (θ ^ (1 / n))`, whose closure stays in `ball 0 1`. -/
theorem connectedComponentIn_innerSublevel_pow {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    connectedComponentIn (innerSublevel (fun z : ℂ ↦ z ^ n) θ) 0 =
      ball (0 : ℂ) (θ ^ ((n : ℝ)⁻¹)) := by
  rw [innerSublevel_pow hn hθ]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    ((convex_ball (0 : ℂ) _).isPreconnected.subset_connectedComponentIn
      (mem_ball_self (Real.rpow_pos_of_pos hθ.1 _)) subset_rfl)

/-- For every positive threshold `0 < θ`, the sublevel set `innerSublevel atomicSingularInner θ`
of `Complex.atomicSingularInner` is nonempty. -/
theorem nonempty_innerSublevel_atomicSingular {θ : ℝ} (hθ : 0 < θ) :
    (innerSublevel atomicSingularInner θ).Nonempty := by
  let B : ℝ := max 1 (1 - Real.log θ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBlog : 1 - Real.log θ ≤ B := le_max_right _ _
  have hBpos : 0 < B + 1 := by linarith
  let t : ℝ := 1 - 1 / (B + 1)
  have ht_pos : 0 < t := by
    have : 1 / (B + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [t]; linarith
  have ht_lt : t < 1 := sub_lt_self 1 (by positivity)
  refine ⟨(t : ℂ), ?_⟩
  rw [mem_innerSublevel_iff, mem_ball_zero_iff, Complex.norm_of_nonneg ht_pos.le,
    atomicSingularInner_def, Complex.norm_exp]
  refine ⟨ht_lt, ?_⟩
  have hre : (((t : ℂ) + 1) / ((t : ℂ) - 1)).re = (t + 1) / (t - 1) := by
    have : ((t : ℂ) + 1) / ((t : ℂ) - 1) = (((t + 1) / (t - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre, ← Real.exp_log hθ, Real.exp_lt_exp]
  have ht_sub : t - 1 = -(1 / (B + 1)) := by dsimp [t]; ring
  have ht_mul : (t + 1) / (1 / (B + 1)) = 2 * B + 1 := by
    dsimp [t]
    field_simp [hBpos.ne']
    ring
  rw [ht_sub, div_neg, ht_mul]
  linarith

/-- No connected component of `innerSublevel atomicSingularInner θ` (`θ ∈ (0, 1)`) has closure
contained in `ball (0 : ℂ) 1`, witnessing that `Complex.atomicSingularInner` has no zeros while
attaining infimum `0` on every sublevel component. -/
theorem not_closure_connectedComponentIn_innerSublevel_atomicSingular_subset
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {z : ℂ} (hz : z ∈ innerSublevel atomicSingularInner θ) :
    ¬ closure (connectedComponentIn (innerSublevel atomicSingularInner θ) z) ⊆
      ball (0 : ℂ) 1 := by
  intro hcl
  obtain ⟨w, _, hw0⟩ :=
    isInnerFunction_atomicSingular.exists_eq_zero_of_closure_connectedComponentIn_sublevel_subset
      hθ hz hcl
  rw [atomicSingularInner_def] at hw0
  exact Complex.exp_ne_zero _ hw0

end SublevelWitnesses

end Complex
