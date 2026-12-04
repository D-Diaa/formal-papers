/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimality
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Basic

import PaperLib.Analysis.AnalyticOMinimality.AnalyticPowerField
import PaperLib.Analysis.AnalyticOMinimality.DefinableMap
import PaperLib.Geometry.RealAnalytic.SemianalyticMap
import PaperLib.Optimization.VariationalAnalysis.AnalyticComparisonKL
import PaperLib.Optimization.VariationalAnalysis.DefinableEReal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Subanalytic Sets and Nonsmooth Subanalytic Łojasiewicz Inequalities

Defines subanalytic sets (`PaperLib.Optimization.VariationalAnalysis.SubanalyticAt` and
`PaperLib.Optimization.VariationalAnalysis.IsSubanalytic`) as local coordinate projections of
bounded `TauCeti.IsSemianalytic` sets, proves that bounded subanalytic sets pull back to sets
definable in $\mathbb{R}_{\mathrm{an}}$, and deduces the Bierstone–Milman compact comparison
Łojasiewicz inequality and the Bolte–Daniilidis–Lewis nonsmooth subanalytic limiting-subdifferential
Łojasiewicz inequality under standard Lean axioms.

## Main definitions

* `PaperLib.Optimization.VariationalAnalysis.SubanalyticAt`: local subanalyticity of `s ⊆ E` at
  `x : E` via bounded `TauCeti.IsSemianalytic` lifts in `E × (Fin m → ℝ)`.
* `PaperLib.Optimization.VariationalAnalysis.IsSubanalytic`: global subanalyticity (`∀ x, ...`).

## Main results

Inside `PaperLib.Optimization.VariationalAnalysis`:

* `subanalyticAt_iff`, `isSubanalytic_iff`, `IsSubanalytic.subanalyticAt`,
  `SubanalyticAt.congr_nhds`, `subanalyticAt_empty`, `isSubanalytic_empty`,
  `SubanalyticAt.inter`, `IsSubanalytic.inter`, `IsSubanalytic.of_isSemianalytic`,
  `isSubanalytic_graphOn_closedBall_of_analyticOn`,
  `isSubanalytic_closedBall_indicator_graph_of_analyticOn`,
  `isDefinable_restrictedAnalytic_of_isBounded_isSubanalytic`:
  closure properties, analytic closed-ball graphs, and the bounded $\mathbb{R}_{\mathrm{an}}$
  definability bridge.
* `exists_abs_rpow_le_of_isCompact_isSubanalytic_graph`,
  `exists_rpow_le_of_isCompact_isSubanalytic_graph`:
  Bierstone–Milman compact subanalytic comparison Łojasiewicz inequalities.
* `exists_subdiff_lojasiewiczAt_of_ne_top_of_isSubanalytic_graph`,
  `exists_subdiff_lojasiewiczAt_of_isSubanalytic_graph`:
  Bolte–Daniilidis–Lewis nonsmooth subanalytic limiting-subdifferential Łojasiewicz inequalities.
* `exists_nontrivial_subanalytic_nonsmooth_kl`:
  non-differentiable transcendental subanalytic KL witness `ι_{[-1, 1]} + |sin x|`.

## References

* E. Bierstone and P. D. Milman, *Semianalytic and subanalytic sets*, Publications Mathématiques
  de l'IHÉS **67** (1988), 5–42.
* J. Denef and L. van den Dries, *p-adic and real subanalytic sets*, Annals of Mathematics (2)
  **128** (1988), no. 1, 79–138.
* L. van den Dries, *Tame Topology and O-Minimal Structures*, London Mathematical Society Lecture
  Note Series **248**, Cambridge University Press, 1998, ISBN 0-521-59838-9.
* J. Bolte, A. Daniilidis, and A. Lewis, *The Łojasiewicz inequality for nonsmooth subanalytic
  functions with applications to subgradient dynamical systems*, SIAM Journal on Optimization
  **17** (2007), no. 4, 1205–1223.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer-Verlag, Berlin, 1998, ISBN 3-540-62772-3.

## Tags

subanalytic set, semianalytic set, Lojasiewicz inequality, Kurdyka-Lojasiewicz,
limiting subdifferential, o-minimal geometry
-/

public section

open Filter Set Real.OMinimalStructure FirstOrder.Language
open scoped Topology ContDiff
open VariationalAnalysis (charIndicator closedBall_eq_compactBox_pi
  exists_abs_rpow_le_of_isCompact_definable exists_rpow_lb_of_curve_ineq
  exists_skolem_curve_of_fiber_sInf_pi frechetSubdiff isDefinableFun_fiber_sInf_pi limitingSubdiff
  mem_frechetSubdiff_iff mem_frechetSubdiff_iff_exists_pos
  mem_limitingSubdiff_comp_continuousLinearEquiv mem_limitingSubdiff_iff
  ne_top_of_mem_limitingSubdiff tendsto_mul_deriv_nhdsGT_zero_of_bounded
  zero_mem_limitingSubdiff_of_isMinOn)
open VariationalAnalysis.OMinimalDefinable (isDefinableEReal_iff isDefinable_frechetSubdiff_graph)

namespace PaperLib.Optimization.VariationalAnalysis

/-! ### Subanalytic Sets and Bounded $\mathbb{R}_{\mathrm{an}}$-Definability -/

section SubanalyticSets

/-- A subset `s ⊆ E` is *subanalytic at* `x : E` if on some neighborhood `U` of `x` it equals the
first-coordinate projection of a bounded semianalytic subset of `E × (Fin m → ℝ)`. -/
def SubanalyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (A : Set (E × (Fin m → ℝ))),
    Bornology.IsBounded A ∧ TauCeti.IsSemianalytic A ∧ s ∩ U = (Prod.fst '' A) ∩ U

/-- Logical characterization of `PaperLib.Optimization.VariationalAnalysis.SubanalyticAt`. -/
@[grind =]
theorem subanalyticAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} :
    SubanalyticAt s x ↔ ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (A : Set (E × (Fin m → ℝ))),
      Bornology.IsBounded A ∧ TauCeti.IsSemianalytic A ∧ s ∩ U = (Prod.fst '' A) ∩ U :=
  Iff.rfl

/-- A subset `s ⊆ E` is *subanalytic* if it is subanalytic at every point of `E`. -/
def IsSubanalytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) : Prop :=
  ∀ x : E, SubanalyticAt s x

/-- Pointwise characterization of `PaperLib.Optimization.VariationalAnalysis.IsSubanalytic`. -/
@[grind =]
theorem isSubanalytic_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} :
    IsSubanalytic s ↔ ∀ x : E, SubanalyticAt s x :=
  Iff.rfl

/-- A globally subanalytic set `s ⊆ E` is subanalytic at every `x : E`. -/
theorem IsSubanalytic.subanalyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsSubanalytic s) (x : E) : SubanalyticAt s x :=
  hs x

/-- Local subanalyticity at `x` depends only on the neighborhood germ of `s` at `x`. -/
theorem SubanalyticAt.congr_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s s' : Set E} {x : E} (hs : SubanalyticAt s x) (h : s =ᶠ[𝓝 x] s') :
    SubanalyticAt s' x := by
  obtain ⟨U, hU, m, A, hbdd, hsemi, heq⟩ := hs
  refine ⟨U ∩ {z | z ∈ s ↔ z ∈ s'}, Filter.inter_mem hU (eventuallyEqSet_iff.1 h),
    m, A, hbdd, hsemi, Set.ext fun z ↦ ?_⟩
  have hU' := Set.ext_iff.1 heq z
  simp only [mem_inter_iff, mem_ofPred_eq] at hU' ⊢
  tauto

/-- The empty subset of a real normed space is subanalytic at every point. -/
@[simp]
theorem subanalyticAt_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} :
    SubanalyticAt (∅ : Set E) x :=
  subanalyticAt_iff.2
    ⟨Set.univ, univ_mem, 0, ∅, Bornology.isBounded_empty, TauCeti.isSemianalytic_empty, by simp⟩

/-- The empty subset of a real normed space is subanalytic. -/
@[simp]
theorem isSubanalytic_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsSubanalytic (∅ : Set E) :=
  fun _ ↦ subanalyticAt_empty

/-- The intersection of two subsets subanalytic at `x` is subanalytic at `x`. -/
theorem SubanalyticAt.inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s₁ s₂ : Set E} {x : E} (hs₁ : SubanalyticAt s₁ x) (hs₂ : SubanalyticAt s₂ x) :
    SubanalyticAt (s₁ ∩ s₂) x := by
  -- Step 1: Extract bounded semianalytic lifts on neighborhoods `U₁` and `U₂` of `x`.
  obtain ⟨U₁, hU₁, m₁, A₁, hb₁, ha₁, heq₁⟩ := hs₁
  obtain ⟨U₂, hU₂, m₂, A₂, hb₂, ha₂, heq₂⟩ := hs₂
  let p₁ : E × (Fin (m₁ + m₂) → ℝ) →L[ℝ] E × (Fin m₁ → ℝ) := (ContinuousLinearMap.fst ℝ E _).prod
    ((ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd m₂ i)).comp
      (ContinuousLinearMap.snd ℝ E _))
  let p₂ : E × (Fin (m₁ + m₂) → ℝ) →L[ℝ] E × (Fin m₂ → ℝ) := (ContinuousLinearMap.fst ℝ E _).prod
    ((ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.natAdd m₁ j)).comp
      (ContinuousLinearMap.snd ℝ E _))
  let A := p₁ ⁻¹' A₁ ∩ p₂ ⁻¹' A₂
  -- Step 2: Bound `A` in `E × (Fin (m₁ + m₂) → ℝ)` from the bounds on `A₁` and `A₂`.
  have hA_bdd : Bornology.IsBounded A := by
    obtain ⟨C₁, hC₁⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hb₁
    obtain ⟨C₂, hC₂⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hb₂
    let R : ℝ := max (max C₁ C₂) 0
    refine (Metric.isBounded_closedBall (x := 0) (r := R)).subset fun q hq ↦ ?_
    have hq₁ : dist (p₁ q) 0 ≤ R :=
      (Metric.mem_closedBall.1 (hC₁ hq.1)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hq₂ : dist (p₂ q) 0 ≤ R :=
      (Metric.mem_closedBall.1 (hC₂ hq.2)).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨(le_max_left _ _).trans hq₁, (dist_pi_le_iff (le_max_right _ _)).2 <| Fin.addCases
      (fun i ↦ (dist_le_pi_dist (p₁ q).2 0 i).trans ((le_max_right _ _).trans hq₁))
      (fun j ↦ (dist_le_pi_dist (p₂ q).2 0 j).trans ((le_max_right _ _).trans hq₂))⟩
  -- Step 3: Verify semianalyticity of `A` and equality of first projections on `U₁ ∩ U₂`.
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, m₁ + m₂, A, hA_bdd,
    (ha₁.preimage (p₁.analyticOnNhd Set.univ)).inter (ha₂.preimage (p₂.analyticOnNhd Set.univ)),
    Set.ext fun z ↦ ?_⟩
  have h1 := Set.ext_iff.1 heq₁ z
  have h2 := Set.ext_iff.1 heq₂ z
  simp only [mem_inter_iff, mem_image, Prod.exists, A, mem_preimage] at h1 h2 ⊢
  refine ⟨fun ⟨⟨hz₁, hz₂⟩, hzU₁, hzU₂⟩ ↦ ?_, fun ⟨⟨_, _, ⟨hw₁, hw₂⟩, rfl⟩, hzU₁, hzU₂⟩ ↦
    ⟨⟨(h1.2 ⟨⟨_, _, hw₁, rfl⟩, hzU₁⟩).1, (h2.2 ⟨⟨_, _, hw₂, rfl⟩, hzU₂⟩).1⟩, hzU₁, hzU₂⟩⟩
  obtain ⟨⟨_, u₁, hu₁, rfl⟩, _⟩ := h1.1 ⟨hz₁, hzU₁⟩
  obtain ⟨⟨z₂, u₂, hu₂, hzz⟩, _⟩ := h2.1 ⟨hz₂, hzU₂⟩
  subst hzz
  exact ⟨⟨z₂, Fin.append u₁ u₂, ⟨by simpa [p₁, Fin.append_left] using hu₁,
    by simpa [p₂, Fin.append_right] using hu₂⟩, rfl⟩, hzU₁, hzU₂⟩

/-- The intersection of two subanalytic subsets of a real normed space is subanalytic. -/
theorem IsSubanalytic.inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s₁ s₂ : Set E} (hs₁ : IsSubanalytic s₁) (hs₂ : IsSubanalytic s₂) :
    IsSubanalytic (s₁ ∩ s₂) :=
  fun x ↦ (hs₁ x).inter (hs₂ x)

private lemma isSemianalytic_pullback_box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (L : E ≃L[ℝ] (Fin d → ℝ)) (x₀ : Fin d → ℝ) :
    TauCeti.IsSemianalytic (L ⁻¹' Metric.closedBall x₀ 1) ∧
      Bornology.IsBounded (L ⁻¹' Metric.closedBall x₀ 1) := by
  have hsemi : TauCeti.IsSemianalytic (L ⁻¹' Metric.closedBall x₀ 1) :=
    (TauCeti.isSemialgebraic_closedBall x₀ 1).isSemianalytic.preimage
      (L.toContinuousLinearMap.analyticOnNhd Set.univ)
  have himg : L ⁻¹' Metric.closedBall x₀ 1 = L.symm '' Metric.closedBall x₀ 1 := by
    ext v
    simp [L.symm_apply_eq]
  exact ⟨hsemi, himg ▸ L.symm.lipschitzWith.isBounded_image Metric.isBounded_closedBall⟩

/-- Every semianalytic subset of a finite-dimensional real normed space is subanalytic. -/
theorem IsSubanalytic.of_isSemianalytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : TauCeti.IsSemianalytic s) :
    IsSubanalytic s := fun x ↦ by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨hW_semi, hW_bdd⟩ := isSemianalytic_pullback_box e (e x)
  have huniv : Bornology.IsBounded (Set.univ : Set (Fin 0 → ℝ)) :=
    (Metric.isBounded_closedBall (x := 0) (r := 0)).subset fun u _ ↦ by
      simp [Subsingleton.elim u 0]
  refine ⟨e ⁻¹' Metric.closedBall (e x) 1,
    e.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds (e x) zero_lt_one),
    0, (s ∩ e ⁻¹' Metric.closedBall (e x) 1) ×ˢ Set.univ,
    Bornology.isBounded_prod.2 (Or.inr (Or.inr ⟨hW_bdd.subset Set.inter_subset_right, huniv⟩)),
    (hs.inter hW_semi).prod TauCeti.isSemianalytic_univ, Set.ext fun z ↦ ?_⟩
  simp only [mem_inter_iff, mem_image, mem_prod, mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨hzs, hzW⟩ ↦ ⟨⟨z, 0, ⟨hzs, hzW⟩, rfl⟩, hzW⟩,
    fun ⟨⟨_, _, ⟨hzs, _⟩, rfl⟩, hzW⟩ ↦ ⟨hzs, hzW⟩⟩

private lemma isSemianalytic_closedBall_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) (B : ℝ) :
    TauCeti.IsSemianalytic (Metric.closedBall x₀ B) := by
  let b := stdOrthonormalBasis ℝ E
  let r : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    (EuclideanSpace.equiv _ ℝ).toContinuousLinearMap.comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hpre : Metric.closedBall x₀ B =
      r ⁻¹' (WithLp.toLp 2 ⁻¹' Metric.closedBall (b.repr x₀) B) := by
    ext x
    simp only [mem_preimage, Metric.mem_closedBall]
    rw [show WithLp.toLp 2 (r x) = b.repr x from rfl, b.repr.dist_map]
  exact hpre ▸
    (TauCeti.isSemialgebraic_preimage_toLp_closedBall (b.repr x₀) B).isSemianalytic.preimage
      (r.analyticOnNhd Set.univ)

/-- For `f : E → ℝ` real-analytic at every point of `Metric.closedBall x₀ B` in a
finite-dimensional real inner product space `E`, `(Metric.closedBall x₀ B).graphOn f` is both
compact and subanalytic. -/
theorem isSubanalytic_graphOn_closedBall_of_analyticOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {B : ℝ} {f : E → ℝ} (hf : ∀ x ∈ Metric.closedBall x₀ B, AnalyticAt ℝ f x) :
    IsCompact ((Metric.closedBall x₀ B).graphOn f) ∧
      IsSubanalytic ((Metric.closedBall x₀ B).graphOn f) := by
  let K := Metric.closedBall x₀ B
  have himg : K.graphOn f = (fun x : E ↦ (x, f x)) '' K := by
    ext ⟨x, y⟩
    simp [mem_graphOn, eq_comm]
  have hcomp : IsCompact (K.graphOn f) := himg ▸ (isCompact_closedBall x₀ B).image_of_continuousOn
    (continuousOn_id.prodMk fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
  have hK_semi := isSemianalytic_closedBall_innerProductSpace x₀ B
  refine ⟨hcomp, IsSubanalytic.of_isSemianalytic (TauCeti.isSemianalytic_iff.2 fun p ↦ ?_)⟩
  by_cases hpK : p.1 ∈ K
  · have hg_an : AnalyticAt ℝ (fun q : E × ℝ ↦ f q.1 - q.2) p :=
      ((hf p.1 hpK).comp ((ContinuousLinearMap.fst ℝ E ℝ).analyticAt p)).sub
        ((ContinuousLinearMap.snd ℝ E ℝ).analyticAt p)
    have hset : K.graphOn f = (K ×ˢ Set.univ) ∩ {q : E × ℝ | f q.1 - q.2 = 0} := by
      ext ⟨x, y⟩
      simp [mem_graphOn, sub_eq_zero]
    exact hset ▸ ((hK_semi.prod TauCeti.isSemianalytic_univ).semianalyticAt p).inter
      hg_an.semianalyticAt_setOf_eq_zero
  · refine TauCeti.SemianalyticAt.congr TauCeti.semianalyticAt_empty ?_
    filter_upwards [(Metric.isClosed_closedBall.isOpen_compl.prod isOpen_univ).mem_nhds
      ⟨hpK, trivial⟩] with q hq
    simp only [mem_empty_iff_false, mem_graphOn, false_iff, not_and]
    exact fun hqK _ ↦ hq.1 hqK

/-- For `f : E → ℝ` real-analytic at every point of `Metric.closedBall x₀ B` in a
finite-dimensional real inner product space `E`, the finite-value graph of
`fun x ↦ charIndicator (Metric.closedBall x₀ B) x + (f x : EReal)` is subanalytic in `E × ℝ`. -/
theorem isSubanalytic_closedBall_indicator_graph_of_analyticOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x₀ : E} {B : ℝ} {f : E → ℝ} (hf : ∀ x ∈ Metric.closedBall x₀ B, AnalyticAt ℝ f x) :
    IsSubanalytic
      {p : E × ℝ |
        charIndicator (Metric.closedBall x₀ B) p.1 + (f p.1 : EReal) = (p.2 : EReal)} := by
  have heq : {p : E × ℝ |
      charIndicator (Metric.closedBall x₀ B) p.1 + (f p.1 : EReal) = (p.2 : EReal)} =
      (Metric.closedBall x₀ B).graphOn f := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ Metric.closedBall x₀ B <;>
      simp [hx, mem_graphOn, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  exact heq ▸ (isSubanalytic_graphOn_closedBall_of_analyticOn hf).2

private lemma isDefinable_of_isBounded_locally_definable {p : ℕ} {S : Set (Fin p → ℝ)}
    (hbdd : Bornology.IsBounded S)
    (hloc : ∀ z ∈ closure S, ∃ V ∈ 𝓝 z, ∃ T : Set (Fin p → ℝ),
      (toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real).IsDefinable T ∧
        S ∩ V = T ∩ V) :
    (toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real).IsDefinable S := by
  let D := toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  -- Step 1: Cover each point of `closure S` by a compact box on which `S` is `D`-definable.
  have hbox (z : closure S) : ∃ δ > (0 : ℝ), D.IsDefinable (S ∩ Metric.closedBall z.1 δ) := by
    obtain ⟨V, hV, T, hT_def, heq⟩ := hloc z.1 z.2
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hV
    have hB_sub := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
    have hB_def : D.IsDefinable (Metric.closedBall z.1 (R / 2)) := by
      rw [closedBall_eq_compactBox_pi z.1 (half_pos hR).le, Real.compactBox_def]
      exact isDefinable_pi_Icc D _ _
    refine ⟨R / 2, half_pos hR, (hT_def.inter hB_def).of_eq (Set.ext fun y ↦ ?_)⟩
    have hyV := Set.ext_iff.1 heq y
    simp only [mem_inter_iff] at hyV ⊢
    exact ⟨fun ⟨hyT, hyB⟩ ↦ ⟨(hyV.2 ⟨hyT, hB_sub hyB⟩).1, hyB⟩,
      fun ⟨hyS, hyB⟩ ↦ ⟨(hyV.1 ⟨hyS, hB_sub hyB⟩).1, hyB⟩⟩
  -- Step 2: Glue finitely many local intersections by compactness of `closure S`.
  choose δ hδ hSB_def using hbox
  obtain ⟨t, ht_cover⟩ := hbdd.isCompact_closure.elim_finite_subcover
    (fun z : closure S ↦ Metric.ball z.1 (δ z)) (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
      mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
  refine (IsDefinable.biUnion_finset t fun z _ ↦ hSB_def z).of_eq (Set.ext fun y ↦ ?_)
  simp only [mem_iUnion, exists_prop, mem_inter_iff]
  refine ⟨fun ⟨_, _, hyS, _⟩ ↦ hyS, fun hyS ↦ ?_⟩
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (ht_cover (subset_closure hyS))
  exact ⟨z, hzt, hyS, Metric.ball_subset_closedBall hyz⟩

private lemma isDefinable_of_isBounded_isSemianalytic {p : ℕ} {A : Set (Fin p → ℝ)}
    (hbdd : Bornology.IsBounded A) (hA : TauCeti.IsSemianalytic A) :
    (toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real).IsDefinable A := by
  let D := toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    isExpansion_toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  refine isDefinable_of_isBounded_locally_definable hbdd fun z _ ↦ ?_
  -- Step 1: Shrink a local semianalytic presentation of `A` around `z` onto a compact box `Bz`.
  obtain ⟨V, hV_nhds, m, k, f, g, hf, hg, heq⟩ :=
    TauCeti.semianalyticAt_iff_exists_iUnion.1 (hA.semianalyticAt z)
  obtain ⟨R, hR, hball⟩ :=
    Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hV_nhds))
  let δ := R / 2
  have hδ : 0 < δ := half_pos hR
  let Bz := Real.compactBox (fun l ↦ z l - δ) (fun l ↦ z l + δ)
  have hBz_eq : Metric.closedBall z δ = Bz := closedBall_eq_compactBox_pi z hδ.le
  have hBz_sub : Bz ⊆ interior V :=
    hBz_eq ▸ (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hBz_def : D.IsDefinable Bz := by
    rw [show Bz = Real.compactBox _ _ from rfl, Real.compactBox_def]
    exact isDefinable_pi_Icc D _ _
  -- Step 2: Realize the semianalytic Boolean combination on `Bz` using restricted analytic maps.
  have hfun (h : (Fin p → ℝ) → ℝ) (hh : AnalyticOnNhd ℝ h V) : D.IsDefinableFun Bz h :=
    isDefinableFun_compactBox_of_analyticOnNhd hExp (fun _ ↦ by linarith)
      isOpen_interior hBz_sub (hh.mono interior_subset)
  let T := ⋃ i : Fin m, {y | y ∈ Bz ∧ f i y = 0} ∩ ⋂ j : Fin k, {y | y ∈ Bz ∧ 0 < g i j y}
  have hT_def : D.IsDefinable T := IsDefinable.iUnion_fin fun i ↦
    (IsDefinable.eq_fun (hfun _ (hf i)) (IsDefinableFun.const hBz_def 0)).inter
      (IsDefinable.iInter_fin fun j ↦
        IsDefinable.lt_fun (IsDefinableFun.const hBz_def 0) (hfun _ (hg i j)))
  refine ⟨Metric.ball z δ, Metric.ball_mem_nhds z hδ, T, hT_def, Set.ext fun y ↦ ?_⟩
  have hyV := Set.ext_iff.1 heq y
  have hball_Bz : Metric.ball z δ ⊆ Bz := hBz_eq ▸ Metric.ball_subset_closedBall
  simp only [T, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_iInter] at hyV ⊢
  exact ⟨fun ⟨hyA, hyB⟩ ↦ by
      obtain ⟨⟨i, hfi, hgi⟩, _⟩ := hyV.1 ⟨hyA, (hBz_sub.trans interior_subset) (hball_Bz hyB)⟩
      exact ⟨⟨i, ⟨hball_Bz hyB, hfi⟩, fun j ↦ ⟨hball_Bz hyB, hgi j⟩⟩, hyB⟩,
    fun ⟨⟨i, ⟨hyBz, hfi⟩, hgi⟩, hyB⟩ ↦
      ⟨(hyV.2 ⟨⟨i, hfi, fun j ↦ (hgi j).2⟩, (hBz_sub.trans interior_subset) hyBz⟩).1, hyB⟩⟩

/-- **Bounded Subanalytic $\mathbb{R}_{\mathrm{an}}$-Definability Bridge**:
if `s ⊆ E` is a bounded subanalytic subset of a real normed space `E` and
`e : (Fin n → ℝ) ≃L[ℝ] E` is a continuous linear equivalence, then `e ⁻¹' s` is definable in the
o-minimal structure generated by `Real.restrictedAnalyticFamily`. -/
theorem isDefinable_restrictedAnalytic_of_isBounded_isSubanalytic {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin n → ℝ) ≃L[ℝ] E) {s : Set E}
    (hbdd : Bornology.IsBounded s) (hs : IsSubanalytic s) :
    (FirstOrder.Language.toOMinimalStructureOfRealExpansion
      FirstOrder.Language.isOMinimal_restrictedAnalytic_real).IsDefinable (e ⁻¹' s) := by
  let D := toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  have : FiniteDimensional ℝ E := Module.Finite.equiv e.toLinearEquiv
  have hpre_eq : e ⁻¹' s = e.symm '' s := by
    ext x
    simp [e.symm_apply_eq]
  refine isDefinable_of_isBounded_locally_definable
    (hpre_eq ▸ e.symm.lipschitzWith.isBounded_image hbdd) fun x _ ↦ ?_
  -- Step 1: Pull back a local bounded semianalytic lift of `s` at `e x` to `Fin (n + m) → ℝ`.
  obtain ⟨U, hU, m, A, hbA, haA, heq⟩ := hs (e x)
  let Leq : (Fin (n + m) → ℝ) ≃L[ℝ] (E × (Fin m → ℝ)) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ (e (splitLeft w), splitRight w)
      invFun := fun p ↦ Fin.append (e.symm p.1) p.2
      map_add' := fun u v ↦ Prod.ext (e.map_add (splitLeft u) (splitLeft v)) rfl
      map_smul' := fun c u ↦ Prod.ext (e.map_smul c (splitLeft u)) rfl
      left_inv := fun w ↦ by simp [append_splitLeft_splitRight]
      right_inv := fun ⟨_, _⟩ ↦ by simp [splitLeft_append, splitRight_append] }
  have hL_pre : Leq ⁻¹' A = Leq.symm '' A := by
    ext w
    simp [Leq.symm_apply_eq]
  -- Step 2: `Leq ⁻¹' A` is bounded and semianalytic, hence `D`-definable.
  have hA'_def : D.IsDefinable (Leq ⁻¹' A) :=
    isDefinable_of_isBounded_isSemianalytic (hL_pre ▸ Leq.symm.lipschitzWith.isBounded_image hbA)
      (haA.preimage (Leq.toContinuousLinearMap.analyticOnNhd Set.univ))
  refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU, _, hA'_def.exists_append,
    Set.ext fun y ↦ ?_⟩
  have hyU := Set.ext_iff.1 heq (e y)
  have hL_app (u : Fin m → ℝ) : Leq (Fin.append y u) = (e y, u) := by
    change (e (splitLeft (Fin.append y u)), splitRight (Fin.append y u)) = (e y, u)
    rw [splitLeft_append, splitRight_append]
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hL_app, mem_image, Prod.exists] at hyU ⊢
  exact ⟨fun ⟨hys, hyB⟩ ↦ by
      obtain ⟨⟨e', u, hu, hee'⟩, _⟩ := hyU.1 ⟨hys, hyB⟩
      exact ⟨⟨u, hee' ▸ hu⟩, hyB⟩,
    fun ⟨⟨u, hu⟩, hyB⟩ ↦ ⟨(hyU.2 ⟨⟨e y, u, hu, rfl⟩, hyB⟩).1, hyB⟩⟩

end SubanalyticSets

/-! ### Bierstone–Milman Compact Subanalytic Comparison Łojasiewicz Inequality -/

section SubanalyticComparisonKL

private noncomputable def finSnocEquiv (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃L[ℝ] E) :
    (Fin (d + 1) → ℝ) ≃L[ℝ] E × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (e (Fin.init z), z (Fin.last d))
      invFun := fun p ↦ Fin.snoc (e.symm p.1) p.2
      map_add' := fun x y ↦ Prod.ext (e.map_add (Fin.init x) (Fin.init y)) rfl
      map_smul' := fun c x ↦ Prod.ext (e.map_smul c (Fin.init x)) rfl
      left_inv := fun z ↦ by simp [Fin.snoc_init_self]
      right_inv := fun ⟨_, _⟩ ↦ by simp }

@[simp]
private lemma finSnocEquiv_apply (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : (Fin d → ℝ) ≃L[ℝ] E)
    (z : Fin (d + 1) → ℝ) : finSnocEquiv d e z = (e (Fin.init z), z (Fin.last d)) := rfl

private lemma continuousOn_of_isCompact_graphOn {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} {f : E → ℝ} (hcomp : IsCompact (K.graphOn f)) :
    IsCompact K ∧ ContinuousOn f K := by
  have hK_eq : K = Prod.fst '' (K.graphOn f) := by
    ext x
    simp
  refine ⟨hK_eq ▸ hcomp.image continuous_fst,
    continuousOn_iff_isClosed.2 fun F hF ↦ ⟨f ⁻¹' F ∩ K, ?_, by ext x; simp⟩⟩
  have hpre_eq : f ⁻¹' F ∩ K = Prod.fst '' (K.graphOn f ∩ (Set.univ ×ˢ F)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, Prod.exists, mem_graphOn, mem_prod,
      mem_univ, true_and]
    exact ⟨fun ⟨hfx, hx⟩ ↦ ⟨x, f x, ⟨⟨hx, rfl⟩, hfx⟩, rfl⟩,
      fun ⟨_, _, ⟨⟨hx, rfl⟩, hfy⟩, rfl⟩ ↦ ⟨hfy, hx⟩⟩
  exact hpre_eq ▸ ((hcomp.inter_right (isClosed_univ.prod hF)).image continuous_fst).isClosed

/-- **Bierstone–Milman Compact Subanalytic Comparison Łojasiewicz Inequality**:
if `K ⊆ E` is nonempty in a finite-dimensional real normed space `E`, `f, g : E → ℝ` have compact
subanalytic restricted graphs `K.graphOn f` and `K.graphOn g`, and
`{x ∈ K | f x = 0} ⊆ {x ∈ K | g x = 0}`, then there exist `c > 0` and `ρ > 0` such that
`c * |g x| ^ ρ ≤ |f x|` for all `x ∈ K`, together with the explicit uniform-`M` bound
`(c * M ^ (ρ - max 1 ρ)) * (g x) ^ (max 1 ρ) ≤ f x` whenever `f, g ≥ 0` on `K` and
`max 1 (sSup (g '' K)) ≤ M`. -/
theorem exists_abs_rpow_le_of_isCompact_isSubanalytic_graph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) {f g : E → ℝ}
    (hf_comp : IsCompact (K.graphOn f)) (hg_comp : IsCompact (K.graphOn g))
    (hf_sub : IsSubanalytic (K.graphOn f)) (hg_sub : IsSubanalytic (K.graphOn g))
    (hzero : {x ∈ K | f x = 0} ⊆ {x ∈ K | g x = 0}) :
    ∃ c > (0 : ℝ), ∃ ρ > (0 : ℝ),
      (∀ x ∈ K, c * |g x| ^ ρ ≤ |f x|) ∧
      (∀ M : ℝ, (∀ x ∈ K, 0 ≤ f x) → (∀ x ∈ K, 0 ≤ g x) →
        max 1 (sSup (g '' K)) ≤ M →
        ∀ x ∈ K, (c * M ^ (ρ - max 1 ρ)) * (g x) ^ (max 1 ρ) ≤ f x) := by
  let D := toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  -- Step 1: Extract compactness of `K` and continuity of `f, g` on `K` from compact graphs.
  obtain ⟨hK_comp, hf_cont⟩ := continuousOn_of_isCompact_graphOn hf_comp
  obtain ⟨_, hg_cont⟩ := continuousOn_of_isCompact_graphOn hg_comp
  -- Step 2: Pull back `K`, `f`, and `g` to `ℝ^d` where graphs are `D`-definable in `ℝ_an`.
  let d := Module.finrank ℝ E
  let e : (Fin d → ℝ) ≃L[ℝ] E := ((Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv).symm
  have hdef (h : E → ℝ) (hc : IsCompact (K.graphOn h)) (hs : IsSubanalytic (K.graphOn h)) :
      D.IsDefinableFun (e ⁻¹' K) (h ∘ e) :=
    (isDefinable_restrictedAnalytic_of_isBounded_isSubanalytic (finSnocEquiv d e) hc.isBounded hs
      |>.of_eq (Set.ext fun z ↦ by simp [mem_graphOn, eq_comm]))
  have hK_pi_eq : e ⁻¹' K = e.symm '' K := by
    ext y
    simp [e.symm_apply_eq]
  have hf_def := hdef f hf_comp hf_sub
  obtain ⟨c, hc, ρ, hρ, hbound⟩ := exists_abs_rpow_le_of_isCompact_definable
    Real.isPolynomiallyBounded_restrictedAnalytic (hK_pi_eq ▸ hK_comp.image e.symm.continuous)
    (hK_pi_eq ▸ hK_ne.image e.symm) hf_def.definable_domain
    (hf_cont.comp e.continuous.continuousOn fun _ hy ↦ hy)
    (hg_cont.comp e.continuous.continuousOn fun _ hy ↦ hy)
    hf_def (hdef g hg_comp hg_sub) fun y hy hfy ↦ (hzero ⟨hy, hfy⟩).2
  have hbound_E (x : E) (hx : x ∈ K) : c * |g x| ^ ρ ≤ |f x| := by
    simpa using hbound (e.symm x) (by simpa using hx)
  -- Step 3: Deduce the uniform-`M` bound with exponent `p := max 1 ρ`.
  refine ⟨c, hc, ρ, hρ, hbound_E, fun M hf_nn hg_nn hM x hx ↦ ?_⟩
  let p := max 1 ρ
  have hp_pos : 0 < p := zero_lt_one.trans_le (le_max_left 1 ρ)
  have hM_pos : 0 < M := zero_lt_one.trans_le ((le_max_left 1 _).trans hM)
  have hgx_le_M : g x ≤ M := (le_csSup (hK_comp.image_of_continuousOn hg_cont).bddAbove
    (mem_image_of_mem g hx)).trans ((le_max_right 1 _).trans hM)
  rcases eq_or_lt_of_le (hg_nn x hx) with hgx0 | hgx_pos
  · rw [← hgx0, Real.zero_rpow hp_pos.ne', mul_zero]
    exact hf_nn x hx
  · have hrpow_le1 : (g x / M) ^ (p - ρ) ≤ 1 := Real.rpow_le_one
      (div_nonneg hgx_pos.le hM_pos.le) (div_le_one_of_le₀ hgx_le_M hM_pos.le)
      (sub_nonneg.2 (le_max_right 1 ρ))
    have hid : M ^ (ρ - p) * (g x) ^ p = (g x) ^ ρ * (g x / M) ^ (p - ρ) := by
      have h1 : (g x) ^ p = (g x) ^ ρ * (g x) ^ (p - ρ) := by
        conv_lhs => rw [show p = ρ + (p - ρ) by ring, Real.rpow_add hgx_pos]
      have h2 : M ^ (ρ - p) = (M ^ (p - ρ))⁻¹ := by
        rw [show ρ - p = -(p - ρ) by ring, Real.rpow_neg hM_pos.le]
      rw [h1, h2, Real.div_rpow hgx_pos.le hM_pos.le, div_eq_mul_inv]
      ring
    calc (c * M ^ (ρ - p)) * (g x) ^ p
        = c * ((g x) ^ ρ * (g x / M) ^ (p - ρ)) := by rw [mul_assoc, hid]
      _ ≤ c * ((g x) ^ ρ * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow_le1 (Real.rpow_nonneg hgx_pos.le ρ)) hc.le
      _ = c * |g x| ^ ρ := by rw [mul_one, abs_of_nonneg hgx_pos.le]
      _ ≤ f x := (hbound_E x hx).trans_eq (abs_of_nonneg (hf_nn x hx))

/-- Nonnegative specialization of `exists_abs_rpow_le_of_isCompact_isSubanalytic_graph` with
exponent `p ≥ 1`. -/
theorem exists_rpow_le_of_isCompact_isSubanalytic_graph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) {f g : E → ℝ}
    (hf_comp : IsCompact (K.graphOn f)) (hg_comp : IsCompact (K.graphOn g))
    (hf_sub : IsSubanalytic (K.graphOn f)) (hg_sub : IsSubanalytic (K.graphOn g))
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    (hzero : {x ∈ K | f x = 0} ⊆ {x ∈ K | g x = 0}) :
    ∃ a > (0 : ℝ), ∃ p ≥ (1 : ℝ), ∀ x ∈ K, a * (g x) ^ p ≤ f x := by
  obtain ⟨c, hc, ρ, _, _, hM_bound⟩ :=
    exists_abs_rpow_le_of_isCompact_isSubanalytic_graph hK_ne hf_comp hg_comp hf_sub hg_sub hzero
  let M := max 1 (sSup (g '' K))
  exact ⟨c * M ^ (ρ - max 1 ρ),
    mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 _)) _), max 1 ρ,
    le_max_left 1 ρ, hM_bound M hf_nn hg_nn le_rfl⟩

end SubanalyticComparisonKL

/-! ### Bolte–Daniilidis–Lewis Nonsmooth Subanalytic Subgradient Łojasiewicz Inequality -/

section SubanalyticSubdiffKL

private def coordDual {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private lemma coordDual_apply {n : ℕ} (v y : Fin n → ℝ) :
    coordDual v y = ∑ i : Fin n, v i * y i := by
  simp [coordDual, smul_eq_mul]

private lemma coordDual_of_clm {n : ℕ} (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    coordDual (fun i ↦ ξ (Pi.single i 1)) = ξ := by
  ext y
  rw [coordDual_apply]
  have hdecomp : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma norm_coordDual {n : ℕ} (v : Fin n → ℝ) : ‖coordDual v‖ = ∑ i : Fin n, |v i| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun y ↦ ?_) ?_
  · rw [coordDual_apply, Real.norm_eq_abs, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _))
  · let y : Fin n → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
    have hy_norm : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      dsimp [y]
      split_ifs <;> simp
    have hval : coordDual v y = ∑ i : Fin n, |v i| := by
      rw [coordDual_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]
      split_ifs with h <;> [rw [mul_one, abs_of_nonneg h];
        rw [mul_neg_one, abs_of_neg (not_le.1 h)]]
    calc ∑ i : Fin n, |v i| = ‖coordDual v y‖ := by
          rw [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ ≤ ‖coordDual v‖ * ‖y‖ := (coordDual v).le_opNorm y
      _ ≤ ‖coordDual v‖ := (mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)).trans_eq (mul_one _)

private lemma isDefinableFun_sum {D : Real.OMinimalStructure} {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin m → ℝ) → ℝ)
    (hf : ∀ i ∈ s, D.IsDefinableFun Set.univ (f i)) :
    D.IsDefinableFun Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDefinableFun.const (IsDefinable.univ D m) 0
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun z _ ↦ by
        simp [Finset.sum_insert ha]

private lemma isDefinableFun_l1Norm_subRight {D : Real.OMinimalStructure} (n : ℕ) :
    D.IsDefinableFun Set.univ (fun z : Fin (n + n) → ℝ ↦ ∑ i : Fin n, |splitRight z i|) :=
  isDefinableFun_sum Finset.univ _ fun i _ ↦
    ((IsDefinableFun.proj (IsDefinable.univ D (n + n)) (Fin.natAdd n i)).abs).congr fun _ _ ↦
      rfl

private lemma one_sided_frechet_curve_lb {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {γ : ℝ → Fin n → ℝ} {ξ : (Fin n → ℝ) →L[ℝ] ℝ} {δ₀ c₀ σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ht₀ : t ∈ Set.Ioo 0 δ₀)
    (hγ_deriv : HasDerivAt γ (deriv γ t) t) (hξ_mem : ξ ∈ frechetSubdiff φ (γ t))
    (hφγ : ∀ r ∈ Set.Ioo 0 δ₀, φ (γ r) = ((c₀ + σ * r : ℝ) : EReal)) :
    1 ≤ |ξ (deriv γ t)| := by
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' := ε / (‖deriv γ t‖ + 1)
  let rfn (h : ℝ) := t - σ * h
  have hrfn_deriv : HasDerivAt rfn (-σ) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) t).sub ((hasDerivAt_id (0 : ℝ)).const_mul σ)
    rwa [zero_sub, mul_one] at h1
  have hrfn0 : rfn 0 = t := by
    dsimp [rfn]
    ring
  have hγ0 : HasDerivAt γ (deriv γ t) (rfn 0) := by rwa [hrfn0]
  have hcomp_deriv : HasDerivAt (γ ∘ rfn) ((-σ) • deriv γ t) 0 := hγ0.scomp (0 : ℝ) hrfn_deriv
  have hsub' := hξ_mem.2.2 ε' (div_pos hε (by positivity))
  rw [hφγ t ht₀, EReal.toReal_coe] at hsub'
  have hev1 : ∀ᶠ h in 𝓝 (0 : ℝ),
      (((c₀ + σ * t + ξ (γ (rfn h) - γ t) - ε' * ‖γ (rfn h) - γ t‖ : ℝ) : EReal) ≤
        φ (γ (rfn h))) :=
    hcomp_deriv.continuousAt.eventually (by change ∀ᶠ y in 𝓝 (γ (rfn 0)), _; rwa [hrfn0])
  have hev_Ioo : ∀ᶠ h in 𝓝 (0 : ℝ), rfn h ∈ Set.Ioo 0 δ₀ :=
    hrfn_deriv.continuousAt.eventually (hrfn0.symm ▸ isOpen_Ioo.mem_nhds ht₀)
  have hev2 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      1 ≤ -ξ (slope (γ ∘ rfn) 0 h) + ε' * ‖slope (γ ∘ rfn) 0 h‖ := by
    filter_upwards [nhdsWithin_le_nhds hev1, nhdsWithin_le_nhds hev_Ioo, self_mem_nhdsWithin]
      with h hh1 hh2 (hh_pos : 0 < h)
    rw [hφγ (rfn h) hh2, EReal.coe_le_coe_iff] at hh1
    have hσr : c₀ + σ * rfn h = c₀ + σ * t - h := by
      dsimp [rfn]
      rw [mul_sub, ← mul_assoc, hσ_sq, one_mul]
      ring
    rw [hσr] at hh1
    have hdiv := div_le_div_of_nonneg_right
      (show h ≤ -ξ (γ (rfn h) - γ t) + ε' * ‖γ (rfn h) - γ t‖ by linarith) hh_pos.le
    rw [div_self hh_pos.ne', add_div] at hdiv
    have hsl : slope (γ ∘ rfn) 0 h = h⁻¹ • (γ (rfn h) - γ t) := by
      rw [slope_def_module, sub_zero]
      dsimp only [Function.comp_apply]
      rw [hrfn0]
    have h1 : -ξ (γ (rfn h) - γ t) / h = -ξ (slope (γ ∘ rfn) 0 h) := by
      rw [hsl, map_smul, smul_eq_mul, neg_div, div_eq_inv_mul]
    have h2 : ε' * ‖γ (rfn h) - γ t‖ / h = ε' * ‖slope (γ ∘ rfn) 0 h‖ := by
      rw [hsl, norm_smul, Real.norm_of_nonneg (inv_pos.2 hh_pos).le]
      ring
    rwa [h1, h2] at hdiv
  have hslope_lim : Tendsto (slope (γ ∘ rfn) 0) (𝓝[>] 0) (𝓝 ((-σ) • deriv γ t)) :=
    (hasDerivAt_iff_tendsto_slope.1 hcomp_deriv).mono_left
      (nhdsWithin_mono 0 fun _ hh ↦ ne_of_gt hh)
  have hlim_le : 1 ≤ -ξ ((-σ) • deriv γ t) + ε' * ‖(-σ) • deriv γ t‖ :=
    ge_of_tendsto (((ξ.continuous.tendsto _).comp hslope_lim).neg.add
      (tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp hslope_lim))) hev2
  have hnorm_σ : ‖-σ‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlin : -(-σ * ξ (deriv γ t)) = σ * ξ (deriv γ t) := by ring
  rw [map_smul, smul_eq_mul, hlin, norm_smul, hnorm_σ, one_mul] at hlim_le
  have habs_σ : σ * ξ (deriv γ t) ≤ |ξ (deriv γ t)| := by
    rcases hσ with rfl | rfl <;> [simpa using le_abs_self _; simpa using neg_le_abs _]
  have hε'_bound : ε' * ‖deriv γ t‖ ≤ ε := by
    dsimp [ε']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (deriv γ t)]
  linarith

private lemma exists_one_sided_definable_subdiff_kl {D : Real.OMinimalStructure}
    (hPoly : D.IsPolynomiallyBounded) {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    (hbot : ∀ x, φ x ≠ ⊥)
    (hGφ : D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)})
    (x₀ : Fin n → ℝ) (c₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x ∈ Metric.ball x₀ (1 / 2), σ * ((φ x).toReal - c₀) ∈ Set.Ioo 0 η →
        ∀ ξ ∈ limitingSubdiff φ x, c * (σ * ((φ x).toReal - c₀)) ^ ρ ≤ ‖ξ‖ := by
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- Step 1: Build the `D`-definable level-subdifferential relation `A` over `(0, ∞)`.
  let hU_univ := IsDefinable.univ D (1 + (n + n))
  let mapφ (w : Fin (1 + (n + n)) → ℝ) : Fin (n + 1) → ℝ :=
    Fin.snoc (splitLeft (splitRight w)) (c₀ + σ * w 0)
  have hmapφ : D.IsDefinableMap Set.univ mapφ := by
    refine ⟨hU_univ, Fin.lastCases ?_ fun i ↦ ?_⟩
    · simpa [mapφ] using (IsDefinableFun.const hU_univ c₀).add
        ((IsDefinableFun.const hU_univ σ).mul (IsDefinableFun.proj hU_univ 0))
    · exact (IsDefinableFun.proj hU_univ (Fin.natAdd 1 (Fin.castAdd n i))).congr fun w _ ↦ by
        dsimp only [mapφ]
        rw [Fin.snoc_castSucc]
        rfl
  have hdist_def : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | dist (splitLeft (splitRight w)) x₀ ≤ 1} := by
    refine ((isDefinable_pi_Icc D (fun i ↦ x₀ i - 1) (fun i ↦ x₀ i + 1)).preimage_coord
      (fun i : Fin n ↦ Fin.natAdd 1 (Fin.castAdd n i))).of_eq (Set.ext fun w ↦ ?_)
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc, Function.comp_apply,
      dist_pi_le_iff zero_le_one, Real.dist_eq, abs_le]
    exact forall_congr' fun i ↦ by
      change (x₀ i - 1 ≤ w _ ∧ w _ ≤ x₀ i + 1) ↔ (-1 ≤ w _ - x₀ i ∧ w _ - x₀ i ≤ 1)
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let A : Set (Fin (1 + (n + n)) → ℝ) :=
    {w | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
      φ (splitLeft (splitRight w)) = ((c₀ + σ * w 0 : ℝ) : EReal) ∧
      coordDual (splitRight (splitRight w)) ∈ frechetSubdiff φ (splitLeft (splitRight w))}
  have hA_def : D.IsDefinable A := by
    have h3 : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ |
        φ (splitLeft (splitRight w)) = ((c₀ + σ * w 0 : ℝ) : EReal)} :=
      (IsDefinable.preimage_map hmapφ hGφ).of_eq (Set.ext fun w ↦ by
        simp only [mem_ofPred_eq, mem_univ, true_and, mapφ, Fin.init_snoc, Fin.snoc_last])
    have h4 :=
      (isDefinable_frechetSubdiff_graph (isDefinableEReal_iff.2 ⟨hbot, hGφ⟩)).preimage_splitRight
        (p := 1)
    exact (((IsDefinable.const_lt_coord D 0 (0 : Fin (1 + (n + n)))).inter hdist_def).inter
      (h3.inter h4)).of_eq (by
        ext w
        simp only [A, coordDual, mem_inter_iff, mem_ofPred_eq, and_assoc])
  have hmemA_of (u : Fin n → ℝ) (η_f : (Fin n → ℝ) →L[ℝ] ℝ)
      (hfr : η_f ∈ frechetSubdiff φ u) (hdist : dist u x₀ ≤ 1)
      (hpos : 0 < σ * ((φ u).toReal - c₀)) :
      Fin.append ![σ * ((φ u).toReal - c₀)] (Fin.append u (fun i ↦ η_f (Pi.single i 1))) ∈ A := by
    let tu := σ * ((φ u).toReal - c₀)
    have h0 : Fin.append ![tu] (Fin.append u (fun i ↦ η_f (Pi.single i 1))) 0 = tu := rfl
    have hφu : φ u = ((c₀ + σ * tu : ℝ) : EReal) := by
      have hlin : c₀ + σ * tu = (φ u).toReal := by
        dsimp [tu]
        rw [← mul_assoc, hσ_sq, one_mul]
        ring
      rw [hlin]
      exact (EReal.coe_toReal hfr.2.1 hfr.1).symm
    exact ⟨by rw [h0]; exact hpos,
      by simpa only [splitRight_append, splitLeft_append] using hdist,
      by rw [h0]; simpa only [splitRight_append, splitLeft_append] using hφu,
      by simpa only [splitRight_append, splitLeft_append, coordDual_of_clm] using hfr⟩
  -- Step 2: Dichotomize the `t`-projection of `A` on `(0, 1)`; in the disjoint case no
  -- limiting subgradient exists near `c₀`.
  obtain ⟨δ₀, hδ₀_mem, hsub | hdisj⟩ :=
    hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
      |>.exists_Ioc_subset_or_disjoint_Ioo zero_lt_one
  swap
  · refine ⟨δ₀ / 2, half_pos hδ₀_mem.1, 1, one_pos, 0, ⟨le_rfl, zero_lt_one⟩,
      fun x hx hval ξ hξ ↦ ?_⟩
    rcases hξ with ⟨_, _, u, η_seq, hmem, hu, hφu, _⟩
    have hball_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
      (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
        (Metric.mem_ball.1 hk).le.trans (by norm_num)
    have hval_ev : ∀ᶠ k in atTop, σ * ((φ (u k)).toReal - c₀) ∈ Set.Ioo 0 δ₀ :=
      (tendsto_const_nhds.mul (hφu.sub tendsto_const_nhds)).eventually
        (isOpen_Ioo.mem_nhds ⟨hval.1, hval.2.trans (half_lt_self hδ₀_mem.1)⟩)
    obtain ⟨k, hk_dist, hk_val⟩ := (hball_ev.and hval_ev).exists
    exact False.elim (Set.disjoint_left.1 hdisj hk_val
      ⟨_, hmemA_of (u k) (η_seq k) (hmem k) hk_dist hk_val.1⟩)
  -- Step 3: Select a near-minimal `D`-definable curve `(γ(t), v(t)) ∈ A_t` on `(0, δ₀)`.
  have hδ₀ : 0 < δ₀ := hδ₀_mem.1
  let gNorm (z : Fin (n + n) → ℝ) := ∑ i : Fin n, |splitRight z i|
  let Fset (t : ℝ) : Set ℝ := {r | ∃ z, Fin.append ![t] z ∈ A ∧ r = gNorm z}
  let g (t : ℝ) : ℝ := sInf (Fset t)
  have hgt_ne : ∀ t ∈ Set.Ioo 0 δ₀, (Fset t).Nonempty := fun t ht ↦ by
    obtain ⟨z, hz⟩ := hsub ht
    exact ⟨gNorm z, z, hz, rfl⟩
  have hgt_bdd (t : ℝ) : BddBelow (Fset t) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  have hg_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ g t := fun t ht ↦ le_csInf (hgt_ne t ht)
    (by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)) :=
    isDefinableFun_fiber_sInf_pi hA_def (IsDefinable.univ D (n + n)) (fun _ _ ↦ trivial)
      (isDefinableFun_l1Norm_subRight n) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsub
  obtain ⟨s, hs_map, hs_sel⟩ := exists_skolem_curve_of_fiber_sInf_pi hA_def
    (IsDefinable.univ D (n + n)) (fun _ _ ↦ trivial) (isDefinableFun_l1Norm_subRight n) hg_def
    fun t ht ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hgt_ne t ht)
        (lt_add_of_pos_right (g t) ht.1)
      exact ⟨z, hz, by linarith [hg_nonneg t ht]⟩
  let γ (t : ℝ) := splitLeft (s ![t])
  let v (t : ℝ) := splitRight (s ![t])
  have hU₀ : D.IsDefinable {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  -- Step 4: Obtain differentiability and `t * ‖γ'(t)‖ → 0` as `t → 0⁺`, then deduce the
  -- power-law lower bound on `g(t)` from `one_sided_frechet_curve_lb`.
  have hγ_coord (i : Fin n) : ∃ δi ∈ Set.Ioo 0 δ₀,
      (∀ t ∈ Set.Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
      Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := by
    have hdef_i : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0) i) :=
      ((hs_map.2 (Fin.castAdd n i)).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
        have hu : ![u 0] = u := by
          ext j
          fin_cases j
          rfl
        dsimp only [γ]
        rw [hu]
        rfl
    refine tendsto_mul_deriv_nhdsGT_zero_of_bounded hPoly hδ₀ hdef_i ⟨|x₀ i| + 1, fun t ht ↦ ?_⟩
    have hdist : dist (γ t) x₀ ≤ 1 := by
      simpa only [γ, splitRight_append] using (hs_sel t ht).1.2.1
    have hi : |γ t i - x₀ i| ≤ 1 := by
      simpa [Real.dist_eq] using (dist_pi_le_iff zero_le_one).1 hdist i
    linarith [abs_sub_abs_le_abs_sub (γ t i) (x₀ i)]
  choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
  let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty
    then Finset.univ.inf' h δc else δ₀ / 2
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
    · exact half_pos hδ₀
  have hδ₂_le (i : Fin n) : δ₂ ≤ δc i := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    simp only [δ₂, hne, ↓reduceDIte]
    exact Finset.inf'_le δc (Finset.mem_univ i)
  have hδ₂_lt : δ₂ < δ₀ := by
    dsimp [δ₂]
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
    · exact half_lt_self hδ₀
  have hcurve_ineq : ∀ t ∈ Set.Ioo 0 δ₂, 1 ≤ (2 * g t + t) * ‖deriv γ t‖ := fun t ht ↦ by
    have ht₀ : t ∈ Set.Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₂_lt⟩
    have hγ_deriv : HasDerivAt γ (deriv γ t) t := by
      have hpi := hasDerivAt_pi.2 fun i ↦
        (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt
      rw [hpi.deriv]
      exact hpi
    have hξ_mem : coordDual (v t) ∈ frechetSubdiff φ (γ t) := by
      simpa only [γ, v, splitRight_append] using (hs_sel t ht₀).1.2.2.2
    have hφγ : ∀ r ∈ Set.Ioo 0 δ₀, φ (γ r) = ((c₀ + σ * r : ℝ) : EReal) := fun r hr ↦ by
      have h := (hs_sel r hr).1.2.2.1
      rw [show Fin.append ![r] (s ![r]) 0 = r from rfl, splitRight_append] at h
      exact h
    calc 1 ≤ |coordDual (v t) (deriv γ t)| :=
          one_sided_frechet_curve_lb hσ ht₀ hγ_deriv hξ_mem hφγ
      _ = ‖coordDual (v t) (deriv γ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖coordDual (v t)‖ * ‖deriv γ t‖ := (coordDual (v t)).le_opNorm _
      _ ≤ (2 * g t + t) * ‖deriv γ t‖ := mul_le_mul_of_nonneg_right
          (by rw [norm_coordDual]; exact (hs_sel t ht₀).2) (norm_nonneg _)
  have ht_deriv_lim : Tendsto (fun t ↦ t * ‖deriv γ t‖) (𝓝[>] 0) (𝓝 0) := by
    have hnorm := (continuous_norm.tendsto (0 : Fin n → ℝ)).comp
      (tendsto_pi_nhds.2 fun i ↦ by simpa using hδc_lim i)
    rw [norm_zero] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₂_pos] with t ht
    have hderiv_pi : deriv γ t = fun i ↦ deriv (fun r ↦ γ r i) t :=
      (hasDerivAt_pi.2 fun i ↦
        (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt).deriv
    change ‖t • (fun i ↦ deriv (fun r ↦ γ r i) t)‖ = t * ‖deriv γ t‖
    rw [hderiv_pi, norm_smul, Real.norm_of_nonneg ht.1.le]
  obtain ⟨η₁, hη₁_pos, c, hc_pos, ρ, hρ_mem, hlb_all⟩ :=
    exists_rpow_lb_of_curve_ineq hPoly hδ₀ hδ₂_pos hδ₂_lt.le hg_def hg_nonneg hcurve_ineq
      ht_deriv_lim
  -- Step 5: Transfer the Fréchet lower bound to `limitingSubdiff` via approximating sequences.
  refine ⟨η₁ / 2, half_pos hη₁_pos, c, hc_pos, ρ, hρ_mem, fun x hx hval ξ hξ ↦ ?_⟩
  rcases hξ with ⟨_, _, u, η_seq, hmem, hu, hφu, hη_lim⟩
  have hdist_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
    (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
      (Metric.mem_ball.1 hk).le.trans (by norm_num)
  have hval_ev : ∀ᶠ k in atTop, σ * ((φ (u k)).toReal - c₀) ∈ Set.Ioo 0 η₁ :=
    (tendsto_const_nhds.mul (hφu.sub tendsto_const_nhds)).eventually
      (isOpen_Ioo.mem_nhds ⟨hval.1, hval.2.trans (half_lt_self hη₁_pos)⟩)
  have hseq_le : ∀ᶠ k in atTop, c * (σ * ((φ (u k)).toReal - c₀)) ^ ρ ≤ ‖η_seq k‖ := by
    filter_upwards [hdist_ev, hval_ev] with k hk_dist hk_val
    let vk (i : Fin n) := η_seq k (Pi.single i 1)
    have hnorm_eq : gNorm (Fin.append (u k) vk) = ‖η_seq k‖ := by
      dsimp [gNorm]
      rw [splitRight_append, ← norm_coordDual, coordDual_of_clm]
    exact (hlb_all _ hk_val).trans (hnorm_eq ▸ csInf_le (hgt_bdd _)
      ⟨Fin.append (u k) vk, hmemA_of (u k) (η_seq k) (hmem k) hk_dist hk_val.1, rfl⟩)
  have hlhs_lim : Tendsto (fun k ↦ c * (σ * ((φ (u k)).toReal - c₀)) ^ ρ) atTop
      (𝓝 (c * (σ * ((φ x).toReal - c₀)) ^ ρ)) :=
    tendsto_const_nhds.mul
      (((Real.hasDerivAt_rpow_const (Or.inl hval.1.ne')).continuousAt.tendsto).comp
        (tendsto_const_nhds.mul (hφu.sub tendsto_const_nhds)))
  exact le_of_tendsto_of_tendsto hlhs_lim ((continuous_norm.tendsto ξ).comp hη_lim) hseq_le

private lemma limitingSubdiff_congr_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EReal} {V : Set E} (hV : IsOpen V) (hfg : ∀ y ∈ V, f y = g y)
    {x : E} (hx : x ∈ V) :
    limitingSubdiff f x = limitingSubdiff g x := by
  have hfrechet : ∀ y ∈ V, frechetSubdiff f y = frechetSubdiff g y := fun y hy ↦ by
    ext ξ
    simp only [mem_frechetSubdiff_iff, hfg y hy]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
      eventually_congr (Filter.eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ by rw [hfg z hz])
  have hsub {f₁ f₂ : E → EReal} (heq : ∀ y ∈ V, f₁ y = f₂ y)
      (hfr : ∀ y ∈ V, frechetSubdiff f₁ y = frechetSubdiff f₂ y) :
      limitingSubdiff f₁ x ⊆ limitingSubdiff f₂ x := fun ξ hξ ↦ by
    rcases mem_limitingSubdiff_iff.1 hξ with ⟨hbot₁, htop₁, u, η_seq, hmem, hu, hval, hη⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hV.mem_nhds hx))
    refine mem_limitingSubdiff_iff.2 ⟨heq x hx ▸ hbot₁, heq x hx ▸ htop₁,
      fun k ↦ u (k + N), fun k ↦ η_seq (k + N),
      fun k ↦ hfr (u (k + N)) (hN (k + N) (Nat.le_add_left N k)) ▸ hmem (k + N),
      hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
    rw [← heq x hx]
    exact (hval.comp (tendsto_add_atTop_nat N)).congr fun k ↦
      congrArg EReal.toReal (heq (u (k + N)) (hN (k + N) (Nat.le_add_left N k)))
  exact Subset.antisymm (hsub hfg hfrechet)
    (hsub (fun y hy ↦ (hfg y hy).symm) (fun y hy ↦ (hfrechet y hy).symm))

/-- **Bolte–Daniilidis–Lewis Nonsmooth Subanalytic Subgradient Łojasiewicz Inequality (at any
finite domain point)**:
if `φ : E → EReal` on a finite-dimensional real normed space `E` never takes `⊥`, has subanalytic
finite-value graph `{p : E × ℝ | φ p.1 = (p.2 : EReal)}`, and is continuous on its closed domain
`{x : E | φ x ≠ ⊤}`, then at every `θ₀` with `φ θ₀ ≠ ⊤` there exist an open neighborhood `U` of
`θ₀`, `c > 0`, and `ρ ∈ Set.Ico 0 1` such that for all `θ ∈ U ∩ {x : E | φ x ≠ ⊤}` with
`(φ θ).toReal ≠ (φ θ₀).toReal`, every `ξ ∈ limitingSubdiff φ θ` satisfies
`c * |(φ θ).toReal - (φ θ₀).toReal| ^ ρ ≤ ‖ξ‖` (and hence
`≤ Metric.infDist 0 (limitingSubdiff φ θ)` whenever `(limitingSubdiff φ θ).Nonempty`). -/
theorem exists_subdiff_lojasiewiczAt_of_ne_top_of_isSubanalytic_graph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {θ₀ : E} (hbot : ∀ x, φ x ≠ ⊥)
    (hsub : IsSubanalytic {p : E × ℝ | φ p.1 = (p.2 : EReal)})
    (hclosed : IsClosed {x : E | φ x ≠ ⊤})
    (hcont : ContinuousOn (fun x ↦ (φ x).toReal) {x : E | φ x ≠ ⊤}) (htop : φ θ₀ ≠ ⊤) :
    ∃ U : Set E, IsOpen U ∧ θ₀ ∈ U ∧ ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ θ ∈ U ∩ {x : E | φ x ≠ ⊤}, (φ θ).toReal ≠ (φ θ₀).toReal →
        (∀ ξ ∈ limitingSubdiff φ θ, c * |(φ θ).toReal - (φ θ₀).toReal| ^ ρ ≤ ‖ξ‖) ∧
        ((limitingSubdiff φ θ).Nonempty →
          c * |(φ θ).toReal - (φ θ₀).toReal| ^ ρ ≤
            Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff φ θ)) := by
  classical
  let D := toOMinimalStructureOfRealExpansion isOMinimal_restrictedAnalytic_real
  let d := Module.finrank ℝ E
  let e := ((Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv).symm
  let x₀ := e.symm θ₀
  let B₁ := Metric.closedBall x₀ 1
  -- Step 1: Truncate the graph of `φ` to the compact box `e '' B₁`, obtaining `ℝ_an`-definability
  -- of the localized functional `φ_loc` on `Fin d → ℝ`.
  obtain ⟨heB₁_semi, _⟩ := isSemianalytic_pullback_box e.symm x₀
  have heB₁_comp : IsCompact (e '' B₁) := (isCompact_closedBall x₀ 1).image e.continuous
  have heB₁_eq : e '' B₁ = e.symm ⁻¹' B₁ := e.toEquiv.image_eq_preimage_symm B₁
  let S := {p : E × ℝ | φ p.1 = (p.2 : EReal)} ∩ ((e '' B₁) ×ˢ Set.univ)
  have hS_sub := hsub.inter <|
    IsSubanalytic.of_isSemianalytic ((heB₁_eq ▸ heB₁_semi).prod TauCeti.isSemianalytic_univ)
  have hS_bdd : Bornology.IsBounded S := by
    have hY₁_bdd := ((heB₁_comp.inter_right hclosed).image_of_continuousOn
      (hcont.mono Set.inter_subset_right)).isBounded
    refine (Bornology.isBounded_prod.2
      (Or.inr (Or.inr ⟨heB₁_comp.isBounded, hY₁_bdd⟩))).subset fun p hp ↦ ?_
    have hpφ : φ p.1 = (p.2 : EReal) := hp.1
    exact ⟨hp.2.1, p.1, ⟨hp.2.1, show φ p.1 ≠ ⊤ by rw [hpφ]; exact EReal.coe_ne_top p.2⟩,
      show (φ p.1).toReal = p.2 by rw [hpφ, EReal.toReal_coe]⟩
  let φ_loc (x : Fin d → ℝ) := if x ∈ B₁ then φ (e x) else ⊤
  have hbot_loc (x : Fin d → ℝ) : φ_loc x ≠ ⊥ := by
    dsimp [φ_loc]
    split_ifs <;> [exact hbot (e x); simp]
  have hG_loc : D.IsDefinable
      {z : Fin (d + 1) → ℝ | φ_loc (Fin.init z) = (z (Fin.last d) : EReal)} :=
    (isDefinable_restrictedAnalytic_of_isBounded_isSubanalytic (finSnocEquiv d e) hS_bdd
      hS_sub).of_eq (Set.ext fun z ↦ by by_cases hz : Fin.init z ∈ B₁ <;> simp [S, φ_loc, hz])
  -- Step 2: Apply the one-sided definable KL bound on both sides `σ = ±1` and combine constants.
  let c₀ := (φ θ₀).toReal
  obtain ⟨η₁, hη₁, c₁, hc₁, ρ₁, hρ₁, hpos_bound⟩ :=
    exists_one_sided_definable_subdiff_kl Real.isPolynomiallyBounded_restrictedAnalytic
      hbot_loc hG_loc x₀ c₀ (Or.inl rfl)
  obtain ⟨η₂, hη₂, c₂, hc₂, ρ₂, hρ₂, hneg_bound⟩ :=
    exists_one_sided_definable_subdiff_kl Real.isPolynomiallyBounded_restrictedAnalytic
      hbot_loc hG_loc x₀ c₀ (Or.inr rfl)
  let η := min (min η₁ η₂) 1
  let ρ := max ρ₁ ρ₂
  let c_pi := min c₁ c₂
  let C_e := max ‖(e : (Fin d → ℝ) →L[ℝ] E)‖ 1
  have hC_e : 0 < C_e := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨W, hW_open, hθ₀W, hW_sub⟩ :=
    continuousOn_iff.1 hcont θ₀ htop (Metric.ball c₀ η) Metric.isOpen_ball
      (Metric.mem_ball_self (lt_min (lt_min hη₁ hη₂) one_pos))
  -- Step 3: Pull back subgradients from `E` to `Fin d → ℝ` via `e` and deduce the `infDist` bound.
  let V_pi := Metric.ball x₀ (1 / 2)
  refine ⟨(e.symm ⁻¹' V_pi) ∩ W, (Metric.isOpen_ball.preimage e.symm.continuous).inter hW_open,
    ⟨by simp [V_pi, x₀], hθ₀W⟩, c_pi / C_e, div_pos (lt_min hc₁ hc₂) hC_e, ρ,
    ⟨le_trans hρ₁.1 (le_max_left _ _), max_lt hρ₁.2 hρ₂.2⟩,
    fun θ ⟨⟨hθ_V, hθ_W⟩, hθ_top⟩ hne ↦ ?_⟩
  have hbound_all (ξ : E →L[ℝ] ℝ) (hξ : ξ ∈ limitingSubdiff φ θ) :
      (c_pi / C_e) * |(φ θ).toReal - c₀| ^ ρ ≤ ‖ξ‖ := by
    let x := e.symm θ
    have hex : e x = θ := e.apply_symm_apply θ
    have hloc_open_eq : ∀ y ∈ V_pi, φ_loc y = φ (e y) := fun y hy ↦ by
      have hyB₁ : y ∈ B₁ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hy)
      simp [φ_loc, hyB₁]
    let ξ_pi : (Fin d → ℝ) →L[ℝ] ℝ := ξ.comp (e : (Fin d → ℝ) →L[ℝ] E)
    have hξ_pi_mem : ξ_pi ∈ limitingSubdiff φ_loc x := by
      rw [limitingSubdiff_congr_of_isOpen Metric.isOpen_ball hloc_open_eq hθ_V]
      exact (mem_limitingSubdiff_comp_continuousLinearEquiv e).2 (hex.symm ▸ hξ)
    have hφ_loc_eq : φ_loc x = φ θ := (hloc_open_eq x hθ_V).trans (congrArg φ hex)
    have hlt_η : |(φ θ).toReal - c₀| < η := by
      simpa [Metric.mem_ball, Real.dist_eq] using hW_sub ⟨hθ_W, hθ_top⟩
    have hle1 : |(φ θ).toReal - c₀| ≤ 1 := (hlt_η.trans_le (min_le_right _ _)).le
    have hone (σ ησ cσ ρσ : ℝ) (hcs : 0 < cσ) (hcmin : c_pi ≤ cσ) (hρle : ρσ ≤ ρ)
        (hηle : η ≤ ησ) (habs : |(φ θ).toReal - c₀| = σ * ((φ_loc x).toReal - c₀))
        (hb : σ * ((φ_loc x).toReal - c₀) ∈ Set.Ioo 0 ησ →
          cσ * (σ * ((φ_loc x).toReal - c₀)) ^ ρσ ≤ ‖ξ_pi‖) :
        c_pi * |(φ θ).toReal - c₀| ^ ρ ≤ ‖ξ_pi‖ := by
      have hp : 0 < σ * ((φ_loc x).toReal - c₀) := habs ▸ abs_pos.2 (sub_ne_zero.2 hne)
      rw [habs]
      exact (mul_le_mul hcmin (Real.rpow_le_rpow_of_exponent_ge hp (habs ▸ hle1) hρle)
        (Real.rpow_nonneg hp.le _) hcs.le).trans (hb ⟨hp, habs ▸ hlt_η.trans_le hηle⟩)
    have hpi_bound : c_pi * |(φ θ).toReal - c₀| ^ ρ ≤ ‖ξ_pi‖ := by
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hne) with hneg | hpos
      · exact hone (-1) η₂ c₂ ρ₂ hc₂ (min_le_right _ _) (le_max_right _ _)
          ((min_le_left _ _).trans (min_le_right _ _))
          (by rw [abs_of_neg hneg, hφ_loc_eq]; ring)
          (fun hv ↦ hneg_bound x hθ_V hv ξ_pi hξ_pi_mem)
      · exact hone 1 η₁ c₁ ρ₁ hc₁ (min_le_left _ _) (le_max_left _ _)
          ((min_le_left _ _).trans (min_le_left _ _))
          (by rw [abs_of_pos hpos, hφ_loc_eq, one_mul])
          (fun hv ↦ hpos_bound x hθ_V hv ξ_pi hξ_pi_mem)
    have hop : ‖ξ_pi‖ ≤ ‖ξ‖ * C_e :=
      (ξ.opNorm_comp_le (e : (Fin d → ℝ) →L[ℝ] E)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg ξ))
    rw [div_mul_eq_mul_div, div_le_iff₀ hC_e]
    exact hpi_bound.trans hop
  refine ⟨hbound_all, fun hne_sub ↦ (Metric.le_infDist hne_sub).2 fun ξ hξ ↦ ?_⟩
  rw [dist_zero_left]
  exact hbound_all ξ hξ

/-- **Bolte–Daniilidis–Lewis Nonsmooth Subanalytic Subgradient Łojasiewicz Inequality (at a
limiting critical point)**:
specialization of `exists_subdiff_lojasiewiczAt_of_ne_top_of_isSubanalytic_graph` when
`(0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ θ₀`. -/
theorem exists_subdiff_lojasiewiczAt_of_isSubanalytic_graph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → EReal} {θ₀ : E} (hbot : ∀ x, φ x ≠ ⊥)
    (hsub : IsSubanalytic {p : E × ℝ | φ p.1 = (p.2 : EReal)})
    (hclosed : IsClosed {x : E | φ x ≠ ⊤})
    (hcont : ContinuousOn (fun x ↦ (φ x).toReal) {x : E | φ x ≠ ⊤})
    (hcrit : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ θ₀) :
    ∃ U : Set E, IsOpen U ∧ θ₀ ∈ U ∧ ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ θ ∈ U ∩ {x : E | φ x ≠ ⊤}, (φ θ).toReal ≠ (φ θ₀).toReal →
        (∀ ξ ∈ limitingSubdiff φ θ, c * |(φ θ).toReal - (φ θ₀).toReal| ^ ρ ≤ ‖ξ‖) ∧
        ((limitingSubdiff φ θ).Nonempty →
          c * |(φ θ).toReal - (φ θ₀).toReal| ^ ρ ≤
            Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff φ θ)) :=
  exists_subdiff_lojasiewiczAt_of_ne_top_of_isSubanalytic_graph hbot hsub hclosed hcont
    (ne_top_of_mem_limitingSubdiff hcrit)

end SubanalyticSubdiffKL

/-! ### Nonsmooth Transcendental Subanalytic KL Witness -/

section Witnesses

/-- `[Nontrivial]` nonsmooth transcendental subanalytic KL witness: on `ℝ`, the indicator
objective `φ x = charIndicator (Metric.closedBall 0 1) x + (|Real.sin x| : EReal)` has subanalytic
graph, closed effective domain `[-1, 1]`, non-differentiable real part at `0`, limiting critical
point `0 ∈ limitingSubdiff φ 0`, and satisfies the two-sided subanalytic limiting-subdifferential
Łojasiewicz inequality at `0`. -/
theorem exists_nontrivial_subanalytic_nonsmooth_kl :
    let K := Metric.closedBall (0 : ℝ) 1
    let φ : ℝ → EReal := fun x ↦ charIndicator K x + ((|Real.sin x| : ℝ) : EReal)
    (∀ x, φ x ≠ ⊥) ∧
    IsSubanalytic {p : ℝ × ℝ | φ p.1 = (p.2 : EReal)} ∧
    {x : ℝ | φ x ≠ ⊤} = K ∧
    IsClosed {x : ℝ | φ x ≠ ⊤} ∧
    ContinuousOn (fun x ↦ (φ x).toReal) {x : ℝ | φ x ≠ ⊤} ∧
    ¬ DifferentiableAt ℝ (fun x ↦ (φ x).toReal) 0 ∧
    (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ 0 ∧
    (∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧ ∃ c > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ θ ∈ U ∩ {x : ℝ | φ x ≠ ⊤}, (φ θ).toReal ≠ (φ 0).toReal →
        (∀ ξ ∈ limitingSubdiff φ θ, c * |(φ θ).toReal - (φ 0).toReal| ^ ρ ≤ ‖ξ‖) ∧
        ((limitingSubdiff φ θ).Nonempty →
          c * |(φ θ).toReal - (φ 0).toReal| ^ ρ ≤
            Metric.infDist (0 : ℝ →L[ℝ] ℝ) (limitingSubdiff φ θ))) := by
  let K := Metric.closedBall (0 : ℝ) 1
  let φ : ℝ → EReal := fun x ↦ charIndicator K x + ((|Real.sin x| : ℝ) : EReal)
  -- Step 1: Verify effective domain, closedness, and continuity on `K = [-1, 1]`.
  have hbot (x : ℝ) : φ x ≠ ⊥ := by
    by_cases hx : x ∈ K <;>
      simp [φ, hx, EReal.coe_ne_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hdom : {x : ℝ | φ x ≠ ⊤} = K := by
    ext x
    by_cases hx : x ∈ K <;> simp [φ, hx]
  have hclosed : IsClosed {x : ℝ | φ x ≠ ⊤} := hdom ▸ Metric.isClosed_closedBall
  have htoReal (x : ℝ) (hx : x ∈ K) : (φ x).toReal = |Real.sin x| := by simp [φ, hx]
  have hcont : ContinuousOn (fun x ↦ (φ x).toReal) {x : ℝ | φ x ≠ ⊤} :=
    hdom ▸ Real.continuous_sin.abs.continuousOn.congr htoReal
  -- Step 2: Establish subanalyticity of the finite-value graph via semianalytic map composition.
  have hsub : IsSubanalytic {p : ℝ × ℝ | φ p.1 = (p.2 : EReal)} := by
    have hgraph_eq : {p : ℝ × ℝ | φ p.1 = (p.2 : EReal)} = K.graphOn (fun x ↦ |Real.sin x|) := by
      ext ⟨x, y⟩
      by_cases hx : x ∈ K <;>
        simp [φ, hx, mem_graphOn, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have habs_sin : TauCeti.IsSemianalyticMap (fun x : ℝ ↦ |Real.sin x|) :=
      TauCeti.isSemianalyticMap_abs.comp_analyticOnNhd fun _ _ ↦ Real.analyticAt_sin
    exact hgraph_eq ▸ IsSubanalytic.of_isSemianalytic
      (habs_sin.isSemianalyticOn (isSemianalytic_closedBall_innerProductSpace 0 1)
        |>.isSemianalytic_graphOn)
  -- Step 3: Verify `0 ∈ limitingSubdiff φ 0`, non-differentiability at `0`, and the KL bound.
  have hφ0 : φ 0 = 0 := by simp [φ, K]
  have hcrit : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ 0 := by
    refine zero_mem_limitingSubdiff_of_isMinOn (hbot 0) (by rw [hφ0]; exact EReal.zero_ne_top)
      univ_mem fun x _ ↦ ?_
    rw [hφ0]
    by_cases hx : x ∈ K <;> simp [φ, hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hnot_diff : ¬ DifferentiableAt ℝ (fun x ↦ (φ x).toReal) 0 := fun hdiff ↦ by
    have harcsin : DifferentiableAt ℝ Real.arcsin 0 :=
      Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩
    have hcomp : DifferentiableAt ℝ (fun y ↦ (φ (Real.arcsin y)).toReal) 0 :=
      (Real.arcsin_zero.symm ▸ hdiff).comp 0 harcsin
    have hev_arc : ∀ᶠ y in 𝓝 (0 : ℝ), Real.arcsin y ∈ K :=
      (harcsin.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)).mono fun y hy ↦
        Metric.ball_subset_closedBall (by simpa [Real.arcsin_zero] using hy)
    exact not_differentiableAt_abs_zero <| hcomp.congr_of_eventuallyEq <|
      (hev_arc.and (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).mono
        fun y ⟨harcK, hy⟩ ↦ by dsimp only; rw [htoReal _ harcK, Real.sin_arcsin hy.1.le hy.2.le]
  exact ⟨hbot, hsub, hdom, hclosed, hcont, hnot_diff, hcrit,
    exists_subdiff_lojasiewiczAt_of_isSubanalytic_graph hbot hsub hclosed hcont hcrit⟩

end Witnesses

end PaperLib.Optimization.VariationalAnalysis
