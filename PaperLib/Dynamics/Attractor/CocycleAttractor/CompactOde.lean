module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Local Mild Solutions and Continuation over Compact Base Flows

Uniform local existence, uniqueness, continuous dependence, and bounded global continuation for
mild cocycle variation-of-constants problems driven by a continuous linear propagator `U` and a
uniformly locally Lipschitz perturbation `F` over a compact continuous flow `(Y, ℝ, σ)`.

## Main declarations

- `PaperLib.ODE.IsLinearPropagator`, `PaperLib.ODE.isLinearPropagator_def`,
  `PaperLib.ODE.isLinearPropagator_iff`, `PaperLib.ODE.IsLinearPropagator.id_zero`,
  `PaperLib.ODE.IsLinearPropagator.continuousOn`, `PaperLib.ODE.isLinearPropagator_const_id`:
  continuous linear propagators and their API.
- `PaperLib.ODE.IsUniformlyLocallyLipschitzOn`, `PaperLib.ODE.isUniformlyLocallyLipschitzOn_def`,
  `PaperLib.ODE.isUniformlyLocallyLipschitzOn_iff`: uniformly locally Lipschitz forcing maps on
  `Y × E`.
- `PaperLib.ODE.IsMildCocycleSolOn`, `PaperLib.ODE.isMildCocycleSolOn_def`,
  `PaperLib.ODE.isMildCocycleSolOn_iff`: mild variation-of-constants cocycle solutions on `[0, T]`.
- `PaperLib.ODE.eqOn_of_isMildCocycleSolOn`: Grönwall uniqueness of mild cocycle solutions on
  `[0, T]`.
- `PaperLib.ODE.exists_local_mild_cocycle_of_compactSpace`: uniform local existence, uniqueness,
  ball trapping, and joint continuity over compact base flows.
- `PaperLib.ODE.exists_maximal_mildCocycleSolOn_of_compactSpace`: maximal interval extension and
  bounded global continuation over compact base flows.
- `PaperLib.ODE.existsUnique_global_mild_cocycle_of_compactSpace`: global existence, uniqueness,
  cocycle property, and joint continuity on `[0, ∞) × E × Y` under a priori bounds and linear
  cocycle law.
- `PaperLib.ODE.isMildCocycleSolOn_id_iff`: equivalence with classical right/interval derivatives
  when `U = id`.
- `PaperLib.ODE.realTranslationFlow`, `PaperLib.ODE.not_exists_local_mild_cocycle_translationFlow`:
  non-compact counterexample showing compactness of `Y` is sharp.

## References

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Applied Mathematical Sciences 44, Springer-Verlag, New York, 1983
  (DOI: 10.1007/978-1-4612-5561-1, ISBN: 978-1-4612-5563-5).
- G. R. Sell, *Topological Dynamics and Ordinary Differential Equations*,
  Van Nostrand Reinhold, London, 1971.
- P. E. Kloeden and M. Rasmussen, *Nonautonomous Dynamical Systems*,
  Mathematical Surveys and Monographs 176, American Mathematical Society, 2011
  (DOI: 10.1090/surv/176, ISBN: 978-0-8218-6871-3).
- C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed.,
  Texts in Applied Mathematics 34, Springer, New York, 2006
  (DOI: 10.1007/0-387-35794-7, ISBN: 978-0-387-30769-5).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped NNReal

namespace PaperLib.ODE

/-! ### 1. Linear Propagators, Uniformly Locally Lipschitz Fields, and Mild Solutions -/

section Definitions

section LinearPropagatorDef

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- A family of bounded linear operators `U : ℝ → Y → (E →L[ℝ] E)` is a **continuous linear
propagator** over `(Y, ℝ, σ)` if `U 0 y = id` for all `y : Y` and `(t, x, y) ↦ U t y x` is
jointly continuous on `[0, ∞) × E × Y`. -/
def IsLinearPropagator (_σ : Flow ℝ Y) (U : ℝ → Y → (E →L[ℝ] E)) : Prop :=
  (∀ y, U 0 y = ContinuousLinearMap.id ℝ E) ∧
    ContinuousOn (fun p : ℝ × E × Y ↦ U p.1 p.2.2 p.2.1) (Ici 0 ×ˢ univ ×ˢ univ)

/-- Defining equality for `PaperLib.ODE.IsLinearPropagator`. -/
theorem isLinearPropagator_def (σ : Flow ℝ Y) (U : ℝ → Y → (E →L[ℝ] E)) :
    IsLinearPropagator σ U =
      ((∀ y, U 0 y = ContinuousLinearMap.id ℝ E) ∧
        ContinuousOn (fun p : ℝ × E × Y ↦ U p.1 p.2.2 p.2.1) (Ici 0 ×ˢ univ ×ˢ univ)) := by
  rfl

/-- Equivalence characterization of `PaperLib.ODE.IsLinearPropagator`. -/
@[grind =]
theorem isLinearPropagator_iff {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} :
    IsLinearPropagator σ U ↔
      (∀ y, U 0 y = ContinuousLinearMap.id ℝ E) ∧
        ContinuousOn (fun p : ℝ × E × Y ↦ U p.1 p.2.2 p.2.1) (Ici 0 ×ˢ univ ×ˢ univ) := Iff.rfl

/-- Initial identity property of a continuous linear propagator. -/
theorem IsLinearPropagator.id_zero {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) (y : Y) : U 0 y = ContinuousLinearMap.id ℝ E := hU.1 y

/-- Joint strong continuity of a continuous linear propagator on `[0, ∞) × E × Y`. -/
theorem IsLinearPropagator.continuousOn {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) :
    ContinuousOn (fun p : ℝ × E × Y ↦ U p.1 p.2.2 p.2.1) (Ici 0 ×ˢ univ ×ˢ univ) := hU.2

/-- The constant identity operator family is a continuous linear propagator over any flow. -/
theorem isLinearPropagator_const_id (σ : Flow ℝ Y) :
    IsLinearPropagator σ (fun _ _ ↦ ContinuousLinearMap.id ℝ E) :=
  ⟨fun _ ↦ rfl, (continuous_fst.comp continuous_snd).continuousOn⟩

end LinearPropagatorDef

section UniformLipschitzDef

variable {E Y : Type*} [SeminormedAddCommGroup E] [TopologicalSpace Y]

/-- A map `F : Y → E → E` is **uniformly locally Lipschitz** in the state variable if it is
jointly continuous on `Y × E` and Lipschitz on every bounded subset `B ⊆ E` with a Lipschitz
constant independent of `y : Y`. -/
def IsUniformlyLocallyLipschitzOn (F : Y → E → E) : Prop :=
  Continuous (uncurry F) ∧
    ∀ B : Set E, Bornology.IsBounded B → ∃ L : ℝ≥0, ∀ y : Y, LipschitzOnWith L (F y) B

/-- Defining equality for `PaperLib.ODE.IsUniformlyLocallyLipschitzOn`. -/
theorem isUniformlyLocallyLipschitzOn_def (F : Y → E → E) :
    IsUniformlyLocallyLipschitzOn F =
      (Continuous (uncurry F) ∧
        ∀ B : Set E, Bornology.IsBounded B → ∃ L : ℝ≥0, ∀ y : Y, LipschitzOnWith L (F y) B) := by
  rfl

/-- Equivalence characterization of `PaperLib.ODE.IsUniformlyLocallyLipschitzOn`. -/
@[grind =]
theorem isUniformlyLocallyLipschitzOn_iff {F : Y → E → E} :
    IsUniformlyLocallyLipschitzOn F ↔
      Continuous (uncurry F) ∧
        ∀ B : Set E, Bornology.IsBounded B → ∃ L : ℝ≥0, ∀ y : Y, LipschitzOnWith L (F y) B :=
  Iff.rfl

/-- Joint continuity of a uniformly locally Lipschitz map. -/
theorem IsUniformlyLocallyLipschitzOn.continuous {F : Y → E → E}
    (hF : IsUniformlyLocallyLipschitzOn F) : Continuous (uncurry F) := hF.1

/-- Uniform Lipschitz constant on bounded sets for `PaperLib.ODE.IsUniformlyLocallyLipschitzOn`. -/
theorem IsUniformlyLocallyLipschitzOn.lipschitzOnWith {F : Y → E → E}
    (hF : IsUniformlyLocallyLipschitzOn F) {B : Set E} (hB : Bornology.IsBounded B) :
    ∃ L : ℝ≥0, ∀ y : Y, LipschitzOnWith L (F y) B := hF.2 B hB

end UniformLipschitzDef

section MildSolDef

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- A curve `u : ℝ → E` is a **mild cocycle solution** on `[0, T]` starting at `(x, y)` if
`u` is continuous on `[0, T]` and satisfies the variation-of-constants integral equation
`u t = U t y x + ∫ s in 0..t, U (t - s) (σ s y) (F (σ s y) (u s))` for all `t ∈ [0, T]`. -/
def IsMildCocycleSolOn (σ : Flow ℝ Y) (U : ℝ → Y → (E →L[ℝ] E)) (F : Y → E → E)
    (x : E) (y : Y) (T : ℝ) (u : ℝ → E) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (u s))

/-- Defining equality for `PaperLib.ODE.IsMildCocycleSolOn`. -/
theorem isMildCocycleSolOn_def (σ : Flow ℝ Y) (U : ℝ → Y → (E →L[ℝ] E)) (F : Y → E → E)
    (x : E) (y : Y) (T : ℝ) (u : ℝ → E) :
    IsMildCocycleSolOn σ U F x y T u =
      (ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (u s))) := by
  rfl

/-- Equivalence characterization of `PaperLib.ODE.IsMildCocycleSolOn`. -/
@[grind =]
theorem isMildCocycleSolOn_iff {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} {F : Y → E → E}
    {x : E} {y : Y} {T : ℝ} {u : ℝ → E} :
    IsMildCocycleSolOn σ U F x y T u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (u s)) := Iff.rfl

variable {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} {F : Y → E → E} {x : E} {y : Y} {T T' : ℝ}
  {u v : ℝ → E}

/-- Continuity on `[0, T]` extracted from `PaperLib.ODE.IsMildCocycleSolOn`. -/
theorem IsMildCocycleSolOn.continuousOn (hu : IsMildCocycleSolOn σ U F x y T u) :
    ContinuousOn u (Icc 0 T) := hu.1

/-- Variation-of-constants integral identity at `t ∈ [0, T]` for
`PaperLib.ODE.IsMildCocycleSolOn`. -/
theorem IsMildCocycleSolOn.eq_integral (hu : IsMildCocycleSolOn σ U F x y T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (u s)) := hu.2 t ht

/-- Initial value `u 0 = x` for `PaperLib.ODE.IsMildCocycleSolOn` when `0 ≤ T`. -/
theorem IsMildCocycleSolOn.apply_zero (hu : IsMildCocycleSolOn σ U F x y T u)
    (hU : IsLinearPropagator σ U) (hT : 0 ≤ T) : u 0 = x := by
  simpa [hU.id_zero y] using hu.eq_integral ⟨le_rfl, hT⟩

/-- Restriction of `PaperLib.ODE.IsMildCocycleSolOn` to a shorter interval `[0, T']`
(`T' ≤ T`). -/
theorem IsMildCocycleSolOn.mono (hu : IsMildCocycleSolOn σ U F x y T u) (hT' : T' ≤ T) :
    IsMildCocycleSolOn σ U F x y T' u :=
  ⟨hu.continuousOn.mono (Icc_subset_Icc_right hT'),
    fun _ ht ↦ hu.eq_integral ⟨ht.1, ht.2.trans hT'⟩⟩

/-- Congruence of `PaperLib.ODE.IsMildCocycleSolOn` for curves agreeing on `[0, T]`. -/
theorem IsMildCocycleSolOn.congr (hu : IsMildCocycleSolOn σ U F x y T u)
    (huv : EqOn v u (Icc 0 T)) : IsMildCocycleSolOn σ U F x y T v := by
  refine ⟨hu.continuousOn.congr huv, fun t ht ↦ ?_⟩
  rw [huv ht, hu.eq_integral ht]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; rw [huv ⟨hs.1, hs.2.trans ht.2⟩]

/-- Any curve taking value `x` at `0` is a degenerate mild cocycle solution on `[0, 0]`. -/
theorem isMildCocycleSolOn_zero (hU : IsLinearPropagator σ U) (hx : u 0 = x) :
    IsMildCocycleSolOn σ U F x y 0 u := by
  refine ⟨by rw [Icc_self (0 : ℝ)]; exact continuousOn_singleton (f := u) (a := (0 : ℝ)),
    fun t ht ↦ ?_⟩
  obtain rfl : t = 0 := le_antisymm ht.2 ht.1; simp [hx, hU.id_zero y]

end MildSolDef

end Definitions

/-! ### 2. Propagator Bounds, Tube Estimates, and Contraction Setup -/

section Helpers

/-- Uniform norm bound on `F y u` for `y : Y` and `u ∈ closedBall c R` when `Y` is compact. -/
private lemma exists_norm_field_le_of_compactSpace {E Y : Type*} [NormedAddCommGroup E]
    [TopologicalSpace Y] [CompactSpace Y] {F : Y → E → E}
    (hF : IsUniformlyLocallyLipschitzOn F) (c : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, ∃ M_F : ℝ, 0 ≤ M_F ∧
      (∀ y : Y, LipschitzOnWith L (F y) (closedBall c R)) ∧
      (∀ y : Y, ∀ u ∈ closedBall c R, ‖F y u‖ ≤ M_F) := by
  obtain ⟨L, hL⟩ := hF.lipschitzOnWith isBounded_closedBall
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine ⟨L, (L : ℝ) * R + max M₀ 0, by positivity, hL, fun y u hu ↦ ?_⟩
  have hlip : ‖F y u - F y c‖ ≤ (L : ℝ) * R := by
    rw [← dist_eq_norm]
    exact ((hL y).dist_le_mul u hu c (mem_closedBall_self hR)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.1 hu) L.2)
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hlip ((hM₀ y trivial).trans (le_max_left _ _)))

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- Uniform Banach–Steinhaus operator bound for `U t y` on `[0, T] × Y` when `Y` is compact. -/
private lemma exists_norm_propagator_le_of_compactSpace [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U) (T : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ y : Y, ‖U t y‖ ≤ M := by
  have hpt : ∀ v : E, ∃ C : ℝ,
      ∀ q : (Icc (0 : ℝ) T ×ˢ (univ : Set Y)), ‖U q.1.1 q.1.2 v‖ ≤ C := by
    intro v
    have hcont : ContinuousOn (fun p : ℝ × Y ↦ U p.1 p.2 v) (Icc 0 T ×ˢ univ) :=
      hU.continuousOn.comp
        (continuous_fst.continuousOn.prodMk (continuousOn_const.prodMk continuous_snd.continuousOn))
        fun p (hp : p ∈ Icc 0 T ×ˢ univ) ↦ ⟨hp.1.1, trivial, trivial⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont
    exact ⟨C, fun q ↦ hC q.1 q.2⟩
  obtain ⟨C', hC'⟩ :=
    banach_steinhaus (g := fun q : (Icc (0 : ℝ) T ×ˢ (univ : Set Y)) ↦ U q.1.1 q.1.2) hpt
  exact ⟨max C' 1, le_max_right _ _, fun t ht y ↦
    (hC' ⟨(t, y), ⟨ht, trivial⟩⟩).trans (le_max_left _ _)⟩

/-- Compact tube-lemma bound keeping `U t y x` within `r / 2` of `x₀` for small `t` and `x` near
`x₀` uniformly over compact `Y`. -/
private lemma exists_closedBall_time_bound_propagator [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∃ T₀ > (0 : ℝ), T₀ ≤ 1 ∧
      ∀ t ∈ Icc 0 T₀, ∀ x ∈ closedBall x₀ δ, ∀ y : Y, ‖U t y x - x₀‖ ≤ r / 2 := by
  let J := Icc (0 : ℝ) 1
  have hJ_cont : Continuous (fun p : (J × E) × Y ↦ U p.1.1.1 p.2 p.1.2) :=
    hU.continuousOn.comp_continuous
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      fun p ↦ ⟨p.1.1.2.1, trivial, trivial⟩
  let W : Set ((J × E) × Y) := { p | dist (U p.1.1.1 p.2 p.1.2) x₀ < r / 2 }
  let p₀ : J × E := (⟨0, le_rfl, zero_le_one⟩, x₀)
  obtain ⟨V, W_Y, hV_open, _, hp₀V, hY_sub, hVW⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (isOpen_lt (hJ_cont.dist continuous_const) continuous_const)
    (fun p (hp : p ∈ ({p₀} : Set (J × E)) ×ˢ (univ : Set Y)) ↦ by
      obtain ⟨ht, hx⟩ := Prod.mk.inj (mem_singleton_iff.1 hp.1)
      change dist (U p.1.1.1 p.2 p.1.2) x₀ < r / 2
      rw [ht, hx]
      change dist (U 0 p.2 x₀) x₀ < r / 2
      rw [hU.id_zero p.2, ContinuousLinearMap.id_apply, dist_self]; exact half_pos hr)
  obtain ⟨A, B, hA_open, hB_open, hp₀A, hp₀B, hAB⟩ :=
    isOpen_prod_iff.1 hV_open p₀.1 p₀.2 (hp₀V (mem_singleton p₀))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hA_open p₀.1 hp₀A
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 hB_open p₀.2 hp₀B
  refine ⟨min (ε₂ / 2) (r / 2), lt_min (half_pos hε₂) (half_pos hr), min (ε₁ / 2) 1,
    lt_min (half_pos hε₁) zero_lt_one, min_le_right _ _, fun t ht x hx y ↦ ?_⟩
  have htJ : t ∈ J := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have htA : (⟨t, htJ⟩ : J) ∈ A := hball₁ <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε₁)
  have hxB : x ∈ B := hball₂ <| by
    rw [Metric.mem_ball]
    exact (mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₂))
  have hmem : ((⟨t, htJ⟩, x), y) ∈ W := hVW ⟨hAB ⟨htA, hxB⟩, hY_sub (mem_univ y)⟩
  rw [← dist_eq_norm]; exact hmem.le

/-- Continuity of the mild integrand `(t, s) ↦ U (t - s) (σ s y) (g s)` on the compact triangle
`{(t, s) | 0 ≤ s ∧ s ≤ t ∧ t ≤ T}` for a continuous curve `g` on `[0, T]`. -/
private lemma continuousOn_mildKernel {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) {g : ℝ → E} {T : ℝ} (hg : ContinuousOn g (Icc 0 T)) (y : Y) :
    ContinuousOn (fun p : ℝ × ℝ ↦ U (p.1 - p.2) (σ p.2 y) (g p.2))
      ((Icc 0 T ×ˢ Icc 0 T) ∩ { p : ℝ × ℝ | p.2 ≤ p.1 }) :=
  hU.continuousOn.comp ((continuous_fst.sub continuous_snd).continuousOn.prodMk
    ((hg.comp continuous_snd.continuousOn fun _ (hp : _ ∈ (Icc 0 T ×ˢ Icc 0 T) ∩
      { p : ℝ × ℝ | p.2 ≤ p.1 }) ↦ hp.1.2).prodMk
      (σ.continuous continuous_snd continuous_const).continuousOn))
    fun _ (hp : _ ∈ (Icc 0 T ×ˢ Icc 0 T) ∩ { p : ℝ × ℝ | p.2 ≤ p.1 }) ↦
      ⟨sub_nonneg.2 hp.2, trivial, trivial⟩

/-- Integrability of `s ↦ U (t - s) (σ s y) (g s)` on `[0, t]` for `t ∈ [0, T]`. -/
private lemma intervalIntegrable_mildKernel {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) {g : ℝ → E} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    (y : Y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ U (t - s) (σ s y) (g s)) volume 0 t :=
  ((continuousOn_mildKernel hU hg y).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ (hs : _ ∈ Icc 0 t) ↦ ⟨⟨ht, ⟨hs.1, hs.2.trans ht.2⟩⟩, hs.2⟩).intervalIntegrable_of_Icc
    ht.1

/-- Continuity on `[0, T]` of the mild variation-of-constants integral
`t ↦ U t y x + ∫ s in 0..t, U (t - s) (σ s y) (g s)` for `g` continuous on `[0, T]`. -/
private lemma continuousOn_mildIntegral {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) {g : ℝ → E} {T : ℝ}
    (hg : ContinuousOn g (Icc 0 T)) (x : E) (y : Y) :
    ContinuousOn (fun t ↦ U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (g s)) (Icc 0 T) := by
  refine (hU.continuousOn.comp
    (continuous_id.prodMk (continuous_const (y := (x, y)))).continuousOn
    fun t (ht : t ∈ Icc 0 T) ↦ ⟨ht.1, trivial, trivial⟩).add ?_
  let K : Set (ℝ × ℝ) := (Icc 0 T ×ˢ Icc 0 T) ∩ { p : ℝ × ℝ | p.2 ≤ p.1 }
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)
  let H : ℝ × ℝ → E := fun p ↦ U (p.1 - p.2) (σ p.2 y) (g p.2)
  have hH_cont : ContinuousOn H K := continuousOn_mildKernel hU hg y
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hH_cont
  have hH_uc : UniformContinuousOn H K := hK_comp.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  have hT1_pos : 0 < T + 1 := by linarith [ht₀.1, ht₀.2]
  obtain ⟨η, hη, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.1 hH_uc (ε / (2 * (T + 1))) (by positivity)
  let δ := min η (ε / (2 * (max M 1)))
  refine ⟨δ, lt_min hη (by positivity), fun t ht hdist ↦ ?_⟩
  have hdiff : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → |b - a| < δ →
      ‖(∫ s in (0 : ℝ)..b, H (b, s)) - ∫ s in (0 : ℝ)..a, H (a, s)‖ < ε := by
    intro a b ha hb hab hba_dist
    have hi_a := intervalIntegrable_mildKernel hU hg y ha
    have hi_ba : IntervalIntegrable (fun s ↦ H (b, s)) volume 0 a :=
      (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s (hs : s ∈ Icc 0 a) ↦ ⟨⟨hb, ⟨hs.1, hs.2.trans ha.2⟩⟩, hs.2.trans hab⟩
        ).intervalIntegrable_of_Icc ha.1
    have hi_ab : IntervalIntegrable (fun s ↦ H (b, s)) volume a b :=
      (hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s (hs : s ∈ Icc a b) ↦ ⟨⟨hb, ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩⟩, hs.2⟩
        ).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_ba hi_ab, add_sub_right_comm]
    have h1 : ‖∫ s in (0 : ℝ)..a, (H (b, s) - H (a, s))‖ ≤ ε / (2 * (T + 1)) * |a - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le ha.1] at hs; rw [← dist_eq_norm]
        exact (hη_uc (b, s) ⟨⟨hb, ⟨hs.1.le, hs.2.trans ha.2⟩⟩, hs.2.trans hab⟩ (a, s)
          ⟨⟨ha, ⟨hs.1.le, hs.2.trans ha.2⟩⟩, hs.2⟩
          (by simpa [Prod.dist_eq, Real.dist_eq] using hba_dist.trans_le (min_le_left _ _))).le
    have h2 : ‖∫ s in a..b, H (b, s)‖ ≤ (max M 1) * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le hab] at hs
        exact (hM (b, s) ⟨⟨hb, ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩⟩, hs.2⟩).trans
          (le_max_left _ _)
    rw [intervalIntegral.integral_sub hi_ba hi_a] at h1
    rw [sub_zero, abs_of_nonneg ha.1] at h1; rw [abs_of_nonneg (sub_nonneg.2 hab)] at h2
    have h1' : ε / (2 * (T + 1)) * a < ε / 2 :=
      (mul_lt_mul_of_pos_left (ha.2.trans_lt (lt_add_one T)) (by positivity)).trans_eq
        (by field_simp [hT1_pos.ne'])
    have hba_lt : b - a < ε / (2 * max M 1) := by
      rw [← abs_of_nonneg (sub_nonneg.2 hab)]; exact hba_dist.trans_le (min_le_right _ _)
    have h2' : (max M 1) * (b - a) < ε / 2 :=
      (mul_lt_mul_of_pos_left hba_lt (by positivity)).trans_eq (by field_simp)
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [Real.dist_eq] at hdist
  rcases le_total t₀ t with ht_ge | ht_le
  · rw [dist_eq_norm]; exact hdiff ht₀ ht ht_ge hdist
  · rw [dist_comm, dist_eq_norm]; exact hdiff ht ht₀ ht_le (by rwa [abs_sub_comm] at hdist)

/-- For a fixed curve `z₀ ∈ C([0, T], E)` and base point `(x', y')`, the difference between the
mild integral operators at `(x, y)` and `(x', y')` evaluated at `z₀` becomes uniformly small on
`[0, T]` as `(x, y) → (x', y')`. -/
private lemma exists_nhds_norm_mildOp_sub_le {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) {F : Y → E → E} (hF : Continuous (uncurry F))
    {T : ℝ} (hT : 0 ≤ T) (z₀ : C(Icc (0 : ℝ) T, E)) (x' : E) (y' : Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (x', y'), ∀ (x : E) (y : Y), (x, y) ∈ W → ∀ t ∈ Icc 0 T,
      ‖U t y x - U t y' x'‖ +
        ‖(∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (z₀ (projIcc 0 T hT s)))) -
          (∫ s in (0 : ℝ)..t, U (t - s) (σ s y') (F (σ s y') (z₀ (projIcc 0 T hT s))))‖ ≤ ε := by
  let I : Set ℝ := Icc 0 T
  let zext : ℝ → E := fun s ↦ z₀ (projIcc 0 T hT s)
  have hzext_cont : Continuous zext := z₀.continuous.comp continuous_projIcc
  let Φ₁ : I × (E × Y) → E := fun p ↦ U p.1.1 p.2.2 p.2.1
  have hΦ₁_cont : Continuous Φ₁ := hU.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun p ↦ ⟨p.1.2.1, trivial, trivial⟩
  obtain ⟨W₁, V₁, _, hV₁_open, hW₁, hqV₁, hV₁_sub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (isOpen_lt (hΦ₁_cont.dist (hΦ₁_cont.comp (continuous_fst.prodMk
      continuous_const))) continuous_const)
    (fun p (hp : p ∈ (univ : Set I) ×ˢ ({(x', y')} : Set (E × Y))) ↦ by
      have hq' : p.2 = (x', y') := hp.2; change dist (Φ₁ p) (Φ₁ (p.1, (x', y'))) < ε / 2
      rw [show p = (p.1, (x', y')) from Prod.ext rfl hq', dist_self]; exact half_pos hε)
  let K : Set (ℝ × ℝ) := (I ×ˢ I) ∩ { p : ℝ × ℝ | p.2 ≤ p.1 }
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst))
  let Φ₂ : K × Y → E := fun p ↦
    U (p.1.1.1 - p.1.1.2) (σ p.1.1.2 p.2) (F (σ p.1.1.2 p.2) (zext p.1.1.2))
  have hΦ₂_cont : Continuous Φ₂ := by
    have hs : Continuous (fun p : K × Y ↦ p.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun p : K × Y ↦ p.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hσ := σ.continuous hs continuous_snd
    exact hU.continuousOn.comp_continuous
      ((ht.sub hs).prodMk ((hF.comp (hσ.prodMk (hzext_cont.comp hs))).prodMk hσ))
      fun p ↦ ⟨sub_nonneg.2 p.1.2.2, trivial, trivial⟩
  obtain ⟨W₂, V₂, _, hV₂_open, hW₂, hyV₂, hV₂_sub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (isOpen_lt (hΦ₂_cont.dist (hΦ₂_cont.comp (continuous_fst.prodMk
      continuous_const))) continuous_const)
    (fun p (hp : p ∈ (univ : Set K) ×ˢ ({y'} : Set Y)) ↦ by
      have hy' : p.2 = y' := hp.2; change dist (Φ₂ p) (Φ₂ (p.1, y')) < ε / (2 * (T + 1))
      rw [show p = (p.1, y') from Prod.ext rfl hy', dist_self]; positivity)
  refine ⟨V₁ ∩ (univ ×ˢ V₂), IsOpen.mem_nhds (hV₁_open.inter (isOpen_univ.prod hV₂_open))
    ⟨hqV₁ (mem_singleton _), trivial, hyV₂ (mem_singleton _)⟩, fun x y hxy t ht ↦ ?_⟩
  have h1 : ‖U t y x - U t y' x'‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hV₁_sub (⟨hW₁ (mem_univ _), hxy.1⟩ : ((⟨t, ht⟩ : I), (x, y)) ∈ W₁ ×ˢ V₁)
  have hint_fn : ∀ w : Y, IntervalIntegrable
      (fun s ↦ U (t - s) (σ s w) (F (σ s w) (zext s))) volume 0 t := fun w ↦
    intervalIntegrable_mildKernel hU
      (hF.comp ((σ.continuous continuous_id continuous_const).prodMk hzext_cont)).continuousOn w ht
  have h2 : ‖(∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (zext s))) -
      (∫ s in (0 : ℝ)..t, U (t - s) (σ s y') (F (σ s y') (zext s)))‖ ≤ ε / 2 := by
    rw [← intervalIntegral.integral_sub (hint_fn y) (hint_fn y')]
    have hle : ‖∫ s in (0 : ℝ)..t,
        (U (t - s) (σ s y) (F (σ s y) (zext s)) - U (t - s) (σ s y') (F (σ s y') (zext s)))‖ ≤
        ε / (2 * (T + 1)) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; rw [← dist_eq_norm]
        have hpK : (t, s) ∈ K := ⟨⟨ht, ⟨hs.1.le, hs.2.trans ht.2⟩⟩, hs.2⟩
        exact (hV₂_sub (⟨hW₂ (mem_univ _), hxy.2.2⟩ : ((⟨(t, s), hpK⟩ : K), y) ∈ W₂ ×ˢ V₂)).le
    rw [sub_zero, abs_of_nonneg ht.1] at hle
    exact hle.trans (((mul_le_mul_of_nonneg_left (ht.2.trans (lt_add_one T).le)
      (by positivity))).trans_eq (by field_simp))
  linarith

/-- Shared Grönwall integral Lipschitz bound for continuous curves on `[0, T]` inside `B`. -/
private lemma norm_mildIntegral_sub_le {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)}
    (hU : IsLinearPropagator σ U) {F : Y → E → E} (hF : Continuous (uncurry F))
    {T M_U : ℝ} {L : ℝ≥0} {B : Set E}
    (hMU : ∀ t ∈ Icc 0 T, ∀ y : Y, ‖U t y‖ ≤ M_U) (hL : ∀ y : Y, LipschitzOnWith L (F y) B)
    {u v : ℝ → E} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (huB : ∀ s ∈ Icc 0 T, u s ∈ B) (hvB : ∀ s ∈ Icc 0 T, v s ∈ B)
    (y : Y) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ‖(∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (u s))) -
      ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (v s))‖ ≤
      (M_U * (L : ℝ)) * ∫ s in (0 : ℝ)..τ, ‖u s - v s‖ := by
  have hint_fn : ∀ w : ℝ → E, ContinuousOn w (Icc 0 T) →
      IntervalIntegrable (fun s ↦ U (τ - s) (σ s y) (F (σ s y) (w s))) volume 0 τ := fun w hw ↦
    intervalIntegrable_mildKernel hU (hF.comp_continuousOn
      ((σ.continuous continuous_id continuous_const).continuousOn.prodMk hw)) y hτ
  rw [← intervalIntegral.integral_sub (hint_fn u hu) (hint_fn v hv)]
  have hle := intervalIntegral.norm_integral_le_integral_norm
    (a := (0 : ℝ)) (b := τ) (μ := volume)
    (f := fun s ↦ U (τ - s) (σ s y) (F (σ s y) (u s)) - U (τ - s) (σ s y) (F (σ s y) (v s))) hτ.1
  have hint_le : ∫ s in (0 : ℝ)..τ,
      ‖U (τ - s) (σ s y) (F (σ s y) (u s)) - U (τ - s) (σ s y) (F (σ s y) (v s))‖ ≤
      ∫ s in (0 : ℝ)..τ, (M_U * (L : ℝ)) * ‖u s - v s‖ := by
    refine intervalIntegral.integral_mono_on hτ.1 ((hint_fn u hu).sub (hint_fn v hv)).norm
      (((hu.sub hv).norm.mono (Icc_subset_Icc_right hτ.2)).const_mul _ |>.intervalIntegrable_of_Icc
        hτ.1) fun s hs ↦ ?_
    have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
    have hts : τ - s ∈ Icc 0 T := ⟨sub_nonneg.2 hs.2, (sub_le_self τ hs.1).trans hτ.2⟩
    rw [← map_sub]
    calc
      ‖U (τ - s) (σ s y) (F (σ s y) (u s) - F (σ s y) (v s))‖
        ≤ ‖U (τ - s) (σ s y)‖ * ‖F (σ s y) (u s) - F (σ s y) (v s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_U * ((L : ℝ) * ‖u s - v s‖) := by
          gcongr
          · exact (norm_nonneg (U (τ - s) (σ s y))).trans (hMU _ hts (σ s y))
          · exact hMU _ hts _
          · rw [← dist_eq_norm, ← dist_eq_norm]
            exact (hL (σ s y)).dist_le_mul _ (huB s hs_T) _ (hvB s hs_T)
      _ = M_U * (L : ℝ) * ‖u s - v s‖ := by ring
  rw [intervalIntegral.integral_const_mul] at hint_le; exact hle.trans hint_le

/-- Auxiliary bound `a * b * c ≤ d` from `a ≤ d / (b * (c + 1))`. -/
private lemma step_mul_le (a : ℝ) {b c : ℝ} (d : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a ≤ d / (b * (c + 1))) : a * b * c ≤ d :=
  calc
    a * b * c ≤ (d / (b * (c + 1))) * b * (c + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h hb.le) (le_add_of_nonneg_right zero_le_one)
        hc (by positivity)
    _ = d := by field_simp

/-- Unified contraction-mapping solver on `C([0, T], closedBall c R)`: produces a continuous
selection `(x, y) ↦ ψ x y` of unique fixed points of the mild integral operator for all
`x ∈ D_init` and `y : Y`. -/
private lemma exists_contraction_mildSol [CompleteSpace E]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    {c : E} {R T M_U M_F : ℝ} {L : ℝ≥0} {D_init : Set E}
    (hR : 0 ≤ R) (hT : 0 < T) (hMU_pos : 0 < M_U)
    (hMU : ∀ t ∈ Icc 0 T, ∀ y : Y, ‖U t y‖ ≤ M_U)
    (hL : ∀ y : Y, LipschitzOnWith L (F y) (closedBall c R))
    (hMF : ∀ y : Y, ∀ u ∈ closedBall c R, ‖F y u‖ ≤ M_F)
    (h_trapping : ∀ t ∈ Icc 0 T, ∀ x ∈ D_init, ∀ y : Y, ‖U t y x - c‖ + T * M_U * M_F ≤ R)
    (h_contr : T * M_U * (L : ℝ) ≤ 1 / 2) :
    ∃ φ : ℝ → E → Y → E,
      (∀ x ∈ D_init, ∀ y : Y,
        φ 0 x y = x ∧
        (∀ t ∈ Icc 0 T, φ t x y ∈ closedBall c R) ∧
        IsMildCocycleSolOn σ U F x y T (φ · x y)) ∧
      ContinuousOn (fun p : ℝ × E × Y ↦ φ p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ D_init ×ˢ univ) := by
  classical
  let S : Set C(Icc (0 : ℝ) T, E) := { u | ∀ t : Icc 0 T, u t ∈ closedBall c R }
  have hS_closed : IsClosed S := by
    rw [show S = ⋂ t : Icc (0 : ℝ) T, (fun u : C(Icc (0 : ℝ) T, E) ↦ u t) ⁻¹' closedBall c R from by
      ext u; simp [S]]
    exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)
  have hS_complete : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  have hS_ne : Nonempty S := ⟨⟨ContinuousMap.const _ c, fun _ ↦ mem_closedBall_self hR⟩⟩
  let zext : C(Icc (0 : ℝ) T, E) → ℝ → E := fun u s ↦ u (projIcc 0 T hT.le s)
  have hzext_cont : ∀ u : C(Icc (0 : ℝ) T, E), Continuous (zext u) := fun u ↦
    u.continuous.comp continuous_projIcc
  let opFun : E → Y → C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E) := fun x y u ↦
    ⟨fun t ↦ U t.1 y x + ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext u s)), by
      have hFu : ContinuousOn (fun s ↦ F (σ s y) (zext u s)) (Icc 0 T) :=
        (hF.continuous.comp ((σ.continuous continuous_id continuous_const).prodMk
          (hzext_cont u))).continuousOn
      exact (continuousOn_mildIntegral hU hFu x y).comp_continuous continuous_subtype_val
        (fun t ↦ t.2)⟩
  have hop_mem : ∀ x ∈ D_init, ∀ y : Y, ∀ u : S, opFun x y u.1 ∈ S := fun x hx y u t ↦ by
    rw [mem_closedBall, dist_eq_norm]; dsimp only [opFun, ContinuousMap.coe_mk]
    have hMF_nn : 0 ≤ M_F := (norm_nonneg (F y c)).trans (hMF y c (mem_closedBall_self hR))
    have hle : ‖∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext u.1 s))‖ ≤
        (M_U * M_F) * |t.1 - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le t.2.1] at hs
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMU _ ⟨sub_nonneg.2 hs.2,
          (sub_le_self t.1 hs.1.le).trans t.2.2⟩ _) (hMF (σ s y) _ (u.2 _)) (norm_nonneg _)
          hMU_pos.le)
    rw [sub_zero, abs_of_nonneg t.2.1] at hle
    have hint_le : ‖∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext u.1 s))‖ ≤
        T * M_U * M_F :=
      hle.trans ((mul_le_mul_of_nonneg_left t.2.2
        (mul_nonneg hMU_pos.le hMF_nn)).trans_eq (by ring))
    rw [add_sub_right_comm]
    exact ((norm_add_le _ _).trans (add_le_add le_rfl hint_le)).trans (h_trapping t.1 t.2 x hx y)
  let opS : ∀ (x : E) (_hx : x ∈ D_init) (_y : Y), S → S := fun x hx y u ↦
    ⟨opFun x y u.1, hop_mem x hx y u⟩
  have hop_contr : ∀ (x : E) (hx : x ∈ D_init) (y : Y),
      ContractingWith (1 / 2 : ℝ≥0) (opS x hx y) := fun x hx y ↦ by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
      ContinuousMap.dist_le (by positivity)]
    intro t; dsimp only [opS, opFun, ContinuousMap.coe_mk]
    rw [dist_eq_norm, add_sub_add_left_eq_sub]
    have h1 := norm_mildIntegral_sub_le hU hF.continuous hMU hL
      (hzext_cont u.1).continuousOn (hzext_cont v.1).continuousOn
      (fun _ _ ↦ u.2 _) (fun _ _ ↦ v.2 _) y t.2
    have h2 : ∫ s in (0 : ℝ)..t.1, ‖zext u.1 s - zext v.1 s‖ ≤ ∫ _ in (0 : ℝ)..t.1, dist u v :=
      intervalIntegral.integral_mono_on t.2.1
        (((hzext_cont u.1).sub (hzext_cont v.1)).norm.intervalIntegrable _ _)
        intervalIntegrable_const fun s _ ↦ by
          rw [← dist_eq_norm, Subtype.dist_eq]; exact ContinuousMap.dist_apply_le_dist _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
    calc
      ‖(∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext u.1 s))) -
          ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext v.1 s))‖
        ≤ (M_U * (L : ℝ)) * (t.1 * dist u v) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hMU_pos.le L.2))
      _ ≤ (M_U * (L : ℝ)) * (T * dist u v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t.2.2 dist_nonneg)
            (mul_nonneg hMU_pos.le L.2)
      _ = (T * M_U * (L : ℝ)) * dist u v := by ring
      _ ≤ 1 / 2 * dist u v := mul_le_mul_of_nonneg_right h_contr dist_nonneg
  let ψ : E → Y → C(Icc (0 : ℝ) T, E) := fun x y ↦
    if hx : x ∈ D_init then ((hop_contr x hx y).fixedPoint (opS x hx y)).1
    else ContinuousMap.const _ c
  let φ : ℝ → E → Y → E := fun t x y ↦ ψ x y (projIcc 0 T hT.le t)
  have hψ_cont : ContinuousOn (fun q : E × Y ↦ ψ q.1 q.2) (D_init ×ˢ univ) := by
    rintro ⟨x', y'⟩ ⟨hx', -⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨W, hW_nhds, hW_bound⟩ := exists_nhds_norm_mildOp_sub_le hU hF.continuous hT.le
      ((hop_contr x' hx' y').fixedPoint (opS x' hx' y')).1 x' y' (ε / 4) (by positivity)
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono hW_nhds fun ⟨x, y⟩ hxyW hxyD ↦ ?_
    have hx : x ∈ D_init := hxyD.1
    let z' : S := (hop_contr x' hx' y').fixedPoint (opS x' hx' y')
    let z : S := (hop_contr x hx y).fixedPoint (opS x hx y)
    have hfix : dist z' (opS x hx y z') ≤ ε / 4 := by
      rw [Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
      intro t
      have hz'_eq := DFunLike.congr_fun
        (congrArg Subtype.val ((hop_contr x' hx' y').fixedPoint_isFixedPt).symm) t
      rw [dist_eq_norm, hz'_eq]
      change ‖(U t.1 y' x' + ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y') (F (σ s y') (zext z'.1 s))) -
        (U t.1 y x + ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext z'.1 s)))‖ ≤ ε / 4
      rw [show (U t.1 y' x' +
          ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y') (F (σ s y') (zext z'.1 s))) -
          (U t.1 y x + ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext z'.1 s))) =
        (U t.1 y' x' - U t.1 y x) +
          ((∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y') (F (σ s y') (zext z'.1 s))) -
            ∫ s in (0 : ℝ)..t.1, U (t.1 - s) (σ s y) (F (σ s y) (zext z'.1 s))) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev, norm_sub_rev (∫ s in (0 : ℝ)..t.1, _)]
      exact hW_bound x y hxyW t.1 t.2
    have hcb := (hop_contr x hx y).dist_fixedPoint_le z'
    rw [show (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num] at hcb
    have hdz : dist z z' ≤ ε / 2 := by rw [dist_comm]; exact hcb.trans (by linarith)
    change dist (ψ x y) (ψ x' y') < ε; simp only [ψ, dite_eq_left hx, dite_eq_left hx']
    rw [← Subtype.dist_eq (x := z) (y := z')]; exact hdz.trans_lt (half_lt_self hε)
  refine ⟨φ, fun x hx y ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0 : projIcc 0 T hT.le 0 = ⟨0, le_rfl, hT.le⟩ :=
      Subtype.ext (congrArg Subtype.val (projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩))
    have hfix := DFunLike.congr_fun
      (congrArg Subtype.val ((hop_contr x hx y).fixedPoint_isFixedPt)) ⟨0, le_rfl, hT.le⟩
    dsimp only [opS, opFun, ContinuousMap.coe_mk] at hfix
    simpa [φ, ψ, dite_eq_left hx, h0, hU.id_zero y] using hfix.symm
  · intro t _; change ψ x y (projIcc 0 T hT.le t) ∈ closedBall c R
    simp only [ψ, dite_eq_left hx]; exact ((hop_contr x hx y).fixedPoint (opS x hx y)).2 _
  · refine ⟨((ψ x y).continuous.comp continuous_projIcc).continuousOn, fun t ht ↦ ?_⟩
    have hfix := DFunLike.congr_fun
      (congrArg Subtype.val ((hop_contr x hx y).fixedPoint_isFixedPt)) ⟨t, ht⟩
    have hφ_t : φ t x y = ((hop_contr x hx y).fixedPoint (opS x hx y)).1 ⟨t, ht⟩ := by
      simp [φ, ψ, dite_eq_left hx, projIcc_of_mem hT.le ht]
    dsimp only; rw [hφ_t, ← hfix]
    change U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (zext _ s)) =
      U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (φ s x y))
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [zext, φ, ψ, dite_eq_left hx, projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩]
  · exact continuous_eval.comp_continuousOn
      ((hψ_cont.comp continuous_snd.continuousOn
        fun _ (hp : _ ∈ Icc 0 T ×ˢ D_init ×ˢ univ) ↦ hp.2).prodMk
        ((continuous_projIcc (h := hT.le)).comp continuous_fst).continuousOn)

end Helpers

/-! ### 3. Local Existence, Uniqueness, and Joint Continuity over Compact Bases -/

section LocalExistence

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- **Uniqueness of mild cocycle solutions on `[0, T]`** via Grönwall's integral inequality,
requiring compactness of `Y` and completeness of `E` (for Banach–Steinhaus operator bounds). -/
theorem eqOn_of_isMildCocycleSolOn [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    {x : E} {y : Y} {T : ℝ} {u v : ℝ → E}
    (hu : IsMildCocycleSolOn σ U F x y T u) (hv : IsMildCocycleSolOn σ U F x y T v) :
    EqOn u v (Icc 0 T) := by
  intro t ht
  obtain ⟨M_U, hMU_pos, hMU⟩ := exists_norm_propagator_le_of_compactSpace hU T
  obtain ⟨L, hL⟩ := hF.lipschitzOnWith
    ((isCompact_Icc.image_of_continuousOn hu.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hv.continuousOn)).isBounded
  have hgronwall : ∀ τ ∈ Icc 0 T,
      ‖u τ - v τ‖ ≤ 0 + (M_U * (L : ℝ)) * ∫ s in (0 : ℝ)..τ, ‖u s - v s‖ := fun τ hτ ↦ by
    rw [zero_add, hu.eq_integral hτ, hv.eq_integral hτ, add_sub_add_left_eq_sub]
    exact norm_mildIntegral_sub_le hU hF.continuous hMU hL hu.continuousOn hv.continuousOn
      (fun s hs ↦ Or.inl ⟨s, hs, rfl⟩) (fun s hs ↦ Or.inr ⟨s, hs, rfl⟩) y hτ
  have hle0 := TauCeti.le_mul_exp_of_le_add_mul_integral (hu.continuousOn.sub hv.continuousOn).norm
    (mul_nonneg (zero_le_one.trans hMU_pos) L.2) hgronwall t ht
  rw [zero_mul] at hle0; exact sub_eq_zero.1 (norm_le_zero_iff.1 hle0)

/-- **Uniform local mild existence, uniqueness, ball trapping, and joint continuity over compact
base flows.** -/
theorem exists_local_mild_cocycle_of_compactSpace [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∃ T > 0, ∃ φ : ℝ → E → Y → E,
      (∀ x ∈ closedBall x₀ δ, ∀ y : Y,
        φ 0 x y = x ∧
        (∀ t ∈ Icc 0 T, φ t x y ∈ closedBall x₀ r) ∧
        IsMildCocycleSolOn σ U F x y T (φ · x y) ∧
        ∀ u, IsMildCocycleSolOn σ U F x y T u → EqOn u (φ · x y) (Icc 0 T)) ∧
      ContinuousOn (fun p : ℝ × E × Y ↦ φ p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ closedBall x₀ δ ×ˢ univ) := by
  obtain ⟨M_U, hMU_one, hMU_1⟩ := exists_norm_propagator_le_of_compactSpace hU 1
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one hMU_one
  obtain ⟨L, M_F, hMF_nn, hL, hMF⟩ := exists_norm_field_le_of_compactSpace hF x₀ hr.le
  obtain ⟨δ, hδ, T₀, hT₀, hT₀_le, hU_close⟩ := exists_closedBall_time_bound_propagator hU x₀ hr
  let T : ℝ := min T₀ (min ((r / 4) / (M_U * (M_F + 1))) ((1 / 2) / (M_U * ((L : ℝ) + 1))))
  have hT_pos : 0 < T := lt_min hT₀ (lt_min (by positivity) (by positivity))
  have hMU_T : ∀ t ∈ Icc 0 T, ∀ y : Y, ‖U t y‖ ≤ M_U :=
    fun t ht y ↦ hMU_1 t ⟨ht.1, ht.2.trans ((min_le_left _ _).trans hT₀_le)⟩ y
  have htrap : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall x₀ δ, ∀ y : Y,
      ‖U t y x - x₀‖ + T * M_U * M_F ≤ r := fun t ht x hx y ↦ by
    linarith [hU_close t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x hx y,
      step_mul_le T (r / 4) hMU_pos hMF_nn (by positivity)
        ((min_le_right _ _).trans (min_le_left _ _))]
  have hcontr : T * M_U * (L : ℝ) ≤ 1 / 2 :=
    step_mul_le T (1 / 2) hMU_pos L.2 (by positivity)
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨φ, hφ, hφ_cont⟩ := exists_contraction_mildSol hU hF hr.le hT_pos hMU_pos hMU_T hL hMF
    htrap hcontr
  exact ⟨δ, hδ, T, hT_pos, φ, fun x hx y ↦ let ⟨h0, hb, hs⟩ := hφ x hx y;
    ⟨h0, hb, hs, fun u hu ↦ eqOn_of_isMildCocycleSolOn hU hF hu hs⟩, hφ_cont⟩

end LocalExistence

/-! ### 4. Global Continuation, Cocycle Law, and `U = id` Derivative Equivalence -/

section GlobalContinuation

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]

/-- Concatenation of two curves across junction time `T₁`. -/
private noncomputable def glueMild (T₁ : ℝ) (u₁ u₂ : ℝ → E) (t : ℝ) : E :=
  if t ≤ T₁ then u₁ t else u₂ (t - T₁)

/-- Gluing two mild cocycle solutions across `T₁` under the linear cocycle law for `U`. -/
private lemma isMildCocycleSolOn_glue [CompleteSpace E]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    (hU_cocycle : ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ y : Y,
      U (t + τ) y = (U t (σ τ y)).comp (U τ y))
    {F : Y → E → E} (hF : Continuous (uncurry F))
    {x : E} {y : Y} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {u₁ u₂ : ℝ → E}
    (hu₁ : IsMildCocycleSolOn σ U F x y T₁ u₁)
    (hu₂ : IsMildCocycleSolOn σ U F (u₁ T₁) (σ T₁ y) T₂ u₂) :
    IsMildCocycleSolOn σ U F x y (T₁ + T₂) (glueMild T₁ u₁ u₂) := by
  let u : ℝ → E := glueMild T₁ u₁ u₂
  have hu_left : EqOn u u₁ (Icc 0 T₁) := fun s hs ↦ by simp [u, glueMild, hs.2]
  have hu_right : EqOn u (fun s ↦ u₂ (s - T₁)) (Icc T₁ (T₁ + T₂)) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | h_lt
    · simp [u, glueMild, hu₂.apply_zero hU hT₂]
    · simp [u, glueMild, not_le.2 h_lt]
  have hu_cont : ContinuousOn u (Icc 0 (T₁ + T₂)) := by
    rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
    exact ContinuousOn.union_of_isClosed (hu₁.continuousOn.congr hu_left)
      ((hu₂.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun s (hs : s ∈ Icc T₁ (T₁ + T₂)) ↦
          ⟨sub_nonneg.2 hs.1, sub_le_iff_le_add.2 (hs.2.trans_eq (add_comm _ _))⟩).congr hu_right)
      isClosed_Icc isClosed_Icc
  refine ⟨hu_cont, fun t ht ↦ ?_⟩
  change u t = U t y x + ∫ s in (0 : ℝ)..t, U (t - s) (σ s y) (F (σ s y) (u s))
  by_cases htle : t ≤ T₁
  · rw [hu_left ⟨ht.1, htle⟩, hu₁.eq_integral ⟨ht.1, htle⟩]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; rw [hu_left ⟨hs.1, hs.2.trans htle⟩]
  · have hT₁_lt : T₁ < t := not_le.1 htle
    rw [hu_right ⟨hT₁_lt.le, ht.2⟩]; dsimp only
    rw [hu₂.eq_integral ⟨sub_nonneg.2 hT₁_lt.le, by linarith [ht.2]⟩,
      hu₁.eq_integral ⟨hT₁, le_rfl⟩, map_add]
    let L : E →L[ℝ] E := U (t - T₁) (σ T₁ y)
    have hL_x : L (U T₁ y x) = U t y x := by
      have hc := hU_cocycle (t - T₁) (sub_nonneg.2 hT₁_lt.le) T₁ hT₁ y
      rw [sub_add_cancel] at hc; exact DFunLike.congr_fun hc.symm x
    have hi₁ : IntervalIntegrable
        (fun s ↦ U (T₁ - s) (σ s y) (F (σ s y) (u₁ s))) volume 0 T₁ :=
      intervalIntegrable_mildKernel hU (hF.comp_continuousOn
        ((σ.continuous continuous_id continuous_const).continuousOn.prodMk hu₁.continuousOn))
        y ⟨hT₁, le_rfl⟩
    have hL_int : L (∫ s in (0 : ℝ)..T₁, U (T₁ - s) (σ s y) (F (σ s y) (u₁ s))) =
        ∫ s in (0 : ℝ)..T₁, U (t - s) (σ s y) (F (σ s y) (u s)) := by
      rw [← L.intervalIntegral_comp_comm hi₁]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hT₁] at hs
      have hσ : σ T₁ y = σ (T₁ - s) (σ s y) := by rw [← σ.map_add, sub_add_cancel]
      have hc := hU_cocycle (t - T₁) (sub_nonneg.2 hT₁_lt.le) (T₁ - s) (sub_nonneg.2 hs.2) (σ s y)
      rw [show (t - T₁) + (T₁ - s) = t - s by ring] at hc
      change (U (t - T₁) (σ T₁ y)).comp (U (T₁ - s) (σ s y)) (F (σ s y) (u₁ s)) = _
      rw [hσ, ← hc, hu_left hs]
    have h_shift : (∫ s in (0 : ℝ)..(t - T₁),
        U ((t - T₁) - s) (σ s (σ T₁ y)) (F (σ s (σ T₁ y)) (u₂ s))) =
        ∫ r in T₁..t, U (t - r) (σ r y) (F (σ r y) (u r)) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun s ↦ U ((t - T₁) - s) (σ s (σ T₁ y)) (F (σ s (σ T₁ y)) (u₂ s))) T₁ (a := T₁) (b := t)
      simp only [sub_self] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hT₁_lt.le] at hr
      rw [show t - T₁ - (r - T₁) = t - r by ring, show σ (r - T₁) (σ T₁ y) = σ r y by
        rw [← σ.map_add, sub_add_cancel], hu_right ⟨hr.1, hr.2.trans ht.2⟩]
    have hi_full : IntervalIntegrable
        (fun s ↦ U (t - s) (σ s y) (F (σ s y) (u s))) volume 0 t :=
      intervalIntegrable_mildKernel hU (hF.comp_continuousOn
        ((σ.continuous continuous_id continuous_const).continuousOn.prodMk hu_cont)) y ht
    have hmem_uIcc : T₁ ∈ uIcc (0 : ℝ) t := by rw [uIcc_of_le ht.1]; exact ⟨hT₁, hT₁_lt.le⟩
    rw [hL_x, hL_int, h_shift, add_assoc, intervalIntegral.integral_add_adjacent_intervals
      (hi_full.mono_set (uIcc_subset_uIcc_left hmem_uIcc))
      (hi_full.mono_set (uIcc_subset_uIcc_right hmem_uIcc))]

/-- Uniform step existence on any centered closed ball `closedBall 0 M` over compact `Y`. -/
private lemma exists_step_mild_cocycle_of_compactSpace [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ τ₀ > (0 : ℝ), ∀ x ∈ closedBall (0 : E) M, ∀ y : Y,
      ∃ u : ℝ → E, IsMildCocycleSolOn σ U F x y τ₀ u := by
  obtain ⟨M_U, hMU_one, hMU_1⟩ := exists_norm_propagator_le_of_compactSpace hU 1
  have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one hMU_one
  let R : ℝ := M_U * M + 1
  obtain ⟨L, M_F, hMF_nn, hL, hMF⟩ :=
    exists_norm_field_le_of_compactSpace hF 0 (R := R) (by positivity)
  let τ₀ : ℝ := min 1 (min (1 / (M_U * (M_F + 1))) ((1 / 2) / (M_U * ((L : ℝ) + 1))))
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hMU_τ₀ : ∀ t ∈ Icc 0 τ₀, ∀ y : Y, ‖U t y‖ ≤ M_U :=
    fun t ht y ↦ hMU_1 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ y
  have htrap : ∀ t ∈ Icc 0 τ₀, ∀ x ∈ closedBall (0 : E) M, ∀ y : Y,
      ‖U t y x - 0‖ + τ₀ * M_U * M_F ≤ R := fun t ht x hx y ↦ by
    rw [sub_zero]
    have h1 : ‖U t y x‖ ≤ M_U * M := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (hMU_τ₀ t ht y) (by simpa [mem_closedBall, dist_zero_right] using hx) (norm_nonneg _)
      hMU_pos.le)
    linarith [step_mul_le τ₀ 1 hMU_pos hMF_nn zero_le_one
      ((min_le_right _ _).trans (min_le_left _ _))]
  have hcontr : τ₀ * M_U * (L : ℝ) ≤ 1 / 2 :=
    step_mul_le τ₀ (1 / 2) hMU_pos L.2 (by positivity)
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨φ, hφ, -⟩ := exists_contraction_mildSol hU hF (by positivity) hτ₀_pos hMU_pos hMU_τ₀ hL
    hMF htrap hcontr
  exact ⟨τ₀, hτ₀_pos, fun x hx y ↦ ⟨fun t ↦ φ t x y, (hφ x hx y).2.2⟩⟩

/-- Existence of a mild cocycle solution on `[0, T]` from the linear cocycle law and a priori
bounds. -/
private lemma exists_mildCocycleSolOn_of_apriori [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    (hU_cocycle : ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ y : Y,
      U (t + τ) y = (U t (σ τ y)).comp (U τ y))
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    (hbound : ∀ R ≥ (0 : ℝ), ∀ T > (0 : ℝ), ∃ M : ℝ,
      ∀ (x : E) (y : Y) (T' : ℝ) (u : ℝ → E),
        x ∈ closedBall (0 : E) R → 0 < T' → T' ≤ T →
          IsMildCocycleSolOn σ U F x y T' u → ∀ t ∈ Icc 0 T', ‖u t‖ ≤ M)
    (x : E) (y : Y) (T : ℝ) (hT : 0 ≤ T) :
    ∃ u : ℝ → E, IsMildCocycleSolOn σ U F x y T u := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact ⟨fun _ ↦ x, isMildCocycleSolOn_zero hU rfl⟩
  obtain ⟨M, hM⟩ := hbound ‖x‖ (norm_nonneg x) T hT_pos
  obtain ⟨τ₀, hτ₀, hstep⟩ := exists_step_mild_cocycle_of_compactSpace hU hF
    ((norm_nonneg x).trans (le_max_right M _))
  let S : Set ℝ := { t₁ ∈ Icc 0 T | ∃ u : ℝ → E, IsMildCocycleSolOn σ U F x y t₁ u }
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT_pos.le⟩, fun _ ↦ x, isMildCocycleSolOn_zero hU rfl⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  by_cases hT_mem : T ∈ S
  · exact hT_mem.2
  have ht1_ex : ∃ t₁ ∈ S, sSup S - τ₀ / 2 < t₁ := by
    rcases (le_csSup hS_bdd h0S).eq_or_lt with ht0 | _
    · exact ⟨0, h0S, by linarith⟩
    · exact exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self _ (half_pos hτ₀))
  obtain ⟨t₁, ⟨ht₁_Icc, u₁, hu₁⟩, ht₁_gt⟩ := ht1_ex
  have hu₁_bound : u₁ t₁ ∈ closedBall (0 : E) (max M ‖x‖) := by
    rw [mem_closedBall, dist_zero_right]
    rcases ht₁_Icc.1.eq_or_lt with ht₁_0 | ht₁_pos
    · rw [← ht₁_0, hu₁.apply_zero hU ht₁_Icc.1]; exact le_max_right _ _
    · exact (hM x y t₁ u₁ (by simp [mem_closedBall, dist_zero_right]) ht₁_pos ht₁_Icc.2 hu₁
        t₁ ⟨ht₁_pos.le, le_rfl⟩).trans (le_max_left _ _)
  obtain ⟨u₂, hu₂⟩ := hstep (u₁ t₁) hu₁_bound (σ t₁ y)
  have hglue := isMildCocycleSolOn_glue hU hU_cocycle hF.continuous ht₁_Icc.1 hτ₀.le hu₁ hu₂
  rcases le_or_gt T (t₁ + τ₀) with h_cover | h_short
  · exact ⟨glueMild t₁ u₁ u₂, hglue.mono h_cover⟩
  · have hle_sup : t₁ + τ₀ ≤ sSup S :=
      le_csSup hS_bdd ⟨⟨by linarith [ht₁_Icc.1], h_short.le⟩, _, hglue⟩
    linarith

/-- Joint continuity on `[0, ∞) × E × Y` for any family of mild cocycle solutions satisfying
uniform bounded-ball a priori bounds. -/
private lemma continuousOn_global_mild_cocycle [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    (hbound : ∀ R ≥ (0 : ℝ), ∀ T > (0 : ℝ), ∃ M : ℝ,
      ∀ (x : E) (y : Y) (T' : ℝ) (u : ℝ → E),
        x ∈ closedBall (0 : E) R → 0 < T' → T' ≤ T →
          IsMildCocycleSolOn σ U F x y T' u → ∀ t ∈ Icc 0 T', ‖u t‖ ≤ M)
    {φ : ℝ → E → Y → E}
    (hφ_sol : ∀ (x : E) (y : Y) {T : ℝ}, 0 ≤ T → IsMildCocycleSolOn σ U F x y T (φ · x y)) :
    ContinuousOn (fun p : ℝ × E × Y ↦ φ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) := by
  have hcont_Icc : ∀ T : ℝ, 0 < T →
      ContinuousOn (fun p : ℝ × E × Y ↦ φ p.1 p.2.1 p.2.2) (Icc 0 T ×ˢ univ ×ˢ univ) := by
    intro T hT_pos ⟨t', x', y'⟩ ⟨ht', _⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨M, hM_bound⟩ := hbound (‖x'‖ + 1) (by positivity) T hT_pos
    let R_ball : ℝ := max M 0
    obtain ⟨L, hL⟩ := hF.lipschitzOnWith (isBounded_closedBall (x := (0 : E)) (r := R_ball))
    obtain ⟨M_U, hMU_one, hMU⟩ := exists_norm_propagator_le_of_compactSpace hU T
    have hMU_pos : 0 < M_U := lt_of_lt_of_le zero_lt_one hMU_one
    let u' : C(Icc (0 : ℝ) T, E) := ⟨fun s ↦ φ s.1 x' y',
      (hφ_sol x' y' hT_pos.le).continuousOn.comp_continuous continuous_subtype_val fun s ↦ s.2⟩
    let ε : ℝ := (η / 3) / Real.exp (M_U * (L : ℝ) * T)
    obtain ⟨W, hW_nhds, hW_bound⟩ :=
      exists_nhds_norm_mildOp_sub_le hU hF.continuous hT_pos.le u' x' y' ε (by positivity)
    have hcont_t := (hφ_sol x' y' hT_pos.le).continuousOn t' ht'
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hcont_t
    obtain ⟨S_t, hSt_nhds, hSt_bound⟩ := (eventually_nhdsWithin_iff.1 (hcont_t (η / 3)
      (by positivity))).exists_mem
    have hW' : W ∩ (ball x' 1 ×ˢ univ) ∈ 𝓝 (x', y') := by
      refine Filter.inter_mem hW_nhds ?_
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Metric.ball_mem_nhds x' zero_lt_one) univ_mem
    have hprod : S_t ×ˢ (W ∩ (ball x' 1 ×ˢ univ)) ∈ 𝓝 (t', (x', y')) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod hSt_nhds hW'
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono hprod fun ⟨t, x, y⟩ hmem hset ↦ ?_
    have ht : t ∈ Icc 0 T := hset.1
    have hx_ball : x ∈ closedBall (0 : E) (‖x'‖ + 1) := by
      rw [mem_closedBall, dist_zero_right]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add
        (by rw [← dist_eq_norm]; exact hmem.2.2.1.le) le_rfl |>.trans_eq (add_comm _ _))
    have hx'_ball : x' ∈ closedBall (0 : E) (‖x'‖ + 1) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hu_mem : ∀ s ∈ Icc 0 T, φ s x y ∈ closedBall (0 : E) R_ball := fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hM_bound x y T (φ · x y) hx_ball hT_pos le_rfl (hφ_sol x y hT_pos.le) s hs).trans
        (le_max_left _ _)
    have hu'_mem : ∀ s ∈ Icc 0 T, φ s x' y' ∈ closedBall (0 : E) R_ball := fun s hs ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hM_bound x' y' T (φ · x' y') hx'_ball hT_pos le_rfl
        (hφ_sol x' y' hT_pos.le) s hs).trans (le_max_left _ _)
    have hnorm_cont : ContinuousOn (fun s ↦ ‖φ s x y - φ s x' y'‖) (Icc 0 T) :=
      ((hφ_sol x y hT_pos.le).continuousOn.sub (hφ_sol x' y' hT_pos.le).continuousOn).norm
    have hgron : ∀ τ ∈ Icc 0 T, ‖φ τ x y - φ τ x' y'‖ ≤
        ε + (M_U * (L : ℝ)) * ∫ s in (0 : ℝ)..τ, ‖φ s x y - φ s x' y'‖ := fun τ hτ ↦ by
      rw [(hφ_sol x y hT_pos.le).eq_integral hτ, (hφ_sol x' y' hT_pos.le).eq_integral hτ]
      have hu'_eq : ∀ s ∈ uIcc 0 τ, u' (projIcc 0 T hT_pos.le s) = φ s x' y' := fun s hs ↦ by
        rw [uIcc_of_le hτ.1] at hs; simp [u', projIcc_of_mem hT_pos.le ⟨hs.1, hs.2.trans hτ.2⟩]
      have hi1 :
          (∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (u' (projIcc 0 T hT_pos.le s)))) =
          ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (φ s x' y')) :=
        intervalIntegral.integral_congr fun s hs ↦ by rw [hu'_eq s hs]
      have hi2 :
          (∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y') (F (σ s y') (u' (projIcc 0 T hT_pos.le s)))) =
          ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y') (F (σ s y') (φ s x' y')) :=
        intervalIntegral.integral_congr fun s hs ↦ by rw [hu'_eq s hs]
      have h1 := hW_bound x y hmem.2.1 τ hτ
      rw [hi1, hi2] at h1
      have h2 := norm_mildIntegral_sub_le hU hF.continuous hMU hL
        (hφ_sol x y hT_pos.le).continuousOn (hφ_sol x' y' hT_pos.le).continuousOn
        hu_mem hu'_mem y hτ
      rw [show (U τ y x + ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (φ s x y))) -
          (U τ y' x' + ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y') (F (σ s y') (φ s x' y'))) =
        (U τ y x - U τ y' x') +
          ((∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (φ s x y))) -
            ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (φ s x' y'))) +
          ((∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y) (F (σ s y) (φ s x' y'))) -
            ∫ s in (0 : ℝ)..τ, U (τ - s) (σ s y') (F (σ s y') (φ s x' y'))) by abel]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    have h_exp : ε * Real.exp (M_U * (L : ℝ) * (t - 0)) ≤ η / 3 := by
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2
        (mul_nonneg hMU_pos.le L.2))) (by positivity)).trans_eq (by dsimp [ε]; field_simp)
    have h_gron := (TauCeti.le_mul_exp_of_le_add_mul_integral hnorm_cont
      (mul_nonneg hMU_pos.le L.2) hgron t ht).trans h_exp
    have h_time : dist (φ t x' y') (φ t' x' y') < η / 3 := hSt_bound t hmem.1 ht
    rw [dist_eq_norm] at h_time ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)
  rintro ⟨t, x, y⟩ ⟨ht0, _⟩
  have ht_nn : 0 ≤ t := ht0
  have hnbhd : Icc 0 (t + 1) ×ˢ univ ×ˢ univ ∈
      𝓝[Ici (0 : ℝ) ×ˢ (univ : Set E) ×ˢ (univ : Set Y)] (t, x, y) := by
    refine mem_nhdsWithin.2 ⟨Iio (t + 1) ×ˢ univ ×ˢ univ,
      isOpen_Iio.prod (isOpen_univ.prod isOpen_univ), ⟨lt_add_one t, trivial, trivial⟩, ?_⟩
    rintro ⟨s, _, _⟩ ⟨⟨hs_lt, _⟩, ⟨hs0, _⟩⟩
    exact ⟨⟨hs0, le_of_lt hs_lt⟩, trivial, trivial⟩
  exact (hcont_Icc (t + 1) (add_pos_of_nonneg_of_pos ht_nn zero_lt_one) (t, x, y)
    ⟨⟨ht_nn, (lt_add_one t).le⟩, trivial, trivial⟩).mono_of_mem_nhdsWithin hnbhd

/-- **Global uniqueness, existence, cocycle law, and joint continuity over compact base flows**
assuming the linear cocycle law for `U` and uniform bounded-ball a priori estimates. -/
theorem existsUnique_global_mild_cocycle_of_compactSpace [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    (hU_cocycle : ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ y : Y,
      U (t + τ) y = (U t (σ τ y)).comp (U τ y))
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    (hbound : ∀ R ≥ (0 : ℝ), ∀ T > (0 : ℝ), ∃ M : ℝ,
      ∀ (x : E) (y : Y) (T' : ℝ) (u : ℝ → E),
        x ∈ closedBall (0 : E) R → 0 < T' → T' ≤ T →
          IsMildCocycleSolOn σ U F x y T' u → ∀ t ∈ Icc 0 T', ‖u t‖ ≤ M) :
    ∃ φ : ℝ → E → Y → E,
      (∀ (x : E) (y : Y),
        φ 0 x y = x ∧
        (∀ T ≥ (0 : ℝ), IsMildCocycleSolOn σ U F x y T (φ · x y)) ∧
        (∀ T ≥ (0 : ℝ), ∀ u : ℝ → E,
          IsMildCocycleSolOn σ U F x y T u → EqOn u (φ · x y) (Icc 0 T))) ∧
      (∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ (x : E) (y : Y),
        φ (t + τ) x y = φ t (φ τ x y) (σ τ y)) ∧
      ContinuousOn (fun p : ℝ × E × Y ↦ φ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) := by
  classical
  have hexists_Icc := exists_mildCocycleSolOn_of_apriori hU hU_cocycle hF hbound
  choose sol hsol using hexists_Icc
  let φ : ℝ → E → Y → E := fun t x y ↦
    if _ht : 0 ≤ t then sol x y (max t 1) (by positivity) t else x
  have hφ_eqOn : ∀ (x : E) (y : Y) {T : ℝ} (hT : 0 ≤ T),
      EqOn (φ · x y) (sol x y T hT) (Icc 0 T) := fun x y T hT t ht ↦ by
    simp only [φ, dite_eq_left ht.1]
    exact eqOn_of_isMildCocycleSolOn hU hF ((hsol x y (max t 1) (by positivity)).mono
      (le_max_left _ _)) ((hsol x y T hT).mono ht.2) ⟨ht.1, le_rfl⟩
  have hφ_sol : ∀ (x : E) (y : Y) {T : ℝ}, 0 ≤ T → IsMildCocycleSolOn σ U F x y T (φ · x y) :=
    fun x y T hT ↦ (hsol x y T hT).congr (hφ_eqOn x y hT)
  have hφ_zero : ∀ (x : E) (y : Y), φ 0 x y = x := fun x y ↦
    (hφ_sol x y le_rfl).apply_zero hU le_rfl
  have hφ_uniq : ∀ (x : E) (y : Y) {T : ℝ}, 0 ≤ T → ∀ u : ℝ → E,
      IsMildCocycleSolOn σ U F x y T u → EqOn u (φ · x y) (Icc 0 T) := fun x y T hT u hu ↦
    eqOn_of_isMildCocycleSolOn hU hF hu (hφ_sol x y hT)
  have hφ_cocycle : ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ (x : E) (y : Y),
      φ (t + τ) x y = φ t (φ τ x y) (σ τ y) := by
    intro t ht τ hτ x y
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [zero_add, hφ_zero]
    · have heq := hφ_uniq x y (add_nonneg hτ ht_pos.le) _
        (isMildCocycleSolOn_glue hU hU_cocycle hF.continuous hτ ht_pos.le
          (hφ_sol x y hτ) (hφ_sol (φ τ x y) (σ τ y) ht_pos.le))
        ⟨add_nonneg hτ ht_pos.le, le_rfl⟩
      dsimp only at heq
      rw [add_comm t τ, ← heq]; simp [glueMild, not_le.2 (lt_add_of_pos_right τ ht_pos)]
  exact ⟨φ, fun x y ↦ ⟨hφ_zero x y, fun T hT ↦ hφ_sol x y hT,
    fun T hT u hu ↦ hφ_uniq x y hT u hu⟩, hφ_cocycle,
    continuousOn_global_mild_cocycle hU hF hbound hφ_sol⟩

/-- **Maximal interval extension and bounded global continuation**: over a compact base flow `Y`
and Banach space `E`, under the linear cocycle law for `U`, any mild cocycle solution `ψ` on
`[0, h]` (`0 ≤ h`) extends uniquely to a maximal half-open interval `[0, α)` with `h < α`: every
subinterval `[0, T]` (`0 ≤ T < α`) carries a unique mild solution `u`, no mild solution exists on
`[0, T₀]` when `α = T₀ < ∞`, and if `u` is bounded on `[0, α)` then `α = ⊤` (global continuation
on `[0, ∞)`). -/
theorem exists_maximal_mildCocycleSolOn_of_compactSpace [CompleteSpace E] [CompactSpace Y]
    {σ : Flow ℝ Y} {U : ℝ → Y → (E →L[ℝ] E)} (hU : IsLinearPropagator σ U)
    (hU_cocycle : ∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ y : Y,
      U (t + τ) y = (U t (σ τ y)).comp (U τ y))
    {F : Y → E → E} (hF : IsUniformlyLocallyLipschitzOn F)
    {x : E} {y : Y} {h : ℝ} (hh : 0 ≤ h) {ψ : ℝ → E}
    (hψ : IsMildCocycleSolOn σ U F x y h ψ) :
    ∃ α : WithTop ℝ, ∃ u : ℝ → E,
      (h : WithTop ℝ) < α ∧
      EqOn u ψ (Icc 0 h) ∧
      (∀ T ≥ (0 : ℝ), (T : WithTop ℝ) < α → IsMildCocycleSolOn σ U F x y T u) ∧
      (∀ T ≥ (0 : ℝ), (T : WithTop ℝ) < α → ∀ v : ℝ → E,
        IsMildCocycleSolOn σ U F x y T v → EqOn v u (Icc 0 T)) ∧
      (∀ T₀ : ℝ, α = (T₀ : WithTop ℝ) → ¬ ∃ v : ℝ → E, IsMildCocycleSolOn σ U F x y T₀ v) ∧
      ((∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < α → ‖u t‖ ≤ M) → α = ⊤) := by
  classical
  let S : Set ℝ := { T : ℝ | 0 ≤ T ∧ ∃ v : ℝ → E, IsMildCocycleSolOn σ U F x y T v }
  have hhS : h ∈ S := ⟨hh, ψ, hψ⟩
  have hext : ∀ T ∈ S, ∃ τ₀ > (0 : ℝ), T + τ₀ ∈ S := by
    rintro T ⟨hT, v, hv⟩
    obtain ⟨τ₀, hτ₀, hstep⟩ := exists_step_mild_cocycle_of_compactSpace hU hF (norm_nonneg (v T))
    obtain ⟨w, hw⟩ := hstep (v T) (mem_closedBall_zero_iff.mpr le_rfl) (σ T y)
    exact ⟨τ₀, hτ₀, add_nonneg hT hτ₀.le, glueMild T v w,
      isMildCocycleSolOn_glue hU hU_cocycle hF.continuous hT hτ₀.le hv hw⟩
  let α : WithTop ℝ := if BddAbove S then ((sSup S : ℝ) : WithTop ℝ) else ⊤
  have h_lt_alpha_iff : ∀ T : ℝ, (T : WithTop ℝ) < α ↔ ∃ T' ∈ S, T < T' := by
    intro T
    by_cases hbdd : BddAbove S
    · simp only [α, ite_eq_left hbdd, WithTop.coe_lt_coe]
      refine ⟨fun hT ↦ exists_lt_of_lt_csSup ⟨h, hhS⟩ hT, fun ⟨T', hT', hTT'⟩ ↦ ?_⟩
      exact lt_of_lt_of_le hTT' (le_csSup hbdd hT')
    · simp only [α, ite_eq_right hbdd, WithTop.coe_lt_top, true_iff]
      exact not_bddAbove_iff.mp hbdd T
  have hh_lt : (h : WithTop ℝ) < α := by
    obtain ⟨τ₀, hτ₀, hmem⟩ := hext h hhS
    exact (h_lt_alpha_iff h).mpr ⟨h + τ₀, hmem, lt_add_of_pos_right h hτ₀⟩
  let u : ℝ → E := fun t ↦
    if ht : ∃ T ∈ S, t ≤ T then ht.choose_spec.1.2.choose t else x
  have hu_eq : ∀ T ∈ S, ∀ (v : ℝ → E), IsMildCocycleSolOn σ U F x y T v → EqOn u v (Icc 0 T) := by
    intro T hT v hv t ht
    have hex : ∃ T₁ ∈ S, t ≤ T₁ := ⟨T, hT, ht.2⟩
    have hu_t : u t = hex.choose_spec.1.2.choose t := dite_eq_left hex
    rw [hu_t]
    exact eqOn_of_isMildCocycleSolOn hU hF
      (hex.choose_spec.1.2.choose_spec.mono (min_le_left hex.choose T))
      (hv.mono (min_le_right hex.choose T)) ⟨ht.1, le_min hex.choose_spec.2 ht.2⟩
  have hu_sol : ∀ T ≥ (0 : ℝ), (T : WithTop ℝ) < α → IsMildCocycleSolOn σ U F x y T u := by
    intro T _ hTα
    obtain ⟨T', hT', hTT'⟩ := (h_lt_alpha_iff T).mp hTα
    exact (hT'.2.choose_spec.mono hTT'.le).congr (fun s hs ↦
      hu_eq T' hT' hT'.2.choose hT'.2.choose_spec ⟨hs.1, hs.2.trans hTT'.le⟩)
  refine ⟨α, u, hh_lt, hu_eq h hhS ψ hψ, hu_sol, fun T hT hTα v hv ↦
    eqOn_of_isMildCocycleSolOn hU hF hv (hu_sol T hT hTα), ?_, ?_⟩
  · intro T₀ hα ⟨v, hv⟩
    have hbdd : BddAbove S := by
      by_contra hnb
      simp [α, hnb] at hα
    have hT₀_eq : sSup S = T₀ := by
      simp only [α, ite_eq_left hbdd] at hα
      exact WithTop.coe_injective hα
    have hT₀_nn : 0 ≤ T₀ :=
      hh.trans (WithTop.coe_lt_coe.mp (hα ▸ hh_lt)).le
    have hT₀_mem : T₀ ∈ S := ⟨hT₀_nn, v, hv⟩
    obtain ⟨τ₀, hτ₀, hmem⟩ := hext T₀ hT₀_mem
    linarith [le_csSup hbdd hmem]
  · rintro ⟨M, hM⟩
    by_contra hne_top
    have hbdd : BddAbove S := by
      by_contra hnb
      exact hne_top (ite_eq_right hnb)
    have hα_eq : α = ((sSup S : ℝ) : WithTop ℝ) := ite_eq_left hbdd
    have hsup_pos : 0 < sSup S := by
      have hh_lt' : (h : WithTop ℝ) < ((sSup S : ℝ) : WithTop ℝ) := hα_eq ▸ hh_lt
      exact hh.trans_lt (WithTop.coe_lt_coe.mp hh_lt')
    obtain ⟨τ₀, hτ₀, hstep⟩ := exists_step_mild_cocycle_of_compactSpace hU hF
      (le_max_right M 0)
    let t₁ : ℝ := max 0 (sSup S - τ₀ / 2)
    have ht₁_nn : 0 ≤ t₁ := le_max_left 0 _
    have ht₁_lt : t₁ < sSup S := max_lt hsup_pos (sub_lt_self _ (half_pos hτ₀))
    have ht₁_α : (t₁ : WithTop ℝ) < α := hα_eq ▸ WithTop.coe_lt_coe.mpr ht₁_lt
    have hut₁_sol : IsMildCocycleSolOn σ U F x y t₁ u := hu_sol t₁ ht₁_nn ht₁_α
    have hut₁_ball : u t₁ ∈ closedBall (0 : E) (max M 0) := by
      rw [mem_closedBall, dist_zero_right]
      exact (hM t₁ ht₁_nn ht₁_α).trans (le_max_left M 0)
    obtain ⟨w, hw⟩ := hstep (u t₁) hut₁_ball (σ t₁ y)
    have hglue : t₁ + τ₀ ∈ S := ⟨add_nonneg ht₁_nn hτ₀.le, glueMild t₁ u w,
      isMildCocycleSolOn_glue hU hU_cocycle hF.continuous ht₁_nn hτ₀.le hut₁_sol hw⟩
    linarith [le_csSup hbdd hglue, le_max_right (0 : ℝ) (sSup S - τ₀ / 2)]

/-- **Differential equivalence for `U = id`**: when the propagator is the constant identity
operator, mild cocycle solutions on `[0, T]` (`0 ≤ T`) are precisely the curves satisfying the
initial condition `u 0 = x` and the right/interval derivative equation
`HasDerivWithinAt u (F (σ t y) (u t)) (Icc 0 T) t` for all `t ∈ [0, T]`. -/
theorem isMildCocycleSolOn_id_iff [CompleteSpace E] {σ : Flow ℝ Y} {F : Y → E → E}
    (hF : Continuous (uncurry F)) {x : E} {y : Y} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → E} :
    IsMildCocycleSolOn σ (fun _ _ ↦ ContinuousLinearMap.id ℝ E) F x y T u ↔
      u 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (σ t y) (u t)) (Icc 0 T) t := by
  constructor
  · intro hu
    refine ⟨hu.apply_zero (isLinearPropagator_const_id σ) hT, fun t ht ↦ ?_⟩
    have hg : ContinuousOn (fun s ↦ F (σ s y) (u s)) (Icc 0 T) :=
      hF.comp_continuousOn ((σ.continuous continuous_id continuous_const).continuousOn.prodMk
        hu.continuousOn)
    have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    have hd := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
      ((hg.mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)).const_add x
    exact hd.congr (fun s hs ↦ by simpa only [ContinuousLinearMap.id_apply] using hu.eq_integral hs)
      (by simpa only [ContinuousLinearMap.id_apply] using hu.eq_integral ht)
  · rintro ⟨hu0, hderiv⟩
    have hu_cont : ContinuousOn u (Icc 0 T) := fun t ht ↦ (hderiv t ht).continuousWithinAt
    refine ⟨hu_cont, fun t ht ↦ ?_⟩
    rcases ht.1.eq_or_lt with rfl | _
    · simp [hu0]
    · have hg : ContinuousOn (fun s ↦ F (σ s y) (u s)) (Icc 0 t) :=
        (hF.comp_continuousOn ((σ.continuous continuous_id continuous_const).continuousOn.prodMk
          hu_cont)).mono (Icc_subset_Icc_right ht.2)
      have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by rw [uIcc_of_le ht.1]; exact hu_cont.mono (Icc_subset_Icc_right ht.2))
        (by simpa [min_eq_left ht.1, max_eq_right ht.1] using fun s (hs : s ∈ Ioo 0 t) ↦
          ((hderiv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
        (hg.intervalIntegrable_of_Icc ht.1)
      have hint' : u t = x + ∫ s in (0 : ℝ)..t, F (σ s y) (u s) := by rw [hint, hu0]; abel
      simpa using hint'

end GlobalContinuation

/-! ### 5. Positive Exponential-Decay and Non-Compact Counterexample Witnesses -/

section Witnesses

/-- The real translation flow `σ(t, y) = t + y` on `ℝ`. -/
def realTranslationFlow : Flow ℝ ℝ where
  toFun t y := t + y
  cont' := continuous_fst.add continuous_snd
  map_add' t₁ t₂ y := add_assoc t₁ t₂ y
  map_zero' y := zero_add y

/-- Evaluation formula for `PaperLib.ODE.realTranslationFlow`. -/
@[simp, grind =]
theorem realTranslationFlow_apply (t y : ℝ) : realTranslationFlow t y = t + y := by rfl

/-- **Positive global mild cocycle witness**: on `E = ℝ` over the trivial compact flow `Y = Unit`
with `U = id` and `F _ u = -u`, all hypotheses of `existsUnique_global_mild_cocycle_of_compactSpace`
hold and the unique global mild cocycle is `(t, x, _) ↦ Real.exp (-t) * x`. -/
private theorem existsUnique_global_mild_cocycle_neg_witness :
    IsLinearPropagator (Flow.id ℝ Unit) (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) ∧
      IsUniformlyLocallyLipschitzOn (fun (_ : Unit) (u : ℝ) ↦ -u) ∧
      ∃ φ : ℝ → ℝ → Unit → ℝ,
        (∀ t ≥ (0 : ℝ), ∀ x y, φ t x y = Real.exp (-t) * x) ∧
        (∀ x y, ∀ T ≥ (0 : ℝ), IsMildCocycleSolOn (Flow.id ℝ Unit)
          (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ u ↦ -u) x y T (φ · x y)) ∧
        (∀ t ≥ (0 : ℝ), ∀ τ ≥ (0 : ℝ), ∀ x y,
          φ (t + τ) x y = φ t (φ τ x y) (Flow.id ℝ Unit τ y)) ∧
        ContinuousOn (fun p : ℝ × ℝ × Unit ↦ φ p.1 p.2.1 p.2.2) (Ici 0 ×ˢ univ ×ˢ univ) := by
  let σ : Flow ℝ Unit := Flow.id ℝ Unit
  let U : ℝ → Unit → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  let F : Unit → ℝ → ℝ := fun _ u ↦ -u
  have hU : IsLinearPropagator σ U := isLinearPropagator_const_id σ
  have hF : IsUniformlyLocallyLipschitzOn F :=
    ⟨continuous_snd.neg, fun _ _ ↦ ⟨1, fun _ ↦ (LipschitzWith.id.neg).lipschitzOnWith⟩⟩
  have hsol_exp : ∀ (x : ℝ) (y : Unit) (T : ℝ), 0 ≤ T →
      IsMildCocycleSolOn σ U F x y T (fun t ↦ Real.exp (-t) * x) := fun x y T hT ↦
    (isMildCocycleSolOn_id_iff hF.continuous hT).2 ⟨by simp, fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * x) (Real.exp (-t) * (-1) * x) t :=
        ((hasDerivAt_neg t).exp).mul_const x
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * x) (-(Real.exp (-t) * x)) t := by
        convert h1 using 1; ring
      exact hd.hasDerivWithinAt⟩
  have hbound : ∀ R ≥ (0 : ℝ), ∀ T > (0 : ℝ), ∃ M : ℝ,
      ∀ (x : ℝ) (y : Unit) (T' : ℝ) (u : ℝ → ℝ),
        x ∈ closedBall (0 : ℝ) R → 0 < T' → T' ≤ T →
          IsMildCocycleSolOn σ U F x y T' u → ∀ t ∈ Icc 0 T', ‖u t‖ ≤ M := fun R _ T _ ↦
    ⟨R, fun x y T' u hx hT' _ hu t ht ↦ by
      rw [eqOn_of_isMildCocycleSolOn hU hF hu (hsol_exp x y T' hT'.le) ht,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hx_le : |x| ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
      nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht.1), abs_nonneg x]⟩
  obtain ⟨φ, hφ_prop, hφ_coc, hφ_cont⟩ := existsUnique_global_mild_cocycle_of_compactSpace hU
    (fun _ _ _ _ _ ↦ by ext; simp [U]) hF hbound
  exact ⟨hU, hF, φ, fun t ht x y ↦
    ((hφ_prop x y).2.2 t ht _ (hsol_exp x y t ht) ⟨ht, le_rfl⟩).symm,
    fun x y T hT ↦ (hφ_prop x y).2.1 T hT, hφ_coc, hφ_cont⟩

/-- Explicit quadratic solution characterization for `F y _ = y` over `realTranslationFlow`. -/
theorem isMildCocycleSolOn_translation_iff {x y T : ℝ} {u : ℝ → ℝ} :
    IsMildCocycleSolOn realTranslationFlow (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun y _ ↦ y) x y T u ↔ EqOn u (fun t ↦ x + t ^ 2 / 2 + t * y) (Icc 0 T) := by
  have hint_eval : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, (s + y)) = t ^ 2 / 2 + t * y := fun t ↦ by
    have h1 := intervalIntegral.integral_add (μ := volume)
      (continuous_id.intervalIntegrable 0 t) (intervalIntegrable_const (c := y))
    have hid : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ ↦ r * r / 2) s s := fun s _ ↦ by
        have hd := ((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).div_const 2
        convert hd using 1; ring
      simpa [sq] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 t)
    simpa [hid, mul_comm y t] using h1
  rw [isMildCocycleSolOn_iff]
  refine ⟨fun ⟨_, h_int⟩ t ht ↦ by simpa [hint_eval t, add_assoc] using h_int t ht, fun heq ↦
    ⟨(by fun_prop : Continuous fun t : ℝ ↦ x + t ^ 2 / 2 + t * y).continuousOn.congr heq,
      fun t ht ↦ by rw [heq ht]; simp [hint_eval t, add_assoc]⟩⟩

/-- **Non-compact base counterexample**: for `E = ℝ`, `Y = ℝ` with `realTranslationFlow`,
`U = id`, and `F y _ = y`, `F` is uniformly locally Lipschitz (`0`-Lipschitz in `u`), yet uniform
local ball trapping (`closedBall 0 1`) fails for every `δ > 0` and `T > 0`. -/
theorem not_exists_local_mild_cocycle_translationFlow :
    IsLinearPropagator realTranslationFlow (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ) ∧
      IsUniformlyLocallyLipschitzOn (fun (y _ : ℝ) ↦ y) ∧
      ¬ ∃ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ φ : ℝ → ℝ → ℝ → ℝ,
        ∀ x ∈ closedBall (0 : ℝ) δ, ∀ y : ℝ,
          (∀ t ∈ Icc 0 T, φ t x y ∈ closedBall (0 : ℝ) 1) ∧
          IsMildCocycleSolOn realTranslationFlow (fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ)
            (fun y _ ↦ y) x y T (φ · x y) := by
  refine ⟨isLinearPropagator_const_id realTranslationFlow,
    ⟨continuous_fst, fun _ _ ↦ ⟨0, fun _ ↦ (LipschitzWith.const _).lipschitzOnWith⟩⟩, ?_⟩
  rintro ⟨δ, hδ, T, hT, φ, hφ⟩
  obtain ⟨htrap, hsol⟩ := hφ 0 (mem_closedBall_self hδ.le) (2 / T)
  have hval := isMildCocycleSolOn_translation_iff.1 hsol ⟨hT.le, le_rfl⟩
  have hbound : φ T 0 (2 / T) ∈ closedBall (0 : ℝ) 1 := htrap T ⟨hT.le, le_rfl⟩
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, hval] at hbound
  dsimp only at hbound
  rw [show (0 : ℝ) + T ^ 2 / 2 + T * (2 / T) = T ^ 2 / 2 + 2 by field_simp; ring] at hbound
  linarith [sq_nonneg T, le_abs_self (T ^ 2 / 2 + 2)]

end Witnesses

end PaperLib.ODE
