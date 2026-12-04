module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Analysis.Complex.CasoratiWeierstrass
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Complex-Analytic Curves, Vertical Slices, Tube Separation, and Spherical Arc Limits

This module develops global complex-analytic curves in `ℂⁿ` and `ℂ × ℂ`, discreteness and local
finiteness of non-vertical slices, compact tube separation around punctured closed discs, and
one-point compactification (`OnePoint`) limit characterizations culminating in an arc oscillation
theorem at isolated essential singularities:

1. **Complex-analytic curves**:
   `Complex.IsAnalyticCurve` (common zero locus of `n - 1` entire functions on `Fin n → ℂ`) and
   `Complex.IsPlanarAnalyticCurve` (zero locus of a single entire function on `ℂ × ℂ`), with
   closure properties (`empty`, `univ`, `union`, `isClosed`), equivalence at `n = 2` via
   `finTwoArrowEquiv ℂ`, and positive/negative witnesses (`verticalLine`, `horizontalLine`, and
   `not_isPlanarAnalyticCurve_closedBall`).
2. **Vertical slices and compact tube separation**:
   `Complex.verticalSlice`, closedness, discreteness (`isDiscrete_verticalSlice`) and bounded
   finiteness (`finite_verticalSlice_inter_closedBall`) whenever the vertical line `{z₁} ×ˢ univ`
   is not contained in the curve, compact punctured closed discs `Complex.puncturedClosedBall`,
   and compact tube separation (`exists_closedBall_prod_puncturedClosedBall_disjoint`).
3. **Spherical limits and essential-singularity arcs**:
   `OnePoint.tendsto_coe_nhds_infty_iff_norm_atTop` and `OnePoint.exists_tendsto_coe_iff` on any
   proper normed abelian group `E`, together with
   `Complex.exists_arc_not_hasLimit_onePoint_of_not_meromorphicAt`: every function holomorphic on a
   punctured disc `Metric.ball ζ r \ {ζ}` with an essential singularity at `ζ` (`¬ MeromorphicAt`)
   admits a continuous arc `γ : ℝ → ℂ` from any basepoint `z₀ ∈ Metric.ball ζ r \ {ζ}` to `ζ`,
   staying inside the punctured disc on `[0, 1)`, along which `f ∘ γ` has no limit in `OnePoint ℂ`.

## Main declarations

* `Complex.IsAnalyticCurve`, `Complex.isAnalyticCurve_def`, `Complex.isAnalyticCurve_iff`,
  `Complex.IsAnalyticCurve.isClosed`: global complex-analytic curves in `Fin n → ℂ`.
* `Complex.IsPlanarAnalyticCurve`, `Complex.isPlanarAnalyticCurve_def`,
  `Complex.isPlanarAnalyticCurve_iff`, `Complex.isPlanarAnalyticCurve_empty`,
  `Complex.isPlanarAnalyticCurve_univ`, `Complex.IsPlanarAnalyticCurve.union`,
  `Complex.IsPlanarAnalyticCurve.isClosed`, `Complex.isPlanarAnalyticCurve_iff_isAnalyticCurve`,
  `Complex.isPlanarAnalyticCurve_verticalLine`, `Complex.isPlanarAnalyticCurve_horizontalLine`,
  `Complex.not_isPlanarAnalyticCurve_closedBall`: planar complex-analytic curves, closure laws,
  dimension-2 correspondence, and positive/negative witnesses.
* `Complex.verticalSlice`, `Complex.verticalSlice_def`, `Complex.mem_verticalSlice_iff`,
  `Complex.IsPlanarAnalyticCurve.isClosed_verticalSlice`,
  `Complex.IsPlanarAnalyticCurve.isDiscrete_verticalSlice`,
  `Complex.IsPlanarAnalyticCurve.finite_verticalSlice_inter_closedBall`: vertical slices of planar
  analytic curves, discreteness, and finiteness inside closed discs.
* `Complex.puncturedClosedBall`, `Complex.puncturedClosedBall_def`,
  `Complex.mem_puncturedClosedBall_iff`, `Complex.isCompact_puncturedClosedBall`,
  `Complex.isCompact_closedBall_prod_puncturedClosedBall`,
  `Complex.IsPlanarAnalyticCurve.exists_closedBall_prod_puncturedClosedBall_disjoint`:
  compact punctured closed discs and compact tube separation away from planar analytic curves.
* `OnePoint.tendsto_coe_nhds_infty_iff_norm_atTop`, `OnePoint.exists_tendsto_coe_iff`:
  characterizations of convergence in `OnePoint E` for proper normed abelian groups.
* `Complex.exists_arc_not_hasLimit_onePoint_of_not_meromorphicAt`: continuous arc into an
  isolated essential singularity along which `f` has no limit in `OnePoint ℂ`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped OnePoint

namespace OnePoint

section SphericalLimits

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
variable {α : Type*} {l : Filter α} {f : α → E}

/-- In a proper normed abelian group `E`, a map `f : α → E` tends to `∞ : OnePoint E` along a
filter `l` if and only if `‖f a‖ → ∞` along `l`. -/
theorem tendsto_coe_nhds_infty_iff_norm_atTop :
    Tendsto (fun a ↦ (f a : OnePoint E)) l (𝓝 (∞ : OnePoint E)) ↔
      Tendsto (fun a ↦ ‖f a‖) l atTop := by
  change Tendsto (OnePoint.some ∘ f) l (𝓝 (∞ : OnePoint E)) ↔ _
  rw [← tendsto_comap_iff, comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]

/-- In a proper normed abelian group `E`, a map `f : α → E` has a limit in `OnePoint E` along a
filter `l` if and only if either `f` converges to a finite limit in `E` or `‖f a‖ → ∞` along
`l`. -/
theorem exists_tendsto_coe_iff :
    (∃ L : OnePoint E, Tendsto (fun a ↦ (f a : OnePoint E)) l (𝓝 L)) ↔
      (∃ c : E, Tendsto f l (𝓝 c)) ∨ Tendsto (fun a ↦ ‖f a‖) l atTop := by
  rw [OnePoint.exists, or_comm, tendsto_coe_nhds_infty_iff_norm_atTop]
  refine or_congr_left (exists_congr fun c ↦ ?_)
  change Tendsto (OnePoint.some ∘ f) l (𝓝 (c : OnePoint E)) ↔ _
  rw [← tendsto_comap_iff, comap_coe_nhds]

end SphericalLimits

end OnePoint

namespace Complex

/-! ### Complex-analytic curves in `ℂⁿ` and `ℂ × ℂ` -/

section AnalyticCurves

/-- A subset `S ⊆ (Fin n → ℂ)` is a global *complex-analytic curve* if it is the common zero locus
of `n - 1` entire functions `f i : (Fin n → ℂ) → ℂ`. -/
def IsAnalyticCurve {n : ℕ} (S : Set (Fin n → ℂ)) : Prop :=
  ∃ f : Fin (n - 1) → (Fin n → ℂ) → ℂ, (∀ i, Differentiable ℂ (f i)) ∧ S = {z | ∀ i, f i z = 0}

/-- Definitional characterization of `Complex.IsAnalyticCurve`. -/
theorem isAnalyticCurve_def {n : ℕ} (S : Set (Fin n → ℂ)) :
    IsAnalyticCurve S ↔
      ∃ f : Fin (n - 1) → (Fin n → ℂ) → ℂ,
        (∀ i, Differentiable ℂ (f i)) ∧ S = {z | ∀ i, f i z = 0} :=
  Iff.rfl

@[simp, grind =]
theorem isAnalyticCurve_iff {n : ℕ} {S : Set (Fin n → ℂ)} :
    IsAnalyticCurve S ↔
      ∃ f : Fin (n - 1) → (Fin n → ℂ) → ℂ,
        (∀ i, Differentiable ℂ (f i)) ∧ S = {z | ∀ i, f i z = 0} :=
  Iff.rfl

/-- Every global complex-analytic curve in `Fin n → ℂ` is closed. -/
theorem IsAnalyticCurve.isClosed {n : ℕ} {S : Set (Fin n → ℂ)} (hS : IsAnalyticCurve S) :
    IsClosed S := by
  rcases hS with ⟨f, hf, rfl⟩
  have heq : {z : Fin n → ℂ | ∀ i, f i z = 0} = ⋂ i, f i ⁻¹' {0} := by
    ext z
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (hf i).continuous

/-- A subset `S ⊆ ℂ × ℂ` is a *planar complex-analytic curve* if it is the zero locus of an entire
function `A : ℂ × ℂ → ℂ`. -/
def IsPlanarAnalyticCurve (S : Set (ℂ × ℂ)) : Prop :=
  ∃ A : ℂ × ℂ → ℂ, Differentiable ℂ A ∧ S = {p | A p = 0}

/-- Definitional characterization of `Complex.IsPlanarAnalyticCurve`. -/
theorem isPlanarAnalyticCurve_def (S : Set (ℂ × ℂ)) :
    IsPlanarAnalyticCurve S ↔ ∃ A : ℂ × ℂ → ℂ, Differentiable ℂ A ∧ S = {p | A p = 0} :=
  Iff.rfl

@[simp, grind =]
theorem isPlanarAnalyticCurve_iff {S : Set (ℂ × ℂ)} :
    IsPlanarAnalyticCurve S ↔ ∃ A : ℂ × ℂ → ℂ, Differentiable ℂ A ∧ S = {p | A p = 0} :=
  Iff.rfl

/-- The empty subset of `ℂ × ℂ` is a planar complex-analytic curve. -/
theorem isPlanarAnalyticCurve_empty : IsPlanarAnalyticCurve (∅ : Set (ℂ × ℂ)) :=
  ⟨fun _ ↦ 1, differentiable_const 1, by ext p; simp⟩

/-- The whole plane `ℂ × ℂ` is a planar complex-analytic curve. -/
theorem isPlanarAnalyticCurve_univ : IsPlanarAnalyticCurve (Set.univ : Set (ℂ × ℂ)) :=
  ⟨fun _ ↦ 0, differentiable_const 0, by ext p; simp⟩

/-- The union of two planar complex-analytic curves is a planar complex-analytic curve. -/
theorem IsPlanarAnalyticCurve.union {S₁ S₂ : Set (ℂ × ℂ)}
    (h₁ : IsPlanarAnalyticCurve S₁) (h₂ : IsPlanarAnalyticCurve S₂) :
    IsPlanarAnalyticCurve (S₁ ∪ S₂) := by
  rcases h₁ with ⟨A₁, hA₁, rfl⟩
  rcases h₂ with ⟨A₂, hA₂, rfl⟩
  refine ⟨fun p ↦ A₁ p * A₂ p, hA₁.mul hA₂, ?_⟩
  ext p
  simp [mul_eq_zero]

/-- Every planar complex-analytic curve is closed in `ℂ × ℂ`. -/
theorem IsPlanarAnalyticCurve.isClosed {S : Set (ℂ × ℂ)} (hS : IsPlanarAnalyticCurve S) :
    IsClosed S := by
  rcases hS with ⟨A, hA, rfl⟩
  exact isClosed_singleton.preimage hA.continuous

/-- A subset `S ⊆ ℂ × ℂ` is a planar complex-analytic curve if and only if its preimage under
`finTwoArrowEquiv ℂ : (Fin 2 → ℂ) ≃ ℂ × ℂ` is a complex-analytic curve in `Fin 2 → ℂ`. -/
theorem isPlanarAnalyticCurve_iff_isAnalyticCurve (S : Set (ℂ × ℂ)) :
    IsPlanarAnalyticCurve S ↔ IsAnalyticCurve (finTwoArrowEquiv ℂ ⁻¹' S) := by
  have hfwd : Differentiable ℂ (finTwoArrowEquiv ℂ) :=
    (differentiable_apply (0 : Fin 2)).prodMk (differentiable_apply (1 : Fin 2))
  have hbwd : Differentiable ℂ (finTwoArrowEquiv ℂ).symm := by
    intro p
    refine differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases j
    · simp [finTwoArrowEquiv_symm_apply]
    · simp [finTwoArrowEquiv_symm_apply]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun _ z ↦ A (finTwoArrowEquiv ℂ z), fun _ ↦ hA.comp hfwd, ?_⟩
    ext z
    simp
  · rintro ⟨f, hf, hS⟩
    refine ⟨fun p ↦ f 0 ((finTwoArrowEquiv ℂ).symm p), (hf 0).comp hbwd, ?_⟩
    ext p
    have hmem : p ∈ S ↔ (finTwoArrowEquiv ℂ).symm p ∈ finTwoArrowEquiv ℂ ⁻¹' S := by
      simp
    rw [hmem, hS]
    simp

/-- Every vertical line `{p : ℂ × ℂ | p.1 = z₀}` is a planar complex-analytic curve. -/
theorem isPlanarAnalyticCurve_verticalLine (z₀ : ℂ) :
    IsPlanarAnalyticCurve {p : ℂ × ℂ | p.1 = z₀} :=
  ⟨fun p ↦ p.1 - z₀, differentiable_fst.sub_const z₀, by ext p; simp [sub_eq_zero]⟩

/-- Every horizontal line `{p : ℂ × ℂ | p.2 = w₀}` is a planar complex-analytic curve. -/
theorem isPlanarAnalyticCurve_horizontalLine (w₀ : ℂ) :
    IsPlanarAnalyticCurve {p : ℂ × ℂ | p.2 = w₀} :=
  ⟨fun p ↦ p.2 - w₀, differentiable_snd.sub_const w₀, by ext p; simp [sub_eq_zero]⟩

/-- The closed unit ball `Metric.closedBall (0 : ℂ × ℂ) 1` is not a planar complex-analytic
curve. -/
theorem not_isPlanarAnalyticCurve_closedBall :
    ¬ IsPlanarAnalyticCurve (Metric.closedBall (0 : ℂ × ℂ) 1) := by
  rintro ⟨A, hA, hball⟩
  let g : ℂ → ℂ := fun w ↦ A (0, w)
  have hg_diff : Differentiable ℂ g :=
    hA.comp ((differentiable_const (0 : ℂ)).prodMk differentiable_id)
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hg_zero_ball : ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
    have hmem : ((0 : ℂ), w) ∈ Metric.closedBall (0 : ℂ × ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg w)]
      exact (mem_ball_zero_iff.mp hw).le
    rw [hball] at hmem
    exact hmem
  have hg_all : EqOn g 0 Set.univ :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
      hg_zero_ball
  have htwo : ((0 : ℂ), (2 : ℂ)) ∈ Metric.closedBall (0 : ℂ × ℂ) 1 := by
    rw [hball]
    exact hg_all (mem_univ 2)
  rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at htwo
  norm_num at htwo

end AnalyticCurves

/-! ### Vertical slices, punctured closed discs, and compact tube separation -/

section VerticalSlicesAndTubes

/-- The vertical slice of `S ⊆ ℂ × ℂ` at `z : ℂ`, i.e., `{w : ℂ | (z, w) ∈ S}`. -/
def verticalSlice (S : Set (ℂ × ℂ)) (z : ℂ) : Set ℂ :=
  {w | (z, w) ∈ S}

/-- Definitional equality for `Complex.verticalSlice`. -/
theorem verticalSlice_def (S : Set (ℂ × ℂ)) (z : ℂ) :
    verticalSlice S z = {w | (z, w) ∈ S} :=
  rfl

@[simp, grind =]
theorem mem_verticalSlice_iff {S : Set (ℂ × ℂ)} {z w : ℂ} :
    w ∈ verticalSlice S z ↔ (z, w) ∈ S :=
  Iff.rfl

/-- Every vertical slice of a planar complex-analytic curve is closed in `ℂ`. -/
theorem IsPlanarAnalyticCurve.isClosed_verticalSlice {S : Set (ℂ × ℂ)}
    (hS : IsPlanarAnalyticCurve S) (z : ℂ) :
    IsClosed (verticalSlice S z) :=
  hS.isClosed.preimage (continuous_const.prodMk continuous_id)

/-- If a planar complex-analytic curve `S` does not contain the entire vertical line
`{z₁} ×ˢ Set.univ`, then its vertical slice `verticalSlice S z₁` is discrete in `ℂ`. -/
theorem IsPlanarAnalyticCurve.isDiscrete_verticalSlice {S : Set (ℂ × ℂ)}
    (hS : IsPlanarAnalyticCurve S) {z₁ : ℂ} (hsub : ¬ ({z₁} ×ˢ Set.univ ⊆ S)) :
    IsDiscrete (verticalSlice S z₁) := by
  rcases hS with ⟨A, hA, rfl⟩
  let g : ℂ → ℂ := fun w ↦ A (z₁, w)
  have hg_diff : Differentiable ℂ g :=
    hA.comp ((differentiable_const z₁).prodMk differentiable_id)
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hnot_zero : ¬ EqOn g 0 Set.univ := by
    intro hzero
    refine hsub ?_
    rintro ⟨z, w⟩ ⟨hz, -⟩
    have hz' : z = z₁ := mem_singleton_iff.mp hz
    subst hz'
    exact hzero (mem_univ w)
  have hcod : ∀ᶠ w in codiscrete ℂ, g w ≠ 0 :=
    (hg_an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      hnot_zero
  have hmem : (verticalSlice {p : ℂ × ℂ | A p = 0} z₁)ᶜ ∈ codiscrete ℂ :=
    Filter.mem_of_superset hcod fun w hw ↦ hw
  exact (compl_mem_codiscrete_iff.mp hmem).2

/-- If a planar complex-analytic curve `S` does not contain `{z₁} ×ˢ Set.univ`, then its vertical
slice at `z₁` meets every closed disc `Metric.closedBall 0 r` in only finitely many points. -/
theorem IsPlanarAnalyticCurve.finite_verticalSlice_inter_closedBall {S : Set (ℂ × ℂ)}
    (hS : IsPlanarAnalyticCurve S) {z₁ : ℂ} (hsub : ¬ ({z₁} ×ˢ Set.univ ⊆ S)) (r : ℝ) :
    (verticalSlice S z₁ ∩ Metric.closedBall 0 r).Finite := by
  rcases hS with ⟨A, hA, rfl⟩
  let g : ℂ → ℂ := fun w ↦ A (z₁, w)
  have hg_diff : Differentiable ℂ g :=
    hA.comp ((differentiable_const z₁).prodMk differentiable_id)
  have hg_an : AnalyticOnNhd ℂ g Set.univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hex : ∃ w₀ : ℂ, g w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hsub ?_
    rintro ⟨z, w⟩ ⟨hz, -⟩
    have hz' : z = z₁ := mem_singleton_iff.mp hz
    subst hz'
    exact hall w
  obtain ⟨w₀, hw₀⟩ := hex
  have hfin := hg_an.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ w₀)
    hw₀ (isCompact_closedBall (0 : ℂ) r) (subset_univ _)
  convert hfin using 1
  ext w
  simp [g, and_comm]

/-- The closed disc `Metric.closedBall 0 r` with open `ε`-balls centered at points of
`P ∩ Metric.closedBall 0 r` removed. -/
noncomputable def puncturedClosedBall (P : Set ℂ) (r ε : ℝ) : Set ℂ :=
  Metric.closedBall 0 r \ ⋃ w ∈ P ∩ Metric.closedBall 0 r, Metric.ball w ε

/-- Definitional equality for `Complex.puncturedClosedBall`. -/
theorem puncturedClosedBall_def (P : Set ℂ) (r ε : ℝ) :
    puncturedClosedBall P r ε =
      Metric.closedBall 0 r \ ⋃ w ∈ P ∩ Metric.closedBall 0 r, Metric.ball w ε :=
  rfl

@[simp, grind =]
theorem mem_puncturedClosedBall_iff {P : Set ℂ} {r ε : ℝ} {w : ℂ} :
    w ∈ puncturedClosedBall P r ε ↔ ‖w‖ ≤ r ∧ ∀ p ∈ P, ‖p‖ ≤ r → ε ≤ ‖w - p‖ := by
  simp only [puncturedClosedBall, Set.mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, mem_inter_iff,
    mem_ball_iff_norm, not_exists, not_lt, and_imp]

/-- Every punctured closed disc `Complex.puncturedClosedBall P r ε` is compact. -/
theorem isCompact_puncturedClosedBall (P : Set ℂ) (r ε : ℝ) :
    IsCompact (puncturedClosedBall P r ε) :=
  (isCompact_closedBall (0 : ℂ) r).diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)

/-- The product `Metric.closedBall z₁ ϱ ×ˢ Complex.puncturedClosedBall P r ε` is compact. -/
theorem isCompact_closedBall_prod_puncturedClosedBall (z₁ : ℂ) (ϱ : ℝ) (P : Set ℂ) (r ε : ℝ) :
    IsCompact (Metric.closedBall z₁ ϱ ×ˢ puncturedClosedBall P r ε) :=
  (isCompact_closedBall z₁ ϱ).prod (isCompact_puncturedClosedBall P r ε)

/-- **Compact tube separation away from a planar complex-analytic curve**: for any planar
complex-analytic curve `S ⊆ ℂ × ℂ`, basepoint `z₁ : ℂ`, radius `r : ℝ`, and excision radius
`ε > 0`, there exists `ϱ > 0` such that the compact product tube
`Metric.closedBall z₁ ϱ ×ˢ puncturedClosedBall (verticalSlice S z₁) r ε` is disjoint from `S`. -/
theorem IsPlanarAnalyticCurve.exists_closedBall_prod_puncturedClosedBall_disjoint
    {S : Set (ℂ × ℂ)} (hS : IsPlanarAnalyticCurve S) (z₁ : ℂ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϱ > 0,
      Disjoint (Metric.closedBall z₁ ϱ ×ˢ puncturedClosedBall (verticalSlice S z₁) r ε) S := by
  let K : Set ℂ := puncturedClosedBall (verticalSlice S z₁) r ε
  have hsub_compl : ({z₁} : Set ℂ) ×ˢ K ⊆ Sᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ hmemS
    have hz' : z = z₁ := mem_singleton_iff.mp hz
    subst hz'
    obtain ⟨hw_le, hfar⟩ := mem_puncturedClosedBall_iff.mp hw
    have hle : ε ≤ ‖w - w‖ := hfar w hmemS hw_le
    rw [sub_self, norm_zero] at hle
    exact hε.not_ge hle
  obtain ⟨U, V, hU_open, -, hz₁U, hKV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_puncturedClosedBall _ r ε)
      hS.isClosed.isOpen_compl hsub_compl
  obtain ⟨ϱ, hϱ, hball_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hU_open.mem_nhds (hz₁U (mem_singleton z₁)))
  refine ⟨ϱ, hϱ, Set.disjoint_left.mpr fun p hp hpS ↦ ?_⟩
  exact hUV_sub ⟨hball_sub hp.1, hKV hp.2⟩ hpS

end VerticalSlicesAndTubes

/-! ### Essential-singularity oscillating arc theorem -/

section EssentialSingularityArc

/-- Polar interpolation joining two nonzero complex numbers `u, v : ℂ` as `s` varies in `[0, 1]`,
staying strictly away from `0` with norm linearly interpolating between `‖u‖` and `‖v‖`. -/
private noncomputable def polarSeg (u v : ℂ) (s : ℝ) : ℂ :=
  (((1 - s) * ‖u‖ + s * ‖v‖ : ℝ) : ℂ) *
    Complex.exp ((((1 - s) * Complex.arg u + s * Complex.arg v : ℝ) : ℂ) * Complex.I)

private lemma continuous_polarSeg (u v : ℂ) : Continuous (polarSeg u v) := by
  unfold polarSeg
  fun_prop

private lemma polarSeg_zero (u v : ℂ) : polarSeg u v 0 = u := by
  simp [polarSeg, Complex.norm_mul_exp_arg_mul_I]

private lemma polarSeg_one (u v : ℂ) : polarSeg u v 1 = v := by
  simp [polarSeg, Complex.norm_mul_exp_arg_mul_I]

private lemma norm_polarSeg {u v : ℂ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖polarSeg u v s‖ = (1 - s) * ‖u‖ + s * ‖v‖ := by
  have hnonneg : 0 ≤ (1 - s) * ‖u‖ + s * ‖v‖ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (norm_nonneg u))
      (mul_nonneg hs0 (norm_nonneg v))
  rw [polarSeg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Piecewise polar-interpolated curve `ℝ → ℂ` passing through `z n` at each integer `n : ℕ`,
constant equal to `z 0` on `(-∞, 0]`, and interpolating in polar coordinates around `ζ` on each
unit interval `[n, n + 1]`. -/
private noncomputable def polarChain (ζ : ℂ) (z : ℕ → ℂ) (u : ℝ) : ℂ :=
  if u ≤ 0 then z 0
  else
    let n : ℕ := ⌊u⌋₊
    ζ + polarSeg (z n - ζ) (z (n + 1) - ζ) (u - (n : ℝ))

private lemma polarChain_eqOn_Icc (ζ : ℂ) (z : ℕ → ℂ) (n : ℕ) :
    EqOn (polarChain ζ z)
      (fun u ↦ ζ + polarSeg (z n - ζ) (z (n + 1) - ζ) (u - (n : ℝ)))
      (Set.Icc (n : ℝ) (n + 1 : ℕ)) := by
  intro u hu
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hpos : ¬ (((n + 1 : ℕ) : ℝ) ≤ 0) := not_le.mpr (by positivity)
    have hfl : ⌊((n + 1 : ℕ) : ℝ)⌋₊ = n + 1 := Nat.floor_natCast (n + 1)
    simp only [polarChain, hpos, ↓reduceIte, hfl, sub_self, polarSeg_zero]
    have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hsub, polarSeg_one]
  · rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · by_cases hn : n = 0
      · subst hn
        simp [polarChain, polarSeg_zero]
      · have hpos : ¬ ((n : ℝ) ≤ 0) := by
          have : 0 < n := Nat.pos_of_ne_zero hn
          exact not_le.mpr (by positivity)
        have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
        simp [polarChain, hpos, hfl, polarSeg_zero]
    · have hpos : ¬ (u ≤ 0) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hfl : ⌊u⌋₊ = n :=
        (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) n])).mpr
          ⟨hgt.le, by simpa using hlt⟩
      simp [polarChain, hpos, hfl]

private lemma polarChain_nat (ζ : ℂ) (z : ℕ → ℂ) (n : ℕ) : polarChain ζ z (n : ℝ) = z n := by
  have h := polarChain_eqOn_Icc ζ z n ⟨le_rfl, by norm_cast; omega⟩
  simpa [polarSeg_zero] using h

private lemma continuous_polarChain (ζ : ℂ) (z : ℕ → ℂ) : Continuous (polarChain ζ z) := by
  have hIic : ∀ N : ℕ, ContinuousOn (polarChain ζ z) (Set.Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      refine (continuousOn_const (c := z 0)).congr fun u hu ↦ ?_
      have hu0 : u ≤ 0 := by simpa using hu
      simp [polarChain, hu0]
    | succ N ih =>
      have hunion : Set.Iic ((N + 1 : ℕ) : ℝ) =
          Set.Iic (N : ℝ) ∪ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ) := by
        ext u
        simp only [mem_Iic, mem_union, mem_Icc]
        constructor
        · intro hu
          rcases le_or_gt u (N : ℝ) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.le, hu⟩
        · rintro (h | ⟨-, h⟩)
          · exact h.trans (by norm_cast; omega)
          · exact h
      rw [hunion]
      refine ih.union_of_isClosed ?_ isClosed_Iic isClosed_Icc
      have hcont : Continuous (fun u : ℝ ↦
          ζ + polarSeg (z N - ζ) (z (N + 1) - ζ) (u - (N : ℝ))) :=
        continuous_const.add ((continuous_polarSeg _ _).comp (continuous_id.sub continuous_const))
      exact hcont.continuousOn.congr (polarChain_eqOn_Icc ζ z N)
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨N, hN⟩ := exists_nat_gt u
  exact (hIic N).continuousAt (Iic_mem_nhds hN)

/-- Reparametrization of `polarChain ζ z` onto `(-∞, 1)` extended by `ζ` on `[1, ∞)`. -/
private noncomputable def polarArc (ζ : ℂ) (z : ℕ → ℂ) (t : ℝ) : ℂ :=
  if t < 1 then polarChain ζ z (1 / (1 - t) - 1) else ζ

private lemma polarArc_step (ζ : ℂ) (z : ℕ → ℂ) (n : ℕ) :
    polarArc ζ z (1 - 1 / (n + 1 : ℝ)) = z n := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlt : 1 - 1 / (n + 1 : ℝ) < 1 := by linarith [div_pos one_pos hpos]
  have hcalc : 1 / (1 - (1 - 1 / (n + 1 : ℝ))) - 1 = (n : ℝ) := by
    have : 1 - (1 - 1 / (n + 1 : ℝ)) = 1 / (n + 1 : ℝ) := by ring
    rw [this, one_div_one_div]
    ring
  simp only [polarArc, hlt, ↓reduceIte, hcalc]
  exact polarChain_nat ζ z n

private lemma convex_comb_pos {a b s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - s) * a + s * b := by
  by_cases hs : s = 0
  · rw [hs]; linarith
  · have h1 : 0 ≤ (1 - s) * a := mul_nonneg (sub_nonneg.mpr hs1) ha.le
    have h2 : 0 < s * b := mul_pos (lt_of_le_of_ne hs0 (Ne.symm hs)) hb
    linarith

private lemma convex_comb_lt {a b c s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : a < c) (hb : b < c) :
    (1 - s) * a + s * b < c := by
  by_cases hs : s = 0
  · rw [hs]; linarith
  · have h1 : (1 - s) * a ≤ (1 - s) * c := mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hs1)
    have h2 : s * b < s * c := mul_lt_mul_of_pos_left hb (lt_of_le_of_ne hs0 (Ne.symm hs))
    linarith

private lemma norm_polarArc_sub_of_lt_one {ζ : ℂ} {z : ℕ → ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let u : ℝ := 1 / (1 - t) - 1
    let n : ℕ := ⌊u⌋₊
    let s : ℝ := u - (n : ℝ)
    0 ≤ s ∧ s ≤ 1 ∧ ‖polarArc ζ z t - ζ‖ = (1 - s) * ‖z n - ζ‖ + s * ‖z (n + 1) - ζ‖ := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hu_nonneg : 0 ≤ 1 / (1 - t) - 1 := by
    have hge : 1 ≤ 1 / (1 - t) := (one_le_div h1t).mpr (by linarith)
    linarith
  dsimp only
  set u : ℝ := 1 / (1 - t) - 1
  set n : ℕ := ⌊u⌋₊
  set s : ℝ := u - (n : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hu_nonneg)
  have hs1 : s ≤ 1 := by linarith [Nat.lt_floor_add_one u]
  have hγu : polarArc ζ z t = ζ + polarSeg (z n - ζ) (z (n + 1) - ζ) s := by
    have hu_eq : polarChain ζ z u = ζ + polarSeg (z n - ζ) (z (n + 1) - ζ) s :=
      polarChain_eqOn_Icc ζ z n ⟨Nat.floor_le hu_nonneg,
        by simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one u).le⟩
    simpa [polarArc, ht1, u] using hu_eq
  exact ⟨hs0, hs1, by rw [hγu, add_sub_cancel_left, norm_polarSeg hs0 hs1]⟩

private lemma polarArc_mem_puncturedBall {ζ : ℂ} {z : ℕ → ℂ} {r : ℝ}
    (hz : ∀ n : ℕ, z n ∈ Metric.ball ζ r \ {ζ}) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    polarArc ζ z t ∈ Metric.ball ζ r \ {ζ} := by
  obtain ⟨hs0, hs1, hnorm⟩ := norm_polarArc_sub_of_lt_one (ζ := ζ) (z := z) ht.1 ht.2
  set n : ℕ := ⌊1 / (1 - t) - 1⌋₊
  have hpos : 0 < ‖polarArc ζ z t - ζ‖ := by
    rw [hnorm]
    exact convex_comb_pos hs0 hs1
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hz n).2))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hz (n + 1)).2))
  have hlt_r : ‖polarArc ζ z t - ζ‖ < r := by
    rw [hnorm]
    exact convex_comb_lt hs0 hs1 (mem_ball_iff_norm.mp (hz n).1)
      (mem_ball_iff_norm.mp (hz (n + 1)).1)
  exact ⟨mem_ball_iff_norm.mpr hlt_r, sub_ne_zero.mp (norm_pos_iff.mp hpos)⟩

private lemma continuous_polarArc {ζ : ℂ} {z : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hz_bound : ∀ n : ℕ, 1 ≤ n → ‖z n - ζ‖ < r / (n + 1 : ℝ)) :
    Continuous (polarArc ζ z) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 1 with hlt | rfl | hgt
  · have hsub : ContinuousAt (fun t : ℝ ↦ 1 / (1 - t) - 1) t₀ :=
      ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hlt.ne')).sub continuousAt_const)
    refine ((continuous_polarChain ζ z).continuousAt.comp hsub).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    have ht' : t < 1 := ht
    simp [polarArc, ht']
  · have h1 : polarArc ζ z 1 = ζ := by simp [polarArc]
    rw [ContinuousAt, h1, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
    let M : ℕ := max N 1
    have hM_ge1 : 1 ≤ M := le_max_right N 1
    have hM_pos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    have hrM : r / (M + 1 : ℝ) < ε := by
      have hN_le : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 1
      have hltM : r / ε < (M + 1 : ℝ) := by linarith
      exact (div_lt_iff₀ hM_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hltM])
    refine ⟨1 / (M + 1 : ℝ), by positivity, fun t ht ↦ ?_⟩
    by_cases ht1 : t < 1
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have h1t_lt : 1 - t < 1 / (M + 1 : ℝ) := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1)] at ht
        linarith
      have hM_le_one_div : (1 : ℝ) / (M + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hM_pos.le
      have ht0 : 0 ≤ t := by linarith
      obtain ⟨hs0, hs1, hnorm⟩ := norm_polarArc_sub_of_lt_one (ζ := ζ) (z := z) ht0 ht1
      have hinv_gt : (M + 1 : ℝ) < 1 / (1 - t) := by
        rw [lt_div_iff₀ h1t_pos]
        linarith [(lt_div_iff₀ hM_pos).mp h1t_lt]
      set n : ℕ := ⌊1 / (1 - t) - 1⌋₊
      have hn_ge : M ≤ n := Nat.le_floor (by linarith)
      have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hzn_lt : ‖z n - ζ‖ < ε :=
        (hz_bound n (hM_ge1.trans hn_ge)).trans_le
          ((div_le_div_of_nonneg_left hr.le hM_pos (by linarith)).trans hrM.le)
      have hzn1_lt : ‖z (n + 1) - ζ‖ < ε :=
        (hz_bound (n + 1) (by omega)).trans_le
          ((div_le_div_of_nonneg_left hr.le hM_pos (by push_cast; linarith)).trans hrM.le)
      rw [dist_eq_norm, hnorm]
      exact convex_comb_lt hs0 hs1 hzn_lt hzn1_lt
    · simp [polarArc, ht1, hε]
  · refine (continuousAt_const (y := ζ)).congr ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    have hnot : ¬ t < 1 := not_lt.mpr (Set.mem_Ioi.mp ht).le
    simp [polarArc, hnot]

/-- **Essential-singularity oscillating arc theorem**: if `f : ℂ → ℂ` is complex differentiable on
a punctured disc `Metric.ball ζ r \ {ζ}` (`0 < r`) and is not meromorphic at `ζ`, then from any
basepoint `z₀ ∈ Metric.ball ζ r \ {ζ}` there exists a continuous arc `γ : ℝ → ℂ` with `γ 0 = z₀`,
`γ 1 = ζ`, `γ t ∈ Metric.ball ζ r \ {ζ}` for all `t ∈ [0, 1)`, such that `f (γ t)` has no limit in
`OnePoint ℂ` as `t → 1⁻` (i.e., along `atTop` on `Set.Ico (0 : ℝ) 1`). -/
theorem exists_arc_not_hasLimit_onePoint_of_not_meromorphicAt {f : ℂ → ℂ} {ζ z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (Metric.ball ζ r \ {ζ}))
    (hnotmer : ¬ MeromorphicAt f ζ) (hz₀ : z₀ ∈ Metric.ball ζ r \ {ζ}) :
    ∃ γ : ℝ → ℂ,
      Continuous γ ∧
      γ 0 = z₀ ∧
      γ 1 = ζ ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∈ Metric.ball ζ r \ {ζ}) ∧
      ¬ ∃ L : OnePoint ℂ,
        Tendsto (fun t : Set.Ico (0 : ℝ) 1 ↦ (f (γ t) : OnePoint ℂ)) atTop (𝓝 L) := by
  have hdense : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Dense (f '' (Metric.ball ζ ρ \ {ζ})) := by
    intro ρ hρ hρr
    have hfρ : DifferentiableOn ℂ f (Metric.ball ζ ρ \ {ζ}) :=
      hf.mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball hρr))
    exact (dense_image_puncturedBall_or_meromorphicAt hρ hfρ).resolve_right
      fun h ↦ hnotmer h.2
  let target : ℕ → ℂ := fun n ↦ if Even n then 0 else 2
  have hex : ∀ n : ℕ, ∃ w ∈ Metric.ball ζ (r / (n + 2 : ℝ)) \ {ζ},
      ‖f w - target (n + 1)‖ < 1 / 2 := by
    intro n
    have hρ_pos : 0 < r / (n + 2 : ℝ) := div_pos hr (by positivity)
    have hρ_le : r / (n + 2 : ℝ) ≤ r := div_le_self hr.le (by linarith)
    obtain ⟨y, hy_ball, w, hw, rfl⟩ :=
      Metric.dense_iff.mp (hdense _ hρ_pos hρ_le) (target (n + 1)) (1 / 2) (by norm_num)
    exact ⟨w, hw, mem_ball_iff_norm.mp hy_ball⟩
  choose seq hseq_mem hseq_val using hex
  let z : ℕ → ℂ := fun n ↦ match n with
    | 0 => z₀
    | n + 1 => seq n
  have hz_mem : ∀ n : ℕ, z n ∈ Metric.ball ζ r \ {ζ} := by
    intro n
    cases n with
    | zero => exact hz₀
    | succ n =>
      exact ⟨Metric.ball_subset_ball (div_le_self hr.le (by linarith)) (hseq_mem n).1,
        (hseq_mem n).2⟩
  have hz_bound : ∀ n : ℕ, 1 ≤ n → ‖z n - ζ‖ < r / (n + 1 : ℝ) := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact mem_ball_iff_norm.mp (hseq_mem n).1
  refine ⟨polarArc ζ z, continuous_polarArc hr hz_bound, ?_, ?_,
    fun t ht ↦ polarArc_mem_puncturedBall hz_mem ht, ?_⟩
  · simpa using polarArc_step ζ z 0
  · simp [polarArc]
  · rw [OnePoint.exists_tendsto_coe_iff]
    have ht_mem : ∀ n : ℕ, 1 - 1 / (n + 1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      intro n
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hle : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
      exact ⟨by linarith, by linarith [div_pos one_pos hpos]⟩
    let τ : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦ ⟨1 - 1 / (n + 1 : ℝ), ht_mem n⟩
    have hγτ : ∀ n : ℕ, polarArc ζ z (τ n) = z n := fun n ↦ polarArc_step ζ z n
    have hτ_top : Tendsto τ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro a
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr a.2.2)
      refine ⟨N, fun n hn ↦ ?_⟩
      change (a : ℝ) ≤ 1 - 1 / (n + 1 : ℝ)
      have hle : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    have hev_val : ∀ N : ℕ, ‖f (z (2 * (N + 1)))‖ < 1 / 2 := fun N ↦ by
      have hm : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
      have hev : Even ((2 * N + 1) + 1) := ⟨N + 1, by omega⟩
      simpa [z, hm, target, hev] using hseq_val (2 * N + 1)
    have hodd_val : ∀ N : ℕ, ‖f (z (2 * (N + 1) + 1)) - 2‖ < 1 / 2 := fun N ↦ by
      have hm : 2 * (N + 1) + 1 = (2 * N + 2) + 1 := by omega
      have hnot : ¬ Even ((2 * N + 2) + 1) := fun ⟨m, hm'⟩ ↦ by omega
      simpa [z, hm, target, hnot] using hseq_val (2 * N + 2)
    rintro (⟨c, hc⟩ | htop)
    · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hc.comp hτ_top) (1 / 2) (by norm_num)
      have h1 : ‖f (z (2 * (N + 1))) - c‖ < 1 / 2 := by
        have h := hN (2 * (N + 1)) (by omega)
        rwa [Function.comp_apply, hγτ, dist_eq_norm] at h
      have h2 : ‖f (z (2 * (N + 1) + 1)) - c‖ < 1 / 2 := by
        have h := hN (2 * (N + 1) + 1) (by omega)
        rwa [Function.comp_apply, hγτ, dist_eq_norm] at h
      have h3 : ‖f (z (2 * (N + 1) + 1)) - f (z (2 * (N + 1)))‖ < 1 := by
        have hle := norm_sub_le (f (z (2 * (N + 1) + 1)) - c) (f (z (2 * (N + 1))) - c)
        rw [sub_sub_sub_cancel_right] at hle
        linarith
      have h4 : ‖(2 : ℂ)‖ ≤
          ‖f (z (2 * (N + 1) + 1)) - 2‖ + ‖f (z (2 * (N + 1) + 1)) - f (z (2 * (N + 1)))‖ +
          ‖f (z (2 * (N + 1)))‖ := by
        have hle1 := norm_sub_le (f (z (2 * (N + 1) + 1))) (f (z (2 * (N + 1) + 1)) - 2)
        have hle2 := norm_add_le (f (z (2 * (N + 1) + 1)) - f (z (2 * (N + 1))))
          (f (z (2 * (N + 1))))
        rw [sub_sub_cancel] at hle1
        rw [sub_add_cancel] at hle2
        linarith
      norm_num at h4
      linarith [hev_val N, hodd_val N]
    · obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (htop.comp hτ_top) 1
      have hge : (1 : ℝ) ≤ ‖f (z (2 * (N + 1)))‖ := by
        have h := hN (2 * (N + 1)) (by omega)
        rwa [Function.comp_apply, hγτ] at h
      linarith [hev_val N]

end EssentialSingularityArc

end Complex
