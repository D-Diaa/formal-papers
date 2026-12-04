module

public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Separation.Basic

import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Set-Valued Intersections, Lechicki–Spakowski Theorem, and Parametric Constraint Mappings

This module develops intersection permanence for upper and lower hemicontinuity together with
feasibility stability for parametric inequality constraint mappings:

- **Upper hemicontinuity of intersections**:
  - `PaperLib.SetValued.upperHemicontinuousWithinAt_inter_of_isClosed` and
    `PaperLib.SetValued.upperHemicontinuousWithinAt_biInter_of_isClosed`: in a normal space,
    finite intersections of upper hemicontinuous correspondences with closed values at `x₀` remain
    upper hemicontinuous at `x₀` within `A`.
  - `PaperLib.SetValued.upperHemicontinuousWithinAt_inter_of_isCompact_of_isClosed_graphOn` and
    `PaperLib.SetValued.upperHemicontinuousWithinAt_inter_of_isClosed_graphOn_of_isCompact`: if
    `U₁` is upper hemicontinuous at `x₀` within `A` with compact value `U₁ x₀` and `graphOn A U₂`
    is closed in `X × Y`, then `x ↦ U₁ x ∩ U₂ x` is upper hemicontinuous at `x₀` within `A`.
- **Lechicki–Spakowski intersection theorem for lower hemicontinuity (1985, Theorem B)**:
  - Pointwise and uniform local convexity predicates `PaperLib.SetValued.IsLocallyConvex` and
    `PaperLib.SetValued.IsLocallyConvexWithinAt`, together with the clopenness accessibility lemma
    `PaperLib.SetValued.IsLocallyConvex.subset_closure_interior_of_isConnected`.
  - Multilinear barycentric cube interpolation and Brouwer-degree perturbation covering, yielding
    `PaperLib.SetValued.lowerHemicontinuousWithinAt_biInter_of_locallyConvex` and
    `PaperLib.SetValued.lowerHemicontinuousWithinAt_biInter_of_convex`: in a finite-dimensional
    real normed space `E`, finite intersections of lower hemicontinuous correspondences with convex
    (or locally convex with connected intersection) values near `x₀` within `A` whose intersection
    at `x₀` has nonempty interior are lower hemicontinuous at `x₀` within `A`.
- **Parametric inequality constraint mappings (Still Lemmas 5.2 and 5.7)**:
  - `PaperLib.SetValued.ineqConstraintSet` and `PaperLib.SetValued.scalarIneqSet`, with
    membership, closedness, and convexity APIs.
  - **Upper hemicontinuity and local boundedness (Still Lemma 5.7)**:
    `PaperLib.SetValued.isLocallyBoundedWithinAt_ineqConstraintSet`,
    `PaperLib.SetValued.upperHemicontinuousWithinAt_ineqConstraintSet`, and
    `PaperLib.SetValued.upperHemicontinuousWithinAt_scalarIneqSet`.
  - **Lower hemicontinuity and interior feasibility under strict feasibility (Still Lemma 5.2)**:
    `PaperLib.SetValued.nonempty_interior_ineqConstraintSet`,
    `PaperLib.SetValued.lowerHemicontinuousWithinAt_ineqConstraintSet`,
    `PaperLib.SetValued.lowerHemicontinuousWithinAt_scalarIneqSet`, and
    `PaperLib.SetValued.eventually_nonempty_and_isCompact_ineqConstraintSet`.
- **Sharpness counterexamples**:
  - `PaperLib.SetValued.exists_nonconvex_escapingRay_not_upperHemicontinuousAt`
    (`g(x, u) = (u^2 - 1)(1 - xu)` with escaping ray `[x⁻¹, ∞)` showing convexity cannot be
    omitted in Still Lemma 5.7).
  - `PaperLib.SetValued.exists_convex_compact_nonemptyInterior_not_lowerHemicontinuousAt`
    (explicit continuous `g : ℝ × ℝ → ℝ` with compact convex nonempty-interior sublevel sets
    `[0, 2]` at `0` and `[1, 2]` for `x ≠ 0` failing `LowerHemicontinuousAt` at `0` when strict
    feasibility fails).
  - `PaperLib.SetValued.exists_locallyConvex_disconnected_inter_not_lowerHemicontinuousAt` (showing
    connectedness/accessibility of the intersection at `x₀` is essential in the locally convex
    case).

## Main definitions

- `PaperLib.SetValued.IsLocallyConvex`, `PaperLib.SetValued.IsLocallyConvexWithinAt`.
- `PaperLib.SetValued.ineqConstraintSet`, `PaperLib.SetValued.scalarIneqSet`.

## Main results

- `PaperLib.SetValued.upperHemicontinuousWithinAt_inter_of_isClosed`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_biInter_of_isClosed`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_inter_of_isCompact_of_isClosed_graphOn`.
- `PaperLib.SetValued.isLocallyConvex_of_convex`,
  `PaperLib.SetValued.lowerHemicontinuousWithinAt_biInter_of_convex`,
  `PaperLib.SetValued.lowerHemicontinuousWithinAt_biInter_of_locallyConvex`.
- `PaperLib.SetValued.isLocallyBoundedWithinAt_ineqConstraintSet`,
  `PaperLib.SetValued.upperHemicontinuousWithinAt_ineqConstraintSet`,
  `PaperLib.SetValued.nonempty_interior_ineqConstraintSet`,
  `PaperLib.SetValued.lowerHemicontinuousWithinAt_ineqConstraintSet`.
- `PaperLib.SetValued.exists_nonconvex_escapingRay_not_upperHemicontinuousAt`,
  `PaperLib.SetValued.exists_convex_compact_nonemptyInterior_not_lowerHemicontinuousAt`,
  `PaperLib.SetValued.exists_locallyConvex_disconnected_inter_not_lowerHemicontinuousAt`.

## References

- A. Lechicki and A. Spakowski, *A Note on Intersection of Lower Semicontinuous Multifunctions*,
  Proc. Amer. Math. Soc. **95** (1985), 119–122, doi:10.1090/s0002-9939-1985-0796459-2.
- J.-P. Aubin and H. Frankowska, *Set-Valued Analysis*, Birkhäuser, Boston, 2009,
  doi:10.1007/978-0-8176-4848-0.
- A. Auslender and M. Teboulle, *Asymptotic Cones and Functions in Optimization and Variational
  Inequalities*, Springer-Verlag, New York, 2003, doi:10.1007/b97594.
-/

public section

open Filter Set Topology

namespace PaperLib.SetValued

/-! ### Intersection preservation of upper hemicontinuity -/

section UpperHemicontinuousIntersections

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a normal space, the pointwise intersection of two correspondences that are upper
hemicontinuous at `x₀` within `A` and have closed values at `x₀` is upper hemicontinuous at `x₀`
within `A`. -/
theorem upperHemicontinuousWithinAt_inter_of_isClosed [NormalSpace Y]
    {U₁ U₂ : X → Set Y} {A : Set X} {x₀ : X}
    (h₁ : UpperHemicontinuousWithinAt U₁ A x₀)
    (h₂ : UpperHemicontinuousWithinAt U₂ A x₀)
    (hc₁ : IsClosed (U₁ x₀))
    (hc₂ : IsClosed (U₂ x₀)) :
    UpperHemicontinuousWithinAt (fun x ↦ U₁ x ∩ U₂ x) A x₀ := by
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro V hV hUV
  let C₁ : Set Y := U₁ x₀ \ V
  let C₂ : Set Y := U₂ x₀ \ V
  have hC₁ : IsClosed C₁ := hc₁.sdiff hV
  have hC₂ : IsClosed C₂ := hc₂.sdiff hV
  have hdisj : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hy₁.2 (hUV ⟨hy₁.1, hy₂.1⟩)
  obtain ⟨W₁, W₂, hW₁, hW₂, hCW₁, hCW₂, hdisjW⟩ := normal_separation hC₁ hC₂ hdisj
  have hU₁_sub : U₁ x₀ ⊆ V ∪ W₁ := fun y hy ↦ by
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · exact Or.inr (hCW₁ ⟨hy, hyV⟩)
  have hU₂_sub : U₂ x₀ ⊆ V ∪ W₂ := fun y hy ↦ by
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · exact Or.inr (hCW₂ ⟨hy, hyV⟩)
  have hev₁ := h₁.forall_isOpen (V ∪ W₁) (hV.union hW₁) hU₁_sub
  have hev₂ := h₂.forall_isOpen (V ∪ W₂) (hV.union hW₂) hU₂_sub
  filter_upwards [hev₁, hev₂] with x hx₁ hx₂ y ⟨hy₁, hy₂⟩
  rcases hx₁ hy₁ with hyV | hyW₁
  · exact hyV
  · rcases hx₂ hy₂ with hyV | hyW₂
    · exact hyV
    · exact False.elim (Set.disjoint_left.mp hdisjW hyW₁ hyW₂)

/-- In a normal space, any finite intersection of correspondences that are upper hemicontinuous at
`x₀` within `A` and have closed values at `x₀` is upper hemicontinuous at `x₀` within `A`. -/
theorem upperHemicontinuousWithinAt_biInter_of_isClosed [NormalSpace Y]
    {ι : Type*} (s : Finset ι) (U : ι → X → Set Y) {A : Set X} {x₀ : X}
    (hU : ∀ i ∈ s, UpperHemicontinuousWithinAt (U i) A x₀)
    (hc : ∀ i ∈ s, IsClosed (U i x₀)) :
    UpperHemicontinuousWithinAt (fun x ↦ ⋂ i ∈ s, U i x) A x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (UpperHemicontinuousWithinAt.const (z := (Set.univ : Set Y)) (s := A) (x := x₀))
  | insert a t ha ih =>
    have heq : (fun x ↦ ⋂ i ∈ insert a t, U i x) = fun x ↦ U a x ∩ ⋂ i ∈ t, U i x := by
      ext x
      simp
    rw [heq]
    exact upperHemicontinuousWithinAt_inter_of_isClosed
      (hU a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a t))
      (isClosed_biInter fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

/-- If `U₁` is upper hemicontinuous at `x₀` within `A` with compact value `U₁ x₀` and
`graphOn A U₂` is closed in `X × Y`, then `x ↦ U₁ x ∩ U₂ x` is upper hemicontinuous at `x₀`
within `A`. -/
theorem upperHemicontinuousWithinAt_inter_of_isCompact_of_isClosed_graphOn
    {U₁ U₂ : X → Set Y} {A : Set X} {x₀ : X}
    (h₁ : UpperHemicontinuousWithinAt U₁ A x₀)
    (hK : IsCompact (U₁ x₀))
    (hG : IsClosed (graphOn A U₂)) :
    UpperHemicontinuousWithinAt (fun x ↦ U₁ x ∩ U₂ x) A x₀ := by
  classical
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro V hV hUV
  let C : Set Y := U₁ x₀ \ V
  have hC_comp : IsCompact C := hK.inter_right hV.isClosed_compl
  have hloc : ∀ y : C, ∃ (W_y : Set X) (O_y : Set Y),
      IsOpen W_y ∧ IsOpen O_y ∧ x₀ ∈ W_y ∧ y.1 ∈ O_y ∧
      (W_y ×ˢ O_y) ∩ graphOn A U₂ = ∅ := by
    intro y
    have hnot : (x₀, y.1) ∈ (graphOn A U₂)ᶜ := by
      intro hg
      exact y.2.2 (hUV ⟨y.2.1, (mem_graphOn_iff.mp hg).2⟩)
    obtain ⟨W_y, O_y, hW_y, hO_y, hx₀W, hyO, hsub⟩ :=
      isOpen_prod_iff.mp hG.isOpen_compl x₀ y.1 hnot
    refine ⟨W_y, O_y, hW_y, hO_y, hx₀W, hyO, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨x, z⟩ ⟨hWO, hgr⟩
    exact hsub hWO hgr
  choose W_y O_y hW_open hO_open hx₀W hyO hdisj using hloc
  obtain ⟨s, hs_cov⟩ := hC_comp.elim_finite_subcover O_y hO_open
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyO ⟨y, hy⟩⟩)
  let O : Set Y := ⋃ y ∈ s, O_y y
  have hO_open : IsOpen O := isOpen_biUnion fun y _ ↦ hO_open y
  have hU₁_sub : U₁ x₀ ⊆ V ∪ O := fun y hy ↦ by
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · exact Or.inr (hs_cov ⟨hy, hyV⟩)
  let W : Set X := ⋂ y ∈ s, W_y y
  have hW_open : IsOpen W := isOpen_biInter_finset fun y _ ↦ hW_open y
  have hx₀W : x₀ ∈ W := mem_iInter₂.mpr fun y _ ↦ hx₀W y
  have hW_mem : W ∩ A ∈ 𝓝[A] x₀ :=
    Filter.inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hx₀W)) self_mem_nhdsWithin
  filter_upwards [h₁.forall_isOpen (V ∪ O) (hV.union hO_open) hU₁_sub, hW_mem]
    with x hxU₁ ⟨hxW, hxA⟩ z ⟨hz₁, hz₂⟩
  rcases hxU₁ hz₁ with hzV | hzO
  · exact hzV
  · exfalso
    obtain ⟨y, hys, hzOy⟩ := mem_iUnion₂.mp hzO
    have hmem : (x, z) ∈ (W_y y ×ˢ O_y y) ∩ graphOn A U₂ :=
      ⟨⟨mem_iInter₂.mp hxW y hys, hzOy⟩, mem_graphOn_iff.mpr ⟨hxA, hz₂⟩⟩
    rw [hdisj y] at hmem
    exact hmem

/-- Symmetric form: if `graphOn A U₁` is closed in `X × Y` and `U₂` is upper hemicontinuous at
`x₀` within `A` with compact value `U₂ x₀`, then `x ↦ U₁ x ∩ U₂ x` is upper hemicontinuous at
`x₀` within `A`. -/
theorem upperHemicontinuousWithinAt_inter_of_isClosed_graphOn_of_isCompact
    {U₁ U₂ : X → Set Y} {A : Set X} {x₀ : X}
    (hG : IsClosed (graphOn A U₁))
    (h₂ : UpperHemicontinuousWithinAt U₂ A x₀)
    (hK : IsCompact (U₂ x₀)) :
    UpperHemicontinuousWithinAt (fun x ↦ U₁ x ∩ U₂ x) A x₀ := by
  have heq : (fun x ↦ U₁ x ∩ U₂ x) = fun x ↦ U₂ x ∩ U₁ x := by
    ext x y; exact and_comm
  rw [heq]
  exact upperHemicontinuousWithinAt_inter_of_isCompact_of_isClosed_graphOn h₂ hK hG

end UpperHemicontinuousIntersections

/-! ### Local convexity and Lechicki–Spakowski intersection theorem -/

section LechickiSpakowski

section LocalConvexity

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `S : Set E` is locally convex if every point `y ∈ S` admits an open ball
`Metric.ball y r` (`r > 0`) whose intersection with `S` is convex. -/
def IsLocallyConvex (S : Set E) : Prop :=
  ∀ y ∈ S, ∃ r > 0, Convex ℝ (S ∩ Metric.ball y r)

/-- Definitional equality for `PaperLib.SetValued.IsLocallyConvex`. -/
theorem isLocallyConvex_def (S : Set E) :
    IsLocallyConvex S = ∀ y ∈ S, ∃ r > 0, Convex ℝ (S ∩ Metric.ball y r) := by rfl

/-- Neighborhood-basis characterization of `PaperLib.SetValued.IsLocallyConvex`. -/
theorem isLocallyConvex_iff_nhds {S : Set E} :
    IsLocallyConvex S ↔ ∀ y ∈ S, ∃ V ∈ 𝓝 y, Convex ℝ (S ∩ V) := by
  constructor
  · intro h y hy
    obtain ⟨r, hr, hconv⟩ := h y hy
    exact ⟨Metric.ball y r, Metric.ball_mem_nhds y hr, hconv⟩
  · intro h y hy
    obtain ⟨V, hV, hconv⟩ := h y hy
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r, hr, ?_⟩
    have heq : S ∩ Metric.ball y r = (S ∩ V) ∩ Metric.ball y r := by
      ext z
      simp only [mem_inter_iff]
      exact ⟨fun ⟨hzS, hzb⟩ ↦ ⟨⟨hzS, hball hzb⟩, hzb⟩, fun ⟨⟨hzS, _⟩, hzb⟩ ↦ ⟨hzS, hzb⟩⟩
    rw [heq]
    exact hconv.inter (convex_ball y r)

/-- Every convex set is locally convex. -/
theorem isLocallyConvex_of_convex {S : Set E} (hS : Convex ℝ S) : IsLocallyConvex S :=
  fun y _ ↦ ⟨1, zero_lt_one, hS.inter (convex_ball y 1)⟩

/-- Binary intersections preserve local convexity. -/
theorem IsLocallyConvex.inter {S₁ S₂ : Set E}
    (h₁ : IsLocallyConvex S₁) (h₂ : IsLocallyConvex S₂) :
    IsLocallyConvex (S₁ ∩ S₂) := by
  intro y ⟨hy₁, hy₂⟩
  obtain ⟨r₁, hr₁, hc₁⟩ := h₁ y hy₁
  obtain ⟨r₂, hr₂, hc₂⟩ := h₂ y hy₂
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  have heq : (S₁ ∩ S₂) ∩ Metric.ball y (min r₁ r₂) =
      ((S₁ ∩ Metric.ball y r₁) ∩ (S₂ ∩ Metric.ball y r₂)) ∩ Metric.ball y (min r₁ r₂) := by
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, lt_min_iff]
    tauto
  rw [heq]
  exact (hc₁.inter hc₂).inter (convex_ball y (min r₁ r₂))

/-- Finite intersections preserve local convexity. -/
theorem isLocallyConvex_biInter {ι : Type*} (s : Finset ι) (S : ι → Set E)
    (hS : ∀ i ∈ s, IsLocallyConvex (S i)) :
    IsLocallyConvex (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isLocallyConvex_of_convex (convex_univ : Convex ℝ (Set.univ : Set E))
  | insert a t ha ih =>
    have heq : (⋂ i ∈ insert a t, S i) = S a ∩ ⋂ i ∈ t, S i := by
      ext x; simp
    rw [heq]
    exact (hS a (Finset.mem_insert_self a t)).inter
      (ih (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)))

/-- Any connected locally convex set `S` with nonempty interior satisfies
`S ⊆ closure (interior S)`. -/
theorem IsLocallyConvex.subset_closure_interior_of_isConnected {S : Set E}
    (hS_lc : IsLocallyConvex S) (hS_conn : IsConnected S) (hS_int : (interior S).Nonempty) :
    S ⊆ closure (interior S) := by
  have hloc : ∀ y : {y // y ∈ S ∩ closure (interior S)},
      ∃ r > 0, S ∩ Metric.ball y.1 r ⊆ closure (interior S) := by
    intro y
    obtain ⟨r, hr, hconv⟩ := hS_lc y.1 y.2.1
    obtain ⟨z, hz_int, hdz⟩ := Metric.mem_closure_iff.mp y.2.2 r hr
    have hz_ball : z ∈ Metric.ball y.1 r := by
      simpa [Metric.mem_ball, dist_comm] using hdz
    have hz_int_ball : z ∈ interior (S ∩ Metric.ball y.1 r) := by
      rw [interior_inter, Metric.isOpen_ball.interior_eq]
      exact ⟨hz_int, hz_ball⟩
    refine ⟨r, hr, fun w hw ↦ ?_⟩
    have hw_cl : w ∈ closure (interior (S ∩ Metric.ball y.1 r)) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨z, hz_int_ball⟩]
      exact subset_closure hw
    exact closure_mono (interior_mono inter_subset_left) hw_cl
  choose r hr hsub using hloc
  let U : Set E := ⋃ y : {y // y ∈ S ∩ closure (interior S)}, Metric.ball y.1 (r y)
  let V : Set E := (closure (interior S))ᶜ
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_compl_iff.mpr isClosed_closure
  have hcov : S ⊆ U ∪ V := fun y hy ↦ by
    by_cases hycl : y ∈ closure (interior S)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨y, hy, hycl⟩, Metric.mem_ball_self (hr ⟨y, hy, hycl⟩)⟩)
    · exact Or.inr hycl
  have hSU : (S ∩ U).Nonempty := by
    obtain ⟨z, hz⟩ := hS_int
    have hzS : z ∈ S := interior_subset hz
    have hzcl : z ∈ closure (interior S) := subset_closure hz
    exact ⟨z, hzS, mem_iUnion.mpr ⟨⟨z, hzS, hzcl⟩, Metric.mem_ball_self (hr ⟨z, hzS, hzcl⟩)⟩⟩
  have hdisj : Disjoint (S ∩ U) V := by
    rw [Set.disjoint_left]
    rintro w ⟨hwS, hwU⟩ hwV
    obtain ⟨y, hyB⟩ := mem_iUnion.mp hwU
    exact hwV (hsub y ⟨hwS, hyB⟩)
  intro y hy
  by_contra hyV
  have hSV : (S ∩ V).Nonempty := ⟨y, hy, hyV⟩
  obtain ⟨w, hwS, hwU, hwV⟩ := hS_conn.isPreconnected U V hU_open hV_open hcov hSU hSV
  exact Set.disjoint_left.mp hdisj ⟨hwS, hwU⟩ hwV

/-- A set-valued mapping `U : X → Set E` is uniformly locally convex at `x₀` within `A` if every
`y ∈ U x₀` admits a radius `r > 0` such that `U x ∩ Metric.ball y r` is convex for `x` near
`x₀` within `A`. -/
def IsLocallyConvexWithinAt [TopologicalSpace X]
    (U : X → Set E) (A : Set X) (x₀ : X) : Prop :=
  ∀ y ∈ U x₀, ∃ r > 0, ∀ᶠ x in 𝓝[A] x₀, Convex ℝ (U x ∩ Metric.ball y r)

/-- Definitional equality for `PaperLib.SetValued.IsLocallyConvexWithinAt`. -/
theorem isLocallyConvexWithinAt_def [TopologicalSpace X]
    (U : X → Set E) (A : Set X) (x₀ : X) :
    IsLocallyConvexWithinAt U A x₀ =
      ∀ y ∈ U x₀, ∃ r > 0, ∀ᶠ x in 𝓝[A] x₀, Convex ℝ (U x ∩ Metric.ball y r) := by rfl

/-- Any correspondence with convex values near `x₀` within `A` is uniformly locally convex at `x₀`
within `A`. -/
theorem isLocallyConvexWithinAt_of_eventually_convex [TopologicalSpace X]
    {U : X → Set E} {A : Set X} {x₀ : X}
    (hconv : ∀ᶠ x in 𝓝[A] x₀, Convex ℝ (U x)) :
    IsLocallyConvexWithinAt U A x₀ := by
  intro y _
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hconv] with x hx
  exact hx.inter (convex_ball y 1)

/-- If `x₀ ∈ A` and `U` is uniformly locally convex at `x₀` within `A`, then `U x₀` is locally
convex. -/
theorem IsLocallyConvexWithinAt.isLocallyConvex [TopologicalSpace X]
    {U : X → Set E} {A : Set X} {x₀ : X} (hx₀ : x₀ ∈ A)
    (hlc : IsLocallyConvexWithinAt U A x₀) :
    IsLocallyConvex (U x₀) := by
  intro y hy
  obtain ⟨r, hr, hev⟩ := hlc y hy
  exact ⟨r, hr, hev.self_of_nhdsWithin hx₀⟩

end LocalConvexity

section BarycentricCube

private def baryWeight {d : ℕ} (ε : Fin d → Fin 2) (t : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, if ε k = 0 then 1 - t k else t k

private def cubeVertex {d : ℕ} (η : ℝ) (ε : Fin d → Fin 2) : Fin d → ℝ :=
  fun k ↦ if ε k = 0 then -η else η

private noncomputable def cubeCoord {d : ℕ} (η : ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (u k + η) / (2 * η)

private lemma baryWeight_nonneg {d : ℕ} (ε : Fin d → Fin 2) {t : Fin d → ℝ}
    (ht : ∀ k, 0 ≤ t k ∧ t k ≤ 1) :
    0 ≤ baryWeight ε t := by
  refine Finset.prod_nonneg fun k _ ↦ ?_
  split_ifs <;> linarith [ht k]

private lemma sum_baryWeight {d : ℕ} (t : Fin d → ℝ) :
    ∑ ε : Fin d → Fin 2, baryWeight ε t = 1 := by
  have h := Fintype.prod_sum
    (fun (k : Fin d) (b : Fin 2) ↦ if b = 0 then (1 - t k : ℝ) else t k)
  have h1 : ∀ k : Fin d, (∑ b : Fin 2, if b = 0 then (1 - t k : ℝ) else t k) = 1 := by
    intro k
    rw [Fin.sum_univ_two]
    simp
  simp_rw [h1, Finset.prod_const_one] at h
  exact h.symm

private lemma sum_baryWeight_smul_cubeVertex {d : ℕ} {η : ℝ} (hη : η ≠ 0) (u : Fin d → ℝ) :
    ∑ ε : Fin d → Fin 2, baryWeight ε (cubeCoord η u) • cubeVertex η ε = u := by
  ext k₀
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  let g : Fin d → Fin 2 → ℝ := fun k b ↦
    if k = k₀ then
      (if b = 0 then 1 - cubeCoord η u k else cubeCoord η u k) * (if b = 0 then -η else η)
    else
      if b = 0 then 1 - cubeCoord η u k else cubeCoord η u k
  have hterm : ∀ ε : Fin d → Fin 2,
      baryWeight ε (cubeCoord η u) * cubeVertex η ε k₀ = ∏ k : Fin d, g k (ε k) := by
    intro ε
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (ε k)) (Finset.mem_univ k₀)]
    have hk₀ : g k₀ (ε k₀) =
        (if ε k₀ = 0 then 1 - cubeCoord η u k₀ else cubeCoord η u k₀) * cubeVertex η ε k₀ := by
      simp [g, cubeVertex]
    have hrest : ∏ k ∈ Finset.univ.erase k₀, g k (ε k) =
        ∏ k ∈ Finset.univ.erase k₀,
          (if ε k = 0 then 1 - cubeCoord η u k else cubeCoord η u k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      simp [g, hne]
    rw [hk₀, hrest, mul_right_comm]
    congr 1
    exact (Finset.mul_prod_erase Finset.univ
      (fun k ↦ if ε k = 0 then 1 - cubeCoord η u k else cubeCoord η u k)
      (Finset.mem_univ k₀)).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ b : Fin 2, g k b) (Finset.mem_univ k₀)]
  have hsum₀ : ∑ b : Fin 2, g k₀ b = u k₀ := by
    rw [Fin.sum_univ_two]
    simp only [g, ↓reduceIte, Fin.isValue, one_ne_zero]
    dsimp [cubeCoord]
    field_simp [hη]
    ring
  have hsum_rest : ∏ k ∈ Finset.univ.erase k₀, ∑ b : Fin 2, g k b = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
    rw [Fin.sum_univ_two]
    simp [g, hne]
  rw [hsum₀, hsum_rest, mul_one]

private lemma sum_mul_lt_of_lt {ι : Type*} [Fintype ι] {w f : ι → ℝ} {η : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hf : ∀ i, f i < η) :
    ∑ i, w i * f i < η := by
  have hex : ∃ i₀ ∈ (Finset.univ : Finset ι), 0 < w i₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i ∈ (Finset.univ : Finset ι), w i = 0 :=
      fun i hi ↦ le_antisymm (hno i hi) (hw i)
    have hs : ∑ i, w i = 0 := Finset.sum_eq_zero hzero
    linarith
  obtain ⟨i₀, hi₀, hw₀⟩ := hex
  have hlt : ∑ i, w i * f i < ∑ i, w i * η := by
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hf i).le (hw i)) ?_
    exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hf i₀) hw₀⟩
  have hrhs : ∑ i, w i * η = η := by
    rw [← Finset.sum_mul, hsum, one_mul]
  linarith

private lemma exists_barycentric_cube_perturbation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → E) (ρ : ℝ),
      0 < ρ ∧ (∀ j, c j ∈ Metric.ball v₀ δ) ∧
      ∀ p : Fin m → E, (∀ j, dist (p j) (c j) < ρ) →
        ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ ∑ j, w j • p j = v₀ := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let e : (Fin d → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv
  have he_cont : ContinuousAt e 0 := e.continuous.continuousAt
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds] at he_cont
  obtain ⟨η₀, hη₀, hη₀_bound⟩ := he_cont δ hδ
  let η : ℝ := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  have hη_bound : ∀ u : Fin d → ℝ, ‖u‖ ≤ η → ‖e u‖ < δ := by
    intro u hu
    have hlt : dist u 0 < η₀ := by
      rw [dist_zero_right]
      exact lt_of_le_of_lt hu (half_lt_self hη₀)
    simpa [dist_zero_right] using hη₀_bound hlt
  have he_symm_cont : ContinuousAt e.symm 0 := e.symm.continuous.continuousAt
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds_nhds] at he_symm_cont
  obtain ⟨ρ, hρ, hρ_bound⟩ := he_symm_cont η hη
  let I := Fin d → Fin 2
  let eqv : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j ↦ v₀ + e (cubeVertex η (eqv.symm j)), ρ, hρ, ?_, ?_⟩
  · intro j
    dsimp only
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine hη_bound _ ?_
    rw [pi_norm_le_iff_of_nonneg hη.le]
    intro k
    dsimp [cubeVertex]
    split_ifs <;> simp [abs_of_pos hη]
  · intro p hp
    let q : I → (Fin d → ℝ) := fun ε ↦ e.symm (p (eqv ε) - v₀)
    have hq_bound : ∀ ε : I, ‖q ε - cubeVertex η ε‖ < η := by
      intro ε
      have hdiff : q ε - cubeVertex η ε =
          e.symm (p (eqv ε) - (v₀ + e (cubeVertex η ε))) := by
        simp [q, map_sub, map_add, sub_sub]
      rw [hdiff]
      have hdist : dist (p (eqv ε) - (v₀ + e (cubeVertex η ε))) 0 < ρ := by
        simpa [dist_eq_norm] using hp (eqv ε)
      simpa [dist_zero_right] using hρ_bound hdist
    have hbw_cont : ∀ ε : I, Continuous (fun u : Fin d → ℝ ↦ baryWeight ε (cubeCoord η u)) := by
      intro ε
      refine continuous_finsetProd (Finset.univ : Finset (Fin d)) fun k _ ↦ ?_
      by_cases hk : ε k = 0
      · simp only [hk, ↓reduceIte, cubeCoord]
        exact continuous_const.sub (((continuous_apply k).add continuous_const).div_const _)
      · simp only [hk, ↓reduceIte, cubeCoord]
        exact ((continuous_apply k).add continuous_const).div_const _
    let φ : (Fin d → ℝ) → (Fin d → ℝ) :=
      fun u ↦ u - ∑ ε : I, baryWeight ε (cubeCoord η u) • q ε
    have hφ_cont : Continuous φ :=
      continuous_id.sub
        (continuous_finsetSum (Finset.univ : Finset I) fun ε _ ↦
          (hbw_cont ε).smul continuous_const)
    have hφ_sphere : ∀ u ∈ Metric.sphere (0 : Fin d → ℝ) η, ‖φ u - 0‖ < η := by
      intro u hu
      have hu_cl : ‖u‖ ≤ η := by
        simpa [Metric.mem_sphere, dist_zero_right] using le_of_eq hu
      have hu_coord : ∀ k : Fin d, |u k| ≤ η := (pi_norm_le_iff_of_nonneg hη.le).mp hu_cl
      have ht_bounds : ∀ k : Fin d, 0 ≤ cubeCoord η u k ∧ cubeCoord η u k ≤ 1 := by
        intro k
        have hku := abs_le.mp (hu_coord k)
        dsimp [cubeCoord]
        constructor
        · exact div_nonneg (by linarith) (by positivity)
        · rw [div_le_one (by positivity)]
          linarith
      have hw_nn : ∀ ε : I, 0 ≤ baryWeight ε (cubeCoord η u) :=
        fun ε ↦ baryWeight_nonneg ε ht_bounds
      have hw_sum : ∑ ε : I, baryWeight ε (cubeCoord η u) = 1 :=
        sum_baryWeight (cubeCoord η u)
      have hφ_eq : φ u - 0 = ∑ ε : I, baryWeight ε (cubeCoord η u) • (cubeVertex η ε - q ε) := by
        rw [sub_zero]
        dsimp [φ]
        nth_rw 1 [← sum_baryWeight_smul_cubeVertex hη.ne' u]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [smul_sub]
      rw [hφ_eq]
      have hnorm_le : ‖∑ ε : I, baryWeight ε (cubeCoord η u) • (cubeVertex η ε - q ε)‖ ≤
          ∑ ε : I, baryWeight ε (cubeCoord η u) * ‖cubeVertex η ε - q ε‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ε _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw_nn ε)]
      refine lt_of_le_of_lt hnorm_le (sum_mul_lt_of_lt hw_nn hw_sum fun ε ↦ ?_)
      rw [norm_sub_rev]
      exact hq_bound ε
    have hdeg : TauCeti.brouwerDegree (fun u ↦ u - φ u) (Metric.ball (0 : Fin d → ℝ) η) 0 = 1 :=
      TauCeti.brouwerDegree_sub_eq_one_of_norm_lt hη hφ_cont.continuousOn hφ_sphere
    have hdeg_ne :
        TauCeti.brouwerDegree (fun u ↦ u - φ u) (Metric.ball (0 : Fin d → ℝ) η) 0 ≠ 0 := by
      rw [hdeg]
      exact one_ne_zero
    obtain ⟨u, hu_ball, hu_eq⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_ne
    have hu_cl : ‖u‖ ≤ η :=
      le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu_ball)
    have hu_coord : ∀ k : Fin d, |u k| ≤ η := (pi_norm_le_iff_of_nonneg hη.le).mp hu_cl
    have ht_bounds : ∀ k : Fin d, 0 ≤ cubeCoord η u k ∧ cubeCoord η u k ≤ 1 := by
      intro k
      have hku := abs_le.mp (hu_coord k)
      dsimp [cubeCoord]
      constructor
      · exact div_nonneg (by linarith) (by positivity)
      · rw [div_le_one (by positivity)]
        linarith
    have hq_sum0 : ∑ ε : I, baryWeight ε (cubeCoord η u) • q ε = 0 := by
      have hsub0 : u - (u - ∑ ε : I, baryWeight ε (cubeCoord η u) • q ε) = 0 := hu_eq
      simpa [sub_sub_cancel] using hsub0
    refine ⟨fun j ↦ baryWeight (eqv.symm j) (cubeCoord η u),
      fun j ↦ baryWeight_nonneg (eqv.symm j) ht_bounds, ?_, ?_⟩
    · rw [Fintype.sum_equiv eqv.symm _ (fun ε ↦ baryWeight ε (cubeCoord η u)) (fun _ ↦ rfl)]
      exact sum_baryWeight (cubeCoord η u)
    · rw [Fintype.sum_equiv eqv.symm _
        (fun ε ↦ baryWeight ε (cubeCoord η u) • p (eqv ε)) (fun j ↦ by simp)]
      have h1 : ∑ ε : I, baryWeight ε (cubeCoord η u) • (p (eqv ε) - v₀) = 0 := by
        have heq : (fun ε : I ↦ baryWeight ε (cubeCoord η u) • (p (eqv ε) - v₀)) =
            fun ε : I ↦ e (baryWeight ε (cubeCoord η u) • q ε) := by
          ext ε
          simp [q, map_smul, e.apply_symm_apply]
        rw [heq, ← map_sum, hq_sum0, map_zero]
      have h2 : ∑ ε : I, baryWeight ε (cubeCoord η u) • (p (eqv ε) - v₀) =
          (∑ ε : I, baryWeight ε (cubeCoord η u) • p (eqv ε)) -
            (∑ ε : I, baryWeight ε (cubeCoord η u)) • v₀ := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h2, sum_baryWeight, one_smul, sub_eq_zero] at h1
      exact h1

end BarycentricCube

section LechickiSpakowskiTheorems

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lechicki–Spakowski intersection theorem (closure-of-interior form)**: in a finite-dimensional
real normed space `E`, if `U i` (`i ∈ s`) are lower hemicontinuous and uniformly locally convex at
`x₀` within `A` and `⋂ i ∈ s, U i x₀ ⊆ closure (interior (⋂ i ∈ s, U i x₀))`, then
`x ↦ ⋂ i ∈ s, U i x` is lower hemicontinuous at `x₀` within `A`. -/
theorem lowerHemicontinuousWithinAt_biInter_of_locallyConvex_of_subset_closure_interior
    {ι : Type*} (s : Finset ι) (U : ι → X → Set E) {A : Set X} {x₀ : X}
    (hU_lhc : ∀ i ∈ s, LowerHemicontinuousWithinAt (U i) A x₀)
    (hU_lc : ∀ i ∈ s, IsLocallyConvexWithinAt (U i) A x₀)
    (hsub : (⋂ i ∈ s, U i x₀) ⊆ closure (interior (⋂ i ∈ s, U i x₀))) :
    LowerHemicontinuousWithinAt (fun x ↦ ⋂ i ∈ s, U i x) A x₀ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simpa using (LowerHemicontinuousWithinAt.const (z := (Set.univ : Set E)) (s := A) (x := x₀))
  rw [lowerHemicontinuousWithinAt_iff]
  intro V hV ⟨y₀, hy₀_inter, hy₀V⟩
  have hy₀_cl : y₀ ∈ closure (interior (⋂ i ∈ s, U i x₀)) := hsub hy₀_inter
  obtain ⟨ε₁, hε₁_pos, hball_y₀⟩ := Metric.isOpen_iff.mp hV y₀ hy₀V
  obtain ⟨v₀, hv₀_int, hdv⟩ := Metric.mem_closure_iff.mp hy₀_cl ε₁ hε₁_pos
  have hv₀V : v₀ ∈ V := hball_y₀ (by simpa [Metric.mem_ball, dist_comm] using hdv)
  have hv₀_inter : v₀ ∈ ⋂ i ∈ s, U i x₀ := interior_subset hv₀_int
  have hri : ∀ i : s, ∃ r > 0, ∀ᶠ x in 𝓝[A] x₀, Convex ℝ (U i.1 x ∩ Metric.ball v₀ r) :=
    fun i ↦ hU_lc i.1 i.2 v₀ (mem_iInter₂.mp hv₀_inter i.1 i.2)
  choose r hr_pos hr_conv using hri
  obtain ⟨ε₂, hε₂, hballV⟩ := Metric.isOpen_iff.mp hV v₀ hv₀V
  obtain ⟨ε₃, hε₃, hballInt⟩ := Metric.isOpen_iff.mp isOpen_interior v₀ hv₀_int
  have hs_att : s.attach.Nonempty := ⟨⟨hs_ne.choose, hs_ne.choose_spec⟩, Finset.mem_attach _ _⟩
  let r_min : ℝ := s.attach.inf' hs_att r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hs_att).mpr fun i _ ↦ hr_pos i
  let δ : ℝ := min (min ε₂ ε₃) r_min
  have hδ_pos : 0 < δ := lt_min (lt_min hε₂ hε₃) hr_min_pos
  have hδ_le_ε₂ : δ ≤ ε₂ := (min_le_left (min ε₂ ε₃) r_min).trans (min_le_left ε₂ ε₃)
  have hδ_le_ε₃ : δ ≤ ε₃ := (min_le_left (min ε₂ ε₃) r_min).trans (min_le_right ε₂ ε₃)
  obtain ⟨m, c, ρ, hρ_pos, hc_ball, hc_pert⟩ := exists_barycentric_cube_perturbation v₀ hδ_pos
  let O : Fin m → Set E := fun j ↦ Metric.ball (c j) ρ ∩ Metric.ball v₀ δ
  have hO_open : ∀ j, IsOpen (O j) := fun _ ↦ Metric.isOpen_ball.inter Metric.isOpen_ball
  have hc_in_O : ∀ j, c j ∈ O j := fun j ↦ ⟨Metric.mem_ball_self hρ_pos, hc_ball j⟩
  have hball_sub_int : Metric.ball v₀ δ ⊆ interior (⋂ i ∈ s, U i x₀) :=
    (Metric.ball_subset_ball hδ_le_ε₃).trans hballInt
  have hball_sub_V : Metric.ball v₀ δ ⊆ V :=
    (Metric.ball_subset_ball hδ_le_ε₂).trans hballV
  have hev_pair : ∀ (i : s) (j : Fin m), ∀ᶠ x in 𝓝[A] x₀, (U i.1 x ∩ O j).Nonempty := by
    intro i j
    have hcj_U : c j ∈ U i.1 x₀ :=
      mem_iInter₂.mp (interior_subset (hball_sub_int (hc_ball j))) i.1 i.2
    exact lowerHemicontinuousWithinAt_iff.mp (hU_lhc i.1 i.2) (O j) (hO_open j)
      ⟨c j, hcj_U, hc_in_O j⟩
  have hev_all_pairs : ∀ᶠ x in 𝓝[A] x₀, ∀ (i : s) (j : Fin m), (U i.1 x ∩ O j).Nonempty :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hev_pair i j
  have hev_all_conv : ∀ᶠ x in 𝓝[A] x₀, ∀ i : s, Convex ℝ (U i.1 x ∩ Metric.ball v₀ (r i)) :=
    eventually_all.mpr hr_conv
  filter_upwards [hev_all_pairs, hev_all_conv] with x hx_pairs hx_conv
  refine ⟨v₀, mem_iInter₂.mpr fun i hi ↦ ?_, hball_sub_V (Metric.mem_ball_self hδ_pos)⟩
  let i' : s := ⟨i, hi⟩
  have hp_ex : ∀ j : Fin m, ∃ p, p ∈ U i x ∩ O j := fun j ↦ hx_pairs i' j
  choose p hp_mem using hp_ex
  have hp_dist : ∀ j : Fin m, dist (p j) (c j) < ρ :=
    fun j ↦ Metric.mem_ball.mp (hp_mem j).2.1
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hc_pert p hp_dist
  have hball_sub_ri : Metric.ball v₀ δ ⊆ Metric.ball v₀ (r i') :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le r (Finset.mem_attach s i')))
  have hp_in_conv : ∀ j ∈ (Finset.univ : Finset (Fin m)), p j ∈ U i x ∩ Metric.ball v₀ (r i') :=
    fun j _ ↦ ⟨(hp_mem j).1, hball_sub_ri (hp_mem j).2.2⟩
  have hmem_conv : (∑ j, w j • p j) ∈ U i x ∩ Metric.ball v₀ (r i') :=
    (hx_conv i').sum_mem (fun j _ ↦ hw_nn j) hw_sum hp_in_conv
  rw [hw_eq] at hmem_conv
  exact hmem_conv.1

/-- **Lechicki–Spakowski intersection theorem (locally convex form, 1985, Theorem B)**: in a
finite-dimensional real normed space `E`, if `x₀ ∈ A`, `U i` (`i ∈ s`) are lower hemicontinuous
and uniformly locally convex at `x₀` within `A`, and `⋂ i ∈ s, U i x₀` is connected with nonempty
interior, then `x ↦ ⋂ i ∈ s, U i x` is lower hemicontinuous at `x₀` within `A`. -/
theorem lowerHemicontinuousWithinAt_biInter_of_locallyConvex
    {ι : Type*} (s : Finset ι) (U : ι → X → Set E) {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_lhc : ∀ i ∈ s, LowerHemicontinuousWithinAt (U i) A x₀)
    (hU_lc : ∀ i ∈ s, IsLocallyConvexWithinAt (U i) A x₀)
    (hconn : IsConnected (⋂ i ∈ s, U i x₀))
    (hint : (interior (⋂ i ∈ s, U i x₀)).Nonempty) :
    LowerHemicontinuousWithinAt (fun x ↦ ⋂ i ∈ s, U i x) A x₀ := by
  have hlc_inter : IsLocallyConvex (⋂ i ∈ s, U i x₀) :=
    isLocallyConvex_biInter s (fun i ↦ U i x₀) fun i hi ↦ (hU_lc i hi).isLocallyConvex hx₀
  exact lowerHemicontinuousWithinAt_biInter_of_locallyConvex_of_subset_closure_interior
    s U hU_lhc hU_lc (hlc_inter.subset_closure_interior_of_isConnected hconn hint)

/-- **Lechicki–Spakowski intersection theorem (convex-valued form, 1985, Theorem B)**: in a
finite-dimensional real normed space `E`, if `x₀ ∈ A`, `U i` (`i ∈ s`) are lower hemicontinuous at
`x₀` within `A` with convex values near `x₀` within `A`, and
`(interior (⋂ i ∈ s, U i x₀)).Nonempty`, then `x ↦ ⋂ i ∈ s, U i x` is lower hemicontinuous at
`x₀` within `A`. -/
theorem lowerHemicontinuousWithinAt_biInter_of_convex
    {ι : Type*} (s : Finset ι) (U : ι → X → Set E) {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hU_lhc : ∀ i ∈ s, LowerHemicontinuousWithinAt (U i) A x₀)
    (hU_conv : ∀ i ∈ s, ∀ᶠ x in 𝓝[A] x₀, Convex ℝ (U i x))
    (hint : (interior (⋂ i ∈ s, U i x₀)).Nonempty) :
    LowerHemicontinuousWithinAt (fun x ↦ ⋂ i ∈ s, U i x) A x₀ := by
  have hconv_inter : Convex ℝ (⋂ i ∈ s, U i x₀) :=
    convex_iInter fun i ↦ convex_iInter fun hi ↦ (hU_conv i hi).self_of_nhdsWithin hx₀
  have hconn : IsConnected (⋂ i ∈ s, U i x₀) :=
    ⟨hint.mono interior_subset, hconv_inter.isPreconnected⟩
  exact lowerHemicontinuousWithinAt_biInter_of_locallyConvex s U hx₀ hU_lhc
    (fun i hi ↦ isLocallyConvexWithinAt_of_eventually_convex (hU_conv i hi)) hconn hint

/-- Convex-valued Lechicki–Spakowski theorem when convexity at `x₀` is supplied explicitly without
requiring `x₀ ∈ A`. -/
theorem lowerHemicontinuousWithinAt_biInter_of_convex_of_convexAt
    {ι : Type*} (s : Finset ι) (U : ι → X → Set E) {A : Set X} {x₀ : X}
    (hU_lhc : ∀ i ∈ s, LowerHemicontinuousWithinAt (U i) A x₀)
    (hU_conv₀ : ∀ i ∈ s, Convex ℝ (U i x₀))
    (hU_conv : ∀ i ∈ s, ∀ᶠ x in 𝓝[A] x₀, Convex ℝ (U i x))
    (hint : (interior (⋂ i ∈ s, U i x₀)).Nonempty) :
    LowerHemicontinuousWithinAt (fun x ↦ ⋂ i ∈ s, U i x) A x₀ := by
  have hconv_inter : Convex ℝ (⋂ i ∈ s, U i x₀) :=
    convex_iInter fun i ↦ convex_iInter fun hi ↦ hU_conv₀ i hi
  have hsub : (⋂ i ∈ s, U i x₀) ⊆ closure (interior (⋂ i ∈ s, U i x₀)) := by
    rw [hconv_inter.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  exact lowerHemicontinuousWithinAt_biInter_of_locallyConvex_of_subset_closure_interior s U hU_lhc
    (fun i hi ↦ isLocallyConvexWithinAt_of_eventually_convex (hU_conv i hi)) hsub

end LechickiSpakowskiTheorems

end LechickiSpakowski

/-! ### Parametric inequality constraint mappings (Still Lemmas 5.2 and 5.7) -/

section ParametricInequalities

section BasicAPI

variable {ι X E : Type*}

/-- Parametric inequality constraint set `{u : E | ∀ i, g i x u ≤ 0}`. -/
def ineqConstraintSet (g : ι → X → E → ℝ) (x : X) : Set E :=
  {u | ∀ i, g i x u ≤ 0}

/-- Definitional equality for `PaperLib.SetValued.ineqConstraintSet`. -/
theorem ineqConstraintSet_def (g : ι → X → E → ℝ) (x : X) :
    ineqConstraintSet g x = {u | ∀ i, g i x u ≤ 0} := by rfl

@[grind =]
theorem mem_ineqConstraintSet_iff {g : ι → X → E → ℝ} {x : X} {u : E} :
    u ∈ ineqConstraintSet g x ↔ ∀ i, g i x u ≤ 0 := by rfl

/-- Single-inequality constraint set `{u : E | g x u ≤ 0}`. -/
def scalarIneqSet (g : X → E → ℝ) (x : X) : Set E :=
  {u | g x u ≤ 0}

/-- Definitional equality for `PaperLib.SetValued.scalarIneqSet`. -/
theorem scalarIneqSet_def (g : X → E → ℝ) (x : X) :
    scalarIneqSet g x = {u | g x u ≤ 0} := by rfl

@[simp, grind =]
theorem mem_scalarIneqSet_iff {g : X → E → ℝ} {x : X} {u : E} :
    u ∈ scalarIneqSet g x ↔ g x u ≤ 0 := by rfl

/-- `scalarIneqSet g x` coincides with `ineqConstraintSet` indexed by `Unit`. -/
theorem scalarIneqSet_eq_ineqConstraintSet (g : X → E → ℝ) (x : X) :
    scalarIneqSet g x = ineqConstraintSet (fun (_ : Unit) ↦ g) x := by
  ext u
  simp [mem_ineqConstraintSet_iff]

/-- Closedness of `ineqConstraintSet g x` when each `g i x` is continuous. -/
theorem isClosed_ineqConstraintSet [TopologicalSpace E] {g : ι → X → E → ℝ} {x : X}
    (hg : ∀ i, Continuous (g i x)) :
    IsClosed (ineqConstraintSet g x) := by
  have heq : ineqConstraintSet g x = ⋂ i, (g i x) ⁻¹' Set.Iic 0 := by
    ext u; simp [mem_ineqConstraintSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (hg i)

/-- Closedness of `scalarIneqSet g x` when `g x` is continuous. -/
theorem isClosed_scalarIneqSet [TopologicalSpace E] {g : X → E → ℝ} {x : X}
    (hg : Continuous (g x)) :
    IsClosed (scalarIneqSet g x) :=
  isClosed_Iic.preimage hg

/-- Convexity of `ineqConstraintSet g x` when each `g i x` is convex. -/
theorem convex_ineqConstraintSet [AddCommMonoid E] [Module ℝ E] {g : ι → X → E → ℝ} {x : X}
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i x)) :
    Convex ℝ (ineqConstraintSet g x) := by
  have heq : ineqConstraintSet g x = ⋂ i, {u ∈ (Set.univ : Set E) | g i x u ≤ 0} := by
    ext u; simp [mem_ineqConstraintSet_iff]
  rw [heq]
  exact convex_iInter fun i ↦ (hg i).convex_le 0

/-- Convexity of `scalarIneqSet g x` when `g x` is convex. -/
theorem convex_scalarIneqSet [AddCommMonoid E] [Module ℝ E] {g : X → E → ℝ} {x : X}
    (hg : ConvexOn ℝ Set.univ (g x)) :
    Convex ℝ (scalarIneqSet g x) := by
  simpa [scalarIneqSet_def] using hg.convex_le 0

end BasicAPI

section StillUpperHemicontinuity

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Still Lemma 5.7 (combined local boundedness and upper hemicontinuity)**: in a
finite-dimensional real normed space `E` and finite index type `ι`, if each `g i` is continuous at
`{x₀} ×ˢ univ` within `A ×ˢ univ`, `g i x` is convex in `u` for `x` near `x₀` within `A`, and
`ineqConstraintSet g x₀` is nonempty and compact, then `ineqConstraintSet g` is locally bounded
and upper hemicontinuous at `x₀` within `A`. -/
theorem isLocallyBoundedWithinAt_and_upperHemicontinuousWithinAt_ineqConstraintSet
    {ι : Type*} [Finite ι] (g : ι → X → E → ℝ) {A : Set X} {x₀ : X}
    (hg_cont : ∀ i u, ContinuousWithinAt (Function.uncurry (g i)) (A ×ˢ Set.univ) (x₀, u))
    (hg_conv : ∀ i, ∀ᶠ x in 𝓝[A] x₀, ConvexOn ℝ Set.univ (g i x))
    (hne : (ineqConstraintSet g x₀).Nonempty)
    (hcomp : IsCompact (ineqConstraintSet g x₀)) :
    IsLocallyBoundedWithinAt (ineqConstraintSet g) A x₀ ∧
      UpperHemicontinuousWithinAt (ineqConstraintSet g) A x₀ := by
  classical
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨R, hR_sub⟩ := hcomp.isBounded.subset_ball u₀
  have hR_pos : 0 < R := by
    have hmem : u₀ ∈ Metric.ball u₀ R := hR_sub hu₀
    simpa [Metric.mem_ball] using hmem
  have hev_ball : ∀ᶠ x in 𝓝[A] x₀, ineqConstraintSet g x ⊆ Metric.ball u₀ R := by
    let S_R : Set E := Metric.sphere u₀ R
    rcases S_R.eq_empty_or_nonempty with hS_empty | hS_ne
    · refine Filter.Eventually.of_forall fun x z _ ↦ ?_
      by_contra hz
      have hne_z : ‖z - u₀‖ ≠ 0 := by
        intro h0
        have hzu : z = u₀ := sub_eq_zero.mp (norm_eq_zero.mp h0)
        exact hz (hzu ▸ Metric.mem_ball_self hR_pos)
      let t : ℝ := R / ‖z - u₀‖
      let w : E := (1 - t) • u₀ + t • z
      have hw_diff : w - u₀ = t • (z - u₀) := by
        dsimp [w]
        module
      have hw_sphere : w ∈ S_R := by
        rw [Metric.mem_sphere, dist_eq_norm, hw_diff, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR_pos.le (norm_nonneg _)),
          div_mul_cancel₀ _ hne_z]
      rw [hS_empty] at hw_sphere
      exact hw_sphere
    · have hS_comp : IsCompact S_R :=
        (isCompact_closedBall u₀ R).of_isClosed_subset
          Metric.isClosed_sphere Metric.sphere_subset_closedBall
      have hloc : ∀ w : S_R, ∃ (i_w : ι) (ε_w : ℝ) (W_w : Set X) (O_w : Set E),
          0 < ε_w ∧ IsOpen W_w ∧ IsOpen O_w ∧ x₀ ∈ W_w ∧ w.1 ∈ O_w ∧
          ∀ x ∈ W_w ∩ A, ∀ w' ∈ O_w, ε_w < g i_w x w' := by
        intro w
        have hw_not : w.1 ∉ ineqConstraintSet g x₀ := by
          intro hw_in
          have hw_ball : w.1 ∈ Metric.ball u₀ R := hR_sub hw_in
          have hw_eq : dist w.1 u₀ = R := Metric.mem_sphere.mp w.2
          have hw_lt : dist w.1 u₀ < R := Metric.mem_ball.mp hw_ball
          linarith
        rw [mem_ineqConstraintSet_iff] at hw_not
        push Not at hw_not
        obtain ⟨i_w, hi_w⟩ := hw_not
        let ε_w : ℝ := g i_w x₀ w.1 / 2
        have hε_w : 0 < ε_w := half_pos hi_w
        have hlt_w : ε_w < g i_w x₀ w.1 := half_lt_self hi_w
        have hev := (hg_cont i_w w.1).eventually (Ioi_mem_nhds hlt_w)
        rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
        obtain ⟨W₀, hW₀, O₀, hO₀, hWO⟩ := Filter.eventually_prod_iff.mp hev
        obtain ⟨W₁, hW₁_open, hx₀W₁, hW₁A⟩ := mem_nhdsWithin.mp hW₀
        obtain ⟨O₁, hO₁, hO₁_open, hwO₁⟩ := mem_nhds_iff.mp hO₀
        exact ⟨i_w, ε_w, W₁, O₁, hε_w, hW₁_open, hO₁_open, hx₀W₁, hwO₁,
          fun x hx w' hw' ↦ hWO (hW₁A hx) (hO₁ hw')⟩
      choose i_w ε_w W_w O_w hε_w hW_open hO_open hx₀W hwO hgt using hloc
      obtain ⟨s, hs_cov⟩ := hS_comp.elim_finite_subcover O_w hO_open
        (fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, hwO ⟨w, hw⟩⟩)
      have hs_ne : s.Nonempty := by
        obtain ⟨w₀, hw₀⟩ := hS_ne
        obtain ⟨w, hws, _⟩ := mem_iUnion₂.mp (hs_cov hw₀)
        exact ⟨w, hws⟩
      let ε : ℝ := s.inf' hs_ne ε_w
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).mpr fun w _ ↦ hε_w w
      let W₁_open : Set X := ⋂ w ∈ s, W_w w
      have hW₁_open : IsOpen W₁_open := isOpen_biInter_finset fun w _ ↦ hW_open w
      have hx₀_W₁ : x₀ ∈ W₁_open := mem_iInter₂.mpr fun w _ ↦ hx₀W w
      have hW₁_mem : W₁_open ∩ A ∈ 𝓝[A] x₀ :=
        Filter.inter_mem (nhdsWithin_le_nhds (hW₁_open.mem_nhds hx₀_W₁)) self_mem_nhdsWithin
      have hev_u₀ : ∀ᶠ x in 𝓝[A] x₀, ∀ i : ι, g i x u₀ < ε := by
        refine eventually_all.mpr fun i ↦ ?_
        have hlt_i : g i x₀ u₀ < ε := lt_of_le_of_lt (mem_ineqConstraintSet_iff.mp hu₀ i) hε_pos
        have hcont_i : ContinuousWithinAt (fun x ↦ g i x u₀) A x₀ :=
          (hg_cont i u₀).comp (f := fun x ↦ (x, u₀))
            (continuous_id.prodMk continuous_const).continuousWithinAt
            (fun x hx ↦ ⟨hx, mem_univ u₀⟩)
        exact hcont_i.eventually (Iio_mem_nhds hlt_i)
      have hev_conv : ∀ᶠ x in 𝓝[A] x₀, ∀ i : ι, ConvexOn ℝ Set.univ (g i x) :=
        eventually_all.mpr hg_conv
      filter_upwards [hW₁_mem, hev_u₀, hev_conv] with x hxW₁ hxu₀ hxconv z hz
      by_contra hz_ball
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz_ball
      have hnorm_pos : 0 < ‖z - u₀‖ := lt_of_lt_of_le hR_pos hz_ball
      let t : ℝ := R / ‖z - u₀‖
      have ht_pos : 0 < t := div_pos hR_pos hnorm_pos
      have ht_le : t ≤ 1 := (div_le_one hnorm_pos).mpr hz_ball
      let w : E := (1 - t) • u₀ + t • z
      have hw_diff : w - u₀ = t • (z - u₀) := by
        dsimp [w]
        module
      have hw_sphere : w ∈ S_R := by
        rw [Metric.mem_sphere, dist_eq_norm, hw_diff, norm_smul,
          Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']
      obtain ⟨w_m, hw_ms, hw_Om⟩ := mem_iUnion₂.mp (hs_cov hw_sphere)
      let i := i_w w_m
      have hgt_w : ε < g i x w := by
        have hle : ε ≤ ε_w w_m := Finset.inf'_le ε_w hw_ms
        exact lt_of_le_of_lt hle (hgt w_m x ⟨mem_iInter₂.mp hxW₁.1 w_m hw_ms, hxW₁.2⟩ w hw_Om)
      have hconv_w : g i x w ≤ (1 - t) * g i x u₀ + t * g i x z := by
        simpa [w, smul_eq_mul] using
          (hxconv i).2 (mem_univ u₀) (mem_univ z) (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
      have htz_le : t * g i x z ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le (mem_ineqConstraintSet_iff.mp hz i)
      have htu₀_lt : (1 - t) * g i x u₀ < ε := by
        have h1 : (1 - t) * g i x u₀ ≤ (1 - t) * ε :=
          mul_le_mul_of_nonneg_left (hxu₀ i).le (sub_nonneg.mpr ht_le)
        have h2 : (1 - t) * ε < 1 * ε :=
          mul_lt_mul_of_pos_right (by linarith) hε_pos
        linarith
      linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU_open, hx₀U, hU_sub⟩ := mem_nhdsWithin.mp hev_ball
    refine isLocallyBoundedWithinAt_iff.mpr ⟨U, hU_open, hx₀U,
      Metric.isBounded_ball.subset (t := Metric.ball u₀ R) fun y hy ↦ ?_⟩
    obtain ⟨x, hxUA, hyx⟩ := mem_imageOn_iff.mp hy
    exact hU_sub hxUA hyx
  · rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
    intro V hV hKV
    let C : Set E := Metric.closedBall u₀ R \ V
    have hC_comp : IsCompact C := (isCompact_closedBall u₀ R).inter_right hV.isClosed_compl
    rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
    · have hclV : Metric.closedBall u₀ R ⊆ V := Set.sdiff_eq_empty.mp hC_empty
      filter_upwards [hev_ball] with x hx_ball z hz
      exact hclV (Metric.ball_subset_closedBall (hx_ball hz))
    · have hloc : ∀ w : C, ∃ (i_w : ι) (W_w : Set X) (O_w : Set E),
          IsOpen W_w ∧ IsOpen O_w ∧ x₀ ∈ W_w ∧ w.1 ∈ O_w ∧
          ∀ x ∈ W_w ∩ A, ∀ w' ∈ O_w, 0 < g i_w x w' := by
        intro w
        have hw_not : w.1 ∉ ineqConstraintSet g x₀ := fun hw_in ↦ w.2.2 (hKV hw_in)
        rw [mem_ineqConstraintSet_iff] at hw_not
        push Not at hw_not
        obtain ⟨i_w, hi_w⟩ := hw_not
        have hev := (hg_cont i_w w.1).eventually (Ioi_mem_nhds hi_w)
        rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hev
        obtain ⟨W₀, hW₀, O₀, hO₀, hWO⟩ := Filter.eventually_prod_iff.mp hev
        obtain ⟨W₁, hW₁_open, hx₀W₁, hW₁A⟩ := mem_nhdsWithin.mp hW₀
        obtain ⟨O₁, hO₁, hO₁_open, hwO₁⟩ := mem_nhds_iff.mp hO₀
        exact ⟨i_w, W₁, O₁, hW₁_open, hO₁_open, hx₀W₁, hwO₁,
          fun x hx w' hw' ↦ hWO (hW₁A hx) (hO₁ hw')⟩
      choose i_w W_w O_w hW_open hO_open hx₀W hwO hgt using hloc
      obtain ⟨s, hs_cov⟩ := hC_comp.elim_finite_subcover O_w hO_open
        (fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, hwO ⟨w, hw⟩⟩)
      let W' : Set X := ⋂ w ∈ s, W_w w
      have hW'_open : IsOpen W' := isOpen_biInter_finset fun w _ ↦ hW_open w
      have hx₀_W' : x₀ ∈ W' := mem_iInter₂.mpr fun w _ ↦ hx₀W w
      have hW'_mem : W' ∩ A ∈ 𝓝[A] x₀ :=
        Filter.inter_mem (nhdsWithin_le_nhds (hW'_open.mem_nhds hx₀_W')) self_mem_nhdsWithin
      filter_upwards [hev_ball, hW'_mem] with x hx_ball hxW' z hz
      by_contra hzV
      have hz_C : z ∈ C := ⟨Metric.ball_subset_closedBall (hx_ball hz), hzV⟩
      obtain ⟨w_m, hw_ms, hz_Om⟩ := mem_iUnion₂.mp (hs_cov hz_C)
      have hpos := hgt w_m x ⟨mem_iInter₂.mp hxW'.1 w_m hw_ms, hxW'.2⟩ z hz_Om
      exact not_lt_of_ge (mem_ineqConstraintSet_iff.mp hz (i_w w_m)) hpos

/-- **Still Lemma 5.7 (local boundedness)**: in a finite-dimensional real normed space `E` and
finite index type `ι`, if each `g i` is continuous at `{x₀} ×ˢ univ` within `A ×ˢ univ`, `g i x` is
convex in `u` near `x₀` within `A`, and `ineqConstraintSet g x₀` is nonempty and compact, then
`ineqConstraintSet g` is locally bounded at `x₀` within `A`. -/
theorem isLocallyBoundedWithinAt_ineqConstraintSet
    {ι : Type*} [Finite ι] (g : ι → X → E → ℝ) {A : Set X} {x₀ : X}
    (hg_cont : ∀ i u, ContinuousWithinAt (Function.uncurry (g i)) (A ×ˢ Set.univ) (x₀, u))
    (hg_conv : ∀ i, ∀ᶠ x in 𝓝[A] x₀, ConvexOn ℝ Set.univ (g i x))
    (hne : (ineqConstraintSet g x₀).Nonempty)
    (hcomp : IsCompact (ineqConstraintSet g x₀)) :
    IsLocallyBoundedWithinAt (ineqConstraintSet g) A x₀ :=
  (isLocallyBoundedWithinAt_and_upperHemicontinuousWithinAt_ineqConstraintSet
    g hg_cont hg_conv hne hcomp).1

/-- **Still Lemma 5.7 (upper hemicontinuity)**: in a finite-dimensional real normed space `E` and
finite index type `ι`, if each `g i` is continuous at `{x₀} ×ˢ univ` within `A ×ˢ univ`, `g i x` is
convex in `u` near `x₀` within `A`, and `ineqConstraintSet g x₀` is nonempty and compact, then
`ineqConstraintSet g` is upper hemicontinuous at `x₀` within `A`. -/
theorem upperHemicontinuousWithinAt_ineqConstraintSet
    {ι : Type*} [Finite ι] (g : ι → X → E → ℝ) {A : Set X} {x₀ : X}
    (hg_cont : ∀ i u, ContinuousWithinAt (Function.uncurry (g i)) (A ×ˢ Set.univ) (x₀, u))
    (hg_conv : ∀ i, ∀ᶠ x in 𝓝[A] x₀, ConvexOn ℝ Set.univ (g i x))
    (hne : (ineqConstraintSet g x₀).Nonempty)
    (hcomp : IsCompact (ineqConstraintSet g x₀)) :
    UpperHemicontinuousWithinAt (ineqConstraintSet g) A x₀ :=
  (isLocallyBoundedWithinAt_and_upperHemicontinuousWithinAt_ineqConstraintSet
    g hg_cont hg_conv hne hcomp).2

/-- Single-inequality specialization of Still Lemma 5.7
(`upperHemicontinuousWithinAt_scalarIneqSet`). -/
theorem upperHemicontinuousWithinAt_scalarIneqSet
    (g : X → E → ℝ) {A : Set X} {x₀ : X}
    (hg_cont : ∀ u, ContinuousWithinAt (Function.uncurry g) (A ×ˢ Set.univ) (x₀, u))
    (hg_conv : ∀ᶠ x in 𝓝[A] x₀, ConvexOn ℝ Set.univ (g x))
    (hne : (scalarIneqSet g x₀).Nonempty)
    (hcomp : IsCompact (scalarIneqSet g x₀)) :
    UpperHemicontinuousWithinAt (scalarIneqSet g) A x₀ := by
  have heq : scalarIneqSet g = ineqConstraintSet (fun (_ : Unit) ↦ g) := by
    ext x u; simp [mem_ineqConstraintSet_iff]
  rw [heq]
  exact upperHemicontinuousWithinAt_ineqConstraintSet (fun (_ : Unit) ↦ g)
    (fun _ ↦ hg_cont) (fun _ ↦ hg_conv)
    (by simpa [← scalarIneqSet_eq_ineqConstraintSet] using hne)
    (by simpa [← scalarIneqSet_eq_ineqConstraintSet] using hcomp)

end StillUpperHemicontinuity

section StillLowerHemicontinuity

/-- Strict feasibility implies nonempty interior of the inequality constraint set. -/
theorem nonempty_interior_ineqConstraintSet
    {ι E : Type*} [TopologicalSpace E] [Finite ι] (g : ι → E → ℝ)
    (hg_cont : ∀ i, Continuous (g i))
    (hstrict : ∃ u₀ : E, ∀ i, g i u₀ < 0) :
    (interior {u | ∀ i, g i u ≤ 0}).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hstrict
  let O : Set E := ⋂ i, (g i) ⁻¹' Set.Iio 0
  have hO_open : IsOpen O := isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (hg_cont i)
  have hu₀O : u₀ ∈ O := mem_iInter.mpr fun i ↦ hu₀ i
  have hO_sub : O ⊆ {u | ∀ i, g i u ≤ 0} := fun u hu i ↦ le_of_lt (mem_iInter.mp hu i)
  exact ⟨u₀, hO_open.subset_interior_iff.mpr hO_sub hu₀O⟩

/-- **Still Lemma 5.2 (lower hemicontinuity under strict feasibility)**: for a finite index type
`ι`, if each `g i` is continuous at `{x₀} ×ˢ univ` within `A ×ˢ univ`, each `g i x₀` is convex in
`u`, and strict feasibility holds at `x₀` (`∃ u₀ : E, ∀ i, g i x₀ u₀ < 0`), then
`ineqConstraintSet g` is lower hemicontinuous at `x₀` within `A`. -/
theorem lowerHemicontinuousWithinAt_ineqConstraintSet
    {ι X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] (g : ι → X → E → ℝ) {A : Set X} {x₀ : X}
    (hg_cont : ∀ i u, ContinuousWithinAt (Function.uncurry (g i)) (A ×ˢ Set.univ) (x₀, u))
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i x₀))
    (hstrict : ∃ u₀ : E, ∀ i, g i x₀ u₀ < 0) :
    LowerHemicontinuousWithinAt (ineqConstraintSet g) A x₀ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u₀, hu₀⟩ := hstrict
  rw [lowerHemicontinuousWithinAt_iff]
  intro V hV ⟨y₀, hy₀, hy₀V⟩
  let γ : ℝ → E := fun θ ↦ (1 - θ) • y₀ + θ • u₀
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 ∈ V := by simpa [γ] using hy₀V
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV (γ 0) hγ0
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt r hr_pos
  let θ : ℝ := min (δ / 2) (1 / 2)
  have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) (by norm_num)
  have hθ_le : θ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let v₀ : E := γ θ
  have hv₀V : v₀ ∈ V := by
    have hlt_r : dist (γ θ) (γ 0) < r := by
      refine hδ_ball ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    exact hr_ball (Metric.mem_ball.mpr hlt_r)
  have hv₀_strict : ∀ i : ι, g i x₀ v₀ < 0 := by
    intro i
    have hconv_i : g i x₀ v₀ ≤ (1 - θ) * g i x₀ y₀ + θ * g i x₀ u₀ := by
      simpa [v₀, γ, smul_eq_mul] using
        (hg_conv i).2 (mem_univ y₀) (mem_univ u₀) (sub_nonneg.mpr hθ_le) hθ_pos.le (by ring)
    have h1 : (1 - θ) * g i x₀ y₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ_le) (mem_ineqConstraintSet_iff.mp hy₀ i)
    have h2 : θ * g i x₀ u₀ < 0 := mul_neg_of_pos_of_neg hθ_pos (hu₀ i)
    linarith
  have hev_v₀ : ∀ᶠ x in 𝓝[A] x₀, ∀ i : ι, g i x v₀ < 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    have hcont_i : ContinuousWithinAt (fun x ↦ g i x v₀) A x₀ :=
      (hg_cont i v₀).comp (f := fun x ↦ (x, v₀))
        (continuous_id.prodMk continuous_const).continuousWithinAt
        (fun x hx ↦ ⟨hx, mem_univ v₀⟩)
    exact hcont_i.eventually (Iio_mem_nhds (hv₀_strict i))
  filter_upwards [hev_v₀] with x hx
  exact ⟨v₀, mem_ineqConstraintSet_iff.mpr fun i ↦ (hx i).le, hv₀V⟩

/-- Single-inequality specialization of Still Lemma 5.2
(`lowerHemicontinuousWithinAt_scalarIneqSet`). -/
theorem lowerHemicontinuousWithinAt_scalarIneqSet
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : X → E → ℝ) {A : Set X} {x₀ : X}
    (hg_cont : ∀ u, ContinuousWithinAt (Function.uncurry g) (A ×ˢ Set.univ) (x₀, u))
    (hg_conv : ConvexOn ℝ Set.univ (g x₀))
    (hstrict : ∃ u₀ : E, g x₀ u₀ < 0) :
    LowerHemicontinuousWithinAt (scalarIneqSet g) A x₀ := by
  have heq : scalarIneqSet g = ineqConstraintSet (fun (_ : Unit) ↦ g) := by
    ext x u; simp [mem_ineqConstraintSet_iff]
  rw [heq]
  exact lowerHemicontinuousWithinAt_ineqConstraintSet (fun (_ : Unit) ↦ g)
    (fun _ ↦ hg_cont) (fun _ ↦ hg_conv) ⟨hstrict.choose, fun _ ↦ hstrict.choose_spec⟩

/-- Under joint continuity, convexity, compact feasibility at `x₀ ∈ A`, and strict feasibility
at `x₀`, `ineqConstraintSet g` has nonempty compact values for `x` near `x₀` within `A`. -/
theorem eventually_nonempty_and_isCompact_ineqConstraintSet
    {ι X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] (g : ι → X → E → ℝ) {A : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ A)
    (hg_cont : ∀ i, ContinuousOn (Function.uncurry (g i)) (A ×ˢ Set.univ))
    (hg_conv : ∀ i, ∀ᶠ x in 𝓝[A] x₀, ConvexOn ℝ Set.univ (g i x))
    (hcomp : IsCompact (ineqConstraintSet g x₀))
    (hstrict : ∃ u₀ : E, ∀ i, g i x₀ u₀ < 0) :
    ∀ᶠ x in 𝓝[A] x₀, (ineqConstraintSet g x).Nonempty ∧ IsCompact (ineqConstraintSet g x) := by
  classical
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u₀, hu₀⟩ := hstrict
  have hne₀ : (ineqConstraintSet g x₀).Nonempty :=
    ⟨u₀, mem_ineqConstraintSet_iff.mpr fun i ↦ (hu₀ i).le⟩
  have hg_pt : ∀ i u, ContinuousWithinAt (Function.uncurry (g i)) (A ×ˢ Set.univ) (x₀, u) :=
    fun i u ↦ hg_cont i (x₀, u) ⟨hx₀, mem_univ u⟩
  have huhc : UpperHemicontinuousWithinAt (ineqConstraintSet g) A x₀ :=
    upperHemicontinuousWithinAt_ineqConstraintSet g hg_pt hg_conv hne₀ hcomp
  obtain ⟨R, hR_sub⟩ := hcomp.isBounded.subset_ball u₀
  have hsub_ball1 : ineqConstraintSet g x₀ ⊆ Metric.ball u₀ (R + 1) :=
    hR_sub.trans (Metric.ball_subset_ball (by linarith))
  have hev_ball : ∀ᶠ x in 𝓝[A] x₀, ineqConstraintSet g x ⊆ Metric.ball u₀ (R + 1) :=
    huhc.forall_isOpen (Metric.ball u₀ (R + 1)) Metric.isOpen_ball hsub_ball1
  have hev_u₀ : ∀ᶠ x in 𝓝[A] x₀, ∀ i : ι, g i x u₀ < 0 := by
    refine eventually_all.mpr fun i ↦ ?_
    have hcont_i : ContinuousWithinAt (fun x ↦ g i x u₀) A x₀ :=
      (hg_pt i u₀).comp (f := fun x ↦ (x, u₀))
        (continuous_id.prodMk continuous_const).continuousWithinAt
        (fun x hx ↦ ⟨hx, mem_univ u₀⟩)
    exact hcont_i.eventually (Iio_mem_nhds (hu₀ i))
  filter_upwards [hev_ball, hev_u₀, self_mem_nhdsWithin] with x hx_ball hxu₀ hxA
  refine ⟨⟨u₀, mem_ineqConstraintSet_iff.mpr fun i ↦ (hxu₀ i).le⟩, ?_⟩
  have hcont_x : ∀ i : ι, Continuous (g i x) := fun i ↦
    continuousOn_univ.mp
      ((hg_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun u _ ↦ ⟨hxA, mem_univ u⟩))
  exact (isCompact_closedBall u₀ (R + 1)).of_isClosed_subset
    (isClosed_ineqConstraintSet hcont_x) (hx_ball.trans Metric.ball_subset_closedBall)

end StillLowerHemicontinuity

/-! ### Sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Non-convex escaping-ray counterexample for Still Lemma 5.7**: for
`g (x, u) = (u ^ 2 - 1) * (1 - x * u)` on `ℝ × ℝ`, `g` is continuous, `{u | g (0, u) ≤ 0} = [-1, 1]`
is nonempty and compact, every `x ∈ (0, 1)` admits the escaping ray `[x⁻¹, ∞) ⊆ {u | g (x, u) ≤ 0}`,
and `scalarIneqSet (Function.curry g)` is neither locally bounded nor upper hemicontinuous at
`0`. -/
theorem exists_nonconvex_escapingRay_not_upperHemicontinuousAt :
    ∃ g : ℝ × ℝ → ℝ,
      Continuous g ∧
      {u | g (0, u) ≤ 0} = Set.Icc (-1) 1 ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, Set.Ici x⁻¹ ⊆ {u | g (x, u) ≤ 0}) ∧
      ¬ IsLocallyBoundedWithinAt (scalarIneqSet (Function.curry g)) Set.univ 0 ∧
      ¬ UpperHemicontinuousAt (scalarIneqSet (Function.curry g)) 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.2 ^ 2 - 1) * (1 - p.1 * p.2)
  have hg_cont : Continuous g :=
    ((continuous_snd.pow 2).sub continuous_const).mul
      (continuous_const.sub (continuous_fst.mul continuous_snd))
  have hset0 : {u | g (0, u) ≤ 0} = Set.Icc (-1) 1 := by
    ext u
    simp only [g, zero_mul, sub_zero, mul_one, mem_ofPred_eq, mem_Icc]
    constructor <;> intro h
    · constructor <;> nlinarith
    · nlinarith [h.1, h.2]
  have hray : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Set.Ici x⁻¹ ⊆ {u | g (x, u) ≤ 0} := by
    intro x ⟨hx0, hx1⟩ u hu
    simp only [mem_Ici] at hu
    simp only [g, mem_ofPred_eq]
    have h1_lt : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
    have hu_gt1 : 1 < u := lt_of_lt_of_le h1_lt hu
    have hfac1 : 0 ≤ u ^ 2 - 1 := by nlinarith
    have hxu : 1 ≤ x * u := by
      calc
        1 = x * x⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
        _ ≤ x * u := mul_le_mul_of_nonneg_left hu hx0.le
    have hfac2 : 1 - x * u ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hfac1 hfac2
  refine ⟨g, hg_cont, hset0, hray, ?_, ?_⟩
  · intro hloc
    obtain ⟨U, hU_open, h0U, hbdd⟩ := isLocallyBoundedWithinAt_iff.mp hloc
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    let M : ℝ := max R 1 + 2
    have hM_pos : 0 < M := by positivity
    let x : ℝ := min (r / 2) (1 / M)
    have hx_pos : 0 < x := lt_min (half_pos hr_pos) (one_div_pos.mpr hM_pos)
    have hx_lt1 : x < 1 := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      rw [div_lt_one hM_pos]
      linarith [le_max_right R 1]
    have hxU : x ∈ U ∩ Set.univ := by
      refine ⟨hr_ball ?_, mem_univ x⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hxinv_mem : x⁻¹ ∈ scalarIneqSet (Function.curry g) x :=
      hray x ⟨hx_pos, hx_lt1⟩ le_rfl
    have hxinv_img : x⁻¹ ∈ imageOn (U ∩ Set.univ) (scalarIneqSet (Function.curry g)) :=
      mem_imageOn_iff.mpr ⟨x, hxU, hxinv_mem⟩
    have hnorm_le : x⁻¹ ≤ R := by
      have hmem := hR hxinv_img
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
        at hmem
      exact hmem
    have hxinv_ge : M ≤ x⁻¹ :=
      (le_inv_comm₀ hx_pos hM_pos).mp ((min_le_right (r / 2) (1 / M)).trans_eq (one_div M))
    linarith [le_max_left R 1]
  · intro huhc
    let V : Set ℝ := Set.Ioo (-2) 2
    have h0V : scalarIneqSet (Function.curry g) 0 ⊆ V := by
      have heq : scalarIneqSet (Function.curry g) 0 = {u | g (0, u) ≤ 0} := by
        ext u
        simp
      rw [heq, hset0]
      intro u ⟨hu1, hu2⟩
      exact ⟨by linarith, by linarith⟩
    have hev := (upperHemicontinuousAt_iff_forall_isOpen.mp huhc) V isOpen_Ioo h0V
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let x : ℝ := min (δ / 2) (1 / 3)
    have hx_pos : 0 < x := lt_min (half_pos hδ_pos) (by norm_num)
    have hx_lt1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hdx : dist x (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hxinv_mem : x⁻¹ ∈ scalarIneqSet (Function.curry g) x :=
      hray x ⟨hx_pos, hx_lt1⟩ le_rfl
    have hxinv_V : x⁻¹ ∈ V := hball hdx hxinv_mem
    have hxinv_ge : (3 : ℝ) ≤ x⁻¹ :=
      (le_inv_comm₀ hx_pos (by norm_num : (0 : ℝ) < 3)).mp
        ((min_le_right (δ / 2) (1 / 3)).trans_eq (one_div 3))
    linarith [hxinv_V.2]

/-- **Sharpness counterexample for Still Lemma 5.2 (failure of strict feasibility)**: for the
explicit continuous function `g (x, u) = max 0 (-u) + max 0 (u - 2) + x ^ 2 * max 0 (1 - u)` on
`ℝ × ℝ`, every slice `u ↦ g (x, u)` is convex, the sublevel set `{u | g (x, u) ≤ 0}` equals
`[0, 2]` at `x = 0` and `[1, 2]` for `x ≠ 0` (hence is compact, convex, and has nonempty interior
at every `x ∈ ℝ`), yet `x ↦ {u | g (x, u) ≤ 0}` fails lower hemicontinuity at `0` because
strict feasibility fails at `0`. -/
theorem exists_convex_compact_nonemptyInterior_not_lowerHemicontinuousAt :
    ∃ g : ℝ × ℝ → ℝ,
      Continuous g ∧
      (∀ x : ℝ, ConvexOn ℝ Set.univ (fun u ↦ g (x, u))) ∧
      {u | g (0, u) ≤ 0} = Set.Icc 0 2 ∧
      (∀ x : ℝ, x ≠ 0 → {u | g (x, u) ≤ 0} = Set.Icc 1 2) ∧
      (∀ x : ℝ, IsCompact {u | g (x, u) ≤ 0} ∧ Convex ℝ {u | g (x, u) ≤ 0} ∧
        (interior {u | g (x, u) ≤ 0}).Nonempty) ∧
      ¬ LowerHemicontinuousAt (fun x ↦ {u | g (x, u) ≤ 0}) 0 := by
  let g : ℝ × ℝ → ℝ := fun p ↦ max 0 (-p.2) + max 0 (p.2 - 2) + p.1 ^ 2 * max 0 (1 - p.2)
  have hg_cont : Continuous g := by fun_prop
  have hg_conv : ∀ x : ℝ, ConvexOn ℝ Set.univ (fun u ↦ g (x, u)) := by
    intro x
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, g]
    have h1 : max 0 (-(a * u + b * v)) ≤ a * max 0 (-u) + b * max 0 (-v) := by
      rw [max_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [le_max_right (0 : ℝ) (-u), le_max_right (0 : ℝ) (-v)]
    have h2 : max 0 (a * u + b * v - 2) ≤ a * max 0 (u - 2) + b * max 0 (v - 2) := by
      rw [max_le_iff]
      refine ⟨by positivity, ?_⟩
      have heq : a * u + b * v - 2 = a * (u - 2) + b * (v - 2) := by
        calc
          a * u + b * v - 2 = a * u + b * v - 2 * (a + b) := by rw [hab, mul_one]
          _ = a * (u - 2) + b * (v - 2) := by ring
      rw [heq]
      nlinarith [le_max_right (0 : ℝ) (u - 2), le_max_right (0 : ℝ) (v - 2)]
    have h3 : max 0 (1 - (a * u + b * v)) ≤ a * max 0 (1 - u) + b * max 0 (1 - v) := by
      rw [max_le_iff]
      refine ⟨by positivity, ?_⟩
      have heq : 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) := by
        calc
          1 - (a * u + b * v) = (a + b) - (a * u + b * v) := by rw [hab]
          _ = a * (1 - u) + b * (1 - v) := by ring
      rw [heq]
      nlinarith [le_max_right (0 : ℝ) (1 - u), le_max_right (0 : ℝ) (1 - v)]
    have h3' : x ^ 2 * max 0 (1 - (a * u + b * v)) ≤
        a * (x ^ 2 * max 0 (1 - u)) + b * (x ^ 2 * max 0 (1 - v)) := by
      have hm := mul_le_mul_of_nonneg_left h3 (sq_nonneg x)
      linarith
    linarith
  have hset0 : {u | g (0, u) ≤ 0} = Set.Icc 0 2 := by
    ext u
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
      mem_ofPred_eq, mem_Icc]
    constructor <;> intro h
    · constructor <;> linarith [le_max_right (0 : ℝ) (-u), le_max_right (0 : ℝ) (u - 2),
        le_max_left (0 : ℝ) (-u), le_max_left (0 : ℝ) (u - 2)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      norm_num
  have hset_ne : ∀ x : ℝ, x ≠ 0 → {u | g (x, u) ≤ 0} = Set.Icc 1 2 := by
    intro x hx
    ext u
    simp only [g, mem_ofPred_eq, mem_Icc]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hm1 : 0 ≤ max (0 : ℝ) (-u) := le_max_left _ _
    have hm2 : 0 ≤ max (0 : ℝ) (u - 2) := le_max_left _ _
    have hm3 : 0 ≤ max (0 : ℝ) (1 - u) := le_max_left _ _
    have hprod : 0 ≤ x ^ 2 * max (0 : ℝ) (1 - u) := mul_nonneg hx2.le hm3
    constructor <;> intro h
    · have h2 : max (0 : ℝ) (u - 2) ≤ 0 := by linarith
      have h3 : x ^ 2 * max (0 : ℝ) (1 - u) ≤ 0 := by linarith
      have h3' : max (0 : ℝ) (1 - u) ≤ 0 := nonpos_of_mul_nonpos_right h3 hx2
      constructor <;> linarith [le_max_right (0 : ℝ) (1 - u), le_max_right (0 : ℝ) (u - 2)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      norm_num
  have hgeom : ∀ x : ℝ, IsCompact {u | g (x, u) ≤ 0} ∧ Convex ℝ {u | g (x, u) ≤ 0} ∧
      (interior {u | g (x, u) ≤ 0}).Nonempty := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [hset0]
      exact ⟨isCompact_Icc, convex_Icc 0 2, ⟨1, by rw [interior_Icc]; norm_num⟩⟩
    · rw [hset_ne x hx]
      exact ⟨isCompact_Icc, convex_Icc 1 2, ⟨3 / 2, by rw [interior_Icc]; norm_num⟩⟩
  refine ⟨g, hg_cont, hg_conv, hset0, hset_ne, hgeom, fun hlhc ↦ ?_⟩
  have hmeet : ({u | g (0, u) ≤ 0} ∩ Set.Iio (1 / 2 : ℝ)).Nonempty := by
    rw [hset0]
    exact ⟨0, ⟨le_rfl, by norm_num⟩, by norm_num⟩
  have hev := lowerHemicontinuousAt_iff.mp hlhc (Set.Iio (1 / 2)) isOpen_Iio hmeet
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdx : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  obtain ⟨u, hu_sub, hu_lt⟩ := hball hdx
  have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ_pos)
  rw [hset_ne (δ / 2) hx0] at hu_sub
  linarith [hu_sub.1, Set.mem_Iio.mp hu_lt]

/-- **Connectedness sharpness counterexample for locally convex intersections**: on `ℝ²`, two
lower hemicontinuous, uniformly locally convex correspondences `U₁` and `U₂` whose intersection at
`0` has nonempty interior (`closedBall 0 1 ∪ {![10, 0]}`) can fail lower hemicontinuity of
`x ↦ U₁ x ∩ U₂ x` at `0` when `U₁ 0 ∩ U₂ 0` is disconnected. -/
theorem exists_locallyConvex_disconnected_inter_not_lowerHemicontinuousAt :
    ∃ U₁ U₂ : ℝ → Set (Fin 2 → ℝ),
      LowerHemicontinuousAt U₁ 0 ∧
      LowerHemicontinuousAt U₂ 0 ∧
      IsLocallyConvexWithinAt U₁ Set.univ 0 ∧
      IsLocallyConvexWithinAt U₂ Set.univ 0 ∧
      (interior (U₁ 0 ∩ U₂ 0)).Nonempty ∧
      ¬ LowerHemicontinuousAt (fun x ↦ U₁ x ∩ U₂ x) 0 := by
  let B : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
  let p₁ : ℝ → (Fin 2 → ℝ) := fun x ↦ ![10, x]
  let p₂ : ℝ → (Fin 2 → ℝ) := fun x ↦ ![10, -x]
  let U₁ : ℝ → Set (Fin 2 → ℝ) := fun x ↦ B ∪ {p₁ x}
  let U₂ : ℝ → Set (Fin 2 → ℝ) := fun x ↦ B ∪ {p₂ x}
  have hp₁_cont : Continuous p₁ := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hp₂_cont : Continuous p₂ := by
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact continuous_const
    · exact continuous_neg
  have h_lhc_union : ∀ (p : ℝ → Fin 2 → ℝ), Continuous p →
      LowerHemicontinuousAt (fun x ↦ B ∪ {p x}) 0 := by
    intro p hp
    rw [lowerHemicontinuousAt_iff]
    intro V hV ⟨y, hyU, hyV⟩
    rcases hyU with hyB | hyp
    · exact (lowerHemicontinuousAt_iff.mp LowerHemicontinuousAt.const V hV ⟨y, hyB, hyV⟩).mono
        fun x ⟨z, hzB, hzV⟩ ↦ ⟨z, Or.inl hzB, hzV⟩
    · exact (lowerHemicontinuousAt_iff.mp hp.continuousAt.lowerHemicontinuousAt V hV
        ⟨y, hyp, hyV⟩).mono fun x ⟨z, hzp, hzV⟩ ↦ ⟨z, Or.inr hzp, hzV⟩
  have h_far : ∀ (p : ℝ → Fin 2 → ℝ), (∀ x, (p x) 0 = 10) →
      ∀ x : ℝ, ∀ y ∈ B, 9 ≤ dist (p x) y := by
    intro p hp0 x y hyB
    have hle : ‖y‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hyB
    have hy0 : |y 0| ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hle 0
    have hcoord : |(p x - y) 0| ≤ ‖p x - y‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (p x - y))).mp le_rfl 0
    rw [dist_eq_norm]
    simp only [Pi.sub_apply, hp0 x] at hcoord
    linarith [le_abs_self (10 - y 0), abs_le.mp hy0]
  have h_lc_union : ∀ (p : ℝ → Fin 2 → ℝ), Continuous p → (∀ x, (p x) 0 = 10) →
      IsLocallyConvexWithinAt (fun x ↦ B ∪ {p x}) Set.univ 0 := by
    intro p hp hp0 y hy
    rcases hy with hyB | hyp
    · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun x ↦ ?_⟩
      have heq : (B ∪ {p x}) ∩ Metric.ball y 1 = B ∩ Metric.ball y 1 := by
        ext z
        simp only [mem_inter_iff, mem_union, mem_singleton_iff]
        refine ⟨fun ⟨hz, hzb⟩ ↦ ⟨hz.elim id fun hzp ↦ ?_, hzb⟩, fun ⟨hzB, hzb⟩ ↦ ⟨Or.inl hzB, hzb⟩⟩
        exfalso
        linarith [h_far p hp0 x y hyB, hzp ▸ Metric.mem_ball.mp hzb]
      rw [heq]
      exact (convex_closedBall (0 : Fin 2 → ℝ) 1).inter (convex_ball y 1)
    · rw [mem_singleton_iff] at hyp
      subst hyp
      refine ⟨1, zero_lt_one, ?_⟩
      have hev : ∀ᶠ x in 𝓝[Set.univ] (0 : ℝ), p x ∈ Metric.ball (p 0) 1 := by
        rw [nhdsWithin_univ]
        exact hp.continuousAt.eventually (Metric.ball_mem_nhds (p 0) zero_lt_one)
      filter_upwards [hev] with x hx_ball
      have heq : (B ∪ {p x}) ∩ Metric.ball (p 0) 1 = {p x} := by
        ext z
        simp only [mem_inter_iff, mem_union, mem_singleton_iff]
        refine ⟨fun ⟨hz, hzb⟩ ↦ hz.elim (fun hzB ↦ ?_) id, fun hzp ↦ ⟨Or.inr hzp, hzp ▸ hx_ball⟩⟩
        exfalso
        have h1 : dist (p 0) z < 1 := by simpa [dist_comm] using Metric.mem_ball.mp hzb
        linarith [h_far p hp0 0 z hzB]
      rw [heq]
      exact convex_singleton (p x)
  have hB_sub : Metric.ball (0 : Fin 2 → ℝ) 1 ⊆ U₁ 0 ∩ U₂ 0 := fun z hz ↦
    ⟨Or.inl (Metric.ball_subset_closedBall hz), Or.inl (Metric.ball_subset_closedBall hz)⟩
  have h0_int : (0 : Fin 2 → ℝ) ∈ interior (Metric.ball (0 : Fin 2 → ℝ) 1) := by
    rw [(Metric.isOpen_ball (x := (0 : Fin 2 → ℝ)) (ε := 1)).interior_eq]
    exact Metric.mem_ball_self zero_lt_one
  have hint : (interior (U₁ 0 ∩ U₂ 0)).Nonempty :=
    ⟨0, interior_mono hB_sub h0_int⟩
  refine ⟨U₁, U₂, h_lhc_union p₁ hp₁_cont, h_lhc_union p₂ hp₂_cont,
    h_lc_union p₁ hp₁_cont (fun _ ↦ rfl), h_lc_union p₂ hp₂_cont (fun _ ↦ rfl),
    hint, fun hlhc ↦ ?_⟩
  have hp0_eq : p₁ 0 = p₂ 0 := by ext i; fin_cases i <;> simp [p₁, p₂]
  have hmeet : ((U₁ 0 ∩ U₂ 0) ∩ Metric.ball (p₁ 0) (1 / 2)).Nonempty :=
    ⟨p₁ 0, ⟨Or.inr rfl, Or.inr hp0_eq⟩, Metric.mem_ball_self (by norm_num)⟩
  have hev :=
    lowerHemicontinuousAt_iff.mp hlhc (Metric.ball (p₁ 0) (1 / 2)) Metric.isOpen_ball hmeet
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hdx : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  obtain ⟨z, ⟨hz₁, hz₂⟩, hzb⟩ := hball hdx
  have hx0 : δ / 2 ≠ 0 := ne_of_gt (half_pos hδ_pos)
  have hhalf : dist (p₁ 0) z < 1 / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hzb
  rcases hz₁ with hzB | hzp₁
  · linarith [h_far p₁ (fun _ ↦ rfl) 0 z hzB]
  · rcases hz₂ with hzB | hzp₂
    · linarith [h_far p₁ (fun _ ↦ rfl) 0 z hzB]
    · have h12 : p₁ (δ / 2) = p₂ (δ / 2) := hzp₁.symm.trans hzp₂
      have hcoord := congrArg (fun v : Fin 2 → ℝ ↦ v 1) h12
      simp only [p₁, p₂, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hcoord
      linarith

end SharpnessCounterexamples

end ParametricInequalities

end PaperLib.SetValued
