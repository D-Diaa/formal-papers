module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAnalytic.Semianalytic.Manifold

/-!
# Real-Analytic Sets in Normed Spaces and Manifolds

A subset `s` of a real normed space `E` is *real-analytic at* `x ∈ E` (`TauCeti.RealAnalyticAt s x`)
if on some neighborhood `U ∈ 𝓝 x` it agrees inside `U` with the simultaneous zero locus of finitely
many scalar functions `f₁, …, fₘ : E → ℝ` real-analytic on `U`. Over `ℝ`, summing squares reduces
any finite system to a single nonnegative real-analytic equation on `U`. Testing every ambient point
defines global real-analytic sets (`TauCeti.IsRealAnalyticSet`), which are closed in `E` and obey
the preconnected identity dichotomy (`U ⊆ s` or `interior s ∩ U = ∅`).

On charted spaces modeled on `(E, H, I)`, `TauCeti.MRealAnalyticAt` and `TauCeti.IsMRealAnalyticSet`
test real-analyticity in preferred extended charts, enjoying closedness, finite lattice stability,
locally finite union stability, and semianalyticity unconditionally, plus maximal-`C^ω`-atlas
invariance, openness of local loci, and `C^ω` pullback functoriality when `I` is boundaryless.

## Main declarations

* `TauCeti.RealAnalyticAt`, `TauCeti.IsRealAnalyticSet`, `TauCeti.MRealAnalyticAt`,
  `TauCeti.IsMRealAnalyticSet`: local and global real-analytic sets in normed spaces and manifolds.
* `TauCeti.realAnalyticAt_iff_exists_nonneg_eq_zero`, `TauCeti.realAnalyticAt_iff_exists_eq_zero`,
  `TauCeti.realAnalyticAt_iff_eventuallyEq_setOf_eq_zero`: single-equation and germ normal forms.
* `TauCeti.isOpen_setOf_semianalyticAt`, `TauCeti.isOpen_setOf_realAnalyticAt`,
  `TauCeti.isOpen_setOf_mSemianalyticAt`, `TauCeti.isOpen_setOf_mRealAnalyticAt`: openness of local
  semianalyticity and real-analyticity loci.
* `TauCeti.IsRealAnalyticSet.isClosed`, `TauCeti.isRealAnalyticSet_iff_isClosed_and_forall_mem`,
  `TauCeti.IsMRealAnalyticSet.isClosed`, `TauCeti.isMRealAnalyticSet_iff_isClosed_and_forall_mem`:
  topological closedness and intrinsic characterizations.
* `TauCeti.IsAnalyticSubmanifold.realAnalyticAt`,
  `TauCeti.IsAnalyticSubmanifold.isRealAnalyticSet_iff_isClosed`,
  `AnalyticOnNhd.isRealAnalyticSet_graphOn_univ`, `TauCeti.isRealAnalyticSet_sphere`: real-analytic
  submanifolds of `ℝⁿ`, global analytic graphs, and inner-product spheres.
* `TauCeti.subset_or_interior_inter_eq_empty_of_realAnalyticAt`,
  `TauCeti.IsRealAnalyticSet.eq_univ_or_interior_eq_empty`,
  `TauCeti.IsRealAnalyticSet.eq_univ_or_isNowhereDense`,
  `TauCeti.IsRealAnalyticSet.dense_compl_of_ne_univ`: identity dichotomy and nowhere-density.
-/

public section

open Filter IsManifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Normed-space real-analytic sets, single-equation reduction, and openness -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `s ⊆ E` is *real-analytic at* `x ∈ E` if on some `U ∈ 𝓝 x` it agrees inside `U` with
the common zero locus of finitely many scalar functions `f₁, …, fₘ : E → ℝ` real-analytic on `U`. -/
def RealAnalyticAt (s : Set E) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : Fin m → E → ℝ),
    (∀ i, AnalyticOnNhd ℝ (f i) U) ∧ s ∩ U = {y | ∀ i, f i y = 0} ∩ U

/-- Explicit neighborhood-and-system characterization of `RealAnalyticAt`. -/
theorem realAnalyticAt_def {s : Set E} {x : E} :
    RealAnalyticAt s x ↔
      ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : Fin m → E → ℝ),
        (∀ i, AnalyticOnNhd ℝ (f i) U) ∧ s ∩ U = {y | ∀ i, f i y = 0} ∩ U := Iff.rfl

/-- A subset `s ⊆ E` is a *real-analytic set* if it is real-analytic at every ambient point `x`. -/
def IsRealAnalyticSet (s : Set E) : Prop := ∀ x, RealAnalyticAt s x

/-- Pointwise equivalence for `IsRealAnalyticSet`. -/
@[grind =]
theorem isRealAnalyticSet_iff {s : Set E} :
    IsRealAnalyticSet s ↔ ∀ x, RealAnalyticAt s x := Iff.rfl

/-- Every real-analytic set is real-analytic at each point of `E`. -/
theorem IsRealAnalyticSet.realAnalyticAt {s : Set E} (hs : IsRealAnalyticSet s) (x : E) :
    RealAnalyticAt s x := hs x

/-- Shrinking invariance: a local zero-locus presentation refines inside any `V ∈ 𝓝 x`. -/
theorem RealAnalyticAt.exists_subset {s V : Set E} {x : E} (hs : RealAnalyticAt s x)
    (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ ∃ (m : ℕ) (f : Fin m → E → ℝ),
      (∀ i, AnalyticOnNhd ℝ (f i) U) ∧ s ∩ U = {y | ∀ i, f i y = 0} ∩ U := by
  obtain ⟨U, hU, m, f, hf, hst⟩ := hs
  refine ⟨U ∩ V, inter_mem hU hV, inter_subset_right, m, f,
    fun i ↦ (hf i).mono inter_subset_left, ?_⟩
  rw [← inter_assoc, hst, inter_assoc]

/-- Sum-of-squares normal form: `s ⊆ E` is real-analytic at `x` iff it is locally cut out on some
`U ∈ 𝓝 x` by a single nonnegative scalar function `g : E → ℝ` real-analytic on `U`. -/
theorem realAnalyticAt_iff_exists_nonneg_eq_zero {s : Set E} {x : E} :
    RealAnalyticAt s x ↔
      ∃ U ∈ 𝓝 x, ∃ g : E → ℝ,
        AnalyticOnNhd ℝ g U ∧ (∀ y, 0 ≤ g y) ∧ s ∩ U = {y | g y = 0} ∩ U := by
  refine ⟨fun ⟨U, hU, m, f, hf, hst⟩ ↦ ?_, fun ⟨U, hU, g, hg, _, hst⟩ ↦ ?_⟩
  · refine ⟨U, hU, fun y ↦ ∑ i, f i y ^ 2,
      Finset.analyticOnNhd_fun_sum _ fun i _ ↦ (hf i).pow 2,
      fun y ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i y), ?_⟩
    rw [hst]
    congr 1
    ext y
    simp only [mem_ofPred_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (f i y),
      Finset.mem_univ, sq_eq_zero_iff, true_implies]
  · exact ⟨U, hU, 1, fun _ ↦ g, fun _ ↦ hg, by simpa only [Fin.forall_fin_one] using hst⟩

/-- Single-equation characterization: `s ⊆ E` is real-analytic at `x` iff on some `U ∈ 𝓝 x` it
agrees inside `U` with `{y | g y = 0}` for a scalar function `g : E → ℝ` real-analytic on `U`. -/
theorem realAnalyticAt_iff_exists_eq_zero {s : Set E} {x : E} :
    RealAnalyticAt s x ↔
      ∃ U ∈ 𝓝 x, ∃ g : E → ℝ, AnalyticOnNhd ℝ g U ∧ s ∩ U = {y | g y = 0} ∩ U :=
  ⟨fun hs ↦
    let ⟨U, hU, g, hg, _, hst⟩ := realAnalyticAt_iff_exists_nonneg_eq_zero.1 hs
    ⟨U, hU, g, hg, hst⟩,
  fun ⟨U, hU, g, hg, hst⟩ ↦
    ⟨U, hU, 1, fun _ ↦ g, fun _ ↦ hg, by simpa only [Fin.forall_fin_one] using hst⟩⟩

/-- Germ characterization: `s ⊆ E` is real-analytic at `x` iff `s` agrees near `x` with
`{y | g y = 0}` for some scalar function `g : E → ℝ` real-analytic at `x`. -/
theorem realAnalyticAt_iff_eventuallyEq_setOf_eq_zero {s : Set E} {x : E} :
    RealAnalyticAt s x ↔ ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ s =ᶠ[𝓝 x] {y | g y = 0} := by
  rw [realAnalyticAt_iff_exists_eq_zero]
  refine ⟨fun ⟨U, hU, g, hg, hst⟩ ↦ ⟨g, hg x (mem_of_mem_nhds hU), eventuallyEqSet_iff.2 ?_⟩,
    fun ⟨g, hg, hsg⟩ ↦ ?_⟩
  · filter_upwards [hU] with y hy
    simpa only [mem_inter_iff, hy, and_true, mem_ofPred_eq] using Set.ext_iff.1 hst y
  · obtain ⟨V, hV, hgV⟩ := hg.exists_mem_nhds_analyticOnNhd
    refine ⟨V ∩ {y | y ∈ s ↔ g y = 0}, inter_mem hV (eventuallyEqSet_iff.1 hsg), g,
      hgV.mono inter_subset_left, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto

/-- The zero locus of a scalar function real-analytic at `x` is real-analytic at `x`. -/
theorem _root_.AnalyticAt.realAnalyticAt_setOf_eq_zero {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) : RealAnalyticAt {y | f y = 0} x :=
  realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2 ⟨f, hf, .of_forall fun _ ↦ Iff.rfl⟩

/-- The zero locus of an entire real-analytic scalar function on `E` is a real-analytic set. -/
theorem _root_.AnalyticOnNhd.isRealAnalyticSet_setOf_eq_zero {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) : IsRealAnalyticSet {x | f x = 0} :=
  fun x ↦ (hf x (mem_univ x)).realAnalyticAt_setOf_eq_zero

/-- Local real-analyticity at `x` depends only on the set germ at `x`. -/
theorem RealAnalyticAt.congr {s s' : Set E} {x : E} (hs : RealAnalyticAt s x)
    (h : s =ᶠ[𝓝 x] s') : RealAnalyticAt s' x := by
  obtain ⟨g, hg, hsg⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  exact realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2 ⟨g, hg, h.symm.trans hsg⟩

/-- Two subsets with the same germ at `x` are simultaneously real-analytic at `x`. -/
theorem realAnalyticAt_congr {s s' : Set E} {x : E} (h : s =ᶠ[𝓝 x] s') :
    RealAnalyticAt s x ↔ RealAnalyticAt s' x :=
  ⟨fun hs ↦ hs.congr h, fun hs ↦ hs.congr h.symm⟩

/-- Semianalyticity at `x ∈ E` propagates to a neighborhood of `x`. -/
theorem SemianalyticAt.eventually {s : Set E} {x : E} (hs : SemianalyticAt s x) :
    ∀ᶠ z in 𝓝 x, SemianalyticAt s z := by
  obtain ⟨U, hU, t, ht, hst⟩ := semianalyticAt_def.1 hs
  filter_upwards [interior_mem_nhds.2 hU] with z hz
  refine semianalyticAt_def.2
    ⟨interior U, isOpen_interior.mem_nhds hz, t, ht.mono interior_subset, ?_⟩
  rw [← inter_eq_self_of_subset_right interior_subset, ← inter_assoc, hst, inter_assoc]

/-- The set of points at which `s ⊆ E` is semianalytic is open in `E`. -/
theorem isOpen_setOf_semianalyticAt {s : Set E} : IsOpen {x : E | SemianalyticAt s x} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually

/-- Real-analyticity at `x ∈ E` propagates to a neighborhood of `x`. -/
theorem RealAnalyticAt.eventually {s : Set E} {x : E} (hs : RealAnalyticAt s x) :
    ∀ᶠ z in 𝓝 x, RealAnalyticAt s z := by
  obtain ⟨U, hU, g, hg, hst⟩ := realAnalyticAt_iff_exists_eq_zero.1 hs
  filter_upwards [interior_mem_nhds.2 hU] with z hz
  refine realAnalyticAt_iff_exists_eq_zero.2
    ⟨interior U, isOpen_interior.mem_nhds hz, g, hg.mono interior_subset, ?_⟩
  rw [← inter_eq_self_of_subset_right interior_subset, ← inter_assoc, hst, inter_assoc]

/-- The set of points at which `s ⊆ E` is real-analytic is open in `E`. -/
theorem isOpen_setOf_realAnalyticAt {s : Set E} : IsOpen {x : E | RealAnalyticAt s x} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually

/-! ### Closedness, lattice operations, products, preimages, and semianalytic bridge in `E` -/

/-- The empty subset of `E` is real-analytic at every point. -/
@[simp]
theorem realAnalyticAt_empty {x : E} : RealAnalyticAt (∅ : Set E) x := by
  simpa using (analyticAt_const (v := (1 : ℝ))).realAnalyticAt_setOf_eq_zero

/-- The whole space `E` is real-analytic at every point. -/
@[simp]
theorem realAnalyticAt_univ {x : E} : RealAnalyticAt (univ : Set E) x := by
  simpa using (analyticAt_const (v := (0 : ℝ))).realAnalyticAt_setOf_eq_zero

/-- The empty subset of `E` is a global real-analytic set. -/
@[simp]
theorem isRealAnalyticSet_empty : IsRealAnalyticSet (∅ : Set E) := fun _ ↦ realAnalyticAt_empty

/-- The whole normed space `E` is a global real-analytic set. -/
@[simp]
theorem isRealAnalyticSet_univ : IsRealAnalyticSet (univ : Set E) := fun _ ↦ realAnalyticAt_univ

/-- Every global real-analytic subset of a real normed space is closed. -/
theorem IsRealAnalyticSet.isClosed {s : Set E} (hs : IsRealAnalyticSet s) : IsClosed s := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨g, hg, hsg⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 (hs x)
  have hgx : g x ≠ 0 := fun h0 ↦ hx ((mem_of_mem_nhds (eventuallyEqSet_iff.1 hsg)).2 h0)
  filter_upwards [eventuallyEqSet_iff.1 hsg, hg.continuousAt.eventually_ne hgx] with y hy hyg
  exact fun hys ↦ hyg (hy.1 hys)

/-- Intrinsic characterization: `s ⊆ E` is a global real-analytic set iff `s` is closed in `E` and
real-analytic at every point of `s`. -/
theorem isRealAnalyticSet_iff_isClosed_and_forall_mem {s : Set E} :
    IsRealAnalyticSet s ↔ IsClosed s ∧ ∀ x ∈ s, RealAnalyticAt s x := by
  refine ⟨fun hs ↦ ⟨hs.isClosed, fun x _ ↦ hs x⟩, fun ⟨hcl, hs⟩ x ↦ ?_⟩
  by_cases hx : x ∈ s
  · exact hs x hx
  · refine realAnalyticAt_empty.congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    exact ⟨False.elim, fun hys ↦ hy hys⟩

/-- The union of two sets real-analytic at `x` is real-analytic at `x`. -/
theorem RealAnalyticAt.union {s s' : Set E} {x : E} (hs : RealAnalyticAt s x)
    (hs' : RealAnalyticAt s' x) : RealAnalyticAt (s ∪ s') x := by
  obtain ⟨g, hg, hsg⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  obtain ⟨g', hg', hsg'⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs'
  refine realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2
    ⟨fun y ↦ g y * g' y, hg.mul hg', eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [eventuallyEqSet_iff.1 hsg, eventuallyEqSet_iff.1 hsg'] with y hy hy'
  simp only [mem_union, mul_eq_zero, hy, hy']

/-- The intersection of two sets real-analytic at `x` is real-analytic at `x`. -/
theorem RealAnalyticAt.inter {s s' : Set E} {x : E} (hs : RealAnalyticAt s x)
    (hs' : RealAnalyticAt s' x) : RealAnalyticAt (s ∩ s') x := by
  obtain ⟨g, hg, hsg⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  obtain ⟨g', hg', hsg'⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs'
  refine realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2
    ⟨fun y ↦ g y ^ 2 + g' y ^ 2, (hg.pow 2).add (hg'.pow 2), eventuallyEqSet_iff.2 ?_⟩
  filter_upwards [eventuallyEqSet_iff.1 hsg, eventuallyEqSet_iff.1 hsg'] with y hy hy'
  simp only [mem_inter_iff, hy, hy']
  exact ⟨fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂],
    fun h ↦ ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (g y), sq_nonneg (g' y)]),
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (g y), sq_nonneg (g' y)])⟩⟩

/-- A finite set-indexed union of sets real-analytic at `x` is real-analytic at `x`. -/
theorem RealAnalyticAt.biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E} {x : E}
    (hs : ∀ i ∈ I, RealAnalyticAt (s i) x) : RealAnalyticAt (⋃ i ∈ I, s i) x := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    rw [biUnion_insert]
    exact (hs _ (mem_insert _ _)).union (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- A finite set-indexed intersection of sets real-analytic at `x` is real-analytic at `x`. -/
theorem RealAnalyticAt.biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E} {x : E}
    (hs : ∀ i ∈ I, RealAnalyticAt (s i) x) : RealAnalyticAt (⋂ i ∈ I, s i) x := by
  induction I, hI using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    rw [biInter_insert]
    exact (hs _ (mem_insert _ _)).inter (ih fun i hi ↦ hs i (mem_insert_of_mem _ hi))

/-- A finite indexed union of sets real-analytic at `x` is real-analytic at `x`. -/
theorem RealAnalyticAt.iUnion {ι : Type*} [Finite ι] {s : ι → Set E} {x : E}
    (hs : ∀ i, RealAnalyticAt (s i) x) : RealAnalyticAt (⋃ i, s i) x := by
  simpa using RealAnalyticAt.biUnion finite_univ fun i _ ↦ hs i

/-- A finite indexed intersection of sets real-analytic at `x` is real-analytic at `x`. -/
theorem RealAnalyticAt.iInter {ι : Type*} [Finite ι] {s : ι → Set E} {x : E}
    (hs : ∀ i, RealAnalyticAt (s i) x) : RealAnalyticAt (⋂ i, s i) x := by
  simpa using RealAnalyticAt.biInter finite_univ fun i _ ↦ hs i

namespace IsRealAnalyticSet

variable {s s' : Set E}

/-- The union of two global real-analytic sets is a real-analytic set. -/
protected theorem union (hs : IsRealAnalyticSet s) (hs' : IsRealAnalyticSet s') :
    IsRealAnalyticSet (s ∪ s') := fun x ↦ (hs x).union (hs' x)

/-- The intersection of two global real-analytic sets is a real-analytic set. -/
protected theorem inter (hs : IsRealAnalyticSet s) (hs' : IsRealAnalyticSet s') :
    IsRealAnalyticSet (s ∩ s') := fun x ↦ (hs x).inter (hs' x)

/-- A finite set-indexed union of global real-analytic sets is a real-analytic set. -/
protected theorem biUnion {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E}
    (hs : ∀ i ∈ I, IsRealAnalyticSet (s i)) : IsRealAnalyticSet (⋃ i ∈ I, s i) :=
  fun x ↦ .biUnion hI fun i hi ↦ hs i hi x

/-- A finite set-indexed intersection of global real-analytic sets is a real-analytic set. -/
protected theorem biInter {ι : Type*} {I : Set ι} (hI : I.Finite) {s : ι → Set E}
    (hs : ∀ i ∈ I, IsRealAnalyticSet (s i)) : IsRealAnalyticSet (⋂ i ∈ I, s i) :=
  fun x ↦ .biInter hI fun i hi ↦ hs i hi x

/-- A finite indexed union of global real-analytic sets is a real-analytic set. -/
protected theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsRealAnalyticSet (s i)) : IsRealAnalyticSet (⋃ i, s i) :=
  fun x ↦ .iUnion fun i ↦ hs i x

/-- A finite indexed intersection of global real-analytic sets is a real-analytic set. -/
protected theorem iInter {ι : Type*} [Finite ι] {s : ι → Set E}
    (hs : ∀ i, IsRealAnalyticSet (s i)) : IsRealAnalyticSet (⋂ i, s i) :=
  fun x ↦ .iInter fun i ↦ hs i x

end IsRealAnalyticSet

/-- The union of any locally finite family of real-analytic sets in `E` is a real-analytic set. -/
theorem _root_.LocallyFinite.isRealAnalyticSet_iUnion {ι : Type*} {s : ι → Set E}
    (hfin : LocallyFinite s) (hs : ∀ i, IsRealAnalyticSet (s i)) :
    IsRealAnalyticSet (⋃ i, s i) := by
  intro x
  obtain ⟨V, hV, hI⟩ := hfin x
  refine (RealAnalyticAt.biUnion hI fun i _ ↦ hs i x).congr ?_
  filter_upwards [hV] with y hy
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hyi⟩ ↦ ⟨i, hyi⟩, fun ⟨i, hyi⟩ ↦ ⟨i, ⟨y, hyi, hy⟩, hyi⟩⟩

/-- Every subset of `E` real-analytic at `x` is semianalytic at `x`. -/
theorem RealAnalyticAt.semianalyticAt {s : Set E} {x : E} (hs : RealAnalyticAt s x) :
    SemianalyticAt s x := by
  obtain ⟨g, hg, hsg⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  exact hg.semianalyticAt_setOf_eq_zero.congr hsg.symm

/-- Every global real-analytic subset of `E` is semianalytic. -/
theorem IsRealAnalyticSet.isSemianalytic {s : Set E} (hs : IsRealAnalyticSet s) :
    IsSemianalytic s := isSemianalytic_iff.2 fun x ↦ (hs x).semianalyticAt

section TwoNormedSpaces

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Preimage functoriality: if `g : E → F` is real-analytic at `x` and `s ⊆ F` is real-analytic at
`g x`, then `g ⁻¹' s` is real-analytic at `x`. -/
theorem RealAnalyticAt.preimage {s : Set F} {g : E → F} {x : E}
    (hs : RealAnalyticAt s (g x)) (hg : AnalyticAt ℝ g x) : RealAnalyticAt (g ⁻¹' s) x := by
  obtain ⟨f, hf, hsf⟩ := realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 hs
  exact realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.2
    ⟨f ∘ g, hf.comp hg, hg.continuousAt.tendsto.eventually hsf⟩

/-- Preimage functoriality on neighborhoods `W ∈ 𝓝 x`. -/
theorem RealAnalyticAt.preimage_of_analyticOnNhd {s : Set F} {g : E → F} {W : Set E} {x : E}
    (hs : RealAnalyticAt s (g x)) (hW : W ∈ 𝓝 x) (hg : AnalyticOnNhd ℝ g W) :
    RealAnalyticAt (g ⁻¹' s) x := hs.preimage (hg x (mem_of_mem_nhds hW))

/-- Global preimage functoriality under entire real-analytic maps `g : E → F`. -/
protected theorem IsRealAnalyticSet.preimage {s : Set F} (hs : IsRealAnalyticSet s) {g : E → F}
    (hg : AnalyticOnNhd ℝ g univ) : IsRealAnalyticSet (g ⁻¹' s) :=
  fun x ↦ (hs (g x)).preimage_of_analyticOnNhd univ_mem hg

/-- Local analytic isomorphism invariance for a partial equivalence `e` with `e.source ∈ 𝓝 x`. -/
theorem _root_.PartialEquiv.realAnalyticAt_preimage_symm_iff {s : Set E} {x : E}
    (e : PartialEquiv E F) (hx : e.source ∈ 𝓝 x) (he : AnalyticAt ℝ e x)
    (he' : AnalyticAt ℝ e.symm (e x)) :
    RealAnalyticAt (e.symm ⁻¹' s) (e x) ↔ RealAnalyticAt s x := by
  have hxx : e.symm (e x) = x := e.left_inv (mem_of_mem_nhds hx)
  refine ⟨fun hs ↦ (hs.preimage he).congr ?_, fun hs ↦ .preimage (by rwa [hxx]) he'⟩
  filter_upwards [hx] with y hy
  simp [e.left_inv hy]

/-- Pointwise bijection invariance for `e : E ≃ F` real-analytic at `x` with analytic inverse. -/
theorem _root_.Equiv.realAnalyticAt_image_iff {s : Set E} {x : E} (e : E ≃ F)
    (he : AnalyticAt ℝ e x) (he' : AnalyticAt ℝ e.symm (e x)) :
    RealAnalyticAt (e '' s) (e x) ↔ RealAnalyticAt s x := by
  rw [e.image_eq_preimage_symm]
  exact e.toPartialEquiv.realAnalyticAt_preimage_symm_iff univ_mem he he'

/-- Global analytic isomorphism invariance for `e : E ≃ F` real-analytic in both directions. -/
theorem _root_.Equiv.isRealAnalyticSet_image_iff {s : Set E} (e : E ≃ F)
    (he : AnalyticOnNhd ℝ e univ) (he' : AnalyticOnNhd ℝ e.symm univ) :
    IsRealAnalyticSet (e '' s) ↔ IsRealAnalyticSet s := by
  rw [e.image_eq_preimage_symm]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage he'⟩
  simpa [preimage_preimage] using hs.preimage he

/-- Cartesian products preserve local real-analyticity. -/
theorem RealAnalyticAt.prod {s₁ : Set E} {s₂ : Set F} {x₁ : E} {x₂ : F}
    (hs₁ : RealAnalyticAt s₁ x₁) (hs₂ : RealAnalyticAt s₂ x₂) :
    RealAnalyticAt (s₁ ×ˢ s₂) (x₁, x₂) :=
  (hs₁.preimage analyticAt_fst).inter (hs₂.preimage analyticAt_snd)

/-- Cartesian products of global real-analytic sets are real-analytic sets. -/
protected theorem IsRealAnalyticSet.prod {s₁ : Set E} {s₂ : Set F} (hs₁ : IsRealAnalyticSet s₁)
    (hs₂ : IsRealAnalyticSet s₂) : IsRealAnalyticSet (s₁ ×ˢ s₂) :=
  fun p ↦ (hs₁ p.1).prod (hs₂ p.2)

/-- Right-coordinate slice: if `s ⊆ E × F` is real-analytic at `(x, y)`, so is `Prod.mk x ⁻¹' s`. -/
theorem RealAnalyticAt.preimage_prodMk_left {s : Set (E × F)} {x : E} {y : F}
    (hs : RealAnalyticAt s (x, y)) : RealAnalyticAt (Prod.mk x ⁻¹' s) y :=
  hs.preimage (analyticAt_const.prod analyticAt_id)

/-- Left-coordinate slice: if `s ⊆ E × F` is real-analytic at `(x, y)`, so is `(·, y) ⁻¹' s`. -/
theorem RealAnalyticAt.preimage_prodMk_right {s : Set (E × F)} {x : E} {y : F}
    (hs : RealAnalyticAt s (x, y)) : RealAnalyticAt ((fun x' ↦ (x', y)) ⁻¹' s) x :=
  RealAnalyticAt.preimage (g := fun x' ↦ (x', y)) hs (analyticAt_id.prod analyticAt_const)

/-- Right-coordinate slices `Prod.mk x ⁻¹' s` of global real-analytic sets are real-analytic. -/
theorem IsRealAnalyticSet.preimage_prodMk_left {s : Set (E × F)} (hs : IsRealAnalyticSet s)
    (x : E) : IsRealAnalyticSet (Prod.mk x ⁻¹' s) := fun y ↦ (hs (x, y)).preimage_prodMk_left

/-- Left-coordinate slices `(·, y) ⁻¹' s` of global real-analytic sets are real-analytic. -/
theorem IsRealAnalyticSet.preimage_prodMk_right {s : Set (E × F)} (hs : IsRealAnalyticSet s)
    (y : F) : IsRealAnalyticSet ((fun x ↦ (x, y)) ⁻¹' s) :=
  fun x ↦ (hs (x, y)).preimage_prodMk_right

/-- For nonempty `s₁ ⊆ E` and `s₂ ⊆ F`, `s₁ ×ˢ s₂` is real-analytic iff both `s₁` and `s₂` are. -/
theorem isRealAnalyticSet_prod_iff {s₁ : Set E} {s₂ : Set F} (hs₁ : s₁.Nonempty)
    (hs₂ : s₂.Nonempty) :
    IsRealAnalyticSet (s₁ ×ˢ s₂) ↔ IsRealAnalyticSet s₁ ∧ IsRealAnalyticSet s₂ := by
  rcases hs₁ with ⟨x₁, hx₁⟩
  rcases hs₂ with ⟨x₂, hx₂⟩
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.prod h₂⟩
  · simpa only [mk_preimage_prod_left hx₂] using h.preimage_prodMk_right x₂
  · simpa only [mk_preimage_prod_right hx₁] using h.preimage_prodMk_left x₁

end TwoNormedSpaces

end NormedSpace

/-! ### Manifold real-analytic sets, chart independence, closedness, and functoriality -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A subset `s ⊆ M` is *manifold real-analytic at* `x ∈ M` if `(extChartAt I x).symm ⁻¹' s` is
real-analytic at `extChartAt I x x ∈ E`. -/
def MRealAnalyticAt (s : Set M) (x : M) : Prop :=
  RealAnalyticAt ((extChartAt I x).symm ⁻¹' s) (extChartAt I x x)

/-- Explicit preferred-chart characterization of `MRealAnalyticAt`. -/
theorem mRealAnalyticAt_def {s : Set M} {x : M} :
    MRealAnalyticAt I s x ↔
      RealAnalyticAt ((extChartAt I x).symm ⁻¹' s) (extChartAt I x x) := Iff.rfl

/-- A subset `s ⊆ M` is a *manifold real-analytic set* if it is manifold real-analytic on `M`. -/
def IsMRealAnalyticSet (s : Set M) : Prop := ∀ x, MRealAnalyticAt I s x

variable {I}

/-- Pointwise equivalence for `IsMRealAnalyticSet`. -/
@[grind =]
theorem isMRealAnalyticSet_iff {s : Set M} :
    IsMRealAnalyticSet I s ↔ ∀ x, MRealAnalyticAt I s x := Iff.rfl

/-- Every manifold real-analytic set is manifold real-analytic at each point of `M`. -/
theorem IsMRealAnalyticSet.mRealAnalyticAt {s : Set M} (hs : IsMRealAnalyticSet I s) (x : M) :
    MRealAnalyticAt I s x := hs x

/-- On the model space `E`, `MRealAnalyticAt 𝓘(ℝ, E)` coincides with `RealAnalyticAt`. -/
@[simp, grind =]
theorem mRealAnalyticAt_model_iff {s : Set E} {x : E} :
    MRealAnalyticAt 𝓘(ℝ, E) s x ↔ RealAnalyticAt s x := by simp [mRealAnalyticAt_def]

/-- On the model space `E`, `IsMRealAnalyticSet 𝓘(ℝ, E)` coincides with `IsRealAnalyticSet`. -/
@[simp, grind =]
theorem isMRealAnalyticSet_model_iff {s : Set E} :
    IsMRealAnalyticSet 𝓘(ℝ, E) s ↔ IsRealAnalyticSet s := by
  simp only [isMRealAnalyticSet_iff, isRealAnalyticSet_iff, mRealAnalyticAt_model_iff]

/-- Manifold real-analyticity at `x ∈ M` depends only on the set germ of `s` at `x`. -/
theorem MRealAnalyticAt.congr {s t : Set M} {x : M} (hs : MRealAnalyticAt I s x)
    (hst : s =ᶠ[𝓝 x] t) : MRealAnalyticAt I t x := by
  have hlim : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x).tendsto
  exact ((mRealAnalyticAt_def I).1 hs).congr (hlim.eventually hst)

/-- Germ-equivalent subsets of `M` have the same manifold real-analyticity at `x`. -/
theorem mRealAnalyticAt_congr {s t : Set M} {x : M} (hst : s =ᶠ[𝓝 x] t) :
    MRealAnalyticAt I s x ↔ MRealAnalyticAt I t x :=
  ⟨fun hs ↦ hs.congr hst, fun ht ↦ ht.congr hst.symm⟩

/-- The empty subset of `M` is manifold real-analytic at every point. -/
@[simp]
theorem mRealAnalyticAt_empty {x : M} : MRealAnalyticAt I (∅ : Set M) x := by
  simp [mRealAnalyticAt_def]

/-- The whole charted space `M` is manifold real-analytic at every point. -/
@[simp]
theorem mRealAnalyticAt_univ {x : M} : MRealAnalyticAt I (univ : Set M) x := by
  simp [mRealAnalyticAt_def]

/-- The empty subset of `M` is a global manifold real-analytic set. -/
@[simp]
theorem isMRealAnalyticSet_empty : IsMRealAnalyticSet I (∅ : Set M) := fun _ ↦ mRealAnalyticAt_empty

/-- The whole charted space `M` is a global manifold real-analytic set. -/
@[simp]
theorem isMRealAnalyticSet_univ : IsMRealAnalyticSet I (univ : Set M) :=
  fun _ ↦ mRealAnalyticAt_univ

/-- Every global manifold real-analytic subset of any charted space `M` is closed in `M`. -/
theorem IsMRealAnalyticSet.isClosed {s : Set M} (hs : IsMRealAnalyticSet I s) : IsClosed s := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨g, hg, hsg⟩ :=
    realAnalyticAt_iff_eventuallyEq_setOf_eq_zero.1 ((mRealAnalyticAt_def I).1 (hs x))
  have hgx : g (extChartAt I x x) ≠ 0 := fun h0 ↦ hx <| by
    have hmem : extChartAt I x x ∈ (extChartAt I x).symm ⁻¹' s :=
      (mem_of_mem_nhds (eventuallyEqSet_iff.1 hsg)).2 h0
    simpa only [mem_preimage, extChartAt_to_inv] using hmem
  have hV := (eventuallyEqSet_iff.1 hsg).and (hg.continuousAt.eventually_ne hgx)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).eventually hV] with y hys ⟨hyiff, hyne⟩
  refine fun hy ↦ hyne (hyiff.1 ?_)
  simpa only [mem_preimage, (extChartAt I x).left_inv hys] using hy

/-- Intrinsic characterization on charted spaces: `s ⊆ M` is a global manifold real-analytic set
iff `s` is closed in `M` and manifold real-analytic at every point of `s`. -/
theorem isMRealAnalyticSet_iff_isClosed_and_forall_mem {s : Set M} :
    IsMRealAnalyticSet I s ↔ IsClosed s ∧ ∀ x ∈ s, MRealAnalyticAt I s x := by
  refine ⟨fun hs ↦ ⟨hs.isClosed, fun x _ ↦ hs x⟩, fun ⟨hcl, hs⟩ x ↦ ?_⟩
  by_cases hx : x ∈ s
  · exact hs x hx
  · refine mRealAnalyticAt_empty.congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    exact ⟨False.elim, fun hys ↦ hy hys⟩

namespace MRealAnalyticAt

variable {s t : Set M} {x : M}

/-- Finite unions preserve manifold real-analyticity at a point. -/
theorem union (hs : MRealAnalyticAt I s x) (ht : MRealAnalyticAt I t x) :
    MRealAnalyticAt I (s ∪ t) x :=
  (mRealAnalyticAt_def I).2 <| by
    simpa only [preimage_union] using
      ((mRealAnalyticAt_def I).1 hs).union ((mRealAnalyticAt_def I).1 ht)

/-- Finite intersections preserve manifold real-analyticity at a point. -/
theorem inter (hs : MRealAnalyticAt I s x) (ht : MRealAnalyticAt I t x) :
    MRealAnalyticAt I (s ∩ t) x :=
  (mRealAnalyticAt_def I).2 <| by
    simpa only [preimage_inter] using
      ((mRealAnalyticAt_def I).1 hs).inter ((mRealAnalyticAt_def I).1 ht)

/-- Finite set-indexed unions preserve manifold real-analyticity at a point. -/
protected theorem biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite) {s : ι → Set M}
    (hs : ∀ i ∈ J, MRealAnalyticAt I (s i) x) : MRealAnalyticAt I (⋃ i ∈ J, s i) x := by
  simp only [mRealAnalyticAt_def, preimage_iUnion₂] at hs ⊢
  exact .biUnion hJ hs

/-- Finite set-indexed intersections preserve manifold real-analyticity at a point. -/
protected theorem biInter {ι : Type*} {J : Set ι} (hJ : J.Finite) {s : ι → Set M}
    (hs : ∀ i ∈ J, MRealAnalyticAt I (s i) x) : MRealAnalyticAt I (⋂ i ∈ J, s i) x := by
  simp only [mRealAnalyticAt_def, preimage_iInter₂] at hs ⊢
  exact .biInter hJ hs

/-- Finite indexed unions preserve manifold real-analyticity at a point. -/
protected theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set M}
    (hs : ∀ i, MRealAnalyticAt I (s i) x) : MRealAnalyticAt I (⋃ i, s i) x := by
  simp only [mRealAnalyticAt_def, preimage_iUnion] at hs ⊢
  exact .iUnion hs

/-- Finite indexed intersections preserve manifold real-analyticity at a point. -/
protected theorem iInter {ι : Type*} [Finite ι] {s : ι → Set M}
    (hs : ∀ i, MRealAnalyticAt I (s i) x) : MRealAnalyticAt I (⋂ i, s i) x := by
  simp only [mRealAnalyticAt_def, preimage_iInter] at hs ⊢
  exact .iInter hs

/-- Every subset manifold real-analytic at `x ∈ M` is manifold semianalytic at `x`. -/
theorem mSemianalyticAt (hs : MRealAnalyticAt I s x) : MSemianalyticAt I s x :=
  (mSemianalyticAt_def I).2 ((mRealAnalyticAt_def I).1 hs).semianalyticAt

end MRealAnalyticAt

namespace IsMRealAnalyticSet

variable {s t : Set M}

/-- The union of two manifold real-analytic sets is manifold real-analytic. -/
protected theorem union (hs : IsMRealAnalyticSet I s) (ht : IsMRealAnalyticSet I t) :
    IsMRealAnalyticSet I (s ∪ t) := fun x ↦ (hs x).union (ht x)

/-- The intersection of two manifold real-analytic sets is manifold real-analytic. -/
protected theorem inter (hs : IsMRealAnalyticSet I s) (ht : IsMRealAnalyticSet I t) :
    IsMRealAnalyticSet I (s ∩ t) := fun x ↦ (hs x).inter (ht x)

/-- A finite set-indexed union of manifold real-analytic sets is manifold real-analytic. -/
protected theorem biUnion {ι : Type*} {J : Set ι} (hJ : J.Finite) {s : ι → Set M}
    (hs : ∀ i ∈ J, IsMRealAnalyticSet I (s i)) : IsMRealAnalyticSet I (⋃ i ∈ J, s i) :=
  fun x ↦ .biUnion hJ fun i hi ↦ hs i hi x

/-- A finite set-indexed intersection of manifold real-analytic sets is manifold real-analytic. -/
protected theorem biInter {ι : Type*} {J : Set ι} (hJ : J.Finite) {s : ι → Set M}
    (hs : ∀ i ∈ J, IsMRealAnalyticSet I (s i)) : IsMRealAnalyticSet I (⋂ i ∈ J, s i) :=
  fun x ↦ .biInter hJ fun i hi ↦ hs i hi x

/-- A finite indexed union of manifold real-analytic sets is manifold real-analytic. -/
protected theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set M}
    (hs : ∀ i, IsMRealAnalyticSet I (s i)) : IsMRealAnalyticSet I (⋃ i, s i) :=
  fun x ↦ .iUnion fun i ↦ hs i x

/-- A finite indexed intersection of manifold real-analytic sets is manifold real-analytic. -/
protected theorem iInter {ι : Type*} [Finite ι] {s : ι → Set M}
    (hs : ∀ i, IsMRealAnalyticSet I (s i)) : IsMRealAnalyticSet I (⋂ i, s i) :=
  fun x ↦ .iInter fun i ↦ hs i x

/-- Every global manifold real-analytic set is manifold semianalytic. -/
theorem isMSemianalytic (hs : IsMRealAnalyticSet I s) : IsMSemianalytic I s :=
  isMSemianalytic_iff.2 fun x ↦ (hs x).mSemianalyticAt

end IsMRealAnalyticSet

/-- Locally finite unions of manifold real-analytic sets in `M` are manifold real-analytic. -/
theorem _root_.LocallyFinite.isMRealAnalyticSet_iUnion {ι : Type*} {s : ι → Set M}
    (hfin : LocallyFinite s) (hs : ∀ i, IsMRealAnalyticSet I (s i)) :
    IsMRealAnalyticSet I (⋃ i, s i) := by
  intro x
  obtain ⟨V, hV, hI⟩ := hfin x
  refine (MRealAnalyticAt.biUnion hI fun i _ ↦ hs i x).congr ?_
  filter_upwards [hV] with y hy
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hyi⟩ ↦ ⟨i, hyi⟩, fun ⟨i, hyi⟩ ↦ ⟨i, ⟨y, hyi, hy⟩, hyi⟩⟩

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless charted space, any two charts of the maximal `C^ω` atlas around `x` induce
equivalent local real-analyticity conditions at `x`. -/
theorem _root_.OpenPartialHomeomorph.realAnalyticAt_preimage_extend_symm_iff
    {s : Set M} {x : M} (e e' : OpenPartialHomeomorph M H)
    (he : e ∈ maximalAtlas I ω M) (he' : e' ∈ maximalAtlas I ω M)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    RealAnalyticAt ((e.extend I).symm ⁻¹' s) (e.extend I x) ↔
      RealAnalyticAt ((e'.extend I).symm ⁻¹' s) (e'.extend I x) := by
  have transfer : ∀ (a b : OpenPartialHomeomorph M H),
      a ∈ maximalAtlas I ω M → b ∈ maximalAtlas I ω M →
      x ∈ a.source → x ∈ b.source →
      RealAnalyticAt ((b.extend I).symm ⁻¹' s) (b.extend I x) →
      RealAnalyticAt ((a.extend I).symm ⁻¹' s) (a.extend I x) := by
    intro a b ha hb hxa hxb hs
    let c := I.extendCoordChange a b
    have hmem : a.extend I x ∈ c.source := by
      rw [← a.extend_image_source_inter (I := I) b]
      exact mem_image_of_mem _ ⟨hxa, hxb⟩
    have hc : c (a.extend I x) = b.extend I x := by
      simp only [c, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
        (a.extend I).left_inv (by simpa only [OpenPartialHomeomorph.extend_source] using hxa)]
    have hp := (hc.symm ▸ hs).preimage_of_analyticOnNhd
      (I.isOpen_extendCoordChange_source.mem_nhds hmem)
      (I.analyticOnNhd_extendCoordChange ha hb)
    refine hp.congr ?_
    filter_upwards [I.isOpen_extendCoordChange_source.mem_nhds hmem] with y hy
    simp only [mem_preimage, c, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
    have hby : (a.extend I).symm y ∈ (b.extend I).source := hy.2
    rw [(b.extend I).left_inv hby]
  exact ⟨transfer e' e he' he hx' hx, transfer e e' he he' hx hx'⟩

section AnalyticManifold

variable [IsManifold I ω M]

/-- On a boundaryless `C^ω` manifold, manifold real-analyticity at `x` can be tested in any chart of
the maximal `C^ω` atlas containing `x`. -/
theorem mRealAnalyticAt_iff_of_mem_maximalAtlas {s : Set M} {x : M}
    {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I ω M) (hx : x ∈ e.source) :
    MRealAnalyticAt I s x ↔ RealAnalyticAt ((e.extend I).symm ⁻¹' s) (e.extend I x) :=
  (mRealAnalyticAt_def I).trans <|
    (chartAt H x).realAnalyticAt_preimage_extend_symm_iff e
      (chart_mem_maximalAtlas x) he (mem_chart_source H x) hx

/-- On a boundaryless `C^ω` manifold, `MSemianalyticAt` propagates to a neighborhood of `x`. -/
theorem MSemianalyticAt.eventually {s : Set M} {x : M} (hs : MSemianalyticAt I s x) :
    ∀ᶠ z in 𝓝 x, MSemianalyticAt I s z := by
  have hW := ((mSemianalyticAt_def I).1 hs).eventually
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    (continuousAt_extChartAt (I := I) x).eventually hW] with z hz hzw
  exact (mSemianalyticAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz).2 hzw

/-- On a boundaryless `C^ω` manifold, the locus where `s ⊆ M` is semianalytic is open in `M`. -/
theorem isOpen_setOf_mSemianalyticAt {s : Set M} : IsOpen {x : M | MSemianalyticAt I s x} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually

/-- On a boundaryless `C^ω` manifold, `MRealAnalyticAt` propagates to a neighborhood of `x`. -/
theorem MRealAnalyticAt.eventually {s : Set M} {x : M} (hs : MRealAnalyticAt I s x) :
    ∀ᶠ z in 𝓝 x, MRealAnalyticAt I s z := by
  have hW := ((mRealAnalyticAt_def I).1 hs).eventually
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
    (continuousAt_extChartAt (I := I) x).eventually hW] with z hz hzw
  exact (mRealAnalyticAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz).2 hzw

/-- On a boundaryless `C^ω` manifold, the locus where `s ⊆ M` is real-analytic is open in `M`. -/
theorem isOpen_setOf_mRealAnalyticAt {s : Set M} : IsOpen {x : M | MRealAnalyticAt I s x} :=
  isOpen_iff_eventually.2 fun _ hx ↦ hx.eventually

end AnalyticManifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- Preimages under maps `C^ω` at `x` preserve `MRealAnalyticAt` on boundaryless charted spaces. -/
theorem MRealAnalyticAt.preimage {s : Set M'} {g : M → M'} {x : M}
    (hs : MRealAnalyticAt I' s (g x)) (hg : ContMDiffAt I I' ω g x) :
    MRealAnalyticAt I (g ⁻¹' s) x := by
  let c := writtenInExtChartAt I I' x g
  have hcx : c (extChartAt I x x) = extChartAt I' (g x) (g x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hp := (hcx.symm ▸ (mRealAnalyticAt_def I').1 hs).preimage
    hg.analyticAt_writtenInExtChartAt
  apply (mRealAnalyticAt_def I).2
  refine hp.congr ?_
  have hinv : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x).tendsto
  have htarget := (hg.continuousAt.tendsto.comp hinv) (extChartAt_source_mem_nhds (I := I') (g x))
  filter_upwards [htarget] with y hy
  have hgy : g ((extChartAt I x).symm y) ∈ (extChartAt I' (g x)).source := hy
  simp only [mem_preimage, c, extChartAt_symm_writtenInExtChartAt hgy]

/-- Preimages under `C^ω` maps preserve `IsMRealAnalyticSet` on boundaryless charted spaces. -/
protected theorem IsMRealAnalyticSet.preimage {s : Set M'} (hs : IsMRealAnalyticSet I' s)
    {g : M → M'} (hg : ContMDiff I I' ω g) : IsMRealAnalyticSet I (g ⁻¹' s) :=
  fun x ↦ (hs (g x)).preimage (hg x)

/-- Homeomorphisms `C^ω` at `x` and `e x` preserve and reflect `MRealAnalyticAt`. -/
theorem _root_.Homeomorph.mRealAnalyticAt_image_iff [I'.Boundaryless]
    {s : Set M} {x : M} (e : M ≃ₜ M') (he : ContMDiffAt I I' ω e x)
    (he' : ContMDiffAt I' I ω e.symm (e x)) :
    MRealAnalyticAt I' (e '' s) (e x) ↔ MRealAnalyticAt I s x := by
  rw [e.image_eq_preimage_symm]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simpa [preimage_preimage] using hs.preimage he
  · exact MRealAnalyticAt.preimage (by simpa only [e.symm_apply_apply] using hs) he'

/-- Globally `C^ω` homeomorphisms preserve and reflect `IsMRealAnalyticSet`. -/
theorem _root_.Homeomorph.isMRealAnalyticSet_image_iff [I'.Boundaryless]
    {s : Set M} (e : M ≃ₜ M') (he : ContMDiff I I' ω e) (he' : ContMDiff I' I ω e.symm) :
    IsMRealAnalyticSet I' (e '' s) ↔ IsMRealAnalyticSet I s := by
  rw [e.image_eq_preimage_symm]
  refine ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage he'⟩
  simpa [preimage_preimage] using hs.preimage he

/-- Zero loci of scalar functions `C^ω` at `x` are manifold real-analytic at `x`. -/
theorem _root_.ContMDiffAt.mRealAnalyticAt_setOf_eq_zero {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ω f x) : MRealAnalyticAt I {y | f y = 0} x :=
  (mRealAnalyticAt_model_iff.2 analyticAt_id.realAnalyticAt_setOf_eq_zero).preimage hf

/-- Zero loci of globally `C^ω` scalar functions are global manifold real-analytic sets. -/
theorem _root_.ContMDiff.isMRealAnalyticSet_setOf_eq_zero {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ω f) : IsMRealAnalyticSet I {y | f y = 0} :=
  fun x ↦ (hf x).mRealAnalyticAt_setOf_eq_zero

end Boundaryless

end Manifold

/-! ### Analytic submanifolds, global graphs, and metric spheres -/

section SubmanifoldGraphSphere

/-- Every `d`-dimensional real-analytic submanifold `S ⊆ ℝⁿ` is real-analytic at each `x ∈ S`. -/
theorem IsAnalyticSubmanifold.realAnalyticAt {n d : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hS : IsAnalyticSubmanifold d S) (hx : x ∈ S) : RealAnalyticAt S x := by
  obtain ⟨e, hxe, he⟩ := hS.exists_isAnalyticChart x hx
  refine ⟨e.source, e.open_source.mem_nhds hxe, n,
    fun i ↦ if d ≤ i.val then fun y ↦ e y i else fun _ ↦ 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact fun y hy ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt
          (e y)).comp (he.analyticOnNhd y hy)
    · exact analyticOnNhd_const
  · ext y
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hyS, hys⟩ ↦ ⟨fun i ↦ ?_, hys⟩, fun ⟨hzero, hys⟩ ↦ ⟨?_, hys⟩⟩
    · split_ifs with hi
      · exact (he.mem_iff hys).1 hyS i hi
      · rfl
    · refine (he.mem_iff hys).2 fun i hi ↦ ?_
      simpa [hi] using hzero i

/-- A real-analytic submanifold `S ⊆ ℝⁿ` is a global real-analytic set iff `S` is closed in `ℝⁿ`. -/
theorem IsAnalyticSubmanifold.isRealAnalyticSet_iff_isClosed {n d : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsAnalyticSubmanifold d S) : IsRealAnalyticSet S ↔ IsClosed S := by
  rw [isRealAnalyticSet_iff_isClosed_and_forall_mem]
  exact ⟨fun h ↦ h.1, fun hcl ↦ ⟨hcl, fun _ hx ↦ hS.realAnalyticAt hx⟩⟩

/-- For finite-dimensional `F`, the graph `univ.graphOn f ⊆ E × F` of an entire real-analytic map
`f : E → F` is a global real-analytic set. -/
theorem _root_.AnalyticOnNhd.isRealAnalyticSet_graphOn_univ
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : AnalyticOnNhd ℝ f univ) : IsRealAnalyticSet (univ.graphOn f) := by
  let m := Module.finrank ℝ F
  let ell : F ≃L[ℝ] Fin m → ℝ := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  intro x
  refine ⟨univ, univ_mem, m, fun i p ↦ ell (p.2 - f p.1) i, fun i p _ ↦ ?_, ?_⟩
  · have hdiff : AnalyticAt ℝ (fun q : E × F ↦ q.2 - f q.1) p :=
      analyticAt_snd.sub ((hf p.1 (mem_univ p.1)).comp analyticAt_fst)
    exact (((ContinuousLinearMap.proj i).comp (ell : F →L[ℝ] Fin m → ℝ)).analyticAt _).comp hdiff
  · ext p
    simp only [mem_inter_iff, mem_univ, and_true, mem_graphOn, true_and, mem_ofPred_eq]
    exact ⟨fun h i ↦ by simp [h],
      fun h ↦ (sub_eq_zero.1 (ell.injective <| by ext i; simpa using h i)).symm⟩

/-- Every metric sphere `Metric.sphere x₀ r` in a real inner product space `V` is a global
real-analytic set. -/
theorem isRealAnalyticSet_sphere {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x₀ : V) (r : ℝ) : IsRealAnalyticSet (Metric.sphere x₀ r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.sphere_eq_empty_of_neg hr]
    exact isRealAnalyticSet_empty
  · have hg : AnalyticOnNhd ℝ (fun x : V ↦ inner ℝ (x - x₀) (x - x₀) - r ^ 2) univ := by
      intro x _
      have hsub : AnalyticAt ℝ (fun y : V ↦ y - x₀) x := analyticAt_id.sub analyticAt_const
      have hinner : AnalyticAt ℝ (fun y : V ↦ inner ℝ (y - x₀) (y - x₀)) x :=
        AnalyticAt.comp₂ (h := fun p : V × V ↦ inner ℝ p.1 p.2)
          ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).analyticAt_bilinear (x - x₀, x - x₀)) hsub hsub
      exact hinner.sub analyticAt_const
    have hset : Metric.sphere x₀ r = {x : V | inner ℝ (x - x₀) (x - x₀) - r ^ 2 = 0} := by
      ext x
      simp only [Metric.mem_sphere, dist_eq_norm, mem_ofPred_eq, sub_eq_zero,
        real_inner_self_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) hr]
    exact hset ▸ hg.isRealAnalyticSet_setOf_eq_zero

end SubmanifoldGraphSphere

/-! ### Identity dichotomy, nowhere-density, and separation from semianalytic sets -/

section IdentityDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Identity dichotomy for real-analytic sets.** On an open preconnected set `U ⊆ E`, if `s ⊆ E`
is real-analytic at every `x ∈ U`, then either `U ⊆ s` or `interior s ∩ U = ∅`. -/
theorem subset_or_interior_inter_eq_empty_of_realAnalyticAt {s U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hs : ∀ x ∈ U, RealAnalyticAt s x) :
    U ⊆ s ∨ interior s ∩ U = ∅ := by
  rcases (interior s ∩ U).eq_empty_or_nonempty with hempty | hne
  · exact Or.inr hempty
  · refine Or.inl fun x hx ↦ interior_subset <|
      (hconn.subset_of_closure_inter_subset (isOpen_interior.inter hU) ?_ ?_ hx).1
    · rcases hne with ⟨z, hzs, hzU⟩
      exact ⟨z, hzU, hzs, hzU⟩
    · rintro x₀ ⟨hx₀cl, hx₀U⟩
      obtain ⟨W, hW, g, hgW, hsW⟩ := realAnalyticAt_iff_exists_eq_zero.1 (hs x₀ hx₀U)
      obtain ⟨δ, hδ, hBU⟩ := Metric.mem_nhds_iff.1 (inter_mem hW (hU.mem_nhds hx₀U))
      obtain ⟨z, hzB, hzV⟩ :=
        mem_closure_iff.1 hx₀cl (Metric.ball x₀ δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
      have hgB : AnalyticOnNhd ℝ g (Metric.ball x₀ δ) := hgW.mono fun y hy ↦ (hBU hy).1
      have hgz : g =ᶠ[𝓝 z] 0 := by
        filter_upwards [(Metric.isOpen_ball.inter isOpen_interior).mem_nhds ⟨hzB, hzV.1⟩]
          with y ⟨hyB, hys⟩
        have hyW : y ∈ s ∩ W := ⟨interior_subset hys, (hBU hyB).1⟩
        rw [hsW] at hyW
        exact hyW.1
      have hzero := hgB.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x₀ δ).isPreconnected hzB hgz
      have hBs : Metric.ball x₀ δ ⊆ s := fun y hyB ↦ by
        have hyW : y ∈ {w | g w = 0} ∩ W := ⟨hzero hyB, (hBU hyB).1⟩
        rw [← hsW] at hyW
        exact hyW.1
      exact ⟨mem_interior.2 ⟨Metric.ball x₀ δ, hBs, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩,
        hx₀U⟩

/-- Every global real-analytic subset of `E` equals `univ` or has empty interior. -/
theorem IsRealAnalyticSet.eq_univ_or_interior_eq_empty {s : Set E} (hs : IsRealAnalyticSet s) :
    s = univ ∨ interior s = ∅ := by
  simpa only [univ_subset_iff, inter_univ] using
    subset_or_interior_inter_eq_empty_of_realAnalyticAt isOpen_univ isPreconnected_univ
      fun x _ ↦ hs x

/-- Every global real-analytic subset of `E` equals `univ` or is nowhere dense in `E`. -/
theorem IsRealAnalyticSet.eq_univ_or_isNowhereDense {s : Set E} (hs : IsRealAnalyticSet s) :
    s = univ ∨ IsNowhereDense s :=
  hs.eq_univ_or_interior_eq_empty.imp id hs.isClosed.isNowhereDense_iff.2

/-- The complement of any proper global real-analytic subset of `E` is dense in `E`. -/
theorem IsRealAnalyticSet.dense_compl_of_ne_univ {s : Set E} (hs : IsRealAnalyticSet s)
    (hne : s ≠ univ) : Dense sᶜ := by
  rcases hs.eq_univ_or_interior_eq_empty with rfl | hint
  · exact absurd rfl hne
  · exact interior_eq_empty_iff_dense_compl.1 hint

/-- The unit circle `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)` is a nonempty proper global
real-analytic set. -/
theorem exists_nonempty_ne_univ_isRealAnalyticSet_euclideanFinTwo :
    ∃ s : Set (EuclideanSpace ℝ (Fin 2)), s.Nonempty ∧ s ≠ univ ∧ IsRealAnalyticSet s := by
  refine ⟨Metric.sphere 0 1, ⟨EuclideanSpace.single 0 1, ?_⟩, ?_, isRealAnalyticSet_sphere 0 1⟩
  · simp [PiLp.norm_single]
  · intro huniv
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      huniv ▸ mem_univ 0
    simp at h0

/-- The open positive ray `(0, ∞)` is a global semianalytic subset of `ℝ`. -/
theorem isSemianalytic_Ioi_zero : IsSemianalytic (Ioi (0 : ℝ)) :=
  analyticOnNhd_id.isSemianalytic_setOf_pos

/-- The closed nonnegative ray `[0, ∞)` is a global semianalytic subset of `ℝ`. -/
theorem isSemianalytic_Ici_zero : IsSemianalytic (Ici (0 : ℝ)) := by
  have hset : Ici (0 : ℝ) = {x : ℝ | 0 < -x}ᶜ := by ext x; simp
  exact hset ▸ analyticOnNhd_id.neg.isSemianalytic_setOf_pos.compl

private lemma not_realAnalyticAt_zero_of_Ioi_subset {s : Set ℝ} (hsub : Ioi (0 : ℝ) ⊆ s)
    (hneg : ∀ x < (0 : ℝ), x ∉ s) : ¬ RealAnalyticAt s 0 := by
  intro hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs.eventually
  rcases subset_or_interior_inter_eq_empty_of_realAnalyticAt Metric.isOpen_ball
    (convex_ball (0 : ℝ) ε).isPreconnected hball with hall | hempty
  · have hmem : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    exact hneg (-(ε / 2)) (neg_neg_of_pos (half_pos hε)) (hall hmem)
  · have hpos : ε / 2 ∈ interior s ∩ Metric.ball (0 : ℝ) ε := by
      refine ⟨mem_interior.2 ⟨Ioi 0, hsub, isOpen_Ioi, half_pos hε⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    exact Set.notMem_empty (ε / 2) (hempty ▸ hpos)

/-- The open positive ray `(0, ∞) ⊆ ℝ` is not real-analytic at `0`. -/
theorem not_realAnalyticAt_Ioi_zero : ¬ RealAnalyticAt (Ioi (0 : ℝ)) 0 :=
  not_realAnalyticAt_zero_of_Ioi_subset Subset.rfl fun _ hx hmem ↦ lt_asymm hx hmem

/-- The closed nonnegative ray `[0, ∞) ⊆ ℝ` is not real-analytic at `0`. -/
theorem not_realAnalyticAt_Ici_zero : ¬ RealAnalyticAt (Ici (0 : ℝ)) 0 :=
  not_realAnalyticAt_zero_of_Ioi_subset Ioi_subset_Ici_self fun _ hx hmem ↦ not_le_of_gt hx hmem

/-- The closed nonnegative ray `[0, ∞) ⊆ ℝ` is not a global real-analytic set. -/
theorem not_isRealAnalyticSet_Ici_zero : ¬ IsRealAnalyticSet (Ici (0 : ℝ)) :=
  fun h ↦ not_realAnalyticAt_Ici_zero (h 0)

/-- Closed semianalytic subsets of `ℝ` strictly contain global real-analytic subsets of `ℝ`. -/
theorem exists_isClosed_and_isSemianalytic_and_not_isRealAnalyticSet :
    ∃ s : Set ℝ, IsClosed s ∧ IsSemianalytic s ∧ ¬ IsRealAnalyticSet s :=
  ⟨Ici 0, isClosed_Ici, isSemianalytic_Ici_zero, not_isRealAnalyticSet_Ici_zero⟩

end IdentityDichotomy

end TauCeti
