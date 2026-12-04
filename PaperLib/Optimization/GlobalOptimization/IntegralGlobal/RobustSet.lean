module

public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Zheng's Robust Sets, Upper-Robust Functions, and Measure Positivity

This module develops Q. Zheng's notion of robust sets
(`PaperLib.Optimization.IntegralGlobal.IsRobustSet`), upper-robust functions
(`PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn`), their calculus and semicontinuity
bridges, the open-positive measure positivity principle (`IsRobustSet.measure_pos`),
and concrete Euclidean and discrete benchmark results on `ℝ` and `ℤ`:

1. **Robust sets (`PaperLib.Optimization.IntegralGlobal.IsRobustSet`)**: subsets $s \subseteq
   \alpha$ of a topological space satisfying $\overline{s} = \overline{\mathrm{int}(s)}$
   (equivalently $s \subseteq \overline{\mathrm{int}(s)}$). Empty set, whole space, open sets,
   regular closed sets, discrete spaces, closure characterization
   `IsClosed s ∧ IsRobustSet s ↔ IsRegularClosed s`, Zheng's calculus (arbitrary unions, open
   intersections, closures), nonempty interior, and homeomorphism invariance.
2. **Upper-robust functions (`PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn`)**: functions
   $f : \alpha \to \beta$ whose strict sublevel sets $\{x \in X \mid f(x) < c\}$ are robust for
   every $c : \beta$. Constant functions, upper semicontinuous functions on robust sets, continuous
   functions on robust sets, and real affine invariance under translation and positive scaling.
3. **Open-positive measure positivity**: positivity of `μ s`, `μ {x ∈ X | f x < c}`, and
   `μ {x ∈ X | f x ≤ c}` under `MeasureTheory.Measure.IsOpenPosMeasure`.
4. **Concrete examples on `ℝ` and `ℤ`**: open intervals, nondegenerate closed intervals and rays,
   singletons and pairs in `ℝ` (non-robust) versus pairs in `ℤ` (robust), and a concrete lower
   semicontinuous, upper-robust, non-continuous function on $[-1, 1] \subseteq \mathbb{R}$.

## Main declarations

- `PaperLib.Optimization.IntegralGlobal.IsRobustSet`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_def`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_iff`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_iff_subset_closure_interior`.
- `PaperLib.Optimization.IntegralGlobal.isRobustSet_of_isOpen`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_of_isRegularClosed`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_sUnion`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_iUnion`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_biUnion`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.union`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.inter_isOpen`,
  `PaperLib.Optimization.IntegralGlobal.isOpen_inter_isRobustSet`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.closure`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.isRegularClosed_closure`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.interior_nonempty`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_image_homeomorph`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_preimage_homeomorph`.
- `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn`,
  `PaperLib.Optimization.IntegralGlobal.isUpperRobustOn_def`,
  `PaperLib.Optimization.IntegralGlobal.isUpperRobustOn_iff`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.isUpperRobustOn_of_upperSemicontinuousOn`,
  `PaperLib.Optimization.IntegralGlobal.IsRobustSet.isUpperRobustOn_of_continuousOn`,
  `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn.add_const`,
  `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn.sub_const`,
  `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn.const_mul_of_pos`,
  `PaperLib.Optimization.IntegralGlobal.isUpperRobustOn_const_mul_iff`.
- `PaperLib.Optimization.IntegralGlobal.IsRobustSet.measure_pos`,
  `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn.measure_strictSublevel_pos`,
  `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn.measure_sublevel_pos`.
- `PaperLib.Optimization.IntegralGlobal.isRobustSet_Ioo`,
  `PaperLib.Optimization.IntegralGlobal.not_isClosed_Ioo_zero_one`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_Icc`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_Ici`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_Iic`,
  `PaperLib.Optimization.IntegralGlobal.not_isRobustSet_singleton_real`,
  `PaperLib.Optimization.IntegralGlobal.not_isRobustSet_pair_real`,
  `PaperLib.Optimization.IntegralGlobal.isRobustSet_pair_int`,
  `exists_lowerSemicontinuousOn_isUpperRobustOn_not_continuousOn`
  (in `PaperLib.Optimization.IntegralGlobal`).

## References

- S. H. Chew and Q. Zheng, *Integral Global Optimization*, Lecture Notes in Economics and
  Mathematical Systems, Springer, 1988, doi:10.1007/978-3-642-46623-6.
- Q. Zheng and D. Zhuang, *Integral global minimization: Algorithms, implementations and numerical
  tests*, J. Global Optim. **7** (1995), 421–454, doi:10.1007/bf01099651.
- R. Horst and H. Tuy, *Global Optimization*, Springer, 1996, doi:10.1007/978-3-662-03199-5.
-/

public section

open Set TopologicalSpace

namespace PaperLib.Optimization.IntegralGlobal

/-! ### Robust sets -/

section IsRobustSet

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- A subset $s \subseteq \alpha$ of a topological space is a **robust set** (in the sense of
Q. Zheng) if its closure coincides with the closure of its interior:
$\overline{s} = \overline{\mathrm{int}(s)}$. -/
@[expose] def IsRobustSet (s : Set α) : Prop :=
  closure s = closure (interior s)

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.IsRobustSet`. -/
lemma isRobustSet_def (s : Set α) :
    IsRobustSet s = (closure s = closure (interior s)) := rfl

/-- Characterization of `PaperLib.Optimization.IntegralGlobal.IsRobustSet` as
$\overline{s} = \overline{\mathrm{int}(s)}$. -/
@[simp, grind =]
lemma isRobustSet_iff {s : Set α} :
    IsRobustSet s ↔ closure s = closure (interior s) := Iff.rfl

/-- A subset $s \subseteq \alpha$ is robust if and only if $s \subseteq \overline{\mathrm{int}(s)}$.
-/
lemma isRobustSet_iff_subset_closure_interior {s : Set α} :
    IsRobustSet s ↔ s ⊆ closure (interior s) :=
  ⟨fun h ↦ subset_closure.trans h.subset,
    fun h ↦ (closure_minimal h isClosed_closure).antisymm (closure_mono interior_subset)⟩

/-- The empty set is robust in any topological space. -/
lemma isRobustSet_empty : IsRobustSet (∅ : Set α) := by
  simp

/-- The whole space `Set.univ` is robust in any topological space. -/
lemma isRobustSet_univ : IsRobustSet (Set.univ : Set α) := by
  simp

/-- Every open subset of a topological space is robust. -/
lemma isRobustSet_of_isOpen {s : Set α} (hs : IsOpen s) : IsRobustSet s := by
  rw [isRobustSet_iff, hs.interior_eq]

/-- Every regular closed subset of a topological space is robust. -/
lemma isRobustSet_of_isRegularClosed {s : Set α} (hs : IsRegularClosed s) : IsRobustSet s := by
  rw [isRobustSet_iff, hs.isClosed.closure_eq, hs]

/-- A closed robust subset of a topological space is regular closed. -/
lemma IsRobustSet.isRegularClosed_of_isClosed {s : Set α}
    (hs : IsRobustSet s) (hc : IsClosed s) : IsRegularClosed s :=
  (isRegularClosed_iff_subset_closure_interior hc).mpr
    (isRobustSet_iff_subset_closure_interior.mp hs)

/-- A subset $s \subseteq \alpha$ is both closed and robust if and only if it is regular closed. -/
lemma isClosed_and_isRobustSet_iff_isRegularClosed {s : Set α} :
    IsClosed s ∧ IsRobustSet s ↔ IsRegularClosed s :=
  ⟨fun ⟨hc, hr⟩ ↦ hr.isRegularClosed_of_isClosed hc,
    fun h ↦ ⟨h.isClosed, isRobustSet_of_isRegularClosed h⟩⟩

/-- In a discrete topological space, every subset is robust. -/
lemma isRobustSet_of_discreteTopology [DiscreteTopology α] (s : Set α) :
    IsRobustSet s :=
  isRobustSet_of_isOpen (isOpen_discrete s)

/-- The union of an arbitrary family of robust sets is robust. -/
lemma isRobustSet_sUnion {S : Set (Set α)} (hS : ∀ s ∈ S, IsRobustSet s) :
    IsRobustSet (⋃₀ S) := by
  rw [isRobustSet_iff_subset_closure_interior]
  refine sUnion_subset fun s hs ↦ ?_
  exact (isRobustSet_iff_subset_closure_interior.mp (hS s hs)).trans
    (closure_mono (interior_mono (subset_sUnion_of_mem hs)))

/-- The union of an indexed family of robust sets is robust. -/
lemma isRobustSet_iUnion {ι : Sort*} {f : ι → Set α} (hf : ∀ i, IsRobustSet (f i)) :
    IsRobustSet (⋃ i, f i) :=
  isRobustSet_sUnion <| Set.forall_mem_range.mpr hf

/-- The bounded union of a family of robust sets is robust. -/
lemma isRobustSet_biUnion {ι : Type*} {I : Set ι} {f : ι → Set α}
    (hf : ∀ i ∈ I, IsRobustSet (f i)) : IsRobustSet (⋃ i ∈ I, f i) := by
  rw [← Set.sUnion_image]
  exact isRobustSet_sUnion <| Set.forall_mem_image.mpr hf

/-- The binary union of two robust sets is robust. -/
lemma IsRobustSet.union {s t : Set α} (hs : IsRobustSet s) (ht : IsRobustSet t) :
    IsRobustSet (s ∪ t) := by
  rw [← Set.sUnion_pair]
  refine isRobustSet_sUnion ?_
  rintro u (rfl | rfl)
  · exact hs
  · exact ht

/-- The intersection of a robust set with an open set is robust. -/
lemma IsRobustSet.inter_isOpen {s u : Set α} (hs : IsRobustSet s) (hu : IsOpen u) :
    IsRobustSet (s ∩ u) := by
  rw [isRobustSet_iff_subset_closure_interior]
  intro x ⟨hxs, hxu⟩
  have hxcl : x ∈ _root_.closure (interior s) := isRobustSet_iff_subset_closure_interior.mp hs hxs
  have hx' : x ∈ _root_.closure (interior s ∩ u) := hu.closure_inter ⟨hxcl, hxu⟩
  refine closure_mono ?_ hx'
  rw [interior_inter, hu.interior_eq]

/-- The intersection of an open set with a robust set is robust. -/
lemma isOpen_inter_isRobustSet {u s : Set α} (hu : IsOpen u) (hs : IsRobustSet s) :
    IsRobustSet (u ∩ s) := by
  rw [inter_comm]
  exact hs.inter_isOpen hu

/-- The closure of a robust set is robust. -/
lemma IsRobustSet.closure {s : Set α} (hs : IsRobustSet s) :
    IsRobustSet (_root_.closure s) := by
  rw [isRobustSet_iff_subset_closure_interior]
  calc
    _root_.closure s = _root_.closure (interior s) := hs
    _ ⊆ _root_.closure (interior (_root_.closure s)) :=
      closure_mono (interior_mono subset_closure)

/-- The closure of a robust set is regular closed. -/
lemma IsRobustSet.isRegularClosed_closure {s : Set α} (hs : IsRobustSet s) :
    IsRegularClosed (_root_.closure s) :=
  hs.closure.isRegularClosed_of_isClosed isClosed_closure

/-- Every nonempty robust set has nonempty interior. -/
lemma IsRobustSet.interior_nonempty {s : Set α} (hs : IsRobustSet s) (hne : s.Nonempty) :
    (interior s).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro h
  have hcl : _root_.closure s = ∅ := by rw [isRobustSet_iff.mp hs, h, closure_empty]
  have hempty : s = ∅ := Set.eq_empty_of_subset subset_closure hcl
  exact hne.ne_empty hempty

/-- Images along a homeomorphism preserve and reflect robustness. -/
lemma isRobustSet_image_homeomorph (e : α ≃ₜ β) {s : Set α} :
    IsRobustSet (e '' s) ↔ IsRobustSet s := by
  rw [isRobustSet_iff, isRobustSet_iff, ← e.image_interior, ← e.image_closure, ← e.image_closure]
  exact e.injective.image_injective.eq_iff

/-- Preimages along a homeomorphism preserve and reflect robustness. -/
lemma isRobustSet_preimage_homeomorph (e : α ≃ₜ β) {s : Set β} :
    IsRobustSet (e ⁻¹' s) ↔ IsRobustSet s := by
  rw [isRobustSet_iff, isRobustSet_iff, ← e.preimage_interior, ← e.preimage_closure,
    ← e.preimage_closure]
  exact e.surjective.preimage_injective.eq_iff

end IsRobustSet

/-! ### Upper-robust functions -/

section IsUpperRobustOn

variable {α β : Type*} [TopologicalSpace α]

/-- A function $f : \alpha \to \beta$ into an ordered codomain is **upper-robust** on a subset
$X \subseteq \alpha$ if every strict sublevel set $\{x \in X \mid f(x) < c\}$ is a robust subset
of $\alpha$. -/
@[expose] def IsUpperRobustOn [LT β] (f : α → β) (X : Set α) : Prop :=
  ∀ c : β, IsRobustSet {x ∈ X | f x < c}

/-- Definitional unfolding of `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn`. -/
lemma isUpperRobustOn_def [LT β] (f : α → β) (X : Set α) :
    IsUpperRobustOn f X = (∀ c : β, IsRobustSet {x ∈ X | f x < c}) := rfl

/-- Characterization of `PaperLib.Optimization.IntegralGlobal.IsUpperRobustOn` via robustness of
strict sublevel sets. -/
@[grind =]
lemma isUpperRobustOn_iff [LT β] {f : α → β} {X : Set α} :
    IsUpperRobustOn f X ↔ ∀ c : β, IsRobustSet {x ∈ X | f x < c} := Iff.rfl

/-- Every constant function on a robust set is upper-robust on that set. -/
lemma IsRobustSet.isUpperRobustOn_const [LT β] {X : Set α} (hX : IsRobustSet X) (b : β) :
    IsUpperRobustOn (fun _ : α ↦ b) X := by
  intro c
  by_cases hbc : b < c
  · simpa [hbc] using hX
  · simp [hbc]

section OrderTopology

/-- Every upper semicontinuous function on a robust set is upper-robust on that set. -/
lemma IsRobustSet.isUpperRobustOn_of_upperSemicontinuousOn [Preorder β]
    {X : Set α} (hX : IsRobustSet X) {f : α → β} (hf : UpperSemicontinuousOn f X) :
    IsUpperRobustOn f X := by
  intro c
  obtain ⟨u, hu_open, hu_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.mp hf c
  have hsub : {x ∈ X | f x < c} = X ∩ u := hu_eq
  rw [hsub]
  exact hX.inter_isOpen hu_open

/-- Every continuous function on a robust set is upper-robust on that set. -/
lemma IsRobustSet.isUpperRobustOn_of_continuousOn [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] {X : Set α} (hX : IsRobustSet X)
    {f : α → β} (hf : ContinuousOn f X) : IsUpperRobustOn f X :=
  hX.isUpperRobustOn_of_upperSemicontinuousOn hf.upperSemicontinuousOn

end OrderTopology

section RealAlgebra

/-- Adding a constant preserves upper-robustness of real-valued functions. -/
lemma IsUpperRobustOn.add_const {f : α → ℝ} {X : Set α} (hf : IsUpperRobustOn f X) (a : ℝ) :
    IsUpperRobustOn (fun x ↦ f x + a) X := by
  intro c
  simpa [lt_sub_iff_add_lt] using hf (c - a)

/-- Subtracting a constant preserves upper-robustness of real-valued functions. -/
lemma IsUpperRobustOn.sub_const {f : α → ℝ} {X : Set α} (hf : IsUpperRobustOn f X) (a : ℝ) :
    IsUpperRobustOn (fun x ↦ f x - a) X := by
  simpa [sub_eq_add_neg] using hf.add_const (-a)

/-- Scaling by a strictly positive constant preserves upper-robustness of real-valued functions. -/
lemma IsUpperRobustOn.const_mul_of_pos {f : α → ℝ} {X : Set α} (hf : IsUpperRobustOn f X)
    {a : ℝ} (ha : 0 < a) : IsUpperRobustOn (fun x ↦ a * f x) X := by
  intro c
  simpa [mul_comm a, lt_div_iff₀ ha] using hf (c / a)

/-- Scaling by a strictly positive constant preserves and reflects upper-robustness of real-valued
functions. -/
lemma isUpperRobustOn_const_mul_iff {f : α → ℝ} {X : Set α} {a : ℝ} (ha : 0 < a) :
    IsUpperRobustOn (fun x ↦ a * f x) X ↔ IsUpperRobustOn f X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.const_mul_of_pos ha⟩
  simpa [inv_mul_cancel_left₀ ha.ne'] using h.const_mul_of_pos (inv_pos.mpr ha)

end RealAlgebra

end IsUpperRobustOn

/-! ### Open-positive measure positivity -/

section MeasurePositivity

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : MeasureTheory.Measure α} [μ.IsOpenPosMeasure]

omit [OpensMeasurableSpace α] in
/-- A nonempty robust set has strictly positive measure with respect to any open-positive measure.
-/
theorem IsRobustSet.measure_pos {s : Set α} (hs : IsRobustSet s) (hne : s.Nonempty) :
    0 < μ s :=
  MeasureTheory.Measure.measure_pos_of_nonempty_interior μ (hs.interior_nonempty hne)

omit [OpensMeasurableSpace α] in
/-- If $f$ is upper-robust on $X$ and $f(x_0) < c$ for some $x_0 \in X$, then the strict sublevel
set $\{x \in X \mid f(x) < c\}$ has strictly positive measure. -/
theorem IsUpperRobustOn.measure_strictSublevel_pos {β : Type*} [LT β] {f : α → β} {X : Set α}
    (hf : IsUpperRobustOn f X) {x₀ : α} (hx₀ : x₀ ∈ X) {c : β} (hfx₀ : f x₀ < c) :
    0 < μ {x ∈ X | f x < c} :=
  (hf c).measure_pos ⟨x₀, hx₀, hfx₀⟩

omit [OpensMeasurableSpace α] in
/-- If $f$ is upper-robust on $X$ and $f(x_0) < c$ for some $x_0 \in X$, then the closed sublevel
set $\{x \in X \mid f(x) \le c\}$ has strictly positive measure. -/
theorem IsUpperRobustOn.measure_sublevel_pos {β : Type*} [Preorder β] {f : α → β} {X : Set α}
    (hf : IsUpperRobustOn f X) {x₀ : α} (hx₀ : x₀ ∈ X) {c : β} (hfx₀ : f x₀ < c) :
    0 < μ {x ∈ X | f x ≤ c} :=
  (hf.measure_strictSublevel_pos hx₀ hfx₀).trans_le <|
    MeasureTheory.measure_mono fun _ hx ↦ ⟨hx.1, hx.2.le⟩

end MeasurePositivity

/-! ### Concrete benchmark witnesses on `ℝ` and `ℤ` -/

section Witnesses

/-- Every open interval $(a, b) \subseteq \mathbb{R}$ is robust. -/
theorem isRobustSet_Ioo (a b : ℝ) : IsRobustSet (Set.Ioo a b) :=
  isRobustSet_of_isOpen isOpen_Ioo

/-- On $\mathbb{R}$, the open unit interval $(0, 1)$ is robust but not closed, separating
`IsRobustSet` from `IsRegularClosed`. -/
theorem not_isClosed_Ioo_zero_one :
    IsRobustSet (Set.Ioo (0 : ℝ) 1) ∧ ¬ IsClosed (Set.Ioo (0 : ℝ) 1) :=
  ⟨isRobustSet_Ioo 0 1, by simp [isClosed_Ioo_iff]⟩

/-- Every nondegenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) is robust. -/
theorem isRobustSet_Icc {a b : ℝ} (hab : a < b) : IsRobustSet (Set.Icc a b) :=
  isRobustSet_of_isRegularClosed (isRegularClosed_Icc hab)

/-- Every closed right ray $[a, \infty) \subseteq \mathbb{R}$ is robust. -/
theorem isRobustSet_Ici (a : ℝ) : IsRobustSet (Set.Ici a) := by
  rw [isRobustSet_iff, interior_Ici, closure_Ioi, isClosed_Ici.closure_eq]

/-- Every closed left ray $(-\infty, b] \subseteq \mathbb{R}$ is robust. -/
theorem isRobustSet_Iic (b : ℝ) : IsRobustSet (Set.Iic b) := by
  rw [isRobustSet_iff, interior_Iic, closure_Iio, isClosed_Iic.closure_eq]

/-- On $\mathbb{R}$, no singleton $\{x\}$ is robust. -/
theorem not_isRobustSet_singleton_real (x : ℝ) : ¬ IsRobustSet ({x} : Set ℝ) := by
  intro h
  have hne : ({x} : Set ℝ).Nonempty := Set.singleton_nonempty x
  obtain ⟨y, hy⟩ := h.interior_nonempty hne
  rw [interior_singleton] at hy
  exact hy

/-- On $\mathbb{R}$, the two-point set $\{1, 2\}$ is not robust. -/
theorem not_isRobustSet_pair_real : ¬ IsRobustSet ({1, 2} : Set ℝ) := by
  intro h
  have hsub : _root_.closure (interior ({1, 2} : Set ℝ)) = ∅ := by
    have hinter : interior ({1, 2} : Set ℝ) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hnhds : ({1, 2} : Set ℝ) ∈ nhds x := mem_interior_iff_mem_nhds.mp hx
      have hinf := infinite_of_mem_nhds x hnhds
      exact hinf (Set.Finite.insert 1 (Set.finite_singleton 2))
    rw [hinter, closure_empty]
  have hmem : (1 : ℝ) ∈ _root_.closure ({1, 2} : Set ℝ) := subset_closure (by simp)
  rw [isRobustSet_iff.mp h, hsub] at hmem
  exact hmem

/-- On $\mathbb{Z}$ with the discrete topology, the two-point set $\{1, 2\}$ is robust. -/
theorem isRobustSet_pair_int : IsRobustSet ({1, 2} : Set ℤ) :=
  isRobustSet_of_discreteTopology ({1, 2} : Set ℤ)

/-- On $[-1, 1] \subseteq \mathbb{R}$, the piecewise function
$f(x) = 0$ for $x \le 0$ and $f(x) = 2 - x$ for $x > 0$ is lower semicontinuous and upper-robust
on $[-1, 1]$, yet fails to be continuous on $[-1, 1]$. -/
theorem exists_lowerSemicontinuousOn_isUpperRobustOn_not_continuousOn :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 2 - x
    IsRobustSet (Set.Icc (-1 : ℝ) 1) ∧
      LowerSemicontinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      IsUpperRobustOn f (Set.Icc (-1 : ℝ) 1) ∧
      ¬ ContinuousOn f (Set.Icc (-1 : ℝ) 1) := by
  intro f
  refine ⟨isRobustSet_Icc (by norm_num), ?_, ?_, ?_⟩
  · refine lowerSemicontinuousOn_iff_preimage_Ioi.mpr fun b ↦ ?_
    by_cases hb0 : b < 0
    · refine ⟨Set.univ, isOpen_univ, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_univ, and_true]
      constructor
      · exact fun hx ↦ hx.1
      · intro hxIcc
        refine ⟨hxIcc, ?_⟩
        by_cases hx : x ≤ 0
        · simp [f, hx, hb0]
        · simp only [f, hx, ↓reduceIte]
          linarith [hxIcc.2]
    · have hb0' : 0 ≤ b := le_of_not_gt hb0
      refine ⟨Set.Ioo 0 (2 - b), isOpen_Ioo, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, and_congr_right_iff]
      intro _
      by_cases hx0 : x ≤ 0
      · simp only [f, hx0, ↓reduceIte]
        constructor
        · intro hlt
          exact False.elim (not_lt_of_ge hb0' hlt)
        · intro hmem
          exact False.elim (not_lt_of_ge hx0 hmem.1)
      · simp only [f, hx0, ↓reduceIte]
        have hxpos : 0 < x := lt_of_not_ge hx0
        constructor
        · intro hlt
          exact ⟨hxpos, by linarith⟩
        · intro ⟨_, hlt⟩
          linarith
  · intro c
    by_cases hc0 : c ≤ 0
    · have hempty : {x ∈ Set.Icc (-1 : ℝ) 1 | f x < c} = ∅ := by
        ext x
        simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hxIcc
        by_cases hx0 : x ≤ 0
        · simp [f, hx0, hc0]
        · simp only [f, hx0, ↓reduceIte]
          linarith [hxIcc.2]
      rw [hempty]
      exact isRobustSet_empty
    · have hcpos : 0 < c := lt_of_not_ge hc0
      by_cases hc1 : c ≤ 1
      · have heq : {x ∈ Set.Icc (-1 : ℝ) 1 | f x < c} = Set.Icc (-1 : ℝ) 0 := by
          ext x
          simp only [mem_Icc]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, hfx⟩
            refine ⟨hx1, ?_⟩
            by_contra hx0
            simp only [f, hx0, ↓reduceIte] at hfx
            linarith
          · rintro ⟨hx1, hx0⟩
            refine ⟨⟨hx1, by linarith⟩, ?_⟩
            simpa [f, hx0] using hcpos
        rw [heq]
        exact isRobustSet_Icc (by norm_num)
      · by_cases hc2 : c < 2
        · have heq :
              {x ∈ Set.Icc (-1 : ℝ) 1 | f x < c} =
                Set.Icc (-1 : ℝ) 0 ∪ Set.Ioc (2 - c) 1 := by
            ext x
            simp only [mem_union, mem_Icc, mem_Ioc]
            constructor
            · rintro ⟨⟨hx1, hx2⟩, hfx⟩
              by_cases hx0 : x ≤ 0
              · exact Or.inl ⟨hx1, hx0⟩
              · simp only [f, hx0, ↓reduceIte] at hfx
                exact Or.inr ⟨by linarith, hx2⟩
            · rintro (⟨hx1, hx0⟩ | ⟨hxgt, hxle⟩)
              · exact ⟨⟨hx1, by linarith⟩, by simpa [f, hx0] using hcpos⟩
              · have hx0 : ¬ x ≤ 0 := not_le.mpr (by linarith)
                exact ⟨⟨by linarith, hxle⟩, by simp only [f, hx0, ↓reduceIte]; linarith⟩
          have hIoc : IsRobustSet (Set.Ioc (2 - c) 1) := by
            rw [isRobustSet_iff_subset_closure_interior]
            exact Ioc_subset_closure_interior (2 - c) 1
          rw [heq]
          exact (isRobustSet_Icc (by norm_num)).union hIoc
        · have heq : {x ∈ Set.Icc (-1 : ℝ) 1 | f x < c} = Set.Icc (-1 : ℝ) 1 := by
            ext x
            simp only [mem_Icc]
            constructor
            · exact fun hx ↦ hx.1
            · rintro ⟨hx1, hx2⟩
              refine ⟨⟨hx1, hx2⟩, ?_⟩
              by_cases hx0 : x ≤ 0
              · simpa [f, hx0] using hcpos
              · simp only [f, hx0, ↓reduceIte]
                linarith [le_of_not_gt hc2, lt_of_not_ge hx0]
          rw [heq]
          exact isRobustSet_Icc (by norm_num)
  · intro hcont
    have hlim :
        Filter.Tendsto f (nhdsWithin 0 (Set.Icc (-1 : ℝ) 1)) (nhds (f 0)) :=
      hcont 0 ⟨by norm_num, by norm_num⟩
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hlim
    have hev := (Metric.tendsto_nhdsWithin_nhds.mp hlim) 1 zero_lt_one
    obtain ⟨δ, hδpos, hδ⟩ := hev
    let y : ℝ := min (1 / 2) (δ / 2)
    have hypos : 0 < y := lt_min (by norm_num) (half_pos hδpos)
    have hyIcc : y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith, (min_le_left _ _).trans (by norm_num)⟩
    have hydist : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hypos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδpos)
    have hfy_dist := hδ hyIcc hydist
    have hfy_val : f y = 2 - y := by
      have hy_not_le : ¬ y ≤ 0 := not_le.mpr hypos
      simp [f, hy_not_le]
    rw [Real.dist_eq, sub_zero, hfy_val, abs_of_pos (by linarith [hyIcc.2])] at hfy_dist
    linarith [hyIcc.2]

end Witnesses

end PaperLib.Optimization.IntegralGlobal
