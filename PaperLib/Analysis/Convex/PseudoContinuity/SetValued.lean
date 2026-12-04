module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Sequential Lower Semicontinuity and Convex-Graph Lower Semicontinuity of Set-Valued Maps

Theory of sequential lower semicontinuity of set-valued correspondences `T : X → Set Y` relative
to a domain `D : Set X`, its equivalence with topological lower hemicontinuity
(`LowerHemicontinuousOn`) over first-countable spaces, and a general convex-graph lower
semicontinuity theorem on real intervals:

1. **Sequential lower semicontinuity** (`PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn`,
   `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuous`): domain-relative and global sequential
   lower semicontinuity predicates with definitional/characterization APIs, monotonicity,
   congruence, closure under constants, continuous singletons, unions, indexed unions, Cartesian
   products, continuous pre-composition, and continuous post-composition.
2. **Topological equivalence**
   (`PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.lowerHemicontinuousOn`,
   `PaperLib.PseudoContinuity.LowerHemicontinuousOn.isSeqLowerSemicontinuousOn`,
   `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_iff_lowerHemicontinuousOn`,
   `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_iff_lowerHemicontinuousOn_and`,
   `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_iff_lowerHemicontinuous`): over
   first-countable spaces, `IsSeqLowerSemicontinuousOn T D` implies `LowerHemicontinuousOn T D`,
   and the converse holds under nonemptiness on `D` (with the unconditional characterization
   `LowerHemicontinuousOn T D ∧ ((∀ x ∈ D, T x = ∅) ∨ (∀ x ∈ D, (T x).Nonempty))`).
3. **Convex-graph lower semicontinuity on intervals**
   (`PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_of_convex_graph`,
   `PaperLib.PseudoContinuity.lowerHemicontinuousOn_of_convex_graph`,
   `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_of_convex_graph_of_nonempty`,
   `PaperLib.PseudoContinuity.lowerHemicontinuousOn_of_convex_graph_of_nonempty`): every
   nonempty-valued set-valued map `T : ℝ → Set E` into a real seminormed space whose restricted
   graph on `Set.Icc a b` is convex is both sequentially lower semicontinuous and lower
   hemicontinuous on `Set.Icc a b` (handling both `a = b` and `a < b`).
4. **Positive and sharpness witnesses**:
   `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_Icc_self_one`,
   `PaperLib.PseudoContinuity.lowerHemicontinuousOn_Icc_self_one`,
   `PaperLib.PseudoContinuity.not_isSeqLowerSemicontinuousOn_step_Icc`,
   `PaperLib.PseudoContinuity.not_lowerHemicontinuousOn_step_Icc`,
   `PaperLib.PseudoContinuity.not_lowerHemicontinuousOn_convex_graph_empty_tail`, and
   `lowerHemicontinuousOn_and_not_isSeqLowerSemicontinuousOn_empty_outside_ball` (in
   `PaperLib.PseudoContinuity`).

## Main definitions

* `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuous`.

## Main results

* `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_def`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_iff`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_def`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_iff`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_iff_on_univ`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.mono`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuous.isSeqLowerSemicontinuousOn`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.congr`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_empty`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_const`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_const`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_empty_values`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_singleton`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.union`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_iUnion`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.prod`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.comp_continuousOn`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.image_continuous`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.nonempty_of_mem`.
* `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuousOn.lowerHemicontinuousOn`,
  `PaperLib.PseudoContinuity.IsSeqLowerSemicontinuous.lowerHemicontinuous`,
  `PaperLib.PseudoContinuity.LowerHemicontinuousOn.isSeqLowerSemicontinuousOn`,
  `PaperLib.PseudoContinuity.LowerHemicontinuous.isSeqLowerSemicontinuous`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_iff_lowerHemicontinuousOn`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_iff_lowerHemicontinuousOn_and`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_iff_lowerHemicontinuous`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_singleton_iff`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuous_singleton_iff`.
* `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_of_convex_graph`,
  `PaperLib.PseudoContinuity.lowerHemicontinuousOn_of_convex_graph`,
  `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_of_convex_graph_of_nonempty`,
  `PaperLib.PseudoContinuity.lowerHemicontinuousOn_of_convex_graph_of_nonempty`.
* `PaperLib.PseudoContinuity.isSeqLowerSemicontinuousOn_Icc_self_one`,
  `PaperLib.PseudoContinuity.lowerHemicontinuousOn_Icc_self_one`,
  `PaperLib.PseudoContinuity.not_isSeqLowerSemicontinuousOn_step_Icc`,
  `PaperLib.PseudoContinuity.not_lowerHemicontinuousOn_step_Icc`,
  `PaperLib.PseudoContinuity.not_lowerHemicontinuousOn_convex_graph_empty_tail`, and
  `lowerHemicontinuousOn_and_not_isSeqLowerSemicontinuousOn_empty_outside_ball` (in
  `PaperLib.PseudoContinuity`).

## References

* Z. Páles and V. Zeidan, *Optimum Problems with Certain Lower Semicontinuous Set-Valued
  Constraints*, SIAM J. Optim. (1998), DOI: `10.1137/s105262349630725x`.
* G. Tian and J. Zhou, *Transfer continuities, generalizations of the Weierstrass and maximum
  theorems: A full characterization*, J. Math. Econom. (1995),
  DOI: `10.1016/0304-4068(94)00687-6`.
* C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer (2006),
  DOI: `10.1007/3-540-29587-9`.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer (2001),
  DOI: `10.1007/978-3-642-56468-0`.
-/

public section

open Bornology Filter Metric Set
open scoped Topology

namespace PaperLib.PseudoContinuity

/-! ### Sequential lower semicontinuity -/

section SeqLowerSemicontinuous

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A set-valued map `T : X → Set Y` is *sequentially lower semicontinuous on `D : Set X`* if for
every `x₀ ∈ D`, every sequence `xs : ℕ → X` in `D` converging to `x₀`, and every `y₀ ∈ T x₀`,
there exists a sequence `ys : ℕ → Y` with `ys n ∈ T (xs n)` for all `n` converging to `y₀`. -/
@[expose]
def IsSeqLowerSemicontinuousOn (T : X → Set Y) (D : Set X) : Prop :=
  ∀ x₀ ∈ D, ∀ (xs : ℕ → X), (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 x₀) →
    ∀ y₀ ∈ T x₀, ∃ (ys : ℕ → Y), (∀ n, ys n ∈ T (xs n)) ∧ Tendsto ys atTop (𝓝 y₀)

/-- Definitional equation for `IsSeqLowerSemicontinuousOn`. -/
lemma isSeqLowerSemicontinuousOn_def (T : X → Set Y) (D : Set X) :
    IsSeqLowerSemicontinuousOn T D =
      (∀ x₀ ∈ D, ∀ (xs : ℕ → X), (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 x₀) →
        ∀ y₀ ∈ T x₀, ∃ (ys : ℕ → Y), (∀ n, ys n ∈ T (xs n)) ∧ Tendsto ys atTop (𝓝 y₀)) :=
  rfl

/-- Characterization of `IsSeqLowerSemicontinuousOn`. -/
@[grind =]
lemma isSeqLowerSemicontinuousOn_iff {T : X → Set Y} {D : Set X} :
    IsSeqLowerSemicontinuousOn T D ↔
      ∀ x₀ ∈ D, ∀ (xs : ℕ → X), (∀ n, xs n ∈ D) → Tendsto xs atTop (𝓝 x₀) →
        ∀ y₀ ∈ T x₀, ∃ (ys : ℕ → Y), (∀ n, ys n ∈ T (xs n)) ∧ Tendsto ys atTop (𝓝 y₀) :=
  Iff.rfl

/-- A set-valued map `T : X → Set Y` is *sequentially lower semicontinuous* if it is sequentially
lower semicontinuous on `Set.univ`. -/
@[expose]
def IsSeqLowerSemicontinuous (T : X → Set Y) : Prop :=
  IsSeqLowerSemicontinuousOn T Set.univ

/-- Definitional equation for `IsSeqLowerSemicontinuous`. -/
lemma isSeqLowerSemicontinuous_def (T : X → Set Y) :
    IsSeqLowerSemicontinuous T = IsSeqLowerSemicontinuousOn T Set.univ :=
  rfl

/-- Equivalence between `IsSeqLowerSemicontinuous T` and `IsSeqLowerSemicontinuousOn T Set.univ`. -/
lemma isSeqLowerSemicontinuous_iff_on_univ {T : X → Set Y} :
    IsSeqLowerSemicontinuous T ↔ IsSeqLowerSemicontinuousOn T Set.univ :=
  Iff.rfl

/-- Characterization of global sequential lower semicontinuity `IsSeqLowerSemicontinuous`. -/
@[grind =]
lemma isSeqLowerSemicontinuous_iff {T : X → Set Y} :
    IsSeqLowerSemicontinuous T ↔
      ∀ x₀ : X, ∀ (xs : ℕ → X), Tendsto xs atTop (𝓝 x₀) →
        ∀ y₀ ∈ T x₀, ∃ (ys : ℕ → Y), (∀ n, ys n ∈ T (xs n)) ∧ Tendsto ys atTop (𝓝 y₀) := by
  simp [IsSeqLowerSemicontinuous, isSeqLowerSemicontinuousOn_iff]

/-- Sequential lower semicontinuity is anti-monotone in the domain set. -/
theorem IsSeqLowerSemicontinuousOn.mono {T : X → Set Y} {D₁ D₂ : Set X}
    (h : IsSeqLowerSemicontinuousOn T D₂) (hsub : D₁ ⊆ D₂) :
    IsSeqLowerSemicontinuousOn T D₁ :=
  fun x₀ hx₀ xs hxsD hxs y₀ hy₀ ↦ h x₀ (hsub hx₀) xs (fun n ↦ hsub (hxsD n)) hxs y₀ hy₀

/-- Global sequential lower semicontinuity restricts to any domain `D : Set X`. -/
theorem IsSeqLowerSemicontinuous.isSeqLowerSemicontinuousOn {T : X → Set Y}
    (h : IsSeqLowerSemicontinuous T) (D : Set X) : IsSeqLowerSemicontinuousOn T D :=
  (isSeqLowerSemicontinuous_iff_on_univ.mp h).mono (Set.subset_univ D)

/-- Sequential lower semicontinuity on `D` is preserved under pointwise equality on `D`. -/
theorem IsSeqLowerSemicontinuousOn.congr {T₁ T₂ : X → Set Y} {D : Set X}
    (h : IsSeqLowerSemicontinuousOn T₁ D) (heq : ∀ x ∈ D, T₁ x = T₂ x) :
    IsSeqLowerSemicontinuousOn T₂ D := by
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  obtain ⟨ys, hmem, hlim⟩ := h x₀ hx₀ xs hxsD hxs y₀ (heq x₀ hx₀ ▸ hy₀)
  exact ⟨ys, fun n ↦ heq (xs n) (hxsD n) ▸ hmem n, hlim⟩

/-- Every set-valued map is sequentially lower semicontinuous on the empty domain. -/
theorem isSeqLowerSemicontinuousOn_empty (T : X → Set Y) : IsSeqLowerSemicontinuousOn T ∅ :=
  fun _ hx₀ ↦ False.elim hx₀

/-- Constant set-valued maps are sequentially lower semicontinuous on any domain. -/
theorem isSeqLowerSemicontinuousOn_const (S : Set Y) (D : Set X) :
    IsSeqLowerSemicontinuousOn (fun _ : X ↦ S) D :=
  fun _ _ _ _ _ y₀ hy₀ ↦ ⟨fun _ ↦ y₀, fun _ ↦ hy₀, tendsto_const_nhds⟩

/-- Constant set-valued maps are globally sequentially lower semicontinuous. -/
theorem isSeqLowerSemicontinuous_const (S : Set Y) :
    IsSeqLowerSemicontinuous (fun _ : X ↦ S) :=
  isSeqLowerSemicontinuousOn_const S Set.univ

/-- Any set-valued map taking empty values on `D` is sequentially lower semicontinuous on `D`. -/
theorem isSeqLowerSemicontinuousOn_empty_values {T : X → Set Y} {D : Set X}
    (hemp : ∀ x ∈ D, T x = ∅) : IsSeqLowerSemicontinuousOn T D := by
  intro x₀ hx₀ _ _ _ y₀ hy₀
  rw [hemp x₀ hx₀] at hy₀
  exact False.elim hy₀

/-- A single-valued map continuous on `D` induces a sequentially lower semicontinuous singleton
map on `D`. -/
theorem isSeqLowerSemicontinuousOn_singleton {f : X → Y} {D : Set X} (hf : ContinuousOn f D) :
    IsSeqLowerSemicontinuousOn (fun x ↦ {f x}) D := by
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  rw [Set.mem_singleton_iff] at hy₀
  subst hy₀
  refine ⟨fun n ↦ f (xs n), fun _ ↦ Set.mem_singleton _, ?_⟩
  exact (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxs, Eventually.of_forall hxsD⟩)

/-- Pointwise binary union preserves sequential lower semicontinuity. -/
theorem IsSeqLowerSemicontinuousOn.union {T₁ T₂ : X → Set Y} {D : Set X}
    (h₁ : IsSeqLowerSemicontinuousOn T₁ D) (h₂ : IsSeqLowerSemicontinuousOn T₂ D) :
    IsSeqLowerSemicontinuousOn (fun x ↦ T₁ x ∪ T₂ x) D := by
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  rcases hy₀ with hy₁ | hy₂
  · obtain ⟨ys, hmem, hlim⟩ := h₁ x₀ hx₀ xs hxsD hxs y₀ hy₁
    exact ⟨ys, fun n ↦ Or.inl (hmem n), hlim⟩
  · obtain ⟨ys, hmem, hlim⟩ := h₂ x₀ hx₀ xs hxsD hxs y₀ hy₂
    exact ⟨ys, fun n ↦ Or.inr (hmem n), hlim⟩

/-- Pointwise indexed union preserves sequential lower semicontinuity. -/
theorem isSeqLowerSemicontinuousOn_iUnion {ι : Sort*} {T : ι → X → Set Y} {D : Set X}
    (h : ∀ i, IsSeqLowerSemicontinuousOn (T i) D) :
    IsSeqLowerSemicontinuousOn (fun x ↦ ⋃ i, T i x) D := by
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy₀
  obtain ⟨ys, hmem, hlim⟩ := h i x₀ hx₀ xs hxsD hxs y₀ hyi
  exact ⟨ys, fun n ↦ Set.mem_iUnion.mpr ⟨i, hmem n⟩, hlim⟩

/-- Cartesian product `x ↦ T₁ x ×ˢ T₂ x` preserves sequential lower semicontinuity. -/
theorem IsSeqLowerSemicontinuousOn.prod {T₁ : X → Set Y} {T₂ : X → Set Z} {D : Set X}
    (h₁ : IsSeqLowerSemicontinuousOn T₁ D) (h₂ : IsSeqLowerSemicontinuousOn T₂ D) :
    IsSeqLowerSemicontinuousOn (fun x ↦ T₁ x ×ˢ T₂ x) D := by
  intro x₀ hx₀ xs hxsD hxs ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  obtain ⟨ys₁, hmem₁, hlim₁⟩ := h₁ x₀ hx₀ xs hxsD hxs y₁ hy₁
  obtain ⟨ys₂, hmem₂, hlim₂⟩ := h₂ x₀ hx₀ xs hxsD hxs y₂ hy₂
  exact ⟨fun n ↦ (ys₁ n, ys₂ n), fun n ↦ ⟨hmem₁ n, hmem₂ n⟩, hlim₁.prodMk_nhds hlim₂⟩

/-- Pre-composition with a continuous map preserves sequential lower semicontinuity. -/
theorem IsSeqLowerSemicontinuousOn.comp_continuousOn {T : Z → Set Y} {E : Set Z} {g : X → Z}
    {D : Set X} (hT : IsSeqLowerSemicontinuousOn T E) (hg : ContinuousOn g D)
    (hmap : Set.MapsTo g D E) : IsSeqLowerSemicontinuousOn (fun x ↦ T (g x)) D := by
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  have hgs : Tendsto (fun n ↦ g (xs n)) atTop (𝓝 (g x₀)) :=
    (hg x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hxs, Eventually.of_forall hxsD⟩)
  exact hT (g x₀) (hmap hx₀) (fun n ↦ g (xs n)) (fun n ↦ hmap (hxsD n)) hgs y₀ hy₀

/-- Pushing forward along a continuous map preserves sequential lower semicontinuity. -/
theorem IsSeqLowerSemicontinuousOn.image_continuous {T : X → Set Y} {D : Set X}
    (hT : IsSeqLowerSemicontinuousOn T D) {f : Y → Z} (hf : Continuous f) :
    IsSeqLowerSemicontinuousOn (fun x ↦ f '' T x) D := by
  intro x₀ hx₀ xs hxsD hxs z₀ ⟨y₀, hy₀, hfy⟩
  subst hfy
  obtain ⟨ys, hmem, hlim⟩ := hT x₀ hx₀ xs hxsD hxs y₀ hy₀
  exact ⟨fun n ↦ f (ys n), fun n ↦ Set.mem_image_of_mem f (hmem n), (hf.tendsto y₀).comp hlim⟩

/-- If `T` is sequentially lower semicontinuous on `D` and nonempty at some `x₀ ∈ D`, then `T x`
is nonempty for every `x ∈ D`. -/
theorem IsSeqLowerSemicontinuousOn.nonempty_of_mem {T : X → Set Y} {D : Set X}
    (h : IsSeqLowerSemicontinuousOn T D) {x₀ : X} (hx₀ : x₀ ∈ D) (hne₀ : (T x₀).Nonempty) :
    ∀ x ∈ D, (T x).Nonempty := by
  intro x hx
  obtain ⟨y₀, hy₀⟩ := hne₀
  let xs : ℕ → X := fun n ↦ if n = 0 then x else x₀
  have hxsD : ∀ n, xs n ∈ D := fun n ↦ by by_cases hn : n = 0 <;> simp [xs, hn, hx, hx₀]
  have hxs : Tendsto xs atTop (𝓝 x₀) :=
    tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ by simp [xs, hn])
  obtain ⟨ys, hmem, _⟩ := h x₀ hx₀ xs hxsD hxs y₀ hy₀
  exact ⟨ys 0, by simpa [xs] using hmem 0⟩

/-! ### Equivalence with `LowerHemicontinuousOn` -/

/-- On a domain `D` with first-countable subspace topology, sequential lower semicontinuity
implies lower hemicontinuity. -/
theorem IsSeqLowerSemicontinuousOn.lowerHemicontinuousOn {T : X → Set Y} {D : Set X}
    [FirstCountableTopology D] (h : IsSeqLowerSemicontinuousOn T D) :
    LowerHemicontinuousOn T D := by
  rw [← lowerHemicontinuous_restrict_iff]
  intro x₀
  refine LowerHemicontinuousAt.of_sequences fun xs hxs y₀ hy₀ ↦ ?_
  exact h x₀.1 x₀.2 (fun n ↦ (xs n).1) (fun n ↦ (xs n).2)
    ((continuous_subtype_val.tendsto x₀).comp hxs) y₀ hy₀

/-- On a first-countable space `X`, global sequential lower semicontinuity implies global lower
hemicontinuity. -/
theorem IsSeqLowerSemicontinuous.lowerHemicontinuous [FirstCountableTopology X]
    {T : X → Set Y} (h : IsSeqLowerSemicontinuous T) : LowerHemicontinuous T :=
  lowerHemicontinuousOn_univ_iff.mp
    (IsSeqLowerSemicontinuousOn.lowerHemicontinuousOn (isSeqLowerSemicontinuous_iff_on_univ.mp h))

/-- If `T` is lower hemicontinuous on `D` with nonempty values on `D` and `Y` is first-countable,
then `T` is sequentially lower semicontinuous on `D`. -/
theorem LowerHemicontinuousOn.isSeqLowerSemicontinuousOn [FirstCountableTopology Y]
    {T : X → Set Y} {D : Set X} (h : LowerHemicontinuousOn T D)
    (hne : ∀ x ∈ D, (T x).Nonempty) : IsSeqLowerSemicontinuousOn T D := by
  classical
  have h' : LowerHemicontinuous (D.domRestrict T) := lowerHemicontinuous_restrict_iff.mpr h
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  let zs : ℕ → D := fun n ↦ ⟨xs n, hxsD n⟩
  have hzs : Tendsto zs atTop (𝓝 ⟨x₀, hx₀⟩) := tendsto_subtype_rng.mpr hxs
  obtain ⟨ys', hmem, hlim⟩ := LowerHemicontinuousAt.exists_seq_tendsto (h' ⟨x₀, hx₀⟩) hzs hy₀
  let ys : ℕ → Y := fun n ↦ if ys' n ∈ T (xs n) then ys' n else (hne (xs n) (hxsD n)).some
  refine ⟨ys, fun n ↦ ?_, hlim.congr' (hmem.mono fun n hn ↦ ?_)⟩
  · by_cases hyn : ys' n ∈ T (xs n)
    · simp [ys, hyn]
    · simp [ys, hyn, (hne (xs n) (hxsD n)).some_mem]
  · change ys' n ∈ T (xs n) at hn
    simp [ys, hn]

/-- If `T` is globally lower hemicontinuous with nonempty values and `Y` is first-countable, then
`T` is globally sequentially lower semicontinuous. -/
theorem LowerHemicontinuous.isSeqLowerSemicontinuous [FirstCountableTopology Y]
    {T : X → Set Y} (h : LowerHemicontinuous T) (hne : ∀ x, (T x).Nonempty) :
    IsSeqLowerSemicontinuous T :=
  LowerHemicontinuousOn.isSeqLowerSemicontinuousOn
    (lowerHemicontinuousOn_univ_iff.mpr h) fun x _ ↦ hne x

/-- Over first-countable spaces, for a set-valued map with nonempty values on `D`, sequential lower
semicontinuity on `D` is equivalent to lower hemicontinuity on `D`. -/
theorem isSeqLowerSemicontinuousOn_iff_lowerHemicontinuousOn
    {T : X → Set Y} {D : Set X} [FirstCountableTopology D] [FirstCountableTopology Y]
    (hne : ∀ x ∈ D, (T x).Nonempty) :
    IsSeqLowerSemicontinuousOn T D ↔ LowerHemicontinuousOn T D :=
  ⟨fun h ↦ h.lowerHemicontinuousOn, fun h ↦ LowerHemicontinuousOn.isSeqLowerSemicontinuousOn h hne⟩

/-- Over first-countable spaces, without assuming nonempty values, sequential lower semicontinuity
on `D` is equivalent to lower hemicontinuity on `D` together with the dichotomy that either all
values of `T` on `D` are empty or all values of `T` on `D` are nonempty. -/
theorem isSeqLowerSemicontinuousOn_iff_lowerHemicontinuousOn_and
    {T : X → Set Y} {D : Set X} [FirstCountableTopology D] [FirstCountableTopology Y] :
    IsSeqLowerSemicontinuousOn T D ↔
      LowerHemicontinuousOn T D ∧ ((∀ x ∈ D, T x = ∅) ∨ (∀ x ∈ D, (T x).Nonempty)) := by
  constructor
  · intro h
    refine ⟨h.lowerHemicontinuousOn, ?_⟩
    by_cases hex : ∃ x₀ ∈ D, (T x₀).Nonempty
    · obtain ⟨x₀, hx₀, hne₀⟩ := hex
      exact Or.inr (h.nonempty_of_mem hx₀ hne₀)
    · push Not at hex
      exact Or.inl hex
  · rintro ⟨h, hemp | hne⟩
    · exact isSeqLowerSemicontinuousOn_empty_values hemp
    · exact LowerHemicontinuousOn.isSeqLowerSemicontinuousOn h hne

/-- Over first-countable spaces, for a set-valued map with nonempty values everywhere, global
sequential lower semicontinuity is equivalent to global lower hemicontinuity. -/
theorem isSeqLowerSemicontinuous_iff_lowerHemicontinuous
    [FirstCountableTopology X] [FirstCountableTopology Y]
    {T : X → Set Y} (hne : ∀ x, (T x).Nonempty) :
    IsSeqLowerSemicontinuous T ↔ LowerHemicontinuous T :=
  ⟨fun h ↦ h.lowerHemicontinuous, fun h ↦ LowerHemicontinuous.isSeqLowerSemicontinuous h hne⟩

/-- Over a domain `D` with first-countable subspace topology, a singleton set-valued map
`x ↦ {f x}` is sequentially lower semicontinuous on `D` if and only if `f` is continuous on
`D`. -/
theorem isSeqLowerSemicontinuousOn_singleton_iff {f : X → Y} {D : Set X}
    [FirstCountableTopology D] :
    IsSeqLowerSemicontinuousOn (fun x ↦ {f x}) D ↔ ContinuousOn f D :=
  ⟨fun h ↦ lowerHemicontinuousOn_singleton_iff.mp h.lowerHemicontinuousOn,
    isSeqLowerSemicontinuousOn_singleton⟩

/-- Over a first-countable space `X`, `x ↦ {f x}` is globally sequentially lower semicontinuous
if and only if `f` is continuous. -/
theorem isSeqLowerSemicontinuous_singleton_iff {f : X → Y} [FirstCountableTopology X] :
    IsSeqLowerSemicontinuous (fun x ↦ {f x}) ↔ Continuous f :=
  ⟨fun h ↦ lowerHemicontinuous_singleton_iff.mp h.lowerHemicontinuous, fun hf ↦
    isSeqLowerSemicontinuous_iff_on_univ.mpr (isSeqLowerSemicontinuousOn_singleton hf.continuousOn)⟩

end SeqLowerSemicontinuous

/-! ### Convex-graph lower semicontinuity on intervals -/

section ConvexGraph

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mem_of_convex_graph_left {a b : ℝ} {T : ℝ → Set E}
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1})
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hlt : x < x₀)
    {y₀ c : E} (hy₀ : y₀ ∈ T x₀) (hc : c ∈ T a) :
    let t := (x - a) / (x₀ - a)
    (t • y₀ + (1 - t) • c) ∈ T x ∧
      ‖(t • y₀ + (1 - t) • c) - y₀‖ = ((x₀ - x) / (x₀ - a)) * ‖c - y₀‖ := by
  intro t
  have hxa : 0 < x₀ - a := sub_pos.mpr (lt_of_le_of_lt hx.1 hlt)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hxa.le
  have ht1_eq : 1 - t = (x₀ - x) / (x₀ - a) := by
    dsimp [t]
    field_simp
    ring
  have ht1 : 0 ≤ 1 - t := by
    rw [ht1_eq]
    exact div_nonneg (sub_nonneg.mpr hlt.le) hxa.le
  have hx₀m : (x₀, y₀) ∈ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1} := ⟨hx₀, hy₀⟩
  have ham : (a, c) ∈ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1} :=
    ⟨⟨le_rfl, hx₀.1.trans hx₀.2⟩, hc⟩
  have hmem := hconv hx₀m ham ht0 ht1 (add_sub_cancel t 1)
  have hfst : (t • (x₀, y₀) + (1 - t) • (a, c)).1 = x := by
    change t * x₀ + (1 - t) * a = x
    dsimp [t]
    field_simp
    ring
  have hsnd : t • y₀ + (1 - t) • c ∈ T x := by
    change (t • (x₀, y₀) + (1 - t) • (a, c)).2 ∈ T x
    rw [← hfst]
    exact hmem.2
  refine ⟨hsnd, ?_⟩
  have hsub : (t • y₀ + (1 - t) • c) - y₀ = (1 - t) • (c - y₀) := by module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht1, ht1_eq]

private lemma mem_of_convex_graph_right {a b : ℝ} {T : ℝ → Set E}
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1})
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hlt : x₀ < x)
    {y₀ c : E} (hy₀ : y₀ ∈ T x₀) (hc : c ∈ T b) :
    let t := (b - x) / (b - x₀)
    (t • y₀ + (1 - t) • c) ∈ T x ∧
      ‖(t • y₀ + (1 - t) • c) - y₀‖ = ((x - x₀) / (b - x₀)) * ‖c - y₀‖ := by
  intro t
  have hbx : 0 < b - x₀ := sub_pos.mpr (lt_of_lt_of_le hlt hx.2)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) hbx.le
  have ht1_eq : 1 - t = (x - x₀) / (b - x₀) := by
    dsimp [t]
    field_simp
    ring
  have ht1 : 0 ≤ 1 - t := by
    rw [ht1_eq]
    exact div_nonneg (sub_nonneg.mpr hlt.le) hbx.le
  have hx₀m : (x₀, y₀) ∈ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1} := ⟨hx₀, hy₀⟩
  have hbm : (b, c) ∈ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1} :=
    ⟨⟨hx₀.1.trans hx₀.2, le_rfl⟩, hc⟩
  have hmem := hconv hx₀m hbm ht0 ht1 (add_sub_cancel t 1)
  have hfst : (t • (x₀, y₀) + (1 - t) • (b, c)).1 = x := by
    change t * x₀ + (1 - t) * b = x
    dsimp [t]
    field_simp
    ring
  have hsnd : t • y₀ + (1 - t) • c ∈ T x := by
    change (t • (x₀, y₀) + (1 - t) • (b, c)).2 ∈ T x
    rw [← hfst]
    exact hmem.2
  refine ⟨hsnd, ?_⟩
  have hsub : (t • y₀ + (1 - t) • c) - y₀ = (1 - t) • (c - y₀) := by module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht1, ht1_eq]

private lemma seq_of_convex_graph_bound {a b : ℝ} {T : ℝ → Set E}
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1})
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) {xs : ℕ → ℝ} (hxsD : ∀ n, xs n ∈ Set.Icc a b)
    (hxs : Tendsto xs atTop (𝓝 x₀)) {y₀ : E} (hy₀ : y₀ ∈ T x₀)
    {ca cb : ℕ → E} (hca : ∀ n, ca n ∈ T a) (hcb : ∀ n, cb n ∈ T b)
    {R : ℝ} (hRa : ∀ n, ‖ca n‖ ≤ R) (hRb : ∀ n, ‖cb n‖ ≤ R) :
    ∃ (ys : ℕ → E), (∀ n, ys n ∈ T (xs n)) ∧ Tendsto ys atTop (𝓝 y₀) := by
  let ys : ℕ → E := fun n ↦
    if xs n < x₀ then ((xs n - a) / (x₀ - a)) • y₀ + (1 - (xs n - a) / (x₀ - a)) • ca n
    else if x₀ < xs n then ((b - xs n) / (b - x₀)) • y₀ + (1 - (b - xs n) / (b - x₀)) • cb n
    else y₀
  let m : ℝ :=
    if x₀ = a then (if x₀ = b then 1 else b - x₀)
    else (if x₀ = b then x₀ - a else min (x₀ - a) (b - x₀))
  have hm_pos : 0 < m := by
    dsimp only [m]
    split_ifs with hxa hxb hxb2
    · exact zero_lt_one
    · exact sub_pos.mpr (lt_of_le_of_ne hx₀.2 hxb)
    · exact sub_pos.mpr (lt_of_le_of_ne hx₀.1 (Ne.symm hxa))
    · exact lt_min (sub_pos.mpr (lt_of_le_of_ne hx₀.1 (Ne.symm hxa)))
        (sub_pos.mpr (lt_of_le_of_ne hx₀.2 hxb2))
  have hmem : ∀ n, ys n ∈ T (xs n) := fun n ↦ by
    by_cases hlt : xs n < x₀
    · simp only [ys, hlt, ↓reduceIte]
      exact (mem_of_convex_graph_left hconv hx₀ (hxsD n) hlt hy₀ (hca n)).1
    · by_cases hgt : x₀ < xs n
      · simp only [ys, hlt, hgt, ↓reduceIte]
        exact (mem_of_convex_graph_right hconv hx₀ (hxsD n) hgt hy₀ (hcb n)).1
      · have heq : xs n = x₀ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        simp only [ys, hlt, hgt, ↓reduceIte]
        rwa [heq]
  have hbound : ∀ n, ‖ys n - y₀‖ ≤ (|xs n - x₀| / m) * (max 0 R + ‖y₀‖) := fun n ↦ by
    by_cases hlt : xs n < x₀
    · simp only [ys, hlt, ↓reduceIte]
      rw [(mem_of_convex_graph_left hconv hx₀ (hxsD n) hlt hy₀ (hca n)).2]
      have hx₀a : x₀ ≠ a := (lt_of_le_of_lt (hxsD n).1 hlt).ne'
      have hm_le : m ≤ x₀ - a := by
        simp only [m, hx₀a, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      have hdiv : (x₀ - xs n) / (x₀ - a) ≤ |xs n - x₀| / m := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) hm_pos hm_le
      have hnorm : ‖ca n - y₀‖ ≤ max 0 R + ‖y₀‖ :=
        (norm_sub_le _ _).trans (add_le_add ((hRa n).trans (le_max_right 0 R)) le_rfl)
      exact mul_le_mul hdiv hnorm (norm_nonneg _) (div_nonneg (abs_nonneg _) hm_pos.le)
    · by_cases hgt : x₀ < xs n
      · simp only [ys, hlt, hgt, ↓reduceIte]
        rw [(mem_of_convex_graph_right hconv hx₀ (hxsD n) hgt hy₀ (hcb n)).2]
        have hx₀b : x₀ ≠ b := (lt_of_lt_of_le hgt (hxsD n).2).ne
        have hm_le : m ≤ b - x₀ := by
          simp only [m, hx₀b, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact min_le_right _ _
        have hdiv : (xs n - x₀) / (b - x₀) ≤ |xs n - x₀| / m := by
          rw [abs_of_pos (sub_pos.mpr hgt)]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr hgt.le) hm_pos hm_le
        have hnorm : ‖cb n - y₀‖ ≤ max 0 R + ‖y₀‖ :=
          (norm_sub_le _ _).trans (add_le_add ((hRb n).trans (le_max_right 0 R)) le_rfl)
        exact mul_le_mul hdiv hnorm (norm_nonneg _) (div_nonneg (abs_nonneg _) hm_pos.le)
      · simp only [ys, hlt, hgt, ↓reduceIte, sub_self, norm_zero]
        positivity
  refine ⟨ys, hmem, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    hbound ?_)⟩
  have hlim : Tendsto (fun n ↦ (|xs n - x₀| / m) * (max 0 R + ‖y₀‖)) atTop
      (𝓝 ((|x₀ - x₀| / m) * (max 0 R + ‖y₀‖))) :=
    (((continuous_abs.continuousAt.tendsto.comp (hxs.sub tendsto_const_nhds)).div_const m).mul_const
      (max 0 R + ‖y₀‖))
  simpa using hlim

/-- If `T : ℝ → Set E` has nonempty values on `Set.Icc a b` (`a ≤ b`), a convex restricted graph
on `Set.Icc a b`, and bounded endpoint values `T a ∪ T b`, then `T` is sequentially lower
semicontinuous on `Set.Icc a b`. -/
theorem isSeqLowerSemicontinuousOn_of_convex_graph {a b : ℝ} (hab : a ≤ b) {T : ℝ → Set E}
    (hne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1})
    (hbdd : Bornology.IsBounded (T a ∪ T b)) :
    IsSeqLowerSemicontinuousOn T (Set.Icc a b) := by
  classical
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨fun _ ↦ y₀, fun n ↦ ?_, tendsto_const_nhds⟩
    have hx0a : x₀ = a := le_antisymm hx₀.2 hx₀.1
    have hxna : xs n = a := le_antisymm (hxsD n).2 (hxsD n).1
    rwa [hxna, ← hx0a]
  · obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    exact seq_of_convex_graph_bound hconv hx₀ hxsD hxs hy₀
      (fun _ ↦ (hne a ⟨le_rfl, hlt.le⟩).some_mem)
      (fun _ ↦ (hne b ⟨hlt.le, le_rfl⟩).some_mem)
      (fun _ ↦ hR _ (Set.mem_union_left _ (hne a ⟨le_rfl, hlt.le⟩).some_mem))
      (fun _ ↦ hR _ (Set.mem_union_right _ (hne b ⟨hlt.le, le_rfl⟩).some_mem))

/-- If `T : ℝ → Set E` has nonempty values on `Set.Icc a b` (`a ≤ b`), a convex restricted graph
on `Set.Icc a b`, and bounded endpoint values `T a ∪ T b`, then `T` is lower hemicontinuous on
`Set.Icc a b`. -/
theorem lowerHemicontinuousOn_of_convex_graph {a b : ℝ} (hab : a ≤ b) {T : ℝ → Set E}
    (hne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1})
    (hbdd : Bornology.IsBounded (T a ∪ T b)) :
    LowerHemicontinuousOn T (Set.Icc a b) :=
  (isSeqLowerSemicontinuousOn_of_convex_graph hab hne hconv hbdd).lowerHemicontinuousOn

/-- On any closed real interval `Set.Icc a b`, nonempty values and a convex restricted graph
already imply sequential lower semicontinuity on `Set.Icc a b` without assuming boundedness of
`T a ∪ T b`. -/
theorem isSeqLowerSemicontinuousOn_of_convex_graph_of_nonempty {a b : ℝ} {T : ℝ → Set E}
    (hne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1}) :
    IsSeqLowerSemicontinuousOn T (Set.Icc a b) := by
  classical
  intro x₀ hx₀ xs hxsD hxs y₀ hy₀
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  let ca : E := (hne a ⟨le_rfl, hab⟩).some
  let cb : E := (hne b ⟨hab, le_rfl⟩).some
  exact seq_of_convex_graph_bound hconv hx₀ hxsD hxs hy₀
    (fun _ ↦ (hne a ⟨le_rfl, hab⟩).some_mem)
    (fun _ ↦ (hne b ⟨hab, le_rfl⟩).some_mem)
    (fun _ ↦ le_max_left ‖ca‖ ‖cb‖)
    (fun _ ↦ le_max_right ‖ca‖ ‖cb‖)

/-- On any closed real interval `Set.Icc a b`, nonempty values and a convex restricted graph imply
lower hemicontinuity on `Set.Icc a b` without assuming boundedness of `T a ∪ T b`. -/
theorem lowerHemicontinuousOn_of_convex_graph_of_nonempty {a b : ℝ} {T : ℝ → Set E}
    (hne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hconv : Convex ℝ {p : ℝ × E | p.1 ∈ Set.Icc a b ∧ p.2 ∈ T p.1}) :
    LowerHemicontinuousOn T (Set.Icc a b) :=
  (isSeqLowerSemicontinuousOn_of_convex_graph_of_nonempty hne hconv).lowerHemicontinuousOn

end ConvexGraph

/-! ### Nontrivial positive and sharpness witnesses -/

section Witnesses

private lemma convex_graph_Icc_self_one :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc p.1 1} := by
  intro p hp q hq u v hu hv huv
  rcases hp with ⟨⟨hp0, hp1⟩, hple, hpy1⟩
  rcases hq with ⟨⟨hq0, hq1⟩, hqle, hqy1⟩
  change (0 ≤ u * p.1 + v * q.1 ∧ u * p.1 + v * q.1 ≤ 1) ∧
    (u * p.1 + v * q.1 ≤ u * p.2 + v * q.2 ∧ u * p.2 + v * q.2 ≤ 1)
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Positive witness: `x ↦ Set.Icc x 1` is sequentially lower semicontinuous on `Set.Icc 0 1`. -/
theorem isSeqLowerSemicontinuousOn_Icc_self_one :
    IsSeqLowerSemicontinuousOn (fun x : ℝ ↦ Set.Icc x (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
  isSeqLowerSemicontinuousOn_of_convex_graph zero_le_one
    (fun _ hx ↦ ⟨1, hx.2, le_rfl⟩) convex_graph_Icc_self_one
    ((isBounded_Icc 0 1).union (isBounded_Icc 1 1))

/-- Positive witness: `x ↦ Set.Icc x 1` is lower hemicontinuous on `Set.Icc 0 1`. -/
theorem lowerHemicontinuousOn_Icc_self_one :
    LowerHemicontinuousOn (fun x : ℝ ↦ Set.Icc x (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
  isSeqLowerSemicontinuousOn_Icc_self_one.lowerHemicontinuousOn

/-- Sharpness witness without convex graph: the step map `x ↦ if x ≤ 0 then {0} else {1}` fails
sequential lower semicontinuity on `Set.Icc 0 1`. -/
theorem not_isSeqLowerSemicontinuousOn_step_Icc :
    ¬ IsSeqLowerSemicontinuousOn
      (fun x : ℝ ↦ if x ≤ 0 then ({0} : Set ℝ) else {1}) (Set.Icc (0 : ℝ) 1) := by
  intro hseq
  let xs : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hxsD : ∀ n, xs n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  obtain ⟨ys, hmem, hlim⟩ := hseq 0 ⟨le_rfl, zero_le_one⟩ xs hxsD
    tendsto_one_div_add_atTop_nhds_zero_nat 0 (by simp)
  have hy1 : ys = fun _ ↦ 1 := funext fun n ↦ by
    have hpos : ¬ xs n ≤ 0 := not_le.mpr (by dsimp [xs]; positivity)
    simpa [hpos] using hmem n
  rw [hy1] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)

/-- Sharpness witness without convex graph: the step map `x ↦ if x ≤ 0 then {0} else {1}` fails
lower hemicontinuity on `Set.Icc 0 1`. -/
theorem not_lowerHemicontinuousOn_step_Icc :
    ¬ LowerHemicontinuousOn
      (fun x : ℝ ↦ if x ≤ 0 then ({0} : Set ℝ) else {1}) (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isSeqLowerSemicontinuousOn_step_Icc
    (LowerHemicontinuousOn.isSeqLowerSemicontinuousOn h fun x _ ↦ by split_ifs <;> exact ⟨_, rfl⟩)

/-- Sharpness witness for nonempty values in `LowerHemicontinuousOn.isSeqLowerSemicontinuousOn`:
`x ↦ if |x| < 1 then {0} else ∅` is globally lower hemicontinuous yet fails sequential lower
semicontinuity on `Set.univ`. -/
theorem lowerHemicontinuousOn_and_not_isSeqLowerSemicontinuousOn_empty_outside_ball :
    let T : ℝ → Set ℝ := fun x ↦ if |x| < 1 then {0} else ∅
    LowerHemicontinuousOn T Set.univ ∧ ¬ IsSeqLowerSemicontinuousOn T Set.univ := by
  intro T
  refine ⟨?_, ?_⟩
  · rw [lowerHemicontinuousOn_iff]
    intro x _
    rw [lowerHemicontinuousWithinAt_iff]
    intro u _ ⟨y, hyT, hyu⟩
    by_cases hx : |x| < 1
    · have hy0 : y = 0 := by simpa [T, hx] using hyT
      have hopen : IsOpen {z : ℝ | |z| < 1} := isOpen_lt continuous_abs continuous_const
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx)] with z hz
      exact ⟨0, by simp [T, hz], hy0 ▸ hyu⟩
    · simp [T, hx] at hyT
  · intro hseq
    let xs : ℕ → ℝ := fun n ↦ if n = 0 then (2 : ℝ) else 0
    have hxs : Tendsto xs atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ by simp [xs, hn])
    obtain ⟨ys, hmem, _⟩ := hseq 0 (Set.mem_univ _) xs (fun _ ↦ Set.mem_univ _) hxs 0
      (by simp [T])
    have h2 := hmem 0
    norm_num [T, xs] at h2

/-- Sharpness witness for nonempty values in the convex-graph theorems:
`x ↦ if x = 0 then {0} else ∅` has a convex graph on `Set.Icc 0 1` and bounded endpoints
`T 0 ∪ T 1`, yet fails both sequential lower semicontinuity and lower hemicontinuity on
`Set.Icc 0 1`. -/
theorem not_lowerHemicontinuousOn_convex_graph_empty_tail :
    let T : ℝ → Set ℝ := fun x ↦ if x = 0 then {0} else ∅
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ T p.1} ∧
      Bornology.IsBounded (T 0 ∪ T 1) ∧
      ¬ IsSeqLowerSemicontinuousOn T (Set.Icc (0 : ℝ) 1) ∧
      ¬ LowerHemicontinuousOn T (Set.Icc (0 : ℝ) 1) := by
  intro T
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgr : {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ T p.1} = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hy⟩
        by_cases hx : x = 0
        · subst hx; simpa [T] using hy
        · simp [T, hx] at hy
      · rintro ⟨rfl, rfl⟩
        simp [T]
    rw [hgr]
    exact convex_singleton (0, 0)
  · simp [T]
  · intro hseq
    let xs : ℕ → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    have hxsD : ∀ n, xs n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      by_cases hn : n = 0 <;> simp [xs, hn]
    have hxs : Tendsto xs atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ by simp [xs, hn])
    obtain ⟨ys, hmem, _⟩ := hseq 0 ⟨le_rfl, zero_le_one⟩ xs hxsD hxs 0 (by simp [T])
    have h1 := hmem 0
    simp [T, xs] at h1
  · intro hlhc
    have hnhds := (lowerHemicontinuousWithinAt_iff.mp (hlhc 0 ⟨le_rfl, zero_le_one⟩))
      Set.univ isOpen_univ ⟨0, by simp [T], trivial⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    set x : ℝ := min (δ / 2) 1
    have hx_pos : 0 < x := lt_min (half_pos hδ) zero_lt_one
    have hx_dist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_pos.le, min_le_right _ _⟩
    obtain ⟨y, hyT, _⟩ := hball hx_dist hx_Icc
    simp [T, hx_pos.ne'] at hyT

end Witnesses

end PaperLib.PseudoContinuity
