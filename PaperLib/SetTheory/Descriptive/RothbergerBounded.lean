/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.StrongMeasureZero

import PaperLib.Topology.Baire.Pettis
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Rothberger Boundedness, Kysiak–Fremlin, and Galvin–Mycielski–Solovay

This module develops Rothberger's covering property $C''$ (Rothberger boundedness) in topological
groups (`PaperLib.Descriptive.IsRothbergerBounded`,
`PaperLib.Descriptive.IsAddRothbergerBounded`), its equivalence with Borel's strong measure zero
(`Descriptive.IsStrongMeasureZeroSet`, `Descriptive.IsStrongMeasureZeroReal`) on groups equipped
with left-invariant pseudometrics and on $\mathbb{R}$, meager product-avoiding and sum-avoiding
sets (`PaperLib.Descriptive.IsMeagreProductAvoiding`,
`PaperLib.Descriptive.IsMeagreSumAvoiding`), comeager and dense-$G_\delta$ translation
characterizations in Baire topological groups, compact absorption in locally compact regular
topological groups, the Kysiak–Fremlin theorem on locally compact second-countable regular
topological groups, and the Galvin–Mycielski–Solovay theorem on $\mathbb{R}$, unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Descriptive.IsRothbergerBounded`: Rothberger's covering property $C''$ in a group
  equipped with a topology (`PaperLib.Descriptive.IsAddRothbergerBounded` in additive notation).
* `PaperLib.Descriptive.IsMeagreProductAvoiding`: meager product-avoidance in a group equipped with
  a topology (`PaperLib.Descriptive.IsMeagreSumAvoiding` in additive notation).

## Main results

* `PaperLib.Descriptive.isRothbergerBounded_iff`, `PaperLib.Descriptive.IsRothbergerBounded.iUnion`,
  `PaperLib.Descriptive.isRothbergerBounded_of_countable`,
  `PaperLib.Descriptive.IsRothbergerBounded.image_of_continuousAt_one_monoidHom`: $\sigma$-ideal
  and continuous homomorphism closure of Rothberger boundedness.
* `PaperLib.Descriptive.isRothbergerBounded_iff_isStrongMeasureZeroSet_of_isometry_mul_left`,
  `PaperLib.Descriptive.isAddRothbergerBounded_iff_isStrongMeasureZeroSet`,
  `PaperLib.Descriptive.isAddRothbergerBounded_iff_isStrongMeasureZeroReal`: agreement with Borel's
  strong measure zero in left-invariant pseudometric groups and on $\mathbb{R}$.
* `PaperLib.Descriptive.isMeagreProductAvoiding_iff`,
  `PaperLib.Descriptive.isMeagreProductAvoiding_iff_forall_mem_residual`,
  `PaperLib.Descriptive.isMeagreProductAvoiding_iff_forall_isGDelta_dense`,
  `PaperLib.Descriptive.isMeagreProductAvoiding_iff_forall_isOpen_dense`: meager
  product/sum-avoidance and Baire translation characterizations.
* `PaperLib.Descriptive.exists_finite_open_compact_closure_mul_subset`,
  `PaperLib.Descriptive.exists_list_open_compact_closure_mul_subset`,
  `PaperLib.Descriptive.isRothbergerBounded_iff_isMeagreProductAvoiding`: compact absorption and the
  Kysiak–Fremlin theorem.
* `PaperLib.Descriptive.isStrongMeasureZeroReal_iff_isMeagreSumAvoiding`,
  `PaperLib.Descriptive.isStrongMeasureZeroSet_iff_isMeagreSumAvoiding`,
  `PaperLib.Descriptive.tfae_isStrongMeasureZeroReal_isAddRothbergerBounded_isMeagreSumAvoiding`:
  the Galvin–Mycielski–Solovay theorem on $\mathbb{R}$.

## References

* F. Rothberger, *Eine Verschärfung der Eigenschaft C*, Fund. Math. **30** (1938), 50–55,
  `doi:10.4064/fm-30-1-50-55`.
* F. Galvin, J. Mycielski, and R. M. Solovay, *Strong measure zero sets*, Notices Amer. Math. Soc.
  **26** (1979), A-280; T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real
  Line*, A K Peters/CRC Press, 1995, `doi:10.1201/9781439863466`.
* D. H. Fremlin, *Measure Theory*, Vol. 2 (2010, `ISBN 0-9538129-2-8`) and Vol. 4 (2003), Torres
  Fremlin, Colchester.

## Tags

Rothberger boundedness, strong measure zero, Galvin-Mycielski-Solovay, Kysiak-Fremlin,
meager sum-avoiding, Baire space, locally compact topological group
-/

public section

namespace PaperLib.Descriptive

section RothbergerBoundedGroup

open Set Filter
open scoped Topology

/-- A subset $X \subseteq G$ of a group equipped with a topology satisfies Rothberger's covering
property $C''$, or is **Rothberger bounded** (`IsRothbergerBounded X`), if for every sequence
$U_n \in \mathcal{N}(1)$ of neighborhoods of $1$, there exist $g_n \in G$ covering $X$ by
$\bigcup_n g_n U_n$. -/
@[expose, to_additive IsAddRothbergerBounded
/-- A subset $X \subseteq G$ of an additive group equipped with a topology satisfies Rothberger's
covering property $C''$, or is **additively Rothberger bounded** (`IsAddRothbergerBounded X`), if
for every sequence $U_n \in \mathcal{N}(0)$ of neighborhoods of $0$, there exist $g_n \in G$
covering $X$ by $\bigcup_n (g_n + U_n)$. -/]
def IsRothbergerBounded {G : Type*} [Group G] [TopologicalSpace G] (X : Set G) : Prop :=
  ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) → ∃ g : ℕ → G, X ⊆ ⋃ n, (fun x ↦ g n * x) '' (U n)

/-- Definitional equality unfolding `IsRothbergerBounded`. -/
@[to_additive isAddRothbergerBounded_def
/-- Definitional equality unfolding `IsAddRothbergerBounded`. -/]
lemma isRothbergerBounded_def {G : Type*} [Group G] [TopologicalSpace G] (X : Set G) :
    IsRothbergerBounded X =
      ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) →
        ∃ g : ℕ → G, X ⊆ ⋃ n, (fun x ↦ g n * x) '' (U n) := rfl

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Defining equivalence for `IsRothbergerBounded`. -/
@[to_additive (attr := grind =) isAddRothbergerBounded_iff
/-- Defining equivalence for `IsAddRothbergerBounded`. -/]
theorem isRothbergerBounded_iff {X : Set G} :
    IsRothbergerBounded X ↔
      ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) →
        ∃ g : ℕ → G, X ⊆ ⋃ n, (fun x ↦ g n * x) '' (U n) :=
  Iff.rfl

/-- The empty subset of a group equipped with a topology is Rothberger bounded. -/
@[to_additive (attr := grind .) isAddRothbergerBounded_empty
/-- The empty subset of an additive group equipped with a topology is additively Rothberger
bounded. -/]
theorem isRothbergerBounded_empty : IsRothbergerBounded (∅ : Set G) :=
  fun _ _ ↦ ⟨fun _ ↦ 1, empty_subset _⟩

/-- Every singleton subset of a group equipped with a topology is Rothberger bounded. -/
@[to_additive (attr := grind .) isAddRothbergerBounded_singleton
/-- Every singleton subset of an additive group equipped with a topology is additively Rothberger
bounded. -/]
theorem isRothbergerBounded_singleton (x : G) : IsRothbergerBounded ({x} : Set G) :=
  fun _ hU ↦ ⟨fun _ ↦ x, singleton_subset_iff.mpr (mem_iUnion.mpr ⟨0, 1, mem_of_mem_nhds (hU 0),
    mul_one x⟩)⟩

/-- Downward monotonicity of `IsRothbergerBounded`. -/
@[to_additive /-- Downward monotonicity of `IsAddRothbergerBounded`. -/]
theorem IsRothbergerBounded.mono {X Y : Set G} (hY : IsRothbergerBounded Y) (hXY : X ⊆ Y) :
    IsRothbergerBounded X :=
  fun U hU ↦ let ⟨g, hcov⟩ := hY U hU; ⟨g, hXY.trans hcov⟩

/-- Set-difference closure of `IsRothbergerBounded`. -/
@[to_additive /-- Set-difference closure of `IsAddRothbergerBounded`. -/]
theorem IsRothbergerBounded.sdiff {X Y : Set G} (hX : IsRothbergerBounded X) :
    IsRothbergerBounded (X \ Y) :=
  hX.mono sdiff_subset

/-- Countable union closure of `IsRothbergerBounded`. -/
@[to_additive /-- Countable union closure of `IsAddRothbergerBounded`. -/]
theorem IsRothbergerBounded.iUnion {X : ℕ → Set G} (hX : ∀ n, IsRothbergerBounded (X n)) :
    IsRothbergerBounded (⋃ n, X n) := by
  intro U hU
  let e := Nat.pairEquiv
  choose g hcov using fun k ↦ hX k (fun m ↦ U (e (k, m))) (fun m ↦ hU (e (k, m)))
  refine ⟨fun n ↦ g (e.symm n).1 (e.symm n).2, iUnion_subset fun k x hx ↦ ?_⟩
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (hcov k hx)
  exact mem_iUnion.mpr ⟨e (k, m), by simpa using hxm⟩

/-- Binary union closure of `IsRothbergerBounded`. -/
@[to_additive /-- Binary union closure of `IsAddRothbergerBounded`. -/]
theorem IsRothbergerBounded.union {X Y : Set G} (hX : IsRothbergerBounded X)
    (hY : IsRothbergerBounded Y) : IsRothbergerBounded (X ∪ Y) :=
  (IsRothbergerBounded.iUnion (X := fun n ↦ if n = 0 then X else Y) fun n ↦ by
    split_ifs; exacts [hX, hY]).mono <|
    union_subset (subset_iUnion_of_subset 0 (by simp)) (subset_iUnion_of_subset 1 (by simp))

/-- Every countable subset of a group equipped with a topology is Rothberger bounded. -/
@[to_additive isAddRothbergerBounded_of_countable
/-- Every countable subset of an additive group equipped with a topology is additively Rothberger
bounded. -/]
theorem isRothbergerBounded_of_countable {X : Set G} (hX : X.Countable) :
    IsRothbergerBounded X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact isRothbergerBounded_empty
  · obtain ⟨f, rfl⟩ := hX.exists_eq_range hne
    have h_eq : range f = ⋃ n, {f n} := by ext x; simp [eq_comm]
    exact h_eq ▸ IsRothbergerBounded.iUnion fun n ↦ isRothbergerBounded_singleton (f n)

end RothbergerBoundedGroup

section RothbergerBoundedHom

open Set

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Preservation of `IsRothbergerBounded` under homomorphisms continuous at $1$. -/
@[to_additive
/-- Preservation of `IsAddRothbergerBounded` under additive homomorphisms continuous at $0$. -/]
theorem IsRothbergerBounded.image_of_continuousAt_one_monoidHom {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] {X : Set G} (hX : IsRothbergerBounded X) (φ : F)
    (hφ : ContinuousAt φ 1) : IsRothbergerBounded (φ '' X) := by
  intro V hV
  obtain ⟨g, hcov⟩ := hX (fun n ↦ φ ⁻¹' (V n)) fun n ↦ hφ.preimage_mem_nhds (by simpa using hV n)
  refine ⟨fun n ↦ φ (g n), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp (hcov hx)
  exact mem_iUnion.mpr ⟨n, φ u, hu, (map_mul φ (g n) u).symm⟩

/-- Preservation of `IsRothbergerBounded` under continuous group homomorphisms. -/
@[to_additive
/-- Preservation of `IsAddRothbergerBounded` under continuous additive group homomorphisms. -/]
theorem IsRothbergerBounded.image_of_continuous_monoidHom {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] {X : Set G} (hX : IsRothbergerBounded X) (φ : F)
    (hφ : Continuous φ) : IsRothbergerBounded (φ '' X) :=
  hX.image_of_continuousAt_one_monoidHom φ hφ.continuousAt

end RothbergerBoundedHom

section RothbergerBoundedMetricAndReal

open Set Metric _root_.Descriptive
open scoped ENNReal

/-- In any group equipped with a left-invariant pseudometric, Rothberger boundedness is equivalent
to `IsStrongMeasureZeroSet`. -/
theorem isRothbergerBounded_iff_isStrongMeasureZeroSet_of_isometry_mul_left
    {G : Type*} [Group G] [PseudoMetricSpace G]
    (hiso : ∀ g : G, Isometry (fun x : G ↦ g * x)) {X : Set G} :
    IsRothbergerBounded X ↔ IsStrongMeasureZeroSet X := by
  rw [isRothbergerBounded_iff, isStrongMeasureZeroSet_iff_ediam]
  refine ⟨fun hX ε hε ↦ ?_, fun hX U hU ↦ ?_⟩
  · obtain ⟨g, hcov⟩ := hX (fun n ↦ Metric.ball (1 : G) (ε n / 3))
      fun n ↦ Metric.ball_mem_nhds 1 (by linarith [hε n])
    refine ⟨fun n ↦ (fun x ↦ g n * x) '' Metric.ball (1 : G) (ε n / 3), hcov, fun n ↦ ?_⟩
    rw [(hiso (g n)).ediam_image]
    refine (ediam_le fun u hu v hv ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hε n)).mpr (by linarith [hε n] : 2 * (ε n / 3) < ε n))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu' : dist u 1 < ε n / 3 := Metric.mem_ball.mp hu
    have hv' : dist 1 v < ε n / 3 := by simpa [dist_comm] using Metric.mem_ball.mp hv
    linarith [dist_triangle u 1 v]
  · choose ε hε_pos hε_sub using fun n ↦ Metric.mem_nhds_iff.mp (hU n)
    obtain ⟨V, hXV, hV⟩ := hX ε hε_pos
    classical
    let g : ℕ → G := fun n ↦ if h : (V n).Nonempty then h.some else 1
    refine ⟨g, fun x hx ↦ ?_⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hXV hx)
    have hne : (V n).Nonempty := ⟨x, hxn⟩
    have hg_mem : g n ∈ V n := by simp [g, hne, hne.some_mem]
    have hed : edist x (g n) < ENNReal.ofReal (ε n) :=
      (edist_le_ediam_of_mem hxn hg_mem).trans_lt (hV n)
    have hdist : dist x (g n) < ε n := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (hε_pos n)] at hed
    refine mem_iUnion.mpr ⟨n, (g n)⁻¹ * x, hε_sub n ?_, mul_inv_cancel_left (g n) x⟩
    rw [Metric.mem_ball, ← (hiso (g n)).dist_eq, mul_inv_cancel_left, mul_one]
    exact hdist

/-- In any additive group equipped with a left-invariant pseudometric, additive Rothberger
boundedness is equivalent to `IsStrongMeasureZeroSet`. -/
theorem isAddRothbergerBounded_iff_isStrongMeasureZeroSet_of_isometry_add_left
    {G : Type*} [AddGroup G] [PseudoMetricSpace G]
    (hiso : ∀ g : G, Isometry (fun x : G ↦ g + x)) {X : Set G} :
    IsAddRothbergerBounded X ↔ IsStrongMeasureZeroSet X := by
  rw [isAddRothbergerBounded_iff, isStrongMeasureZeroSet_iff_ediam]
  refine ⟨fun hX ε hε ↦ ?_, fun hX U hU ↦ ?_⟩
  · obtain ⟨g, hcov⟩ := hX (fun n ↦ Metric.ball (0 : G) (ε n / 3))
      fun n ↦ Metric.ball_mem_nhds 0 (by linarith [hε n])
    refine ⟨fun n ↦ (fun x ↦ g n + x) '' Metric.ball (0 : G) (ε n / 3), hcov, fun n ↦ ?_⟩
    rw [(hiso (g n)).ediam_image]
    refine (ediam_le fun u hu v hv ↦ ?_).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (hε n)).mpr (by linarith [hε n] : 2 * (ε n / 3) < ε n))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu' : dist u 0 < ε n / 3 := Metric.mem_ball.mp hu
    have hv' : dist 0 v < ε n / 3 := by simpa [dist_comm] using Metric.mem_ball.mp hv
    linarith [dist_triangle u 0 v]
  · choose ε hε_pos hε_sub using fun n ↦ Metric.mem_nhds_iff.mp (hU n)
    obtain ⟨V, hXV, hV⟩ := hX ε hε_pos
    classical
    let g : ℕ → G := fun n ↦ if h : (V n).Nonempty then h.some else 0
    refine ⟨g, fun x hx ↦ ?_⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hXV hx)
    have hne : (V n).Nonempty := ⟨x, hxn⟩
    have hg_mem : g n ∈ V n := by simp [g, hne, hne.some_mem]
    have hed : edist x (g n) < ENNReal.ofReal (ε n) :=
      (edist_le_ediam_of_mem hxn hg_mem).trans_lt (hV n)
    have hdist : dist x (g n) < ε n := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (hε_pos n)] at hed
    refine mem_iUnion.mpr ⟨n, -g n + x, hε_sub n ?_, add_neg_cancel_left (g n) x⟩
    rw [Metric.mem_ball, ← (hiso (g n)).dist_eq, add_neg_cancel_left, add_zero]
    exact hdist

/-- In any seminormed additive commutative group, `IsAddRothbergerBounded` is equivalent to
`IsStrongMeasureZeroSet`. -/
theorem isAddRothbergerBounded_iff_isStrongMeasureZeroSet {G : Type*} [SeminormedAddCommGroup G]
    {X : Set G} :
    IsAddRothbergerBounded X ↔ IsStrongMeasureZeroSet X :=
  isAddRothbergerBounded_iff_isStrongMeasureZeroSet_of_isometry_add_left fun g ↦
    Isometry.of_dist_eq fun x y ↦ dist_add_left g x y

/-- Equivalence of `IsAddRothbergerBounded` and `IsStrongMeasureZeroReal` on $\mathbb{R}$. -/
theorem isAddRothbergerBounded_iff_isStrongMeasureZeroReal {X : Set ℝ} :
    IsAddRothbergerBounded X ↔ IsStrongMeasureZeroReal X :=
  isAddRothbergerBounded_iff_isStrongMeasureZeroSet.trans
    isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal

/-- The full real line $\mathbb{R}$ is not additively Rothberger bounded. -/
@[grind .]
theorem not_isAddRothbergerBounded_univ : ¬ IsAddRothbergerBounded (Set.univ : Set ℝ) :=
  fun h ↦ not_isStrongMeasureZeroReal_univ
    (isAddRothbergerBounded_iff_isStrongMeasureZeroReal.mp h)

end RothbergerBoundedMetricAndReal

section MeagreProductAvoiding

open Set
open scoped Pointwise

/-- A subset $X \subseteq G$ of a group equipped with a topology is **meager product-avoiding** if
for every meager subset $M \subseteq G$, the product set $X \cdot M$ is not equal to $G$. -/
@[expose, to_additive IsMeagreSumAvoiding
/-- A subset $X \subseteq G$ of an additive group equipped with a topology is **meager
sum-avoiding** if for every meager subset $M \subseteq G$, the sumset $X + M$ is not equal to
$G$. -/]
def IsMeagreProductAvoiding {G : Type*} [Group G] [TopologicalSpace G] (X : Set G) : Prop :=
  ∀ M : Set G, IsMeagre M → X * M ≠ Set.univ

/-- Definitional equality unfolding `IsMeagreProductAvoiding`. -/
@[to_additive isMeagreSumAvoiding_def
/-- Definitional equality unfolding `IsMeagreSumAvoiding`. -/]
lemma isMeagreProductAvoiding_def {G : Type*} [Group G] [TopologicalSpace G] (X : Set G) :
    IsMeagreProductAvoiding X = ∀ M : Set G, IsMeagre M → X * M ≠ Set.univ := rfl

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Defining equivalence for `IsMeagreProductAvoiding`. -/
@[to_additive (attr := grind =) isMeagreSumAvoiding_iff
/-- Defining equivalence for `IsMeagreSumAvoiding`. -/]
theorem isMeagreProductAvoiding_iff {X : Set G} :
    IsMeagreProductAvoiding X ↔ ∀ M : Set G, IsMeagre M → X * M ≠ Set.univ :=
  Iff.rfl

/-- The empty subset of a group equipped with a topology is meager product-avoiding. -/
@[to_additive (attr := grind .) isMeagreSumAvoiding_empty
/-- The empty subset of an additive group equipped with a topology is meager sum-avoiding. -/]
theorem isMeagreProductAvoiding_empty : IsMeagreProductAvoiding (∅ : Set G) :=
  fun _ _ ↦ by simpa using empty_ne_univ

/-- Downward monotonicity of `IsMeagreProductAvoiding`. -/
@[to_additive /-- Downward monotonicity of `IsMeagreSumAvoiding`. -/]
theorem IsMeagreProductAvoiding.mono {X Y : Set G} (hXY : X ⊆ Y) (hY : IsMeagreProductAvoiding Y) :
    IsMeagreProductAvoiding X :=
  fun M hM hXM ↦ hY M hM (univ_subset_iff.mp (hXM ▸ mul_subset_mul_right hXY))

/-- In any $T_1$ group equipped with a topology without isolated points, the full group is not
meager product-avoiding. -/
@[to_additive (attr := grind .) not_isMeagreSumAvoiding_univ
/-- In any $T_1$ additive group equipped with a topology without isolated points, the full group is
not meager sum-avoiding. -/]
theorem not_isMeagreProductAvoiding_univ [PerfectSpace G] [T1Space G] :
    ¬ IsMeagreProductAvoiding (Set.univ : Set G) :=
  fun h ↦ h {1} (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton 1)).isMeagre
    (by simp)

end MeagreProductAvoiding

section MeagreProductAvoidingTopologicalGroup

open Set Filter
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Comeager translation characterization of `IsMeagreProductAvoiding`. -/
@[to_additive isMeagreSumAvoiding_iff_forall_mem_residual
/-- Comeager translation characterization of `IsMeagreSumAvoiding`. -/]
theorem isMeagreProductAvoiding_iff_forall_mem_residual {X : Set G} :
    IsMeagreProductAvoiding X ↔
      ∀ H : Set G, H ∈ residual G → ∃ h : G, (fun x ↦ h * x) '' X ⊆ H := by
  have h_not_mem {M : Set G} {z : G} : z ∉ X * M ↔ (fun x ↦ z⁻¹ * x) '' X ⊆ (M⁻¹)ᶜ := by
    rw [Set.mem_mul, not_exists]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩ hm
      rw [Set.mem_inv, mul_inv_rev, inv_inv] at hm
      exact h x ⟨hx, x⁻¹ * z, hm, by simp⟩
    · rintro h x ⟨hx, m, hm, rfl⟩
      exact h (mem_image_of_mem _ hx) (by rw [Set.mem_inv]; simp [hm])
  rw [isMeagreProductAvoiding_iff]
  simp only [ne_univ_iff_exists_notMem, h_not_mem]
  refine ⟨fun h H hH ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h Hᶜ⁻¹ (IsMeagre.iff_inv.mpr (by rwa [IsMeagre, compl_compl]))
    exact ⟨z⁻¹, by simpa using hz⟩
  · obtain ⟨g, hg⟩ := h (M⁻¹)ᶜ (IsMeagre.iff_inv.mpr hM)
    exact ⟨g⁻¹, by simpa using hg⟩

end MeagreProductAvoidingTopologicalGroup

section MeagreProductAvoidingBaireGroup

open Set Filter
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

/-- Dense-$G_\delta$ translation characterization of `IsMeagreProductAvoiding`. -/
@[to_additive isMeagreSumAvoiding_iff_forall_isGDelta_dense
/-- Dense-$G_\delta$ translation characterization of `IsMeagreSumAvoiding`. -/]
theorem isMeagreProductAvoiding_iff_forall_isGDelta_dense {X : Set G} :
    IsMeagreProductAvoiding X ↔
      ∀ D : Set G, IsGδ D → Dense D → ∃ h : G, (fun x ↦ h * x) '' X ⊆ D := by
  rw [isMeagreProductAvoiding_iff_forall_mem_residual]
  refine ⟨fun h D hD_Gδ hD_dense ↦ h D (residual_of_dense_Gδ hD_Gδ hD_dense), fun h H hH ↦ ?_⟩
  obtain ⟨D, hDH, hD_Gδ, hD_dense⟩ := mem_residual.mp hH
  exact let ⟨g, hg⟩ := h D hD_Gδ hD_dense; ⟨g, hg.trans hDH⟩

/-- Sequence-of-open-dense-sets characterization of `IsMeagreProductAvoiding`. -/
@[to_additive isMeagreSumAvoiding_iff_forall_isOpen_dense
/-- Sequence-of-open-dense-sets characterization of `IsMeagreSumAvoiding`. -/]
theorem isMeagreProductAvoiding_iff_forall_isOpen_dense {X : Set G} :
    IsMeagreProductAvoiding X ↔
      ∀ O : ℕ → Set G, (∀ m, IsOpen (O m) ∧ Dense (O m)) →
        ∃ h : G, (fun x ↦ h * x) '' X ⊆ ⋂ m, O m := by
  rw [isMeagreProductAvoiding_iff_forall_isGDelta_dense]
  refine ⟨fun h O hO ↦ h (⋂ m, O m) (IsGδ.iInter_of_isOpen fun m ↦ (hO m).1)
    (dense_iInter_of_isOpen_nat (fun m ↦ (hO m).1) (fun m ↦ (hO m).2)),
    fun h D hD_Gδ hD_dense ↦ ?_⟩
  obtain ⟨O, hO_open, rfl⟩ := hD_Gδ.eq_iInter_nat
  exact h O fun m ↦ ⟨hO_open m, hD_dense.mono (iInter_subset O m)⟩

/-- Every singleton in a Baire topological group is meager product-avoiding. -/
@[to_additive (attr := grind .) isMeagreSumAvoiding_singleton
/-- Every singleton in a Baire additive topological group is meager sum-avoiding. -/]
theorem isMeagreProductAvoiding_singleton (x : G) :
    IsMeagreProductAvoiding ({x} : Set G) := by
  intro M hM h_eq
  have h_img : (fun y ↦ x * y) '' M = Set.univ := by simpa [singleton_mul] using h_eq
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
    (h_img ▸ (Homeomorph.mulLeft x).isInducing.isMeagre_image hM)

/-- Every countable subset of a Baire topological group is meager product-avoiding. -/
@[to_additive isMeagreSumAvoiding_of_countable
/-- Every countable subset of a Baire additive topological group is meager sum-avoiding. -/]
theorem isMeagreProductAvoiding_of_countable {X : Set G} (hX : X.Countable) :
    IsMeagreProductAvoiding X := by
  intro M hM hXM
  have h_eq : X * M = ⋃ x ∈ X, (fun m ↦ x * m) '' M := by
    ext z
    simp only [Set.mem_mul, mem_iUnion, mem_image, exists_prop]
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty
    (hXM ▸ h_eq ▸ isMeagre_biUnion hX fun x _ ↦
      (Homeomorph.mulLeft x).isInducing.isMeagre_image hM)

/-- In a separable Baire topological group, every meager product-avoiding set is Rothberger
bounded. -/
@[to_additive IsMeagreSumAvoiding.isAddRothbergerBounded
/-- In a separable Baire additive topological group, every meager sum-avoiding set is additively
Rothberger bounded. -/]
theorem IsMeagreProductAvoiding.isRothbergerBounded [TopologicalSpace.SeparableSpace G] {X : Set G}
    (hX : IsMeagreProductAvoiding X) : IsRothbergerBounded X := by
  intro U hU
  choose V hVU hVo h1V using fun n ↦ mem_nhds_iff.mp (hU n)
  let d : ℕ → G := TopologicalSpace.denseSeq G
  let O : Set G := ⋃ n, (fun x ↦ d n * x) '' (V n)
  have hOo : IsOpen O := isOpen_iUnion fun n ↦ isOpenMap_mul_left (d n) (V n) (hVo n)
  have hsub : range d ⊆ O := by
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, 1, h1V n, mul_one (d n)⟩
  have hOd : Dense O := fun x ↦ closure_mono hsub (TopologicalSpace.denseRange_denseSeq G x)
  obtain ⟨h, hh⟩ := isMeagreProductAvoiding_iff_forall_isGDelta_dense.mp hX O hOo.isGδ hOd
  refine ⟨fun n ↦ h⁻¹ * d n, fun x hx ↦ ?_⟩
  obtain ⟨n, ⟨v, hv, hxv⟩⟩ := mem_iUnion.mp (hh (mem_image_of_mem _ hx))
  refine mem_iUnion.mpr ⟨n, v, hVU n hv, ?_⟩
  dsimp only at hxv ⊢
  rw [mul_assoc, hxv, inv_mul_cancel_left]

end MeagreProductAvoidingBaireGroup

section CompactAbsorptionAndKysiakFremlin

open Set Filter
open scoped Topology Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [RegularSpace G]

/-- **Compact Absorption**: For a nonempty open set $V$, compact set $C$, and dense open set $D$
in a locally compact regular topological group $G$, there exist $k \in \mathbb{N}$, nonempty open
sets $V'_i$ with compact closures $\overline{V'_i} \subseteq V$, and $W \in \mathcal{N}(1)$ such
that for every $c \in C$, $\overline{V'_i} \cdot \{c\} \cdot W \subseteq D$ for some $i$. -/
@[to_additive
/-- **Additive Compact Absorption** in a locally compact regular additive topological group. -/]
lemma exists_finite_open_compact_closure_mul_subset {V : Set G} (hVo : IsOpen V) (hVne : V.Nonempty)
    {C : Set G} (hC : IsCompact C) {D : Set G} (hDo : IsOpen D) (hDd : Dense D) :
    ∃ (k : ℕ) (V' : Fin (k + 1) → Set G) (W : Set G),
      (∀ i, IsOpen (V' i) ∧ (V' i).Nonempty ∧ IsCompact (closure (V' i)) ∧ closure (V' i) ⊆ V) ∧
      W ∈ 𝓝 (1 : G) ∧ ∀ c ∈ C, ∃ i : Fin (k + 1), closure (V' i) * {c} * W ⊆ D := by
  classical
  have h_pt (c : G) :
      ∃ (V₀ U W : Set G), IsOpen V₀ ∧ V₀.Nonempty ∧ IsCompact (closure V₀) ∧ closure V₀ ⊆ V ∧
        IsOpen U ∧ c ∈ U ∧ IsOpen W ∧ (1 : G) ∈ W ∧ closure V₀ * U * W ⊆ D := by
    obtain ⟨_, ⟨t, htV, rfl⟩, htcD⟩ :=
      hDd.inter_open_nonempty _ (isOpenMap_mul_right c V hVo) (hVne.image _)
    have h_open : IsOpen ((fun p : (G × G) × G ↦ p.1.1 * p.1.2 * p.2) ⁻¹' D) :=
      hDo.preimage ((continuous_fst.fst.mul continuous_fst.snd).mul continuous_snd)
    obtain ⟨M, W, hMo, hWo, htcM, h1W, hMW⟩ := isOpen_prod_iff.mp h_open (t, c) 1 (by simpa)
    obtain ⟨A₀, U, hAo, hUo, htA, hcU, hAU⟩ := isOpen_prod_iff.mp hMo t c htcM
    obtain ⟨K, hKc, hKcl, htK, hKsub⟩ :=
      exists_compact_closed_between isCompact_singleton (hAo.inter hVo)
        (singleton_subset_iff.mpr ⟨htA, htV⟩)
    refine ⟨interior K, U, W, isOpen_interior, ⟨t, htK rfl⟩,
      hKc.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hKcl),
      (closure_minimal interior_subset hKcl).trans (hKsub.trans inter_subset_right),
      hUo, hcU, hWo, h1W, ?_⟩
    rintro _ ⟨_, ⟨a, ha, u, hu, rfl⟩, w, hw, rfl⟩
    exact @hMW ((a, u), w) ⟨@hAU (a, u) ⟨(hKsub (closure_minimal interior_subset hKcl ha)).1, hu⟩,
      hw⟩
  choose V₀ U W hV₀o hV₀ne hV₀c hV₀sub hUo hcU hWo h1W hsub using h_pt
  obtain ⟨s, hsC⟩ := hC.elim_finite_subcover U hUo (fun c _ ↦ mem_iUnion.mpr ⟨c, hcU c⟩)
  let s' : Finset G := insert (1 : G) s
  let k := s'.card - 1
  have hk : s'.card = k + 1 :=
    (Nat.sub_add_cancel (Finset.Nonempty.card_pos (Finset.insert_nonempty 1 s))).symm
  let e : Fin (k + 1) ≃ s' := (Fintype.equivFinOfCardEq (by simp [hk])).symm
  refine ⟨k, fun i ↦ V₀ (e i), ⋂ i : Fin (k + 1), W (e i),
    fun i ↦ ⟨hV₀o _, hV₀ne _, hV₀c _, hV₀sub _⟩,
    iInter_mem.mpr fun i ↦ (hWo (e i)).mem_nhds (h1W (e i)), fun c hc ↦ ?_⟩
  obtain ⟨d, hd_mem, hcd⟩ := mem_iUnion₂.mp (hsC hc)
  let i : Fin (k + 1) := e.symm ⟨d, Finset.mem_insert_of_mem hd_mem⟩
  have hei : (e i : G) = d := by simp [i]
  refine ⟨i, (mul_subset_mul (mul_subset_mul_left ?_) (iInter_subset _ i)).trans (hsub (e i))⟩
  rwa [singleton_subset_iff, hei]

/-- Finite-list compact absorption in a locally compact regular topological group. -/
@[to_additive /-- Finite-list additive compact absorption in a locally compact regular additive
topological group. -/]
lemma exists_list_open_compact_closure_mul_subset {L : List (Set G)} (hLne : L ≠ [])
    (hL : ∀ V ∈ L, IsOpen V ∧ V.Nonempty) {U₀ : Set G} (hU₀ : U₀ ∈ 𝓝 (1 : G)) {C : Set G}
    (hC : IsCompact C) {D : Set G} (hDo : IsOpen D) (hDd : Dense D) :
    ∃ (L' : List (Set G)) (W : Set G), L' ≠ [] ∧
      (∀ V' ∈ L', IsOpen V' ∧ V'.Nonempty ∧ IsCompact (closure V')) ∧ W ∈ 𝓝 (1 : G) ∧ W ⊆ U₀ ∧
      ∀ V ∈ L, ∀ c ∈ C, ∃ V' ∈ L', closure V' ⊆ V ∧ closure V' * {c} * W ⊆ D := by
  induction L with
  | nil => contradiction
  | cons V L ih =>
    obtain ⟨hVo, hVne⟩ := hL V List.mem_cons_self
    obtain ⟨k, V', W₁, hV', hW₁, hC₁⟩ :=
      exists_finite_open_compact_closure_mul_subset hVo hVne hC hDo hDd
    rcases eq_or_ne L [] with rfl | hL_ne
    · refine ⟨List.ofFn V', W₁ ∩ U₀, by simp,
        fun U hU ↦
          let ⟨i, hi⟩ := List.mem_ofFn.mp hU; hi ▸ ⟨(hV' i).1, (hV' i).2.1, (hV' i).2.2.1⟩,
        inter_mem hW₁ hU₀, inter_subset_right, fun U hU c hc ↦ ?_⟩
      simp only [List.mem_singleton] at hU
      subst hU
      obtain ⟨i, hi⟩ := hC₁ c hc
      exact ⟨V' i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hV' i).2.2.2,
        (mul_subset_mul_left inter_subset_left).trans hi⟩
    · obtain ⟨L₂, W₂, _, hL₂, hW₂, hW₂U₀, hC₂⟩ :=
        ih hL_ne (fun U hU ↦ hL U (List.mem_cons_of_mem V hU))
      refine ⟨List.ofFn V' ++ L₂, W₁ ∩ W₂, by simp, fun U hU ↦ ?_,
        inter_mem hW₁ hW₂, inter_subset_right.trans hW₂U₀, fun U hU c hc ↦ ?_⟩
      · rcases List.mem_append.mp hU with hU₁ | hU₂
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hU₁
          exact ⟨(hV' i).1, (hV' i).2.1, (hV' i).2.2.1⟩
        · exact hL₂ U hU₂
      · rcases List.mem_cons.mp hU with rfl | hU_L
        · obtain ⟨i, hi⟩ := hC₁ c hc
          exact ⟨V' i, List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), (hV' i).2.2.2,
            (mul_subset_mul_left inter_subset_left).trans hi⟩
        · obtain ⟨V₂, hV₂, hV₂sub, hV₂D⟩ := hC₂ U hU_L c hc
          exact ⟨V₂, List.mem_append_right _ hV₂, hV₂sub,
            (mul_subset_mul_left inter_subset_right).trans hV₂D⟩

/-- Converse direction of Kysiak–Fremlin: in a locally compact second-countable regular topological
group, Rothberger boundedness implies meager product-avoidance. -/
@[to_additive IsAddRothbergerBounded.isMeagreSumAvoiding
/-- Converse direction of additive Kysiak–Fremlin: in a locally compact second-countable regular
additive topological group, additive Rothberger boundedness implies meager sum-avoidance. -/]
theorem IsRothbergerBounded.isMeagreProductAvoiding [SecondCountableTopology G] {X : Set G}
    (hX : IsRothbergerBounded X) : IsMeagreProductAvoiding X := by
  classical
  rw [isMeagreProductAvoiding_iff_forall_isOpen_dense]
  intro O hO
  -- Step 1: Set up compact exhaustion `C j`, compact nbhd `U₀`, and `ℕ ≃ ℕ × ℕ × ℕ`.
  let K := CompactExhaustion.choice G
  let C : ℕ → Set G := fun j ↦ insert (1 : G) (K j)
  have hCc (j : ℕ) : IsCompact (C j) := (K.isCompact j).insert 1
  have h1C (j : ℕ) : (1 : G) ∈ C j := mem_insert 1 (K j)
  have hC_cover (x : G) : ∃ j, x ∈ C j :=
    let ⟨j, hj⟩ := mem_iUnion.mp (K.iUnion_eq.symm ▸ mem_univ x); ⟨j, mem_insert_of_mem 1 hj⟩
  obtain ⟨U₀, hU₀, hU₀c, hU₀cl⟩ := exists_mem_nhds_isCompact_isClosed (1 : G)
  let e : ℕ ≃ ℕ × ℕ × ℕ :=
    ((Equiv.prodCongrRight fun _ ↦ Nat.pairEquiv).trans Nat.pairEquiv).symm
  -- Step 2: Recursively build compact-closure lists `Lseq n` and absorption nbhds `W n`.
  let P (L : List (Set G)) : Prop :=
    L ≠ [] ∧ ∀ V ∈ L, IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V)
  have hP₀ : P [interior U₀] := ⟨List.cons_ne_nil _ _, fun V hV ↦ by
    simp only [List.mem_singleton] at hV
    subst hV
    exact ⟨isOpen_interior, ⟨1, mem_interior_iff_mem_nhds.mpr hU₀⟩,
      hU₀c.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hU₀cl)⟩⟩
  have h_stepL (n : ℕ) (L : {L : List (Set G) // P L}) :
      ∃ (L' : {L : List (Set G) // P L}) (W : Set G), W ∈ 𝓝 (1 : G) ∧ W ⊆ U₀ ∧
        ∀ V ∈ L.1, ∀ c ∈ C (e n).1 * U₀⁻¹,
          ∃ V' ∈ L'.1, closure V' ⊆ V ∧ closure V' * {c} * W ⊆ O (e n).2.1 := by
    obtain ⟨L', W, hL'ne, hL', hW, hWU₀, hsub⟩ :=
      exists_list_open_compact_closure_mul_subset L.2.1
        (fun V hV ↦ ⟨(L.2.2 V hV).1, (L.2.2 V hV).2.1⟩)
        hU₀ ((hCc (e n).1).mul hU₀c.inv) (hO (e n).2.1).1 (hO (e n).2.1).2
    exact ⟨⟨L', hL'ne, hL'⟩, W, hW, hWU₀, hsub⟩
  choose nextL nextW hW_nhds hW_sub h_absorb using h_stepL
  let Lseq : ℕ → {L : List (Set G) // P L} := fun n ↦ Nat.rec ⟨[interior U₀], hP₀⟩ nextL n
  let W : ℕ → Set G := fun n ↦ nextW n (Lseq n)
  -- Step 3: Apply Rothberger boundedness per `(j, m)` and clamp centers `g n` into `C j * U₀⁻¹`.
  choose g₀ hg₀ using fun (j m : ℕ) ↦ hX (fun s ↦ W (e.symm (j, m, s))) (fun s ↦ hW_nhds _ _)
  let g_jm (j m s : ℕ) : G :=
    if ((fun x ↦ g₀ j m s * x) '' W (e.symm (j, m, s)) ∩ C j).Nonempty then g₀ j m s else 1
  have hg_jm_mem (j m s : ℕ) : g_jm j m s ∈ C j * U₀⁻¹ := by
    dsimp only [g_jm]
    split_ifs with h_ne
    · obtain ⟨_, ⟨u, huW, rfl⟩, hyC⟩ := h_ne
      exact ⟨g₀ j m s * u, hyC, u⁻¹, Set.inv_mem_inv.mpr (hW_sub _ _ huW), mul_inv_cancel_right _ _⟩
    · exact ⟨1, h1C j, 1, by simpa using mem_of_mem_nhds hU₀, mul_one 1⟩
  let g (n : ℕ) : G := g_jm (e n).1 (e n).2.1 (e n).2.2
  -- Step 4: Select nested open sets `Vseq n` and extract `w ∈ ⋂ n, closure (Vseq n)`.
  have h_stepV (n : ℕ) (V : {V : Set G // V ∈ (Lseq n).1}) :
      ∃ V' : {V' : Set G // V' ∈ (Lseq (n + 1)).1},
        closure V'.1 ⊆ V.1 ∧ closure V'.1 * {g n} * W n ⊆ O (e n).2.1 := by
    obtain ⟨V', hV'mem, hV'sub, hV'O⟩ :=
      h_absorb n (Lseq n) V.1 V.2 (g n) (hg_jm_mem (e n).1 (e n).2.1 (e n).2.2)
    exact ⟨⟨V', hV'mem⟩, hV'sub, hV'O⟩
  choose nextV h_subV h_mulV using h_stepV
  let Vseq : ∀ n, {V : Set G // V ∈ (Lseq n).1} :=
    fun n ↦ Nat.rec ⟨((Lseq 0).1).head (Lseq 0).2.1, List.head_mem (Lseq 0).2.1⟩ nextV n
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ closure (Vseq n).1) (fun n ↦ (h_subV n (Vseq n)).trans subset_closure)
    (fun n ↦ ((Lseq n).2.2 (Vseq n).1 (Vseq n).2).2.1.closure)
    (((Lseq 0).2.2 (Vseq 0).1 (Vseq 0).2).2.2) (fun _ ↦ isClosed_closure)
  -- Step 5: Verify `w * x ∈ O m` for every `x ∈ X` and `m : ℕ`.
  refine ⟨w, ?_⟩
  rintro _ ⟨x, hxX, rfl⟩
  rw [mem_iInter]
  intro m
  obtain ⟨j, hxC⟩ := hC_cover x
  obtain ⟨s, ⟨u, huW, rfl⟩⟩ := mem_iUnion.mp (hg₀ j m hxX)
  have h_ne : ((fun y ↦ g₀ j m s * y) '' W (e.symm (j, m, s)) ∩ C j).Nonempty :=
    ⟨g₀ j m s * u, mem_image_of_mem _ huW, hxC⟩
  have hg_eq : g (e.symm (j, m, s)) = g₀ j m s := by
    dsimp only [g, g_jm]
    rw [e.apply_symm_apply]
    split_ifs with h_if
    exacts [rfl, (h_if h_ne).elim]
  have hw_n1 : w ∈ closure (nextV (e.symm (j, m, s)) (Vseq (e.symm (j, m, s)))).1 :=
    mem_iInter.mp hw (e.symm (j, m, s) + 1)
  have h_in : w * (g₀ j m s * u) ∈ O (e (e.symm (j, m, s))).2.1 := by
    refine h_mulV (e.symm (j, m, s)) (Vseq (e.symm (j, m, s))) ?_
    rw [hg_eq, ← mul_assoc]
    exact mul_mem_mul (mul_mem_mul hw_n1 (mem_singleton _)) huW
  rwa [e.apply_symm_apply] at h_in

/-- **Kysiak–Fremlin**: In a locally compact second-countable regular topological group $G$,
a subset $X \subseteq G$ is Rothberger bounded if and only if $X$ is meager product-avoiding. -/
@[to_additive isAddRothbergerBounded_iff_isMeagreSumAvoiding
/-- **Additive Kysiak–Fremlin**: In a locally compact second-countable regular additive
topological group $G$, a subset $X \subseteq G$ is additively Rothberger bounded if and only if $X$
is meager sum-avoiding. -/]
theorem isRothbergerBounded_iff_isMeagreProductAvoiding [SecondCountableTopology G] {X : Set G} :
    IsRothbergerBounded X ↔ IsMeagreProductAvoiding X :=
  ⟨IsRothbergerBounded.isMeagreProductAvoiding, IsMeagreProductAvoiding.isRothbergerBounded⟩

end CompactAbsorptionAndKysiakFremlin

section GalvinMycielskiSolovay

open Set _root_.Descriptive

/-- **Galvin–Mycielski–Solovay on $\mathbb{R}$**: a subset $X \subseteq \mathbb{R}$ satisfies
`IsStrongMeasureZeroReal` if and only if $X$ is meager sum-avoiding. -/
theorem isStrongMeasureZeroReal_iff_isMeagreSumAvoiding {X : Set ℝ} :
    IsStrongMeasureZeroReal X ↔ IsMeagreSumAvoiding X :=
  isAddRothbergerBounded_iff_isStrongMeasureZeroReal.symm.trans
    isAddRothbergerBounded_iff_isMeagreSumAvoiding

/-- Metric-space formulation of **Galvin–Mycielski–Solovay on $\mathbb{R}$**: a subset
$X \subseteq \mathbb{R}$ satisfies `IsStrongMeasureZeroSet` if and only if $X$ is meager
sum-avoiding. -/
theorem isStrongMeasureZeroSet_iff_isMeagreSumAvoiding {X : Set ℝ} :
    IsStrongMeasureZeroSet X ↔ IsMeagreSumAvoiding X :=
  isStrongMeasureZeroSet_iff_isStrongMeasureZeroReal.trans
    isStrongMeasureZeroReal_iff_isMeagreSumAvoiding

/-- Three-way equivalence (`List.TFAE`) on $\mathbb{R}$ between `IsStrongMeasureZeroReal X`,
`IsAddRothbergerBounded X`, and `IsMeagreSumAvoiding X`. -/
theorem tfae_isStrongMeasureZeroReal_isAddRothbergerBounded_isMeagreSumAvoiding (X : Set ℝ) :
    List.TFAE [IsStrongMeasureZeroReal X, IsAddRothbergerBounded X, IsMeagreSumAvoiding X] := by
  tfae_have 1 ↔ 2 := isAddRothbergerBounded_iff_isStrongMeasureZeroReal.symm
  tfae_have 2 ↔ 3 := isAddRothbergerBounded_iff_isMeagreSumAvoiding
  tfae_finish

/-- Non-vacuity witness for `IsAddRothbergerBounded` on a nontrivial additive topological group. -/
lemma exists_nontrivial_isAddRothbergerBounded :
    ∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : Nontrivial G) (X : Set G),
      IsAddRothbergerBounded X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, range ((↑) : ℚ → ℝ),
    isAddRothbergerBounded_of_countable (countable_range ((↑) : ℚ → ℝ))⟩

/-- Non-tautology witness for `IsAddRothbergerBounded` on a nontrivial additive topological
group. -/
lemma exists_nontrivial_not_isAddRothbergerBounded :
    ∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : Nontrivial G) (X : Set G),
      ¬ IsAddRothbergerBounded X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, univ, not_isAddRothbergerBounded_univ⟩

/-- Non-vacuity witness for `IsMeagreSumAvoiding` on a nontrivial additive topological group. -/
lemma exists_nontrivial_isMeagreSumAvoiding :
    ∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : Nontrivial G) (X : Set G),
      IsMeagreSumAvoiding X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, range ((↑) : ℚ → ℝ),
    isMeagreSumAvoiding_of_countable (countable_range ((↑) : ℚ → ℝ))⟩

/-- Non-tautology witness for `IsMeagreSumAvoiding` on a nontrivial additive topological group. -/
lemma exists_nontrivial_not_isMeagreSumAvoiding :
    ∃ (G : Type) (_ : AddGroup G) (_ : TopologicalSpace G) (_ : Nontrivial G) (X : Set G),
      ¬ IsMeagreSumAvoiding X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, univ, not_isMeagreSumAvoiding_univ⟩

end GalvinMycielskiSolovay

end PaperLib.Descriptive
