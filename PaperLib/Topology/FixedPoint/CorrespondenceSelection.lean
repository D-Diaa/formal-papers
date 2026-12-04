module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Semicontinuity.Michael

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Continuous Selection Theorems for Correspondences

This module formalizes correspondence lower sections, piecewise upper and lower hemicontinuity
gluing, continuous selection theorems under the local intersection property and open lower sections
in real topological vector spaces, continuous selections of correspondences with weakly convex
graphs on simplices, and continuous selections of intersections of lower hemicontinuous and
open-graph correspondences into Banach spaces.

## Main declarations

- `TopologicalSpace.correspondenceLowerSection`: the lower section $\{x \in X \mid y \in T(x)\}$
  of a correspondence $T : X \to \mathcal{P}(Y)$ at $y \in Y$.
- `TopologicalSpace.upperHemicontinuous_piecewise_isOpen`,
  `TopologicalSpace.lowerHemicontinuous_piecewise_isClosed`: piecewise upper hemicontinuity on an
  open subset and lower hemicontinuity on a closed subset when $T_2(x) \subseteq T_1(x)$ on the
  subset.
- `TopologicalSpace.HasLocalIntersectionProperty`,
  `TopologicalSpace.exists_continuous_selection_of_hasLocalIntersectionProperty`: local
  intersection property and continuous selection theorem in real topological vector spaces.
- `TopologicalSpace.exists_continuous_selection_of_hasOpenLowerSections`: continuous selection
  theorem for convex-valued correspondences with open lower sections into real topological vector
  spaces.
- `TopologicalSpace.HasWeaklyConvexGraphOn`, `TopologicalSpace.HasWeaklyConvexGraph`,
  `TopologicalSpace.hasWeaklyConvexGraphOn_of_convex_graph`,
  `TopologicalSpace.hasWeaklyConvexGraphOn_of_nonempty_biInter`,
  `TopologicalSpace.hasWeaklyConvexGraph_of_nonempty_iInter`,
  `TopologicalSpace.hasWeaklyConvexGraph_Icc_two_interval`,
  `TopologicalSpace.exists_continuous_selection_of_hasWeaklyConvexGraph_closedSimplex`: weakly
  convex graph correspondences, sufficient conditions, interval witness, and continuous selection on
  closed simplices.
- `TopologicalSpace.exists_continuous_selection_openGraph_inter_banach`: continuous selection into
  $\mathrm{conv}(T(x) \cap S(x))$ for a lower hemicontinuous correspondence $T$ with nonempty
  closed convex values and an open-graph correspondence $S$ into a Banach space.
-/

@[expose] public section

namespace TopologicalSpace

section LowerSectionAndPiecewise

variable {X Y : Type*}

/-- The lower section $T^{-1}(y) := \{x \in X \mid y \in T(x)\}$ of a correspondence
$T : X \to \mathcal{P}(Y)$ at $y \in Y$. -/
def correspondenceLowerSection (T : X → Set Y) (y : Y) : Set X :=
  {x : X | y ∈ T x}

/-- Definitional unfolding of `correspondenceLowerSection`. -/
lemma correspondenceLowerSection_def (T : X → Set Y) (y : Y) :
    correspondenceLowerSection T y = {x : X | y ∈ T x} :=
  rfl

/-- Membership characterization for `correspondenceLowerSection`. -/
@[simp, grind =]
lemma mem_correspondenceLowerSection_iff {T : X → Set Y} {y : Y} {x : X} :
    x ∈ correspondenceLowerSection T y ↔ y ∈ T x :=
  Iff.rfl

/-- Piecewise upper hemicontinuity: if $W \subseteq X$ is open, $T_1, T_2 : X \to \mathcal{P}(Y)$
are upper hemicontinuous, and $T_2(x) \subseteq T_1(x)$ for all $x \in W$, then the correspondence
equal to $T_2(x)$ on $W$ and $T_1(x)$ outside $W$ is upper hemicontinuous. -/
theorem upperHemicontinuous_piecewise_isOpen [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} [DecidablePred (· ∈ W)] {T₁ T₂ : X → Set Y} (hW : IsOpen W)
    (hT₁ : UpperHemicontinuous T₁) (hT₂ : UpperHemicontinuous T₂)
    (hsub : ∀ x ∈ W, T₂ x ⊆ T₁ x) :
    UpperHemicontinuous (fun x ↦ if x ∈ W then T₂ x else T₁ x) := by
  rw [upperHemicontinuous_iff_forall_isOpen] at hT₁ hT₂ ⊢
  intro x U hU hxU
  by_cases hxW : x ∈ W
  · simp only [hxW, ↓reduceIte] at hxU
    filter_upwards [hT₂ x U hU hxU, hW.mem_nhds hxW] with z hzU hzW
    simpa only [hzW, ↓reduceIte] using hzU
  · simp only [hxW, ↓reduceIte] at hxU
    filter_upwards [hT₁ x U hU hxU] with z hzU
    by_cases hzW : z ∈ W
    · simpa only [hzW, ↓reduceIte] using (hsub z hzW).trans hzU
    · simpa only [hzW, ↓reduceIte] using hzU

/-- Piecewise lower hemicontinuity: if $W \subseteq X$ is closed, $T_1, T_2 : X \to \mathcal{P}(Y)$
are lower hemicontinuity, and $T_2(x) \subseteq T_1(x)$ for all $x \in W$, then the correspondence
equal to $T_2(x)$ on $W$ and $T_1(x)$ outside $W$ is lower hemicontinuous. -/
theorem lowerHemicontinuous_piecewise_isClosed [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} [DecidablePred (· ∈ W)] {T₁ T₂ : X → Set Y} (hW : IsClosed W)
    (hT₁ : LowerHemicontinuous T₁) (hT₂ : LowerHemicontinuous T₂)
    (hsub : ∀ x ∈ W, T₂ x ⊆ T₁ x) :
    LowerHemicontinuous (fun x ↦ if x ∈ W then T₂ x else T₁ x) := by
  rw [lowerHemicontinuous_iff] at hT₁ hT₂ ⊢
  intro x
  rw [lowerHemicontinuousAt_iff]
  intro U hU hmeet
  by_cases hxW : x ∈ W
  · simp only [hxW, ↓reduceIte] at hmeet
    have hmeet₁ : (T₁ x ∩ U).Nonempty :=
      hmeet.mono (Set.inter_subset_inter_left U (hsub x hxW))
    filter_upwards [lowerHemicontinuousAt_iff.mp (hT₂ x) U hU hmeet,
      lowerHemicontinuousAt_iff.mp (hT₁ x) U hU hmeet₁] with z hz₂ hz₁
    by_cases hzW : z ∈ W
    · simpa only [hzW, ↓reduceIte] using hz₂
    · simpa only [hzW, ↓reduceIte] using hz₁
  · simp only [hxW, ↓reduceIte] at hmeet
    filter_upwards [lowerHemicontinuousAt_iff.mp (hT₁ x) U hU hmeet,
      hW.isOpen_compl.mem_nhds (Set.mem_compl hxW)] with z hzU hzW
    have hzW' : z ∉ W := hzW
    simpa only [hzW', ↓reduceIte] using hzU

end LowerSectionAndPiecewise

section LocalIntersectionSelection

/-- A correspondence $S : X \to \mathcal{P}(Y)$ between topological spaces has the *local
intersection property* if whenever $S(x)$ is nonempty, there exists an open neighborhood $V$ of $x$
such that $\bigcap_{z \in V} S(z)$ is nonempty. -/
def HasLocalIntersectionProperty {X Y : Type*} [TopologicalSpace X] (S : X → Set Y) : Prop :=
  ∀ x : X, (S x).Nonempty → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (⋂ z ∈ V, S z).Nonempty

/-- Definitional unfolding of `HasLocalIntersectionProperty`. -/
lemma hasLocalIntersectionProperty_def {X Y : Type*} [TopologicalSpace X] (S : X → Set Y) :
    HasLocalIntersectionProperty S =
      (∀ x : X, (S x).Nonempty → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (⋂ z ∈ V, S z).Nonempty) :=
  rfl

/-- Logical characterization of `HasLocalIntersectionProperty`. -/
@[simp, grind =]
lemma hasLocalIntersectionProperty_iff {X Y : Type*} [TopologicalSpace X] {S : X → Set Y} :
    HasLocalIntersectionProperty S ↔
      ∀ x : X, (S x).Nonempty → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (⋂ z ∈ V, S z).Nonempty :=
  Iff.rfl

/-- Wu–Shen continuous selection theorem: let $X$ be a normal paracompact topological space, $E$ be
a real topological vector space, and $S, T : X \to \mathcal{P}(E)$ be correspondences such that
$S$ has the local intersection property and $\emptyset \ne \mathrm{conv}(S(x)) \subseteq T(x)$ for
every $x \in X$. Then $T$ admits a continuous selection $f : X \to E$. -/
theorem exists_continuous_selection_of_hasLocalIntersectionProperty {X E : Type*}
    [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S T : X → Set E}
    (hS_ne : ∀ x : X, (S x).Nonempty) (hST : ∀ x : X, convexHull ℝ (S x) ⊆ T x)
    (hS_lip : HasLocalIntersectionProperty S) :
    ∃ f : X → E, Continuous f ∧ ∀ x : X, f x ∈ T x := by
  choose V hV_open hxV hV_inter using fun x ↦ hS_lip x (hS_ne x)
  choose y hy using hV_inter
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ V hV_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩
  have hcont : Continuous (fun z : X ↦ ∑ᶠ x : X, φ x z • y x) :=
    φ.continuous_finsum_smul fun _ _ _ ↦ continuousAt_const
  refine ⟨fun z ↦ ∑ᶠ x : X, φ x z • y x, hcont, fun z ↦ hST z ?_⟩
  refine (convex_convexHull ℝ (S z)).finsum_mem (fun x ↦ φ.nonneg x z)
    (φ.sum_eq_one (Set.mem_univ z)) fun x hx ↦ ?_
  have hzV : z ∈ V x := hφ x (subset_tsupport _ hx)
  exact subset_convexHull ℝ (S z) (Set.mem_iInter₂.mp (hy x) z hzV)

/-- Yannelis–Prabhakar continuous selection theorem: let $X$ be a normal paracompact topological
space, $E$ be a real topological vector space, and $T : X \to \mathcal{P}(E)$ be a correspondence
with nonempty convex values and open lower sections $T^{-1}(y)$ for every $y \in E$. Then $T$
admits a continuous selection $f : X \to E$. -/
theorem exists_continuous_selection_of_hasOpenLowerSections {X E : Type*}
    [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {T : X → Set E}
    (hT_ne : ∀ x : X, (T x).Nonempty) (hT_conv : ∀ x : X, Convex ℝ (T x))
    (hT_open : ∀ y : E, IsOpen (correspondenceLowerSection T y)) :
    ∃ f : X → E, Continuous f ∧ ∀ x : X, f x ∈ T x :=
  (hasOpenLowerSections_iff_isOpen.mpr hT_open).exists_continuous_selection hT_ne hT_conv

end LocalIntersectionSelection

section WeaklyConvexGraph

/-- Ding–He weakly convex graph property on a subset $K \subseteq X$: a correspondence
$T : X \to \mathcal{P}(Y)$ between real modules has a *weakly convex graph* on $K$ if for every
finite family $(x_i)_{i \in \mathrm{Fin}\,n}$ in $K$, there exist $y_i \in T(x_i)$ such that
$\mathrm{conv}\{(x_i, y_i) : i \in \mathrm{Fin}\,n\} \subseteq \{(x, y) \in X \times Y \mid
y \in T(x)\}$. -/
def HasWeaklyConvexGraphOn {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (K : Set X) (T : X → Set Y) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ K) → ∃ y : Fin n → Y, (∀ i, y i ∈ T (x i)) ∧
    convexHull ℝ (Set.range fun i ↦ (x i, y i)) ⊆ {p : X × Y | p.2 ∈ T p.1}

/-- Definitional unfolding of `HasWeaklyConvexGraphOn`. -/
lemma hasWeaklyConvexGraphOn_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (K : Set X) (T : X → Set Y) :
    HasWeaklyConvexGraphOn K T =
      (∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ K) → ∃ y : Fin n → Y, (∀ i, y i ∈ T (x i)) ∧
        convexHull ℝ (Set.range fun i ↦ (x i, y i)) ⊆ {p : X × Y | p.2 ∈ T p.1}) :=
  rfl

/-- Logical characterization of `HasWeaklyConvexGraphOn`. -/
@[simp, grind =]
lemma hasWeaklyConvexGraphOn_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {K : Set X} {T : X → Set Y} :
    HasWeaklyConvexGraphOn K T ↔
      ∀ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ K) → ∃ y : Fin n → Y, (∀ i, y i ∈ T (x i)) ∧
        convexHull ℝ (Set.range fun i ↦ (x i, y i)) ⊆ {p : X × Y | p.2 ∈ T p.1} :=
  Iff.rfl

/-- Global weakly convex graph property `HasWeaklyConvexGraphOn Set.univ`. -/
def HasWeaklyConvexGraph {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (T : X → Set Y) : Prop :=
  HasWeaklyConvexGraphOn Set.univ T

/-- Definitional unfolding of `HasWeaklyConvexGraph`. -/
lemma hasWeaklyConvexGraph_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (T : X → Set Y) :
    HasWeaklyConvexGraph T = HasWeaklyConvexGraphOn Set.univ T :=
  rfl

/-- Logical characterization of `HasWeaklyConvexGraph`. -/
@[simp, grind =]
lemma hasWeaklyConvexGraph_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {T : X → Set Y} :
    HasWeaklyConvexGraph T ↔
      ∀ (n : ℕ) (x : Fin n → X), ∃ y : Fin n → Y, (∀ i, y i ∈ T (x i)) ∧
        convexHull ℝ (Set.range fun i ↦ (x i, y i)) ⊆ {p : X × Y | p.2 ∈ T p.1} := by
  simp [HasWeaklyConvexGraph, HasWeaklyConvexGraphOn]

/-- Any correspondence with nonempty values on $K$ and a convex graph over $K \times Y$ has a
weakly convex graph on $K$. -/
theorem hasWeaklyConvexGraphOn_of_convex_graph {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {K : Set X} {T : X → Set Y}
    (hT_ne : ∀ x ∈ K, (T x).Nonempty)
    (hT_conv : Convex ℝ {p : X × Y | p.1 ∈ K ∧ p.2 ∈ T p.1}) :
    HasWeaklyConvexGraphOn K T := by
  intro n x hx
  choose y hy using fun i ↦ hT_ne (x i) (hx i)
  refine ⟨y, hy, ?_⟩
  refine (convexHull_min ?_ hT_conv).trans fun p hp ↦ hp.2
  rintro _ ⟨i, rfl⟩
  exact ⟨hx i, hy i⟩

/-- Any correspondence on a convex set $K$ whose values have a common point in
$\bigcap_{x \in K} T(x)$ has a weakly convex graph on $K$. -/
theorem hasWeaklyConvexGraphOn_of_nonempty_biInter {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {K : Set X} {T : X → Set Y} (hK : Convex ℝ K)
    (hinter : (⋂ x ∈ K, T x).Nonempty) :
    HasWeaklyConvexGraphOn K T := by
  obtain ⟨y₀, hy₀⟩ := hinter
  intro n x hx
  refine ⟨fun _ ↦ y₀, fun i ↦ Set.mem_iInter₂.mp hy₀ (x i) (hx i), ?_⟩
  have hconv : Convex ℝ {p : X × Y | p.1 ∈ K ∧ p.2 = y₀} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases hp₁ with ⟨hp₁K, hp₁y⟩
    rcases hp₂ with ⟨hp₂K, hp₂y⟩
    refine ⟨hK hp₁K hp₂K ha hb hab, ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add] at hp₁y hp₂y ⊢
    rw [hp₁y, hp₂y, ← add_smul, hab, one_smul]
  refine (convexHull_min ?_ hconv).trans fun p hp ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨hx i, rfl⟩
  · rw [Set.mem_ofPred_eq, hp.2]
    exact Set.mem_iInter₂.mp hy₀ p.1 hp.1

/-- Any correspondence whose values have nonempty total intersection $\bigcap_{x \in X} T(x) \ne
\emptyset$ has a weakly convex graph. -/
theorem hasWeaklyConvexGraph_of_nonempty_iInter {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {T : X → Set Y} (hinter : (⋂ x : X, T x).Nonempty) :
    HasWeaklyConvexGraph T :=
  hasWeaklyConvexGraphOn_of_nonempty_biInter convex_univ (by simpa using hinter)

/-- Benchmark interval correspondence on $[0, 2]$ mapping $1$ to $[0, 1/2] \cup [3/2, 2]$ and
$x \ne 1$ to $[0, 2 - x / 2]$: it has a weakly convex graph on $[0, 2]$ via $0 \in \bigcap_{x \in
[0, 2]} T(x)$, while $T(1)$ and $\mathrm{Gr}(T)$ are nonconvex. -/
theorem hasWeaklyConvexGraph_Icc_two_interval :
    let T : ℝ → Set ℝ := fun x ↦
      if x = 1 then Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (3 / 2) 2 else Set.Icc 0 (2 - x / 2)
    HasWeaklyConvexGraphOn (Set.Icc (0 : ℝ) 2) T ∧ ¬ Convex ℝ (T 1) ∧
      ¬ Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ p.2 ∈ T p.1} := by
  intro T
  refine ⟨hasWeaklyConvexGraphOn_of_nonempty_biInter (convex_Icc 0 2) ⟨0, ?_⟩, ?_, ?_⟩
  · refine Set.mem_iInter₂.mpr fun x hx ↦ ?_
    by_cases hx1 : x = 1
    · simp only [T, hx1, ↓reduceIte, Set.mem_union, Set.mem_Icc]
      exact Or.inl ⟨le_rfl, by norm_num⟩
    · simp only [T, hx1, ↓reduceIte, Set.mem_Icc]
      exact ⟨le_rfl, by linarith [hx.2]⟩
  · intro hconv
    have h0 : (0 : ℝ) ∈ T 1 := by
      simp only [T, ↓reduceIte, Set.mem_union, Set.mem_Icc]
      exact Or.inl ⟨le_rfl, by norm_num⟩
    have h2 : (2 : ℝ) ∈ T 1 := by
      simp only [T, ↓reduceIte, Set.mem_union, Set.mem_Icc]
      exact Or.inr ⟨by norm_num, le_rfl⟩
    have h1 := hconv h0 h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simp only [T, ↓reduceIte, smul_eq_mul, mul_zero, zero_add, Set.mem_union,
      Set.mem_Icc] at h1
    rcases h1 with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  · intro hconv
    have hp0 : ((0 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ p.2 ∈ T p.1} := by
      simp only [T, Set.mem_ofPred_eq, Set.mem_Icc, le_refl, zero_le_two, and_true,
        zero_ne_one, ↓reduceIte, zero_div, sub_zero]
      norm_num
    have hp2 : ((2 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 2 ∧ p.2 ∈ T p.1} := by
      simp only [T, Set.mem_ofPred_eq, Set.mem_Icc, zero_le_two, le_refl, and_self,
        OfNat.ofNat_ne_one, ↓reduceIte, div_self (show (2 : ℝ) ≠ 0 by norm_num)]
      norm_num
    have hp1 := hconv hp0 hp2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp1
    have hmid : (1 : ℝ) ∈ T 1 := by
      convert hp1.2 using 1 <;> norm_num
    simp only [T, ↓reduceIte, Set.mem_union, Set.mem_Icc] at hmid
    rcases hmid with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith

/-- Patriche's simplex selection theorem for correspondences with weakly convex graphs: if $F$ is a
Hausdorff real topological vector space, $s$ is an $n$-simplex in $F$, $E$ is a real topological
vector space, and $T : F \to \mathcal{P}(E)$ has a weakly convex graph on $\Delta(s)$, then $T$
admits a continuous selection on $\Delta(s)$. -/
theorem exists_continuous_selection_of_hasWeaklyConvexGraph_closedSimplex {F E : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {n : ℕ} (s : Affine.Simplex ℝ F n) {T : F → Set E}
    (hT : HasWeaklyConvexGraphOn s.closedSimplex T) :
    ∃ f : s.closedSimplex → E, Continuous f ∧ ∀ z : s.closedSimplex, f z ∈ T z := by
  obtain ⟨y, hy_mem, hy_hull⟩ := hT (n + 1) s.points fun i ↦ s.point_mem_closedSimplex i
  have : CompactSpace (TauCeti.fullSimplex n) :=
    isCompact_iff_compactSpace.mp (TauCeti.isCompact_fullSimplex n)
  have hcoord_cont : Continuous (fun α : TauCeti.fullSimplex n ↦ s.coordEquiv α) := by
    refine Continuous.subtype_mk ?_ _
    simp only [Affine.Simplex.coordMap_apply]
    refine continuous_const.add (continuous_finsetSum _ fun i _ ↦ ?_)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
      continuous_subtype_val).smul continuous_const
  let hHomeo : TauCeti.fullSimplex n ≃ₜ s.closedSimplex :=
    hcoord_cont.homeoOfEquivCompactToT2
  let f : s.closedSimplex → E := fun z ↦
    ∑ i : Fin (n + 1), Affine.Simplex.coordBarycentric (hHomeo.symm z).1 i • y i
  have hf_cont : Continuous f := by
    refine continuous_finsetSum _ fun i _ ↦ Continuous.smul ?_ continuous_const
    cases i using Fin.cases with
    | zero =>
      simp only [Affine.Simplex.coordBarycentric_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
          (continuous_subtype_val.comp hHomeo.symm.continuous))
    | succ j =>
      simp only [Affine.Simplex.coordBarycentric_succ]
      exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
        (continuous_subtype_val.comp hHomeo.symm.continuous)
  refine ⟨f, hf_cont, fun z ↦ ?_⟩
  let α : TauCeti.fullSimplex n := hHomeo.symm z
  let w : Fin (n + 1) → ℝ := Affine.Simplex.coordBarycentric α.1
  have hw0 : ∀ i, 0 ≤ w i := Affine.Simplex.coordBarycentric_nonneg_iff.mpr α.2
  have hw1 : ∑ i : Fin (n + 1), w i = 1 := Affine.Simplex.sum_coordBarycentric α.1
  have hpair_mem : ∑ i : Fin (n + 1), w i • (s.points i, y i) ∈
      convexHull ℝ (Set.range fun i : Fin (n + 1) ↦ (s.points i, y i)) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw0 i) hw1 fun i _ ↦
      subset_convexHull ℝ _ (Set.mem_range_self i)
  have hfst : (∑ i : Fin (n + 1), w i • (s.points i, y i)).1 = (z : F) := by
    simp only [Prod.fst_sum, Prod.smul_fst, w, ← s.coordMap_eq_sum_coordBarycentric α.1]
    exact congrArg Subtype.val (hHomeo.apply_symm_apply z)
  have hsnd : (∑ i : Fin (n + 1), w i • (s.points i, y i)).2 = f z := by
    simp only [Prod.snd_sum, Prod.smul_snd, f, w, α]
  have hmem := hy_hull hpair_mem
  rw [Set.mem_ofPred_eq, hfst, hsnd] at hmem
  exact hmem

end WeaklyConvexGraph

section OpenGraphInterBanachSelection

private lemma lowerHemicontinuous_closure {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {G : X → Set E} (hG : LowerHemicontinuous G) :
    LowerHemicontinuous (fun x ↦ closure (G x)) := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty] at hG ⊢
  intro U hU
  have heq : {x | (closure (G x) ∩ U).Nonempty} = {x | (G x ∩ U).Nonempty} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy_cl, hyU⟩ ↦
      let ⟨z, hzU, hzG⟩ := mem_closure_iff.mp hy_cl U hU hyU
      ⟨z, hzG, hzU⟩,
      fun ⟨y, hyG, hyU⟩ ↦ ⟨y, subset_closure hyG, hyU⟩⟩
  rw [heq]
  exact hG U hU

/-- Yuan's continuous selection theorem on Banach spaces: let $X$ be a normal paracompact
topological space, $E$ be a Banach space, $T : X \to \mathcal{P}(E)$ be a lower hemicontinuous
correspondence with closed convex values, and $S : X \to \mathcal{P}(E)$ be a correspondence with
open graph in $X \times E$ such that $T(x) \cap S(x) \ne \emptyset$ for all $x \in X$. Then there
exists a continuous function $f : X \to E$ such that $f(x) \in \mathrm{conv}(T(x) \cap S(x))$ for
every $x \in X$. -/
theorem exists_continuous_selection_openGraph_inter_banach {X E : Type*} [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T S : X → Set E} (hT_lhc : LowerHemicontinuous T)
    (hT_closed : ∀ x : X, IsClosed (T x)) (hT_conv : ∀ x : X, Convex ℝ (T x))
    (hS_open : HasOpenCGraph S) (hTS_ne : ∀ x : X, (T x ∩ S x).Nonempty) :
    ∃ f : X → E, Continuous f ∧ ∀ x : X, f x ∈ convexHull ℝ (T x ∩ S x) := by
  have hcover_ex : ∀ x₀ : X, ∃ (W : Set X) (y₀ : E) (r₀ : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ 0 < r₀ ∧ ∀ x ∈ W, Metric.closedBall y₀ r₀ ⊆ S x ∧
        (T x ∩ Metric.ball y₀ r₀).Nonempty := by
    intro x₀
    obtain ⟨y₀, hy₀T, hy₀S⟩ := hTS_ne x₀
    obtain ⟨U₀, V₀, hU₀, hV₀, hx₀U₀, hy₀V₀, hUV₀⟩ :=
      isOpen_prod_iff.mp hS_open x₀ y₀ hy₀S
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV₀ y₀ hy₀V₀
    let r₀ := r / 2
    have hr₀ : 0 < r₀ := half_pos hr
    let M : Set X := {x | (T x ∩ Metric.ball y₀ r₀).Nonempty}
    have hM_open : IsOpen M :=
      lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hT_lhc _ Metric.isOpen_ball
    have hx₀M : x₀ ∈ M := ⟨y₀, hy₀T, Metric.mem_ball_self hr₀⟩
    refine ⟨U₀ ∩ M, y₀, r₀, hU₀.inter hM_open, ⟨hx₀U₀, hx₀M⟩, hr₀, fun x ⟨hxU₀, hxM⟩ ↦ ⟨?_, hxM⟩⟩
    intro z hz
    exact hUV₀ (Set.mk_mem_prod hxU₀ (hball ((Metric.mem_closedBall.mp hz).trans_lt
      (half_lt_self hr))))
  choose W y₀ r₀ hW_open hx₀W hr₀ hW_prop using hcover_ex
  obtain ⟨ψ, hψ⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ W hW_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx₀W x⟩
  have hopen_ref : ∀ x₀ : X, ∃ (U' : Set X) (g : X → E),
      IsOpen U' ∧ x₀ ∈ U' ∧ (∀ x ∈ U', ContinuousAt g x) ∧ ∀ x ∈ U', g x ∈ T x ∩ S x := by
    intro x₀
    have hex_y : ∃ i₀ : X, ψ i₀ x₀ ≠ 0 := by
      by_contra! hall
      have hsum := ψ.sum_eq_one (Set.mem_univ x₀)
      simp [hall] at hsum
    obtain ⟨i₀, hi₀⟩ := hex_y
    let U' : Set X := Function.support (ψ i₀)
    let K : Set X := tsupport (ψ i₀)
    have hU'_open : IsOpen U' := isOpen_ne_fun (ψ i₀).continuous continuous_const
    have hUK : U' ⊆ K := subset_tsupport _
    have hK_closed : IsClosed K := isClosed_tsupport _
    have hKW : K ⊆ W i₀ := hψ i₀
    have : NormalSpace K := hK_closed.isClosedEmbedding_subtypeVal.normalSpace
    have : ParacompactSpace K := hK_closed.isClosedEmbedding_subtypeVal.paracompactSpace
    let G : K → Set E := fun z ↦ closure (T z.1 ∩ Metric.ball (y₀ i₀) (r₀ i₀))
    have hG_lhc : LowerHemicontinuous G := by
      have h1 : LowerHemicontinuous (fun z : K ↦ T z.1 ∩ Metric.ball (y₀ i₀) (r₀ i₀)) :=
        (hT_lhc.comp continuous_subtype_val).inter_hasOpenCGraph (.const Metric.isOpen_ball)
      exact lowerHemicontinuous_closure h1
    have hG_ne : ∀ z : K, (G z).Nonempty := fun z ↦
      ((hW_prop i₀ z.1 (hKW z.2)).2).closure
    have hG_conv : ∀ z : K, Convex ℝ (G z) := fun z ↦
      ((hT_conv z.1).inter (convex_ball (y₀ i₀) (r₀ i₀))).closure
    have hG_closed : ∀ z : K, IsClosed (G z) := fun _ ↦ isClosed_closure
    obtain ⟨f₀, hf₀_cont, hf₀_mem⟩ :=
      hG_lhc.exists_continuous_selection hG_ne hG_conv hG_closed
    classical
    let g : X → E := fun x ↦ if hx : x ∈ K then f₀ ⟨x, hx⟩ else 0
    have hg_on : ContinuousOn g K := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrest : K.domRestrict g = f₀ := by
        ext z
        simp only [Set.domRestrict_apply, g, z.2, ↓reduceDIte]
      rwa [hrest]
    refine ⟨U', g, hU'_open, hi₀, fun x hxU ↦ ?_, fun x hxU ↦ ?_⟩
    · exact (hg_on.mono hUK).continuousAt (hU'_open.mem_nhds hxU)
    · have hxK : x ∈ K := hUK hxU
      have hmem_cl : f₀ ⟨x, hxK⟩ ∈ closure (T x ∩ Metric.ball (y₀ i₀) (r₀ i₀)) :=
        hf₀_mem ⟨x, hxK⟩
      have hsub_cl : closure (T x ∩ Metric.ball (y₀ i₀) (r₀ i₀)) ⊆
          T x ∩ Metric.closedBall (y₀ i₀) (r₀ i₀) := by
        refine (closure_inter_subset_inter_closure _ _).trans ?_
        rw [(hT_closed x).closure_eq]
        exact Set.inter_subset_inter_right _ Metric.closure_ball_subset_closedBall
      have hmem_cb := hsub_cl hmem_cl
      have hg_eq : g x = f₀ ⟨x, hxK⟩ := by simp only [g, hxK, ↓reduceDIte]
      rw [hg_eq]
      exact ⟨hmem_cb.1, (hW_prop i₀ x (hKW hxK)).1 hmem_cb.2⟩
  choose U' g hU'_open hx₀U' hg_cont hg_mem using hopen_ref
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (s := Set.univ) isClosed_univ U' hU'_open
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx₀U' x⟩
  refine ⟨fun x ↦ ∑ᶠ x₀ : X, φ x₀ x • g x₀ x,
    φ.continuous_finsum_smul fun x₀ x hx ↦ hg_cont x₀ x (hφ x₀ hx), fun x ↦ ?_⟩
  refine (convex_convexHull ℝ (T x ∩ S x)).finsum_mem (fun x₀ ↦ φ.nonneg x₀ x)
    (φ.sum_eq_one (Set.mem_univ x)) fun x₀ hx₀ ↦ ?_
  exact subset_convexHull ℝ (T x ∩ S x) (hg_mem x₀ x (hφ x₀ (subset_tsupport _ hx₀)))

end OpenGraphInterBanachSelection

end TopologicalSpace
