/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Separation.LocallyHausdorff
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Bases
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.NotSimplyConnected

/-!
# The Line with $k$ Inseparable Origins

This module defines the $k$-branch line with $k$ inseparable origins
`PaperLib.TopologicalSpace.LineWithOrigins k` ($\mathscr{L}_k^\sharp =
(\mathbb{R} \times \mathrm{Fin}\,k) / {\sim}$ identifying $(x, i) \sim (x, j)$ for $x \neq 0$) on
top of `PaperLib.Topology.Separation.LocallyHausdorff`, and establishes its separation, manifold,
connectivity, pseudometric, symmetry, and fundamental-group properties unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quotient geometry and manifold structure**: open quotient projection `mk`, open chart
   embeddings `chart i : ℝ → LineWithOrigins k`, open projection `proj`, homeomorphisms for
   $k = 0, 1, 2$, `ChartedSpace ℝ (LineWithOrigins k)`, `SecondCountableTopology`,
   `LocallyCompactSpace`, `IsLocallyHausdorff`, `T1Space`, `PathConnectedSpace`, and
   `ConnectedSpace`.
2. **Inseparable origins vs. discrete origin subspace**: when $2 \le k$, `LineWithOrigins k` is
   not Hausdorff (`not_t2Space`), its relation `lineWithOriginsSetoid k` is not closed, any two
   origins share intersecting neighborhoods (`not_disjoint_nhds_origin`) with
   `origin j ∈ closure N` for open `N ∋ origin i`, yet `Set.range (chart i)` misses `origin j`
   ($j \neq i$) so `𝓝 (origin i) ≠ 𝓝 (origin j)`; hence `Set.range origin` is discrete and maps
   from preconnected spaces into `Set.range origin` are constant
   (`eq_const_of_range_subset_origins`).
3. **Branch permutations and pseudometric obstruction**: `Equiv.Perm (Fin k)` acts continuously
   by homeomorphisms `permHomeomorph`; `projPseudoMetricSpace k` satisfies
   `dist p q = |proj p - proj q|`, whereas no pseudometric induces the quotient topology when
   $2 \le k$.
4. **Twisted $\mathbb{Z}$-covering and nontrivial fundamental group**: constructing a
   $\mathbb{Z}$-sheeted covering `LineTwistCover → LineWithTwoOrigins`
   (`LineTwistCover.isCoveringMap_proj`) and mapping `LineWithOrigins k` onto `LineWithTwoOrigins`
   shows that for all $k \ge 2$ and every `p`, `FundamentalGroup (LineWithOrigins k) p` is
   infinite (`infinite_fundamentalGroup`), so `LineWithOrigins k` is neither simply connected nor
   contractible, whereas `LineWithOrigins 1` is.

## Main definitions

- `PaperLib.TopologicalSpace.lineWithOriginsSetoid`, `PaperLib.TopologicalSpace.LineWithOrigins`:
  defining equivalence relation and quotient space $\mathscr{L}_k^\sharp$.
- `PaperLib.TopologicalSpace.LineWithOrigins.mk`,
  `PaperLib.TopologicalSpace.LineWithOrigins.chart`,
  `PaperLib.TopologicalSpace.LineWithOrigins.origin`,
  `PaperLib.TopologicalSpace.LineWithOrigins.proj`:
  quotient map, $i$-th real chart, $i$-th origin, and coordinate projection to $\mathbb{R}$.
- `PaperLib.TopologicalSpace.LineWithOrigins.homeomorphEmpty`,
  `PaperLib.TopologicalSpace.LineWithOrigins.homeomorphReal`,
  `PaperLib.TopologicalSpace.LineWithOrigins.homeomorphLineWithTwoOrigins`:
  canonical homeomorphisms for $k = 0, 1, 2$.
- `PaperLib.TopologicalSpace.LineWithOrigins.permHomeomorph`,
  `PaperLib.TopologicalSpace.LineWithOrigins.projPseudoMetricSpace`:
  branch-permutation homeomorphisms and projection-induced pseudometric.
- `PaperLib.TopologicalSpace.lineTwistCoverSetoid`, `PaperLib.TopologicalSpace.LineTwistCover`,
  `PaperLib.TopologicalSpace.LineTwistCover.mk`, `PaperLib.TopologicalSpace.LineTwistCover.proj`:
  $\mathbb{Z}$-sheeted twisted cover over `LineWithTwoOrigins`.

## Main results

- `PaperLib.TopologicalSpace.LineWithOrigins.isOpenEmbedding_chart`,
  `PaperLib.TopologicalSpace.LineWithOrigins.isOpenQuotientMap_mk`,
  `PaperLib.TopologicalSpace.LineWithOrigins.isOpenMap_proj`,
  `PaperLib.TopologicalSpace.LineWithOrigins.instChartedSpaceReal`:
  open chart embeddings, open quotient/projection maps, and 1-manifold atlas.
- `PaperLib.TopologicalSpace.not_isClosed_lineWithOriginsSetoid`,
  `PaperLib.TopologicalSpace.LineWithOrigins.not_t2Space`,
  `PaperLib.TopologicalSpace.LineWithOrigins.not_disjoint_nhds_origin`,
  `PaperLib.TopologicalSpace.LineWithOrigins.origin_mem_closure_of_isOpen`,
  `PaperLib.TopologicalSpace.LineWithOrigins.origin_notMem_range_chart`,
  `PaperLib.TopologicalSpace.LineWithOrigins.nhds_origin_ne`,
  `PaperLib.TopologicalSpace.LineWithOrigins.discreteTopology_range_origin`,
  `PaperLib.TopologicalSpace.LineWithOrigins.eq_const_of_range_subset_origins`:
  separation failures, non-disjoint origin neighborhoods, and discrete origin subspace.
- `PaperLib.TopologicalSpace.LineWithOrigins.projDist_eq_zero_iff`,
  `PaperLib.TopologicalSpace.LineWithOrigins.not_pseudoMetricSpace_toTopologicalSpace_eq`:
  zero-distance locus and non-pseudometrizability for $k \ge 2$.
- `PaperLib.TopologicalSpace.LineTwistCover.isCoveringMap_proj`,
  `PaperLib.TopologicalSpace.LineWithOrigins.infinite_fundamentalGroup`,
  `PaperLib.TopologicalSpace.LineWithOrigins.nontrivial_fundamentalGroup`,
  `PaperLib.TopologicalSpace.LineWithOrigins.not_simplyConnectedSpace`,
  `PaperLib.TopologicalSpace.LineWithOrigins.not_contractibleSpace`:
  covering-map structure and infinitude of $\pi_1(\mathscr{L}_k^\sharp)$ for $k \ge 2$.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York, 2012, doi:10.1007/978-1-4419-9982-5.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002,
  ISBN 0-521-79540-0.
* L. A. Steen and J. A. Seebach, Jr., *Counterexamples in Topology*, 2nd ed., Springer-Verlag,
  New York, 1978, doi:10.1007/978-1-4612-6290-9.

## Tags

non-Hausdorff manifold, line with multiple origins, locally Hausdorff, covering space,
fundamental group
-/

public section

open Filter Function Set Topology
open TopologicalSpace (IsLocallyHausdorff LineWithTwoOrigins isLocallyHausdorff_of_iUnion_isOpen
  lineWithTwoOriginsSetoid secondCountableTopology_of_countable_cover)
open scoped ContinuousMap

namespace PaperLib.TopologicalSpace

/-! ### 1. Equivalence relation and quotient definition -/

section Setoid

/-- The equivalence relation on $\mathbb{R} \times \mathrm{Fin}\,k$ identifying $(x, i)$ and
$(y, j)$ whenever $x = y$ and either $x \neq 0$ or $i = j$. -/
@[expose, instance_reducible] def lineWithOriginsSetoid (k : ℕ) : Setoid (ℝ × Fin k) where
  r p q := p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2)
  iseqv :=
    { refl _ := ⟨rfl, Or.inr rfl⟩
      symm := by
        rintro ⟨x, i⟩ ⟨y, j⟩ ⟨hxy, hne | hij⟩
        · exact ⟨hxy.symm, Or.inl (hxy ▸ hne)⟩
        · exact ⟨hxy.symm, Or.inr hij.symm⟩
      trans := by
        rintro ⟨x, i⟩ ⟨y, j⟩ ⟨z, l⟩ ⟨hxy, h₁⟩ ⟨hyz, h₂⟩
        refine ⟨hxy.trans hyz, ?_⟩
        rcases h₁ with hne | hij
        · exact Or.inl hne
        · rcases h₂ with hne | hjl
          · exact Or.inl (hxy.symm ▸ hne)
          · exact Or.inr (hij.trans hjl) }

/-- Explicit equational definition of `lineWithOriginsSetoid`. -/
lemma lineWithOriginsSetoid_rel_def (k : ℕ) (p q : ℝ × Fin k) :
    (lineWithOriginsSetoid k).r p q = (p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2)) := rfl

/-- Equivalence characterization of `lineWithOriginsSetoid`. -/
@[grind =] lemma lineWithOriginsSetoid_rel {k : ℕ} {p q : ℝ × Fin k} :
    (lineWithOriginsSetoid k).r p q ↔ p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2) := Iff.rfl

/-- For $2 \le k$, the defining equivalence relation of `LineWithOrigins k` is not closed in
$(\mathbb{R} \times \mathrm{Fin}\,k) \times (\mathbb{R} \times \mathrm{Fin}\,k)$. -/
theorem not_isClosed_lineWithOriginsSetoid {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsClosed {p : (ℝ × Fin k) × (ℝ × Fin k) | (lineWithOriginsSetoid k).r p.1 p.2} := by
  intro hclosed
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let S := {p : (ℝ × Fin k) × (ℝ × Fin k) | (lineWithOriginsSetoid k).r p.1 p.2}
  have hmem : (((0 : ℝ), i₀), ((0 : ℝ), i₁)) ∈ closure S := by
    rw [mem_closure_iff]
    intro U hUo hUmem
    rcases isOpen_prod_iff.mp hUo _ _ hUmem with ⟨U₁, U₂, hU₁o, hU₂o, hU₁, hU₂, hsub⟩
    have hproj : IsOpen ((fun x : ℝ ↦ (x, i₀)) ⁻¹' U₁ ∩ (fun x : ℝ ↦ (x, i₁)) ⁻¹' U₂) :=
      (hU₁o.preimage (continuous_id.prodMk continuous_const)).inter
        (hU₂o.preimage (continuous_id.prodMk continuous_const))
    rcases Metric.isOpen_iff.mp hproj 0 ⟨hU₁, hU₂⟩ with ⟨ε, hε, hball⟩
    have ht_pos : 0 < ε / 2 := half_pos hε
    have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith
    obtain ⟨h1, h2⟩ := hball ht_mem
    exact ⟨((ε / 2, i₀), (ε / 2, i₁)), hsub (Set.mk_mem_prod h1 h2), rfl, Or.inl ht_pos.ne'⟩
  rw [hclosed.closure_eq] at hmem
  rcases hmem.2 with h0 | h01
  · exact h0 rfl
  · exact absurd (congrArg Fin.val h01) (by simp [i₀, i₁])

end Setoid

/-- The *line with $k$ inseparable origins* $(\mathbb{R} \times \mathrm{Fin}\,k) / {\sim}$,
formed by gluing $k$ copies of $\mathbb{R}$ along $\mathbb{R} \setminus \{0\}$ with the quotient
topology. -/
abbrev LineWithOrigins (k : ℕ) : Type := Quotient (lineWithOriginsSetoid k)

namespace LineWithOrigins

section MapsAndCharts

/-- Canonical quotient map $\mathbb{R} \times \mathrm{Fin}\,k \to \mathscr{L}_k^\sharp$. -/
def mk {k : ℕ} (p : ℝ × Fin k) : LineWithOrigins k := Quotient.mk (lineWithOriginsSetoid k) p

/-- Explicit definition of `LineWithOrigins.mk`. -/
lemma mk_def {k : ℕ} (p : ℝ × Fin k) : mk p = Quotient.mk (lineWithOriginsSetoid k) p := by rfl

/-- Quotient equality criterion for `LineWithOrigins.mk`. -/
@[grind =] lemma mk_eq_mk_iff {k : ℕ} {p q : ℝ × Fin k} :
    mk p = mk q ↔ p.1 = q.1 ∧ (p.1 ≠ 0 ∨ p.2 = q.2) := Quotient.eq

/-- The quotient map `LineWithOrigins.mk` is continuous. -/
@[fun_prop] theorem continuous_mk {k : ℕ} : Continuous (mk (k := k)) := continuous_quotient_mk'

/-- The $i$-th chart inclusion $\mathbb{R} \to \mathscr{L}_k^\sharp$. -/
def chart {k : ℕ} (i : Fin k) (x : ℝ) : LineWithOrigins k := mk (x, i)

/-- Explicit definition of `LineWithOrigins.chart`. -/
lemma chart_def {k : ℕ} (i : Fin k) (x : ℝ) : chart i x = mk (x, i) := by rfl

/-- The $i$-th origin $o_i := [0]_i$ in `LineWithOrigins k`. -/
def origin {k : ℕ} (i : Fin k) : LineWithOrigins k := chart i 0

/-- Explicit definition of `LineWithOrigins.origin`. -/
lemma origin_def {k : ℕ} (i : Fin k) : origin i = chart i 0 := by rfl

/-- Evaluating the $i$-th chart at $0$ yields `origin i`. -/
@[simp, grind =] lemma chart_zero {k : ℕ} (i : Fin k) : chart i 0 = origin i := by rfl

/-- Away from $0 \in \mathbb{R}$, all chart inclusions coincide. -/
theorem chart_eq_of_ne_zero {k : ℕ} {x : ℝ} (hx : x ≠ 0) (i j : Fin k) :
    chart i x = chart j x := mk_eq_mk_iff.mpr ⟨rfl, Or.inl hx⟩

/-- Distinct indices yield distinct origins in `LineWithOrigins k`. -/
theorem origin_injective {k : ℕ} : Function.Injective (origin (k := k)) := fun _ _ h ↦
  (mk_eq_mk_iff.mp h).2.resolve_left (fun h0 ↦ h0 rfl)

/-- Equality of origins reduces to equality of indices. -/
@[simp, grind =] theorem origin_inj {k : ℕ} {i j : Fin k} : origin i = origin j ↔ i = j :=
  origin_injective.eq_iff

/-- Distinct indices give distinct origins. -/
theorem origin_ne_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) : origin i ≠ origin j :=
  origin_injective.ne hij

/-- The coordinate projection $\mathscr{L}_k^\sharp \to \mathbb{R}$ sending $[x]_i$ to $x$. -/
def proj {k : ℕ} : LineWithOrigins k → ℝ :=
  Quotient.lift (s := lineWithOriginsSetoid k) Prod.fst fun _ _ h ↦ h.1

/-- Explicit definition of `LineWithOrigins.proj`. -/
lemma proj_def {k : ℕ} :
    proj (k := k) = Quotient.lift (s := lineWithOriginsSetoid k) Prod.fst fun _ _ h ↦ h.1 := by
  rfl

/-- `proj` evaluates on `mk p` to `p.1`. -/
@[simp, grind =] lemma proj_mk {k : ℕ} (p : ℝ × Fin k) : proj (mk p) = p.1 := by rfl

/-- `proj` is a left inverse to every chart inclusion `chart i`. -/
@[simp, grind =] lemma proj_chart {k : ℕ} (i : Fin k) (x : ℝ) : proj (chart i x) = x := by rfl

/-- Every origin projects to $0$ under `proj`. -/
@[simp, grind =] lemma proj_origin {k : ℕ} (i : Fin k) : proj (origin i) = 0 := by rfl

/-- Any point projecting to $0$ under `proj` is one of the origins `origin i`. -/
theorem exists_origin_of_proj_eq_zero {k : ℕ} {p : LineWithOrigins k} (hp : proj p = 0) :
    ∃ i : Fin k, p = origin i :=
  Quotient.inductionOn p (fun ⟨_, i⟩ hp ↦ by change _ = 0 at hp; subst hp; exact ⟨i, rfl⟩) hp

/-- Any point with nonzero `proj` is independent of branch index. -/
theorem eq_chart_of_proj_ne_zero {k : ℕ} {p : LineWithOrigins k} (hp : proj p ≠ 0) (i : Fin k) :
    p = chart i (proj p) :=
  Quotient.inductionOn p (fun ⟨_, j⟩ hp ↦ chart_eq_of_ne_zero hp j i) hp

/-- The projection `LineWithOrigins.proj` is continuous. -/
@[fun_prop] theorem continuous_proj {k : ℕ} : Continuous (proj (k := k)) :=
  continuous_fst.quotient_lift (s := lineWithOriginsSetoid k) fun _ _ h ↦ h.1

/-- Each chart inclusion `chart i` is continuous. -/
@[fun_prop] theorem continuous_chart {k : ℕ} (i : Fin k) : Continuous (chart (k := k) i) :=
  continuous_mk.comp (continuous_id.prodMk continuous_const)

/-- Each chart inclusion `chart i` is injective. -/
theorem chart_injective {k : ℕ} (i : Fin k) : Function.Injective (chart (k := k) i) :=
  fun _ _ hxy ↦ by simpa using congrArg proj hxy

private lemma preimage_mk_image_chart {k : ℕ} (i : Fin k) (W : Set ℝ) :
    mk ⁻¹' (chart i '' W) = W ×ˢ ({i} : Set (Fin k)) ∪ (W \ {0}) ×ˢ ({i}ᶜ : Set (Fin k)) := by
  ext ⟨x, j⟩
  simp only [Set.mem_preimage, Set.mem_image, chart_def, mk_eq_mk_iff, Set.mem_union,
    Set.mem_prod, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨y, hyW, rfl, hne | hij⟩
    · by_cases hj : j = i
      · exact Or.inl ⟨hyW, hj⟩
      · exact Or.inr ⟨⟨hyW, hne⟩, hj⟩
    · exact Or.inl ⟨hyW, hij.symm⟩
  · rintro (⟨hxW, rfl⟩ | ⟨⟨hxW, hx0⟩, _⟩)
    · exact ⟨x, hxW, rfl, Or.inr rfl⟩
    · exact ⟨x, hxW, rfl, Or.inl hx0⟩

/-- Each chart inclusion `chart i : ℝ → LineWithOrigins k` is an open map. -/
theorem isOpenMap_chart {k : ℕ} (i : Fin k) : IsOpenMap (chart (k := k) i) := fun W hW ↦ by
  rw [(isQuotientMap_quotient_mk' (s := lineWithOriginsSetoid k)).isOpen_preimage.symm]
  change IsOpen (mk ⁻¹' (chart i '' W))
  rw [preimage_mk_image_chart]
  exact (hW.prod (isOpen_discrete {i})).union
    ((hW.sdiff isClosed_singleton).prod (isOpen_discrete {i}ᶜ))

/-- Each chart inclusion `chart i : ℝ → LineWithOrigins k` is a topological open embedding. -/
theorem isOpenEmbedding_chart {k : ℕ} (i : Fin k) : IsOpenEmbedding (chart (k := k) i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_chart i) (chart_injective i) (isOpenMap_chart i)

/-- The image of each chart `chart i` is open in `LineWithOrigins k`. -/
theorem isOpen_range_chart {k : ℕ} (i : Fin k) : IsOpen (Set.range (chart (k := k) i)) :=
  (isOpenEmbedding_chart i).isOpen_range

/-- The open chart images `Set.range (chart i)` cover `LineWithOrigins k`. -/
theorem iUnion_range_chart (k : ℕ) : (⋃ i : Fin k, Set.range (chart (k := k) i)) = Set.univ := by
  ext q; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact Quotient.inductionOn q fun ⟨x, i⟩ ↦ ⟨i, x, rfl⟩

/-- The quotient map `LineWithOrigins.mk` is an open map. -/
theorem isOpenMap_mk (k : ℕ) : IsOpenMap (mk (k := k)) := fun U hU ↦ by
  rw [(isQuotientMap_quotient_mk' (s := lineWithOriginsSetoid k)).isOpen_preimage.symm]
  have hpre : mk ⁻¹' (mk '' U) =
      U ∪ ⋃ j : Fin k, (((fun x : ℝ ↦ (x, j)) ⁻¹' U) \ {0}) ×ˢ Set.univ := by
    ext ⟨x, i⟩
    simp only [Set.mem_preimage, Set.mem_image, mk_eq_mk_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_prod, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨y, j⟩, hjU, rfl, hne | hij⟩
      · exact Or.inr ⟨j, hjU, hne⟩
      · subst hij; exact Or.inl hjU
    · rintro (hiU | ⟨j, hjU, hne⟩)
      · exact ⟨(x, i), hiU, rfl, Or.inr rfl⟩
      · exact ⟨(x, j), hjU, rfl, Or.inl hne⟩
  change IsOpen (mk ⁻¹' (mk '' U))
  rw [hpre]
  exact hU.union (isOpen_iUnion fun j ↦
    ((hU.preimage (continuous_id.prodMk continuous_const)).sdiff isClosed_singleton).prod
      isOpen_univ)

/-- The quotient map `LineWithOrigins.mk` is an open quotient map. -/
theorem isOpenQuotientMap_mk (k : ℕ) : IsOpenQuotientMap (mk (k := k)) :=
  ⟨Quotient.mk_surjective, continuous_mk, isOpenMap_mk k⟩

/-- The coordinate projection `LineWithOrigins.proj` onto $\mathbb{R}$ is an open map. -/
theorem isOpenMap_proj (k : ℕ) : IsOpenMap (proj (k := k)) := fun U hU ↦ by
  have him : proj '' U = ⋃ i : Fin k, chart i ⁻¹' U := by
    ext x; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    exact ⟨fun ⟨q, hqU, hq⟩ ↦ hq ▸ Quotient.inductionOn q (fun ⟨_, i⟩ hqU ↦ ⟨i, hqU⟩) hqU,
      fun ⟨i, hiU⟩ ↦ ⟨chart i x, hiU, proj_chart i x⟩⟩
  rw [him]
  exact isOpen_iUnion fun i ↦ hU.preimage (continuous_chart i)

end MapsAndCharts

/-! ### 2. Canonical homeomorphisms, manifold structure, and countability -/

section StructureAndTopology

/-- When $k = 0$, `LineWithOrigins 0` is empty and homeomorphic to `Empty`. -/
def homeomorphEmpty : LineWithOrigins 0 ≃ₜ Empty where
  toFun := Quotient.lift (fun p : ℝ × Fin 0 ↦ Fin.elim0 p.2) fun _ p _ ↦ Fin.elim0 p.2
  invFun e := e.elim
  left_inv q := Quotient.inductionOn q fun p ↦ Fin.elim0 p.2
  right_inv e := e.elim
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr fun p ↦ Fin.elim0 p.2).quotient_lift _
  continuous_invFun := continuous_of_discreteTopology

/-- `LineWithOrigins 0` is empty. -/
instance instIsEmptyZero : IsEmpty (LineWithOrigins 0) := homeomorphEmpty.isEmpty

/-- When $k = 1$, `LineWithOrigins 1` is canonically homeomorphic to $\mathbb{R}$. -/
def homeomorphReal : LineWithOrigins 1 ≃ₜ ℝ where
  toFun := proj
  invFun := chart 0
  left_inv q := Quotient.inductionOn q fun ⟨_, i⟩ ↦ by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  right_inv := proj_chart 0
  continuous_toFun := continuous_proj
  continuous_invFun := continuous_chart 0

/-- Forward evaluation of `homeomorphReal`. -/
@[simp, grind =] lemma homeomorphReal_apply (q : LineWithOrigins 1) :
    homeomorphReal q = proj q := by
  rfl

/-- Inverse evaluation of `homeomorphReal`. -/
@[simp, grind =] lemma homeomorphReal_symm_apply (x : ℝ) :
    homeomorphReal.symm x = chart 0 x := by
  rfl

/-- `LineWithOrigins 2` is canonically homeomorphic to `LineWithTwoOrigins`. -/
def homeomorphLineWithTwoOrigins : LineWithOrigins 2 ≃ₜ LineWithTwoOrigins where
  toFun := Quotient.lift
    (fun p : ℝ × Fin 2 ↦ LineWithTwoOrigins.chart (decide (p.2 = 1)) p.1)
    fun _ _ ⟨hxy, h⟩ ↦ by
      rcases h with hne | hij
      · exact hxy ▸ LineWithTwoOrigins.chart_eq_of_ne_zero hne _ _
      · rw [hxy, hij]
  invFun := Quotient.lift (fun p : ℝ × Bool ↦ chart (if p.2 then 1 else 0) p.1)
    fun _ _ ⟨hxy, h⟩ ↦ by
      rcases h with hne | hbb
      · exact hxy ▸ chart_eq_of_ne_zero hne _ _
      · rw [hxy, hbb]
  left_inv q := Quotient.inductionOn q fun ⟨x, i⟩ ↦ by
    fin_cases i
    · change Quotient.lift (fun p : ℝ × Bool ↦ chart (if p.2 then 1 else 0) p.1) _
        (LineWithTwoOrigins.chart false x) = chart 0 x
      rw [LineWithTwoOrigins.chart_def, LineWithTwoOrigins.mk_def]; rfl
    · change Quotient.lift (fun p : ℝ × Bool ↦ chart (if p.2 then 1 else 0) p.1) _
        (LineWithTwoOrigins.chart true x) = chart 1 x
      rw [LineWithTwoOrigins.chart_def, LineWithTwoOrigins.mk_def]; rfl
  right_inv q := Quotient.inductionOn q fun ⟨x, b⟩ ↦ by
    change LineWithTwoOrigins.chart (decide ((if b then (1 : Fin 2) else 0) = 1)) x =
      Quotient.mk lineWithTwoOriginsSetoid (x, b)
    cases b <;> simp [LineWithTwoOrigins.chart_def, LineWithTwoOrigins.mk_def]
  continuous_toFun :=
    (continuous_prod_of_discrete_right.mpr fun i : Fin 2 ↦
      (LineWithTwoOrigins.isOpenEmbedding_chart (decide (i = 1))).continuous).quotient_lift _
  continuous_invFun :=
    (continuous_prod_of_discrete_right.mpr fun b : Bool ↦
      continuous_chart (if b then (1 : Fin 2) else 0)).quotient_lift _

/-- `homeomorphLineWithTwoOrigins` maps `chart i x` to
`LineWithTwoOrigins.chart (decide (i = 1)) x`. -/
@[simp, grind =] lemma homeomorphLineWithTwoOrigins_chart (i : Fin 2) (x : ℝ) :
    homeomorphLineWithTwoOrigins (chart i x) = LineWithTwoOrigins.chart (decide (i = 1)) x := by
  rfl

/-- `homeomorphLineWithTwoOrigins` maps `origin i` to
`LineWithTwoOrigins.origin (decide (i = 1))`. -/
@[simp, grind =] lemma homeomorphLineWithTwoOrigins_origin (i : Fin 2) :
    homeomorphLineWithTwoOrigins (origin i) = LineWithTwoOrigins.origin (decide (i = 1)) := by
  rw [origin_def, LineWithTwoOrigins.origin_def, homeomorphLineWithTwoOrigins_chart]

/-- For every $k \ge 1$, `LineWithOrigins k` is nontrivial. -/
instance instNontrivial {k : ℕ} [NeZero k] : Nontrivial (LineWithOrigins k) :=
  ⟨⟨chart 0 0, chart 0 1, fun h ↦ zero_ne_one (congrArg proj h)⟩⟩

/-- Every `LineWithOrigins k` is locally Hausdorff. -/
instance instIsLocallyHausdorff (k : ℕ) : IsLocallyHausdorff (LineWithOrigins k) :=
  isLocallyHausdorff_of_iUnion_isOpen isOpen_range_chart
    (fun i ↦ (isOpenEmbedding_chart i).isEmbedding.toHomeomorph.symm.isEmbedding.t2Space)
    (iUnion_range_chart k)

/-- Every `LineWithOrigins k` is a $T_1$ space. -/
instance instT1Space (k : ℕ) : T1Space (LineWithOrigins k) :=
  IsLocallyHausdorff.t1Space (LineWithOrigins k)

/-- Every `LineWithOrigins k` is second countable. -/
instance instSecondCountableTopology (k : ℕ) : SecondCountableTopology (LineWithOrigins k) :=
  have _instSC : ∀ i : Fin k, SecondCountableTopology (Set.range (chart (k := k) i)) := fun i ↦
    (isOpenEmbedding_chart i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  secondCountableTopology_of_countable_cover isOpen_range_chart (iUnion_range_chart k)

/-- Every `LineWithOrigins k` is a 1-dimensional locally Euclidean space (`ChartedSpace ℝ`). -/
noncomputable instance instChartedSpaceReal (k : ℕ) :
    ChartedSpace ℝ (LineWithOrigins k) where
  atlas := Set.range fun i : Fin k ↦
    ((isOpenEmbedding_chart (k := k) i).toOpenPartialHomeomorph (chart i)).symm
  chartAt p :=
    ((isOpenEmbedding_chart (k := k) (Quotient.out p).2).toOpenPartialHomeomorph
      (chart (Quotient.out p).2)).symm
  mem_chart_source p := by
    rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨(Quotient.out p).1, ?_⟩
    simpa only [chart_def, mk_def, Prod.mk.eta] using Quotient.out_eq p
  chart_mem_atlas p := Set.mem_range_self _

/-- Every `LineWithOrigins k` is locally compact. -/
instance instLocallyCompactSpace (k : ℕ) : LocallyCompactSpace (LineWithOrigins k) :=
  ChartedSpace.locallyCompactSpace ℝ (LineWithOrigins k)

/-- For every $k \ge 1$, `LineWithOrigins k` is path-connected. -/
instance instPathConnectedSpace {k : ℕ} [NeZero k] : PathConnectedSpace (LineWithOrigins k) := by
  refine ⟨⟨origin 0⟩, fun x y ↦ ?_⟩
  have hjoin : ∀ p : LineWithOrigins k, Joined p (chart (0 : Fin k) 1) := fun p ↦
    Quotient.inductionOn p fun ⟨a, i⟩ ↦
      ⟨{ toFun := fun t ↦ chart i ((1 - (t : ℝ)) * a + (t : ℝ))
         continuous_toFun := (continuous_chart i).comp (by fun_prop)
         source' := by simp [chart_def, mk_def]
         target' := by simpa [chart_def, mk_def] using chart_eq_of_ne_zero one_ne_zero i 0 }⟩
  exact (hjoin x).trans (hjoin y).symm

/-- For every $k \ge 1$, `LineWithOrigins k` is connected. -/
instance instConnectedSpace {k : ℕ} [NeZero k] : ConnectedSpace (LineWithOrigins k) :=
  PathConnectedSpace.connectedSpace

end StructureAndTopology

/-! ### 3. Separation failures, neighborhood filters, and origin constancy -/

section SeparationAndOrigins

/-- Any two origins in `LineWithOrigins k` share intersecting open neighborhoods along positive
coordinates. -/
theorem exists_mem_inter_of_isOpen_origin {k : ℕ} {i j : Fin k}
    {U V : Set (LineWithOrigins k)} (hUo : IsOpen U) (hVo : IsOpen V)
    (hi : origin i ∈ U) (hj : origin j ∈ V) : ∃ p ∈ U ∩ V, 0 < proj p := by
  have hW : IsOpen (chart i ⁻¹' U ∩ chart j ⁻¹' V) :=
    (hUo.preimage (continuous_chart i)).inter (hVo.preimage (continuous_chart j))
  rcases Metric.isOpen_iff.mp hW 0 ⟨hi, hj⟩ with ⟨ε, hε, hball⟩
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith
  obtain ⟨ht₁, ht₂⟩ := hball ht_mem
  refine ⟨chart i (ε / 2), ⟨ht₁, ?_⟩, by simp [ht_pos]⟩
  rwa [chart_eq_of_ne_zero ht_pos.ne' i j]

/-- For any two origins `origin i` and `origin j`, their neighborhood filters are not disjoint. -/
theorem not_disjoint_nhds_origin {k : ℕ} (i j : Fin k) :
    ¬ Disjoint (𝓝 (origin (k := k) i)) (𝓝 (origin (k := k) j)) := by
  rw [Filter.disjoint_iff]
  rintro ⟨U, hU, V, hV, hUV⟩
  rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀o, hiU₀⟩
  rcases mem_nhds_iff.mp hV with ⟨V₀, hV₀V, hV₀o, hjV₀⟩
  obtain ⟨p, ⟨hpU₀, hpV₀⟩, -⟩ := exists_mem_inter_of_isOpen_origin hU₀o hV₀o hiU₀ hjV₀
  exact Set.disjoint_left.mp hUV (hU₀U hpU₀) (hV₀V hpV₀)

/-- Every open neighborhood `N` of `origin i` has every `origin j` in its closure. -/
theorem origin_mem_closure_of_isOpen {k : ℕ} {i : Fin k} (j : Fin k)
    {N : Set (LineWithOrigins k)} (hNo : IsOpen N) (hi : origin i ∈ N) :
    origin j ∈ closure N := by
  rw [mem_closure_iff]
  intro V hVo hjV
  obtain ⟨p, hp, -⟩ := exists_mem_inter_of_isOpen_origin hVo hNo hjV hi
  exact ⟨p, hp.1, hp.2⟩

/-- For $2 \le k$, `LineWithOrigins k` is not Hausdorff (`¬ T2Space`). -/
theorem not_t2Space {k : ℕ} (hk : 2 ≤ k) : ¬ T2Space (LineWithOrigins k) := fun _ ↦
  not_disjoint_nhds_origin (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩
    (disjoint_nhds_nhds.mpr (origin_ne_of_ne (by simp [Fin.ext_iff])))

/-- The open chart `Set.range (chart i)` contains `origin i` while omitting every other origin
`origin j` ($j \neq i$). -/
theorem origin_notMem_range_chart {k : ℕ} {i j : Fin k} (hij : j ≠ i) :
    origin j ∉ Set.range (chart (k := k) i) := by
  rintro ⟨x, hx⟩
  have hx0 : x = 0 := by simpa using congrArg proj hx
  subst hx0; exact hij (origin_injective (by simpa using hx.symm))

/-- Distinct origins have distinct neighborhood filters because `Set.range (chart i)` separates
`𝓝 (origin i)` from `𝓝 (origin j)`. -/
theorem nhds_origin_ne {k : ℕ} {i j : Fin k} (hij : j ≠ i) :
    𝓝 (origin (k := k) i) ≠ 𝓝 (origin (k := k) j) := fun heq ↦ by
  have hmem : Set.range (chart (k := k) i) ∈ 𝓝 (origin (k := k) i) :=
    (isOpen_range_chart i).mem_nhds ⟨0, rfl⟩
  rw [heq] at hmem
  exact origin_notMem_range_chart hij (mem_of_mem_nhds hmem)

/-- The subspace of origins `Set.range origin` carries the discrete topology (as `{origin i}` is
cut out by the open chart `Set.range (chart i)`). -/
theorem discreteTopology_range_origin (k : ℕ) :
    DiscreteTopology (Set.range (origin (k := k))) := by
  rw [discreteTopology_iff_isOpen_singleton (α := Set.range (origin (k := k)))]
  rintro ⟨_, i, rfl⟩
  have heq : ({⟨origin i, i, rfl⟩} : Set (Set.range (origin (k := k)))) =
      Subtype.val ⁻¹' Set.range (chart i) := by
    ext ⟨_, j, rfl⟩
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, origin_inj, Set.mem_preimage]
    exact ⟨by rintro rfl; exact ⟨0, rfl⟩,
      fun hmem ↦ by_contra fun hij ↦ origin_notMem_range_chart hij hmem⟩
  rw [heq]; exact (isOpen_range_chart i).preimage continuous_subtype_val

/-- Every continuous map from a preconnected space into `LineWithOrigins k` taking values in
`Set.range origin` is constant. -/
theorem eq_const_of_range_subset_origins {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {k : ℕ} {f : X → LineWithOrigins k} (hf : Continuous f)
    (hsub : Set.range f ⊆ Set.range origin) (x y : X) : f x = f y := by
  have _instDisc : DiscreteTopology (Set.range (origin (k := k))) :=
    discreteTopology_range_origin k
  let g : X → Set.range (origin (k := k)) := fun a ↦ ⟨f a, hsub ⟨a, rfl⟩⟩
  have hg : Continuous g := hf.subtype_mk _
  exact congrArg Subtype.val (isPreconnected_univ.constant hg.continuousOn trivial trivial)

end SeparationAndOrigins

/-! ### 4. Branch-permutation symmetries and pseudometric properties -/

section SymmetryAndPseudometric

/-- Permuting the branch labels induces a continuous self-homeomorphism of `LineWithOrigins k`
that fixes all nonzero points and permutes the origins. -/
def permHomeomorph {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    LineWithOrigins k ≃ₜ LineWithOrigins k where
  toFun := Quotient.lift (fun p : ℝ × Fin k ↦ mk (p.1, σ p.2)) fun _ _ ⟨hxy, h⟩ ↦
    mk_eq_mk_iff.mpr ⟨hxy, h.imp id (congrArg σ)⟩
  invFun := Quotient.lift (fun p : ℝ × Fin k ↦ mk (p.1, σ.symm p.2)) fun _ _ ⟨hxy, h⟩ ↦
    mk_eq_mk_iff.mpr ⟨hxy, h.imp id (congrArg σ.symm)⟩
  left_inv q := Quotient.inductionOn q fun ⟨x, i⟩ ↦ by
    change mk (x, σ.symm (σ i)) = mk (x, i); simp
  right_inv q := Quotient.inductionOn q fun ⟨x, i⟩ ↦ by
    change mk (x, σ (σ.symm i)) = mk (x, i); simp
  continuous_toFun :=
    (continuous_mk.comp (continuous_fst.prodMk
      (continuous_of_discreteTopology.comp continuous_snd))).quotient_lift _
  continuous_invFun :=
    (continuous_mk.comp (continuous_fst.prodMk
      (continuous_of_discreteTopology.comp continuous_snd))).quotient_lift _

/-- Evaluating `permHomeomorph σ` on `chart i x` yields `chart (σ i) x`. -/
@[simp, grind =] lemma permHomeomorph_chart {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) (x : ℝ) :
    permHomeomorph σ (chart i x) = chart (σ i) x := by rfl

/-- Evaluating `permHomeomorph σ` on `origin i` yields `origin (σ i)`. -/
@[simp, grind =] lemma permHomeomorph_origin {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    permHomeomorph σ (origin i) = origin (σ i) := by rfl

/-- `permHomeomorph σ` commutes with the coordinate projection `proj`. -/
@[simp, grind =] lemma proj_permHomeomorph {k : ℕ} (σ : Equiv.Perm (Fin k))
    (q : LineWithOrigins k) : proj (permHomeomorph σ q) = proj q :=
  Quotient.inductionOn q fun _ ↦ rfl

/-- `permHomeomorph 1` is the identity homeomorphism. -/
@[simp] lemma permHomeomorph_one {k : ℕ} :
    permHomeomorph (1 : Equiv.Perm (Fin k)) = Homeomorph.refl (LineWithOrigins k) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- `permHomeomorph` respects composition / multiplication of permutations. -/
@[simp] lemma permHomeomorph_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    permHomeomorph (σ * τ) = (permHomeomorph τ).trans (permHomeomorph σ) := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- The inverse of `permHomeomorph σ` is `permHomeomorph σ⁻¹`. -/
@[simp] lemma permHomeomorph_symm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permHomeomorph σ).symm = permHomeomorph σ⁻¹ := by
  ext q; exact Quotient.inductionOn q fun _ ↦ rfl

/-- `permHomeomorph` is injective on `Equiv.Perm (Fin k)`. -/
theorem permHomeomorph_injective {k : ℕ} : Function.Injective (permHomeomorph (k := k)) :=
  fun _ _ h ↦ Equiv.ext fun i ↦ origin_injective <| by
    simpa [permHomeomorph_origin] using DFunLike.congr_fun h (origin i)

/-- The canonical projection-induced pseudometric $d(p, q) = |\mathrm{proj}(p) - \mathrm{proj}(q)|$
on `LineWithOrigins k`. Not registered as an instance so as not to shadow the quotient topology. -/
@[expose, instance_reducible] noncomputable def projPseudoMetricSpace (k : ℕ) :
    PseudoMetricSpace (LineWithOrigins k) :=
  PseudoMetricSpace.induced proj inferInstance

/-- Distance under `projPseudoMetricSpace k` equals `|proj p - proj q|`. -/
@[simp, grind =] lemma projPseudoMetricSpace_dist (k : ℕ) (p q : LineWithOrigins k) :
    @dist (LineWithOrigins k) (projPseudoMetricSpace k).toDist p q = |proj p - proj q| := rfl

/-- Two points of `LineWithOrigins k` have zero `projPseudoMetricSpace` distance iff they are equal
or both are origins. -/
theorem projDist_eq_zero_iff (k : ℕ) (p q : LineWithOrigins k) :
    @dist (LineWithOrigins k) (projPseudoMetricSpace k).toDist p q = 0 ↔
      p = q ∨ (p ∈ Set.range origin ∧ q ∈ Set.range origin) := by
  rw [projPseudoMetricSpace_dist, abs_eq_zero, sub_eq_zero]
  constructor
  · intro hpq
    by_cases hp0 : proj p = 0
    · obtain ⟨i, rfl⟩ := exists_origin_of_proj_eq_zero hp0
      obtain ⟨j, rfl⟩ := exists_origin_of_proj_eq_zero (hpq.symm.trans hp0)
      exact Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · refine Or.inl ?_
      induction p using Quotient.inductionOn with
      | h _ =>
        induction q using Quotient.inductionOn with
        | h _ => exact mk_eq_mk_iff.mpr ⟨hpq, Or.inl hp0⟩
  · rintro (rfl | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩) <;> simp

/-- For $2 \le k$, no `PseudoMetricSpace` on `LineWithOrigins k` can induce its quotient
topology, since any $T_1$ pseudometric space is Hausdorff. -/
theorem not_pseudoMetricSpace_toTopologicalSpace_eq {k : ℕ} (hk : 2 ≤ k)
    (pm : PseudoMetricSpace (LineWithOrigins k)) :
    pm.toUniformSpace.toTopologicalSpace ≠
      inferInstanceAs (TopologicalSpace (LineWithOrigins k)) := by
  intro heq
  apply not_t2Space hk
  have ht2 : @T2Space (LineWithOrigins k) pm.toUniformSpace.toTopologicalSpace := by
    let _instPM := pm
    refine @T2Space.mk (LineWithOrigins k) pm.toUniformSpace.toTopologicalSpace fun {p q} hpq ↦ ?_
    have hnot : p ∉ @closure (LineWithOrigins k) pm.toUniformSpace.toTopologicalSpace {q} := by
      rw [heq, (isClosed_singleton : IsClosed ({q} : Set (LineWithOrigins k))).closure_eq]
      exact hpq
    have hdist_ne : dist p q ≠ 0 := fun h0 ↦
      hnot (Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨q, rfl, by simpa [h0] using hε⟩)
    have hr : 0 < dist p q / 2 := half_pos (lt_of_le_of_ne dist_nonneg hdist_ne.symm)
    refine ⟨Metric.ball p (dist p q / 2), Metric.ball q (dist p q / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hr, Metric.mem_ball_self hr,
      Set.disjoint_left.mpr fun z hpz hqz ↦ ?_⟩
    have h1 := Metric.mem_ball.mp hpz
    have h2 := Metric.mem_ball.mp hqz
    have htri := dist_triangle p z q
    rw [dist_comm z p] at h1
    linarith
  convert ht2
  exact heq.symm

end SymmetryAndPseudometric

end LineWithOrigins

/-! ### 5. Twisted $\mathbb{Z}$-covering and non-triviality of $\pi_1(\mathscr{L}_k^\sharp)$ -/

section FundamentalGroup

/-- Equivalence relation defining the $\mathbb{Z}$-sheeted twisted cover `LineTwistCover` of
`LineWithTwoOrigins`. -/
@[expose, instance_reducible] def lineTwistCoverSetoid : Setoid (ℝ × Bool × ℤ) where
  r p q := p.1 = q.1 ∧ (p.1 = 0 → p.2 = q.2) ∧
    (p.1 ≠ 0 →
      (if p.1 < 0 ∧ p.2.1 then p.2.2 + 1 else p.2.2) =
        (if q.1 < 0 ∧ q.2.1 then q.2.2 + 1 else q.2.2))
  iseqv :=
    { refl _ := ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
      symm := fun ⟨hxy, h0, hne⟩ ↦
        ⟨hxy.symm, fun hy ↦ (h0 (hxy.trans hy)).symm, fun hy ↦ (hne (hxy ▸ hy)).symm⟩
      trans := fun ⟨hxy, h0₁, hne₁⟩ ⟨hyz, h0₂, hne₂⟩ ↦
        ⟨hxy.trans hyz, fun hx ↦ (h0₁ hx).trans (h0₂ (hxy.symm.trans hx)),
          fun hx ↦ (hne₁ hx).trans (hne₂ (hxy ▸ hx))⟩ }

/-- An infinite-sheeted covering space over `LineWithTwoOrigins` whose monodromy detects the
infinite-order loop passing sequentially through the two origins. -/
abbrev LineTwistCover : Type := Quotient lineTwistCoverSetoid

namespace LineTwistCover

/-- Sheet coordinate invariant for the twisted $\mathbb{Z}$-cover of `LineWithTwoOrigins`. -/
noncomputable def sheet : ℝ × Bool × ℤ → ℤ
  | (x, b, n) => if x < 0 ∧ b then n + 1 else n

private lemma sheet_false (x : ℝ) (n : ℤ) : sheet (x, false, n) = n := by
  simp [sheet]

/-- Canonical quotient map $\mathbb{R} \times \mathrm{Bool} \times \mathbb{Z} \to
\mathrm{LineTwistCover}$. -/
def mk (p : ℝ × Bool × ℤ) : LineTwistCover := Quotient.mk lineTwistCoverSetoid p

/-- Quotient equality criterion for `LineTwistCover.mk`. -/
@[grind =] lemma mk_eq_mk_iff {p q : ℝ × Bool × ℤ} :
    mk p = mk q ↔
      p.1 = q.1 ∧ (p.1 = 0 → p.2 = q.2) ∧ (p.1 ≠ 0 → sheet p = sheet q) := Quotient.eq

/-- Canonical covering projection `LineTwistCover → LineWithTwoOrigins`. -/
def proj : LineTwistCover → LineWithTwoOrigins :=
  Quotient.lift (s := lineTwistCoverSetoid) (fun p ↦ LineWithTwoOrigins.chart p.2.1 p.1)
    fun ⟨x, b₁, _⟩ ⟨_, b₂, _⟩ ⟨hxy, h0, _⟩ ↦ by
      by_cases hx : x = 0
      · obtain ⟨hb, -⟩ := Prod.mk.inj (h0 hx); rw [hxy, hb]
      · exact hxy ▸ LineWithTwoOrigins.chart_eq_of_ne_zero hx b₁ b₂

/-- `LineTwistCover.proj` evaluates on `mk (x, b, n)` to `LineWithTwoOrigins.chart b x`. -/
@[simp, grind =] lemma proj_mk (x : ℝ) (b : Bool) (n : ℤ) :
    proj (mk (x, b, n)) = LineWithTwoOrigins.chart b x := by rfl

/-- `LineTwistCover.proj` is continuous. -/
@[fun_prop] theorem continuous_proj : Continuous proj :=
  (continuous_prod_of_discrete_right.mpr fun bn : Bool × ℤ ↦
    (LineWithTwoOrigins.isOpenEmbedding_chart bn.1).continuous).quotient_lift _

private lemma sheet_sub_eq (x : ℝ) (b₀ : Bool) (m : ℤ) :
    sheet (x, b₀, m - (if x < 0 ∧ b₀ then 1 else 0)) = m := by
  dsimp only [sheet]; split_ifs <;> ring

private lemma sheet_eq_iff {b₀ : Bool} {x : ℝ} (n m : ℤ) :
    sheet (x, b₀, n) = sheet (x, b₀, m) ↔ n = m := by
  dsimp only [sheet]; split_ifs <;> omega

private lemma setoid_sheet_slice_open (b₀ b : Bool) (n m : ℤ)
    {W₀ : Set ℝ} (hW₀ : IsOpen W₀) :
    IsOpen {x : ℝ | x ∈ W₀ ∧ (x = 0 → b = b₀ ∧ n = m) ∧
      (x ≠ 0 → sheet (x, b, n) = sheet (x, b₀, m))} := by
  by_cases hb : b = b₀
  · subst hb
    by_cases hn : n = m
    · subst hn; convert hW₀ using 1; ext x; simp
    · convert (isOpen_empty : IsOpen (∅ : Set ℝ)) using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h0 hne
      by_cases hx : x = 0
      · exact hn (h0 hx).2
      · exact hn ((sheet_eq_iff n m).mp (hne hx))
  · let Spos : Set ℝ := if n = m then W₀ ∩ Set.Ioi 0 else ∅
    let Sneg : Set ℝ :=
      if (if b then n + 1 else n) = (if b₀ then m + 1 else m) then W₀ ∩ Set.Iio 0 else ∅
    have hSpos : IsOpen Spos := by
      by_cases hpos : n = m
      · simpa [Spos, hpos] using hW₀.inter isOpen_Ioi
      · simp [Spos, hpos]
    have hSneg : IsOpen Sneg := by
      by_cases hneg : (if b then n + 1 else n) = (if b₀ then m + 1 else m)
      · simpa [Sneg, hneg] using hW₀.inter isOpen_Iio
      · simp [Sneg, hneg]
    have hmem_pos (x : ℝ) : x ∈ Spos ↔ n = m ∧ x ∈ W₀ ∧ 0 < x := by
      by_cases hpos : n = m <;> simp [Spos, hpos]
    have hmem_neg (x : ℝ) :
        x ∈ Sneg ↔ (if b then n + 1 else n) = (if b₀ then m + 1 else m) ∧ x ∈ W₀ ∧ x < 0 := by
      by_cases hneg : (if b then n + 1 else n) = (if b₀ then m + 1 else m) <;> simp [Sneg, hneg]
    convert hSpos.union hSneg using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, hmem_pos, hmem_neg]
    rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · have ht1 : sheet (x, b, n) = if b then n + 1 else n := by simp [sheet, hxlt]
      have ht2 : sheet (x, b₀, m) = if b₀ then m + 1 else m := by simp [sheet, hxlt]
      simp [hxlt, hxlt.ne, hxlt.not_gt, ht1, ht2]; tauto
    · simp [hb]
    · have ht1 : sheet (x, b, n) = n := by simp [sheet, hxgt.not_gt]
      have ht2 : sheet (x, b₀, m) = m := by simp [sheet, hxgt.not_gt]
      simp [hxgt, hxgt.ne', hxgt.not_gt, ht1, ht2]; tauto

private lemma preimage_mk_trivializationSlice (b₀ : Bool) (m : ℤ) (W : Set LineWithTwoOrigins) :
    let U : Set LineTwistCover := {q | ∃ x : ℝ, q = mk (x, b₀, m)}
    let W₀ := LineWithTwoOrigins.chart b₀ ⁻¹' W
    mk ⁻¹' (proj ⁻¹' W ∩ U) =
      ⋃ bn : Bool × ℤ, {x : ℝ | x ∈ W₀ ∧ (x = 0 → bn.1 = b₀ ∧ bn.2 = m) ∧
        (x ≠ 0 → sheet (x, bn.1, bn.2) = sheet (x, b₀, m))} ×ˢ {bn} := by
  intro U W₀
  ext ⟨x, b, n⟩
  simp only [U, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxW, x', hx'⟩
    have hrel := mk_eq_mk_iff.mp hx'
    obtain rfl := hrel.1
    refine ⟨(b, n), ⟨?_, fun hx0 ↦ Prod.mk.inj (hrel.2.1 hx0), hrel.2.2⟩, rfl⟩
    have hpeq : proj (mk (x, b, n)) = LineWithTwoOrigins.chart b₀ x := congrArg proj hx'
    simpa only [proj_mk, W₀, Set.mem_preimage, hpeq] using hxW
  · rintro ⟨⟨b', n'⟩, ⟨hxW₀, h0, hne⟩, hbn⟩
    rcases Prod.mk.inj hbn with ⟨rfl, rfl⟩
    have heq : mk (x, b, n) = mk (x, b₀, m) :=
      mk_eq_mk_iff.mpr ⟨rfl, fun hx0 ↦ Prod.ext (h0 hx0).1 (h0 hx0).2, hne⟩
    refine ⟨?_, x, heq⟩
    show proj (mk (x, b, n)) ∈ W
    rw [heq, proj_mk]
    exact hxW₀

private lemma trivialization_isOpen_iff (b₀ : Bool) (m : ℤ) {W : Set LineWithTwoOrigins}
    (hWV : W ⊆ Set.range (LineWithTwoOrigins.chart b₀)) :
    let U : Set LineTwistCover := {q | ∃ x : ℝ, q = mk (x, b₀, m)}
    IsOpen (proj ⁻¹' W ∩ U) ↔ IsOpen W := by
  intro U
  let W₀ := LineWithTwoOrigins.chart b₀ ⁻¹' W
  have hW_eq : W = LineWithTwoOrigins.chart b₀ '' W₀ := (Set.image_preimage_eq_iff.mpr hWV).symm
  constructor
  · intro hUm
    have hW₀o : IsOpen W₀ := by
      have hcont : Continuous (fun x : ℝ ↦ mk (x, b₀, m)) :=
        continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
      convert hUm.preimage hcont using 1
      ext x
      exact ⟨fun hx ↦ ⟨hx, x, rfl⟩, fun hx ↦ hx.1⟩
    rw [hW_eq]
    exact (LineWithTwoOrigins.isOpenEmbedding_chart b₀).isOpenMap _ hW₀o
  · intro hW
    rw [(isQuotientMap_quotient_mk' (s := lineTwistCoverSetoid)).isOpen_preimage.symm]
    have hW₀o : IsOpen W₀ := hW.preimage (LineWithTwoOrigins.isOpenEmbedding_chart b₀).continuous
    change IsOpen (mk ⁻¹' (proj ⁻¹' W ∩ U))
    rw [preimage_mk_trivializationSlice b₀ m W]
    exact isOpen_iUnion fun bn ↦
      (setoid_sheet_slice_open b₀ bn.1 bn.2 m hW₀o).prod (isOpen_discrete {bn})

private lemma trivialization_mem_iUnion (b₀ : Bool) {q : LineTwistCover}
    (hq : proj q ∈ Set.range (LineWithTwoOrigins.chart b₀)) :
    q ∈ ⋃ m : ℤ, ({q | ∃ x : ℝ, q = mk (x, b₀, m)} : Set LineTwistCover) := by
  induction q using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨x, b, n⟩
    change proj (mk (x, b, n)) ∈ Set.range (LineWithTwoOrigins.chart b₀) at hq
    simp only [Set.mem_iUnion]
    by_cases hx : x = 0
    · subst hx
      rcases hq with ⟨y, hy⟩
      have hy_proj := congrArg LineWithTwoOrigins.proj hy
      rw [proj_mk, LineWithTwoOrigins.proj_chart, LineWithTwoOrigins.proj_chart] at hy_proj
      subst hy_proj
      by_cases hb : b = b₀
      · subst hb; exact ⟨n, 0, rfl⟩
      · exfalso
        rw [proj_mk, LineWithTwoOrigins.chart_zero, LineWithTwoOrigins.chart_zero] at hy
        cases b <;> cases b₀ <;> simp at hb
        · exact LineWithTwoOrigins.origin_false_ne_origin_true hy.symm
        · exact LineWithTwoOrigins.origin_false_ne_origin_true hy
    · let m : ℤ := sheet (x, b, n) - (if x < 0 ∧ b₀ then 1 else 0)
      refine ⟨m, x, mk_eq_mk_iff.mpr ⟨rfl, fun h0 ↦ absurd h0 hx, fun _ ↦ ?_⟩⟩
      exact (sheet_sub_eq x b₀ (sheet (x, b, n))).symm

private noncomputable def trivialization (b₀ : Bool) : Bundle.Trivialization ℤ proj :=
  let V := Set.range (LineWithTwoOrigins.chart b₀)
  let U : ℤ → Set LineTwistCover := fun m ↦ {q | ∃ x : ℝ, q = mk (x, b₀, m)}
  (LineWithTwoOrigins.isOpen_range_chart b₀).trivializationDiscrete U V
    (fun m _ hWV ↦ (trivialization_isOpen_iff b₀ m hWV).symm)
    (fun _ _ ⟨_, hx₁⟩ _ ⟨_, hx₂⟩ hproj ↦ by
      subst hx₁; subst hx₂
      simp only [proj_mk] at hproj
      rw [(LineWithTwoOrigins.isOpenEmbedding_chart b₀).injective hproj])
    (fun m _ ⟨x, hx⟩ ↦ by subst hx; exact ⟨mk (x, b₀, m), ⟨x, rfl⟩, rfl⟩)
    (fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun q ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ by
      have hrel := mk_eq_mk_iff.mp (hx₁.symm.trans hx₂)
      obtain rfl := hrel.1
      by_cases hx : x₁ = 0
      · exact hne (Prod.mk.inj (hrel.2.1 hx)).2
      · exact hne ((sheet_eq_iff (b₀ := b₀) (x := x₁) m₁ m₂).mp (hrel.2.2 hx)))
    (fun _ hq ↦ trivialization_mem_iUnion b₀ hq)

/-- The twisted $\mathbb{Z}$-projection `LineTwistCover.proj : LineTwistCover → LineWithTwoOrigins`
is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap proj := by
  classical
  refine IsCoveringMap.mk proj (fun _ ↦ ℤ)
    (fun p ↦ if _ : p ∈ Set.range (LineWithTwoOrigins.chart false)
      then trivialization false else trivialization true)
    fun p ↦ ?_
  split_ifs with hp
  · exact hp
  · have hmem : p ∈ ⋃ b : Bool, Set.range (LineWithTwoOrigins.chart b) :=
      LineWithTwoOrigins.iUnion_range_chart.symm ▸ Set.mem_univ p
    rcases Set.mem_iUnion.mp hmem with ⟨b, hb⟩
    cases b with
    | false => exact absurd hb hp
    | true => exact hb

end LineTwistCover

namespace LineWithOrigins

private def twoOriginsNegPath :
    Path (LineWithTwoOrigins.chart false 1) (LineWithTwoOrigins.chart false (-1)) where
  toFun t := LineWithTwoOrigins.chart false (1 - 2 * (t : ℝ))
  continuous_toFun := (LineWithTwoOrigins.isOpenEmbedding_chart false).continuous.comp (by fun_prop)
  source' := by norm_num
  target' := by norm_num

private def twoOriginsPosPath :
    Path (LineWithTwoOrigins.chart false (-1)) (LineWithTwoOrigins.chart false 1) where
  toFun t := LineWithTwoOrigins.chart true (2 * (t : ℝ) - 1)
  continuous_toFun := (LineWithTwoOrigins.isOpenEmbedding_chart true).continuous.comp (by fun_prop)
  source' := by norm_num; exact LineWithTwoOrigins.chart_eq_of_ne_zero (by norm_num) true false
  target' := by norm_num; exact LineWithTwoOrigins.chart_eq_of_ne_zero (by norm_num) true false

private noncomputable def twoOriginsLoop :
    Path (LineWithTwoOrigins.chart false 1) (LineWithTwoOrigins.chart false 1) :=
  twoOriginsNegPath.trans twoOriginsPosPath

private lemma twistProj_monodromy_twoOriginsLoop (n : ℤ) :
    LineTwistCover.isCoveringMap_proj.monodromy (Path.Homotopic.Quotient.mk twoOriginsLoop)
      ⟨LineTwistCover.mk (1, false, n), by simp⟩ =
    ⟨LineTwistCover.mk (1, false, n - 1), by simp⟩ := by
  let Γ₁ : Path (LineTwistCover.mk (1, false, n)) (LineTwistCover.mk (-1, false, n)) :=
    { toFun := fun t ↦ LineTwistCover.mk (1 - 2 * (t : ℝ), false, n)
      continuous_toFun := continuous_quotient_mk'.comp (by fun_prop)
      source' := by norm_num
      target' := by norm_num }
  have hmid : LineTwistCover.mk (-1, false, n) = LineTwistCover.mk (-1, true, n - 1) :=
    LineTwistCover.mk_eq_mk_iff.mpr ⟨rfl, fun h0 ↦ by norm_num at h0, fun _ ↦ by
      simp [LineTwistCover.sheet, show (-1 : ℝ) < 0 by norm_num]⟩
  let Γ₂ : Path (LineTwistCover.mk (-1, false, n)) (LineTwistCover.mk (1, false, n - 1)) :=
    { toFun := fun t ↦ LineTwistCover.mk (2 * (t : ℝ) - 1, true, n - 1)
      continuous_toFun := continuous_quotient_mk'.comp (by fun_prop)
      source' := by norm_num; exact hmid.symm
      target' := by
        norm_num
        exact LineTwistCover.mk_eq_mk_iff.mpr ⟨rfl, fun h0 ↦ by norm_num at h0, fun _ ↦ by
          simp [LineTwistCover.sheet, show ¬ ((1 : ℝ) < 0) by norm_num]⟩ }
  have hΓ₁_map :
      (Path.Homotopic.Quotient.mk Γ₁).map ⟨LineTwistCover.proj, LineTwistCover.continuous_proj⟩ =
      (Path.Homotopic.Quotient.mk twoOriginsNegPath).cast (by simp) (by simp) := by congr 1
  have hΓ₂_map :
      (Path.Homotopic.Quotient.mk Γ₂).map ⟨LineTwistCover.proj, LineTwistCover.continuous_proj⟩ =
      (Path.Homotopic.Quotient.mk twoOriginsPosPath).cast (by simp) (by simp) := by congr 1
  have hm₁ : LineTwistCover.isCoveringMap_proj.monodromy
      (Path.Homotopic.Quotient.mk twoOriginsNegPath)
      ⟨LineTwistCover.mk (1, false, n), by simp⟩ =
      ⟨LineTwistCover.mk (-1, false, n), by simp⟩ :=
    LineTwistCover.isCoveringMap_proj.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ₁) hΓ₁_map
  have hm₂ : LineTwistCover.isCoveringMap_proj.monodromy
      (Path.Homotopic.Quotient.mk twoOriginsPosPath)
      ⟨LineTwistCover.mk (-1, false, n), by simp⟩ =
      ⟨LineTwistCover.mk (1, false, n - 1), by simp⟩ :=
    LineTwistCover.isCoveringMap_proj.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ₂) hΓ₂_map
  have hcomp : Path.Homotopic.Quotient.mk twoOriginsLoop =
      (Path.Homotopic.Quotient.mk twoOriginsNegPath).trans
        (Path.Homotopic.Quotient.mk twoOriginsPosPath) := rfl
  rw [hcomp, LineTwistCover.isCoveringMap_proj.monodromy_trans_apply, hm₁, hm₂]

private lemma twistProj_monodromy_pow_shift (m : ℕ) : ∀ n : ℤ,
    LineTwistCover.isCoveringMap_proj.monodromy
      ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk twoOriginsLoop)) ^ m).toPath
      ⟨LineTwistCover.mk (1, false, n), by simp⟩ =
    ⟨LineTwistCover.mk (1, false, n - (m : ℤ)), by simp⟩ := by
  induction m with
  | zero =>
    intro n; simp [FundamentalGroup.one_def, LineTwistCover.isCoveringMap_proj.monodromy_refl]
  | succ m ih =>
    intro n
    have heq :
        ((FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk twoOriginsLoop)) ^ (m + 1)).toPath =
          (Path.Homotopic.Quotient.mk twoOriginsLoop).trans
            ((FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk twoOriginsLoop)) ^ m).toPath := by
      rw [pow_succ, FundamentalGroup.mul_def]
    rw [heq, LineTwistCover.isCoveringMap_proj.monodromy_trans_apply,
      twistProj_monodromy_twoOriginsLoop]
    simpa [sub_sub, add_comm] using ih (n - 1)

/-- Canonical retraction/collapse map $\mathscr{L}_k^\sharp \to \mathscr{L}_2^\sharp$ sending branch
$0$ to `false` and all nonzero branches $i \neq 0$ to `true`. -/
def toTwoOrigins {k : ℕ} : C(LineWithOrigins k, LineWithTwoOrigins) where
  toFun := Quotient.lift (fun p : ℝ × Fin k ↦ LineWithTwoOrigins.chart (decide (p.2.val ≠ 0)) p.1)
    fun _ _ ⟨hxy, h⟩ ↦ by
      rcases h with hne | hij
      · exact hxy ▸ LineWithTwoOrigins.chart_eq_of_ne_zero hne _ _
      · rw [hxy, hij]
  continuous_toFun :=
    (continuous_prod_of_discrete_right.mpr fun i : Fin k ↦
      (LineWithTwoOrigins.isOpenEmbedding_chart (decide (i.val ≠ 0))).continuous).quotient_lift _

/-- Evaluation of `toTwoOrigins` on `chart i x`. -/
@[simp, grind =] lemma toTwoOrigins_chart {k : ℕ} (i : Fin k) (x : ℝ) :
    toTwoOrigins (chart i x) = LineWithTwoOrigins.chart (decide (i.val ≠ 0)) x := by rfl

/-- Evaluation of `toTwoOrigins` on `origin i`. -/
@[simp, grind =] lemma toTwoOrigins_origin {k : ℕ} (i : Fin k) :
    toTwoOrigins (origin i) = LineWithTwoOrigins.origin (decide (i.val ≠ 0)) := by
  rw [origin_def, LineWithTwoOrigins.origin_def, toTwoOrigins_chart]

/-- Canonical non-nullhomotopic loop at `chart 0 1` in `LineWithOrigins k` ($2 \le k$) traversing
$1 \to o_0 \to -1 \to o_1 \to 1$. -/
noncomputable def nontrivialLoop {k : ℕ} (hk : 2 ≤ k) :
    Path (chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (1 : ℝ))
      (chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (1 : ℝ)) :=
  let p₁ : Path (chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (1 : ℝ))
      (chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (-1 : ℝ)) :=
    { toFun := fun t ↦ chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (1 - 2 * (t : ℝ))
      continuous_toFun := (continuous_chart (k := k) _).comp (by fun_prop)
      source' := by norm_num
      target' := by norm_num }
  let p₂ : Path (chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (-1 : ℝ))
      (chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ (1 : ℝ)) :=
    { toFun := fun t ↦ chart ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hk⟩ (2 * (t : ℝ) - 1)
      continuous_toFun := (continuous_chart (k := k) _).comp (by fun_prop)
      source' := by norm_num; exact chart_eq_of_ne_zero (by norm_num) _ _
      target' := by norm_num; exact chart_eq_of_ne_zero (by norm_num) _ _ }
  p₁.trans p₂

private lemma toTwoOrigins_nontrivialLoop {k : ℕ} (hk : 2 ≤ k) :
    (nontrivialLoop hk).map toTwoOrigins.continuous =
      twoOriginsLoop.cast (by simp) (by simp) := by
  ext t
  simp only [nontrivialLoop, twoOriginsLoop, Path.map_coe, Function.comp_apply, Path.trans_apply,
    twoOriginsNegPath, twoOriginsPosPath, Path.cast_coe]
  split_ifs <;> simp

/-- For every $k \ge 2$ and every basepoint $p \in \mathscr{L}_k^\sharp$, the fundamental group
`FundamentalGroup (LineWithOrigins k) p` is infinite. -/
theorem infinite_fundamentalGroup {k : ℕ} (hk : 2 ≤ k) (p : LineWithOrigins k) :
    Infinite (FundamentalGroup (LineWithOrigins k) p) := by
  have _instNeZero : NeZero k := ⟨by omega⟩
  let b₀ : LineWithOrigins k := chart ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ 1
  have hb₀ : toTwoOrigins b₀ = LineWithTwoOrigins.chart false 1 := by simp [b₀]
  let g : FundamentalGroup (LineWithOrigins k) b₀ :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (nontrivialLoop hk))
  have hinf_b₀ : Infinite (FundamentalGroup (LineWithOrigins k) b₀) := by
    refine Infinite.of_injective (fun m : ℕ ↦ g ^ m) fun m₁ m₂ hm ↦ ?_
    have hmap := congrArg (FundamentalGroup.mapOfEq (toTwoOrigins (k := k)) hb₀) hm
    rw [map_pow, map_pow] at hmap
    have hloop : FundamentalGroup.mapOfEq (toTwoOrigins (k := k)) hb₀ g =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk twoOriginsLoop) := by
      rw [FundamentalGroup.mapOfEq_apply]
      congr 1
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      exact toTwoOrigins_nontrivialLoop hk
    rw [hloop] at hmap
    have hmono := congrArg (fun γ ↦ LineTwistCover.isCoveringMap_proj.monodromy γ.toPath
      ⟨LineTwistCover.mk (1, false, 0), by simp⟩) hmap
    rw [twistProj_monodromy_pow_shift m₁ 0, twistProj_monodromy_pow_shift m₂ 0] at hmono
    have hmk := LineTwistCover.mk_eq_mk_iff.mp (congrArg Subtype.val hmono)
    have hsheet := hmk.2.2 one_ne_zero
    simp only [LineTwistCover.sheet_false] at hsheet
    omega
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected b₀ p).toEquiv.infinite_iff.mp
    hinf_b₀

/-- For every $k \ge 2$ and every basepoint $p \in \mathscr{L}_k^\sharp$, the fundamental group
`FundamentalGroup (LineWithOrigins k) p` is nontrivial. -/
theorem nontrivial_fundamentalGroup {k : ℕ} (hk : 2 ≤ k) (p : LineWithOrigins k) :
    Nontrivial (FundamentalGroup (LineWithOrigins k) p) :=
  have := infinite_fundamentalGroup hk p
  inferInstance

/-- For every $k \ge 2$, `LineWithOrigins k` is not simply connected. -/
theorem not_simplyConnectedSpace {k : ℕ} (hk : 2 ≤ k) :
    ¬ SimplyConnectedSpace (LineWithOrigins k) := by
  have _instNeZero : NeZero k := ⟨by omega⟩
  have _instNontriv := nontrivial_fundamentalGroup hk (origin 0)
  exact TauCeti.not_simplyConnectedSpace_of_nontrivial_fundamentalGroup (origin 0)

/-- For every $k \ge 2$, `LineWithOrigins k` is not contractible. -/
theorem not_contractibleSpace {k : ℕ} (hk : 2 ≤ k) : ¬ ContractibleSpace (LineWithOrigins k) :=
  TauCeti.not_contractibleSpace_of_not_simplyConnectedSpace (not_simplyConnectedSpace hk)

/-- For every $k \ge 2$, `LineWithOrigins k` is not homotopy equivalent to $\mathbb{R}$. -/
theorem isEmpty_homotopyEquiv_real {k : ℕ} (hk : 2 ≤ k) : IsEmpty (LineWithOrigins k ≃ₕ ℝ) :=
  TauCeti.isEmpty_homotopyEquiv_real_of_not_simplyConnectedSpace (not_simplyConnectedSpace hk)

/-- Sharpness at $k = 1$: `LineWithOrigins 1` is contractible (being homeomorphic to $\mathbb{R}$).
-/
theorem contractibleSpace_one : ContractibleSpace (LineWithOrigins 1) :=
  homeomorphReal.toHomotopyEquiv.contractibleSpace

/-- Sharpness at $k = 1$: `LineWithOrigins 1` is simply connected. -/
theorem simplyConnectedSpace_one : SimplyConnectedSpace (LineWithOrigins 1) :=
  homeomorphReal.toHomotopyEquiv.simplyConnectedSpace

end LineWithOrigins

end FundamentalGroup

end PaperLib.TopologicalSpace
