module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Covering.Besicovitch

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.ProductMeasure

/-!
# Besicovitch Ball Families, $\sigma$-Finite-Dimensional Metrics, and Preiss's Theorem

This module develops Besicovitch ball families, finite-dimensional and $\sigma$-finite-dimensional
metrics in the sense of Preiss (1981), and Preiss's characterization of Polish metric spaces on
which the Lebesgue differentiation theorem for closed-ball integral averages holds for every locally
finite Borel measure.

A family of positive-radius closed balls $\{\overline{B}(c_i, r_i)\}_{i \in \iota}$ in a
pseudometric space $(G, d)$ is a *Besicovitch family* (`MeasureTheory.IsBesicovitchFamily`) if no
center lies in any other ball of the family and $\bigcap_i \overline{B}(c_i, r_i) \neq \emptyset$.
A metric $d$ is *finite-dimensional* on $D \subseteq G$ (`MeasureTheory.IsFiniteDimMetricOn`) if
there exist $K \ge 1$ and $r \in (0, \infty]$ bounding the cardinality of every Besicovitch family
centered in $D$ with radii $< r$ by $K$; it is *$\sigma$-finite-dimensional*
(`MeasureTheory.IsSigmaFiniteDimMetric`) if $G$ is a countable union of subsets on which $d$ is
finite-dimensional.

## Main declarations

- `MeasureTheory.IsBesicovitchFamily` (`_def`, `_iff`, `.lt_dist`, `.injective_centers`,
  `.comp_injective`, `isBesicovitchFamily_singleton`, `Isometry.isBesicovitchFamily`).
- `MeasureTheory.IsFiniteDimMetricOn` (`_def`, `_iff`, `.mono`, `_empty`, `_subsingleton`,
  `.finite_and_card_le`, `isFiniteDimMetricOn_iff_fintype`), `MeasureTheory.IsSigmaFiniteDimMetric`
  (`_def`, `_iff`, `IsFiniteDimMetricOn.isSigmaFiniteDimMetric`).
- `MeasureTheory.ae_tendsto_closedBall_average_of_isSigmaFiniteDimMetric`,
  `MeasureTheory.isSigmaFiniteDimMetric_of_ae_tendsto_closedBall_indicator`,
  `MeasureTheory.isSigmaFiniteDimMetric_of_ae_tendsto_closedBall_average`,
  `MeasureTheory.isSigmaFiniteDimMetric_iff_ae_tendsto_closedBall_average`.
- `MeasureTheory.IsBesicovitchFamily.card_le_of_isEmpty_satelliteConfig`,
  `MeasureTheory.isFiniteDimMetric_univ_global_of_hasBesicovitchCovering`,
  `MeasureTheory.isFiniteDimMetric_univ_of_hasBesicovitchCovering`,
  `MeasureTheory.isSigmaFiniteDimMetric_of_hasBesicovitchCovering`,
  `MeasureTheory.isFiniteDimMetricOn_univ_real`, `MeasureTheory.isSigmaFiniteDimMetric_real`,
  `MeasureTheory.isFiniteDimMetricOn_univ_euclidean_fin_two`,
  `MeasureTheory.isSigmaFiniteDimMetric_euclidean_fin_two`, `MeasureTheory.StarMetricPoint`,
  `MeasureTheory.isFiniteDimMetricOn_univ_starMetricPoint`,
  `MeasureTheory.isSigmaFiniteDimMetric_starMetricPoint`,
  `MeasureTheory.exists_besicovitchFamily_starMetricPoint`,
  `MeasureTheory.not_exists_global_besicovitch_bound_starMetricPoint`,
  `MeasureTheory.not_hasBesicovitchCovering_starMetricPoint`.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Besicovitch Ball Families -/

section BesicovitchFamily

variable {G H ι κ : Type*} [PseudoMetricSpace G] [PseudoMetricSpace H]
/-- A family of closed balls $\{\overline{B}(c_i, r_i)\}_{i \in \iota}$ in a pseudometric space is
a *Besicovitch family* if every radius is positive, no center lies in any other closed ball of the
family, and the intersection $\bigcap_{i \in \iota} \overline{B}(c_i, r_i)$ is nonempty. -/
def IsBesicovitchFamily (c : ι → G) (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ (∀ i j, i ≠ j → c i ∉ Metric.closedBall (c j) (r j)) ∧
    (⋂ i, Metric.closedBall (c i) (r i)).Nonempty

/-- Definitional unfolding of `MeasureTheory.IsBesicovitchFamily`. -/
lemma isBesicovitchFamily_def (c : ι → G) (r : ι → ℝ) :
    IsBesicovitchFamily c r =
      ((∀ i, 0 < r i) ∧ (∀ i j, i ≠ j → c i ∉ Metric.closedBall (c j) (r j)) ∧
        (⋂ i, Metric.closedBall (c i) (r i)).Nonempty) := rfl

/-- Characterization of `MeasureTheory.IsBesicovitchFamily`. -/
lemma isBesicovitchFamily_iff {c : ι → G} {r : ι → ℝ} :
    IsBesicovitchFamily c r ↔
      (∀ i, 0 < r i) ∧ (∀ i j, i ≠ j → c i ∉ Metric.closedBall (c j) (r j)) ∧
        (⋂ i, Metric.closedBall (c i) (r i)).Nonempty := Iff.rfl

lemma IsBesicovitchFamily.radius_pos {c : ι → G} {r : ι → ℝ} (h : IsBesicovitchFamily c r) (i : ι) :
    0 < r i := h.1 i

lemma IsBesicovitchFamily.center_notMem {c : ι → G} {r : ι → ℝ} (h : IsBesicovitchFamily c r)
    {i j : ι} (hij : i ≠ j) : c i ∉ Metric.closedBall (c j) (r j) := h.2.1 i j hij

/-- Distinct centers in a Besicovitch family are separated by strictly more than each radius. -/
lemma IsBesicovitchFamily.lt_dist {c : ι → G} {r : ι → ℝ} (h : IsBesicovitchFamily c r)
    {i j : ι} (hij : i ≠ j) : r j < dist (c i) (c j) := by
  simpa [Metric.mem_closedBall, not_le] using h.center_notMem hij

/-- The centers of a Besicovitch family are pairwise distinct. -/
lemma IsBesicovitchFamily.injective_centers {c : ι → G} {r : ι → ℝ}
    (h : IsBesicovitchFamily c r) : Function.Injective c := by
  intro i j hij; by_contra hne
  have hlt := h.lt_dist hne; rw [hij, dist_self] at hlt
  exact (h.radius_pos j).not_ge hlt.le

lemma IsBesicovitchFamily.iInter_nonempty {c : ι → G} {r : ι → ℝ} (h : IsBesicovitchFamily c r) :
    (⋂ i, Metric.closedBall (c i) (r i)).Nonempty := h.2.2

/-- Pulling back a Besicovitch family along an injective reindexing yields a Besicovitch family. -/
lemma IsBesicovitchFamily.comp_injective {c : ι → G} {r : ι → ℝ} (h : IsBesicovitchFamily c r)
    {f : κ → ι} (hf : Function.Injective f) : IsBesicovitchFamily (c ∘ f) (r ∘ f) := by
  refine ⟨fun k ↦ h.radius_pos (f k), fun k₁ k₂ hk ↦ h.center_notMem (hf.ne hk), ?_⟩
  obtain ⟨z, hz⟩ := h.iInter_nonempty
  exact ⟨z, mem_iInter.mpr fun k ↦ mem_iInter.mp hz (f k)⟩

/-- Any single positive-radius closed ball forms a Besicovitch family indexed by `Fin 1`. -/
lemma isBesicovitchFamily_singleton (x : G) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsBesicovitchFamily (fun _ : Fin 1 ↦ x) (fun _ ↦ r₀) :=
  ⟨fun _ ↦ hr₀, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    ⟨x, mem_iInter.mpr fun _ ↦ Metric.mem_closedBall_self hr₀.le⟩⟩

/-- An isometry maps Besicovitch families to Besicovitch families with identical radii. -/
lemma Isometry.isBesicovitchFamily {f : G → H} (hf : Isometry f) {c : ι → G} {r : ι → ℝ}
    (h : IsBesicovitchFamily c r) : IsBesicovitchFamily (f ∘ c) r := by
  refine ⟨h.1, fun i j hij hmem ↦ h.center_notMem hij ?_, ?_⟩
  · simpa [Metric.mem_closedBall, hf.dist_eq] using hmem
  · obtain ⟨z, hz⟩ := h.iInter_nonempty
    exact ⟨f z, mem_iInter.mpr fun i ↦ by
      simpa [Metric.mem_closedBall, hf.dist_eq] using mem_iInter.mp hz i⟩

end BesicovitchFamily

/-! ### Finite-Dimensional and $\sigma$-Finite-Dimensional Metrics -/

section FiniteDimMetric

variable {G : Type*} [PseudoMetricSpace G]
/-- A pseudometric on `G` is *finite-dimensional on `D`* if there exist `K ≥ 1` and `r ∈ (0, ∞]`
such that every Besicovitch family of closed balls centered in `D` with radii strictly less than `r`
has cardinality at most `K`. -/
def IsFiniteDimMetricOn (D : Set G) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∃ r : ℝ≥0∞, 0 < r ∧
    ∀ (n : ℕ) (c : Fin n → G) (rad : Fin n → ℝ),
      (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r) → IsBesicovitchFamily c rad → n ≤ K

/-- Definitional unfolding of `MeasureTheory.IsFiniteDimMetricOn`. -/
lemma isFiniteDimMetricOn_def (D : Set G) :
    IsFiniteDimMetricOn D =
      (∃ K : ℕ, 1 ≤ K ∧ ∃ r : ℝ≥0∞, 0 < r ∧
        ∀ (n : ℕ) (c : Fin n → G) (rad : Fin n → ℝ),
          (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r) → IsBesicovitchFamily c rad → n ≤ K) := rfl

/-- Characterization of `MeasureTheory.IsFiniteDimMetricOn`. -/
lemma isFiniteDimMetricOn_iff {D : Set G} :
    IsFiniteDimMetricOn D ↔
      ∃ K : ℕ, 1 ≤ K ∧ ∃ r : ℝ≥0∞, 0 < r ∧
        ∀ (n : ℕ) (c : Fin n → G) (rad : Fin n → ℝ),
          (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r) → IsBesicovitchFamily c rad → n ≤ K :=
  Iff.rfl

/-- Finite-dimensionality of a metric is downward closed under subset inclusion. -/
lemma IsFiniteDimMetricOn.mono {D₁ D₂ : Set G} (h : IsFiniteDimMetricOn D₂) (hsub : D₁ ⊆ D₂) :
    IsFiniteDimMetricOn D₁ := by
  obtain ⟨K, hK, r, hr, hbound⟩ := h
  exact ⟨K, hK, r, hr, fun n c rad hc hbes ↦
    hbound n c rad (fun i ↦ ⟨hsub (hc i).1, (hc i).2⟩) hbes⟩

/-- Every pseudometric is finite-dimensional on any subsingleton set. -/
lemma isFiniteDimMetricOn_subsingleton {D : Set G} (hD : D.Subsingleton) :
    IsFiniteDimMetricOn D := by
  refine ⟨1, le_rfl, ⊤, ENNReal.zero_lt_top, fun n c rad hc hbes ↦ ?_⟩
  by_contra hlt
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact h01 (hbes.injective_centers (hD (hc ⟨0, by omega⟩).1 (hc ⟨1, by omega⟩).1))

/-- Any Besicovitch family centered in `D` with radii below `r` under the bound `(K, r)` has a
finite index type of cardinality at most `K`. -/
theorem IsFiniteDimMetricOn.finite_and_card_le {D : Set G} {K : ℕ} {r : ℝ≥0∞}
    (hbound : ∀ (n : ℕ) (c : Fin n → G) (rad : Fin n → ℝ),
      (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r) → IsBesicovitchFamily c rad → n ≤ K)
    {ι : Type*} {c : ι → G} {rad : ι → ℝ}
    (hc : ∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r) (hbes : IsBesicovitchFamily c rad) :
    Finite ι ∧ Nat.card ι ≤ K := by
  have hfin : Finite ι := by
    by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    let e : Fin (K + 1) → ι := fun i ↦ Infinite.natEmbedding ι i.val
    have hle := hbound (K + 1) (c ∘ e) (rad ∘ e) (fun i ↦ hc (e i))
      (hbes.comp_injective ((Infinite.natEmbedding ι).injective.comp Fin.val_injective))
    omega
  refine ⟨hfin, ?_⟩
  have e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  exact hbound (Nat.card ι) (c ∘ e) (rad ∘ e) (fun i ↦ hc (e i)) (hbes.comp_injective e.injective)

end FiniteDimMetric

section ExplicitMetricType

/-- Every pseudometric is finite-dimensional on the empty set. -/
lemma isFiniteDimMetricOn_empty (G : Type*) [PseudoMetricSpace G] :
    IsFiniteDimMetricOn (∅ : Set G) := by
  refine ⟨1, le_rfl, 1, zero_lt_one, fun n c rad hc _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le 1
  · exact ((hc ⟨0, hn⟩).1).elim

/-- Equivalence of `MeasureTheory.IsFiniteDimMetricOn` with the cardinality bound over arbitrary
finite index types `ι : Type v`. -/
theorem isFiniteDimMetricOn_iff_fintype.{u, v} {G : Type u} [PseudoMetricSpace G] {D : Set G} :
    IsFiniteDimMetricOn D ↔
      ∃ K : ℕ, 1 ≤ K ∧ ∃ r : ℝ≥0∞, 0 < r ∧
        ∀ (ι : Type v) [Fintype ι] (c : ι → G) (rad : ι → ℝ),
          (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r) →
          IsBesicovitchFamily c rad → Fintype.card ι ≤ K := by
  constructor
  · rintro ⟨K, hK, r, hr, hbound⟩
    refine ⟨K, hK, r, hr, fun ι _ c rad hc hbes ↦ ?_⟩
    simpa [Nat.card_eq_fintype_card] using (IsFiniteDimMetricOn.finite_and_card_le hbound hc hbes).2
  · rintro ⟨K, hK, r, hr, hbound⟩
    refine ⟨K, hK, r, hr, fun n c rad hc hbes ↦ ?_⟩
    simpa using hbound (ULift.{v} (Fin n)) (c ∘ ULift.down) (rad ∘ ULift.down)
      (fun i ↦ hc i.down) (hbes.comp_injective ULift.down_injective)

/-- A pseudometric space `(G, d)` has a *$\sigma$-finite-dimensional metric* if `G` can be written
as a countable union of subsets on each of which `d` is finite-dimensional. -/
def IsSigmaFiniteDimMetric (G : Type*) [PseudoMetricSpace G] : Prop :=
  ∃ D : ℕ → Set G, (⋃ m, D m) = Set.univ ∧ ∀ m, IsFiniteDimMetricOn (D m)

/-- Definitional unfolding of `MeasureTheory.IsSigmaFiniteDimMetric`. -/
lemma isSigmaFiniteDimMetric_def (G : Type*) [PseudoMetricSpace G] :
    IsSigmaFiniteDimMetric G =
      (∃ D : ℕ → Set G, (⋃ m, D m) = Set.univ ∧ ∀ m, IsFiniteDimMetricOn (D m)) := rfl

/-- Characterization of `MeasureTheory.IsSigmaFiniteDimMetric`. -/
lemma isSigmaFiniteDimMetric_iff (G : Type*) [PseudoMetricSpace G] :
    IsSigmaFiniteDimMetric G ↔
      ∃ D : ℕ → Set G, (⋃ m, D m) = Set.univ ∧ ∀ m, IsFiniteDimMetricOn (D m) := Iff.rfl

/-- If `d` is finite-dimensional on all of `G`, then `d` is $\sigma$-finite-dimensional. -/
theorem IsFiniteDimMetricOn.isSigmaFiniteDimMetric {G : Type*} [PseudoMetricSpace G]
    (h : IsFiniteDimMetricOn (Set.univ : Set G)) : IsSigmaFiniteDimMetric G :=
  ⟨fun _ ↦ Set.univ, iUnion_const _, fun _ ↦ h⟩

end ExplicitMetricType

/-! ### Forward Direction: Lebesgue Differentiation from $\sigma$-Finite-Dimensionality -/

section ForwardDifferentiation

/-- Zorn extraction of a countable maximal `s`-separated subset of `S` in a second-countable
pseudometric space. -/
private lemma exists_countable_maximal_separated {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] (S : Set G) {s : ℝ} (hs : 0 < s) :
    ∃ A : Set G, A.Countable ∧ A ⊆ S ∧ S ⊆ ⋃ x ∈ A, Metric.closedBall x s ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → s < dist x y := by
  let ℱ : Set (Set G) := {A | A ⊆ S ∧ A.Pairwise fun x y ↦ s < dist x y}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ A ∈ c, A ⊆ ub := fun c hc hch ↦ by
    refine ⟨⋃₀ c, ⟨sUnion_subset fun A hA ↦ (hc hA).1, ?_⟩, fun A hA ↦ subset_sUnion_of_mem hA⟩
    rintro x ⟨A₁, hA₁, hx⟩ y ⟨A₂, hA₂, hy⟩ hxy
    rcases hch.total hA₁ hA₂ with hsub | hsub
    · exact (hc hA₂).2 (hsub hx) hy hxy
    · exact (hc hA₁).2 hx (hsub hy) hxy
  obtain ⟨A, hA_mem, hA_max⟩ := zorn_subset ℱ hchain
  have hA_disj : A.PairwiseDisjoint fun x ↦ Metric.ball x (s / 2) := fun x hx y hy hxy ↦
    Metric.ball_disjoint_ball (by linarith [hA_mem.2 hx hy hxy])
  have hA_count : A.Countable := hA_disj.countable_of_nonempty_interior fun x _ ↦
    (Metric.nonempty_ball.mpr (half_pos hs)).mono (Metric.isOpen_ball.subset_interior_iff.mpr
      Subset.rfl)
  refine ⟨A, hA_count, hA_mem.1, fun y hy ↦ ?_, fun x hx y hy hxy ↦ hA_mem.2 hx hy hxy⟩
  by_contra hnot
  have hfar : ∀ x ∈ A, s < dist y x := fun x hx ↦ by
    simpa [Metric.mem_closedBall, not_le] using fun hmem ↦ hnot (mem_biUnion hx hmem)
  have hAy : A ∪ {y} ∈ ℱ := ⟨union_subset hA_mem.1 (singleton_subset_iff.mpr hy), by
    rintro a (ha | rfl) b (hb | rfl) hab
    · exact hA_mem.2 ha hb hab
    · rw [dist_comm]; exact hfar a ha
    · exact hfar b hb
    · exact (hab rfl).elim⟩
  have hyA : y ∈ A := hA_max hAy subset_union_left (Or.inr rfl)
  exact lt_irrefl s ((hfar y hyA).trans_le (by simpa [dist_self] using hs.le))

/-- Finite-level greedy extraction of a countable Besicovitch-separated covering when all radii lie
in a strictly decreasing list `L` of positive real numbers. -/
private lemma exists_countable_besicovitch_cover_of_list {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] (L : List ℝ) (hL_anti : L.Pairwise (· > ·))
    (hL_pos : ∀ r ∈ L, 0 < r) (S : Set G) (ρ : G → ℝ) (hρ : ∀ x ∈ S, ρ x ∈ L) :
    ∃ A : Set G, A.Countable ∧ A ⊆ S ∧ S ⊆ ⋃ x ∈ A, Metric.closedBall x (ρ x) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x ∉ Metric.closedBall y (ρ y) := by
  induction L generalizing S with
  | nil =>
    exact ⟨∅, countable_empty, empty_subset _, fun x hx ↦ (List.not_mem_nil (hρ x hx)).elim,
      by simp⟩
  | cons r₀ L' ih =>
    rw [List.pairwise_cons] at hL_anti
    have hr₀ : 0 < r₀ := hL_pos r₀ List.mem_cons_self
    obtain ⟨A₀, hA₀_count, hA₀_sub, hA₀_cov, hA₀_sep⟩ :=
      exists_countable_maximal_separated {x ∈ S | ρ x = r₀} hr₀
    let S' : Set G := S \ ⋃ x ∈ A₀, Metric.closedBall x r₀
    have hρ' : ∀ x ∈ S', ρ x ∈ L' := fun x hx ↦ by
      rcases List.mem_cons.mp (hρ x hx.1) with hEq | hmem
      · exact (hx.2 (hA₀_cov ⟨hx.1, hEq⟩)).elim
      · exact hmem
    obtain ⟨A', hA'_count, hA'_sub, hA'_cov, hA'_sep⟩ :=
      ih hL_anti.2 (fun r hr ↦ hL_pos r (List.mem_cons_of_mem r₀ hr)) S' hρ'
    refine ⟨A₀ ∪ A', hA₀_count.union hA'_count,
      union_subset (hA₀_sub.trans fun _ hx ↦ hx.1) (hA'_sub.trans sdiff_subset), ?_, ?_⟩
    · intro y hy
      by_cases hcov : y ∈ ⋃ x ∈ A₀, Metric.closedBall x r₀
      · obtain ⟨x, hxA₀, hyx⟩ := mem_iUnion₂.mp hcov
        exact mem_biUnion (Or.inl hxA₀) (by simpa [(hA₀_sub hxA₀).2] using hyx)
      · obtain ⟨x, hxA', hyx⟩ := mem_iUnion₂.mp (hA'_cov ⟨hy, hcov⟩)
        exact mem_biUnion (Or.inr hxA') hyx
    · rintro x (hx | hx) y (hy | hy) hxy
      · rw [(hA₀_sub hy).2, Metric.mem_closedBall, not_le]; exact hA₀_sep x hx y hy hxy
      · have hyS' : y ∈ S' := hA'_sub hy
        have hgt : r₀ < dist y x := by
          simpa [Metric.mem_closedBall, not_le] using fun hmem ↦ hyS'.2 (mem_biUnion hx hmem)
        rw [Metric.mem_closedBall, not_le, dist_comm]
        exact (hL_anti.1 (ρ y) (hρ' y hyS')).trans hgt
      · rw [(hA₀_sub hy).2]; exact fun hmem ↦ (hA'_sub hx).2 (mem_biUnion hy hmem)
      · exact hA'_sep x hx y hy hxy

/-- Weak-type `(1, 1)` inequality on `D` for balls whose radii lie in a finite set `F`. -/
private lemma mul_measure_le_of_isFiniteDimMetricOn_finset {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ ν : Measure G} {D S : Set G} {K : ℕ} {r₀ : ℝ≥0∞}
    (hbound : ∀ (n : ℕ) (c : Fin n → G) (rad : Fin n → ℝ),
      (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r₀) → IsBesicovitchFamily c rad → n ≤ K)
    (hSD : S ⊆ D) {F : Finset ℝ} (hF : ∀ r ∈ F, 0 < r ∧ ENNReal.ofReal r < r₀)
    {t : ℝ≥0∞} (hS : ∀ x ∈ S, ∃ r ∈ F, t * μ (Metric.closedBall x r) ≤ ν (Metric.closedBall x r)) :
    t * μ S ≤ (K : ℝ≥0∞) * ν Set.univ := by
  classical
  let ρ : G → ℝ := fun x ↦ if hx : x ∈ S then (hS x hx).choose else 1
  have hρ_mem : ∀ x ∈ S, ρ x ∈ F := fun x hx ↦ by
    simpa [ρ, dite_eq_left hx] using (hS x hx).choose_spec.1
  have hρ_le : ∀ x ∈ S, t * μ (Metric.closedBall x (ρ x)) ≤ ν (Metric.closedBall x (ρ x)) :=
    fun x hx ↦ by simpa [ρ, dite_eq_left hx] using (hS x hx).choose_spec.2
  obtain ⟨A, hA_count, hAS, hA_cov, hA_sep⟩ := exists_countable_besicovitch_cover_of_list
    (F.sort (· ≥ ·)) (F.sortedGT_sort).pairwise
    (fun r hr ↦ (hF r ((F.mem_sort (· ≥ ·)).mp hr)).1) S ρ
    (fun x hx ↦ (F.mem_sort (· ≥ ·)).mpr (hρ_mem x hx))
  have : Countable A := hA_count.to_subtype
  let indBall : A → G → ℝ≥0∞ := fun x ↦ (Metric.closedBall x.1 (ρ x.1)).indicator fun _ ↦ 1
  have hmult : ∀ z : G, (∑' x : A, indBall x z) ≤ (K : ℝ≥0∞) := fun z ↦ by
    let Az : Set A := {x : A | z ∈ Metric.closedBall x.1 (ρ x.1)}
    have hbes : IsBesicovitchFamily (fun x : Az ↦ x.1.1) (fun x : Az ↦ ρ x.1.1) :=
      ⟨fun x ↦ (hF _ (hρ_mem x.1.1 (hAS x.1.2))).1,
        fun x₁ x₂ hne ↦ hA_sep x₁.1.1 x₁.1.2 x₂.1.1 x₂.1.2
          (fun hEq ↦ hne (Subtype.ext (Subtype.ext hEq))),
        ⟨z, mem_iInter.mpr fun x ↦ x.2⟩⟩
    obtain ⟨hAz_fin, hAz_card⟩ := IsFiniteDimMetricOn.finite_and_card_le hbound
      (fun x : Az ↦ ⟨hSD (hAS x.1.2), (hF _ (hρ_mem x.1.1 (hAS x.1.2))).2⟩) hbes
    have hAz_set_fin : Az.Finite := Set.finite_coe_iff.mp hAz_fin
    rw [tsum_eq_sum (s := hAz_set_fin.toFinset)]
    · calc
        ∑ x ∈ hAz_set_fin.toFinset, indBall x z
          = ∑ _x ∈ hAz_set_fin.toFinset, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun x hx ↦ by
              have hxAz : z ∈ Metric.closedBall x.1 (ρ x.1) := hAz_set_fin.mem_toFinset.mp hx
              simp [indBall, indicator_of_mem hxAz]
        _ = (hAz_set_fin.toFinset.card : ℝ≥0∞) := by simp
        _ ≤ (K : ℝ≥0∞) := by
            rw [Nat.cast_le]
            have hcard_eq : hAz_set_fin.toFinset.card = Nat.card Az := by
              let _ : Fintype Az := hAz_set_fin.fintype
              rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset hAz_set_fin]
            omega
    · intro x hx
      have hx_not : z ∉ Metric.closedBall x.1 (ρ x.1) := fun hmem ↦
        hx (hAz_set_fin.mem_toFinset.mpr hmem)
      simp [indBall, indicator_of_notMem hx_not]
  have hS_sub : S ⊆ ⋃ x : A, Metric.closedBall x.1 (ρ x.1) := fun y hy ↦ by
    obtain ⟨x, hxA, hyx⟩ := mem_iUnion₂.mp (hA_cov hy); exact mem_iUnion.mpr ⟨⟨x, hxA⟩, hyx⟩
  calc
    t * μ S ≤ t * μ (⋃ x : A, Metric.closedBall x.1 (ρ x.1)) := by gcongr
    _ ≤ t * ∑' x : A, μ (Metric.closedBall x.1 (ρ x.1)) := by gcongr; exact measure_iUnion_le _
    _ = ∑' x : A, t * μ (Metric.closedBall x.1 (ρ x.1)) := by rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' x : A, ν (Metric.closedBall x.1 (ρ x.1)) := tsum_le_tsum fun x ↦ hρ_le x.1 (hAS x.2)
    _ = ∑' x : A, ∫⁻ z, indBall x z ∂ν :=
        tsum_congr fun x ↦ by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
    _ = ∫⁻ z, (∑' x : A, indBall x z) ∂ν :=
        (lintegral_tsum fun x ↦
          (measurable_const.indicator measurableSet_closedBall).aemeasurable).symm
    _ ≤ ∫⁻ _z, (K : ℝ≥0∞) ∂ν := lintegral_mono hmult
    _ = (K : ℝ≥0∞) * ν Set.univ := by simp

/-- Weak-type `(1, 1)` inequality over all positive rational radii below `r₀` on `D`. -/
private lemma mul_measure_le_of_isFiniteDimMetricOn_rat {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ ν : Measure G} {D : Set G} {K : ℕ} {r₀ : ℝ≥0∞}
    (hbound : ∀ (n : ℕ) (c : Fin n → G) (rad : Fin n → ℝ),
      (∀ i, c i ∈ D ∧ ENNReal.ofReal (rad i) < r₀) → IsBesicovitchFamily c rad → n ≤ K)
    {t : ℝ≥0∞} :
    t * μ {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
        t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))} ≤
      (K : ℝ≥0∞) * ν Set.univ := by
  classical
  let Q : Set ℚ := {q : ℚ | 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀}
  by_cases hQ : Q.Nonempty
  · obtain ⟨e, he⟩ := (Set.to_countable Q).exists_surjective hQ
    let F : ℕ → Finset ℝ := fun N ↦ (Finset.range (N + 1)).image fun k ↦ ((e k : ℚ) : ℝ)
    let S : ℕ → Set G := fun N ↦
      {x ∈ D | ∃ r ∈ F N, t * μ (Metric.closedBall x r) ≤ ν (Metric.closedBall x r)}
    have hS_mono : Monotone S := fun M N hMN x hx ↦ ⟨hx.1, by
      obtain ⟨r, hrF, hle⟩ := hx.2
      exact ⟨r, Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hMN 1)) hrF,
        hle⟩⟩
    have hS_union :
        {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
          t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))} ⊆ ⋃ N, S N := by
      rintro x ⟨hxD, q, hq0, hqr, hle⟩
      obtain ⟨N, hN⟩ := he ⟨q, hq0, hqr⟩
      exact mem_iUnion.mpr ⟨N, hxD, (q : ℝ),
        Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N), by simp [hN]⟩, hle⟩
    have hstep : ∀ N, t * μ (S N) ≤ (K : ℝ≥0∞) * ν Set.univ := fun N ↦
      mul_measure_le_of_isFiniteDimMetricOn_finset hbound (S := S N) (F := F N)
        (fun _ hx ↦ hx.1)
        (fun r hr ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr; exact (e k).2)
        (fun _ hx ↦ hx.2)
    calc
      t * μ {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
          t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))}
        ≤ t * μ (⋃ N, S N) := by gcongr
      _ = t * (⨆ N, μ (S N)) := by rw [hS_mono.measure_iUnion]
      _ = ⨆ N, t * μ (S N) := by rw [ENNReal.mul_iSup]
      _ ≤ (K : ℝ≥0∞) * ν Set.univ := iSup_le hstep
  · have hempty :
        {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
          t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
      exact fun _ q hq0 hqr _ ↦ hQ ⟨q, hq0, hqr⟩
    rw [hempty, measure_empty, mul_zero]; exact bot_le

/-- Right-continuity reduction from real radii to rational radii below `r₀` for finite Borel
measures. -/
private lemma exists_rat_radius_of_lt_measure {G : Type*} [PseudoMetricSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ ν : Measure G} [IsFiniteMeasure μ]
    {r₀ t : ℝ≥0∞} (ht_ne : t ≠ ∞) {x : G} {r : ℝ} (hr0 : 0 < r) (hrr₀ : ENNReal.ofReal r < r₀)
    (hlt : t * μ (Metric.closedBall x r) < ν (Metric.closedBall x r)) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
      t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ)) := by
  have hgap : ∃ b : ℝ, r < b ∧ ENNReal.ofReal b < r₀ := by
    rcases eq_top_or_lt_top r₀ with rfl | hr₀_lt
    · exact ⟨r + 1, lt_add_one r, ENNReal.ofReal_lt_top⟩
    · have hr_lt : r < r₀.toReal := by
        have := ENNReal.toReal_strict_mono hr₀_lt.ne hrr₀
        rwa [ENNReal.toReal_ofReal hr0.le] at this
      refine ⟨(r + r₀.toReal) / 2, by linarith, ?_⟩
      calc
        ENNReal.ofReal ((r + r₀.toReal) / 2) < ENNReal.ofReal r₀.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        _ = r₀ := ENNReal.ofReal_toReal hr₀_lt.ne
  obtain ⟨b, hrb, hbr₀⟩ := hgap
  have hex : ∀ n : ℕ, ∃ q : ℚ, r < (q : ℝ) ∧ (q : ℝ) < r + (b - r) / ((n : ℝ) + 1) :=
    fun n ↦ by
      have hpos : 0 < (b - r) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hrb) (by positivity)
      exact exists_rat_btwn (by linarith)
  choose q hq_gt hq_lt using hex
  let qm : ℕ → ℚ := fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one q
  have hqm_gt : ∀ n, r < (qm n : ℝ) := fun n ↦ by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one q (s := Finset.range (n + 1))
    dsimp only [qm]; rw [hk]; exact hq_gt k
  have hqm_le_q : ∀ n, (qm n : ℝ) ≤ (q n : ℝ) := fun n ↦
    Rat.cast_le.mpr (Finset.inf'_le q (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hqm_anti : Antitone fun n ↦ (qm n : ℝ) := fun m n hmn ↦
    Rat.cast_le.mpr (Finset.inf'_mono q (Finset.range_mono (Nat.add_le_add_right hmn 1))
      Finset.nonempty_range_add_one)
  have hqm_tendsto : Tendsto (fun n ↦ (qm n : ℝ)) atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (hqm_gt n).le) (fun n ↦ (hqm_le_q n).trans (hq_lt n).le)
    have hdiv : Tendsto (fun n : ℕ ↦ (b - r) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (b - r)).comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.add hdiv
  have hinter : (⋂ n : ℕ, Metric.closedBall x (qm n : ℝ)) = Metric.closedBall x r := by
    ext y; simp only [mem_iInter, Metric.mem_closedBall]
    exact ⟨fun hy ↦ ge_of_tendsto hqm_tendsto (Eventually.of_forall hy),
      fun hy n ↦ hy.trans (hqm_gt n).le⟩
  have hmeas_tendsto :
      Tendsto (fun n ↦ μ (Metric.closedBall x (qm n : ℝ))) atTop
        (𝓝 (μ (Metric.closedBall x r))) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun m n hmn ↦ Metric.closedBall_subset_closedBall (hqm_anti hmn)) ⟨0, measure_ne_top μ _⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (ENNReal.Tendsto.const_mul hmeas_tendsto (Or.inr ht_ne))).2
    _ hlt).exists
  refine ⟨qm n, hr0.trans (hqm_gt n), ?_,
    hn.le.trans (measure_mono (Metric.closedBall_subset_closedBall (hqm_gt n).le))⟩
  have h1 : (b - r) / ((n : ℝ) + 1) ≤ b - r := div_le_self (sub_nonneg.mpr hrb.le) (by linarith)
  exact (ENNReal.ofReal_le_ofReal (by linarith [hqm_le_q n, hq_lt n])).trans_lt hbr₀

/-- Pointwise convergence of closed-ball averages of a bounded continuous function at every point
of the topological support of a finite Borel measure. -/
private lemma tendsto_closedBall_average_of_continuous_mem_support {G : Type*} [PseudoMetricSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
    (φ : BoundedContinuousFunction G ℝ) {x : G} (hx : x ∈ μ.support) :
    Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, φ y ∂μ) (𝓝[>] 0) (𝓝 (φ x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp φ.continuous.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr_pos, hr_lt⟩
  have hμ_pos : 0 < μ (Metric.closedBall x r) :=
    ((Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr_pos)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hμ_top : μ (Metric.closedBall x r) ≠ ∞ := measure_ne_top μ _
  have hφ_int : IntegrableOn (fun y ↦ φ y) (Metric.closedBall x r) μ :=
    (BoundedContinuousFunction.integrable μ φ).integrableOn
  have hdiff : (⨍ y in Metric.closedBall x r, φ y ∂μ) - φ x =
      ⨍ y in Metric.closedBall x r, (φ y - φ x) ∂μ := by
    have hsub := setAverage_sub hφ_int (integrableOn_const (C := φ x) hμ_top)
    rw [setAverage_const hμ_pos.ne' hμ_top] at hsub; exact hsub.symm
  rw [dist_eq_norm, hdiff]
  have hbound : ∀ y ∈ Metric.closedBall x r, ‖φ y - φ x‖ ≤ ε / 2 := fun y hy ↦ by
    have hlt := hδ ((Metric.mem_closedBall.mp hy).trans_lt hr_lt)
    rw [Real.dist_eq] at hlt; exact hlt.le
  have hle1 : ‖⨍ y in Metric.closedBall x r, (φ y - φ x) ∂μ‖ ≤
      ⨍ y in Metric.closedBall x r, ‖φ y - φ x‖ ∂μ := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    gcongr; exact norm_integral_le_integral_norm _
  have hm_pos : 0 < μ.real (Metric.closedBall x r) := ENNReal.toReal_pos hμ_pos.ne' hμ_top
  have hle2 : (⨍ y in Metric.closedBall x r, ‖φ y - φ x‖ ∂μ) ≤ ε / 2 := by
    rw [setAverage_eq, smul_eq_mul]
    have hint_le := integral_mono_ae (hφ_int.sub (integrableOn_const hμ_top)).norm
      (integrableOn_const (C := ε / 2) hμ_top)
      (ae_restrict_of_forall_mem measurableSet_closedBall hbound)
    calc
      (μ.real (Metric.closedBall x r))⁻¹ * ∫ y in Metric.closedBall x r, ‖φ y - φ x‖ ∂μ
        ≤ (μ.real (Metric.closedBall x r))⁻¹ * ∫ _ in Metric.closedBall x r, (ε / 2) ∂μ :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hm_pos.le)
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  exact (hle1.trans hle2).trans_lt (half_lt_self hε)

/-- Finite-measure Lebesgue differentiation on a set `D` where `d` is finite-dimensional. -/
private lemma measure_bad_set_eq_zero_of_isFiniteDimMetricOn {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsFiniteMeasure μ] {D : Set G} (hD : IsFiniteDimMetricOn D) {f : G → ℝ}
    (hf : Integrable f μ) {η : ℝ} (hη : 0 < η) :
    μ {x ∈ D ∩ μ.support |
        ∃ᶠ r in 𝓝[>] (0 : ℝ), η < |(⨍ y in Metric.closedBall x r, f y ∂μ) - f x|} = 0 := by
  obtain ⟨K, _, r₀, hr₀, hbound⟩ := hD
  have : μ.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite μ
  let B : Set G := {x ∈ D ∩ μ.support |
    ∃ᶠ r in 𝓝[>] (0 : ℝ), η < |(⨍ y in Metric.closedBall x r, f y ∂μ) - f x|}
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (by simp)
  rw [zero_add]
  let t : ℝ≥0∞ := ENNReal.ofReal (η / 3)
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mpr (by positivity)
  have ht_ne_top : t ≠ ∞ := ENNReal.ofReal_ne_top
  let ε : ℝ≥0∞ := (t * δ) / ((K + 1 : ℕ) : ℝ≥0∞)
  have hε_pos : 0 < ε := ENNReal.div_pos (ENNReal.mul_pos ht_pos.ne' hδ.ne').ne' (by simp)
  obtain ⟨φ, hφ_dist, _⟩ :=
    (memLp_one_iff_integrable.mpr hf).exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      hε_pos.ne'
  have hg_int : Integrable (fun y ↦ f y - φ y) μ :=
    hf.sub (BoundedContinuousFunction.integrable μ φ)
  let ν : Measure G := μ.withDensity (fun y ↦ ‖f y - φ y‖ₑ)
  have hν_univ : ν Set.univ ≤ ε := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ y, ‖f y - φ y‖ₑ ∂μ = eLpNorm (fun y ↦ f y - φ y) 1 μ :=
        (eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable).symm
      _ ≤ ε := hφ_dist
  have hB_sub : B ⊆ {x | t ≤ ‖f x - φ x‖ₑ} ∪
      {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
        t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))} := by
    rintro x ⟨⟨hxD, hxsupp⟩, hfreq⟩
    by_cases hfx : t ≤ ‖f x - φ x‖ₑ
    · exact Or.inl hfx
    · right; refine ⟨hxD, ?_⟩
      have hfx_lt : |f x - φ x| < η / 3 := by
        have hlt : ‖f x - φ x‖ₑ < ENNReal.ofReal (η / 3) := not_le.mp hfx
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
      have hφ_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
          |(⨍ y in Metric.closedBall x r, φ y ∂μ) - φ x| < η / 3 :=
        (Metric.tendsto_nhds.mp (tendsto_closedBall_average_of_continuous_mem_support φ hxsupp)
          (η / 3) (by positivity)).mono fun r hr ↦ by simpa [Real.dist_eq] using hr
      have hr₀_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ENNReal.ofReal r < r₀ := by
        rcases eq_top_or_lt_top r₀ with rfl | hr₀_lt
        · filter_upwards [self_mem_nhdsWithin] with r hr; exact ⟨hr, ENNReal.ofReal_lt_top⟩
        · have hr₀_pos : 0 < r₀.toReal := ENNReal.toReal_pos hr₀.ne' hr₀_lt.ne
          filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr1, hr2⟩
          exact ⟨hr1, by
            rw [← ENNReal.ofReal_toReal hr₀_lt.ne]
            exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr2⟩
      obtain ⟨r, hfr, ⟨hr_pos, hrr₀⟩, hφr⟩ := (hfreq.and_eventually (hr₀_ev.and hφ_ev)).exists
      have hμ_pos : 0 < μ (Metric.closedBall x r) :=
        ((Measure.mem_support_iff_forall x).mp hxsupp _ (Metric.ball_mem_nhds x hr_pos)).trans_le
          (measure_mono Metric.ball_subset_closedBall)
      have hμ_top : μ (Metric.closedBall x r) ≠ ∞ := measure_ne_top μ _
      have havg_diff : (⨍ y in Metric.closedBall x r, f y ∂μ) -
          (⨍ y in Metric.closedBall x r, φ y ∂μ) = ⨍ y in Metric.closedBall x r, (f y - φ y) ∂μ :=
        (setAverage_sub hf.integrableOn
          (BoundedContinuousFunction.integrable μ φ).integrableOn).symm
      have hgt_avg : η / 3 < |⨍ y in Metric.closedBall x r, (f y - φ y) ∂μ| := by
        have h1 := abs_sub_le ((⨍ y in Metric.closedBall x r, f y ∂μ) - f x)
          ((⨍ y in Metric.closedBall x r, φ y ∂μ) - φ x) 0
        have h2 : ((⨍ y in Metric.closedBall x r, f y ∂μ) - f x) -
            ((⨍ y in Metric.closedBall x r, φ y ∂μ) - φ x) =
            (⨍ y in Metric.closedBall x r, (f y - φ y) ∂μ) - (f x - φ x) := by
          rw [← havg_diff]; ring
        have h3 := abs_sub_le (⨍ y in Metric.closedBall x r, (f y - φ y) ∂μ) (f x - φ x) 0
        simp only [sub_zero] at h1 h3; rw [h2] at h1
        linarith [abs_sub (⨍ y in Metric.closedBall x r, (f y - φ y) ∂μ) (f x - φ x)]
      have havg_le_int : |⨍ y in Metric.closedBall x r, (f y - φ y) ∂μ| ≤
          (μ.real (Metric.closedBall x r))⁻¹ * ∫ y in Metric.closedBall x r, |f y - φ y| ∂μ := by
        rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
        gcongr
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun y ↦ f y - φ y) (μ := μ.restrict (Metric.closedBall x r))
      have hm_pos : 0 < μ.real (Metric.closedBall x r) := ENNReal.toReal_pos hμ_pos.ne' hμ_top
      have hreal_lt : (η / 3) * μ.real (Metric.closedBall x r) <
          ∫ y in Metric.closedBall x r, |f y - φ y| ∂μ := by
        have := hgt_avg.trans_le havg_le_int; rwa [lt_inv_mul_iff₀ hm_pos, mul_comm] at this
      have hν_eq : ν (Metric.closedBall x r) =
          ENNReal.ofReal (∫ y in Metric.closedBall x r, |f y - φ y| ∂μ) := by
        rw [withDensity_apply _ measurableSet_closedBall,
          ofReal_integral_eq_lintegral_ofReal hg_int.abs.integrableOn
            (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact setLIntegral_congr_fun measurableSet_closedBall fun y _ ↦ Real.eNorm_eq_ofReal_abs _
      have hlt_enn : t * μ (Metric.closedBall x r) < ν (Metric.closedBall x r) := by
        rw [hν_eq, ← ENNReal.ofReal_toReal hμ_top, ← measureReal_def,
          ← ENNReal.ofReal_mul (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hreal_lt)).mpr hreal_lt
      exact exists_rat_radius_of_lt_measure ht_ne_top hr_pos hrr₀ hlt_enn
  have h1 : t * μ {x | t ≤ ‖f x - φ x‖ₑ} ≤ ν Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact mul_meas_ge_le_lintegral₀ hg_int.aestronglyMeasurable.eNorm t
  have h2 := mul_measure_le_of_isFiniteDimMetricOn_rat (μ := μ) (ν := ν) (t := t) hbound
  have hmul : t * μ B ≤ ((K + 1 : ℕ) : ℝ≥0∞) * ε := calc
    t * μ B ≤ t * (μ {x | t ≤ ‖f x - φ x‖ₑ} +
        μ {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
          t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))}) := by
        gcongr; exact (measure_mono hB_sub).trans (measure_union_le _ _)
    _ = t * μ {x | t ≤ ‖f x - φ x‖ₑ} +
        t * μ {x ∈ D | ∃ q : ℚ, 0 < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < r₀ ∧
          t * μ (Metric.closedBall x (q : ℝ)) ≤ ν (Metric.closedBall x (q : ℝ))} := mul_add _ _ _
    _ ≤ ν Set.univ + (K : ℝ≥0∞) * ν Set.univ := add_le_add h1 h2
    _ = ((K + 1 : ℕ) : ℝ≥0∞) * ν Set.univ := by push_cast; ring
    _ ≤ ((K + 1 : ℕ) : ℝ≥0∞) * ε := by gcongr
  have hmul_le : t * μ B ≤ t * δ := hmul.trans (by
    simp only [ε]; rw [ENNReal.mul_div_cancel (by simp) (by simp)])
  exact (ENNReal.mul_le_mul_iff_right ht_pos.ne' ht_ne_top).mp hmul_le

/-- Finite-measure Lebesgue differentiation for closed-ball averages on a second-countable Borel
pseudometric space with a $\sigma$-finite-dimensional metric. -/
private lemma ae_tendsto_closedBall_average_of_isFiniteMeasure {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hG : IsSigmaFiniteDimMetric G) (μ : Measure G) [IsFiniteMeasure μ]
    {f : G → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨D, hD_univ, hD_fin⟩ := hG
  have hbad : ∀ (m k : ℕ),
      ∀ᵐ x ∂μ, x ∉ {x ∈ D m ∩ μ.support |
        ∃ᶠ r in 𝓝[>] (0 : ℝ),
          1 / ((k : ℝ) + 1) < |(⨍ y in Metric.closedBall x r, f y ∂μ) - f x|} := fun m k ↦ by
    rw [ae_iff]
    have h0 := measure_bad_set_eq_zero_of_isFiniteDimMetricOn (hD_fin m) hf
      (η := 1 / ((k : ℝ) + 1)) (by positivity)
    convert h0 using 2; ext x; simp [and_assoc]
  filter_upwards [μ.support_mem_ae, ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hbad m)]
    with x hxsupp hall
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (show x ∈ ⋃ m, D m by rw [hD_univ]; trivial)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hnotfreq : ¬ ∃ᶠ r in 𝓝[>] (0 : ℝ),
      1 / ((k : ℝ) + 1) < |(⨍ y in Metric.closedBall x r, f y ∂μ) - f x| :=
    fun hfr ↦ hall m k ⟨⟨hxm, hxsupp⟩, hfr⟩
  filter_upwards [not_frequently.mp hnotfreq] with r hr
  rw [Real.dist_eq]; exact (not_lt.mp hr).trans_lt hk

/-- **Forward Lebesgue differentiation theorem for $\sigma$-finite-dimensional metrics**: on any
second-countable Borel pseudometric space with a $\sigma$-finite-dimensional metric, every locally
finite Borel measure `μ` and every locally integrable function `f : G → ℝ` satisfy
`⨍ y in Metric.closedBall x r, f y ∂μ → f x` as `r → 0⁺` for `μ`-almost every `x`. -/
theorem ae_tendsto_closedBall_average_of_isSigmaFiniteDimMetric {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hG : IsSigmaFiniteDimMetric G) (μ : Measure G) [IsLocallyFiniteMeasure μ]
    {f : G → ℝ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  let A := Measure.finiteSpanningSetsInOpen' μ
  obtain ⟨U, hU_open, hU_univ, hU_int⟩ := hf.exists_nat_integrableOn
  have hpiece : ∀ m n : ℕ,
      ∀ᵐ x ∂μ, x ∈ A.set m ∩ U n →
        Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := fun m n ↦ by
    let W : Set G := A.set m ∩ U n
    have hW_open : IsOpen W := (A.set_mem m).inter (hU_open n)
    have : IsFiniteMeasure (μ.restrict W) :=
      isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_left).trans_lt (A.finite m)).ne
    have hae := ae_tendsto_closedBall_average_of_isFiniteMeasure hG (μ.restrict W)
      ((hU_int n).mono_set inter_subset_right)
    rw [ae_restrict_iff' hW_open.measurableSet] at hae
    filter_upwards [hae] with x hx hxW
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hW_open x hxW
    refine (hx hxW).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨_, hr_lt⟩
    have hsub : Metric.closedBall x r ⊆ W := (Metric.closedBall_subset_ball hr_lt).trans hδ
    rw [setAverage_eq, setAverage_eq, Measure.restrict_restrict_of_subset hsub,
      measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_closedBall,
      inter_eq_left.mpr hsub]
  filter_upwards [ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hpiece m)] with x hx
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (show x ∈ ⋃ m, A.set m by rw [A.spanning]; trivial)
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, U n by rw [hU_univ]; trivial)
  exact hx m n ⟨hxm, hxn⟩

end ForwardDifferentiation

/-! ### Converse Direction (Preiss 1981) and Full Characterization -/

section PreissConverse

/-- Relative $\sigma$-finite-dimensionality on `S ⊆ G`: `S` is covered by countably many subsets on
each of which the ambient metric is finite-dimensional. -/
private def IsSigmaFiniteDimMetricOn {G : Type*} [PseudoMetricSpace G] (S : Set G) : Prop :=
  ∃ D : ℕ → Set G, S ⊆ ⋃ m, D m ∧ ∀ m, IsFiniteDimMetricOn (D m)

/-- Complement `F` of the largest $\sigma$-finite-dimensional open set when
`¬ IsSigmaFiniteDimMetric G`. -/
private lemma exists_closed_nonempty_not_isFiniteDimMetricOn_ball {G : Type*} [PseudoMetricSpace G]
    [SecondCountableTopology G] (hnot : ¬ IsSigmaFiniteDimMetric G) :
    ∃ F : Set G, IsClosed F ∧ F.Nonempty ∧
      ∀ x ∈ F, ∀ δ > 0, ¬ IsFiniteDimMetricOn (F ∩ Metric.ball x δ) := by
  let 𝒰 : Set (Set G) := {V | IsOpen V ∧ IsSigmaFiniteDimMetricOn V}
  let U : Set G := ⋃₀ 𝒰
  have hU_open : IsOpen U := isOpen_sUnion fun _ hV ↦ hV.1
  obtain ⟨𝒯, h𝒯_count, h𝒯_sub, h𝒯_eq⟩ := isOpen_sUnion_countable 𝒰 (fun _ hV ↦ hV.1)
  have hU_sigma : IsSigmaFiniteDimMetricOn U := by
    by_cases h𝒯_ne : 𝒯.Nonempty
    · obtain ⟨e, he⟩ := h𝒯_count.exists_surjective h𝒯_ne
      choose D hD_cov hD_fin using fun k : ℕ ↦ (h𝒯_sub (e k).2).2
      refine ⟨fun p ↦ D (Nat.unpair p).1 (Nat.unpair p).2, fun x hx ↦ ?_,
        fun p ↦ hD_fin (Nat.unpair p).1 (Nat.unpair p).2⟩
      obtain ⟨V, hV𝒯, hxV⟩ := (h𝒯_eq.symm ▸ hx : x ∈ ⋃₀ 𝒯)
      obtain ⟨k, hk⟩ := he ⟨V, hV𝒯⟩
      obtain ⟨m, hxm⟩ := mem_iUnion.mp (hD_cov k (by simpa [hk] using hxV))
      exact mem_iUnion.mpr ⟨Nat.pair k m, by simpa [Nat.unpair_pair] using hxm⟩
    · have hU_empty : U = ∅ := by
        change ⋃₀ 𝒰 = ∅; rw [← h𝒯_eq, Set.not_nonempty_iff_eq_empty.mp h𝒯_ne, sUnion_empty]
      exact ⟨fun _ ↦ ∅, by simp [hU_empty], fun _ ↦ isFiniteDimMetricOn_empty G⟩
  let F : Set G := Uᶜ
  have hF_nonempty : F.Nonempty := by
    by_contra hempty
    have hU_univ : U = Set.univ := compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hempty)
    obtain ⟨D, hD_cov, hD_fin⟩ := hU_sigma
    exact hnot ⟨D, eq_univ_of_univ_subset (hU_univ ▸ hD_cov), hD_fin⟩
  refine ⟨F, hU_open.isClosed_compl, hF_nonempty, fun x hxF δ hδ hfin ↦ ?_⟩
  obtain ⟨D, hD_cov, hD_fin⟩ := hU_sigma
  have hball_sigma : IsSigmaFiniteDimMetricOn (Metric.ball x δ) := by
    let D' : ℕ → Set G := fun m ↦ match m with | 0 => F ∩ Metric.ball x δ | k + 1 => D k
    refine ⟨D', fun y hy ↦ ?_, fun m ↦ match m with | 0 => hfin | k + 1 => hD_fin k⟩
    by_cases hyU : y ∈ U
    · obtain ⟨k, hyk⟩ := mem_iUnion.mp (hD_cov hyU); exact mem_iUnion.mpr ⟨k + 1, hyk⟩
    · exact mem_iUnion.mpr ⟨0, hyU, hy⟩
  have hsub : Metric.ball x δ ⊆ U := subset_sUnion_of_mem ⟨Metric.isOpen_ball, hball_sigma⟩
  exact hxF (hsub (Metric.mem_ball_self hδ))

/-- Extract a Besicovitch family of size `K ≥ 2` in `F ∩ Metric.ball x δ` with radii `< ρ` and
positive gap `σ`. -/
private lemma exists_besicovitch_step {G : Type*} [PseudoMetricSpace G] {F : Set G} {x : G}
    {δ ρ : ℝ} (hnot : ¬ IsFiniteDimMetricOn (F ∩ Metric.ball x δ)) (hρ : 0 < ρ)
    {K : ℕ} (hK : 2 ≤ K) :
    ∃ (c : Fin K → G) (rad : Fin K → ℝ) (z : G) (σ : ℝ),
      (∀ i, c i ∈ F ∧ dist (c i) x < δ) ∧ (∀ i, 0 < rad i ∧ rad i < ρ) ∧
      (∀ i, dist (c i) z ≤ rad i) ∧ 0 < σ ∧ σ ≤ ρ ∧
      (∀ i j, i ≠ j → rad i + 3 * σ ≤ dist (c i) (c j)) := by
  have hnot' := hnot; rw [isFiniteDimMetricOn_iff] at hnot'; push Not at hnot'
  obtain ⟨n, c₀, r₀, hc₀, hbes₀, hlt⟩ :=
    hnot' (K - 1) (by omega) (ENNReal.ofReal ρ) (ENNReal.ofReal_pos.mpr hρ)
  have hKn : K ≤ n := by omega
  let e : Fin K → Fin n := Fin.castLE hKn
  let c : Fin K → G := c₀ ∘ e
  let rad : Fin K → ℝ := r₀ ∘ e
  have hbes : IsBesicovitchFamily c rad := hbes₀.comp_injective (Fin.castLE_injective hKn)
  obtain ⟨z, hz⟩ := hbes.iInter_nonempty
  let pairs : Finset (Fin K × Fin K) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
  let gapFn : Fin K × Fin K → ℝ := fun p ↦ (dist (c p.1) (c p.2) - rad p.1) / 3
  have hm_pos : 0 < pairs.inf' hpairs_ne gapFn := (Finset.lt_inf'_iff _).mpr fun p hp ↦ by
    have hlt_d := hbes.lt_dist (Finset.mem_filter.mp hp).2.symm
    rw [dist_comm] at hlt_d; dsimp only [gapFn]; linarith
  refine ⟨c, rad, z, min (pairs.inf' hpairs_ne gapFn) ρ,
    fun i ↦ ⟨(hc₀ (e i)).1.1, Metric.mem_ball.mp (hc₀ (e i)).1.2⟩,
    fun i ↦ ⟨hbes.radius_pos i, (ENNReal.ofReal_lt_ofReal_iff hρ).mp (hc₀ (e i)).2⟩,
    fun i ↦ by simpa [Metric.mem_closedBall, dist_comm] using mem_iInter.mp hz i,
    lt_min hm_pos hρ, min_le_right _ _, fun i j hij ↦ ?_⟩
  have hle : min (pairs.inf' hpairs_ne gapFn) ρ ≤ gapFn (i, j) :=
    (min_le_left _ _).trans (Finset.inf'_le gapFn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  dsimp only [gapFn] at hle; linarith

private abbrev preissBranch (n : ℕ) : ℕ := 4 ^ (n + 1)

private abbrev PreissNode (n : ℕ) : Type := (m : Fin n) → Fin (preissBranch m)

private abbrev PreissSpace : Type := ∀ n : ℕ, Fin (preissBranch n)

private def preissTrunc (ω : PreissSpace) (n : ℕ) : PreissNode n := fun i ↦ ω i.val

private structure PreissLevel (G : Type*) [PseudoMetricSpace G] (F : Set G) (n : ℕ) where
  center : PreissNode n → G
  scale : PreissNode n → ℝ
  childCenter : PreissNode n → Fin (preissBranch n) → G
  childRad : PreissNode n → Fin (preissBranch n) → ℝ
  atom : PreissNode n → G
  gap : PreissNode n → ℝ
  center_mem : ∀ v, center v ∈ F
  scale_pos : ∀ v, 0 < scale v
  scale_le : ∀ v, scale v ≤ (1 / 2 : ℝ) ^ n
  child_mem : ∀ v i, childCenter v i ∈ F
  child_dist : ∀ v i, dist (childCenter v i) (center v) < scale v / 4
  childRad_pos : ∀ v i, 0 < childRad v i
  childRad_lt_scale : ∀ v i, childRad v i < scale v / 4
  childRad_lt_pow : ∀ v i, childRad v i < (1 / 2 : ℝ) ^ (n + 2)
  atom_dist : ∀ v i, dist (childCenter v i) (atom v) ≤ childRad v i
  gap_pos : ∀ v, 0 < gap v
  gap_le_scale : ∀ v, gap v ≤ scale v / 4
  gap_le_pow : ∀ v, gap v ≤ (1 / 2 : ℝ) ^ (n + 2)
  sep : ∀ v (i j : Fin (preissBranch n)), i ≠ j →
    childRad v i + 3 * gap v ≤ dist (childCenter v i) (childCenter v j)

private noncomputable def mkPreissLevel {G : Type*} [PseudoMetricSpace G] {F : Set G}
    (hF : ∀ x ∈ F, ∀ δ > 0, ¬ IsFiniteDimMetricOn (F ∩ Metric.ball x δ))
    (n : ℕ) (center : PreissNode n → G) (scale : PreissNode n → ℝ)
    (hcmem : ∀ v, center v ∈ F) (hspos : ∀ v, 0 < scale v)
    (hsle : ∀ v, scale v ≤ (1 / 2 : ℝ) ^ n) : PreissLevel G F n := by
  have hstep : ∀ v : PreissNode n,
      ∃ (c : Fin (preissBranch n) → G) (rad : Fin (preissBranch n) → ℝ) (z : G) (σ : ℝ),
        (∀ i, c i ∈ F ∧ dist (c i) (center v) < scale v / 4) ∧
        (∀ i, 0 < rad i ∧ rad i < min (scale v / 4) ((1 / 2 : ℝ) ^ (n + 2))) ∧
        (∀ i, dist (c i) z ≤ rad i) ∧
        0 < σ ∧ σ ≤ min (scale v / 4) ((1 / 2 : ℝ) ^ (n + 2)) ∧
        (∀ i j, i ≠ j → rad i + 3 * σ ≤ dist (c i) (c j)) := fun v ↦
    exists_besicovitch_step
      (hF (center v) (hcmem v) (scale v / 4) (by linarith [hspos v]))
      (lt_min (by linarith [hspos v]) (by positivity))
      ((by norm_num : 2 ≤ 4).trans
        (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.succ_pos n)))
  exact
    { center := center, scale := scale
      childCenter := fun v ↦ (hstep v).choose
      childRad := fun v ↦ (hstep v).choose_spec.choose
      atom := fun v ↦ (hstep v).choose_spec.choose_spec.choose
      gap := fun v ↦ (hstep v).choose_spec.choose_spec.choose_spec.choose
      center_mem := hcmem, scale_pos := hspos, scale_le := hsle
      child_mem := fun v i ↦ ((hstep v).choose_spec.choose_spec.choose_spec.choose_spec.1 i).1
      child_dist := fun v i ↦ ((hstep v).choose_spec.choose_spec.choose_spec.choose_spec.1 i).2
      childRad_pos := fun v i ↦
        ((hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.1 i).1
      childRad_lt_scale := fun v i ↦
        ((hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.1 i).2.trans_le
          (min_le_left _ _)
      childRad_lt_pow := fun v i ↦
        ((hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.1 i).2.trans_le
          (min_le_right _ _)
      atom_dist := fun v i ↦ (hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 i
      gap_pos := fun v ↦ (hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
      gap_le_scale := fun v ↦
        (hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1.trans (min_le_left _ _)
      gap_le_pow := fun v ↦
        (hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1.trans (min_le_right _ _)
      sep := fun v ↦ (hstep v).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2 }

private noncomputable def preissLevels {G : Type*} [PseudoMetricSpace G] {F : Set G}
    (hF : ∀ x ∈ F, ∀ δ > 0, ¬ IsFiniteDimMetricOn (F ∩ Metric.ball x δ))
    {x₀ : G} (hx₀ : x₀ ∈ F) : (n : ℕ) → PreissLevel G F n
  | 0 => mkPreissLevel hF 0 (fun _ ↦ x₀) (fun _ ↦ 1) (fun _ ↦ hx₀) (fun _ ↦ zero_lt_one)
      (fun _ ↦ by simp)
  | n + 1 =>
    let prev := preissLevels hF hx₀ n
    mkPreissLevel hF (n + 1)
      (fun v ↦ prev.childCenter (fun i : Fin n ↦ v i.castSucc) (v (Fin.last n)))
      (fun v ↦ prev.gap (fun i : Fin n ↦ v i.castSucc))
      (fun v ↦ prev.child_mem _ _) (fun v ↦ prev.gap_pos _)
      (fun v ↦ (prev.gap_le_pow _).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ _)))

private lemma preissLevels_scale_le_gap_mul {G : Type*} [PseudoMetricSpace G] {F : Set G}
    (hF : ∀ x ∈ F, ∀ δ > 0, ¬ IsFiniteDimMetricOn (F ∩ Metric.ball x δ))
    {x₀ : G} (hx₀ : x₀ ∈ F) (ω : PreissSpace) (m k : ℕ) :
    (preissLevels hF hx₀ (m + 1 + k)).scale (preissTrunc ω (m + 1 + k)) ≤
      (preissLevels hF hx₀ m).gap (preissTrunc ω m) * (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp only [Nat.add_zero, pow_zero, mul_one]; exact le_rfl
  | succ k ih =>
    have hstep := (preissLevels hF hx₀ (m + 1 + k)).gap_le_scale (preissTrunc ω (m + 1 + k))
    calc
      (preissLevels hF hx₀ (m + 1 + (k + 1))).scale (preissTrunc ω (m + 1 + (k + 1)))
        ≤ (preissLevels hF hx₀ (m + 1 + k)).scale (preissTrunc ω (m + 1 + k)) / 4 := hstep
      _ ≤ ((preissLevels hF hx₀ m).gap (preissTrunc ω m) * (1 / 4 : ℝ) ^ k) / 4 := by gcongr
      _ = (preissLevels hF hx₀ m).gap (preissTrunc ω m) * (1 / 4 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring

private lemma preissLevels_tendsto_limit {G : Type*} [MetricSpace G] [CompleteSpace G] {F : Set G}
    (hF : ∀ x ∈ F, ∀ δ > 0, ¬ IsFiniteDimMetricOn (F ∩ Metric.ball x δ))
    {x₀ : G} (hx₀ : x₀ ∈ F) :
    ∃ Φ : PreissSpace → G, Continuous Φ ∧
      (∀ (ω : PreissSpace) (m : ℕ),
        dist (Φ ω) ((preissLevels hF hx₀ m).childCenter (preissTrunc ω m) (ω m)) ≤
          (preissLevels hF hx₀ m).gap (preissTrunc ω m) / 2) := by
  let L := preissLevels hF hx₀
  have : Nonempty G := ⟨x₀⟩
  have hstep_dist : ∀ (ω : PreissSpace) (n : ℕ),
      dist ((L n).center (preissTrunc ω n)) ((L (n + 1)).center (preissTrunc ω (n + 1))) ≤
        (1 / 2 : ℝ) ^ n := fun ω n ↦ by
    rw [dist_comm]
    have h1 : dist ((L (n + 1)).center (preissTrunc ω (n + 1))) ((L n).center (preissTrunc ω n)) <
        (L n).scale (preissTrunc ω n) / 4 := (L n).child_dist (preissTrunc ω n) (ω n)
    have h2 := (L n).scale_le (preissTrunc ω n)
    have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hcauchy : ∀ ω : PreissSpace,
      CauchySeq (fun n ↦ (L n).center (preissTrunc ω n)) := fun ω ↦
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n ↦ by simpa using hstep_dist ω n)
  let Φ : PreissSpace → G := fun ω ↦ limUnder atTop fun n ↦ (L n).center (preissTrunc ω n)
  have hΦ_lim : ∀ ω, Tendsto (fun n ↦ (L n).center (preissTrunc ω n)) atTop (𝓝 (Φ ω)) := fun ω ↦
    (cauchySeq_tendsto_of_complete (hcauchy ω)).choose_spec |> fun h ↦ by
      simpa [Φ, h.limUnder_eq] using h
  have hΦ_dist : ∀ (ω : PreissSpace) (m : ℕ),
      dist (Φ ω) ((L m).childCenter (preissTrunc ω m) (ω m)) ≤
        (L m).gap (preissTrunc ω m) / 2 := fun ω m ↦ by
    have htail : Tendsto (fun k ↦ (L (m + 1 + k)).center (preissTrunc ω (m + 1 + k)))
        atTop (𝓝 (Φ ω)) :=
      (hΦ_lim ω).comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k (m + 1)) tendsto_id)
    have hgeom : ∀ k : ℕ,
        dist ((L (m + 1 + k)).center (preissTrunc ω (m + 1 + k)))
          ((L (m + 1 + (k + 1))).center (preissTrunc ω (m + 1 + (k + 1)))) ≤
          ((L m).gap (preissTrunc ω m) / 4) * (1 / 4 : ℝ) ^ k := fun k ↦ by
      rw [dist_comm]
      have h1 : dist ((L (m + 1 + (k + 1))).center (preissTrunc ω (m + 1 + (k + 1))))
          ((L (m + 1 + k)).center (preissTrunc ω (m + 1 + k))) <
          (L (m + 1 + k)).scale (preissTrunc ω (m + 1 + k)) / 4 :=
        (L (m + 1 + k)).child_dist (preissTrunc ω (m + 1 + k)) (ω (m + 1 + k))
      have h2 := preissLevels_scale_le_gap_mul hF hx₀ ω m k
      linarith
    have hbound := dist_le_of_le_geometric_of_tendsto (r := (1 / 4 : ℝ))
      ((L m).gap (preissTrunc ω m) / 4) (by norm_num) hgeom htail 0
    simp only [Nat.add_zero, pow_zero, mul_one] at hbound; rw [dist_comm] at hbound
    have hdiv : ((L m).gap (preissTrunc ω m) / 4) / (1 - (1 / 4 : ℝ)) =
        (L m).gap (preissTrunc ω m) / 3 := by ring
    change dist (Φ ω) ((L (m + 1)).center (preissTrunc ω (m + 1))) ≤
        ((L m).gap (preissTrunc ω m) / 4) / (1 - (1 / 4 : ℝ)) at hbound
    rw [hdiv] at hbound
    change dist (Φ ω) ((L (m + 1)).center (preissTrunc ω (m + 1))) ≤
        (L m).gap (preissTrunc ω m) / 2
    linarith [(L m).gap_pos (preissTrunc ω m)]
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]; intro ω; change Tendsto Φ (𝓝 ω) (𝓝 (Φ ω))
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let U : Set PreissSpace := Set.pi (Finset.range (m + 1)) (fun k ↦ {ω k})
    have hU_open : IsOpen U := isOpen_set_pi (Finset.finite_toSet _) fun k _ ↦ isOpen_discrete _
    refine Filter.mem_of_superset (hU_open.mem_nhds (fun _ _ ↦ rfl)) fun ω' hω' ↦ ?_
    have htrunc : preissTrunc ω' m = preissTrunc ω m :=
      funext fun k ↦ hω' k.val (Finset.mem_range.mpr (Nat.lt_succ_of_lt k.isLt))
    have hωm : ω' m = ω m := hω' m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have h1 := hΦ_dist ω' m; rw [htrunc, hωm] at h1
    have h2 := hΦ_dist ω m
    have htri := dist_triangle_right (Φ ω') (Φ ω) ((L m).childCenter (preissTrunc ω m) (ω m))
    have hgap_le := (L m).gap_le_pow (preissTrunc ω m)
    have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    change dist (Φ ω') (Φ ω) < ε; linarith
  exact ⟨Φ, hΦ_cont, hΦ_dist⟩

/-- **Preiss's (1981) converse theorem (Borel indicator form)**: on a Polish metric space `(G, d)`,
if closed-ball integral averages of indicators of Borel sets differentiate almost everywhere for
every finite Borel measure, then `d` is $\sigma$-finite-dimensional. -/
theorem isSigmaFiniteDimMetric_of_ae_tendsto_closedBall_indicator {G : Type*} [MetricSpace G]
    [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hdiff : ∀ (μ : Measure G) [IsFiniteMeasure μ] (E : Set G), MeasurableSet E →
      ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, E.indicator (1 : G → ℝ) y ∂μ)
        (𝓝[>] 0) (𝓝 (E.indicator (1 : G → ℝ) x))) :
    IsSigmaFiniteDimMetric G := by
  by_contra hnot
  obtain ⟨F, _, ⟨x₀, hx₀⟩, hF⟩ := exists_closed_nonempty_not_isFiniteDimMetricOn_ball hnot
  let L := preissLevels hF hx₀
  obtain ⟨Φ, hΦ_cont, hΦ_dist⟩ := preissLevels_tendsto_limit hF hx₀
  let μStep : (n : ℕ) → Measure (Fin (preissBranch n)) := fun n ↦
    ((preissBranch n : ℝ≥0∞)⁻¹) • Measure.count
  have : ∀ n, IsProbabilityMeasure (μStep n) := fun n ↦ ⟨by
    simp only [μStep, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_natCard, Nat.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩
  let μΩ : Measure PreissSpace := Measure.infinitePi μStep
  let μC : Measure G := μΩ.map Φ
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have : IsProbabilityMeasure μC :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let P : ℕ → ℝ≥0∞ := fun n ↦ ∏ m ∈ Finset.range n, (preissBranch m : ℝ≥0∞)
  have hP_pos : ∀ n, P n ≠ 0 := fun n ↦ Finset.prod_ne_zero_iff.mpr fun m _ ↦ by positivity
  have hP_ne_top : ∀ n, P n ≠ ∞ := fun n ↦ ENNReal.prod_ne_top fun m _ ↦ ENNReal.natCast_ne_top _
  let weight : ℕ → ℝ≥0∞ := fun n ↦ ((2 : ℝ≥0∞) ^ (n + 1) * P n)⁻¹
  let atomIdx : (Σ n : ℕ, PreissNode n) → G := fun p ↦ (L p.1).atom p.2
  let μE : Measure G := Measure.sum fun p : (Σ n : ℕ, PreissNode n) ↦
    weight p.1 • Measure.dirac (atomIdx p)
  have hμE_univ : μE Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ,
      tsum_sigma (f := fun n v ↦ (weight n • Measure.dirac (atomIdx ⟨n, v⟩)) Set.univ)]
    have hlevel : ∀ n : ℕ,
        (∑' v : PreissNode n, (weight n • Measure.dirac (atomIdx ⟨n, v⟩)) Set.univ) =
          ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := fun n ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _), Pi.one_apply,
        mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (PreissNode n) : ℝ≥0∞) = P n := by
        simp only [P, Fintype.card_pi, Finset.prod_range, Nat.cast_prod, Fintype.card_fin]
      rw [hcard]; change P n * ((2 : ℝ≥0∞) ^ (n + 1) * P n)⁻¹ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)
      rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc,
        mul_comm (P n), mul_assoc, ENNReal.mul_inv_cancel (hP_pos n) (hP_ne_top n), mul_one,
        ENNReal.inv_pow]
    simp_rw [hlevel]
    have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) =
        (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := by
      rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ']
    rw [hgeom, ENNReal.tsum_geometric]
    have h12 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      nth_rw 1 [← ENNReal.inv_two_add_inv_two]; exact ENNReal.add_sub_cancel_right (by simp)
    rw [h12, ENNReal.mul_inv_cancel (by simp) (by simp)]
  have : IsFiniteMeasure μE := ⟨by rw [hμE_univ]; exact ENNReal.one_lt_top⟩
  let lam : Measure G := μC + μE
  have : IsFiniteMeasure lam := inferInstance
  let E : Set G := Set.range atomIdx
  have hE_meas : MeasurableSet E := (Set.countable_range atomIdx).measurableSet
  let R : ℕ → PreissSpace → ℝ := fun n ω ↦
    (L n).childRad (preissTrunc ω n) (ω n) + (L n).gap (preissTrunc ω n) / 2
  have hR_pos : ∀ n ω, 0 < R n ω := fun n ω ↦
    add_pos ((L n).childRad_pos _ _) (half_pos ((L n).gap_pos _))
  have hR_lt : ∀ n ω, R n ω < (1 / 2 : ℝ) ^ (n + 1) := fun n ω ↦ by
    have h1 := (L n).childRad_lt_pow (preissTrunc ω n) (ω n)
    have h2 := (L n).gap_le_pow (preissTrunc ω n)
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    have heq : (1 / 2 : ℝ) ^ (n + 1) = 2 * (1 / 2 : ℝ) ^ (n + 2) := by rw [pow_succ]; ring
    dsimp only [R]; linarith
  have hcyl_sub : ∀ (n : ℕ) (ω ω' : PreissSpace),
      Φ ω' ∈ Metric.closedBall (Φ ω) (R n ω) →
        ω' ∈ Set.pi (Finset.range (n + 1)) (fun m ↦ {ω m}) := by
    intro n ω ω' hmem; by_contra hnotpi
    have hex : ∃ m, m ≤ n ∧ ω' m ≠ ω m := by
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_singleton_iff,
        not_forall] at hnotpi
      obtain ⟨m, hm, hne⟩ := hnotpi; exact ⟨m, Nat.lt_succ_iff.mp hm, hne⟩
    classical
    let m : ℕ := Nat.find hex
    have hm_le : m ≤ n := (Nat.find_spec hex).1
    have hm_ne : ω' m ≠ ω m := (Nat.find_spec hex).2
    have htrunc_eq : preissTrunc ω' m = preissTrunc ω m := by
      funext k; by_contra hkne; exact Nat.find_min hex k.isLt ⟨k.isLt.le.trans hm_le, hkne⟩
    have hd1 : dist (Φ ω) ((L m).childCenter (preissTrunc ω m) (ω m)) ≤
        (L m).gap (preissTrunc ω m) / 2 := hΦ_dist ω m
    have hd2 : dist (Φ ω') ((L m).childCenter (preissTrunc ω m) (ω' m)) ≤
        (L m).gap (preissTrunc ω m) / 2 := by simpa [htrunc_eq] using hΦ_dist ω' m
    have hsep := (L m).sep (preissTrunc ω m) (ω m) (ω' m) hm_ne.symm
    have hdist_big :
        (L m).childRad (preissTrunc ω m) (ω m) + 2 * (L m).gap (preissTrunc ω m) ≤
          dist (Φ ω') (Φ ω) := by
      have htri1 := dist_triangle ((L m).childCenter (preissTrunc ω m) (ω m)) (Φ ω) (Φ ω')
      have htri2 := dist_triangle ((L m).childCenter (preissTrunc ω m) (ω m)) (Φ ω')
        ((L m).childCenter (preissTrunc ω m) (ω' m))
      rw [dist_comm ((L m).childCenter (preissTrunc ω m) (ω m)) (Φ ω)] at htri1
      rw [dist_comm (Φ ω') (Φ ω)]
      linarith
    have hdist_le : dist (Φ ω') (Φ ω) ≤ R n ω := Metric.mem_closedBall.mp hmem
    rcases hm_le.eq_or_lt with hm_eq | hmlt
    · have := (L m).gap_pos (preissTrunc ω m)
      have hR_eq : R n ω = R m ω := by rw [← hm_eq]
      rw [hR_eq] at hdist_le; dsimp only [R] at hdist_le; linarith
    · have hscale_le : (L n).scale (preissTrunc ω n) ≤ (L m).gap (preissTrunc ω m) := by
        let k : ℕ := n - (m + 1)
        have hkn : m + 1 + k = n := by omega
        have h := preissLevels_scale_le_gap_mul hF hx₀ ω m k
        have hpow : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have hgap_nn := ((L m).gap_pos (preissTrunc ω m)).le
        have hle1 : (L m).gap (preissTrunc ω m) * (1 / 4 : ℝ) ^ k ≤
            (L m).gap (preissTrunc ω m) := by nlinarith
        have h' : (L n).scale (preissTrunc ω n) ≤
            (L m).gap (preissTrunc ω m) * (1 / 4 : ℝ) ^ k := by
          have : ∀ {a b : ℕ} (hab : a = b),
              (L a).scale (preissTrunc ω a) = (L b).scale (preissTrunc ω b) := by
            rintro a _ rfl; rfl
          rw [← this hkn]; exact h
        exact h'.trans hle1
      have := (L n).childRad_lt_scale (preissTrunc ω n) (ω n)
      have := (L n).gap_le_scale (preissTrunc ω n)
      have := (L m).childRad_pos (preissTrunc ω m) (ω m)
      have := (L m).gap_pos (preissTrunc ω m)
      dsimp only [R] at hdist_le; linarith
  have hcyl_meas : ∀ (n : ℕ) (ω : PreissSpace),
      μΩ (Set.pi (Finset.range n) (fun m ↦ {ω m})) = (P n)⁻¹ := fun n ω ↦ by
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton _)]
    simp only [μStep, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton,
      mul_one, P]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        ENNReal.mul_inv (Or.inl (hP_pos n)) (Or.inl (hP_ne_top n))]
  have hμC_singleton : ∀ y : G, μC {y} = 0 := fun y ↦ by
    rw [Measure.map_apply hΦ_meas (MeasurableSet.singleton y)]
    by_cases hy : ∃ ω, Φ ω = y
    · obtain ⟨ω, rfl⟩ := hy
      have hle : ∀ n : ℕ, μΩ (Φ ⁻¹' {Φ ω}) ≤ ((4 : ℝ≥0∞)⁻¹) ^ n := fun n ↦ by
        have hsub : Φ ⁻¹' {Φ ω} ⊆ Set.pi (Finset.range (n + 1)) (fun m ↦ {ω m}) := fun ω' hω' ↦
          hcyl_sub n ω ω' (by
            have hEq : Φ ω' = Φ ω := hω'
            rw [hEq]; exact Metric.mem_closedBall_self (hR_pos n ω).le)
        calc
          μΩ (Φ ⁻¹' {Φ ω}) ≤ μΩ (Set.pi (Finset.range (n + 1)) (fun m ↦ {ω m})) := measure_mono hsub
          _ = (P (n + 1))⁻¹ := hcyl_meas (n + 1) ω
          _ ≤ ((4 : ℝ≥0∞)⁻¹) ^ n := by
            rw [← ENNReal.inv_pow]; refine ENNReal.inv_le_inv.mpr ?_
            have hge : ∀ m ∈ Finset.range (n + 1), (4 : ℝ≥0∞) ≤ (preissBranch m : ℝ≥0∞) :=
              fun m _ ↦ by
                have h4 : 4 ≤ 4 ^ (m + 1) := by
                  simpa using Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.succ_pos m)
                exact_mod_cast h4
            calc
              (4 : ℝ≥0∞) ^ n ≤ (4 : ℝ≥0∞) ^ (n + 1) :=
                pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
              _ = ∏ _m ∈ Finset.range (n + 1), (4 : ℝ≥0∞) := by simp
              _ ≤ P (n + 1) := Finset.prod_le_prod hge
      exact le_antisymm
        (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
          (Eventually.of_forall hle)) bot_le
    · have hemp : Φ ⁻¹' {y} = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        exact fun h ↦ hy ⟨ω, h⟩
      rw [hemp, measure_empty]
  have hμC_E : μC E = 0 := by
    have hE_eq : E = ⋃ p : (Σ n : ℕ, PreissNode n), {atomIdx p} := by
      ext y; simp [E, Set.mem_range]
    rw [hE_eq]; exact measure_iUnion_null fun p ↦ hμC_singleton (atomIdx p)
  have hμE_Ec : μE Eᶜ = 0 := by
    rw [Measure.sum_apply _ hE_meas.compl]
    have h0 : ∀ p : (Σ n : ℕ, PreissNode n),
        (weight p.1 • Measure.dirac (atomIdx p)) Eᶜ = 0 := fun p ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hE_meas.compl]
      have hmem : atomIdx p ∈ E := ⟨p, rfl⟩; simp [Set.mem_compl_iff, hmem]
    simp [h0]
  have hfail : ∀ y ∈ Set.range Φ \ E,
      ¬ Tendsto (fun r ↦ ⨍ x in Metric.closedBall y r, E.indicator (1 : G → ℝ) x ∂lam)
        (𝓝[>] 0) (𝓝 (E.indicator (1 : G → ℝ) y)) := by
    rintro y ⟨⟨ω, rfl⟩, hyE⟩ htend
    rw [Set.indicator_of_notMem hyE] at htend
    have hR_tendsto : Tendsto (fun n ↦ R n ω) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨squeeze_zero (fun n ↦ (hR_pos n ω).le) (fun n ↦ (hR_lt n ω).le) ?_,
        Eventually.of_forall fun n ↦ hR_pos n ω⟩
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hseq := htend.comp hR_tendsto
    have hge : ∀ n : ℕ, (2 / 3 : ℝ) ≤
        ⨍ x in Metric.closedBall (Φ ω) (R n ω), E.indicator (1 : G → ℝ) x ∂lam := fun n ↦ by
      let B : Set G := Metric.closedBall (Φ ω) (R n ω)
      have hatom_mem : atomIdx ⟨n, preissTrunc ω n⟩ ∈ B ∩ E := by
        refine ⟨?_, ⟨⟨n, preissTrunc ω n⟩, rfl⟩⟩
        rw [Metric.mem_closedBall]
        have h1 : dist (Φ ω) ((L n).childCenter (preissTrunc ω n) (ω n)) ≤
            (L n).gap (preissTrunc ω n) / 2 := hΦ_dist ω n
        have h2 := (L n).atom_dist (preissTrunc ω n) (ω n)
        have htri := dist_triangle ((L n).atom (preissTrunc ω n))
          ((L n).childCenter (preissTrunc ω n) (ω n)) (Φ ω)
        rw [dist_comm ((L n).atom (preissTrunc ω n)) ((L n).childCenter (preissTrunc ω n) (ω n)),
          dist_comm ((L n).childCenter (preissTrunc ω n) (ω n)) (Φ ω)] at htri
        change dist ((L n).atom (preissTrunc ω n)) (Φ ω) ≤ R n ω; dsimp only [R]; linarith
      have hBE_ge : weight n ≤ lam (B ∩ E) := calc
        weight n = (weight n • Measure.dirac (atomIdx ⟨n, preissTrunc ω n⟩)) (B ∩ E) := by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ (measurableSet_closedBall.inter hE_meas),
            indicator_of_mem hatom_mem, Pi.one_apply, mul_one]
        _ ≤ μE (B ∩ E) := by
          rw [Measure.sum_apply _ (measurableSet_closedBall.inter hE_meas)]
          exact le_tsum
            (fun p : (Σ k : ℕ, PreissNode k) ↦ (weight p.1 • Measure.dirac (atomIdx p)) (B ∩ E))
            ⟨n, preissTrunc ω n⟩
        _ ≤ lam (B ∩ E) := le_add_self
      have hBEc_le : lam (B \ E) ≤ (P (n + 1))⁻¹ := by
        have h1 : lam (B \ E) = μC (B \ E) + μE (B \ E) := rfl
        have h2 : μE (B \ E) = 0 := measure_mono_null (Set.sdiff_subset_compl B E) hμE_Ec
        rw [h1, h2, add_zero]
        calc
          μC (B \ E) ≤ μC B := measure_mono Set.sdiff_subset
          _ = μΩ (Φ ⁻¹' B) := Measure.map_apply hΦ_meas measurableSet_closedBall
          _ ≤ μΩ (Set.pi (Finset.range (n + 1)) (fun m ↦ {ω m})) :=
              measure_mono fun ω' hω' ↦ hcyl_sub n ω ω' hω'
          _ = (P (n + 1))⁻¹ := hcyl_meas (n + 1) ω
      have hratio : 2 * lam (B \ E) ≤ lam (B ∩ E) := by
        refine (mul_le_mul_right hBEc_le 2).trans (le_trans ?_ hBE_ge)
        have hP_succ : P (n + 1) = P n * (preissBranch n : ℝ≥0∞) := by
          simp [P, Finset.prod_range_succ]
        have h2le : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (n + 1) ≤ (preissBranch n : ℝ≥0∞) := by
          have hnat : 2 * 2 ^ (n + 1) ≤ 4 ^ (n + 1) := by
            have h4 : 4 ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) := by rw [← mul_pow]; norm_num
            have h2p : 2 ≤ 2 ^ (n + 1) := by
              simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_pos n)
            rw [h4]; exact Nat.mul_le_mul_right _ h2p
          exact_mod_cast hnat
        change 2 * (P (n + 1))⁻¹ ≤ ((2 : ℝ≥0∞) ^ (n + 1) * P n)⁻¹
        rw [hP_succ, ENNReal.mul_inv (Or.inl (hP_pos n)) (Or.inl (hP_ne_top n)),
          ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
        have hinv_le : 2 * (preissBranch n : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
          rw [ENNReal.le_inv_iff_mul_le, mul_assoc, mul_comm ((preissBranch n : ℝ≥0∞)⁻¹),
            ← mul_assoc]
          calc
            (2 * (2 : ℝ≥0∞) ^ (n + 1)) * (preissBranch n : ℝ≥0∞)⁻¹
              ≤ (preissBranch n : ℝ≥0∞) * (preissBranch n : ℝ≥0∞)⁻¹ := by gcongr
            _ = 1 := ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)
        calc
          2 * ((P n)⁻¹ * (preissBranch n : ℝ≥0∞)⁻¹)
            = (2 * (preissBranch n : ℝ≥0∞)⁻¹) * (P n)⁻¹ := by ring
          _ ≤ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ * (P n)⁻¹ := by gcongr
      have hsplit : lam B = lam (B ∩ E) + lam (B \ E) := (measure_inter_add_sdiff B hE_meas).symm
      have hw_pos : 0 < weight n :=
        ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by finiteness) (hP_ne_top n))
      have hB_pos : 0 < lam B := (hw_pos.trans_le hBE_ge).trans_le (measure_mono inter_subset_left)
      have hB_top : lam B ≠ ∞ := measure_ne_top lam B
      have hBE_top : lam (B ∩ E) ≠ ∞ := measure_ne_top lam _
      have hBEc_top : lam (B \ E) ≠ ∞ := measure_ne_top lam _
      have havg_eq :
          (⨍ x in B, E.indicator (1 : G → ℝ) x ∂lam) = (lam.real B)⁻¹ * lam.real (B ∩ E) := by
        rw [setAverage_eq, smul_eq_mul, setIntegral_indicator hE_meas]
        change (lam.real B)⁻¹ * ∫ _ in B ∩ E, (1 : ℝ) ∂lam = (lam.real B)⁻¹ * lam.real (B ∩ E)
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [havg_eq]
      have hB_real_pos : 0 < lam.real B := ENNReal.toReal_pos hB_pos.ne' hB_top
      have hsplit_r : lam.real B = lam.real (B ∩ E) + lam.real (B \ E) := by
        simp only [measureReal_def, hsplit, ENNReal.toReal_add hBE_top hBEc_top]
      have hratio_r : 2 * lam.real (B \ E) ≤ lam.real (B ∩ E) := by
        simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hBE_top hratio
      rw [le_inv_mul_iff₀ hB_real_pos]; linarith
    have h0 : (2 / 3 : ℝ) ≤ 0 := ge_of_tendsto hseq (Eventually.of_forall hge)
    norm_num at h0
  have hpos : 0 < lam (Set.range Φ \ E) := by
    have hμC_range : μC (Set.range Φ) = 1 := by
      rw [Measure.map_apply hΦ_meas (isCompact_range hΦ_cont).isClosed.measurableSet,
        Set.preimage_range, measure_univ]
    have hμC_diff : μC (Set.range Φ \ E) = 1 := by
      have h1 := measure_inter_add_sdiff (Set.range Φ) hE_meas (μ := μC)
      have h2 : μC (Set.range Φ ∩ E) = 0 := measure_mono_null inter_subset_right hμC_E
      rw [h2, zero_add, hμC_range] at h1; exact h1
    exact zero_lt_one.trans_le (hμC_diff.symm.trans_le le_self_add)
  exact hpos.ne' (measure_mono_null (fun y hy ↦ hfail y hy) (ae_iff.mp (hdiff lam E hE_meas)))

/-- **Preiss's (1981) converse theorem**: on a Polish metric space `(G, d)`, if closed-ball
integral averages differentiate every locally integrable real-valued function for every finite
Borel measure, then `d` is $\sigma$-finite-dimensional. -/
theorem isSigmaFiniteDimMetric_of_ae_tendsto_closedBall_average {G : Type*} [MetricSpace G]
    [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hdiff : ∀ (μ : Measure G) [IsFiniteMeasure μ] (f : G → ℝ), LocallyIntegrable f μ →
      ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x))) :
    IsSigmaFiniteDimMetric G :=
  isSigmaFiniteDimMetric_of_ae_tendsto_closedBall_indicator fun μ _ E hE ↦ hdiff μ
    (E.indicator (1 : G → ℝ)) (((integrable_const (1 : ℝ)).indicator hE).locallyIntegrable)

/-- **Preiss's (1981) characterization of Lebesgue differentiation on Polish metric spaces**:
a separable complete metric space `(G, d)` has a $\sigma$-finite-dimensional metric if and only if
every locally finite Borel measure `μ` (automatically regular on a Polish space) differentiates
every locally integrable function `f : G → ℝ` via concentric closed-ball averages. -/
theorem isSigmaFiniteDimMetric_iff_ae_tendsto_closedBall_average {G : Type*} [MetricSpace G]
    [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] :
    IsSigmaFiniteDimMetric G ↔
      ∀ (μ : Measure G) [IsLocallyFiniteMeasure μ] (f : G → ℝ), LocallyIntegrable f μ →
        ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) :=
  ⟨fun hG μ _ _ hf ↦ ae_tendsto_closedBall_average_of_isSigmaFiniteDimMetric hG μ hf,
    fun hdiff ↦ isSigmaFiniteDimMetric_of_ae_tendsto_closedBall_average fun μ _ f hf ↦ hdiff μ f hf⟩

end PreissConverse

/-! ### Bridge from `HasBesicovitchCovering`, Positive Witnesses, and Counterexample -/

section BridgeAndExamples

/-- In a metric space admitting no Besicovitch satellite configuration of `N + 1` points at
parameter `τ ≥ 1`, every Besicovitch family has cardinality at most `N`. -/
theorem IsBesicovitchFamily.card_le_of_isEmpty_satelliteConfig {E : Type*} [MetricSpace E]
    {N : ℕ} {τ : ℝ} (hτ : 1 ≤ τ) (hN : IsEmpty (Besicovitch.SatelliteConfig E N τ))
    {n : ℕ} {c : Fin n → E} {rad : Fin n → ℝ} (hbes : IsBesicovitchFamily c rad) : n ≤ N := by
  by_contra hlt
  have hle : N + 1 ≤ n := by omega
  let σ : Fin n ≃ Fin n := Fin.revPerm.trans (Tuple.sort rad)
  have hσ_anti : Antitone (rad ∘ σ) := fun i j hij ↦
    Tuple.monotone_sort rad (Fin.rev_le_rev.mpr hij)
  let emb : Fin (N + 1) → Fin n := fun i ↦ σ (Fin.castLE hle i)
  have hbes' : IsBesicovitchFamily (c ∘ emb) (rad ∘ emb) :=
    hbes.comp_injective (σ.injective.comp (Fin.castLE_injective hle))
  have hanti : Antitone (rad ∘ emb) := fun i j hij ↦
    hσ_anti (show (Fin.castLE hle i : Fin n) ≤ Fin.castLE hle j from hij)
  obtain ⟨z, hz⟩ := hbes'.iInter_nonempty
  have hpair : ∀ {i j : Fin (N + 1)}, i < j →
      (rad ∘ emb) i ≤ dist ((c ∘ emb) i) ((c ∘ emb) j) ∧
        (rad ∘ emb) j ≤ τ * (rad ∘ emb) i := fun {i j} hij ↦
    ⟨by rw [dist_comm]; exact (hbes'.lt_dist hij.ne').le,
      (hanti hij.le).trans (le_mul_of_one_le_left (hbes'.radius_pos i).le hτ)⟩
  exact hN.false
    { c := c ∘ emb, r := rad ∘ emb, rpos := hbes'.radius_pos
      h := fun i j hij ↦ by
        rcases lt_or_gt_of_ne hij with h | h <;> [exact Or.inl (hpair h); exact Or.inr (hpair h)]
      hlast := fun i hi ↦ hpair hi
      inter := fun i _ ↦ by
        have h1 : dist ((c ∘ emb) i) z ≤ (rad ∘ emb) i := by
          simpa [Metric.mem_closedBall, dist_comm] using mem_iInter.mp hz i
        have h2 : dist z ((c ∘ emb) (Fin.last N)) ≤ (rad ∘ emb) (Fin.last N) := by
          simpa [Metric.mem_closedBall] using mem_iInter.mp hz (Fin.last N)
        exact (dist_triangle _ z _).trans (add_le_add h1 h2) }

/-- Every metric space with Mathlib's `HasBesicovitchCovering` admits a global (`r = ∞`) uniform
cardinality bound on all Besicovitch ball families. -/
theorem isFiniteDimMetric_univ_global_of_hasBesicovitchCovering {E : Type*} [MetricSpace E]
    [HasBesicovitchCovering E] :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n : ℕ) (c : Fin n → E) (rad : Fin n → ℝ),
      IsBesicovitchFamily c rad → n ≤ K := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  exact ⟨max N 1, le_max_right _ _, fun _ _ _ hbes ↦
    (hbes.card_le_of_isEmpty_satelliteConfig hτ.le hN).trans (le_max_left _ _)⟩

/-- Every metric space satisfying `HasBesicovitchCovering` (in particular, every finite-dimensional
real normed or inner product space) has a finite-dimensional metric on `Set.univ` with radius bound
`r = ⊤`. -/
theorem isFiniteDimMetric_univ_of_hasBesicovitchCovering {E : Type*} [MetricSpace E]
    [HasBesicovitchCovering E] : IsFiniteDimMetricOn (Set.univ : Set E) := by
  obtain ⟨K, hK, hbound⟩ := isFiniteDimMetric_univ_global_of_hasBesicovitchCovering (E := E)
  exact ⟨K, hK, ⊤, ENNReal.zero_lt_top, fun n c rad _ hbes ↦ hbound n c rad hbes⟩

/-- Every metric space satisfying `HasBesicovitchCovering` has a $\sigma$-finite-dimensional
metric. -/
theorem isSigmaFiniteDimMetric_of_hasBesicovitchCovering {E : Type*} [MetricSpace E]
    [HasBesicovitchCovering E] : IsSigmaFiniteDimMetric E :=
  (isFiniteDimMetric_univ_of_hasBesicovitchCovering (E := E)).isSigmaFiniteDimMetric

/-- Positive witness: the real line `ℝ` has a finite-dimensional metric on `Set.univ`. -/
theorem isFiniteDimMetricOn_univ_real : IsFiniteDimMetricOn (Set.univ : Set ℝ) :=
  isFiniteDimMetric_univ_of_hasBesicovitchCovering

/-- Positive witness: the real line `ℝ` has a $\sigma$-finite-dimensional metric. -/
theorem isSigmaFiniteDimMetric_real : IsSigmaFiniteDimMetric ℝ :=
  isSigmaFiniteDimMetric_of_hasBesicovitchCovering

/-- Positive witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` has a finite-dimensional metric
on `Set.univ`. -/
theorem isFiniteDimMetricOn_univ_euclidean_fin_two :
    IsFiniteDimMetricOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  isFiniteDimMetric_univ_of_hasBesicovitchCovering

/-- Positive witness: the Euclidean plane `EuclideanSpace ℝ (Fin 2)` has a
$\sigma$-finite-dimensional metric. -/
theorem isSigmaFiniteDimMetric_euclidean_fin_two :
    IsSigmaFiniteDimMetric (EuclideanSpace ℝ (Fin 2)) :=
  isSigmaFiniteDimMetric_of_hasBesicovitchCovering

/-- Points of the countable metric star graph $S_\infty$ with edge length $1$: a central `hub` at
distance $1$ from every leaf `ray n`, with distinct leaves at distance $2$. -/
inductive StarMetricPoint : Type
  | hub
  | ray (n : ℕ)
  deriving DecidableEq

/-- Metric distance on `MeasureTheory.StarMetricPoint`: $0$ on the diagonal, $1$ between `hub` and
any `ray n`, and $2$ between distinct rays. -/
def StarMetricPoint.distFun : StarMetricPoint → StarMetricPoint → ℝ
  | .hub, .hub => 0
  | .hub, .ray _ => 1
  | .ray _, .hub => 1
  | .ray m, .ray n => if m = n then 0 else 2

/-- Metric space structure on the countable star graph `MeasureTheory.StarMetricPoint`. -/
instance StarMetricPoint.instMetricSpace : MetricSpace StarMetricPoint where
  dist := StarMetricPoint.distFun
  dist_self x := by cases x <;> simp [StarMetricPoint.distFun]
  dist_comm x y := by cases x <;> cases y <;> simp [StarMetricPoint.distFun, eq_comm]
  dist_triangle x y z := by
    cases x <;> cases y <;> cases z <;> simp only [StarMetricPoint.distFun]
    · norm_num
    · norm_num
    · norm_num
    · split_ifs <;> norm_num
    · norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · rename_i a b c
      by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c
      · simp [hab, hbc]
      · exact absurd (hab.trans hbc) hac
      · simp [hab, hbc]
      · simp [hab, hbc]
      · simp [hbc, hac]
      · simp [hbc, hac]
      · simp only [hac, ite_true]; positivity
      · simp [hab, hbc, hac]
  eq_of_dist_eq_zero {x y} h := by
    cases x <;> cases y <;> simp only [StarMetricPoint.distFun] at h
    · rfl
    · norm_num at h
    · norm_num at h
    · split_ifs at h with hEq <;> [exact congrArg StarMetricPoint.ray hEq; norm_num at h]

/-- Distance formula for `MeasureTheory.StarMetricPoint`. -/
@[simp, grind =]
lemma StarMetricPoint.dist_eq (x y : StarMetricPoint) : dist x y = StarMetricPoint.distFun x y :=
  rfl

/-- Distinct points in `MeasureTheory.StarMetricPoint` have distance at least `1`. -/
lemma StarMetricPoint.one_le_dist_of_ne {x y : StarMetricPoint} (h : x ≠ y) : 1 ≤ dist x y := by
  cases x <;> cases y <;> simp only [StarMetricPoint.dist_eq, StarMetricPoint.distFun]
  · exact (h rfl).elim
  · norm_num
  · norm_num
  · simp [show _ ≠ _ from fun hEq ↦ h (congrArg StarMetricPoint.ray hEq)]

/-- Counterexample witness: `MeasureTheory.StarMetricPoint` has a finite-dimensional metric on
`Set.univ` with parameters `K = 1` and `r = 1 < ⊤`. -/
theorem isFiniteDimMetricOn_univ_starMetricPoint :
    IsFiniteDimMetricOn (Set.univ : Set StarMetricPoint) := by
  refine ⟨1, le_rfl, 1, zero_lt_one, fun n c rad hc hbes ↦ ?_⟩
  obtain ⟨z, hz⟩ := hbes.iInter_nonempty
  have hcz : ∀ i : Fin n, c i = z := fun i ↦ by
    by_contra hne
    have h1 := StarMetricPoint.one_le_dist_of_ne hne
    have h2 : dist (c i) z ≤ rad i := by
      simpa [Metric.mem_closedBall, dist_comm] using mem_iInter.mp hz i
    have h3 : rad i < 1 := (ENNReal.ofReal_lt_one).mp (hc i).2
    linarith
  by_contra hgt
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  exact h01 (hbes.injective_centers ((hcz ⟨0, by omega⟩).trans (hcz ⟨1, by omega⟩).symm))

/-- `MeasureTheory.StarMetricPoint` has a $\sigma$-finite-dimensional metric. -/
theorem isSigmaFiniteDimMetric_starMetricPoint : IsSigmaFiniteDimMetric StarMetricPoint :=
  isFiniteDimMetricOn_univ_starMetricPoint.isSigmaFiniteDimMetric

/-- For every `n : ℕ`, `MeasureTheory.StarMetricPoint` admits a Besicovitch family of `n` closed
balls of radius `1` intersecting at `StarMetricPoint.hub`. -/
theorem exists_besicovitchFamily_starMetricPoint (n : ℕ) :
    ∃ (c : Fin n → StarMetricPoint) (rad : Fin n → ℝ), IsBesicovitchFamily c rad :=
  ⟨fun i ↦ StarMetricPoint.ray i.val, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j hij ↦ by
    simp [Metric.mem_closedBall, StarMetricPoint.dist_eq, StarMetricPoint.distFun,
      Fin.val_injective.ne hij],
    ⟨StarMetricPoint.hub, mem_iInter.mpr fun _ ↦ by
      simp [Metric.mem_closedBall, StarMetricPoint.dist_eq, StarMetricPoint.distFun]⟩⟩

/-- Sharpness of the finite scale parameter `r < ⊤` in `MeasureTheory.IsFiniteDimMetricOn`:
`MeasureTheory.StarMetricPoint` satisfies `IsFiniteDimMetricOn Set.univ` at scale `r = 1`, yet
admits no global (`r = ⊤`) finite bound on the cardinality of Besicovitch families. -/
theorem not_exists_global_besicovitch_bound_starMetricPoint :
    ¬ ∃ K : ℕ, ∀ (n : ℕ) (c : Fin n → StarMetricPoint) (rad : Fin n → ℝ),
      IsBesicovitchFamily c rad → n ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨c, rad, hbes⟩ := exists_besicovitchFamily_starMetricPoint (K + 1)
  have hle := hK (K + 1) c rad hbes; omega

/-- `MeasureTheory.StarMetricPoint` does not satisfy Mathlib's global `HasBesicovitchCovering`,
demonstrating that `IsFiniteDimMetricOn Set.univ` is strictly more general than
`HasBesicovitchCovering`. -/
theorem not_hasBesicovitchCovering_starMetricPoint : ¬ HasBesicovitchCovering StarMetricPoint := by
  intro h
  obtain ⟨K, _, hbound⟩ := isFiniteDimMetric_univ_global_of_hasBesicovitchCovering
    (E := StarMetricPoint)
  exact not_exists_global_besicovitch_bound_starMetricPoint ⟨K, hbound⟩

end BridgeAndExamples

end MeasureTheory
