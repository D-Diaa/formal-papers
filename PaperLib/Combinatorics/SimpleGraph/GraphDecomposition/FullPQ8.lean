module

public import PaperLib.Combinatorics.SimpleGraph.GraphDecomposition.Products

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full `(8; p, q)`-Decomposability, Block Decompositions, and Cyclic Orbit Lifting

This module develops the algebraic calculus for full `(8; p, q)`-decomposability of finite loopless
multigraphs (`PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8` and
`PaperLib.SimpleGraph.MultiGraph.HasFullOddPQ8`), including edge-disjoint addition, `λ`-fold
scaling, odd-plus-even multigraph lifting, wreath expansion `M ∘ K̄_t`, bipartite tensor lifting
`M × H`, tuple-based `8`-path and `8`-cycle builders, and cyclic-orbit switching lemmas for
constructing full `(8; p, q)`-decompositions from base `8`-cycles.

## Main definitions

* `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullOddPQ8`: full even and odd `(8; p, q)`-decomposability
  predicates.
* `PaperLib.SimpleGraph.MultiGraph.path8`, `PaperLib.SimpleGraph.MultiGraph.cycle8`: concrete
  tuple-based `8`-path and `8`-cycle multigraph builders.

## Main results

* `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8.add`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8.scale`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8.sum`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8.add_even_four`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullOddPQ8.add_even`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullOddPQ8.add_odd_disjoint`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullOddPQ8.scale_odd_of_even_double`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8.wreathBot`,
  `PaperLib.SimpleGraph.MultiGraph.HasFullEvenPQ8.tensorSimple_of_bipartite`: closure laws for
  full `(8; p, q)`-decomposability.
* `PaperLib.SimpleGraph.MultiGraph.path8_mult`, `PaperLib.SimpleGraph.MultiGraph.cycle8_mult`,
  `PaperLib.SimpleGraph.MultiGraph.hasFullEvenPQ8_of_cycle_chain`,
  `PaperLib.SimpleGraph.MultiGraph.hasFullEvenPQ8_of_cyclic_orbit`: multiplicity formulas and
  cyclic-orbit switching theorems.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer
  (2008), DOI `10.1007/978-1-84628-970-5`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer (1998),
  DOI `10.1007/978-1-4612-0619-4`.
* M. Tarsi, *Decomposition of a complete multigraph into simple paths: Nonbalanced handcuffed
  designs*, J. Combin. Theory Ser. A **34** (1983), 60–70, DOI `10.1016/0097-3165(83)90040-7`.
* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory Ser. B
  **81** (2001), 77–99, DOI `10.1006/jctb.2000.1996`.
* D. Bryant, D. Horsley, and W. Pettersson, *Cycle decompositions V: Complete graphs into cycles of
  arbitrary lengths*, Proc. Lond. Math. Soc. **108** (2014), 1153–1192,
  DOI `10.1112/plms/pdt051`.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

namespace MultiGraph

section FullPQ8

variable {V W : Type*}

private lemma even_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Even.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- An even-degree finite multigraph `M` is *fully `(8; p, q)`-decomposable*
(`HasFullEvenPQ8 M`) if every vertex has even degree, `8 ∣ M.edgeCount`, `3 ≤ M.edgeCount / 8`,
and for every `p, q : ℕ` with `8 * (p + q) = M.edgeCount` and `p ≠ 1`, `M` admits an
`(8; p, q)`-decomposition. -/
@[expose]
def HasFullEvenPQ8 [Fintype V] (M : MultiGraph V) : Prop :=
  (∀ v : V, Even (M.degree v)) ∧
  8 ∣ M.edgeCount ∧
  24 ≤ M.edgeCount ∧
  ∀ p q : ℕ, 8 * (p + q) = M.edgeCount → p ≠ 1 → HasPathCycleDecomp M 8 p q

theorem hasFullEvenPQ8_def [Fintype V] (M : MultiGraph V) :
    HasFullEvenPQ8 M ↔
      (∀ v : V, Even (M.degree v)) ∧
      8 ∣ M.edgeCount ∧
      24 ≤ M.edgeCount ∧
      ∀ p q : ℕ, 8 * (p + q) = M.edgeCount → p ≠ 1 → HasPathCycleDecomp M 8 p q := Iff.rfl

/-- A finite multigraph `M` with odd-degree vertices is *fully odd-`(8; p, q)`-decomposable*
(`HasFullOddPQ8 M`) if `8 ∣ M.edgeCount`, `4 * M.oddDegreeCount + 8 ≤ M.edgeCount` (so at least
two consecutive path counts `t/2` and `t/2 + 1` are achievable), and for every `p, q : ℕ` with
`8 * (p + q) = M.edgeCount` and `M.oddDegreeCount ≤ 2 * p`, `M` admits an
`(8; p, q)`-decomposition. -/
@[expose]
def HasFullOddPQ8 [Fintype V] (M : MultiGraph V) : Prop :=
  8 ∣ M.edgeCount ∧
  4 * M.oddDegreeCount + 8 ≤ M.edgeCount ∧
  ∀ p q : ℕ, 8 * (p + q) = M.edgeCount → M.oddDegreeCount ≤ 2 * p → HasPathCycleDecomp M 8 p q

theorem hasFullOddPQ8_def [Fintype V] (M : MultiGraph V) :
    HasFullOddPQ8 M ↔
      8 ∣ M.edgeCount ∧
      4 * M.oddDegreeCount + 8 ≤ M.edgeCount ∧
      ∀ p q : ℕ, 8 * (p + q) = M.edgeCount → M.oddDegreeCount ≤ 2 * p →
        HasPathCycleDecomp M 8 p q := Iff.rfl

/-- Transport of `HasFullEvenPQ8` along an embedding `f : V ↪ W`. -/
theorem HasFullEvenPQ8.mapEmb [Fintype V] [Fintype W] {M : MultiGraph V}
    (h : HasFullEvenPQ8 M) (f : V ↪ W) : HasFullEvenPQ8 (M.mapEmb f) := by
  classical
  obtain ⟨heven, hdvd, hge, hdecomp⟩ := h
  refine ⟨fun w ↦ ?_, by rwa [edgeCount_mapEmb], by rwa [edgeCount_mapEmb], fun p q hpq hp1 ↦ ?_⟩
  · by_cases hw : w ∈ Set.range f
    · obtain ⟨v, rfl⟩ := hw
      rw [degree_mapEmb_apply]
      exact heven v
    · rw [degree_mapEmb_of_not_mem f M hw]
      exact Even.zero
  · rw [edgeCount_mapEmb] at hpq
    exact (hdecomp p q hpq hp1).mapEmb f

/-- Transport of `HasFullEvenPQ8` along an equivalence `σ : V ≃ W`. -/
theorem HasFullEvenPQ8.mapEquiv [Fintype V] [Fintype W] {M : MultiGraph V}
    (h : HasFullEvenPQ8 M) (σ : V ≃ W) : HasFullEvenPQ8 (M.mapEquiv σ) := by
  rw [mapEquiv_eq_mapEmb]
  exact h.mapEmb σ.toEmbedding

/-- Transport of `HasFullOddPQ8` along an embedding `f : V ↪ W`. -/
theorem HasFullOddPQ8.mapEmb [Fintype V] [Fintype W] {M : MultiGraph V}
    (h : HasFullOddPQ8 M) (f : V ↪ W) : HasFullOddPQ8 (M.mapEmb f) := by
  classical
  have hodd : (M.mapEmb f).oddDegreeCount = M.oddDegreeCount := by
    rw [oddDegreeCount_def, oddDegreeCount_def]
    refine Finset.card_bij (fun w hw ↦ ?_) ?_ ?_ ?_
    · have hmem : w ∈ Set.range f := by
        by_contra hnot
        have hd := degree_mapEmb_of_not_mem f M hnot
        have ho := (mem_oddDegreeVerts _ _).mp hw
        rw [hd] at ho
        exact Nat.not_odd_zero ho
      exact hmem.choose
    · intro w hw
      have hmem : w ∈ Set.range f := by
        by_contra hnot
        have hd := degree_mapEmb_of_not_mem f M hnot
        have ho := (mem_oddDegreeVerts _ _).mp hw
        rw [hd] at ho
        exact Nat.not_odd_zero ho
      rw [mem_oddDegreeVerts]
      have ho := (mem_oddDegreeVerts _ _).mp hw
      rw [← hmem.choose_spec, degree_mapEmb_apply] at ho
      exact ho
    · intro w₁ hw₁ w₂ hw₂ heq
      have hmem₁ : w₁ ∈ Set.range f := by
        by_contra hnot
        have hd := degree_mapEmb_of_not_mem f M hnot
        have ho := (mem_oddDegreeVerts _ _).mp hw₁
        rw [hd] at ho
        exact Nat.not_odd_zero ho
      have hmem₂ : w₂ ∈ Set.range f := by
        by_contra hnot
        have hd := degree_mapEmb_of_not_mem f M hnot
        have ho := (mem_oddDegreeVerts _ _).mp hw₂
        rw [hd] at ho
        exact Nat.not_odd_zero ho
      rw [← hmem₁.choose_spec, ← hmem₂.choose_spec]
      exact congrArg f heq
    · intro v hv
      refine ⟨f v, ?_, ?_⟩
      · rw [mem_oddDegreeVerts, degree_mapEmb_apply]
        exact (mem_oddDegreeVerts _ _).mp hv
      · have hmem : f v ∈ Set.range f := ⟨v, rfl⟩
        exact f.injective hmem.choose_spec
  obtain ⟨hdvd, hge, hdecomp⟩ := h
  refine ⟨by rwa [edgeCount_mapEmb], by rwa [edgeCount_mapEmb, hodd], fun p q hpq hp ↦ ?_⟩
  rw [edgeCount_mapEmb] at hpq
  rw [hodd] at hp
  exact (hdecomp p q hpq hp).mapEmb f

/-- Transport of `HasFullOddPQ8` along an equivalence `σ : V ≃ W`. -/
theorem HasFullOddPQ8.mapEquiv [Fintype V] [Fintype W] {M : MultiGraph V}
    (h : HasFullOddPQ8 M) (σ : V ≃ W) : HasFullOddPQ8 (M.mapEquiv σ) := by
  rw [mapEquiv_eq_mapEmb]
  exact h.mapEmb σ.toEmbedding

/-- Arithmetic sumset lemma for even `(8; p, q)`-decompositions:
`{0, 2..e₁} + {0, 2..e₂} = {0, 2..(e₁ + e₂)}` whenever `3 ≤ e₁` and `3 ≤ e₂`. -/
theorem exists_split_ne_one {e₁ e₂ p : ℕ} (he₁ : 3 ≤ e₁) (he₂ : 3 ≤ e₂)
    (hp : p ≤ e₁ + e₂) (hp1 : p ≠ 1) :
    ∃ p₁ p₂ : ℕ, p₁ ≤ e₁ ∧ p₂ ≤ e₂ ∧ p₁ ≠ 1 ∧ p₂ ≠ 1 ∧ p₁ + p₂ = p := by
  by_cases h0 : p = 0
  · exact ⟨0, 0, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hle : p ≤ e₁
    · exact ⟨p, 0, hle, by omega, hp1, by omega, by omega⟩
    · by_cases h1 : p = e₁ + 1
      · exact ⟨e₁ - 1, 2, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨e₁, p - e₁, le_rfl, by omega, by omega, by omega, by omega⟩

/-- **Closure of `HasFullEvenPQ8` under edge-disjoint addition**. -/
theorem HasFullEvenPQ8.add [Fintype V] {M₁ M₂ : MultiGraph V}
    (h₁ : HasFullEvenPQ8 M₁) (h₂ : HasFullEvenPQ8 M₂) :
    HasFullEvenPQ8 (M₁ + M₂) := by
  obtain ⟨heven₁, ⟨e₁, he₁⟩, hge₁, hd₁⟩ := h₁
  obtain ⟨heven₂, ⟨e₂, he₂⟩, hge₂, hd₂⟩ := h₂
  refine ⟨fun v ↦ by rw [degree_add]; exact (heven₁ v).add (heven₂ v),
    ⟨e₁ + e₂, by rw [edgeCount_add, he₁, he₂]; ring⟩,
    by rw [edgeCount_add]; omega, fun p q hpq hp1 ↦ ?_⟩
  rw [edgeCount_add, he₁, he₂] at hpq
  have hp_le : p ≤ e₁ + e₂ := by omega
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁1, hp₂1, hpsum⟩ :=
    exists_split_ne_one (by omega : 3 ≤ e₁) (by omega : 3 ≤ e₂) hp_le hp1
  have h1 := hd₁ p₁ (e₁ - p₁) (by rw [he₁]; omega) hp₁1
  have h2 := hd₂ p₂ (e₂ - p₂) (by rw [he₂]; omega) hp₂1
  have hq : (e₁ - p₁) + (e₂ - p₂) = q := by omega
  rw [← hpsum, ← hq]
  exact h1.add h2

/-- **Closure of `HasFullEvenPQ8` under positive `λ`-fold scaling**. -/
theorem HasFullEvenPQ8.scale [Fintype V] {M : MultiGraph V} (h : HasFullEvenPQ8 M)
    {k : ℕ} (hk : 1 ≤ k) : HasFullEvenPQ8 (M.scale k) := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : M.scale 1 = M := by ext e; simp
      rwa [h1]
    | succ m =>
      have hs : M.scale (m + 2) = M.scale (m + 1) + M := by
        ext e; change (m + 2) * M.mult e = (m + 1) * M.mult e + M.mult e; ring
      rw [hs]
      exact (ih (by omega)).add h

/-- **Closure of `HasFullEvenPQ8` under nonempty finite sums**. -/
theorem HasFullEvenPQ8.sum [Fintype V] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → MultiGraph V} (hf : ∀ i ∈ s, HasFullEvenPQ8 (f i)) :
    HasFullEvenPQ8 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hse : s.Nonempty
    · exact (hf a (Finset.mem_insert_self a s)).add
        (ih hse (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse, Finset.sum_empty, add_zero]
      exact hf a (Finset.mem_insert_self a s)

/-- Adding an even-degree multigraph whose achievable path counts include `{0, 2, 4}` (for
instance `P_2 × C_8`) to a `HasFullEvenPQ8` multigraph preserves `HasFullEvenPQ8`. -/
theorem HasFullEvenPQ8.add_even_four [Fintype V] {M₁ M₂ : MultiGraph V}
    (h₁ : HasFullEvenPQ8 M₁)
    (heven₂ : ∀ v : V, Even (M₂.degree v))
    (he₂ : M₂.edgeCount = 32)
    (h0 : HasPathCycleDecomp M₂ 8 0 4)
    (h2 : HasPathCycleDecomp M₂ 8 2 2)
    (h4 : HasPathCycleDecomp M₂ 8 4 0) :
    HasFullEvenPQ8 (M₁ + M₂) := by
  obtain ⟨heven₁, ⟨e₁, he₁⟩, hge₁, hd₁⟩ := h₁
  refine ⟨fun v ↦ by rw [degree_add]; exact (heven₁ v).add (heven₂ v),
    ⟨e₁ + 4, by rw [edgeCount_add, he₁, he₂]; ring⟩,
    by rw [edgeCount_add]; omega, fun p q hpq hp1 ↦ ?_⟩
  rw [edgeCount_add, he₁, he₂] at hpq
  by_cases hle : p ≤ e₁
  · have hq : e₁ - p + 4 = q := by omega
    have h1 := hd₁ p (e₁ - p) (by rw [he₁]; omega) hp1
    simpa [hq] using h1.add h0
  · by_cases hle2 : p ≤ e₁ + 2
    · have hp1' : p - 2 ≠ 1 := by omega
      have h1 := hd₁ (p - 2) (e₁ - (p - 2)) (by rw [he₁]; omega) hp1'
      have hpa : p - 2 + 2 = p := by omega
      have hqa : e₁ - (p - 2) + 2 = q := by omega
      rw [← hpa, ← hqa]
      exact h1.add h2
    · have hp1' : p - 4 ≠ 1 := by omega
      have h1 := hd₁ (p - 4) (e₁ - (p - 4)) (by rw [he₁]; omega) hp1'
      have hpa : p - 4 + 4 = p := by omega
      have hqa : e₁ - (p - 4) + 0 = q := by omega
      rw [← hpa, ← hqa]
      exact h1.add h4

/-- **Adding an even `HasFullEvenPQ8` multigraph to a `HasFullOddPQ8` multigraph preserves
`HasFullOddPQ8`** (and preserves `oddDegreeCount`). -/
theorem HasFullOddPQ8.add_even [Fintype V] {M₁ M₂ : MultiGraph V}
    (h₁ : HasFullOddPQ8 M₁) (h₂ : HasFullEvenPQ8 M₂) :
    HasFullOddPQ8 (M₁ + M₂) := by
  obtain ⟨⟨e₁, he₁⟩, hge₁, hd₁⟩ := h₁
  obtain ⟨heven₂, ⟨e₂, he₂⟩, hge₂, hd₂⟩ := h₂
  have hodd : (M₁ + M₂).oddDegreeCount = M₁.oddDegreeCount :=
    oddDegreeCount_add_of_even_right M₁ M₂ heven₂
  refine ⟨⟨e₁ + e₂, by rw [edgeCount_add, he₁, he₂]; ring⟩,
    by rw [edgeCount_add, hodd]; omega, fun p q hpq hp ↦ ?_⟩
  rw [edgeCount_add, he₁, he₂] at hpq
  rw [hodd] at hp
  by_cases hle : p ≤ e₁
  · have h1 := hd₁ p (e₁ - p) (by rw [he₁]; omega) hp
    have h2 := hd₂ 0 e₂ (by rw [he₂]; omega) (by omega)
    have hpa : p + 0 = p := by omega
    have hqa : e₁ - p + e₂ = q := by omega
    rw [← hpa, ← hqa]
    exact h1.add h2
  · by_cases h1 : p = e₁ + 1
    · have hp_ge : M₁.oddDegreeCount ≤ 2 * (e₁ - 1) := by omega
      have h1d := hd₁ (e₁ - 1) 1 (by rw [he₁]; omega) hp_ge
      have h2d := hd₂ 2 (e₂ - 2) (by rw [he₂]; omega) (by omega)
      have hpa : (e₁ - 1) + 2 = p := by omega
      have hqa : 1 + (e₂ - 2) = q := by omega
      rw [← hpa, ← hqa]
      exact h1d.add h2d
    · have hp_ge : M₁.oddDegreeCount ≤ 2 * e₁ := by omega
      have h1d := hd₁ e₁ 0 (by rw [he₁]; omega) hp_ge
      have h2d := hd₂ (p - e₁) (e₂ - (p - e₁)) (by rw [he₂]; omega) (by omega)
      have hpa : e₁ + (p - e₁) = p := by omega
      have hqa : 0 + (e₂ - (p - e₁)) = q := by omega
      rw [← hpa, ← hqa]
      exact h1d.add h2d

private lemma even_oddDegreeCount [Fintype V] (M : MultiGraph V) :
    Even M.oddDegreeCount := by
  have hsum := sum_degree_eq_two_mul_edgeCount M
  have hpar : Even (∑ v : V, M.degree v) := ⟨M.edgeCount, by omega⟩
  have hodd : M.oddDegreeVerts = Finset.univ.filter (fun v ↦ Odd (M.degree v)) := by
    ext v; simp [mem_oddDegreeVerts]
  have hsplit : ∑ v : V, M.degree v =
      (∑ v ∈ M.oddDegreeVerts, M.degree v) +
      (∑ v ∈ Finset.univ.filter (fun v ↦ ¬ Odd (M.degree v)), M.degree v) := by
    rw [hodd]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ Odd (M.degree v)) _).symm
  have hev2 : Even (∑ v ∈ Finset.univ.filter (fun v ↦ ¬ Odd (M.degree v)), M.degree v) :=
    even_sum_nat _ _ fun v hv ↦ Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hv).2
  have hev1 : Even (∑ v ∈ M.oddDegreeVerts, M.degree v) := by
    rw [hsplit] at hpar
    exact (Nat.even_add.mp hpar).mpr hev2
  have hmod : (∑ v ∈ M.oddDegreeVerts, M.degree v) % 2 = M.oddDegreeVerts.card % 2 := by
    have : ∀ s : Finset V, (∀ v ∈ s, M.degree v % 2 = 1) →
        (∑ v ∈ s, M.degree v) % 2 = s.card % 2 := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro h
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 := h a (Finset.mem_insert_self a s)
        have h2 := ih (fun v hv ↦ h v (Finset.mem_insert_of_mem hv))
        omega
    exact this M.oddDegreeVerts fun v hv ↦ Nat.odd_iff.mp ((mem_oddDegreeVerts M v).mp hv)
  rw [oddDegreeCount_def, Nat.even_iff]
  rw [Nat.even_iff] at hev1
  omega

/-- **Adding two `HasFullOddPQ8` multigraphs with disjoint odd-degree vertex sets preserves
`HasFullOddPQ8`**. -/
theorem HasFullOddPQ8.add_odd_disjoint [Fintype V] {M₁ M₂ : MultiGraph V}
    (h₁ : HasFullOddPQ8 M₁) (h₂ : HasFullOddPQ8 M₂)
    (hdisj : Disjoint M₁.oddDegreeVerts M₂.oddDegreeVerts) :
    HasFullOddPQ8 (M₁ + M₂) := by
  classical
  have hodd_set : (M₁ + M₂).oddDegreeVerts = M₁.oddDegreeVerts ∪ M₂.oddDegreeVerts := by
    ext v
    rw [mem_oddDegreeVerts, degree_add, Finset.mem_union, mem_oddDegreeVerts, mem_oddDegreeVerts]
    constructor
    · intro h
      by_cases h1 : Odd (M₁.degree v)
      · exact Or.inl h1
      · right
        have he1 : Even (M₁.degree v) := Nat.not_odd_iff_even.mp h1
        by_contra hn
        have he2 : Even (M₂.degree v) := Nat.not_odd_iff_even.mp hn
        exact (Nat.not_odd_iff_even.mpr (he1.add he2)) h
    · rintro (h1 | h2)
      · have hnot2 : ¬ Odd (M₂.degree v) := fun hc ↦
          Finset.disjoint_left.mp hdisj ((mem_oddDegreeVerts M₁ v).mpr h1)
            ((mem_oddDegreeVerts M₂ v).mpr hc)
        exact h1.add_even (Nat.not_odd_iff_even.mp hnot2)
      · have hnot1 : ¬ Odd (M₁.degree v) := fun hc ↦
          Finset.disjoint_left.mp hdisj ((mem_oddDegreeVerts M₁ v).mpr hc)
            ((mem_oddDegreeVerts M₂ v).mpr h2)
        exact (Nat.not_odd_iff_even.mp hnot1).add_odd h2
  have hodd_card : (M₁ + M₂).oddDegreeCount = M₁.oddDegreeCount + M₂.oddDegreeCount := by
    rw [oddDegreeCount_def, oddDegreeCount_def, oddDegreeCount_def, hodd_set,
      Finset.card_union_of_disjoint hdisj]
  obtain ⟨a₁, ha₁⟩ := even_oddDegreeCount M₁
  obtain ⟨a₂, ha₂⟩ := even_oddDegreeCount M₂
  obtain ⟨⟨e₁, he₁⟩, hge₁, hd₁⟩ := h₁
  obtain ⟨⟨e₂, he₂⟩, hge₂, hd₂⟩ := h₂
  refine ⟨⟨e₁ + e₂, by rw [edgeCount_add, he₁, he₂]; ring⟩,
    by rw [edgeCount_add, hodd_card]; omega, fun p q hpq hp ↦ ?_⟩
  rw [edgeCount_add, he₁, he₂] at hpq
  rw [hodd_card, ha₁, ha₂] at hp
  let p₁ := min e₁ (p - a₂)
  let p₂ := p - p₁
  have hp₁_ge : M₁.oddDegreeCount ≤ 2 * p₁ := by omega
  have hp₂_ge : M₂.oddDegreeCount ≤ 2 * p₂ := by omega
  have h1d := hd₁ p₁ (e₁ - p₁) (by rw [he₁]; omega) hp₁_ge
  have h2d := hd₂ p₂ (e₂ - p₂) (by rw [he₂]; omega) hp₂_ge
  have hpa : p₁ + p₂ = p := by omega
  have hqa : (e₁ - p₁) + (e₂ - p₂) = q := by omega
  rw [← hpa, ← hqa]
  exact h1d.add h2d

/-- **Odd-multiplicity lifting**: if `M` satisfies `HasFullOddPQ8 M` and `M.scale 2` satisfies
`HasFullEvenPQ8 (M.scale 2)`, then `M.scale (2 * k + 1)` satisfies `HasFullOddPQ8` for all
`k : ℕ`. -/
theorem HasFullOddPQ8.scale_odd_of_even_double [Fintype V] {M : MultiGraph V}
    (h₁ : HasFullOddPQ8 M) (h₂ : HasFullEvenPQ8 (M.scale 2)) (k : ℕ) :
    HasFullOddPQ8 (M.scale (2 * k + 1)) := by
  cases k with
  | zero =>
    have h0 : M.scale 1 = M := by ext e; simp
    simpa [h0] using h₁
  | succ m =>
    have hsplit : M.scale (2 * (m + 1) + 1) = M + (M.scale 2).scale (m + 1) := by
      ext e
      change (2 * (m + 1) + 1) * M.mult e = M.mult e + (m + 1) * (2 * M.mult e)
      ring
    rw [hsplit]
    exact h₁.add_even (h₂.scale (by omega))

/-- **Bipartite tensor-product lifting (`LEM0C8P8` for bipartite graphs)**: if `M` is a bipartite
multigraph satisfying `HasFullEvenPQ8 M`, and `H` is any finite simple graph with at least one
edge, then `M.tensorSimple H` satisfies `HasFullEvenPQ8`. -/
theorem HasFullEvenPQ8.tensorSimple_of_bipartite [Fintype V] [Fintype W] {M : MultiGraph V}
    (hM : HasFullEvenPQ8 M) (c : V → Bool)
    (hc : ∀ u v : V, M.mult s(u, v) ≠ 0 → c u ≠ c v)
    (H : SimpleGraph W) [Fintype H.edgeSet] (hH : 0 < H.edgeFinset.card) :
    HasFullEvenPQ8 (M.tensorSimple H) := by
  classical
  have htop2 : HasFullEvenPQ8 (M.tensorSimple (⊤ : SimpleGraph (Fin 2))) := by
    obtain ⟨e₀, e₁, heq⟩ := tensorSimple_topFinTwo_of_bipartite c hc
    rw [heq]
    exact (hM.mapEmb e₀).add (hM.mapEmb e₁)
  have hdecomp : ∀ (s : Finset (Sym2 W)), s.Nonempty → (∀ e ∈ s, e ∈ H.edgeSet) →
      ∃ M' : MultiGraph (V × W),
        (∀ x y : V × W, M'.mult s(x, y) =
          if s(x.2, y.2) ∈ s then M.mult s(x.1, y.1) else 0) ∧
        HasFullEvenPQ8 M' := by
    intro s
    induction s using Finset.induction with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert e s he ih =>
      intro _ hs
      have heH : e ∈ H.edgeSet := hs e (Finset.mem_insert_self e s)
      induction e using Sym2.ind with
      | _ w₁ w₂ =>
        have hne : w₁ ≠ w₂ := H.ne_of_adj ((SimpleGraph.mem_edgeSet (G := H)).mp heH)
        let f : Fin 2 ↪ W := ⟨fun i ↦ if i = 0 then w₁ else w₂, by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
        let emb : V × Fin 2 ↪ V × W := (Function.Embedding.refl V).prodMap f
        let M₂ : MultiGraph (V × W) :=
          (M.tensorSimple (⊤ : SimpleGraph (Fin 2))).mapEmb emb
        have hM₂ : ∀ x y : V × W, M₂.mult s(x, y) =
            if s(x.2, y.2) = s(w₁, w₂) then M.mult s(x.1, y.1) else 0 := by
          intro ⟨u₁, a⟩ ⟨u₂, b⟩
          by_cases hpair : s(a, b) = s(w₁, w₂)
          · simp only [hpair, ↓reduceIte]
            rw [Sym2.eq, Sym2.rel_iff'] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hp : s((u₁, w₁), (u₂, w₂)) =
                  s((u₁, (0 : Fin 2)), (u₂, (1 : Fin 2))).map emb := rfl
              rw [hp, mapEmb_mult_map, tensorSimple_mult_pair]; simp
            · have hp : s((u₁, w₂), (u₂, w₁)) =
                  s((u₁, (1 : Fin 2)), (u₂, (0 : Fin 2))).map emb := rfl
              rw [hp, mapEmb_mult_map, tensorSimple_mult_pair]; simp
          · simp only [hpair, ↓reduceIte]
            by_cases hmem : ∃ r : Sym2 (V × Fin 2), r.map emb = s((u₁, a), (u₂, b))
            · obtain ⟨r, hr⟩ := hmem
              rw [← hr, mapEmb_mult_map]
              induction r using Sym2.ind with
              | _ p₁ p₂ =>
                rcases p₁ with ⟨v₁, i₁⟩; rcases p₂ with ⟨v₂, i₂⟩
                rw [tensorSimple_mult_pair]
                rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hr
                cases hr with
                | inl h =>
                  have ha : f i₁ = a := (Prod.mk.inj (Prod.mk.inj h).1).2
                  have hb : f i₂ = b := (Prod.mk.inj (Prod.mk.inj h).2).2
                  fin_cases i₁ <;> fin_cases i₂
                  · simp
                  · exfalso; apply hpair; rw [← ha, ← hb]; rfl
                  · exfalso; apply hpair; rw [← ha, ← hb, Sym2.eq_swap]; rfl
                  · simp
                | inr h =>
                  have ha : f i₁ = b := (Prod.mk.inj (Prod.mk.inj h).1).2
                  have hb : f i₂ = a := (Prod.mk.inj (Prod.mk.inj h).2).2
                  fin_cases i₁ <;> fin_cases i₂
                  · simp
                  · exfalso; apply hpair; rw [← hb, ← ha, Sym2.eq_swap]; rfl
                  · exfalso; apply hpair; rw [← hb, ← ha]; rfl
                  · simp
            · exact mapEmb_mult_of_not_mem emb _ hmem
        have hfull₂ : HasFullEvenPQ8 M₂ := htop2.mapEmb emb
        by_cases hse : s.Nonempty
        · obtain ⟨M₁, hM₁, hfull₁⟩ := ih hse (fun a ha ↦ hs a (Finset.mem_insert_of_mem ha))
          refine ⟨M₁ + M₂, fun x y ↦ ?_, hfull₁.add hfull₂⟩
          rw [add_mult, hM₁, hM₂]
          by_cases hxy : s(x.2, y.2) = s(w₁, w₂)
          · rw [hxy]; simp [he]
          · simp [hxy]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
          refine ⟨M₂, fun x y ↦ ?_, hfull₂⟩
          simp [hM₂]
  obtain ⟨M', hM', hfull'⟩ := hdecomp H.edgeFinset (Finset.card_pos.mp hH)
    (fun e he ↦ SimpleGraph.mem_edgeFinset.mp he)
  have heq : M' = M.tensorSimple H := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [hM', tensorSimple_mult_pair]
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rwa [← heq]

/-- **Wreath-product expansion lemma (`LEM00C8P8`)**: if `M` satisfies `HasFullEvenPQ8 M` and
`1 ≤ t`, then `M.wreathBot t` satisfies `HasFullEvenPQ8`. -/
theorem HasFullEvenPQ8.wreathBot [Fintype V] {M : MultiGraph V} (hM : HasFullEvenPQ8 M)
    {t : ℕ} (ht : 1 ≤ t) : HasFullEvenPQ8 (M.wreathBot t) := by
  classical
  let embDiag (i : Fin t) : V ↪ V × Fin t := ⟨fun v ↦ (v, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let Mdiag : MultiGraph (V × Fin t) := ∑ i : Fin t, M.mapEmb (embDiag i)
  let Mcross : MultiGraph (V × Fin t) := M.tensorSimple (⊤ : SimpleGraph (Fin t))
  have hsplit : M.wreathBot t = Mdiag + Mcross := by
    ext p
    induction p using Sym2.ind with
    | _ x y =>
      rcases x with ⟨u, i⟩
      rcases y with ⟨v, j⟩
      rw [add_mult, wreathBot_mult_pair, tensorSimple_mult_pair]
      simp only [SimpleGraph.top_adj, Mdiag, sum_mult]
      by_cases hij : i = j
      · subst hij
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single i]
        · exact (mapEmb_mult_pair_apply (embDiag i) M u v).symm
        · intro k _ hki
          apply mapEmb_mult_of_not_mem
          rintro ⟨q, hq⟩
          induction q using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hq
            cases hq with
            | inl h => exact hki (Prod.mk.inj (Prod.mk.inj h).1).2
            | inr h => exact hki (Prod.mk.inj (Prod.mk.inj h).1).2
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
        have hzero : (∑ k : Fin t, (M.mapEmb (embDiag k)).mult s((u, i), (v, j))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          apply mapEmb_mult_of_not_mem
          rintro ⟨q, hq⟩
          induction q using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hq
            cases hq with
            | inl h =>
              have h1 : k = i := (Prod.mk.inj (Prod.mk.inj h).1).2
              have h2 : k = j := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact hij (h1.symm.trans h2)
            | inr h =>
              have h1 : k = j := (Prod.mk.inj (Prod.mk.inj h).1).2
              have h2 : k = i := (Prod.mk.inj (Prod.mk.inj h).2).2
              exact hij (h2.symm.trans h1)
        rw [hzero, zero_add]
  have hdiag_full : HasFullEvenPQ8 Mdiag :=
    HasFullEvenPQ8.sum (Finset.univ_nonempty_iff.mpr ⟨⟨0, ht⟩⟩)
      fun i _ ↦ hM.mapEmb (embDiag i)
  cases t with
  | zero => omega
  | succ t' =>
    cases t' with
    | zero =>
      have hcross0 : Mcross = 0 := by
        ext p
        induction p using Sym2.ind with
        | _ x y =>
          rw [tensorSimple_mult_pair, zero_mult]
          have : x.2 = y.2 := Fin.ext (by have := x.2.isLt; have := y.2.isLt; omega)
          simp [this]
      rw [hsplit, hcross0, add_zero]
      exact hdiag_full
    | succ m =>
      obtain ⟨hevenM, ⟨e, he⟩, hgeM, hdM⟩ := hM
      have hdiag_e : Mdiag.edgeCount = (m + 2) * (8 * e) := by
        simp only [Mdiag, edgeCount_sum, edgeCount_mapEmb, he, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have hcross_deg : ∀ v : V × Fin (m + 2), Even (Mcross.degree v) := by
        intro ⟨u, i⟩
        rw [degree_def]
        have h1 : (∑ w : V × Fin (m + 2), Mcross.mult s((u, i), w)) =
            (∑ _ ∈ Finset.univ.erase i, ∑ v : V, M.mult s(u, v)) := by
          rw [Fintype.sum_prod_type_right]
          have : ∀ j : Fin (m + 2),
              (∑ v : V, Mcross.mult s((u, i), (v, j))) =
                if i ≠ j then ∑ v : V, M.mult s(u, v) else 0 := by
            intro j
            simp only [Mcross, tensorSimple_mult_pair, SimpleGraph.top_adj]
            split_ifs <;> simp
          simp_rw [this]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1
          ext j
          simp [ne_comm]
        rw [h1]
        exact even_sum_nat _ _ fun _ _ ↦ by simpa [degree_def] using hevenM u
      have hcross_any : ∀ (s : Finset (Sym2 (Fin (m + 2)))),
          (∀ p ∈ s, ¬ p.IsDiag) →
          ∃ Ms : MultiGraph (V × Fin (m + 2)),
            (∀ x y : V × Fin (m + 2), Ms.mult s(x, y) =
              if s(x.2, y.2) ∈ s then M.mult s(x.1, y.1) else 0) ∧
            Ms.edgeCount = 2 * s.card * (8 * e) ∧
            (∀ a b : ℕ, a + b = s.card * e → a ≠ 1 →
              HasPathCycleDecomp Ms 8 (2 * a) (2 * b)) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro _
          refine ⟨0, fun _ _ ↦ by simp, by simp, fun a b hab _ ↦ ?_⟩
          simp only [Finset.card_empty, zero_mul] at hab
          have ha : a = 0 := by omega
          have hb : b = 0 := by omega
          subst ha; subst hb
          simpa using hasPathCycleDecomp_zero 8
        | insert p s hp ih =>
          intro hs
          obtain ⟨Ms, hMs, hMe, hMd⟩ := ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
          have hpnd : ¬ p.IsDiag := hs p (Finset.mem_insert_self p s)
          induction p using Sym2.ind with
          | _ w₁ w₂ =>
            have hne : w₁ ≠ w₂ := by
              intro h; subst h; exact hpnd (Sym2.mk_isDiag_iff.mpr rfl)
            let f : Fin 2 ↪ Fin (m + 2) := ⟨fun i ↦ if i = 0 then w₁ else w₂, by
              intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
            let emb : V × Fin 2 ↪ V × Fin (m + 2) := (Function.Embedding.refl V).prodMap f
            let M₂ : MultiGraph (V × Fin (m + 2)) :=
              (M.tensorSimple (⊤ : SimpleGraph (Fin 2))).mapEmb emb
            have hM₂ : ∀ x y : V × Fin (m + 2), M₂.mult s(x, y) =
                if s(x.2, y.2) = s(w₁, w₂) then M.mult s(x.1, y.1) else 0 := by
              intro ⟨u₁, a⟩ ⟨u₂, b⟩
              by_cases hpair : s(a, b) = s(w₁, w₂)
              · simp only [hpair, ↓reduceIte]
                rw [Sym2.eq, Sym2.rel_iff'] at hpair
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · have hq : s((u₁, w₁), (u₂, w₂)) =
                      s((u₁, (0 : Fin 2)), (u₂, (1 : Fin 2))).map emb := rfl
                  rw [hq, mapEmb_mult_map, tensorSimple_mult_pair]; simp
                · have hq : s((u₁, w₂), (u₂, w₁)) =
                      s((u₁, (1 : Fin 2)), (u₂, (0 : Fin 2))).map emb := rfl
                  rw [hq, mapEmb_mult_map, tensorSimple_mult_pair]; simp
              · simp only [hpair, ↓reduceIte]
                by_cases hmem : ∃ r : Sym2 (V × Fin 2), r.map emb = s((u₁, a), (u₂, b))
                · obtain ⟨r, hr⟩ := hmem
                  rw [← hr, mapEmb_mult_map]
                  induction r using Sym2.ind with
                  | _ p₁ p₂ =>
                    rcases p₁ with ⟨v₁, i₁⟩; rcases p₂ with ⟨v₂, i₂⟩
                    rw [tensorSimple_mult_pair]
                    rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hr
                    cases hr with
                    | inl h =>
                      have ha : f i₁ = a := (Prod.mk.inj (Prod.mk.inj h).1).2
                      have hb : f i₂ = b := (Prod.mk.inj (Prod.mk.inj h).2).2
                      fin_cases i₁ <;> fin_cases i₂
                      · simp
                      · exfalso; apply hpair; rw [← ha, ← hb]; rfl
                      · exfalso; apply hpair; rw [← ha, ← hb, Sym2.eq_swap]; rfl
                      · simp
                    | inr h =>
                      have ha : f i₁ = b := (Prod.mk.inj (Prod.mk.inj h).1).2
                      have hb : f i₂ = a := (Prod.mk.inj (Prod.mk.inj h).2).2
                      fin_cases i₁ <;> fin_cases i₂
                      · simp
                      · exfalso; apply hpair; rw [← hb, ← ha, Sym2.eq_swap]; rfl
                      · exfalso; apply hpair; rw [← hb, ← ha]; rfl
                      · simp
                · exact mapEmb_mult_of_not_mem emb _ hmem
            have hM₂_decomp : ∀ a b : ℕ, a + b = e → a ≠ 1 →
                HasPathCycleDecomp M₂ 8 (2 * a) (2 * b) := fun a b hab ha1 ↦
              ((hdM a b (by rw [he]; omega) ha1).tensorSimple_topFinTwo (by decide)).mapEmb emb
            have hM₂_edge : M₂.edgeCount = 2 * (8 * e) := by
              have hd0 := hM₂_decomp 0 e (by omega) (by omega)
              have := hd0.edgeCount_eq
              omega
            refine ⟨Ms + M₂, fun x y ↦ ?_, ?_, fun a b hab ha1 ↦ ?_⟩
            · rw [add_mult, hMs, hM₂]
              by_cases hxy : s(x.2, y.2) = s(w₁, w₂)
              · rw [hxy]; simp [hp]
              · simp [hxy]
            · rw [edgeCount_add, hMe, hM₂_edge, Finset.card_insert_of_notMem hp]; ring
            · rw [Finset.card_insert_of_notMem hp] at hab
              have hab' : a + b = s.card * e + e := by
                have : (s.card + 1) * e = s.card * e + e := by ring
                omega
              by_cases hs0 : s.card = 0
              · rw [hs0, zero_mul, zero_add] at hab'
                have hMs0 : Ms = 0 := by
                  ext q
                  induction q using Sym2.ind with
                  | _ x y =>
                    rw [hMs, zero_mult, Finset.card_eq_zero.mp hs0]
                    simp
                rw [hMs0, zero_add]
                exact hM₂_decomp a b hab' ha1
              · have hge_s : 3 ≤ s.card * e := by
                  have : 1 ≤ s.card := by omega
                  have : 3 ≤ e := by omega
                  nlinarith
                obtain ⟨a₁, a₂, ha₁_le, ha₂_le, ha₁1, ha₂1, hasum⟩ :=
                  exists_split_ne_one hge_s (by omega : 3 ≤ e)
                    (by omega : a ≤ s.card * e + e) ha1
                have h1 := hMd a₁ (s.card * e - a₁) (by omega) ha₁1
                have h2 := hM₂_decomp a₂ (e - a₂) (by omega) ha₂1
                have hpa : 2 * a₁ + 2 * a₂ = 2 * a := by omega
                have hqa : 2 * (s.card * e - a₁) + 2 * (e - a₂) = 2 * b := by omega
                rw [← hpa, ← hqa]
                exact h1.add h2
      obtain ⟨M', hM', hM'e, hM'd⟩ := hcross_any (⊤ : SimpleGraph (Fin (m + 2))).edgeFinset
        (fun p hp ↦ (⊤ : SimpleGraph (Fin (m + 2))).not_isDiag_of_mem_edgeSet
          (SimpleGraph.mem_edgeFinset.mp hp))
      have hM'eq : M' = Mcross := by
        ext q
        induction q using Sym2.ind with
        | _ x y =>
          rw [hM', tensorSimple_mult_pair]
          simp
      rw [hM'eq] at hM'e hM'd
      have : 3 ≤ e := by omega
      have hE₁ : 6 ≤ (m + 2) * e := by nlinarith
      have hKcard : 1 ≤ (⊤ : SimpleGraph (Fin (m + 2))).edgeFinset.card := by
        exact Finset.card_pos.mpr ⟨s((0 : Fin (m + 2)), (1 : Fin (m + 2))), by simp⟩
      have hE₂ : 3 ≤ (⊤ : SimpleGraph (Fin (m + 2))).edgeFinset.card * e := by nlinarith
      set E₁ := (m + 2) * e with hE₁_def
      set E₂ := (⊤ : SimpleGraph (Fin (m + 2))).edgeFinset.card * e with hE₂_def
      have hdiag_e8 : Mdiag.edgeCount = 8 * E₁ := by rw [hdiag_e, hE₁_def]; ring
      have hM'e8 : Mcross.edgeCount = 8 * (2 * E₂) := by rw [hM'e, hE₂_def]; ring
      rw [hsplit]
      obtain ⟨hevenD, _, _, hdD⟩ := hdiag_full
      refine ⟨fun v ↦ by rw [degree_add]; exact (hevenD v).add (hcross_deg v),
        ⟨E₁ + 2 * E₂, by rw [edgeCount_add, hdiag_e8, hM'e8]; ring⟩,
        by rw [edgeCount_add, hdiag_e8, hM'e8]; omega, fun p q hpq hp1 ↦ ?_⟩
      rw [edgeCount_add, hdiag_e8, hM'e8] at hpq
      by_cases hle : p ≤ E₁
      · have h1 := hdD p (E₁ - p) (by rw [hdiag_e8]; omega) hp1
        have h2 := hM'd 0 E₂ (by omega) (by omega)
        have hpa : p + 2 * 0 = p := by omega
        have hqa : E₁ - p + 2 * E₂ = q := by omega
        rw [← hpa, ← hqa]
        exact h1.add h2
      · by_cases hcap : E₂ ≤ (p - 2) / 2
        · have : 2 ≤ E₂ := by omega
          have hp₁_ge : 2 ≤ p - 2 * E₂ := by omega
          have hp₁_le : p - 2 * E₂ ≤ E₁ := by omega
          have h1 := hdD (p - 2 * E₂) (E₁ - (p - 2 * E₂)) (by rw [hdiag_e8]; omega) (by omega)
          have h2 := hM'd E₂ 0 (by omega) (by omega)
          have hpa : (p - 2 * E₂) + 2 * E₂ = p := by omega
          have hqa : (E₁ - (p - 2 * E₂)) + 2 * 0 = q := by omega
          rw [← hpa, ← hqa]
          exact h1.add h2
        · let a := (p - 2) / 2
          have : a = (p - 2) / 2 := rfl
          have ha_ge : 2 ≤ a := by omega
          have : a ≤ E₂ := by omega
          have hp₁_ge : 2 ≤ p - 2 * a := by omega
          have hp₁_le : p - 2 * a ≤ E₁ := by omega
          have h1 := hdD (p - 2 * a) (E₁ - (p - 2 * a)) (by rw [hdiag_e8]; omega) (by omega)
          have h2 := hM'd a (E₂ - a) (by omega) (by omega)
          have hpa : (p - 2 * a) + 2 * a = p := by omega
          have hqa : (E₁ - (p - 2 * a)) + 2 * (E₂ - a) = q := by omega
          rw [← hpa, ← hqa]
          exact h1.add h2

end FullPQ8

/-! ### 2. Tuple-Based Path/Cycle Builders and Cyclic-Orbit Switching -/

section ConcreteBuilders

variable {V : Type*}

/-- The `MultiGraph V` of a simple `8`-path given by a `9`-tuple of distinct vertices
`v : Fin 9 → V` (with proof `hv : Function.Injective v`). -/
noncomputable def path8 (v : Fin 9 → V) (hv : Function.Injective v) : MultiGraph V :=
  (pathMultiGraph 8).mapEmb ⟨v, hv⟩

theorem isPathCopy_path8 (v : Fin 9 → V) (hv : Function.Injective v) :
    IsPathCopy 8 (path8 v hv) :=
  ⟨⟨v, hv⟩, rfl⟩

@[simp]
theorem edgeCount_path8 [Fintype V] (v : Fin 9 → V) (hv : Function.Injective v) :
    (path8 v hv).edgeCount = 8 :=
  (isPathCopy_path8 v hv).edgeCount_eq

/-- The `MultiGraph V` of a simple `8`-cycle given by an `8`-tuple of distinct vertices
`v : Fin 8 → V` (with proof `hv : Function.Injective v`). -/
noncomputable def cycle8 (v : Fin 8 → V) (hv : Function.Injective v) : MultiGraph V :=
  (cycleMultiGraph 8).mapEmb ⟨v, hv⟩

theorem isCycleCopy_cycle8 (v : Fin 8 → V) (hv : Function.Injective v) :
    IsCycleCopy 8 (cycle8 v hv) :=
  ⟨by decide, ⟨v, hv⟩, rfl⟩

@[simp]
theorem edgeCount_cycle8 [Fintype V] (v : Fin 8 → V) (hv : Function.Injective v) :
    (cycle8 v hv).edgeCount = 8 :=
  (isCycleCopy_cycle8 v hv).edgeCount_eq

/-- Explicit edge multiplicity formula for `path8`: counts the `8` consecutive edges
`s(v i, v (i + 1))` for `i : Fin 8`. -/
theorem path8_mult [DecidableEq V] (v : Fin 9 → V) (hv : Function.Injective v) (e : Sym2 V) :
    (path8 v hv).mult e =
      ∑ i : Fin 8, if e = s(v i.castSucc, v i.succ) then 1 else 0 := by
  classical
  let emb : Fin 9 ↪ V := ⟨v, hv⟩
  have h1 : ∀ i j : Fin 8, s(v i.castSucc, v i.succ) = s(v j.castSucc, v j.succ) → i = j := by
    intro i j hij
    rw [Sym2.eq, Sym2.rel_iff'] at hij
    cases hij with
    | inl h =>
      exact Fin.ext (by have := congrArg Fin.val (hv (Prod.mk.inj h).1); simpa using this)
    | inr h =>
      have ha := congrArg Fin.val (hv (Prod.mk.inj h).1)
      have hb := congrArg Fin.val (hv (Prod.mk.inj h).2)
      simp at ha hb
      omega
  by_cases he : ∃ i : Fin 8, e = s(v i.castSucc, v i.succ)
  · obtain ⟨i, rfl⟩ := he
    have hlhs : (path8 v hv).mult s(v i.castSucc, v i.succ) = 1 := by
      change ((pathMultiGraph 8).mapEmb emb).mult s(emb i.castSucc, emb i.succ) = 1
      rw [mapEmb_mult_pair_apply, pathMultiGraph_def, ofSimpleGraph_mult_pair]
      have hadj : (pathGraph 9).Adj i.castSucc i.succ := by
        rw [pathGraph_adj]; left; simp
      simp [hadj]
    rw [hlhs, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro h; exact hji (h1 i j h).symm
    · intro h; exact absurd (Finset.mem_univ i) h
  · have hlhs : (path8 v hv).mult e = 0 := by
      by_cases hm : ∃ p : Sym2 (Fin 9), p.map emb = e
      · obtain ⟨p, rfl⟩ := hm
        change ((pathMultiGraph 8).mapEmb emb).mult (p.map emb) = 0
        rw [mapEmb_mult_map, pathMultiGraph_def]
        induction p using Sym2.ind with
        | _ a b =>
          rw [ofSimpleGraph_mult_pair]
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          intro hadj
          rw [pathGraph_adj] at hadj
          apply he
          have ha_lt := a.isLt; have hb_lt := b.isLt
          rcases hadj with h | h
          · let ia : Fin 8 := ⟨a.val, by omega⟩
            have ha_eq : a = ia.castSucc := Fin.ext rfl
            have hb_eq : b = ia.succ := Fin.ext (by simp [ia]; omega)
            refine ⟨ia, ?_⟩
            rw [ha_eq, hb_eq]; rfl
          · let ib : Fin 8 := ⟨b.val, by omega⟩
            have hb_eq : b = ib.castSucc := Fin.ext rfl
            have ha_eq : a = ib.succ := Fin.ext (by simp [ib]; omega)
            refine ⟨ib, ?_⟩
            rw [ha_eq, hb_eq, Sym2.map_mk, Sym2.eq_swap]; rfl
      · exact mapEmb_mult_of_not_mem emb (pathMultiGraph 8) hm
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h ↦ he ⟨i, h⟩

/-- Explicit edge multiplicity formula for `cycle8`: counts the `8` cyclic edges
`s(v i, v (i + 1))` for `i : Fin 8`. -/
theorem cycle8_mult [DecidableEq V] (v : Fin 8 → V) (hv : Function.Injective v) (e : Sym2 V) :
    (cycle8 v hv).mult e =
      ∑ i : Fin 8, if e = s(v i, v (i + 1)) then 1 else 0 := by
  classical
  let emb : Fin 8 ↪ V := ⟨v, hv⟩
  have h1 : ∀ i j : Fin 8, s(v i, v (i + 1)) = s(v j, v (j + 1)) → i = j := by
    intro i j hij
    rw [Sym2.eq, Sym2.rel_iff'] at hij
    cases hij with
    | inl h => exact hv (Prod.mk.inj h).1
    | inr h =>
      have ha : i = j + 1 := hv (Prod.mk.inj h).1
      have hb : i + 1 = j := hv (Prod.mk.inj h).2
      have hcontra : ∀ x y : Fin 8, x = y + 1 → x + 1 = y → False := by decide
      exact absurd hb (hcontra i j ha)
  by_cases he : ∃ i : Fin 8, e = s(v i, v (i + 1))
  · obtain ⟨i, rfl⟩ := he
    have hlhs : (cycle8 v hv).mult s(v i, v (i + 1)) = 1 := by
      change ((cycleMultiGraph 8).mapEmb emb).mult s(emb i, emb (i + 1)) = 1
      rw [mapEmb_mult_pair_apply, cycleMultiGraph_def, ofSimpleGraph_mult_pair]
      have hadj : (cycleGraph 8).Adj i (i + 1) := by
        rw [SimpleGraph.cycleGraph_adj]; right
        fin_cases i <;> decide
      simp [hadj]
    rw [hlhs, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro h; exact hji (h1 i j h).symm
    · intro h; exact absurd (Finset.mem_univ i) h
  · have hlhs : (cycle8 v hv).mult e = 0 := by
      by_cases hm : ∃ p : Sym2 (Fin 8), p.map emb = e
      · obtain ⟨p, rfl⟩ := hm
        change ((cycleMultiGraph 8).mapEmb emb).mult (p.map emb) = 0
        rw [mapEmb_mult_map, cycleMultiGraph_def]
        induction p using Sym2.ind with
        | _ a b =>
          rw [ofSimpleGraph_mult_pair]
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          intro hadj
          rw [SimpleGraph.cycleGraph_adj] at hadj
          apply he
          rcases hadj with h | h
          · refine ⟨b, ?_⟩
            have ha : a = b + 1 := by
              have hdec : ∀ x y : Fin 8, x - y = 1 → x = y + 1 := by decide
              exact hdec a b h
            rw [ha, Sym2.map_mk, Sym2.eq_swap]; rfl
          · refine ⟨a, ?_⟩
            have hb : b = a + 1 := by
              have hdec : ∀ x y : Fin 8, y - x = 1 → y = x + 1 := by decide
              exact hdec a b h
            rw [hb]; rfl
      · exact mapEmb_mult_of_not_mem emb (cycleMultiGraph 8) hm
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun h ↦ he ⟨i, h⟩

/-- Helper to prove `M₁ = M₂` on `V` by checking all ordered pairs `(u, v)`. -/
theorem ext_pair {M₁ M₂ : MultiGraph V} (h : ∀ u v : V, M₁.mult s(u, v) = M₂.mult s(u, v)) :
    M₁ = M₂ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => exact h u v

/-- **Cycle-chain full `(8; p, q)`-decomposition theorem**:
Given a family `C : Fin d → MultiGraph V` (`3 ≤ d`) of `8`-cycles such that every adjacent pair
`C i + C (i + 1)` (`i + 1 < d`) decomposes into `2` copies of `P_8` and the first triple
`C 0 + C 1 + C 2` decomposes into `3` copies of `P_8`, the sum `∑ i : Fin d, C i` satisfies
`HasFullEvenPQ8`. -/
theorem hasFullEvenPQ8_of_cycle_chain [Fintype V] {d : ℕ} (hd : 3 ≤ d)
    (C : Fin d → MultiGraph V)
    (hC : ∀ i : Fin d, IsCycleCopy 8 (C i))
    (hpair : ∀ (i : ℕ) (hi : i + 1 < d),
      HasPathCycleDecomp (C ⟨i, by omega⟩ + C ⟨i + 1, hi⟩) 8 2 0)
    (htriple : HasPathCycleDecomp
      (C ⟨0, by omega⟩ + C ⟨1, by omega⟩ + C ⟨2, by omega⟩) 8 3 0) :
    HasFullEvenPQ8 (∑ i : Fin d, C i) := by
  have heven : ∀ v : V, Even ((∑ i : Fin d, C i).degree v) := fun v ↦ by
    rw [degree_sum]
    exact even_sum_nat _ _ fun i _ ↦ (hC i).even_degree v
  have hedge : (∑ i : Fin d, C i).edgeCount = 8 * d := by
    rw [edgeCount_sum]
    simp_rw [fun i ↦ (hC i).edgeCount_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  have hcycles_sub : ∀ (s : Finset (Fin d)),
      HasPathCycleDecomp (∑ i ∈ s, C i) 8 0 s.card := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simpa using hasPathCycleDecomp_zero 8
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      have hsingle : HasPathCycleDecomp (C a) 8 0 1 :=
        ⟨Fin.elim0, fun _ ↦ C a, fun i ↦ i.elim0, fun _ ↦ hC a, by simp⟩
      simpa [add_comm] using ih.add hsingle
  have hpairs : ∀ (off r : ℕ), off + 2 * r ≤ d →
      HasPathCycleDecomp
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ off ≤ i.val ∧ i.val < off + 2 * r), C i)
        8 (2 * r) 0 := by
    intro off r
    induction r with
    | zero =>
      intro _
      have hempty :
          Finset.univ.filter (fun i : Fin d ↦ off ≤ i.val ∧ i.val < off + 2 * 0) = ∅ := by
        ext i; simp
      rw [hempty, Finset.sum_empty]
      simpa using hasPathCycleDecomp_zero 8
    | succ r ih =>
      intro hle
      have hprev := ih (by omega)
      have hnext := hpair (off + 2 * r) (by omega)
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin d ↦ off ≤ i.val ∧ i.val < off + 2 * r))
          ({⟨off + 2 * r, by omega⟩, ⟨off + 2 * r + 1, by omega⟩} : Finset (Fin d)) := by
        rw [Finset.disjoint_right]
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl <;> simp
      have hunion :
          Finset.univ.filter (fun i : Fin d ↦ off ≤ i.val ∧ i.val < off + 2 * (r + 1)) =
          Finset.univ.filter (fun i : Fin d ↦ off ≤ i.val ∧ i.val < off + 2 * r) ∪
          ({⟨off + 2 * r, by omega⟩, ⟨off + 2 * r + 1, by omega⟩} : Finset (Fin d)) := by
        ext i
        have := i.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hunion, Finset.sum_union hdisj]
      have hpair_sum :
          (∑ i ∈ ({⟨off + 2 * r, by omega⟩, ⟨off + 2 * r + 1, by omega⟩} : Finset (Fin d)),
            C i) = C ⟨off + 2 * r, by omega⟩ + C ⟨off + 2 * r + 1, by omega⟩ := by
        rw [Finset.sum_pair]
        intro h; have := congrArg Fin.val h; simp at this
      rw [hpair_sum]
      simpa [Nat.mul_succ] using hprev.add hnext
  refine ⟨heven, ⟨d, hedge⟩, by omega, fun p q hpq hp1 ↦ ?_⟩
  rw [hedge] at hpq
  have : p + q = d := by omega
  by_cases hp_even : Even p
  · obtain ⟨r, hr⟩ := hp_even
    have hr2 : 2 * r = p := by omega
    let S := Finset.univ.filter (fun i : Fin d ↦ 0 ≤ i.val ∧ i.val < 2 * r)
    let T := Finset.univ.filter (fun i : Fin d ↦ ¬ (0 ≤ i.val ∧ i.val < 2 * r))
    have hsplit : (∑ i : Fin d, C i) = (∑ i ∈ S, C i) + (∑ i ∈ T, C i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ C).symm
    have h1 : HasPathCycleDecomp (∑ i ∈ S, C i) 8 p 0 := by
      rw [← hr2]
      simpa [S] using hpairs 0 r (by omega)
    have hTcard : T.card = q := by
      have hbij : T = Finset.univ.image (fun j : Fin q ↦ (⟨p + j.val, by omega⟩ : Fin d)) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Fin.ext_iff, zero_le]
        constructor
        · intro hi; have := i.isLt; refine ⟨⟨i.val - p, by omega⟩, by simp; omega⟩
        · rintro ⟨j, hj⟩; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
    have h2 : HasPathCycleDecomp (∑ i ∈ T, C i) 8 0 q := by
      rw [← hTcard]; exact hcycles_sub T
    rw [hsplit]
    simpa using h1.add h2
  · have hp3 : 3 ≤ p := by
      have : p % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hp_even)
      omega
    let r := (p - 3) / 2
    have hpr : 3 + 2 * r = p := by
      have : p % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hp_even)
      omega
    let S0 : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    let S1 := Finset.univ.filter (fun i : Fin d ↦ 3 ≤ i.val ∧ i.val < 3 + 2 * r)
    let T := Finset.univ.filter (fun i : Fin d ↦ 3 + 2 * r ≤ i.val)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro i hi
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl | rfl <;> simp
    have hdisj01T : Disjoint (S0 ∪ S1) T := by
      rw [Finset.disjoint_left]
      intro i hi
      simp only [S0, S1, T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with (rfl | rfl | rfl) | h
      · simp
      · simp; omega
      · simp; omega
      · omega
    have huniv : (Finset.univ : Finset (Fin d)) = (S0 ∪ S1) ∪ T := by
      ext i
      have := i.isLt
      simp only [S0, S1, T, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
      omega
    have hsplit : (∑ i : Fin d, C i) =
        ((∑ i ∈ S0, C i) + (∑ i ∈ S1, C i)) + (∑ i ∈ T, C i) := by
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hdisj01T, Finset.sum_union hdisj01]
    have hS0sum : (∑ i ∈ S0, C i) = C ⟨0, by omega⟩ + C ⟨1, by omega⟩ + C ⟨2, by omega⟩ := by
      simp only [S0]
      rw [Finset.sum_insert, Finset.sum_pair]
      · abel
      · intro h; have := congrArg Fin.val h; simp at this
      · simp [Fin.ext_iff]
    have h1 : HasPathCycleDecomp (∑ i ∈ S0, C i) 8 3 0 := by rw [hS0sum]; exact htriple
    have h2 : HasPathCycleDecomp (∑ i ∈ S1, C i) 8 (2 * r) 0 := hpairs 3 r (by omega)
    have hTcard : T.card = q := by
      have hbij : T = Finset.univ.image (fun j : Fin q ↦ (⟨p + j.val, by omega⟩ : Fin d)) := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hi; have := i.isLt; refine ⟨⟨i.val - p, by omega⟩, by simp; omega⟩
        · rintro ⟨j, hj⟩; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
    have h3 : HasPathCycleDecomp (∑ i ∈ T, C i) 8 0 q := by rw [← hTcard]; exact hcycles_sub T
    rw [hsplit]
    have h12 := h1.add h2
    have h123 := h12.add h3
    simpa [hpr] using h123

/-- **Cyclic automorphism specialization**: if `σ : V ≃ V` is a vertex permutation, `C₀` is an
`8`-cycle, `3 ≤ d`, `C₀ + C₀.mapEquiv σ` decomposes into `2` copies of `P_8`, and
`C₀ + C₀.mapEquiv σ + C₀.mapEquiv (σ ^ 2)` decomposes into `3` copies of `P_8`, then the cyclic
orbit sum `∑ i : Fin d, C₀.mapEquiv (σ ^ i.val)` satisfies `HasFullEvenPQ8`. -/
theorem hasFullEvenPQ8_of_cyclic_orbit [Fintype V] {d : ℕ} (hd : 3 ≤ d)
    (σ : Equiv.Perm V) (C₀ : MultiGraph V) (hC₀ : IsCycleCopy 8 C₀)
    (hpair : HasPathCycleDecomp (C₀ + C₀.mapEquiv σ) 8 2 0)
    (htriple : HasPathCycleDecomp
      (C₀ + C₀.mapEquiv σ + C₀.mapEquiv (σ ^ 2)) 8 3 0) :
    HasFullEvenPQ8 (∑ i : Fin d, C₀.mapEquiv (σ ^ i.val)) := by
  have hcomp : ∀ (a b : Equiv.Perm V) (M : MultiGraph V),
      (M.mapEquiv a).mapEquiv b = M.mapEquiv (a.trans b) := by
    intro a b M
    ext e
    induction e using Sym2.ind with
    | _ u v => simp
  refine hasFullEvenPQ8_of_cycle_chain hd (fun i ↦ C₀.mapEquiv (σ ^ i.val))
    (fun i ↦ hC₀.mapEquiv _) (fun i hi ↦ ?_) ?_
  · have hstep : C₀.mapEquiv (σ ^ i) + C₀.mapEquiv (σ ^ (i + 1)) =
        (C₀ + C₀.mapEquiv σ).mapEquiv (σ ^ i) := by
      rw [mapEquiv_add, hcomp]
      have hcomm : σ.trans (σ ^ i) = σ ^ (i + 1) := by
        ext x; simp [Equiv.Perm.mul_def, pow_succ]
      rw [hcomm]
    rw [hstep]
    exact hpair.mapEquiv (σ ^ i)
  · have h0 : C₀.mapEquiv (σ ^ (⟨0, by omega⟩ : Fin d).val) = C₀ := by
      change C₀.mapEquiv (σ ^ 0) = C₀
      rw [pow_zero]
      ext e; induction e using Sym2.ind with | _ u v => simp; rfl
    have h1 : C₀.mapEquiv (σ ^ (⟨1, by omega⟩ : Fin d).val) = C₀.mapEquiv σ := by
      change C₀.mapEquiv (σ ^ 1) = C₀.mapEquiv σ
      rw [pow_one]
    have h2 : C₀.mapEquiv (σ ^ (⟨2, by omega⟩ : Fin d).val) = C₀.mapEquiv (σ ^ 2) := rfl
    change HasPathCycleDecomp
      (C₀.mapEquiv (σ ^ (⟨0, by omega⟩ : Fin d).val) +
        C₀.mapEquiv (σ ^ (⟨1, by omega⟩ : Fin d).val) +
        C₀.mapEquiv (σ ^ (⟨2, by omega⟩ : Fin d).val)) 8 3 0
    rw [h0, h1, h2]
    exact htriple

end ConcreteBuilders

end MultiGraph

end PaperLib.SimpleGraph
