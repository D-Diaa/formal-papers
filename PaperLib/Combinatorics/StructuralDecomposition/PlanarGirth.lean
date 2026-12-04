module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.PlanarExtremal.GirthBound
import PaperLib.Topology.Path.Arc

/-!
# Girth-Dependent Euler Planar Edge Bounds and Maximum Average Degree Bounds

Building on the Euler planar girth edge bound
(`PaperLib.Combinatorics.PlanarExtremal.GirthBound`), cycle extended girth
(`PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth`), and maximum average degree
(`PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree`), this module establishes parabolic
straight-line planarity and exact maximum average degree of cycle graphs together with
girth-dependent Euler edge bounds and strict maximum average degree bounds for finite
topologically planar and straight-line planar graphs under standard Lean axioms:

1. **Cycle graph exclusion, straight-line planarity, and maximum average degree**: exclusion of
   isomorphisms with `cycleGraph n` whenever `(n : ℕ∞) < G.egirth` (from `CycleGirth`), parabolic
   straight-line planarity of `cycleGraph n` for all `n : ℕ`, and exact `maxAverageDegree = 2` for
   `3 ≤ n`.
2. **Girth-dependent Euler planar edge bounds**: for every finite topologically planar (or
   straight-line planar) non-acyclic graph `G` of extended girth at least `g ≥ 3`,
   `(g - 2) * G.edgeSet.ncard + 2 * g ≤ g * Nat.card V` (deduced directly from
   `IsTopologicallyPlanar.mul_ncard_edgeSet_le_of_le_egirth`), specializing at `g = 8` to
   `3 * G.edgeSet.ncard + 8 ≤ 4 * Nat.card V`.
3. **Strict average degree and maximum average degree bounds**: for every finite topologically
   planar (or straight-line planar) graph `G` with `(g : ℕ∞) ≤ G.egirth` and `3 ≤ g`,
   `G.averageDegree < 2 * g / (g - 2)` (when `V` is nonempty) and
   `G.maxAverageDegree < 2 * g / (g - 2)`, specializing at `g = 8` to `G.maxAverageDegree < 8 / 3`.
4. **Concrete `[Nontrivial]` witnesses and sharpness**: `cycleGraph 8` (straight-line planar,
   non-acyclic, `egirth = 8`, `maxAverageDegree = 2 < 8 / 3`, and tight equality
   `3 * |E| + 8 = 4 * |V|`), `completeGraph (Fin 4)` (planar with `egirth = 3` and
   `maxAverageDegree = 3 ≥ 8 / 3`, showing the girth bound is necessary), and
   `completeGraph (Fin 2)` (straight-line planar, acyclic with `8 ≤ egirth`, yet
   `4 * |V| < 3 * |E| + 8`, showing the non-acyclic hypothesis is necessary for the edge
   inequality).

## Main declarations

- `SimpleGraph.isEmpty_iso_cycleGraph_of_lt_egirth`,
  `SimpleGraph.isStraightLinePlanar_cycleGraph`,
  `SimpleGraph.maxAverageDegree_cycleGraph`
- `SimpleGraph.IsTopologicallyPlanar.euler_edge_bound_of_le_egirth`,
  `SimpleGraph.IsTopologicallyPlanar.three_mul_ncard_edgeSet_add_eight_le_of_eight_le_egirth`,
  `SimpleGraph.IsStraightLinePlanar.euler_edge_bound_of_le_egirth`
- `SimpleGraph.IsTopologicallyPlanar.averageDegree_lt_of_le_egirth`,
  `SimpleGraph.IsTopologicallyPlanar.maxAverageDegree_lt_of_le_egirth`,
  `SimpleGraph.IsTopologicallyPlanar.maxAverageDegree_lt_eight_thirds_of_eight_le_egirth`,
  `SimpleGraph.IsStraightLinePlanar.maxAverageDegree_lt_of_le_egirth`,
  `SimpleGraph.IsStraightLinePlanar.maxAverageDegree_lt_eight_thirds_of_eight_le_egirth`
- `SimpleGraph.planar_girth_eight_witness_cycleGraph_eight`,
  `SimpleGraph.planar_girth_sharpness_completeGraph_fin_four`,
  `SimpleGraph.planar_girth_acyclic_sharpness_completeGraph_fin_two`
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open scoped Finset

/-! ### 1. Cycle Graph Exclusion, Parabolic Straight-Line Planarity, and Maximum Average Degree -/

section CycleGraphGirthAndPlanarity

variable {V : Type*}

/-- If `(n : ℕ∞) < G.egirth` with `3 ≤ n`, then `G` is not isomorphic to `cycleGraph n`. -/
theorem isEmpty_iso_cycleGraph_of_lt_egirth {G : SimpleGraph V} {n : ℕ}
    (hn : 3 ≤ n) (hg : (n : ℕ∞) < G.egirth) : IsEmpty (G ≃g cycleGraph n) :=
  ⟨fun e ↦ not_lt_of_ge (e.symm.isContained.egirth_le.trans_eq
    (egirth_cycleGraph_of_three_le hn)) hg⟩

private def parabolaVertex (n : ℕ) (k : Fin n) : ℂ :=
  ⟨(k.val : ℝ), (k.val : ℝ) ^ 2⟩

private lemma injective_parabolaVertex (n : ℕ) : Injective (parabolaVertex n) := by
  intro a b h
  have hre : (a.val : ℝ) = (b.val : ℝ) := congrArg Complex.re h
  exact Fin.ext (Nat.cast_injective (R := ℝ) hre)

private lemma parabola_segment_re_im {n : ℕ} (a b : Fin n) (t : unitInterval) :
    (_root_.Path.segment (parabolaVertex n a) (parabolaVertex n b) t).re =
        (1 - (t : ℝ)) * (a.val : ℝ) + (t : ℝ) * (b.val : ℝ) ∧
      (_root_.Path.segment (parabolaVertex n a) (parabolaVertex n b) t).im =
        (1 - (t : ℝ)) * (a.val : ℝ) ^ 2 + (t : ℝ) * (b.val : ℝ) ^ 2 := by
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp [parabolaVertex]

private lemma cycleGraph_adj_ordered {m : ℕ} {a b : Fin (m + 3)}
    (h : (cycleGraph (m + 3)).Adj a b) :
    (b.val = a.val + 1) ∨ (a.val = b.val + 1) ∨
      (a.val = 0 ∧ b.val = m + 2) ∨ (a.val = m + 2 ∧ b.val = 0) := by
  have hsub : ∀ x y : Fin (m + 3), (x - y).val = 1 →
      x.val = y.val + 1 ∨ (x.val = 0 ∧ y.val = m + 2) := by
    intro x y hxy
    have hx := x.isLt; have hy := y.isLt
    rw [Fin.val_sub] at hxy
    by_cases hle : y.val ≤ x.val
    · have : (m + 3 - y.val + x.val) % (m + 3) = x.val - y.val := by
        rw [show m + 3 - y.val + x.val = (m + 3) + (x.val - y.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this] at hxy; left; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hxy; right; omega
  rcases cycleGraph_adj'.mp h with h1 | h2
  · rcases hsub a b h1 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases hsub b a h2 with h' | ⟨hb0, ha2⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr ⟨ha2, hb0⟩))

private lemma parabola_orient_segment {m : ℕ} {a b : Fin (m + 3)} {z : ℂ}
    (hab : (cycleGraph (m + 3)).Adj a b)
    (hz : z ∈ _root_.Path.segment (parabolaVertex (m + 3) a)
      (parabolaVertex (m + 3) b) '' Ioo 0 1) :
    (∃ (k : ℕ) (hk : k + 1 < m + 3) (t : unitInterval), t ∈ Ioo (0 : unitInterval) 1 ∧
      s(a, b) = s(⟨k, by omega⟩, ⟨k + 1, hk⟩) ∧
      z = _root_.Path.segment (parabolaVertex (m + 3) ⟨k, by omega⟩)
        (parabolaVertex (m + 3) ⟨k + 1, hk⟩) t) ∨
    (∃ (t : unitInterval), t ∈ Ioo (0 : unitInterval) 1 ∧
      s(a, b) = s(⟨0, by omega⟩, ⟨m + 2, by omega⟩) ∧
      z = _root_.Path.segment (parabolaVertex (m + 3) ⟨0, by omega⟩)
        (parabolaVertex (m + 3) ⟨m + 2, by omega⟩) t) := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have ht_symm : unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 :=
    ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
      by change 1 - (t : ℝ) < (1 : ℝ); linarith⟩
  have hsymm_eq : ∀ x y : Fin (m + 3),
      _root_.Path.segment (parabolaVertex (m + 3) x) (parabolaVertex (m + 3) y) t =
        _root_.Path.segment (parabolaVertex (m + 3) y) (parabolaVertex (m + 3) x)
          (unitInterval.symm t) := fun x y ↦ by
    rw [← _root_.Path.segment_symm]
    rfl
  rcases cycleGraph_adj_ordered hab with h1 | h2 | ⟨ha0, hb2⟩ | ⟨ha2, hb0⟩
  · rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    dsimp only at h1; subst h1
    exact Or.inl ⟨av, hb, t, ht, rfl, rfl⟩
  · rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    dsimp only at h2; subst h2
    exact Or.inl ⟨bv, ha, unitInterval.symm t, ht_symm, Sym2.eq_swap, hsymm_eq _ _⟩
  · rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    dsimp only at ha0 hb2; subst ha0; subst hb2
    exact Or.inr ⟨t, ht, rfl, rfl⟩
  · rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
    dsimp only at ha2 hb0; subst ha2; subst hb0
    exact Or.inr ⟨unitInterval.symm t, ht_symm, Sym2.eq_swap, hsymm_eq _ _⟩

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is straight-line planar, realized for `n ≥ 3` by
placing the vertices at `(k, k^2)` on the standard parabola in `ℂ`. -/
theorem isStraightLinePlanar_cycleGraph (n : ℕ) : (cycleGraph n).IsStraightLinePlanar := by
  by_cases hn : n ≤ 4
  · exact isStraightLinePlanar_of_card_le_four (cycleGraph n) (by simpa using hn)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    refine ⟨parabolaVertex (m + 3), isPlanarDrawing_iff.mpr ⟨injective_parabolaVertex (m + 3),
      fun _ _ h ↦ _root_.Path.segment_injective_of_ne ((injective_parabolaVertex (m + 3)).ne h.ne),
      fun _ _ _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩⟩
    · intro u v huv w hw
      rcases parabola_orient_segment huv hw with ⟨k, hk, t, ht, _, hzeq⟩ | ⟨t, ht, _, hzeq⟩
      · have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
        have ht1 : (t : ℝ) < 1 := ht.2
        have hre := congrArg Complex.re hzeq
        rw [(parabola_segment_re_im ⟨k, by omega⟩ ⟨k + 1, hk⟩ t).1] at hre
        simp only [parabolaVertex, Nat.cast_add, Nat.cast_one] at hre
        have hlt1 : (k : ℝ) < (w.val : ℝ) := by linarith
        have hlt2 : (w.val : ℝ) < (k : ℝ) + 1 := by linarith
        have hnat1 : k < w.val := Nat.cast_lt.mp hlt1
        have hnat2 : w.val < k + 1 := by
          have : (w.val : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; exact hlt2
          exact Nat.cast_lt.mp this
        omega
      · have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
        have ht1 : (t : ℝ) < 1 := ht.2
        have hre := congrArg Complex.re hzeq
        have him := congrArg Complex.im hzeq
        rw [(parabola_segment_re_im ⟨0, by omega⟩ ⟨m + 2, by omega⟩ t).1] at hre
        rw [(parabola_segment_re_im ⟨0, by omega⟩ ⟨m + 2, by omega⟩ t).2] at him
        simp only [parabolaVertex, Nat.cast_zero, mul_zero, zero_add,
          zero_pow two_ne_zero] at hre him
        have hline : ((m + 2 : ℕ) : ℝ) * (w.val : ℝ) = (w.val : ℝ) ^ 2 := by
          calc ((m + 2 : ℕ) : ℝ) * (w.val : ℝ)
              = ((m + 2 : ℕ) : ℝ) * ((t : ℝ) * ((m + 2 : ℕ) : ℝ)) := by rw [hre]
            _ = (t : ℝ) * ((m + 2 : ℕ) : ℝ) ^ 2 := by ring
            _ = (w.val : ℝ) ^ 2 := him.symm
        have hfac : (w.val : ℝ) * ((w.val : ℝ) - ((m + 2 : ℕ) : ℝ)) = 0 := by linarith
        have hw_pos : (0 : ℝ) < (w.val : ℝ) := by
          have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          rw [hre]; exact mul_pos ht0 hm2
        have hw_lt : (w.val : ℝ) < ((m + 2 : ℕ) : ℝ) := by
          have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          rw [hre]; nlinarith
        nlinarith
    · intro u v u' v' huv huv' hne
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have hchord_below : ∀ (k : ℕ) (hk : k + 1 < m + 3) (t : unitInterval),
          t ∈ Ioo (0 : unitInterval) 1 →
          let w := _root_.Path.segment (parabolaVertex (m + 3) ⟨k, by omega⟩)
            (parabolaVertex (m + 3) ⟨k + 1, hk⟩) t
          w.im < ((m + 2 : ℕ) : ℝ) * w.re := by
        intro k hk t ht
        have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
        have ht1 : (t : ℝ) < 1 := ht.2
        have hseg := parabola_segment_re_im (n := m + 3) ⟨k, by omega⟩ ⟨k + 1, hk⟩ t
        dsimp only
        rw [hseg.1, hseg.2]
        have hdiff :
            ((m + 2 : ℕ) : ℝ) * ((1 - (t : ℝ)) * (k : ℝ) + (t : ℝ) * ((k + 1 : ℕ) : ℝ)) -
              ((1 - (t : ℝ)) * (k : ℝ) ^ 2 + (t : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2) =
            (1 - (t : ℝ)) * (k : ℝ) * (((m + 2 : ℕ) : ℝ) - (k : ℝ)) +
              (t : ℝ) * ((k : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) - ((k : ℝ) + 1)) := by
          push_cast; ring
        have hk_le : (k : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m + 2)
        have hterm1 : 0 ≤ (1 - (t : ℝ)) * (k : ℝ) * (((m + 2 : ℕ) : ℝ) - (k : ℝ)) :=
          mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg k)) (by linarith)
        have hterm2 : 0 ≤ (t : ℝ) * ((k : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) - ((k : ℝ) + 1)) :=
          mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)
        have hpos : 0 < (1 - (t : ℝ)) * (k : ℝ) * (((m + 2 : ℕ) : ℝ) - (k : ℝ)) +
            (t : ℝ) * ((k : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) - ((k : ℝ) + 1)) := by
          by_cases hk0 : k = 0
          · subst hk0
            have hm2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
            have ht2_pos : 0 < (t : ℝ) * (((0 : ℕ) : ℝ) + 1) *
                (((m + 2 : ℕ) : ℝ) - (((0 : ℕ) : ℝ) + 1)) :=
              mul_pos (mul_pos ht0 (by norm_num)) (by norm_num; linarith)
            linarith
          · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
            have ht1_pos : 0 < (1 - (t : ℝ)) * (k : ℝ) * (((m + 2 : ℕ) : ℝ) - (k : ℝ)) :=
              mul_pos (mul_pos (by linarith) hk_pos) (by linarith)
            linarith
        linarith
      have hclose_eq : ∀ (t : unitInterval),
          let w := _root_.Path.segment (parabolaVertex (m + 3) ⟨0, by omega⟩)
            (parabolaVertex (m + 3) ⟨m + 2, by omega⟩) t
          w.im = ((m + 2 : ℕ) : ℝ) * w.re := by
        intro t
        have hseg := parabola_segment_re_im (n := m + 3) ⟨0, by omega⟩ ⟨m + 2, by omega⟩ t
        dsimp only
        rw [hseg.1, hseg.2]
        simp only [Nat.cast_zero, mul_zero, zero_add, zero_pow two_ne_zero]
        ring
      rcases parabola_orient_segment huv hz₁ with ⟨k₁, hk₁, t₁, ht₁, he₁, hz₁eq⟩ |
          ⟨t₁, ht₁, he₁, hz₁eq⟩ <;>
        rcases parabola_orient_segment huv' hz₂ with ⟨k₂, hk₂, t₂, ht₂, he₂, hz₂eq⟩ |
          ⟨t₂, ht₂, he₂, hz₂eq⟩
      · have hre := congrArg Complex.re (hz₁eq.symm.trans hz₂eq)
        rw [(parabola_segment_re_im ⟨k₁, by omega⟩ ⟨k₁ + 1, hk₁⟩ t₁).1,
          (parabola_segment_re_im ⟨k₂, by omega⟩ ⟨k₂ + 1, hk₂⟩ t₂).1] at hre
        have ht₁0 : (0 : ℝ) < (t₁ : ℝ) := ht₁.1; have ht₁1 : (t₁ : ℝ) < 1 := ht₁.2
        have ht₂0 : (0 : ℝ) < (t₂ : ℝ) := ht₂.1; have ht₂1 : (t₂ : ℝ) < 1 := ht₂.2
        have hlt1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by push_cast at hre; linarith
        have hlt2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by push_cast at hre; linarith
        have hnat1 : k₁ < k₂ + 1 := by
          have : (k₁ : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := by push_cast; exact hlt1
          exact Nat.cast_lt.mp this
        have hnat2 : k₂ < k₁ + 1 := by
          have : (k₂ : ℝ) < ((k₁ + 1 : ℕ) : ℝ) := by push_cast; exact hlt2
          exact Nat.cast_lt.mp this
        have hk_eq : k₁ = k₂ := by omega
        subst hk_eq
        exact hne (he₁.trans he₂.symm)
      · have hlt := hchord_below k₁ hk₁ t₁ ht₁
        have heq := hclose_eq t₂
        rw [← hz₁eq] at hlt
        rw [← hz₂eq] at heq
        linarith
      · have hlt := hchord_below k₂ hk₂ t₂ ht₂
        have heq := hclose_eq t₁
        rw [← hz₂eq] at hlt
        rw [← hz₁eq] at heq
        linarith
      · exact hne (he₁.trans he₂.symm)

/-- For every `n ≥ 3`, the maximum average degree of `cycleGraph n` equals `2`. -/
theorem maxAverageDegree_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).maxAverageDegree = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := m) (v := v)
  refine le_antisymm ?_ ?_
  · rw [maxAverageDegree_le_iff (by norm_num)]
    intro S hS
    rw [inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hsum :
        (∑ v ∈ S, (#(S.filter ((cycleGraph (m + 3)).Adj v)) : ℝ)) ≤ ∑ _v ∈ S, (2 : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hsub : S.filter ((cycleGraph (m + 3)).Adj v) ⊆ (cycleGraph (m + 3)).neighborFinset v :=
        fun w hw ↦ (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
      exact_mod_cast (Finset.card_le_card hsub).trans (hreg.degree_eq v).le
    simpa [mul_comm] using hsum
  · calc (2 : ℝ) = (cycleGraph (m + 3)).averageDegree := hreg.averageDegree_eq.symm
      _ ≤ (cycleGraph (m + 3)).maxAverageDegree :=
        (cycleGraph (m + 3)).averageDegree_le_maxAverageDegree

end CycleGraphGirthAndPlanarity

/-! ### 2. Girth-Dependent Euler Edge Bounds for Topologically Planar Graphs -/

section PlanarGirthEdgeBound

variable {V : Type*}

/-- **Girth-Dependent Euler Planar Edge Bound**: every finite non-acyclic topologically planar
simple graph `G` with extended girth at least `g` (`3 ≤ g`) satisfies
`(g - 2) * |E(G)| + 2 * g ≤ g * |V|`. -/
theorem IsTopologicallyPlanar.euler_edge_bound_of_le_egirth [Finite V] {G : SimpleGraph V} {g : ℕ}
    (hG : G.IsTopologicallyPlanar) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth)
    (hcyc : ¬ G.IsAcyclic) :
    (g - 2) * G.edgeSet.ncard + 2 * g ≤ g * Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hcyc
  have hg_le_c : g ≤ c.length := Nat.cast_le.mp (hgirth.trans hc.egirth_le_length)
  have hc_le_card : c.length ≤ Nat.card V := by
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
    rw [← hlen, ← List.toFinset_card_of_nodup hc.support_nodup, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have hcard : g ≤ Nat.card V := hg_le_c.trans hc_le_card
  have hbound := hG.mul_ncard_edgeSet_le_of_le_egirth hg hcard hgirth
  have hsub : g * (Nat.card V - 2) + 2 * g = g * Nat.card V := by
    rw [mul_comm 2 g, ← mul_add, Nat.sub_add_cancel (by omega)]
  omega

/-- Specialization of the girth-dependent Euler planar edge bound at `g = 8`: every finite
non-acyclic topologically planar simple graph `G` with `8 ≤ G.egirth` satisfies
`3 * |E(G)| + 8 ≤ 4 * |V|`. -/
theorem IsTopologicallyPlanar.three_mul_ncard_edgeSet_add_eight_le_of_eight_le_egirth [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hgirth : 8 ≤ G.egirth)
    (hcyc : ¬ G.IsAcyclic) :
    3 * G.edgeSet.ncard + 8 ≤ 4 * Nat.card V := by
  have h := hG.euler_edge_bound_of_le_egirth (g := 8) (by decide) hgirth hcyc
  omega

/-- Straight-line planar version of the girth-dependent Euler edge bound: every finite non-acyclic
straight-line planar simple graph `G` with `(g : ℕ∞) ≤ G.egirth` and `3 ≤ g` satisfies
`(g - 2) * |E(G)| + 2 * g ≤ g * |V|`. -/
theorem IsStraightLinePlanar.euler_edge_bound_of_le_egirth [Finite V] {G : SimpleGraph V} {g : ℕ}
    (hG : G.IsStraightLinePlanar) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth)
    (hcyc : ¬ G.IsAcyclic) :
    (g - 2) * G.edgeSet.ncard + 2 * g ≤ g * Nat.card V :=
  hG.isTopologicallyPlanar.euler_edge_bound_of_le_egirth hg hgirth hcyc

end PlanarGirthEdgeBound

/-! ### 3. Average Degree and Maximum Average Degree Bounds from Girth -/

section PlanarGirthMadBounds

variable {V : Type*}

/-- Every nonempty finite topologically planar simple graph `G` of extended girth at least `g`
(`3 ≤ g`) has `G.averageDegree < 2 * g / (g - 2)`. -/
theorem IsTopologicallyPlanar.averageDegree_lt_of_le_egirth [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g : ℕ} (hG : G.IsTopologicallyPlanar)
    (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    G.averageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) := by
  have hg3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg2_pos : (0 : ℝ) < (g : ℝ) - 2 := by linarith
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [averageDegree_def, div_lt_div_iff₀ hV_pos hg2_pos]
  by_cases hacyc : G.IsAcyclic
  · have hforest : G.edgeSet.ncard + 1 ≤ Nat.card V := hacyc.ncard_edgeSet_add_one_le_card
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hforest
    have hcast : (#G.edgeFinset : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hforest
    nlinarith
  · have hbound := hG.euler_edge_bound_of_le_egirth hg hgirth hacyc
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hbound
    have hcast :
        ((g - 2 : ℕ) : ℝ) * (#G.edgeFinset : ℝ) + 2 * (g : ℝ) ≤
          (g : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hbound
    rw [Nat.cast_sub (by omega : 2 ≤ g), Nat.cast_ofNat] at hcast
    linarith

/-- Every finite topologically planar simple graph `G` of extended girth at least `g` (`3 ≤ g`)
satisfies `G.maxAverageDegree < 2 * g / (g - 2)`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_lt_of_le_egirth [Fintype V] {G : SimpleGraph V}
    {g : ℕ} (hG : G.IsTopologicallyPlanar) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) := by
  cases isEmpty_or_nonempty V
  · simp only [maxAverageDegree_eq_zero_of_isEmpty]
    have hg3 : (3 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    exact div_pos (by linarith) (by linarith)
  · classical
    rw [maxAverageDegree_lt_iff]
    intro S hS
    have : Nonempty (S : Set V) := hS.coe_sort
    rw [inducedAverageDegree_eq_averageDegree_induce]
    have hgirthS : (g : ℕ∞) ≤ (G.induce (S : Set V)).egirth :=
      hgirth.trans (IsContained.egirth_le ⟨Copy.induce G (S : Set V)⟩)
    exact (hG.induce (S : Set V)).averageDegree_lt_of_le_egirth hg hgirthS

/-- Every finite topologically planar simple graph `G` with `8 ≤ G.egirth` satisfies
`G.maxAverageDegree < 8 / 3`. -/
theorem IsTopologicallyPlanar.maxAverageDegree_lt_eight_thirds_of_eight_le_egirth [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) (hgirth : 8 ≤ G.egirth) :
    G.maxAverageDegree < 8 / 3 := by
  have h := hG.maxAverageDegree_lt_of_le_egirth (g := 8) (by decide) hgirth
  norm_num at h
  exact h

/-- Every finite straight-line planar simple graph `G` of extended girth at least `g` (`3 ≤ g`)
satisfies `G.maxAverageDegree < 2 * g / (g - 2)`. -/
theorem IsStraightLinePlanar.maxAverageDegree_lt_of_le_egirth [Fintype V] {G : SimpleGraph V}
    {g : ℕ} (hG : G.IsStraightLinePlanar) (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) :=
  hG.isTopologicallyPlanar.maxAverageDegree_lt_of_le_egirth hg hgirth

/-- Every finite straight-line planar simple graph `G` with `8 ≤ G.egirth` satisfies
`G.maxAverageDegree < 8 / 3`. -/
theorem IsStraightLinePlanar.maxAverageDegree_lt_eight_thirds_of_eight_le_egirth [Fintype V]
    {G : SimpleGraph V} (hG : G.IsStraightLinePlanar) (hgirth : 8 ≤ G.egirth) :
    G.maxAverageDegree < 8 / 3 :=
  hG.isTopologicallyPlanar.maxAverageDegree_lt_eight_thirds_of_eight_le_egirth hgirth

end PlanarGirthMadBounds

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- Positive `[Nontrivial]` witness `cycleGraph 8` ($C_8$): straight-line planar, non-acyclic,
extended girth `8`, maximum average degree `2 < 8 / 3`, and attaining equality
`3 * |E(C_8)| + 8 = 4 * |V(C_8)|`. -/
theorem planar_girth_eight_witness_cycleGraph_eight :
    (cycleGraph 8).IsStraightLinePlanar ∧
      (cycleGraph 8).egirth = 8 ∧
      ¬ (cycleGraph 8).IsAcyclic ∧
      (cycleGraph 8).maxAverageDegree = 2 ∧
      (cycleGraph 8).maxAverageDegree < 8 / 3 ∧
      3 * (cycleGraph 8).edgeSet.ncard + 8 = 4 * Nat.card (Fin 8) := by
  have hplan : (cycleGraph 8).IsStraightLinePlanar := isStraightLinePlanar_cycleGraph 8
  have hg8 : (cycleGraph 8).egirth = 8 := egirth_cycleGraph_of_three_le (by decide)
  have hnot_acyc : ¬ (cycleGraph 8).IsAcyclic := by
    rw [← egirth_eq_top, hg8]
    decide
  have hmad : (cycleGraph 8).maxAverageDegree = 2 := maxAverageDegree_cycleGraph (by decide)
  have hcardE : (cycleGraph 8).edgeSet.ncard = 8 := by
    rw [← (cycleGraph 8).coe_edgeFinset, Set.ncard_coe_finset]
    exact card_edgeFinset_cycleGraph (by decide)
  refine ⟨hplan, hg8, hnot_acyc, hmad, ?_, ?_⟩
  · linarith
  · rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Girth-sharpness witness `completeGraph (Fin 4)` ($K_4$): topologically planar with extended
girth `3` and maximum average degree `3 ≥ 8 / 3`, showing the girth hypothesis cannot be dropped
from `maxAverageDegree < 8 / 3`. -/
theorem planar_girth_sharpness_completeGraph_fin_four :
    (completeGraph (Fin 4)).IsTopologicallyPlanar ∧
      (completeGraph (Fin 4)).egirth = 3 ∧
      (8 / 3 : ℝ) ≤ (completeGraph (Fin 4)).maxAverageDegree := by
  refine ⟨isStraightLinePlanar_completeGraph_fin4.isTopologicallyPlanar, ?_, ?_⟩
  · simpa [completeGraph] using egirth_top (α := Fin 4)
      (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide)
  · rw [maxAverageDegree_completeGraph_fin_four]
    norm_num

/-- Non-acyclic-sharpness witness `completeGraph (Fin 2)` ($K_2$): straight-line planar and acyclic
(hence `8 ≤ egirth`), yet `4 * |V(K_2)| < 3 * |E(K_2)| + 8`, showing that `¬ G.IsAcyclic` cannot be
omitted from `three_mul_ncard_edgeSet_add_eight_le_of_eight_le_egirth`. -/
theorem planar_girth_acyclic_sharpness_completeGraph_fin_two :
    (completeGraph (Fin 2)).IsStraightLinePlanar ∧
      (completeGraph (Fin 2)).IsAcyclic ∧
      8 ≤ (completeGraph (Fin 2)).egirth ∧
      4 * Nat.card (Fin 2) < 3 * (completeGraph (Fin 2)).edgeSet.ncard + 8 := by
  have hplan : (completeGraph (Fin 2)).IsStraightLinePlanar :=
    isStraightLinePlanar_of_card_le_four (completeGraph (Fin 2)) (by simp)
  have hacyc : (completeGraph (Fin 2)).IsAcyclic := by
    intro v c hc
    have h3 := hc.three_le_length
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
    have hle : c.support.tail.length ≤ Fintype.card (Fin 2) := by
      rw [← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_univ _
    simp only [Fintype.card_fin] at hle
    omega
  have hg8 : 8 ≤ (completeGraph (Fin 2)).egirth := by
    rw [hacyc.egirth_eq_top]
    exact le_top
  have hcardE : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← (completeGraph (Fin 2)).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  refine ⟨hplan, hacyc, hg8, ?_⟩
  rw [hcardE, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

end Witnesses

end SimpleGraph
