module

public import PaperLib.Combinatorics.SimpleGraph.ContinuousGraph.Invariants

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Packing, Diameter, Approximation, and Helly Finiteness on Continuous Graphs

This module establishes the foundational metric packing, diameter, approximation, and Helly-type
finiteness theorems for continuous graphs (`_root_.MetricGraph` and
`PaperLib.SimpleGraph.toMetricGraph`) under standard Lean axioms:

1. **Proposition 1 ($r = 1$ independence bound and tightness)**:
   - Every point of a rayless unit-length metric graph lies within distance `1 / 2` of some vertex
     (`PaperLib.MetricGraph.exists_vertex_pathEDist_le_half`), so any `r`-independent set with
     `1 / 2 < r` has cardinality at most `ENat.card V`
     (`PaperLib.MetricGraph.IsRIndependent.encard_le_card_of_lt`).
   - In particular, `PaperLib.MetricGraph.rIndepNum (PaperLib.SimpleGraph.toMetricGraph G) 1 ≤
     ENat.card V` (`PaperLib.SimpleGraph.toMetricGraph_rIndepNum_one_le`), attained with equality on
     `_root_.SimpleGraph.emptyGraph V` (`PaperLib.SimpleGraph.emptyGraph_rIndepNum_one`).
2. **Diameter bound and large-radius independence**:
   - On any finite connected simple graph `G` with `n` vertices, every pair of points in
     `PaperLib.SimpleGraph.toMetricGraph G` has distance at most `n - 1`
     (`PaperLib.SimpleGraph.pathEDist_toMetricGraph_le_card_sub_one`), so
     `PaperLib.MetricGraph.rIndepNum (PaperLib.SimpleGraph.toMetricGraph G) r ≤ 1` whenever
     `(n : ℝ) / 2 ≤ r` (`PaperLib.SimpleGraph.rIndepNum_toMetricGraph_le_one_of_le_two_mul`).
3. **General $n + m / r$ packing bound**:
   - For every finite simple graph `G` on `n` vertices with `m` edges and every `r > 0`, every
     `r`-independent set `I` satisfies `(I.ncard : ℝ) ≤ n + m / r`
     (`PaperLib.SimpleGraph.ncard_le_card_add_div_of_isRIndependent`).
4. **Small-radius ($0 < r \le 1 / 2$) packing and $(1 - 1 / (k + 1))$ approximation guarantee**:
   - Placing `k = ⌊1 / (2 * r)⌋₊` interior points at coordinates `r + 2 * i * r` on each edge
     together with all isolated vertices produces an `r`-independent set `I` of size
     `|V_iso| + k * |E|` such that `k * J.encard ≤ (k + 1) * I.encard` for every `r`-independent
     set `J` (`PaperLib.SimpleGraph.exists_isRIndependent_of_le_half`), yielding a `1 / 2`
     approximation guarantee (`PaperLib.SimpleGraph.rIndepNum_toMetricGraph_le_two_mul_packing`).
5. **Helly finiteness for continuous $0$-brambles**:
   - On any rayless unit-length metric graph $\Gamma = (V, E)$, every continuous `0`-bramble has a
     hitting set of cardinality at most `ENat.card V + ENat.card BEdge`, so
     `PaperLib.MetricGraph.rBrambleNum Γ 0 ≤ ENat.card V + ENat.card BEdge`
     (`PaperLib.MetricGraph.rBrambleNum_zero_le`).

## Main definitions

No new definitions are introduced; all public items are theorems about continuous-graph packing,
diameter, and brambles.

## Main results

- `PaperLib.MetricGraph.exists_vertex_pathEDist_le_half`
- `PaperLib.MetricGraph.IsRIndependent.encard_le_card_of_lt`
- `PaperLib.SimpleGraph.toMetricGraph_rIndepNum_one_le`,
  `PaperLib.SimpleGraph.emptyGraph_rIndepNum_one`
- `PaperLib.SimpleGraph.pathEDist_toMetricGraph_le_card_sub_one`
- `PaperLib.SimpleGraph.rIndepNum_toMetricGraph_le_one_of_le_two_mul`
- `PaperLib.SimpleGraph.ncard_le_card_add_div_of_isRIndependent`
- `PaperLib.SimpleGraph.exists_isRIndependent_of_le_half`
- `PaperLib.SimpleGraph.rIndepNum_toMetricGraph_le_two_mul_packing`
- `PaperLib.MetricGraph.pathEDist_eq_zero_iff`,
  `PaperLib.MetricGraph.IsContinuousSubtree.exists_vertex_or_subset_openEdgeSet`,
  `PaperLib.MetricGraph.rBrambleNum_zero_le`

## References

- G. Berkolaiko and P. Kuchment, *Introduction to Quantum Graphs*, AMS, 2012,
  DOI `10.1090/surv/186`.
- A. Grigoriev and K. Faulkner, *Combinatorial properties of continuous graphs: A survey of
  challenges, solutions and open problems*, `arXiv:2501.14554`, 2025,
  DOI `10.48550/arxiv.2501.14554`.
- T. A. Hartmann, S. Lendl, and G. J. Woeginger, *Continuous facility location on graphs*,
  Math. Program. **192** (2021), 207–227, DOI `10.1007/s10107-021-01646-x`.
- B. A. Reed, *Tree Width and Tangles: A New Connectivity Measure and Some Applications*,
  Surveys in Combinatorics, Cambridge Univ. Press, 1997, pp. 87–162,
  DOI `10.1017/cbo9780511662119.006`.
-/

public section

namespace PaperLib

open _root_.ENNReal _root_.Set

namespace MetricGraph

section PropositionOneAndZeroBramble

variable {V BEdge : Type*}

/-- Every point of a rayless unit-length metric graph `G` lies within `pathEDist` at most `1 / 2`
of some vertex `.vertex v`. -/
theorem exists_vertex_pathEDist_le_half (G : _root_.MetricGraph V BEdge Empty)
    [hG : IsUnitGraph G] (p : G.Point) :
    ∃ v : V, pathEDist G p (.vertex v) ≤ ENNReal.ofReal (1 / 2) := by
  rcases eq_vertex_or_edgeMap_of_ray_empty G p with ⟨v, rfl⟩ | ⟨e, t, ht, rfl⟩
  · exact ⟨v, by simp⟩
  · rw [hG.edgeLen_eq_one e] at ht
    rcases le_total t (1 / 2) with ht12 | ht12
    · refine ⟨G.src e, ?_⟩
      have hle : |(0 : ℝ) - t| ≤ 1 / 2 := by
        rw [zero_sub, abs_neg, abs_of_nonneg ht.1.le]; exact ht12
      simpa [G.edgeMap_zero e] using
        (pathEDist_edgeMap_le G e t 0).trans (ENNReal.ofReal_le_ofReal hle)
    · refine ⟨G.tgt e, ?_⟩
      have hle : |1 - t| ≤ 1 / 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le)]; linarith
      have h1 : G.edgeMap e 1 = .vertex (G.tgt e) := by
        simpa [hG.edgeLen_eq_one e] using G.edgeMap_edgeLen e
      simpa [h1] using (pathEDist_edgeMap_le G e t 1).trans (ENNReal.ofReal_le_ofReal hle)

/-- For `1 / 2 < r`, every `r`-independent set `I` in a rayless unit-length metric graph `G` has
cardinality at most `ENat.card V`. -/
theorem IsRIndependent.encard_le_card_of_lt (G : _root_.MetricGraph V BEdge Empty)
    [IsUnitGraph G] {r : ℝ} (hr : 1 / 2 < r) {I : Set G.Point} (hI : IsRIndependent G r I) :
    I.encard ≤ ENat.card V := by
  classical
  rw [isRIndependent_def] at hI
  let vOf : G.Point → V := fun p ↦ Classical.choose (exists_vertex_pathEDist_le_half G p)
  have hvOf : ∀ p : G.Point, pathEDist G p (.vertex (vOf p)) ≤ ENNReal.ofReal (1 / 2) :=
    fun p ↦ Classical.choose_spec (exists_vertex_pathEDist_le_half G p)
  have hinj : Set.InjOn vOf I := by
    intro p hp q hq hpq
    by_contra hne
    have hge : ENNReal.ofReal (2 * r) ≤ pathEDist G p q := hI hp hq hne
    have hle : pathEDist G p q ≤ 1 := by
      calc pathEDist G p q
          ≤ pathEDist G p (.vertex (vOf p)) + pathEDist G (.vertex (vOf p)) q :=
            pathEDist_triangle G _ _ _
        _ = pathEDist G p (.vertex (vOf p)) + pathEDist G q (.vertex (vOf q)) := by
            rw [hpq, pathEDist_comm G (.vertex (vOf q)) q]
        _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := add_le_add (hvOf p) (hvOf q)
        _ = 1 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hlt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (2 * r) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    exact absurd (hlt1.trans_le (hge.trans hle)) (lt_irrefl 1)
  calc I.encard
      = (vOf '' I).encard := hinj.encard_image.symm
    _ ≤ (Set.univ : Set V).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = ENat.card V := by simp [Set.encard_univ]

private noncomputable def tentFun (G : _root_.MetricGraph V BEdge Empty) [DecidableEq BEdge]
    (e₀ : BEdge) (u₀ d₀ : ℝ) : G.Point → ℝ :=
  G.mkFun (fun _ ↦ 0) (fun e t ↦ if e = e₀ then max 0 (d₀ - |t - u₀|) else 0)
    (fun r _ ↦ Empty.elim r)

private lemma tentFun_vertex (G : _root_.MetricGraph V BEdge Empty) [DecidableEq BEdge]
    (e₀ : BEdge) (u₀ d₀ : ℝ) (w : V) :
    tentFun G e₀ u₀ d₀ (.vertex w) = 0 := rfl

private lemma tentFun_edgeMap (G : _root_.MetricGraph V BEdge Empty) [hG : IsUnitGraph G]
    [DecidableEq BEdge] (e₀ : BEdge) {u₀ d₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hdu : d₀ ≤ u₀) (hd1 : d₀ ≤ 1 - u₀) (e : BEdge) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tentFun G e₀ u₀ d₀ (G.edgeMap e t) = if e = e₀ then max 0 (d₀ - |t - u₀|) else 0 := by
  have hf0 : ∀ e', (if e' = e₀ then max 0 (d₀ - |(0 : ℝ) - u₀|) else 0) = 0 := fun e' ↦ by
    split_ifs <;> simp [abs_of_nonneg hu₀.1.le, hdu]
  have hf1 : ∀ e', (if e' = e₀ then max 0 (d₀ - |G.edgeLen e' - u₀|) else 0) = 0 := fun e' ↦ by
    rw [hG.edgeLen_eq_one e']
    split_ifs <;> simp [abs_of_nonneg (sub_nonneg.mpr hu₀.2.le), hd1]
  exact G.mkFun_edgeMap _ _ _ e (hf0 e) (hf1 e)
    ⟨ht.1, by simpa [hG.edgeLen_eq_one e] using ht.2⟩

private lemma tentFun_abs_sub_le (G : _root_.MetricGraph V BEdge Empty) [hG : IsUnitGraph G]
    [DecidableEq BEdge] (e₀ : BEdge) {u₀ d₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hdu : d₀ ≤ u₀) (hd1 : d₀ ≤ 1 - u₀) {x y : G.Point} (γ : G.SegWalk x y) :
    |tentFun G e₀ u₀ d₀ y - tentFun G e₀ u₀ d₀ x| ≤ γ.length := by
  refine G.abs_sub_le_segWalk_length (fun e s hs t ht ↦ ?_) (fun r ↦ Empty.elim r) γ
  have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, by simpa [hG.edgeLen_eq_one e] using hs.2⟩
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by simpa [hG.edgeLen_eq_one e] using ht.2⟩
  rw [tentFun_edgeMap G e₀ hu₀ hdu hd1 e ht1, tentFun_edgeMap G e₀ hu₀ hdu hd1 e hs1]
  split_ifs
  · refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp [abs_nonneg]) ?_)
    rw [show d₀ - |t - u₀| - (d₀ - |s - u₀|) = -(|t - u₀| - |s - u₀|) by ring, abs_neg]
    exact (abs_abs_sub_abs_le_abs_sub (t - u₀) (s - u₀)).trans_eq (by ring_nf)
  · simp [abs_nonneg]

/-- Characterization of zero extended shortest-path distance in a rayless unit-length metric graph:
`pathEDist G p q = 0 ↔ p = q`. -/
@[simp, grind =]
theorem pathEDist_eq_zero_iff (G : _root_.MetricGraph V BEdge Empty) [hG : IsUnitGraph G]
    (p q : G.Point) : pathEDist G p q = 0 ↔ p = q := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ pathEDist_self G p⟩
  by_contra hne
  rcases eq_vertex_or_edgeMap_of_ray_empty G p with ⟨u, rfl⟩ | ⟨e₀, u, hu, rfl⟩
  · let fV : V → ℝ := fun w ↦ if w = u then 1 else 0
    let fE : BEdge → ℝ → ℝ := fun e t ↦
      if G.src e = u ∧ G.tgt e = u then max (1 - t) t
      else (1 - t) * fV (G.src e) + t * fV (G.tgt e)
    let f : G.Point → ℝ := G.mkFun fV fE (fun r _ ↦ Empty.elim r)
    have hf0 : ∀ e, fE e 0 = fV (G.src e) := fun e ↦ by
      dsimp only [fE, fV]; split_ifs <;> simp_all
    have hf1 : ∀ e, fE e (G.edgeLen e) = fV (G.tgt e) := fun e ↦ by
      rw [hG.edgeLen_eq_one e]; dsimp only [fE, fV]; split_ifs <;> simp_all
    have hedge : ∀ e : BEdge, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
        |f (G.edgeMap e t) - f (G.edgeMap e s)| ≤ |t - s| := by
      intro e s hs t ht
      dsimp only [f]
      rw [G.mkFun_edgeMap fV fE _ e (hf0 e) (hf1 e) ht,
        G.mkFun_edgeMap fV fE _ e (hf0 e) (hf1 e) hs]
      dsimp only [fE]
      split_ifs
      · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
          (by rw [show 1 - t - (1 - s) = -(t - s) by ring, abs_neg]) le_rfl)
      · have hsub : (1 - t) * fV (G.src e) + t * fV (G.tgt e) -
            ((1 - s) * fV (G.src e) + s * fV (G.tgt e)) =
            (t - s) * (fV (G.tgt e) - fV (G.src e)) := by ring
        rw [hsub, abs_mul]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        dsimp only [fV]; split_ifs <;> norm_num
    have hlow : (1 : ℝ≥0∞) ≤ pathEDist G (.vertex u) q ∨
        ∃ ε > (0 : ℝ), ENNReal.ofReal ε ≤ pathEDist G (.vertex u) q := by
      rcases eq_vertex_or_edgeMap_of_ray_empty G q with ⟨w, rfl⟩ | ⟨e, t, ht, rfl⟩
      · have hwu : w ≠ u := fun h ↦ hne (congrArg _root_.MetricGraph.Point.vertex h.symm)
        refine Or.inl ?_
        rw [le_pathEDist_iff_segWalk]
        intro γ
        have hb := G.abs_sub_le_segWalk_length hedge (fun r ↦ Empty.elim r) γ
        have hfu : f (.vertex u) = 1 := by simp [f, fV]
        have hfw : f (.vertex w) = 0 := by simp [f, fV, hwu]
        rw [hfu, hfw, zero_sub, abs_neg, abs_one] at hb
        simpa using ENNReal.ofReal_le_ofReal hb
      · rw [hG.edgeLen_eq_one e] at ht
        have hfq_lt : f (G.edgeMap e t) < 1 := by
          dsimp only [f]
          rw [G.mkFun_edgeMap fV fE _ e (hf0 e) (hf1 e)
            ⟨ht.1.le, by simpa [hG.edgeLen_eq_one e] using ht.2.le⟩]
          dsimp only [fE, fV]
          split_ifs with h1 h2 h3
          · exact max_lt (by linarith [ht.1]) ht.2
          · exact False.elim (h1 ⟨h2, h3⟩)
          · nlinarith [ht.1, ht.2]
          · nlinarith [ht.1, ht.2]
          · linarith
        refine Or.inr ⟨1 - f (G.edgeMap e t), sub_pos.mpr hfq_lt, ?_⟩
        rw [le_pathEDist_iff_segWalk]
        intro γ
        refine ENNReal.ofReal_le_ofReal ?_
        have hb := G.abs_sub_le_segWalk_length hedge (fun r ↦ Empty.elim r) γ
        have hfu : f (.vertex u) = 1 := by simp [f, fV]
        rw [hfu, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfq_lt.le)] at hb
        exact hb
    rcases hlow with h1 | ⟨ε, hε, hle⟩
    · rw [h0] at h1; norm_num at h1
    · rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
      linarith
  · rw [hG.edgeLen_eq_one e₀] at hu
    let d₀ := min u (1 - u)
    have hd₀ : 0 < d₀ := lt_min hu.1 (sub_pos.mpr hu.2)
    have hdu : d₀ ≤ u := min_le_left _ _
    have hd1 : d₀ ≤ 1 - u := min_le_right _ _
    let f := tentFun G e₀ u d₀
    have hfp : f (G.edgeMap e₀ u) = d₀ := by
      dsimp only [f]
      rw [tentFun_edgeMap G e₀ hu hdu hd1 e₀ ⟨hu.1.le, hu.2.le⟩]
      simp [hd₀.le]
    have hfq : f q < d₀ := by
      rcases eq_vertex_or_edgeMap_of_ray_empty G q with ⟨w, rfl⟩ | ⟨e₁, v, hv, rfl⟩
      · simpa [f, tentFun_vertex] using hd₀
      · rw [hG.edgeLen_eq_one e₁] at hv
        dsimp only [f]
        rw [tentFun_edgeMap G e₀ hu hdu hd1 e₁ ⟨hv.1.le, hv.2.le⟩]
        split_ifs with he
        · subst he
          have hvu : v ≠ u := fun h ↦ hne (congrArg (G.edgeMap e₁) h.symm)
          exact max_lt hd₀ (sub_lt_self d₀ (abs_pos.mpr (sub_ne_zero.mpr hvu)))
        · exact hd₀
    have hle : ENNReal.ofReal (d₀ - f q) ≤ pathEDist G (G.edgeMap e₀ u) q := by
      rw [le_pathEDist_iff_segWalk]
      intro γ
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : |f q - f (G.edgeMap e₀ u)| ≤ γ.length := tentFun_abs_sub_le G e₀ hu hdu hd1 γ
      rw [hfp, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfq.le)] at hb
      exact hb
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith

private lemma pathEDist_ge_of_edgeMap_Ioo_notMem (G : _root_.MetricGraph V BEdge Empty)
    [hG : IsUnitGraph G] (e₀ : BEdge) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo 0 1) {z : G.Point}
    (hz : z ∉ G.openEdgeSet e₀) :
    ENNReal.ofReal (min u₀ (1 - u₀)) ≤ pathEDist G (G.edgeMap e₀ u₀) z := by
  classical
  let d₀ := min u₀ (1 - u₀)
  have hdu : d₀ ≤ u₀ := min_le_left _ _
  have hd1 : d₀ ≤ 1 - u₀ := min_le_right _ _
  let f := tentFun G e₀ u₀ d₀
  have hfp : f (G.edgeMap e₀ u₀) = d₀ := by
    dsimp only [f]
    rw [tentFun_edgeMap G e₀ hu₀ hdu hd1 e₀ ⟨hu₀.1.le, hu₀.2.le⟩]
    simp [d₀, hu₀.1.le, sub_nonneg.mpr hu₀.2.le]
  have hfz : f z = 0 := by
    rcases eq_vertex_or_edgeMap_of_ray_empty G z with ⟨w, rfl⟩ | ⟨e₁, v, hv, rfl⟩
    · exact tentFun_vertex G e₀ u₀ d₀ w
    · have he : e₁ ≠ e₀ := by
        intro heq
        subst heq
        rw [G.edgeMap_coe_Ioo e₁ ⟨v, hv⟩] at hz
        exact hz (G.edge_mem_openEdgeSet e₁ ⟨v, hv⟩)
      rw [hG.edgeLen_eq_one e₁] at hv
      dsimp only [f]
      rw [tentFun_edgeMap G e₀ hu₀ hdu hd1 e₁ ⟨hv.1.le, hv.2.le⟩]
      simp [he]
  rw [le_pathEDist_iff_segWalk]
  intro γ
  refine ENNReal.ofReal_le_ofReal ?_
  have hb : |f z - f (G.edgeMap e₀ u₀)| ≤ γ.length := tentFun_abs_sub_le G e₀ hu₀ hdu hd1 γ
  rw [hfp, hfz, zero_sub, abs_neg, abs_of_nonneg (by simp [d₀, hu₀.1.le, hu₀.2.le])] at hb
  exact hb

private lemma pathEDist_ge_min_edgeMap_Ioo (G : _root_.MetricGraph V BEdge Empty)
    [hG : IsUnitGraph G] (e₀ : BEdge) {u₀ v₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo 0 1) (hv₀ : v₀ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (min |v₀ - u₀| (min u₀ (1 - u₀))) ≤
      pathEDist G (G.edgeMap e₀ u₀) (G.edgeMap e₀ v₀) := by
  classical
  let d₀ := min |v₀ - u₀| (min u₀ (1 - u₀))
  rcases le_total d₀ 0 with hd0 | hd0
  · exact (ENNReal.ofReal_eq_zero.mpr hd0).symm ▸ bot_le
  · have hdu : d₀ ≤ u₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hd1 : d₀ ≤ 1 - u₀ := (min_le_right _ _).trans (min_le_right _ _)
    let f := tentFun G e₀ u₀ d₀
    have hfu : f (G.edgeMap e₀ u₀) = d₀ := by
      dsimp only [f]
      rw [tentFun_edgeMap G e₀ hu₀ hdu hd1 e₀ ⟨hu₀.1.le, hu₀.2.le⟩]
      simp [hd0]
    have hfv : f (G.edgeMap e₀ v₀) = 0 := by
      dsimp only [f]
      rw [tentFun_edgeMap G e₀ hu₀ hdu hd1 e₀ ⟨hv₀.1.le, hv₀.2.le⟩]
      simp only [↓reduceIte, max_eq_left_iff, sub_nonpos]
      exact min_le_left _ _
    rw [le_pathEDist_iff_segWalk]
    intro γ
    refine ENNReal.ofReal_le_ofReal ?_
    have hb : |f (G.edgeMap e₀ v₀) - f (G.edgeMap e₀ u₀)| ≤ γ.length :=
      tentFun_abs_sub_le G e₀ hu₀ hdu hd1 γ
    rw [hfu, hfv, zero_sub, abs_neg, abs_of_nonneg hd0] at hb
    exact hb

/-- Every continuous subtree `T` in a rayless unit-length metric graph either contains at least one
vertex or lies entirely inside `G.openEdgeSet e` for a single bounded edge `e`. -/
theorem IsContinuousSubtree.exists_vertex_or_subset_openEdgeSet
    (G : _root_.MetricGraph V BEdge Empty) [hG : IsUnitGraph G] {T : Set G.Point}
    (hT : IsContinuousSubtree G T) :
    (∃ v : V, _root_.MetricGraph.Point.vertex v ∈ T) ∨ ∃ e : BEdge, T ⊆ G.openEdgeSet e := by
  by_cases hv : ∃ v : V, _root_.MetricGraph.Point.vertex v ∈ T
  · exact Or.inl hv
  · push Not at hv
    rw [isContinuousSubtree_def, isPathConnectedSubset_def] at hT
    obtain ⟨x₀, hx₀⟩ := hT.1
    rcases eq_vertex_or_edgeMap_of_ray_empty G x₀ with ⟨v, rfl⟩ | ⟨e₀, t₀, ht₀, rfl⟩
    · exact False.elim (hv v hx₀)
    · refine Or.inr ⟨e₀, fun y hy ↦ ?_⟩
      obtain ⟨L, γ, hL, hγ, hγ0, hγL, hγsub⟩ := hT.2.2.1 _ hx₀ y hy
      rw [isContinuousCurveOn_def] at hγ
      let U : Set (Set.Icc (0 : ℝ) L) := {t | γ t.1 ∈ G.openEdgeSet e₀}
      have hU_open : IsOpen U := by
        rw [Metric.isOpen_iff]
        rintro ⟨t₀', ht₀'⟩ ht₀U
        obtain ⟨u₀, hgu₀⟩ := ht₀U
        have hgu₀' : G.edgeMap e₀ u₀.1 = γ t₀' := (G.edgeMap_coe_Ioo e₀ u₀).trans hgu₀
        have hu₀ : u₀.1 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hG.edgeLen_eq_one e₀] using u₀.2
        let ε := min u₀.1 (1 - u₀.1)
        have hε : 0 < ε := lt_min hu₀.1 (sub_pos.mpr hu₀.2)
        obtain ⟨δ, hδ, hdist⟩ := hγ t₀' ht₀' ε hε
        refine ⟨δ, hδ, fun ⟨t, ht⟩ htd ↦ ?_⟩
        by_contra hnot
        have hlt := hdist t ht (by simpa [Subtype.dist_eq, Real.dist_eq] using htd)
        rw [← hgu₀'] at hlt
        exact absurd (hlt.trans_le (pathEDist_ge_of_edgeMap_Ioo_notMem G e₀ hu₀ hnot))
          (lt_irrefl _)
      have hU_closed : IsClosed U := by
        rw [← isOpen_compl_iff, Metric.isOpen_iff]
        rintro ⟨t₀', ht₀'⟩ ht₀c
        have hmemT : γ t₀' ∈ T := hγsub ⟨t₀', ht₀', rfl⟩
        rcases eq_vertex_or_edgeMap_of_ray_empty G (γ t₀') with ⟨v, hv_eq⟩ |
          ⟨e₁, u₁, hu₁, hgu₁⟩
        · exact False.elim (hv v (hv_eq ▸ hmemT))
        · have he10 : e₁ ≠ e₀ := by
            intro heq
            subst heq
            exact ht₀c (by
              dsimp only [U, Set.mem_ofPred_eq]
              rw [hgu₁, G.edgeMap_coe_Ioo e₁ ⟨u₁, hu₁⟩]
              exact G.edge_mem_openEdgeSet e₁ ⟨u₁, hu₁⟩)
          have hu₁' : u₁ ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hG.edgeLen_eq_one e₁] using hu₁
          let ε := min u₁ (1 - u₁)
          have hε : 0 < ε := lt_min hu₁'.1 (sub_pos.mpr hu₁'.2)
          obtain ⟨δ, hδ, hdist⟩ := hγ t₀' ht₀' ε hε
          refine ⟨δ, hδ, fun ⟨t, ht⟩ htd htU ↦ ?_⟩
          have hnot1 : γ t ∉ G.openEdgeSet e₁ := fun hmem1 ↦
            Set.disjoint_left.mp (G.disjoint_openEdgeSet he10) hmem1 htU
          have hlt := hdist t ht (by simpa [Subtype.dist_eq, Real.dist_eq] using htd)
          rw [hgu₁] at hlt
          exact absurd (hlt.trans_le (pathEDist_ge_of_edgeMap_Ioo_notMem G e₁ hu₁' hnot1))
            (lt_irrefl _)
      have h0_mem : (⟨0, ⟨le_rfl, hL⟩⟩ : Set.Icc (0 : ℝ) L) ∈ U := by
        have hmem : G.edgeMap e₀ t₀ ∈ G.openEdgeSet e₀ := by
          rw [G.edgeMap_coe_Ioo e₀ ⟨t₀, ht₀⟩]
          exact G.edge_mem_openEdgeSet e₀ ⟨t₀, ht₀⟩
        simp only [U, Set.mem_ofPred_eq, hγ0, hmem]
      let _ : PreconnectedSpace (Set.Icc (0 : ℝ) L) :=
        Subtype.preconnectedSpace (isConnected_Icc hL).isPreconnected
      have hcl : IsClopen U := ⟨hU_closed, hU_open⟩
      have hU_univ : U = Set.univ := hcl.eq_univ ⟨_, h0_mem⟩
      have hL_mem : (⟨L, ⟨hL, le_rfl⟩⟩ : Set.Icc (0 : ℝ) L) ∈ U := hU_univ ▸ Set.mem_univ _
      exact hγL ▸ hL_mem

private lemma continuousOn_of_subset_openEdgeSet (G : _root_.MetricGraph V BEdge Empty)
    [hG : IsUnitGraph G] {γ : ℝ → G.Point} {L : ℝ}
    (hγ : IsContinuousCurveOn G γ (Set.Icc 0 L)) (e₀ : BEdge)
    (hsub : γ '' Set.Icc 0 L ⊆ G.openEdgeSet e₀) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 L) ∧
      ∀ t ∈ Set.Icc 0 L, f t ∈ Set.Ioo (0 : ℝ) 1 ∧ γ t = G.edgeMap e₀ (f t) := by
  classical
  rw [isContinuousCurveOn_def] at hγ
  have hmem : ∀ t ∈ Set.Icc 0 L, ∃ u ∈ Set.Ioo (0 : ℝ) 1, γ t = G.edgeMap e₀ u := by
    intro t ht
    obtain ⟨u, hgu⟩ := hsub ⟨t, ht, rfl⟩
    have hu1 : u.1 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hG.edgeLen_eq_one e₀] using u.2
    exact ⟨u.1, hu1, hgu.symm.trans (G.edgeMap_coe_Ioo e₀ u).symm⟩
  choose g hg_mem hg_eq using hmem
  let f : ℝ → ℝ := fun t ↦ if ht : t ∈ Set.Icc 0 L then g t ht else 0
  have hf_mem : ∀ t ∈ Set.Icc 0 L, f t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht ↦ by
    simp only [f, ht, ↓reduceDIte]; exact hg_mem t ht
  have hf_eq : ∀ t ∈ Set.Icc 0 L, γ t = G.edgeMap e₀ (f t) := fun t ht ↦ by
    simp only [f, ht, ↓reduceDIte]; exact hg_eq t ht
  refine ⟨f, fun t₀ ht₀ ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_,
    fun t ht ↦ ⟨hf_mem t ht, hf_eq t ht⟩⟩
  have hu₀ : f t₀ ∈ Set.Ioo (0 : ℝ) 1 := hf_mem t₀ ht₀
  let ε' := min ε (min (f t₀) (1 - f t₀))
  have hε' : 0 < ε' := lt_min hε (lt_min hu₀.1 (sub_pos.mpr hu₀.2))
  obtain ⟨δ, hδ, hdist⟩ := hγ t₀ ht₀ ε' hε'
  refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
  have hd := hdist t ht (by simpa [Real.dist_eq] using htd)
  rw [hf_eq t₀ ht₀, hf_eq t ht] at hd
  have hlow := pathEDist_ge_min_edgeMap_Ioo G e₀ hu₀ (hf_mem t ht)
  have hlt_min : min |f t - f t₀| (min (f t₀) (1 - f t₀)) < ε' :=
    (ENNReal.ofReal_lt_ofReal_iff hε').mp (lt_of_le_of_lt hlow hd)
  have habs : |f t - f t₀| < ε' := by
    rcases min_lt_iff.mp hlt_min with h1 | h2
    · exact h1
    · exact False.elim (h2.not_ge (min_le_right _ _))
  rw [Real.dist_eq]
  exact lt_of_lt_of_le habs (min_le_left _ _)

private lemma edgeMap_inj_of_Ioo (G : _root_.MetricGraph V BEdge Empty) [hG : IsUnitGraph G]
    (e : BEdge) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : G.edgeMap e s₁ = G.edgeMap e s₂) : s₁ = s₂ := by
  have hs₁' : s₁ ∈ Set.Ioo (0 : ℝ) (G.edgeLen e) := by simpa [hG.edgeLen_eq_one e] using hs₁
  have hs₂' : s₂ ∈ Set.Ioo (0 : ℝ) (G.edgeLen e) := by simpa [hG.edgeLen_eq_one e] using hs₂
  rw [G.edgeMap_coe_Ioo e ⟨s₁, hs₁'⟩, G.edgeMap_coe_Ioo e ⟨s₂, hs₂'⟩] at heq
  injection heq with _ hval
  exact Subtype.mk.inj hval

/-- **Helly Finiteness for Continuous $0$-Brambles**: on any rayless unit-length metric graph
`G = (V, E)`, every continuous `0`-bramble `ℬ` has a hitting set of cardinality at most
`ENat.card V + ENat.card BEdge`, and hence `rBrambleNum G 0 ≤ ENat.card V + ENat.card BEdge`. -/
theorem rBrambleNum_zero_le (G : _root_.MetricGraph V BEdge Empty) [hG : IsUnitGraph G] :
    rBrambleNum G 0 ≤ ENat.card V + ENat.card BEdge := by
  classical
  rw [rBrambleNum_def, iSup₂_le_iff]
  intro ℬ hℬ
  rw [isRBramble_def] at hℬ
  have hinter : ∀ T₁ ∈ ℬ, ∀ T₂ ∈ ℬ, (T₁ ∩ T₂).Nonempty := by
    intro T₁ hT₁ T₂ hT₂
    obtain ⟨p, hp, q, hq, hpq⟩ := hℬ.2 T₁ hT₁ T₂ hT₂
    rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, pathEDist_eq_zero_iff G] at hpq
    exact ⟨p, hp, hpq ▸ hq⟩
  let ℬ_edge : BEdge → Set (Set G.Point) := fun e ↦ {T ∈ ℬ | T ⊆ G.openEdgeSet e}
  have hedge_hit : ∀ e : BEdge, ∃ p : G.Point, ∀ T ∈ ℬ_edge e, p ∈ T := by
    intro e
    by_cases hne : (ℬ_edge e).Nonempty
    · let S : Set G.Point → Set ℝ := fun T ↦ {s ∈ Set.Ioo (0 : ℝ) 1 | G.edgeMap e s ∈ T}
      have hS_ne : ∀ T ∈ ℬ_edge e, (S T).Nonempty := by
        rintro T ⟨hT, hsub⟩
        have hTtree := hℬ.1 T hT
        rw [isContinuousSubtree_def] at hTtree
        obtain ⟨x, hx⟩ := hTtree.1
        obtain ⟨u, hu⟩ := hsub hx
        have hu1 : u.1 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hG.edgeLen_eq_one e] using u.2
        exact ⟨u.1, hu1, by rw [G.edgeMap_coe_Ioo e u, hu]; exact hx⟩
      have hS_compact : ∀ T ∈ ℬ_edge e, IsCompact (S T) := by
        rintro T ⟨hT, hsub⟩
        have hTtree := hℬ.1 T hT
        rw [isContinuousSubtree_def, isContinuousSubgraph_def] at hTtree
        obtain ⟨k, P, hP, hTeq⟩ := hTtree.2.1
        simp only [isContinuousPath_def] at hP
        choose p q L γ _ hγ _ _ _ hPeq using hP
        have hsub_i : ∀ i : Fin k, γ i '' Set.Icc 0 (L i) ⊆ G.openEdgeSet e :=
          fun i ↦ ((hPeq i ▸ hTeq.symm ▸ Set.subset_iUnion P i)).trans hsub
        choose f hf_cont hf_prop using fun i ↦
          continuousOn_of_subset_openEdgeSet G (hγ i) e (hsub_i i)
        have hSeq : S T = ⋃ i : Fin k, f i '' Set.Icc 0 (L i) := by
          ext s
          simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
          constructor
          · rintro ⟨hs, hsT⟩
            rw [hTeq, Set.mem_iUnion] at hsT
            obtain ⟨i, hi⟩ := hsT
            rw [hPeq i] at hi
            obtain ⟨t, ht, hgt⟩ := hi
            refine ⟨i, t, ht, ?_⟩
            have hst : G.edgeMap e (f i t) = G.edgeMap e s := (hf_prop i t ht).2.symm.trans hgt
            exact edgeMap_inj_of_Ioo G e (hf_prop i t ht).1 hs hst
          · rintro ⟨i, t, ht, rfl⟩
            refine ⟨(hf_prop i t ht).1, ?_⟩
            rw [hTeq, Set.mem_iUnion]
            refine ⟨i, ?_⟩
            rw [hPeq i]
            exact ⟨t, ht, (hf_prop i t ht).2⟩
        rw [hSeq]
        exact isCompact_iUnion fun i ↦ isCompact_Icc.image_of_continuousOn (hf_cont i)
      have hS_ord : ∀ T ∈ ℬ_edge e, Set.OrdConnected (S T) := by
        rintro T ⟨hT, hsub⟩
        refine ⟨fun x hx y hy z hz ↦ ?_⟩
        have hTtree := hℬ.1 T hT
        rw [isContinuousSubtree_def, isPathConnectedSubset_def] at hTtree
        obtain ⟨L, γ, hL, hγ, hγ0, hγL, hγsub⟩ := hTtree.2.2.1 _ hx.2 _ hy.2
        obtain ⟨f, hf_cont, hf_prop⟩ :=
          continuousOn_of_subset_openEdgeSet G hγ e (hγsub.trans hsub)
        have hf0 : f 0 = x := by
          simpa using edgeMap_inj_of_Ioo G e (hf_prop 0 ⟨le_rfl, hL⟩).1 hx.1
            ((hf_prop 0 ⟨le_rfl, hL⟩).2.symm.trans hγ0)
        have hfL : f L = y := by
          simpa using edgeMap_inj_of_Ioo G e (hf_prop L ⟨hL, le_rfl⟩).1 hy.1
            ((hf_prop L ⟨hL, le_rfl⟩).2.symm.trans hγL)
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hL hf_cont (hf0 ▸ hfL ▸ hz)
        exact ⟨hft ▸ (hf_prop t ht).1, hγsub ⟨t, ht, hft ▸ (hf_prop t ht).2⟩⟩
      let a : Set G.Point → ℝ := fun T ↦ sInf (S T)
      let b : Set G.Point → ℝ := fun T ↦ sSup (S T)
      have ha_mem : ∀ T ∈ ℬ_edge e, a T ∈ S T :=
        fun T hT ↦ (hS_compact T hT).sInf_mem (hS_ne T hT)
      have hb_mem : ∀ T ∈ ℬ_edge e, b T ∈ S T :=
        fun T hT ↦ (hS_compact T hT).sSup_mem (hS_ne T hT)
      have hab_inter : ∀ T₁ ∈ ℬ_edge e, ∀ T₂ ∈ ℬ_edge e, a T₁ ≤ b T₂ := by
        intro T₁ hT₁ T₂ hT₂
        obtain ⟨z, hz₁, hz₂⟩ := hinter T₁ hT₁.1 T₂ hT₂.1
        obtain ⟨u, hu⟩ := hT₁.2 hz₁
        have hu1 : u.1 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [hG.edgeLen_eq_one e] using u.2
        have hz_eq : G.edgeMap e u.1 = z := by rw [G.edgeMap_coe_Ioo e u]; exact hu
        have huS₁ : u.1 ∈ S T₁ := ⟨hu1, hz_eq.symm ▸ hz₁⟩
        have huS₂ : u.1 ∈ S T₂ := ⟨hu1, hz_eq.symm ▸ hz₂⟩
        exact (csInf_le (hS_compact T₁ hT₁).bddBelow huS₁).trans
          (le_csSup (hS_compact T₂ hT₂).bddAbove huS₂)
      obtain ⟨T₀, hT₀⟩ := hne
      let A : Set ℝ := a '' ℬ_edge e
      let tStar : ℝ := sSup A
      have hA_ne : A.Nonempty := ⟨a T₀, T₀, hT₀, rfl⟩
      have hA_bdd : BddAbove A := ⟨b T₀, by rintro _ ⟨T, hT, rfl⟩; exact hab_inter T hT T₀ hT₀⟩
      refine ⟨G.edgeMap e tStar, fun T hT ↦ ?_⟩
      have ht_ge : a T ≤ tStar := le_csSup hA_bdd ⟨T, hT, rfl⟩
      have ht_le : tStar ≤ b T :=
        csSup_le hA_ne (by rintro _ ⟨T', hT', rfl⟩; exact hab_inter T' hT' T hT)
      have hIcc : tStar ∈ Set.Icc (a T) (b T) := ⟨ht_ge, ht_le⟩
      exact ((hS_ord T hT).out (ha_mem T hT) (hb_mem T hT) hIcc).2
    · exact ⟨.vertex (G.src e), fun T hT ↦ False.elim (hne ⟨T, hT⟩)⟩
  choose p_edge hp_edge using hedge_hit
  let H : Set G.Point := (Set.range _root_.MetricGraph.Point.vertex) ∪ (Set.range p_edge)
  have hhit : IsBrambleHittingSet ℬ H := by
    rw [isBrambleHittingSet_def]
    intro T hT
    rcases IsContinuousSubtree.exists_vertex_or_subset_openEdgeSet G (hℬ.1 T hT) with
      ⟨v, hv⟩ | ⟨e, he⟩
    · exact ⟨.vertex v, Or.inl ⟨v, rfl⟩, hv⟩
    · exact ⟨p_edge e, Or.inr ⟨e, rfl⟩, hp_edge e T ⟨hT, he⟩⟩
  refine hhit.brambleOrder_le.trans ?_
  calc H.encard
      ≤ (Set.range _root_.MetricGraph.Point.vertex).encard + (Set.range p_edge).encard :=
        Set.encard_union_le _ _
    _ ≤ ENat.card V + ENat.card BEdge := by
        refine add_le_add ?_ ?_
        · rw [← Set.image_univ]
          exact (Set.encard_image_le _ Set.univ).trans (by simp [Set.encard_univ])
        · rw [← Set.image_univ]
          exact (Set.encard_image_le _ Set.univ).trans (by simp [Set.encard_univ])

end PropositionOneAndZeroBramble

end MetricGraph

namespace SimpleGraph

section PropositionOne

variable {V : Type*}

/-- **Proposition 1 (Upper Bound)**: for any simple graph `G = (V, E)`, every `1`-independent set
in `toMetricGraph G` has cardinality at most `ENat.card V`. -/
theorem toMetricGraph_rIndepNum_one_le (G : _root_.SimpleGraph V) :
    MetricGraph.rIndepNum (toMetricGraph G) 1 ≤ ENat.card V := by
  rw [MetricGraph.rIndepNum_le_iff]
  intro I hI
  exact MetricGraph.IsRIndependent.encard_le_card_of_lt (toMetricGraph G) (by norm_num) hI

/-- **Proposition 1 (Tightness)**: on the edgeless graph `_root_.SimpleGraph.emptyGraph V`, the
`1`-independence number attains `ENat.card V`. -/
theorem emptyGraph_rIndepNum_one (V : Type*) :
    MetricGraph.rIndepNum (toMetricGraph (_root_.SimpleGraph.emptyGraph V)) 1 = ENat.card V := by
  refine le_antisymm (toMetricGraph_rIndepNum_one_le (_root_.SimpleGraph.emptyGraph V)) ?_
  have hind : (_root_.SimpleGraph.emptyGraph V).IsIndepSet Set.univ := fun u _ v _ _ hadj ↦ hadj
  have hrind : MetricGraph.IsRIndependent (toMetricGraph (_root_.SimpleGraph.emptyGraph V)) 1
      ((_root_.MetricGraph.Point.vertex :
        V → (toMetricGraph (_root_.SimpleGraph.emptyGraph V)).Point) '' Set.univ) :=
    (isRIndependent_one_image_vertex_iff (_root_.SimpleGraph.emptyGraph V) Set.univ).mpr hind
  have heq :
      ((_root_.MetricGraph.Point.vertex :
        V → (toMetricGraph (_root_.SimpleGraph.emptyGraph V)).Point) '' Set.univ).encard =
        ENat.card V := by
    have hinj : Function.Injective
        (_root_.MetricGraph.Point.vertex :
          V → (toMetricGraph (_root_.SimpleGraph.emptyGraph V)).Point) :=
      fun _ _ h ↦ _root_.MetricGraph.Point.vertex.inj h
    rw [Set.image_univ, hinj.encard_range]
  exact heq ▸ MetricGraph.IsRIndependent.le_rIndepNum hrind

end PropositionOne

section DiameterAndLargeR

variable {V : Type*} (G : _root_.SimpleGraph V) [Fintype V]

private lemma pathEDist_toMetricGraphEdge_Icc_le_card_sub_one (hconn : G.Connected)
    (hnt : Nontrivial V) {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G h₁ s)
        (toMetricGraphEdge G h₂ t) ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) - 1) := by
  classical
  let _ := hnt
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have h1n : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hcard_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
    linarith
  by_cases hs12 : s(u₁, v₁) = s(u₂, v₂)
  · rcases Sym2.eq_iff.mp hs12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine (pathEDist_toMetricGraphEdge_le G h₁ s t).trans (ENNReal.ofReal_le_ofReal ?_)
      have habs : |t - s| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      exact habs.trans h1n
    · rw [toMetricGraphEdge_symm G h₁ t]
      refine (pathEDist_toMetricGraphEdge_le G h₁ s (1 - t)).trans (ENNReal.ofReal_le_ofReal ?_)
      have habs : |(1 - t) - s| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      exact habs.trans h1n
  · let P : ℕ → Prop := fun k ↦
      ∃ a ∈ ({u₁, v₁} : Finset V), ∃ b ∈ ({u₂, v₂} : Finset V),
        ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
    have hex : ∃ k, P k := by
      obtain ⟨p, hp⟩ := (hconn u₁ u₂).exists_isPath
      exact ⟨p.length, u₁, by simp, u₂, by simp, p, hp, rfl⟩
    let k := Nat.find hex
    obtain ⟨a, ha, b, hb, p, hp, hlen⟩ := Nat.find_spec hex
    let a' : V := if a = u₁ then v₁ else u₁
    have haa' : G.Adj a a' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simpa [a'] using h₁
      · simp only [a', h₁.ne.symm, ↓reduceIte]; exact h₁.symm
    let b' : V := if b = u₂ then v₂ else u₂
    have hbb' : G.Adj b b' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · simpa [b'] using h₂
      · simp only [b', h₂.ne.symm, ↓reduceIte]; exact h₂.symm
    have ha'_mem : a' ∈ ({u₁, v₁} : Finset V) := by
      dsimp only [a']; split_ifs <;> simp
    have hb'_mem : b' ∈ ({u₂, v₂} : Finset V) := by
      dsimp only [b']; split_ifs <;> simp
    have ha'_not : a' ∉ p.support := by
      intro ha'
      have hlt : (p.dropUntil a' ha').length < k := by
        have hsum := congrArg _root_.SimpleGraph.Walk.length (p.take_spec ha')
        rw [_root_.SimpleGraph.Walk.length_append] at hsum
        have hpos : 0 < (p.takeUntil a' ha').length := by
          by_contra h0
          have heq0 : (p.takeUntil a' ha').length = 0 := Nat.eq_zero_of_not_pos h0
          have hnil : (p.takeUntil a' ha').Nil :=
            (_root_.SimpleGraph.Walk.length_eq_zero_iff).mp heq0
          exact haa'.ne ((p.nil_takeUntil ha').mp hnil)
        omega
      exact Nat.find_min hex hlt ⟨a', ha'_mem, b, hb, p.dropUntil a' ha', hp.dropUntil ha', rfl⟩
    have hb'_not : b' ∉ p.support := by
      intro hb'
      have hlt : (p.takeUntil b' hb').length < k := by
        have hsum := congrArg _root_.SimpleGraph.Walk.length (p.take_spec hb')
        rw [_root_.SimpleGraph.Walk.length_append] at hsum
        have hpos : 0 < (p.dropUntil b' hb').length := by
          by_contra h0
          have heq0 : (p.dropUntil b' hb').length = 0 := Nat.eq_zero_of_not_pos h0
          have hnil : (p.dropUntil b' hb').Nil :=
            (_root_.SimpleGraph.Walk.length_eq_zero_iff).mp heq0
          exact hbb'.ne.symm hnil.eq
        omega
      exact Nat.find_min hex hlt ⟨a, ha, b', hb'_mem, p.takeUntil b' hb', hp.takeUntil hb', rfl⟩
    have hsup_len : p.support.length = k + 1 := by rw [p.length_support, hlen]
    have h12' : s(a, a') ≠ s(b, b') := by
      have haa_eq : s(a, a') = s(u₁, v₁) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · simp [a']
        · simp [a', h₁.ne.symm, Sym2.eq_swap]
      have hbb_eq : s(b, b') = s(u₂, v₂) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · simp [b']
        · simp [b', h₂.ne.symm, Sym2.eq_swap]
      rwa [haa_eq, hbb_eq]
    let s_a : ℝ := if a = u₁ then s else 1 - s
    have hsa_mem : s_a ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [s_a]; split_ifs
      · exact hs
      · exact ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩
    have hz₁_eq : toMetricGraphEdge G h₁ s = toMetricGraphEdge G haa' s_a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [a', s_a]
      · simp only [a', s_a, h₁.ne.symm, ↓reduceIte]
        rw [toMetricGraphEdge_symm G h₁ (1 - s), _root_.sub_sub_cancel]
    let t_b : ℝ := if b = u₂ then t else 1 - t
    have htb_mem : t_b ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [t_b]; split_ifs
      · exact ht
      · exact ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have hz₂_eq : toMetricGraphEdge G h₂ t = toMetricGraphEdge G hbb' t_b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · simp [b', t_b]
      · simp only [b', t_b, h₂.ne.symm, ↓reduceIte]
        rw [toMetricGraphEdge_symm G h₂ (1 - t), _root_.sub_sub_cancel]
    rw [hz₁_eq, hz₂_eq]
    by_cases hab' : a' = b'
    · have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
        have hlen0 : p.length = 0 := hlen.trans hk0'
        have hab : a = b := _root_.SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        apply h12'
        rw [hab, hab']
      have hnd : (a' :: p.support).Nodup := List.nodup_cons.mpr ⟨ha'_not, hp.support_nodup⟩
      have hcard_ge : k + 2 ≤ Fintype.card V := by
        have hle : (a' :: p.support).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnd, List.length_cons, hsup_len] at hle
        exact hle
      have hdist2 : MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G haa' s_a)
          (toMetricGraphEdge G hbb' t_b) ≤ ENNReal.ofReal 2 := by
        calc MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G haa' s_a)
              (toMetricGraphEdge G hbb' t_b)
            ≤ MetricGraph.pathEDist (toMetricGraph G) (toMetricGraphEdge G haa' s_a) (.vertex a') +
                MetricGraph.pathEDist (toMetricGraph G) (.vertex a')
                  (toMetricGraphEdge G hbb' t_b) :=
              MetricGraph.pathEDist_triangle (toMetricGraph G) _ (.vertex a') _
          _ ≤ ENNReal.ofReal |1 - s_a| + ENNReal.ofReal |t_b - 1| := by
              refine add_le_add ?_ ?_
              · simpa [toMetricGraphEdge_one G haa'] using
                  pathEDist_toMetricGraphEdge_le G haa' s_a 1
              · rw [hab']
                simpa [toMetricGraphEdge_one G hbb'] using
                  pathEDist_toMetricGraphEdge_le G hbb' 1 t_b
          _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := by
              refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
              · rw [abs_of_nonneg (sub_nonneg.mpr hsa_mem.2)]; exact sub_le_self 1 hsa_mem.1
              · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htb_mem.2)]
                exact sub_le_self 1 htb_mem.1
          _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
      refine hdist2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hcard3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 3 ≤ Fintype.card V)
      linarith
    · have hnd : (a' :: b' :: p.support).Nodup :=
        List.nodup_cons.mpr ⟨by simp [hab', ha'_not],
          List.nodup_cons.mpr ⟨hb'_not, hp.support_nodup⟩⟩
      have hcard_ge : k + 3 ≤ Fintype.card V := by
        have hle : (a' :: b' :: p.support).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnd, List.length_cons, List.length_cons, hsup_len] at hle
        exact hle
      have hdist_ab : G.dist a b ≤ k := (G.dist_le p).trans_eq hlen
      have hdist_bb' : G.dist b b' ≤ 1 := by simpa using G.dist_le hbb'.toWalk
      have hdist_ab' : G.dist a b' ≤ k + 1 :=
        hconn.dist_triangle.trans (Nat.add_le_add hdist_ab hdist_bb')
      rw [pathEDist_toMetricGraph_edge_edge G haa' hbb' h12' (hconn a b) hsa_mem htb_mem]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd1 : (G.dist a b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdist_ab
      have hd2 : (G.dist a b' : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hdist_ab'
      have hm_branch :
          min (s_a + (G.dist a b : ℝ) + t_b) (s_a + (G.dist a b' : ℝ) + (1 - t_b)) ≤
            (k : ℝ) + 2 := by
        rcases le_total (s_a + (k : ℝ) + t_b) ((k : ℝ) + 2) with h1 | h2
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith [hsa_mem.2])
      have hm_all :
          min (min (s_a + (G.dist a b : ℝ) + t_b) ((1 - s_a) + (G.dist a' b : ℝ) + t_b))
              (min (s_a + (G.dist a b' : ℝ) + (1 - t_b))
                ((1 - s_a) + (G.dist a' b' : ℝ) + (1 - t_b))) ≤
            (k : ℝ) + 2 :=
        (min_le_min (min_le_left _ _) (min_le_left _ _)).trans hm_branch
      have hkn : (k : ℝ) + 2 ≤ (Fintype.card V : ℝ) - 1 := by
        have hcard_r : (k : ℝ) + 3 ≤ Fintype.card V := by exact_mod_cast hcard_ge
        linarith
      exact hm_all.trans hkn

/-- On any finite connected simple graph `G` with `n` vertices, every pair of points `x, y` in
`toMetricGraph G` has extended shortest-path distance at most `n - 1`. -/
theorem pathEDist_toMetricGraph_le_card_sub_one (hconn : G.Connected)
    (x y : (toMetricGraph G).Point) :
    MetricGraph.pathEDist (toMetricGraph G) x y ≤ ENNReal.ofReal ((Fintype.card V : ℝ) - 1) := by
  classical
  by_cases hnt : Nontrivial V
  · have hmem_edge : ∀ z : (toMetricGraph G).Point,
        ∃ (u v : V) (h : G.Adj u v) (s : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 ∧ z = toMetricGraphEdge G h s := by
      intro z
      rcases toMetricGraph_point_cases G z with ⟨u, rfl⟩ | ⟨u, v, h, s, hs, rfl⟩
      · obtain ⟨w, hne⟩ := exists_ne u
        obtain ⟨p⟩ := hconn u w
        have hadj : G.Adj u p.snd := p.adj_snd (_root_.SimpleGraph.Walk.not_nil_of_ne hne.symm)
        exact ⟨u, p.snd, hadj, 0, ⟨le_rfl, zero_le_one⟩, (toMetricGraphEdge_zero G hadj).symm⟩
      · exact ⟨u, v, h, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
    obtain ⟨u₁, v₁, h₁, s, hs, rfl⟩ := hmem_edge x
    obtain ⟨u₂, v₂, h₂, t, ht, rfl⟩ := hmem_edge y
    exact pathEDist_toMetricGraphEdge_Icc_le_card_sub_one G hconn hnt h₁ h₂ hs ht
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hpt : ∀ z : (toMetricGraph G).Point, ∃ v : V, z = .vertex v := fun z ↦ by
      rcases toMetricGraph_point_cases G z with ⟨v, rfl⟩ | ⟨u, v, h, _⟩
      · exact ⟨v, rfl⟩
      · exact False.elim (h.ne (Subsingleton.elim u v))
    obtain ⟨v₁, rfl⟩ := hpt x
    obtain ⟨v₂, rfl⟩ := hpt y
    rw [Subsingleton.elim v₁ v₂, MetricGraph.pathEDist_self]
    exact bot_le

/-- If `G` is a finite connected simple graph on `n` vertices and `(n : ℝ) ≤ 2 * r`,
then `MetricGraph.rIndepNum (toMetricGraph G) r ≤ 1`. -/
theorem rIndepNum_toMetricGraph_le_one_of_le_two_mul (hconn : G.Connected) {r : ℝ}
    (hr : (Fintype.card V : ℝ) ≤ 2 * r) :
    MetricGraph.rIndepNum (toMetricGraph G) r ≤ 1 := by
  rw [MetricGraph.rIndepNum_le_iff]
  intro I hI
  rw [MetricGraph.isRIndependent_def] at hI
  by_contra! hgt
  rcases Set.one_lt_encard_iff.mp hgt with ⟨x, y, hx, hy, hxy⟩
  have hge : ENNReal.ofReal (2 * r) ≤ MetricGraph.pathEDist (toMetricGraph G) x y := hI hx hy hxy
  have hle : MetricGraph.pathEDist (toMetricGraph G) x y ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) - 1) :=
    pathEDist_toMetricGraph_le_card_sub_one G hconn x y
  have hcard_pos : 1 ≤ Fintype.card V := by
    let _ := hconn.nonempty
    exact Fintype.card_pos
  have hreal : 2 * r ≤ (Fintype.card V : ℝ) - 1 := by
    refine (ENNReal.ofReal_le_ofReal_iff ?_).mp (hge.trans hle)
    have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard_pos
    linarith
  linarith

end DiameterAndLargeR

section GeneralAndSmallRPacking

variable {V : Type*} (G : _root_.SimpleGraph V)

private lemma ncard_iUnion_le {ι α : Type*} [Fintype ι] (f : ι → Set α) (_hf : ∀ i, (f i).Finite) :
    (⋃ i, f i).ncard ≤ ∑ i, (f i).ncard := by
  classical
  have hsub : (⋃ i, f i) = ⋃ i ∈ (Finset.univ : Finset ι), f i := by simp
  rw [hsub]
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simp
  · intro i s his ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    exact (Set.ncard_union_le (f i) (⋃ j ∈ s, f j)).trans (Nat.add_le_add_left ih _)

private lemma finset_card_mul_le_of_pairwise_gap (S : Finset ℝ) {d a b : ℝ} (_hd : 0 ≤ d)
    (hab : a ≤ b) (hmem : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |y - x|) :
    ((S.card - 1 : ℕ) : ℝ) * d ≤ b - a := by
  induction S using Finset.strongInduction generalizing a with
  | H S ih =>
    by_cases hcard : S.card ≤ 1
    · have h0 : S.card - 1 = 0 := Nat.sub_eq_zero_of_le hcard
      rw [h0, Nat.cast_zero, zero_mul]
      exact sub_nonneg.mpr hab
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ := S.min' hSne
      have hx₀S : x₀ ∈ S := Finset.min'_mem S hSne
      let S' := S.erase x₀
      have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem hx₀S
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      let x₁ := S'.min' hS'ne
      have hx₁S' : x₁ ∈ S' := Finset.min'_mem S' hS'ne
      have hx₁S : x₁ ∈ S := Finset.mem_of_mem_erase hx₁S'
      have hx01_ne : x₀ ≠ x₁ := (Finset.ne_of_mem_erase hx₁S').symm
      have hx01_le : x₀ ≤ x₁ := S.min'_le x₁ hx₁S
      have hx01_lt : x₀ < x₁ := lt_of_le_of_ne hx01_le hx01_ne
      have hgap01 : d ≤ x₁ - x₀ := by
        simpa [abs_of_pos (sub_pos.mpr hx01_lt)] using hgap x₀ hx₀S x₁ hx₁S hx01_ne
      have hx₁_le_b : x₁ ≤ b := (hmem x₁ hx₁S).2
      have hS'_sub : S' ⊂ S := Finset.erase_ssubset hx₀S
      have hS'_mem : ∀ y ∈ S', y ∈ Set.Icc x₁ b := fun y hy ↦
        ⟨S'.min'_le y hy, (hmem y (Finset.mem_of_mem_erase hy)).2⟩
      have hS'_gap : ∀ y ∈ S', ∀ z ∈ S', y ≠ z → d ≤ |z - y| :=
        fun y hy z hz ↦ hgap y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)
      have hrec := ih S' hS'_sub hx₁_le_b hS'_mem hS'_gap
      have hcast : ((S.card - 1 : ℕ) : ℝ) = ((S'.card - 1 : ℕ) : ℝ) + 1 := by
        rw [hS'card]; exact_mod_cast (by omega : S.card - 1 = (S.card - 1 - 1) + 1)
      rw [hcast, add_mul, one_mul]
      linarith [(hmem x₀ hx₀S).1]

private lemma finset_card_mul_lt_of_pairwise_gap_Ioo (S : Finset ℝ) {d : ℝ} (hd : 0 < d)
    (hmem : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |y - x|) :
    ((S.card - 1 : ℕ) : ℝ) * d < 1 := by
  by_cases hSne : S.Nonempty
  · let a := S.min' hSne
    let b := S.max' hSne
    have ha : 0 < a := (hmem a (Finset.min'_mem S hSne)).1
    have hb : b < 1 := (hmem b (Finset.max'_mem S hSne)).2
    have hab : a ≤ b := S.min'_le b (Finset.max'_mem S hSne)
    have hle := finset_card_mul_le_of_pairwise_gap S hd.le hab
      (fun x hx ↦ ⟨S.min'_le x hx, S.le_max' x hx⟩) hgap
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
    simp

private lemma mem_openEdgeSet_toMetricGraph (e : G.edgeSet)
    (hadj : G.Adj ((toMetricGraph G).src e) ((toMetricGraph G).tgt e))
    (z : (toMetricGraph G).Point) :
    z ∈ (toMetricGraph G).openEdgeSet e ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, toMetricGraphEdge G hadj t = z := by
  classical
  constructor
  · intro hz
    rcases toMetricGraph_point_cases G z with ⟨w, rfl⟩ | ⟨u', v', h', t', ht', rfl⟩
    · exact False.elim (Set.disjoint_left.mp ((toMetricGraph G).disjoint_vertexSet_openEdgeSet e)
        ⟨w, rfl⟩ hz)
    · have hz' := toMetricGraphEdge_mem_openEdgeSet G h' ht'
      have heq : (⟨s(u', v'), h'⟩ : G.edgeSet) = e := by
        by_contra hne
        exact Set.disjoint_left.mp ((toMetricGraph G).disjoint_openEdgeSet hne) hz' hz
      have hs : s(u', v') = s((toMetricGraph G).src e, (toMetricGraph G).tgt e) :=
        (congrArg Subtype.val heq).trans (toMetricGraph_endpoints G e).symm
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨t', ht', rfl⟩
      · refine ⟨1 - t', ⟨sub_pos.mpr ht'.2, sub_lt_self 1 ht'.1⟩, ?_⟩
        have hh : h' = hadj.symm := rfl
        rw [hh, toMetricGraphEdge_symm G hadj t']
  · rintro ⟨t, ht, rfl⟩
    have he :
        (⟨s((toMetricGraph G).src e, (toMetricGraph G).tgt e), hadj⟩ : G.edgeSet) = e :=
      Subtype.ext (toMetricGraph_endpoints G e)
    simpa [he] using toMetricGraphEdge_mem_openEdgeSet G hadj ht

private lemma mem_closedEdgeSet_toMetricGraph (e : G.edgeSet)
    (hadj : G.Adj ((toMetricGraph G).src e) ((toMetricGraph G).tgt e))
    (z : (toMetricGraph G).Point) :
    z ∈ (toMetricGraph G).closedEdgeSet e ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, toMetricGraphEdge G hadj t = z := by
  classical
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by simpa using ht.2⟩
    rcases eq_or_lt_of_le ht1.1 with rfl | ht0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩,
        (toMetricGraphEdge_zero G hadj).trans ((toMetricGraph G).edgeMap_zero e).symm⟩
    · rcases eq_or_lt_of_le ht1.2 with rfl | ht1'
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, (toMetricGraphEdge_one G hadj).trans ?_⟩
        simpa using ((toMetricGraph G).edgeMap_edgeLen e).symm
      · have hz_open : (toMetricGraph G).edgeMap e t ∈ (toMetricGraph G).openEdgeSet e := by
          rw [(toMetricGraph G).edgeMap_of_mem_Ioo e ⟨ht0, by simpa using ht1'⟩]
          exact (toMetricGraph G).edge_mem_openEdgeSet e ⟨t, ⟨ht0, by simpa using ht1'⟩⟩
        obtain ⟨t', ht', htz⟩ := (mem_openEdgeSet_toMetricGraph G e hadj _).mp hz_open
        exact ⟨t', ⟨ht'.1.le, ht'.2.le⟩, htz⟩
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [toMetricGraphEdge_zero G hadj, ← (toMetricGraph G).edgeMap_zero e]
      exact ((toMetricGraph G).mem_closedEdgeSet_iff e).mpr ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1'
      · rw [toMetricGraphEdge_one G hadj]
        have h1 : (toMetricGraph G).edgeMap e 1 = .vertex ((toMetricGraph G).tgt e) := by
          simpa using (toMetricGraph G).edgeMap_edgeLen e
        exact ((toMetricGraph G).mem_closedEdgeSet_iff e).mpr ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
      · exact (toMetricGraph G).openEdgeSet_subset_closedEdgeSet e
          ((mem_openEdgeSet_toMetricGraph G e hadj _).mpr ⟨t, ⟨ht0, ht1'⟩, rfl⟩)

private lemma mem_vertexSet_union_openEdgeSet (z : (toMetricGraph G).Point) :
    z ∈ (toMetricGraph G).vertexSet ∪ ⋃ e : G.edgeSet, (toMetricGraph G).openEdgeSet e := by
  have huniv := (toMetricGraph G).univ_eq_vertexSet_union
  have hemp : (⋃ r : Empty, (toMetricGraph G).openRaySet r) = ∅ := Set.iUnion_of_empty _
  rw [hemp, Set.union_empty] at huniv
  rw [← huniv]
  exact Set.mem_univ z

private lemma isRIndependent_finite_and_edge_bound [Finite V] {r : ℝ} (hr : 0 < r)
    {I : Set (toMetricGraph G).Point}
    (hI : MetricGraph.IsRIndependent (toMetricGraph G) r I) :
    I.Finite ∧ ∀ e : G.edgeSet,
      (I ∩ (toMetricGraph G).openEdgeSet e).ncard ≤ Nat.ceil (1 / (2 * r)) := by
  classical
  rw [MetricGraph.isRIndependent_def] at hI
  have hedge_fin : ∀ e : G.edgeSet,
      (I ∩ (toMetricGraph G).openEdgeSet e).Finite ∧
        (I ∩ (toMetricGraph G).openEdgeSet e).ncard ≤ Nat.ceil (1 / (2 * r)) := by
    intro e
    have hadj : G.Adj ((toMetricGraph G).src e) ((toMetricGraph G).tgt e) := by
      rw [← G.mem_edgeSet, toMetricGraph_endpoints G e]; exact e.2
    let T : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | toMetricGraphEdge G hadj t ∈ I}
    have hT_bound : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ T → S.card ≤ Nat.ceil (1 / (2 * r)) := by
      intro S hST
      have hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r ≤ |y - x| := by
        intro x hx y hy hxy
        have hxT := hST hx
        have hyT := hST hy
        have hne_pt : toMetricGraphEdge G hadj x ≠ toMetricGraphEdge G hadj y := by
          intro heq
          rcases (toMetricGraphEdge_eq_iff_of_mem_Ioo G hadj hadj hxT.1 hyT.1).mp heq with
            ⟨_, _, rfl⟩ | ⟨huv, _⟩
          · exact hxy rfl
          · exact hadj.ne huv
        have hdist := hI hxT.2 hyT.2 hne_pt
        dsimp only at hdist
        rw [pathEDist_toMetricGraphEdge_self G hadj ⟨hxT.1.1.le, hxT.1.2.le⟩
          ⟨hyT.1.1.le, hyT.1.2.le⟩] at hdist
        exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hdist
      have hlt : ((S.card - 1 : ℕ) : ℝ) * (2 * r) < 1 :=
        finset_card_mul_lt_of_pairwise_gap_Ioo S (by linarith) (fun x hx ↦ (hST hx).1) hgap
      have hdiv : ((S.card - 1 : ℕ) : ℝ) < 1 / (2 * r) := (lt_div_iff₀ (by linarith)).mpr hlt
      have hnat : S.card - 1 < Nat.ceil (1 / (2 * r)) := Nat.lt_ceil.mpr hdiv
      omega
    have hT_fin : T.Finite := by
      by_contra hinf
      obtain ⟨S, hST, hScard⟩ :=
        Set.Infinite.exists_subset_card_eq hinf (Nat.ceil (1 / (2 * r)) + 1)
      exact absurd (hT_bound S hST) (by omega)
    have hsub_eq :
        I ∩ (toMetricGraph G).openEdgeSet e = toMetricGraphEdge G hadj '' T := by
      ext z
      simp only [Set.mem_inter_iff, T, Set.mem_image, Set.mem_ofPred_eq,
        mem_openEdgeSet_toMetricGraph G e hadj]
      exact ⟨fun ⟨hzI, t, ht, htz⟩ ↦ ⟨t, ⟨ht, htz ▸ hzI⟩, htz⟩,
        fun ⟨t, ⟨ht, htI⟩, htz⟩ ↦ ⟨htz ▸ htI, t, ht, htz⟩⟩
    refine ⟨hsub_eq ▸ hT_fin.image _, ?_⟩
    rw [hsub_eq]
    refine (Set.ncard_image_le hT_fin).trans ?_
    calc T.ncard
        = hT_fin.toFinset.card :=
          (congrArg Set.ncard hT_fin.coe_toFinset.symm).trans
            (Set.ncard_coe_finset hT_fin.toFinset)
      _ ≤ Nat.ceil (1 / (2 * r)) :=
          hT_bound hT_fin.toFinset (fun _ hx ↦ (hT_fin.mem_toFinset).mp hx)
  have hI_eq : I = (I ∩ (toMetricGraph G).vertexSet) ∪
      ⋃ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro hz
      rcases mem_vertexSet_union_openEdgeSet G z with hv | he
      · exact Or.inl ⟨hz, hv⟩
      · rw [Set.mem_iUnion] at he
        obtain ⟨e, he⟩ := he
        exact Or.inr ⟨e, hz, he⟩
    · rintro (⟨hz, _⟩ | ⟨_, hz, _⟩) <;> exact hz
  have hI_fin : I.Finite := by
    let _ : Finite G.edgeSet := Subtype.finite
    rw [hI_eq]
    exact ((Set.finite_range
      (_root_.MetricGraph.Point.vertex : V → (toMetricGraph G).Point)).subset
      Set.inter_subset_right).union (Set.finite_iUnion fun e ↦ (hedge_fin e).1)
  exact ⟨hI_fin, fun e ↦ (hedge_fin e).2⟩

/-- **General $n + m / r$ Packing Bound**: for every finite simple graph `G = (V, E)` and every
`r > 0`, any `r`-independent set `I` in `toMetricGraph G` is finite and has cardinality at most
`|V| + |E| / r`. -/
theorem ncard_le_card_add_div_of_isRIndependent [Fintype V] {r : ℝ} (hr : 0 < r)
    {I : Set (toMetricGraph G).Point}
    (hI : MetricGraph.IsRIndependent (toMetricGraph G) r I) :
    I.Finite ∧ (I.ncard : ℝ) ≤ (Fintype.card V : ℝ) + (Nat.card G.edgeSet : ℝ) / r := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rcases lt_or_ge (1 / 2) r with hr12 | hr12
  · have hIfin : I.Finite := (isRIndependent_finite_and_edge_bound G hr hI).1
    have henc := MetricGraph.IsRIndependent.encard_le_card_of_lt (toMetricGraph G) hr12 hI
    have hnat : I.ncard ≤ Fintype.card V := by
      rw [← ENat.natCast_le_natCast, hIfin.cast_ncard_eq]
      simpa using henc
    have hreal : (I.ncard : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnat
    exact ⟨hIfin, hreal.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hr.le))⟩
  · obtain ⟨hIfin, hedge⟩ := isRIndependent_finite_and_edge_bound G hr hI
    have hI_sub : I ⊆ (I ∩ (toMetricGraph G).vertexSet) ∪
        ⋃ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e) := by
      intro z hz
      rcases mem_vertexSet_union_openEdgeSet G z with hv | he
      · exact Or.inl ⟨hz, hv⟩
      · rw [Set.mem_iUnion] at he
        obtain ⟨e, he⟩ := he
        exact Or.inr (Set.mem_iUnion.mpr ⟨e, hz, he⟩)
    have hv_fin : (I ∩ (toMetricGraph G).vertexSet).Finite :=
      (Set.finite_range (_root_.MetricGraph.Point.vertex : V → (toMetricGraph G).Point)).subset
        Set.inter_subset_right
    have hu_fin : (⋃ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e)).Finite :=
      Set.finite_iUnion fun e ↦ hIfin.subset Set.inter_subset_left
    have hcard_le : I.ncard ≤ (I ∩ (toMetricGraph G).vertexSet).ncard +
        ∑ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e).ncard := by
      calc I.ncard
          ≤ ((I ∩ (toMetricGraph G).vertexSet) ∪
              ⋃ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e)).ncard :=
            Set.ncard_le_ncard hI_sub (hv_fin.union hu_fin)
        _ ≤ (I ∩ (toMetricGraph G).vertexSet).ncard +
              (⋃ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e)).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (I ∩ (toMetricGraph G).vertexSet).ncard +
              ∑ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e).ncard :=
            Nat.add_le_add_left (ncard_iUnion_le _ (fun e ↦ hIfin.subset Set.inter_subset_left)) _
    have hv_le : (I ∩ (toMetricGraph G).vertexSet).ncard ≤ Fintype.card V := by
      calc (I ∩ (toMetricGraph G).vertexSet).ncard
          ≤ (toMetricGraph G).vertexSet.ncard :=
            Set.ncard_le_ncard Set.inter_subset_right (Set.finite_range _)
        _ ≤ Fintype.card V := by
            rw [(toMetricGraph G).vertexSet_def, ← Set.image_univ]
            exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by simp)
    have hsum_le : ∑ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e).ncard ≤
        Fintype.card G.edgeSet * Nat.ceil (1 / (2 * r)) := by
      calc ∑ e : G.edgeSet, (I ∩ (toMetricGraph G).openEdgeSet e).ncard
          ≤ ∑ _ : G.edgeSet, Nat.ceil (1 / (2 * r)) := Finset.sum_le_sum fun e _ ↦ hedge e
        _ = Fintype.card G.edgeSet * Nat.ceil (1 / (2 * r)) := by simp
    have hnat_le :
        I.ncard ≤ Fintype.card V + Fintype.card G.edgeSet * Nat.ceil (1 / (2 * r)) :=
      hcard_le.trans (add_le_add hv_le hsum_le)
    have hreal_le : (I.ncard : ℝ) ≤
        (Fintype.card V : ℝ) + (Fintype.card G.edgeSet : ℝ) * (Nat.ceil (1 / (2 * r)) : ℝ) := by
      exact_mod_cast hnat_le
    have h12r : 1 ≤ 1 / (2 * r) := (one_le_div (by linarith)).mpr (by linarith)
    have hceil_lt : (Nat.ceil (1 / (2 * r)) : ℝ) < 1 / (2 * r) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hceil_le : (Nat.ceil (1 / (2 * r)) : ℝ) ≤ 1 / r := by
      have h2eq : 1 / (2 * r) + 1 / (2 * r) = 1 / r := by ring
      linarith
    have hmul_le : (Fintype.card G.edgeSet : ℝ) * (Nat.ceil (1 / (2 * r)) : ℝ) ≤
        (Fintype.card G.edgeSet : ℝ) / r := by
      rw [div_eq_mul_one_div (Fintype.card G.edgeSet : ℝ) r]
      exact mul_le_mul_of_nonneg_left hceil_le (Nat.cast_nonneg _)
    exact ⟨hIfin, by linarith⟩

/-- **Small-Radius ($0 < r \le 1 / 2$) Packing and Approximation Guarantee**: placing
`k = ⌊1 / (2 * r)⌋₊` interior points at coordinates `r + 2 * i * r` on each edge of `G` together
with all isolated vertices produces a finite `r`-independent set `I` of cardinality
`|V_iso| + k * |E|` such that `k * J.encard ≤ (k + 1) * I.encard` for every `r`-independent
set `J`. -/
theorem exists_isRIndependent_of_le_half [Finite V] {r : ℝ} (hr0 : 0 < r) (hr12 : r ≤ 1 / 2) :
    let k := Nat.floor (1 / (2 * r))
    let V_iso : Set V := {v : V | ∀ w : V, ¬ G.Adj v w}
    ∃ I : Set (toMetricGraph G).Point,
      I.Finite ∧
      MetricGraph.IsRIndependent (toMetricGraph G) r I ∧
      I.ncard = V_iso.ncard + k * Nat.card G.edgeSet ∧
      ∀ J : Set (toMetricGraph G).Point, MetricGraph.IsRIndependent (toMetricGraph G) r J →
        (k : ℕ∞) * J.encard ≤ ((k + 1 : ℕ) : ℕ∞) * I.encard := by
  cases nonempty_fintype V
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  intro k V_iso
  rw [Nat.card_eq_fintype_card]
  have hk_pos : 1 ≤ k := Nat.floor_pos.mpr ((one_le_div (by linarith)).mpr (by linarith))
  have hk_le : (k : ℝ) ≤ 1 / (2 * r) := Nat.floor_le (by positivity)
  have h2kr : (k : ℝ) * (2 * r) ≤ 1 := (le_div_iff₀ (by linarith)).mp hk_le
  have hadj_of : ∀ e : G.edgeSet,
      G.Adj ((toMetricGraph G).src e) ((toMetricGraph G).tgt e) := fun e ↦ by
    rw [← G.mem_edgeSet, toMetricGraph_endpoints G e]; exact e.2
  let coord : Fin k → ℝ := fun i ↦ r + 2 * (i : ℝ) * r
  have hcoord_mem : ∀ i : Fin k, coord i ∈ Set.Icc r (1 - r) := fun i ↦ by
    have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
    have hlow : r ≤ coord i := by
      dsimp only [coord]
      nlinarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ (i : ℝ)), hr0]
    have hhigh : coord i ≤ 1 - r := by
      dsimp only [coord]
      have h1 : 2 * ((i : ℝ) + 1) * r ≤ 2 * (k : ℝ) * r := by nlinarith
      nlinarith
    exact ⟨hlow, hhigh⟩
  have hcoord_Ioo : ∀ i : Fin k, coord i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [(hcoord_mem i).1], by linarith [(hcoord_mem i).2]⟩
  let edgePt : G.edgeSet × Fin k → (toMetricGraph G).Point :=
    fun p ↦ toMetricGraphEdge G (hadj_of p.1) (coord p.2)
  let I_edge : Set (toMetricGraph G).Point := Set.range edgePt
  let I_vert : Set (toMetricGraph G).Point := _root_.MetricGraph.Point.vertex '' V_iso
  let I : Set (toMetricGraph G).Point := I_vert ∪ I_edge
  have h_not_reachable_iso : ∀ v ∈ V_iso, ∀ e : G.edgeSet,
      ¬ G.Reachable v ((toMetricGraph G).src e) := by
    intro v hv e hreach
    obtain ⟨p⟩ := hreach
    by_cases hve : v = (toMetricGraph G).src e
    · exact hv ((toMetricGraph G).tgt e) (hve ▸ hadj_of e)
    · exact hv p.snd (p.adj_snd (_root_.SimpleGraph.Walk.not_nil_of_ne hve))
  have h_edge_src_lt : ∀ (e : G.edgeSet) (i : Fin k),
      MetricGraph.pathEDist (toMetricGraph G) (edgePt (e, i))
        (.vertex ((toMetricGraph G).src e)) < ⊤ := by
    intro e i
    have hle := pathEDist_toMetricGraphEdge_le G (hadj_of e) (coord i) 0
    rw [toMetricGraphEdge_zero G (hadj_of e)] at hle
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have h_iso_edge_top : ∀ v ∈ V_iso, ∀ e : G.edgeSet, ∀ i : Fin k,
      MetricGraph.pathEDist (toMetricGraph G) (.vertex v) (edgePt (e, i)) = ⊤ := by
    intro v hv e i
    by_contra hne
    have hlt := lt_top_iff_ne_top.mpr hne
    have htri := MetricGraph.pathEDist_triangle (toMetricGraph G) (.vertex v) (edgePt (e, i))
      (.vertex ((toMetricGraph G).src e))
    have hsrc_lt := lt_of_le_of_lt htri (ENNReal.add_lt_top.mpr ⟨hlt, h_edge_src_lt e i⟩)
    rw [pathEDist_toMetricGraph_vertex] at hsrc_lt
    exact h_not_reachable_iso v hv e (G.reachable_of_edist_ne_top (by simpa using hsrc_lt.ne))
  have hI_indep : MetricGraph.IsRIndependent (toMetricGraph G) r I := by
    rw [MetricGraph.isRIndependent_def]
    intro p hp q hq hpq
    rcases hp with ⟨u, hu, rfl⟩ | ⟨⟨e₁, i₁⟩, rfl⟩ <;>
      rcases hq with ⟨v, hv, rfl⟩ | ⟨⟨e₂, i₂⟩, rfl⟩
    · have huv : u ≠ v := fun h ↦ hpq (congrArg _root_.MetricGraph.Point.vertex h)
      have hnadj : ¬ G.Adj u v := hu v
      rw [pathEDist_toMetricGraph_vertex]
      have h2 : (2 : ℕ∞) ≤ G.edist u v := by
        by_contra! hlt
        obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
        rw [← hd] at hlt
        have hd2 : d < 2 := Nat.cast_lt.mp hlt
        interval_cases d
        · exact huv (G.edist_eq_zero_iff.mp hd.symm)
        · exact hnadj (G.edist_eq_one_iff_adj.mp (by simpa using hd.symm))
      have hle2 : ENNReal.ofReal (2 * r) ≤ (2 : ℝ≥0∞) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ENNReal.ofReal_le_ofReal_iff (by norm_num)]
        linarith
      exact hle2.trans (by exact_mod_cast h2)
    · rw [h_iso_edge_top u hu e₂ i₂]; exact le_top
    · rw [MetricGraph.pathEDist_comm, h_iso_edge_top v hv e₁ i₁]; exact le_top
    · by_cases he12 : e₁ = e₂
      · subst he12
        have hi12 : i₁ ≠ i₂ := fun h ↦ hpq (congrArg (fun idx ↦ edgePt (e₁, idx)) h)
        dsimp only [edgePt]
        rw [pathEDist_toMetricGraphEdge_self G (hadj_of e₁)
          ⟨(hcoord_Ioo i₁).1.le, (hcoord_Ioo i₁).2.le⟩
          ⟨(hcoord_Ioo i₂).1.le, (hcoord_Ioo i₂).2.le⟩]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub : coord i₂ - coord i₁ = 2 * ((i₂ : ℝ) - (i₁ : ℝ)) * r := by
          dsimp only [coord]; ring
        rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr0]
        have habs_ge : (1 : ℝ) ≤ |(i₂ : ℝ) - (i₁ : ℝ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi12) with hlt | hgt
          · have hle : i₁.1 + 1 ≤ i₂.1 := by omega
            have hleR : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hle
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have hle : i₂.1 + 1 ≤ i₁.1 := by omega
            have hleR : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hle
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            linarith
        nlinarith
      · have hs12 : s((toMetricGraph G).src e₁, (toMetricGraph G).tgt e₁) ≠
            s((toMetricGraph G).src e₂, (toMetricGraph G).tgt e₂) := by
          intro hs
          exact he12 (Subtype.ext ((toMetricGraph_endpoints G e₁).symm.trans
            (hs.trans (toMetricGraph_endpoints G e₂))))
        by_cases hreach : G.Reachable ((toMetricGraph G).src e₁) ((toMetricGraph G).src e₂)
        · dsimp only [edgePt]
          rw [pathEDist_toMetricGraph_edge_edge G (hadj_of e₁) (hadj_of e₂) hs12 hreach
            ⟨(hcoord_Ioo i₁).1.le, (hcoord_Ioo i₁).2.le⟩
            ⟨(hcoord_Ioo i₂).1.le, (hcoord_Ioo i₂).2.le⟩]
          refine ENNReal.ofReal_le_ofReal ?_
          have hm₁ := hcoord_mem i₁
          have hm₂ := hcoord_mem i₂
          refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
          · linarith [hm₁.1, hm₂.1, (Nat.cast_nonneg _ :
              (0 : ℝ) ≤ G.dist ((toMetricGraph G).src e₁) ((toMetricGraph G).src e₂))]
          · linarith [hm₁.2, hm₂.1, (Nat.cast_nonneg _ :
              (0 : ℝ) ≤ G.dist ((toMetricGraph G).tgt e₁) ((toMetricGraph G).src e₂))]
          · linarith [hm₁.1, hm₂.2, (Nat.cast_nonneg _ :
              (0 : ℝ) ≤ G.dist ((toMetricGraph G).src e₁) ((toMetricGraph G).tgt e₂))]
          · linarith [hm₁.2, hm₂.2, (Nat.cast_nonneg _ :
              (0 : ℝ) ≤ G.dist ((toMetricGraph G).tgt e₁) ((toMetricGraph G).tgt e₂))]
        · have htop : MetricGraph.pathEDist (toMetricGraph G) (edgePt (e₁, i₁))
              (edgePt (e₂, i₂)) = ⊤ := by
            by_contra hne
            have hlt := lt_top_iff_ne_top.mpr hne
            have h1 : MetricGraph.pathEDist (toMetricGraph G)
                (.vertex ((toMetricGraph G).src e₁)) (edgePt (e₁, i₁)) < ⊤ := by
              rw [MetricGraph.pathEDist_comm]; exact h_edge_src_lt e₁ i₁
            have htri := (MetricGraph.pathEDist_triangle (toMetricGraph G)
              (.vertex ((toMetricGraph G).src e₁)) (edgePt (e₁, i₁))
              (.vertex ((toMetricGraph G).src e₂))).trans
              (add_le_add le_rfl (MetricGraph.pathEDist_triangle (toMetricGraph G)
                (edgePt (e₁, i₁)) (edgePt (e₂, i₂)) (.vertex ((toMetricGraph G).src e₂))))
            have htot : MetricGraph.pathEDist (toMetricGraph G)
                (.vertex ((toMetricGraph G).src e₁)) (.vertex ((toMetricGraph G).src e₂)) < ⊤ :=
              lt_of_le_of_lt htri
                (ENNReal.add_lt_top.mpr ⟨h1, ENNReal.add_lt_top.mpr ⟨hlt, h_edge_src_lt e₂ i₂⟩⟩)
            rw [pathEDist_toMetricGraph_vertex] at htot
            exact hreach (G.reachable_of_edist_ne_top (by simpa using htot.ne))
          rw [htop]
          exact le_top
  have hedgePt_inj : Function.Injective edgePt := by
    rintro ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ heq
    have hm₁ : edgePt (e₁, i₁) ∈ (toMetricGraph G).openEdgeSet e₁ :=
      (mem_openEdgeSet_toMetricGraph G e₁ (hadj_of e₁) _).mpr ⟨coord i₁, hcoord_Ioo i₁, rfl⟩
    have hm₂ : edgePt (e₂, i₂) ∈ (toMetricGraph G).openEdgeSet e₂ :=
      (mem_openEdgeSet_toMetricGraph G e₂ (hadj_of e₂) _).mpr ⟨coord i₂, hcoord_Ioo i₂, rfl⟩
    have he12 : e₁ = e₂ := by
      by_contra hne
      exact Set.disjoint_left.mp ((toMetricGraph G).disjoint_openEdgeSet hne) hm₁ (heq ▸ hm₂)
    subst he12
    have hc : coord i₁ = coord i₂ := by
      rcases (toMetricGraphEdge_eq_iff_of_mem_Ioo G (hadj_of e₁) (hadj_of e₁)
        (hcoord_Ioo i₁) (hcoord_Ioo i₂)).mp heq with ⟨_, _, h⟩ | ⟨huv, _⟩
      · exact h
      · exact False.elim ((hadj_of e₁).ne huv)
    have hval : (i₁ : ℝ) = (i₂ : ℝ) := by
      dsimp only [coord] at hc
      have hmul : 2 * ((i₁ : ℝ) * r) = 2 * ((i₂ : ℝ) * r) := by linarith
      exact mul_right_cancel₀ hr0.ne' (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hmul)
    exact Prod.ext rfl (Fin.ext (Nat.cast_injective hval))
  have hdisj_I : Disjoint I_vert I_edge := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, _, rfl⟩ ⟨⟨e, i⟩, heq⟩
    have hm : edgePt (e, i) ∈ (toMetricGraph G).openEdgeSet e :=
      (mem_openEdgeSet_toMetricGraph G e (hadj_of e) _).mpr ⟨coord i, hcoord_Ioo i, rfl⟩
    exact Set.disjoint_left.mp ((toMetricGraph G).disjoint_vertexSet_openEdgeSet e)
      ⟨v, rfl⟩ (heq ▸ hm)
  have hI_card : I.ncard = V_iso.ncard + k * Fintype.card G.edgeSet := by
    rw [Set.ncard_union_eq hdisj_I (Set.toFinite I_vert) (Set.toFinite I_edge)]
    have hvinj : Function.Injective
        (_root_.MetricGraph.Point.vertex : V → (toMetricGraph G).Point) :=
      fun _ _ h ↦ _root_.MetricGraph.Point.vertex.inj h
    have hv_card : I_vert.ncard = V_iso.ncard := Set.ncard_image_of_injective V_iso hvinj
    have he_card : I_edge.ncard = k * Fintype.card G.edgeSet := by
      dsimp only [I_edge]
      rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hedgePt_inj,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
        Nat.mul_comm]
    rw [hv_card, he_card]
  refine ⟨I, Set.toFinite I, hI_indep, hI_card, fun J hJ ↦ ?_⟩
  obtain ⟨hJfin, _⟩ := isRIndependent_finite_and_edge_bound G hr0 hJ
  rw [MetricGraph.isRIndependent_def] at hJ
  have hJ_cov :
      J ⊆ (J ∩ I_vert) ∪ ⋃ e : G.edgeSet, (J ∩ (toMetricGraph G).closedEdgeSet e) := by
    intro z hz
    rcases toMetricGraph_point_cases G z with ⟨v, rfl⟩ | ⟨u, v, hadj, t, ht, rfl⟩
    · by_cases hv : v ∈ V_iso
      · exact Or.inl ⟨hz, v, hv, rfl⟩
      · simp only [V_iso, Set.mem_ofPred_eq, not_forall, not_not] at hv
        obtain ⟨w, hadj⟩ := hv
        let e : G.edgeSet := ⟨s(v, w), hadj⟩
        refine Or.inr (Set.mem_iUnion.mpr ⟨e, hz, ?_⟩)
        rw [mem_closedEdgeSet_toMetricGraph G e (hadj_of e)]
        have hs : s((toMetricGraph G).src e, (toMetricGraph G).tgt e) = s(v, w) :=
          toMetricGraph_endpoints G e
        rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [toMetricGraphEdge_zero, h1]⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [toMetricGraphEdge_one, h2]⟩
    · let e : G.edgeSet := ⟨s(u, v), hadj⟩
      refine Or.inr (Set.mem_iUnion.mpr
        ⟨e, hz, (toMetricGraph G).openEdgeSet_subset_closedEdgeSet e ?_⟩)
      exact toMetricGraphEdge_mem_openEdgeSet G hadj ht
  have hJ_edge : ∀ e : G.edgeSet, (J ∩ (toMetricGraph G).closedEdgeSet e).ncard ≤ k + 1 := by
    intro e
    let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | toMetricGraphEdge G (hadj_of e) t ∈ J}
    have hinjT : Set.InjOn (toMetricGraphEdge G (hadj_of e)) T := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hdist := pathEDist_toMetricGraphEdge_self G (hadj_of e) hs₁.1 hs₂.1
      rw [heq, MetricGraph.pathEDist_self, eq_comm, ENNReal.ofReal_eq_zero, abs_nonpos_iff,
        sub_eq_zero] at hdist
      exact hdist.symm
    have hT_bound : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ T → S.card ≤ k + 1 := by
      intro S hST
      have hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r ≤ |y - x| := by
        intro x hx y hy hxy
        have hne_pt :
            toMetricGraphEdge G (hadj_of e) x ≠ toMetricGraphEdge G (hadj_of e) y :=
          fun heq ↦ hxy (hinjT (hST hx) (hST hy) heq)
        have hdist := hJ (hST hx).2 (hST hy).2 hne_pt
        dsimp only at hdist
        rw [pathEDist_toMetricGraphEdge_self G (hadj_of e) (hST hx).1 (hST hy).1] at hdist
        exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hdist
      have hle := finset_card_mul_le_of_pairwise_gap S (by linarith) zero_le_one
        (fun x hx ↦ (hST hx).1) hgap
      have hdiv : ((S.card - 1 : ℕ) : ℝ) ≤ 1 / (2 * r) :=
        (le_div_iff₀ (by linarith)).mpr (by simpa using hle)
      have hlt : ((S.card - 1 : ℕ) : ℝ) < (k : ℝ) + 1 := hdiv.trans_lt (Nat.lt_floor_add_one _)
      have hnat : S.card - 1 < k + 1 := by exact_mod_cast hlt
      omega
    have hT_fin : T.Finite := by
      by_contra hinf
      obtain ⟨S, hST, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 2)
      exact absurd (hT_bound S hST) (by omega)
    have hsub_eq :
        J ∩ (toMetricGraph G).closedEdgeSet e = toMetricGraphEdge G (hadj_of e) '' T := by
      ext z
      simp only [Set.mem_inter_iff, T, Set.mem_image, Set.mem_ofPred_eq,
        mem_closedEdgeSet_toMetricGraph G e (hadj_of e)]
      exact ⟨fun ⟨hzJ, t, ht, htz⟩ ↦ ⟨t, ⟨ht, htz ▸ hzJ⟩, htz⟩,
        fun ⟨t, ⟨ht, htJ⟩, htz⟩ ↦ ⟨htz ▸ htJ, t, ht, htz⟩⟩
    rw [hsub_eq]
    refine (Set.ncard_image_le hT_fin).trans ?_
    calc T.ncard
        = hT_fin.toFinset.card :=
          (congrArg Set.ncard hT_fin.coe_toFinset.symm).trans
            (Set.ncard_coe_finset hT_fin.toFinset)
      _ ≤ k + 1 := hT_bound hT_fin.toFinset (fun _ hx ↦ (hT_fin.mem_toFinset).mp hx)
  have hJ_ncard : J.ncard ≤ V_iso.ncard + (k + 1) * Fintype.card G.edgeSet := by
    have hv_fin : (J ∩ I_vert).Finite := (Set.toFinite I_vert).subset Set.inter_subset_right
    have hu_fin : (⋃ e : G.edgeSet, (J ∩ (toMetricGraph G).closedEdgeSet e)).Finite :=
      Set.finite_iUnion fun e ↦ hJfin.subset Set.inter_subset_left
    calc J.ncard
        ≤ ((J ∩ I_vert) ∪ ⋃ e : G.edgeSet, (J ∩ (toMetricGraph G).closedEdgeSet e)).ncard :=
          Set.ncard_le_ncard hJ_cov (hv_fin.union hu_fin)
      _ ≤ (J ∩ I_vert).ncard +
            (⋃ e : G.edgeSet, (J ∩ (toMetricGraph G).closedEdgeSet e)).ncard :=
          Set.ncard_union_le _ _
      _ ≤ V_iso.ncard + ∑ e : G.edgeSet, (J ∩ (toMetricGraph G).closedEdgeSet e).ncard := by
          refine add_le_add ?_ (ncard_iUnion_le _ (fun e ↦ hJfin.subset Set.inter_subset_left))
          exact (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite I_vert)).trans
            (Set.ncard_image_le (Set.toFinite V_iso))
      _ ≤ V_iso.ncard + ∑ _ : G.edgeSet, (k + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun e _ ↦ hJ_edge e) _
      _ = V_iso.ncard + (k + 1) * Fintype.card G.edgeSet := by
          simp [Nat.mul_comm]
  have hmul_nat : k * J.ncard ≤ (k + 1) * I.ncard := by
    rw [hI_card]
    calc k * J.ncard
        ≤ k * (V_iso.ncard + (k + 1) * Fintype.card G.edgeSet) := Nat.mul_le_mul_left k hJ_ncard
      _ = k * V_iso.ncard + (k + 1) * (k * Fintype.card G.edgeSet) := by ring
      _ ≤ (k + 1) * V_iso.ncard + (k + 1) * (k * Fintype.card G.edgeSet) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ k)) _
      _ = (k + 1) * (V_iso.ncard + k * Fintype.card G.edgeSet) := by ring
  rw [← hJfin.cast_ncard_eq, ← (Set.toFinite I).cast_ncard_eq]
  exact_mod_cast hmul_nat

/-- **Small-Radius `(k / (k + 1))`- and `1 / 2`-Approximation Guarantee**: for `0 < r ≤ 1 / 2`
with `k = ⌊1 / (2 * r)⌋₊`, the canonical finite packing `I` constructed in
`PaperLib.SimpleGraph.exists_isRIndependent_of_le_half` has cardinality `|V_iso| + k * |E|` and
satisfies both `(k : ℕ∞) * rIndepNum (toMetricGraph G) r ≤ ((k + 1 : ℕ) : ℕ∞) * I.encard` and
`rIndepNum (toMetricGraph G) r ≤ 2 * I.encard`. -/
theorem rIndepNum_toMetricGraph_le_two_mul_packing [Finite V] {r : ℝ} (hr0 : 0 < r)
    (hr12 : r ≤ 1 / 2) :
    let k := Nat.floor (1 / (2 * r))
    let V_iso : Set V := {v : V | ∀ w : V, ¬ G.Adj v w}
    ∃ I : Set (toMetricGraph G).Point,
      I.Finite ∧
      MetricGraph.IsRIndependent (toMetricGraph G) r I ∧
      I.ncard = V_iso.ncard + k * Nat.card G.edgeSet ∧
      (k : ℕ∞) * MetricGraph.rIndepNum (toMetricGraph G) r ≤
        ((k + 1 : ℕ) : ℕ∞) * I.encard ∧
      MetricGraph.rIndepNum (toMetricGraph G) r ≤ 2 * I.encard := by
  intro k V_iso
  obtain ⟨I, hIfin, hI, hIcard, hbound⟩ := exists_isRIndependent_of_le_half G hr0 hr12
  refine ⟨I, hIfin, hI, hIcard, ?_, ?_⟩
  · have hk_pos : 1 ≤ k := Nat.floor_pos.mpr ((one_le_div (by linarith)).mpr (by linarith))
    have hnat_bound : ∀ J : Set (toMetricGraph G).Point,
        MetricGraph.IsRIndependent (toMetricGraph G) r J →
        J.encard ≤ (((k + 1) * I.ncard / k : ℕ) : ℕ∞) := by
      intro J hJ
      obtain ⟨hJfin, _⟩ := isRIndependent_finite_and_edge_bound G hr0 hJ
      have hkJ := hbound J hJ
      rw [← hJfin.cast_ncard_eq] at hkJ ⊢
      rw [← hIfin.cast_ncard_eq] at hkJ
      have hmul : k * J.ncard ≤ (k + 1) * I.ncard := by exact_mod_cast hkJ
      have hdiv : J.ncard ≤ (k + 1) * I.ncard / k :=
        (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
      exact_mod_cast hdiv
    have hr_le : MetricGraph.rIndepNum (toMetricGraph G) r ≤
        (((k + 1) * I.ncard / k : ℕ) : ℕ∞) :=
      MetricGraph.rIndepNum_le_iff.mpr hnat_bound
    calc (k : ℕ∞) * MetricGraph.rIndepNum (toMetricGraph G) r
        ≤ (k : ℕ∞) * (((k + 1) * I.ncard / k : ℕ) : ℕ∞) := mul_le_mul_right hr_le (k : ℕ∞)
      _ = ((k * ((k + 1) * I.ncard / k) : ℕ) : ℕ∞) := by rw [Nat.cast_mul]
      _ ≤ (((k + 1) * I.ncard : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_div_le ((k + 1) * I.ncard) k
      _ = ((k + 1 : ℕ) : ℕ∞) * I.encard := by rw [Nat.cast_mul, hIfin.cast_ncard_eq]
  · have hk_pos : 1 ≤ k := Nat.floor_pos.mpr ((one_le_div (by linarith)).mpr (by linarith))
    rw [MetricGraph.rIndepNum_le_iff]
    intro J hJ
    obtain ⟨hJfin, _⟩ := isRIndependent_finite_and_edge_bound G hr0 hJ
    have hkJ := hbound J hJ
    rw [← hJfin.cast_ncard_eq, ← hIfin.cast_ncard_eq] at hkJ ⊢
    have hnat : k * J.ncard ≤ (k + 1) * I.ncard := by exact_mod_cast hkJ
    have hnat2 : J.ncard ≤ 2 * I.ncard := by nlinarith
    exact_mod_cast hnat2

end GeneralAndSmallRPacking

end SimpleGraph

end PaperLib
