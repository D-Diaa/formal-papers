module

public import PaperLib.Combinatorics.CoarseWiring.Basic
public import PaperLib.Geometry.Riemannian.CoveringAverage

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fine-to-Coarse Transfer and \v{S}varc--Milnor Orbital Graphs

This module establishes the fine-to-coarse half of the quantitative bridge between coarse
$k$-wirings of bounded-degree graphs and $\varepsilon$-thick topological embeddings into metric
measure spaces and Riemannian coverings:

1. **Topological realization of wirings (`SimpleGraph.Wiring.toTopRealizationMap`)**: continuous
   realizations of graph wirings, injectivity and topological embedding criteria for injective
   wirings, and preservation of $\varepsilon$-thick embeddings under composition with injective
   wirings (`SimpleGraph.IsThickEmbedding.comp_wiring`).
2. **Fine-to-coarse transfer (`SimpleGraph.exists_coarse_wiring_of_isThickEmbedding`)**: every
   $T$-thick topological embedding of a finite bounded-degree graph into a controlled-growth metric
   measure space quasi-isometric to a connected graph $Y$ produces a coarse $k$-wiring into $Y$ with
   linearly controlled diameter and volume.
3. **\v{S}varc--Milnor orbital graph (`TauCeti.Manifold.deckOrbitGraph`)**: controlled measure
   growth of the Riemannian volume on a Riemannian Galois covering of a compact manifold
   (`TauCeti.Manifold.hasControlledGrowth_riemannianVolume`), and connectedness, finite maximum
   degree, and quasi-isometry of the $L$-orbital graph to the covering manifold
   (`TauCeti.Manifold.exists_deckOrbitGraph_quasiIsometric`).

## Main declarations

- `SimpleGraph.Wiring.toTopRealizationMap`, `SimpleGraph.Wiring.toTopRealizationMap_vertex`,
  `SimpleGraph.Wiring.toTopRealizationMap_edgeMap`,
  `SimpleGraph.Wiring.continuous_toTopRealizationMap`,
  `SimpleGraph.Wiring.toTopRealizationMap_injective_of_isInjective`,
  `SimpleGraph.Wiring.isEmbedding_toTopRealizationMap_of_isInjective`,
  `SimpleGraph.Wiring.toTopRealizationMap_mem_imageVerts_or_edgeImage`,
  `SimpleGraph.IsThickEmbedding.comp_wiring`.
- `SimpleGraph.exists_coarse_wiring_of_isThickEmbedding`.
- `TauCeti.Manifold.deckOrbitGraph`, `TauCeti.Manifold.deckOrbitGraph_adj`,
  `TauCeti.Manifold.finite_closedBall_inter_fiber`,
  `TauCeti.Manifold.hasControlledGrowth_riemannianVolume`,
  `TauCeti.Manifold.exists_deckOrbitGraph_quasiIsometric`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace SimpleGraph

/-! ### 1. Topological Realization of Wirings -/

section WiringRealization

open scoped unitInterval

variable {V W : Type*} {Γ : SimpleGraph V} {Y : SimpleGraph W}

/-- Oriented characteristic map of an edge `{a, b}` in `TopRealization Y`, mapping `0 ↦ a` and
`1 ↦ b`. -/
noncomputable def orientEdgeMap {a b : W} (hadj : Y.Adj a b)
    (t : Set.Icc (0 : ℝ) 1) : TopRealization Y := by
  classical
  let e : Y.edgeSet := ⟨s(a, b), Y.mem_edgeSet.mpr hadj⟩
  exact if edgeFst Y e = a then TopRealization.edgeMap e t
    else TopRealization.edgeMap e (unitInterval.symm t)

private lemma orientEdgeMap_zero {a b : W} (hadj : Y.Adj a b) :
    orientEdgeMap (Y := Y) hadj 0 = TopRealization.vertex a := by
  classical
  let e : Y.edgeSet := ⟨s(a, b), Y.mem_edgeSet.mpr hadj⟩
  dsimp only [orientEdgeMap]; split_ifs with h
  · rw [TopRealization.edgeMap_zero, h]
  · rcases Sym2.eq_iff.mp (mk_edgeFst_edgeSnd Y e) with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 h
    · rw [show unitInterval.symm (0 : Set.Icc (0 : ℝ) 1) = 1 from by ext; simp,
        TopRealization.edgeMap_one, h2]

private lemma orientEdgeMap_one {a b : W} (hadj : Y.Adj a b) :
    orientEdgeMap (Y := Y) hadj 1 = TopRealization.vertex b := by
  classical
  let e : Y.edgeSet := ⟨s(a, b), Y.mem_edgeSet.mpr hadj⟩
  dsimp only [orientEdgeMap]; split_ifs with h
  · rcases Sym2.eq_iff.mp (mk_edgeFst_edgeSnd Y e) with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [TopRealization.edgeMap_one, h2]
    · exact absurd (h.symm.trans h1) hadj.ne
  · rcases Sym2.eq_iff.mp (mk_edgeFst_edgeSnd Y e) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 h
    · rw [show unitInterval.symm (1 : Set.Icc (0 : ℝ) 1) = 0 from by ext; simp,
        TopRealization.edgeMap_zero, h1]

private lemma continuous_orientEdgeMap {a b : W} (hadj : Y.Adj a b) :
    Continuous (orientEdgeMap (Y := Y) hadj) := by
  classical
  let e : Y.edgeSet := ⟨s(a, b), Y.mem_edgeSet.mpr hadj⟩
  change Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ if edgeFst Y e = a then
    TopRealization.edgeMap e t else TopRealization.edgeMap e (unitInterval.symm t))
  split_ifs
  · exact TopRealization.continuous_edgeMap e
  · exact (TopRealization.continuous_edgeMap e).comp unitInterval.continuous_symm

private lemma orientEdgeMap_injective {a b : W} (hadj : Y.Adj a b) :
    Function.Injective (orientEdgeMap (Y := Y) hadj) := by
  classical
  intro t₁ t₂ h; dsimp only [orientEdgeMap] at h; split_ifs at h
  · exact TopRealization.edgeMap_injective _ h
  · exact unitInterval.symm_bijective.injective (TopRealization.edgeMap_injective _ h)

private lemma orientEdgeMap_Ioo_eq {a b : W} (hadj : Y.Adj a b) {t : Set.Icc (0 : ℝ) 1}
    (ht : t.1 ∈ Set.Ioo 0 1) :
    ∃ t' : Set.Icc (0 : ℝ) 1, t'.1 ∈ Set.Ioo 0 1 ∧ orientEdgeMap (Y := Y) hadj t =
      TopRealization.edgeMap ⟨s(a, b), Y.mem_edgeSet.mpr hadj⟩ t' := by
  classical
  dsimp only [orientEdgeMap]; split_ifs
  · exact ⟨t, ht, rfl⟩
  · exact ⟨unitInterval.symm t,
      by rw [unitInterval.coe_symm_eq]; exact ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, rfl⟩

/-- Reparametrization of `t ∈ [0, 1]` into segment index `j < n` and local parameter in `[0, 1]`. -/
noncomputable def walkSegParam (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℕ × Set.Icc (0 : ℝ) 1 :=
  if hn : n = 0 then (0, 0)
  else
    let j := min ⌊t.1 * n⌋₊ (n - 1)
    have hj_le : (j : ℝ) ≤ t.1 * n := (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg t.2.1 (Nat.cast_nonneg n)))
    have hs_le : t.1 * n - j ≤ 1 := by
      dsimp only [j]; by_cases h : ⌊t.1 * n⌋₊ ≤ n - 1
      · rw [min_eq_left h]; linarith [Nat.lt_floor_add_one (t.1 * n)]
      · rw [min_eq_right (Nat.le_of_not_ge h), Nat.cast_sub (Nat.pos_of_ne_zero hn), Nat.cast_one]
        linarith [mul_le_of_le_one_left (Nat.cast_nonneg n) t.2.2]
    (j, ⟨t.1 * n - j, sub_nonneg.mpr hj_le, hs_le⟩)

/-- Segment index produced by `walkSegParam n t` is strictly less than `n` whenever `0 < n`. -/
lemma walkSegParam_fst_lt {n : ℕ} (hn : 0 < n) (t : Set.Icc (0 : ℝ) 1) :
    (walkSegParam n t).1 < n := by
  simp only [walkSegParam, hn.ne', ↓reduceDIte]
  exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)

/-- Concatenation of `n` parametrized segments `seg j : [0, 1] → Z` (or constant `z₀` when
`n = 0`). -/
noncomputable def piecewisePath {Z : Type*} (n : ℕ) (seg : ℕ → Set.Icc (0 : ℝ) 1 → Z)
    (z₀ : Z) (t : Set.Icc (0 : ℝ) 1) : Z :=
  if n = 0 then z₀ else seg (walkSegParam n t).1 (walkSegParam n t).2

/-- Value of `piecewisePath n seg z₀` at `0` when `0 < n`. -/
lemma piecewisePath_zero {Z : Type*} {n : ℕ} (hn : 0 < n)
    (seg : ℕ → Set.Icc (0 : ℝ) 1 → Z) (z₀ : Z) : piecewisePath n seg z₀ 0 = seg 0 0 := by
  have hjs : walkSegParam n 0 = (0, 0) := by ext <;> simp [walkSegParam, hn.ne']
  simp [piecewisePath, hn.ne', hjs]

/-- Value of `piecewisePath n seg z₀` at `1` when `0 < n`. -/
lemma piecewisePath_one {Z : Type*} {n : ℕ} (hn : 0 < n)
    (seg : ℕ → Set.Icc (0 : ℝ) 1 → Z) (z₀ : Z) : piecewisePath n seg z₀ 1 = seg (n - 1) 1 := by
  have hjs : walkSegParam n 1 = (n - 1, 1) := by
    ext <;> simp [walkSegParam, hn.ne', Nat.cast_sub hn]
  simp [piecewisePath, hn.ne', hjs]

/-- Continuity of `piecewisePath n seg z₀` when each segment is continuous and adjacent segments
agree at their shared endpoint. -/
lemma continuous_piecewisePath {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (seg : ℕ → Set.Icc (0 : ℝ) 1 → Z) (z₀ : Z) (hcont : ∀ j < n, Continuous (seg j))
    (hjoin : ∀ j, j + 1 < n → seg j 1 = seg (j + 1) 0) :
    Continuous (piecewisePath n seg z₀) := by
  by_cases hn : n = 0
  · exact (show piecewisePath n seg z₀ = fun _ ↦ z₀ by ext t; simp [piecewisePath, hn]) ▸
      continuous_const
  have hpos := Nat.pos_of_ne_zero hn; have hposR : (0 : ℝ) < n := by positivity
  let S : Fin n → Set (Set.Icc (0 : ℝ) 1) := fun j ↦
    {t | (j.1 : ℝ) / n ≤ t.1 ∧ t.1 ≤ ((j.1 + 1 : ℕ) : ℝ) / n}
  have hcov : (⋃ j : Fin n, S j) = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let k := min ⌊t.1 * n⌋₊ (n - 1)
    refine ⟨⟨k, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hpos zero_lt_one)⟩,
      (div_le_iff₀ hposR).mpr ((Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg t.2.1 hposR.le))), (le_div_iff₀ hposR).mpr ?_⟩
    change t.1 * n ≤ ((k + 1 : ℕ) : ℝ)
    by_cases hfl : ⌊t.1 * n⌋₊ ≤ n - 1
    · rw [show k = ⌊t.1 * n⌋₊ from min_eq_left hfl]; push_cast
      exact (Nat.lt_floor_add_one _).le
    · rw [show k = n - 1 from min_eq_right (Nat.le_of_not_ge hfl), Nat.sub_add_cancel hpos]
      exact mul_le_of_le_one_left hposR.le t.2.2
  refine (locallyFinite_of_finite S).continuous hcov (fun _ ↦
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)) fun j ↦ ?_
  let argFn : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨min (max (t.1 * n - j.1) 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩
  have harg_c : Continuous argFn := Continuous.subtype_mk
    ((((continuous_subtype_val.mul continuous_const).sub continuous_const).max
      continuous_const).min continuous_const) _
  refine ((hcont j.1 j.2).comp harg_c).continuousOn.congr fun t ht ↦ ?_
  have hlo : (j.1 : ℝ) ≤ t.1 * n := (div_le_iff₀ hposR).mp ht.1
  have hhi : t.1 * n ≤ j.1 + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ hposR).mp ht.2
  have hmin_eq : min (max (t.1 * n - j.1) 0) 1 = t.1 * n - j.1 := by
    rw [max_eq_left (sub_nonneg.mpr hlo), min_eq_left (by linarith)]
  dsimp only [piecewisePath, Function.comp_apply]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
  by_cases hlt : t.1 * n < j.1 + 1
  · have hfl : ⌊t.1 * n⌋₊ = j.1 :=
      (Nat.floor_eq_iff (mul_nonneg t.2.1 hposR.le)).mpr ⟨hlo, by exact_mod_cast hlt⟩
    have hmin : min j.1 (n - 1) = j.1 := min_eq_left (Nat.le_pred_of_lt j.2)
    have hjs : walkSegParam n t = (j.1, argFn t) := Prod.ext
      (by simp [walkSegParam, hn, hfl, hmin])
      (Subtype.ext (by simp [walkSegParam, hn, hfl, hmin, argFn, hmin_eq]))
    rw [hjs]
  · have heq : t.1 * n = j.1 + 1 := le_antisymm hhi (not_lt.mp hlt)
    rw [show argFn t = 1 from Subtype.ext (hmin_eq.trans (by simp [heq]))]
    by_cases hj1 : j.1 + 1 = n
    · have ht1' : t = 1 := Subtype.ext ((mul_eq_right₀ hposR.ne').mp (by
        have : (n : ℝ) = j.1 + 1 := by exact_mod_cast hj1.symm
        linarith))
      subst ht1'; have hjs : walkSegParam n 1 = (n - 1, 1) := by
        ext <;> simp [walkSegParam, hn, Nat.cast_sub hpos]
      rw [hjs, show n - 1 = j.1 by omega]
    · have hj_lt : j.1 + 1 < n := lt_of_le_of_ne j.2 hj1
      have hfl : ⌊t.1 * n⌋₊ = j.1 + 1 := by rw [heq]; exact_mod_cast Nat.floor_natCast (j.1 + 1)
      have hmin : min (j.1 + 1) (n - 1) = j.1 + 1 := min_eq_left (Nat.le_pred_of_lt hj_lt)
      have hjs : walkSegParam n t = (j.1 + 1, 0) := Prod.ext (by simp [walkSegParam, hn, hfl, hmin])
        (Subtype.ext (by simp only [walkSegParam, hn, ↓reduceDIte, hfl, hmin, Set.Icc.coe_zero]
                         rw [heq]; push_cast; ring))
      rw [hjs, hjoin j.1 hj_lt]

/-- Piecewise-linear realization of a walk `p : Y.Walk a b` inside `TopRealization Y`. -/
noncomputable def walkRealization {a b : W} (p : Y.Walk a b) (t : Set.Icc (0 : ℝ) 1) :
    TopRealization Y :=
  piecewisePath p.length (fun j s ↦ if hj : j < p.length then
    orientEdgeMap (p.adj_getVert_succ hj) s else TopRealization.vertex a)
    (TopRealization.vertex a) t

private lemma walkRealization_of_pos {a b : W} (p : Y.Walk a b) (hpos : 0 < p.length)
    (t : Set.Icc (0 : ℝ) 1) : walkRealization p t =
      orientEdgeMap (p.adj_getVert_succ (walkSegParam_fst_lt hpos t))
        (walkSegParam p.length t).2 := by
  simp [walkRealization, piecewisePath, hpos.ne', walkSegParam_fst_lt hpos t]

/-- `walkRealization p` starts at `TopRealization.vertex a`. -/
lemma walkRealization_zero {a b : W} (p : Y.Walk a b) :
    walkRealization p 0 = TopRealization.vertex a := by
  by_cases hn : p.length = 0; · simp [walkRealization, piecewisePath, hn]
  have hpos := Nat.pos_of_ne_zero hn
  simp [walkRealization, piecewisePath_zero hpos, hpos, orientEdgeMap_zero]

/-- `walkRealization p` ends at `TopRealization.vertex b`. -/
lemma walkRealization_one {a b : W} (p : Y.Walk a b) :
    walkRealization p 1 = TopRealization.vertex b := by
  by_cases hn : p.length = 0; · simp [walkRealization, piecewisePath, hn, p.eq_of_length_eq_zero hn]
  have hpos := Nat.pos_of_ne_zero hn
  simp [walkRealization, piecewisePath_one hpos, Nat.sub_lt hpos zero_lt_one, orientEdgeMap_one,
    Nat.sub_add_cancel hpos]

private lemma continuous_walkRealization {a b : W} (p : Y.Walk a b) :
    Continuous (walkRealization p) := by
  unfold walkRealization; refine continuous_piecewisePath _ _ (fun j hj ↦ ?_) (fun j hj ↦ by
    simp [hj, Nat.lt_of_succ_lt hj, orientEdgeMap_one, orientEdgeMap_zero])
  exact (show (fun s ↦ if h' : j < p.length then orientEdgeMap (p.adj_getVert_succ h') s
    else TopRealization.vertex a) = orientEdgeMap (p.adj_getVert_succ hj) from by
      ext s; simp [hj]) ▸ continuous_orientEdgeMap _

private lemma walkRealization_case {a b : W} (p : Y.Walk a b) (hpos : 0 < p.length)
    (t : Set.Icc (0 : ℝ) 1) :
    (∃ k ≤ p.length, (k : ℝ) = t.1 * p.length ∧
      walkRealization p t = TopRealization.vertex (p.getVert k)) ∨
    (∃ s : Set.Icc (0 : ℝ) 1, s.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      walkRealization p t = TopRealization.edgeMap
        ⟨s(p.getVert (walkSegParam p.length t).1, p.getVert ((walkSegParam p.length t).1 + 1)),
          Y.mem_edgeSet.mpr (p.adj_getVert_succ (walkSegParam_fst_lt hpos t))⟩ s) := by
  set js := walkSegParam p.length t; have hj := walkSegParam_fst_lt hpos t
  have hpar : t.1 * p.length = js.1 + js.2.1 := by simp [js, walkSegParam, hpos.ne']
  rw [walkRealization_of_pos p hpos t]
  by_cases hs0 : js.2.1 = 0
  · exact Or.inl ⟨js.1, hj.le, by linarith,
      by rw [show js.2 = 0 from Subtype.ext hs0, orientEdgeMap_zero]⟩
  · by_cases hs1 : js.2.1 = 1
    · exact Or.inl ⟨js.1 + 1, hj, by push_cast; linarith,
        by rw [show js.2 = 1 from Subtype.ext hs1, orientEdgeMap_one]⟩
    · exact Or.inr (orientEdgeMap_Ioo_eq (p.adj_getVert_succ hj)
        ⟨lt_of_le_of_ne js.2.2.1 (Ne.symm hs0), lt_of_le_of_ne js.2.2.2 hs1⟩)

private lemma walkRealization_mem {a b : W} (p : Y.Walk a b) (t : Set.Icc (0 : ℝ) 1) :
    (∃ v ∈ p.support, walkRealization p t = TopRealization.vertex v) ∨
    (∃ (j : Fin p.length) (s : Set.Icc (0 : ℝ) 1), s.1 ∈ Set.Ioo 0 1 ∧
      walkRealization p t = TopRealization.edgeMap
        ⟨s(p.getVert j.1, p.getVert (j.1 + 1)), Y.mem_edgeSet.mpr (p.adj_getVert_succ j.2)⟩ s) := by
  by_cases hn : p.length = 0
  · exact Or.inl ⟨a, p.start_mem_support, by simp [walkRealization, piecewisePath, hn]⟩
  · have hpos := Nat.pos_of_ne_zero hn
    rcases walkRealization_case p hpos t with ⟨k, _, _, hk⟩ | ⟨s, hs, hseq⟩
    · exact Or.inl ⟨p.getVert k, p.getVert_mem_support k, hk⟩
    · exact Or.inr ⟨⟨_, walkSegParam_fst_lt hpos t⟩, s, hs, hseq⟩

private lemma walkRealization_Ioo_interior_of_isPath {a b : W} {p : Y.Walk a b} (hp : p.IsPath)
    (hne : a ≠ b) {t : Set.Icc (0 : ℝ) 1} (ht : t.1 ∈ Set.Ioo 0 1) :
    (∃ v ∈ p.support, v ≠ a ∧ v ≠ b ∧ walkRealization p t = TopRealization.vertex v) ∨
    (∃ (j : Fin p.length) (s : Set.Icc (0 : ℝ) 1), s.1 ∈ Set.Ioo 0 1 ∧
      walkRealization p t = TopRealization.edgeMap
        ⟨s(p.getVert j.1, p.getVert (j.1 + 1)), Y.mem_edgeSet.mpr (p.adj_getVert_succ j.2)⟩ s) := by
  have hpos : 0 < p.length := by by_contra h0; exact hne (p.eq_of_length_eq_zero (by omega))
  have hposR : (0 : ℝ) < p.length := Nat.cast_pos.mpr hpos
  rcases walkRealization_case p hpos t with ⟨k, hk_le, hpar, hk⟩ | ⟨s, hs, hseq⟩
  · have h0 : 0 < k := by
      by_contra hk0; have : k = 0 := by omega
      rw [this, Nat.cast_zero] at hpar; linarith [mul_pos ht.1 hposR]
    have hl : k < p.length := by
      by_contra hkl; have : k = p.length := by omega
      rw [this] at hpar; linarith [mul_lt_of_lt_one_left hposR ht.2]
    have hneq : ∀ m ≤ p.length, m ≠ k → p.getVert k ≠ p.getVert m := fun m hm hne' heq ↦ by
      rw [p.getVert_eq_support_getElem hk_le, p.getVert_eq_support_getElem hm] at heq
      exact hne' (hp.support_nodup.getElem_inj_iff.mp heq).symm
    exact Or.inl ⟨p.getVert k, p.getVert_mem_support k,
      fun ha ↦ hneq 0 (Nat.zero_le _) (by omega) (ha.trans p.getVert_zero.symm),
      fun hb ↦ hneq p.length le_rfl (by omega) (hb.trans p.getVert_length.symm), hk⟩
  · exact Or.inr ⟨⟨_, walkSegParam_fst_lt hpos t⟩, s, hs, hseq⟩

private lemma walkRealization_injective_of_isPath {a b : W} {p : Y.Walk a b} (hp : p.IsPath)
    (hpos : 0 < p.length) : Function.Injective (walkRealization p) := by
  have hposR : (0 : ℝ) < p.length := Nat.cast_pos.mpr hpos
  have hget_inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j :=
    fun i j hi hj heq ↦ by
      rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
      exact hp.support_nodup.getElem_inj_iff.mp heq
  intro t₁ t₂ ht
  have heq_t : t₁.1 * p.length = t₂.1 * p.length → t₁ = t₂ :=
    fun h ↦ Subtype.ext (mul_right_cancel₀ hposR.ne' h)
  rcases walkRealization_case p hpos t₁ with ⟨k₁, hk₁, hpar₁, hr₁⟩ | ⟨s₁, hs₁, hr₁⟩ <;>
    rcases walkRealization_case p hpos t₂ with ⟨k₂, hk₂, hpar₂, hr₂⟩ | ⟨s₂, hs₂, hr₂⟩
  · rw [hr₁, hr₂] at ht
    exact heq_t (by
      rw [← hpar₁, ← hpar₂, hget_inj k₁ k₂ hk₁ hk₂ (TopRealization.vertex_injective ht)])
  · exact absurd (hr₁ ▸ hr₂ ▸ ht) (TopRealization.vertex_ne_edgeMap_of_mem_Ioo _ _ hs₂)
  · exact absurd (hr₁ ▸ hr₂ ▸ ht).symm (TopRealization.vertex_ne_edgeMap_of_mem_Ioo _ _ hs₁)
  · set js₁ := walkSegParam p.length t₁; set js₂ := walkSegParam p.length t₂
    have hj₁ := walkSegParam_fst_lt hpos t₁; have hj₂ := walkSegParam_fst_lt hpos t₂
    have hed : (⟨s(p.getVert js₁.1, p.getVert (js₁.1 + 1)),
        Y.mem_edgeSet.mpr (p.adj_getVert_succ hj₁)⟩ : Y.edgeSet) =
        ⟨s(p.getVert js₂.1, p.getVert (js₂.1 + 1)),
        Y.mem_edgeSet.mpr (p.adj_getVert_succ hj₂)⟩ := by
      by_contra hne; exact TopRealization.edgeMap_ne_edgeMap_of_ne_of_mem_Ioo hne hs₁
        (hr₁.symm.trans (ht.trans hr₂))
    have hij : js₁.1 = js₂.1 := by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hed) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hget_inj _ _ hj₁.le hj₂.le h1
      · have := hget_inj _ _ hj₁.le hj₂ h1; have := hget_inj _ _ hj₁ hj₂.le h2; omega
    have haux : ∀ (k : Fin p.length) (_ : k = ⟨js₂.1, hj₂⟩) (x₁ x₂ : Set.Icc (0 : ℝ) 1),
        orientEdgeMap (p.adj_getVert_succ k.2) x₁ = orientEdgeMap (p.adj_getVert_succ hj₂) x₂ →
        x₁ = x₂ := by rintro k rfl x₁ x₂ hx; exact orientEdgeMap_injective _ hx
    have hseq := haux ⟨js₁.1, hj₁⟩ (Fin.ext hij) js₁.2 js₂.2
      ((walkRealization_of_pos p hpos t₁).symm.trans (ht.trans (walkRealization_of_pos p hpos t₂)))
    have hp1 : t₁.1 * p.length = js₁.1 + js₁.2.1 := by simp [js₁, walkSegParam, hpos.ne']
    have hp2 : t₂.1 * p.length = js₂.1 + js₂.2.1 := by simp [js₂, walkSegParam, hpos.ne']
    exact heq_t (by rw [hp1, hp2, hij, congrArg Subtype.val hseq])

/-- Continuous topological realization `TopRealization Γ → TopRealization Y` of a wiring. -/
noncomputable def Wiring.toTopRealizationMap (f : Wiring Γ Y) :
    TopRealization Γ → TopRealization Y :=
  TopRealization.lift (fun v ↦ TopRealization.vertex (f.vertexMap v))
    (fun e t ↦ walkRealization (f.edgeWalk e) t)
    (fun e ↦ walkRealization_zero (f.edgeWalk e)) (fun e ↦ walkRealization_one (f.edgeWalk e))

@[simp] lemma Wiring.toTopRealizationMap_vertex (f : Wiring Γ Y) (v : V) :
    f.toTopRealizationMap (TopRealization.vertex v) = TopRealization.vertex (f.vertexMap v) := rfl

@[simp] lemma Wiring.toTopRealizationMap_edgeMap (f : Wiring Γ Y) (e : Γ.edgeSet)
    (t : Set.Icc (0 : ℝ) 1) :
    f.toTopRealizationMap (TopRealization.edgeMap e t) = walkRealization (f.edgeWalk e) t := rfl

/-- Continuity of `Wiring.toTopRealizationMap`. -/
lemma Wiring.continuous_toTopRealizationMap (f : Wiring Γ Y) : Continuous f.toTopRealizationMap :=
  TopRealization.continuous_lift _ _ _ _ fun e ↦ continuous_walkRealization (f.edgeWalk e)

/-- An injective wiring induces an injective topological realization map. -/
lemma Wiring.toTopRealizationMap_injective_of_isInjective {f : Wiring Γ Y} (hf : f.IsInjective) :
    Function.Injective f.toTopRealizationMap := by
  have hne_end : ∀ e : Γ.edgeSet, f.vertexMap (edgeFst Γ e) ≠ f.vertexMap (edgeSnd Γ e) :=
    fun e h ↦ edgeFst_ne_edgeSnd Γ e (hf.injective h)
  refine TopRealization.lift_injective _ _ _ _
    (TopRealization.vertex_injective.comp hf.injective) ?_ ?_ ?_
  · intro e; refine walkRealization_injective_of_isPath (hf.isPath e) ?_
    by_contra h0; exact hne_end e ((f.edgeWalk e).eq_of_length_eq_zero (by omega))
  · intro v e t ht h
    rcases walkRealization_mem (f.edgeWalk e) t with ⟨w, hw_supp, hwr⟩ | ⟨_, _, hs, hwr⟩
    · rw [hwr] at h; have hvw := TopRealization.vertex_injective h
      by_cases hv : v ∈ e.1
      · rcases walkRealization_Ioo_interior_of_isPath (hf.isPath e) (hne_end e) ht with
            ⟨_, _, hw'1, hw'2, hwr'⟩ | ⟨_, _, hs', hwr'⟩
        · have hvw' := TopRealization.vertex_injective (h.trans (hwr.symm.trans hwr'))
          rw [← mk_edgeFst_edgeSnd Γ e, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> [exact hw'1 hvw'.symm; exact hw'2 hvw'.symm]
        · exact TopRealization.vertex_ne_edgeMap_of_mem_Ioo _ _ hs' (h.trans (hwr.symm.trans hwr'))
      · exact hf.notMem_support e v hv (hvw ▸ hw_supp)
    · rw [hwr] at h; exact TopRealization.vertex_ne_edgeMap_of_mem_Ioo _ _ hs h
  · intro e₁ e₂ hne t₁ t₂ ht₁ ht₂ h
    rcases walkRealization_Ioo_interior_of_isPath (hf.isPath e₁) (hne_end e₁) ht₁ with
        ⟨w₁, hw₁_supp, hw₁a, hw₁b, hwr₁⟩ | ⟨j₁, _, hs₁, hwr₁⟩ <;>
      rcases walkRealization_Ioo_interior_of_isPath (hf.isPath e₂) (hne_end e₂) ht₂ with
          ⟨_, hw₂_supp, _, _, hwr₂⟩ | ⟨j₂, _, hs₂, hwr₂⟩
    · rw [hwr₁, hwr₂] at h; obtain rfl := TopRealization.vertex_injective h
      obtain ⟨v, hv₁, _, hv_eq⟩ := hf.support_inter e₁ e₂ hne w₁ hw₁_supp hw₂_supp
      rw [← mk_edgeFst_edgeSnd Γ e₁, Sym2.mem_iff] at hv₁
      rcases hv₁ with rfl | rfl <;> [exact hw₁a hv_eq.symm; exact hw₁b hv_eq.symm]
    · rw [hwr₁, hwr₂] at h; exact TopRealization.vertex_ne_edgeMap_of_mem_Ioo _ _ hs₂ h
    · rw [hwr₁, hwr₂] at h; exact TopRealization.vertex_ne_edgeMap_of_mem_Ioo _ _ hs₁ h.symm
    · rw [hwr₁, hwr₂] at h
      have heq' : (⟨s((f.edgeWalk e₁).getVert j₁.1, (f.edgeWalk e₁).getVert (j₁.1 + 1)),
          Y.mem_edgeSet.mpr ((f.edgeWalk e₁).adj_getVert_succ j₁.2)⟩ : Y.edgeSet) =
          ⟨s((f.edgeWalk e₂).getVert j₂.1, (f.edgeWalk e₂).getVert (j₂.1 + 1)),
          Y.mem_edgeSet.mpr ((f.edgeWalk e₂).adj_getVert_succ j₂.2)⟩ := by
        by_contra hnee; exact TopRealization.edgeMap_ne_edgeMap_of_ne_of_mem_Ioo hnee hs₁ h
      have hm₂ := (f.edgeWalk e₂).mk_mem_edges_iff_exists.mpr ⟨j₂.1, j₂.2, rfl⟩
      have hsub : s((f.edgeWalk e₁).getVert j₁.1, (f.edgeWalk e₁).getVert (j₁.1 + 1)) =
          s((f.edgeWalk e₂).getVert j₂.1, (f.edgeWalk e₂).getVert (j₂.1 + 1)) :=
        congrArg Subtype.val heq'
      rw [← hsub] at hm₂
      exact hf.disjoint_edges e₁ e₂ hne
        ((f.edgeWalk e₁).mk_mem_edges_iff_exists.mpr ⟨j₁.1, j₁.2, rfl⟩) hm₂

/-- On a finite vertex set, an injective wiring induces a topological embedding
`TopRealization Γ → TopRealization Y`. -/
lemma Wiring.isEmbedding_toTopRealizationMap_of_isInjective [Finite V] {f : Wiring Γ Y}
    (hf : f.IsInjective) : Topology.IsEmbedding f.toTopRealizationMap :=
  TopRealization.isEmbedding_of_continuous_injective f.continuous_toTopRealizationMap
    (f.toTopRealizationMap_injective_of_isInjective hf)

/-- Every point in the image of `f.toTopRealizationMap` is either a vertex in `f.imageVerts` or
lies on the closed edge image of an edge in `f.imageEdges`. -/
lemma Wiring.toTopRealizationMap_mem_imageVerts_or_edgeImage (f : Wiring Γ Y)
    (x : TopRealization Γ) :
    (∃ w ∈ f.imageVerts, f.toTopRealizationMap x = TopRealization.vertex w) ∨
      ∃ e' : Y.edgeSet, e'.1 ∈ f.imageEdges ∧
        f.toTopRealizationMap x ∈ TopRealization.edgeImage e' := by
  rcases TopRealization.eq_vertex_or_edgeMap_Ioo x with ⟨v, rfl⟩ | ⟨e, t, _, rfl⟩
  · exact Or.inl ⟨f.vertexMap v, f.vertexMap_mem_imageVerts v, rfl⟩
  · rw [Wiring.toTopRealizationMap_edgeMap]
    rcases walkRealization_mem (f.edgeWalk e) t with ⟨w, hw, hwr⟩ | ⟨j, s, _, hwr⟩
    · exact Or.inl ⟨w, Wiring.mem_imageVerts_iff.mpr (Or.inr ⟨e, hw⟩), hwr⟩
    · exact Or.inr ⟨⟨s((f.edgeWalk e).getVert j.1, (f.edgeWalk e).getVert (j.1 + 1)),
        Y.mem_edgeSet.mpr ((f.edgeWalk e).adj_getVert_succ j.2)⟩,
        Wiring.mem_imageEdges_iff.mpr
          ⟨e, (f.edgeWalk e).mk_mem_edges_iff_exists.mpr ⟨j.1, j.2, rfl⟩⟩,
        ⟨s, hwr.symm⟩⟩

/-- Composing an $\varepsilon$-thick embedding of `TopRealization Y` with the topological
realization of an injective wiring `Γ → Y` yields an $\varepsilon$-thick embedding of
`TopRealization Γ`. -/
lemma IsThickEmbedding.comp_wiring [Finite V] {Z : Type*} [PseudoMetricSpace Z] {ε : ℝ}
    {f : Wiring Γ Y} (hf : f.IsInjective) {g : TopRealization Y → Z}
    (hg : IsThickEmbedding Y ε g) : IsThickEmbedding Γ ε (g ∘ f.toTopRealizationMap) := by
  have hsupp_mem : ∀ (e : Γ.edgeSet) (j : Fin (f.edgeWalk e).length) {w : W},
      w ∈ (⟨s((f.edgeWalk e).getVert j.1, (f.edgeWalk e).getVert (j.1 + 1)),
        Y.mem_edgeSet.mpr ((f.edgeWalk e).adj_getVert_succ j.2)⟩ : Y.edgeSet).1 →
      w ∈ (f.edgeWalk e).support := fun e j _ hw ↦ (f.edgeWalk e).mem_support_of_mem_edges
    ((f.edgeWalk e).mk_mem_edges_iff_exists.mpr ⟨j.1, j.2, rfl⟩) hw
  refine ⟨hg.1.comp (f.isEmbedding_toTopRealizationMap_of_isInjective hf),
    fun u v huv ↦ hg.2.1 (f.vertexMap u) (f.vertexMap v) (fun h ↦ huv (hf.injective h)),
    fun e t v hv ↦ ?_, fun e₁ e₂ t₁ t₂ hdisj ↦ ?_⟩
  · rcases walkRealization_mem (f.edgeWalk e) t with ⟨w, hw_supp, hwr⟩ | ⟨j, s, _, hwr⟩
    · rw [Function.comp_apply, Wiring.toTopRealizationMap_edgeMap, hwr]
      exact hg.2.1 w (f.vertexMap v) fun h ↦ hf.notMem_support e v hv (h ▸ hw_supp)
    · rw [Function.comp_apply, Wiring.toTopRealizationMap_edgeMap, hwr]
      exact hg.2.2.1 _ s (f.vertexMap v) fun hm ↦ hf.notMem_support e v hv (hsupp_mem e j hm)
  · have hne : e₁ ≠ e₂ := by
      rintro rfl; exact hdisj (edgeFst Γ e₁) ⟨edgeFst_mem Γ e₁, edgeFst_mem Γ e₁⟩
    have hdisj_supp : ∀ {w : W}, w ∈ (f.edgeWalk e₁).support → w ∈ (f.edgeWalk e₂).support →
        False := fun h1 h2 ↦ by
      obtain ⟨v, hv₁, hv₂, _⟩ := hf.support_inter e₁ e₂ hne _ h1 h2; exact hdisj v ⟨hv₁, hv₂⟩
    simp only [Function.comp_apply, Wiring.toTopRealizationMap_edgeMap]
    rcases walkRealization_mem (f.edgeWalk e₁) t₁ with ⟨w₁, hw₁, hwr₁⟩ | ⟨j₁, s₁, _, hwr₁⟩ <;>
      rcases walkRealization_mem (f.edgeWalk e₂) t₂ with ⟨w₂, hw₂, hwr₂⟩ | ⟨j₂, s₂, _, hwr₂⟩ <;>
      rw [hwr₁, hwr₂]
    · exact hg.2.1 w₁ w₂ fun heq ↦ hdisj_supp hw₁ (heq ▸ hw₂)
    · rw [_root_.dist_comm]; exact hg.2.2.1 _ s₂ w₁ fun hm ↦ hdisj_supp hw₁ (hsupp_mem e₂ j₂ hm)
    · exact hg.2.2.1 _ s₁ w₂ fun hm ↦ hdisj_supp (hsupp_mem e₁ j₁ hm) hw₂
    · exact hg.2.2.2 _ _ s₁ s₂ fun _ ⟨hm₁, hm₂⟩ ↦
        hdisj_supp (hsupp_mem e₁ j₁ hm₁) (hsupp_mem e₂ j₂ hm₂)

end WiringRealization

end SimpleGraph

/-! ### 2. Fine-to-Coarse Transfer (`prop:cw-fine-to-coarse`) -/

section FineToCoarse

open SimpleGraph

private lemma card_le_of_ball_pack {M ι : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (μ : Measure M) (s : Finset ι) (p : ι → M) {r₀ R c₀ C : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hc : ∀ x : M, ENNReal.ofReal c₀ ≤ μ (Metric.ball x r₀))
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ Metric.ball (p i) r₀)
    (hcover : ∃ x₀ : M, (∀ i ∈ s, Metric.ball (p i) r₀ ⊆ Metric.ball x₀ R) ∧
      μ (Metric.ball x₀ R) ≤ ENNReal.ofReal C) : s.card ≤ ⌊C / c₀⌋₊ := by
  obtain ⟨x₀, hsub, hC_le⟩ := hcover
  have hsum : (s.card : ℝ≥0∞) * ENNReal.ofReal c₀ ≤ ENNReal.ofReal C := calc
    (s.card : ℝ≥0∞) * ENNReal.ofReal c₀ = ∑ _i ∈ s, ENNReal.ofReal c₀ := by simp
    _ ≤ ∑ i ∈ s, μ (Metric.ball (p i) r₀) := Finset.sum_le_sum fun i _ ↦ hc _
    _ = μ (⋃ i ∈ s, Metric.ball (p i) r₀) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ μ (Metric.ball x₀ R) := measure_mono (Set.iUnion₂_subset hsub)
    _ ≤ ENNReal.ofReal C := hC_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hC] at hsum
  exact Nat.le_floor ((le_div_iff₀ hc₀).mpr hsum)

private lemma sum_measure_ball_le_mul_thickening {M ι : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) (J : Finset ι) (p : ι → M)
    {r₀ : ℝ} (hr₀ : r₀ ≤ 1) {S : Set M} (hp : ∀ i ∈ J, p i ∈ S) (N : ℕ)
    (hmult : ∀ x : M, {i ∈ (J : Set ι) | x ∈ Metric.ball (p i) r₀}.ncard ≤ N) :
    ∑ i ∈ J, μ (Metric.ball (p i) r₀) ≤ (N : ℝ≥0∞) * μ (Metric.thickening 1 S) := by
  classical
  let U := Metric.thickening 1 S
  have hsub : ∀ i ∈ J, Metric.ball (p i) r₀ ⊆ U := fun i hi x hx ↦
    Metric.mem_thickening_iff.mpr ⟨p i, hp i hi, (Metric.mem_ball.mp hx).trans_le hr₀⟩
  let ind : ι → M → ℝ≥0∞ := fun i ↦ (Metric.ball (p i) r₀).indicator (fun _ ↦ 1)
  have hind : ∀ i, Measurable (ind i) :=
    fun _ ↦ measurable_const.indicator isOpen_ball.measurableSet
  have hsum_int : ∀ s : Finset ι, (∑ i ∈ s, ∫⁻ x, ind i x ∂μ) = ∫⁻ x, ∑ i ∈ s, ind i x ∂μ := by
    intro s; induction s using Finset.induction with
    | empty => simp
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, ih, ← lintegral_add_left (hind a)]
      exact lintegral_congr fun x ↦ by simp [Finset.sum_insert hat]
  calc ∑ i ∈ J, μ (Metric.ball (p i) r₀)
      = ∑ i ∈ J, ∫⁻ x, ind i x ∂μ := Finset.sum_congr rfl fun i _ ↦ by
          simp [ind, lintegral_indicator isOpen_ball.measurableSet]
    _ = ∫⁻ x, ∑ i ∈ J, ind i x ∂μ := hsum_int J
    _ ≤ ∫⁻ x, (N : ℝ≥0∞) * U.indicator (fun _ ↦ 1) x ∂μ := lintegral_mono fun x ↦ by
          by_cases hxU : x ∈ U
          · simp only [Set.indicator_of_mem hxU, mul_one]
            let F := J.filter fun i ↦ x ∈ Metric.ball (p i) r₀
            have hsum : ∑ i ∈ J, ind i x = (F.card : ℝ≥0∞) := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by
                by_cases hx : x ∈ Metric.ball (p i) r₀ <;> simp [ind, hx]
            have hF : F.card ≤ N := by
              have h := hmult x
              rwa [show {i ∈ (J : Set ι) | x ∈ Metric.ball (p i) r₀} = (F : Set ι)
                by ext i; simp [F], Set.ncard_coe_finset] at h
            rw [hsum]; exact_mod_cast hF
          · have hz : ∀ i ∈ J, ind i x = 0 := fun i hi ↦
              Set.indicator_of_notMem (fun hx ↦ hxU (hsub i hi hx)) _
            simp [Finset.sum_eq_zero hz, Set.indicator_of_notMem hxU]
    _ = (N : ℝ≥0∞) * μ U := by
          rw [lintegral_const_mul _ (measurable_const.indicator isOpen_thickening.measurableSet),
            lintegral_indicator isOpen_thickening.measurableSet, setLIntegral_one]

private lemma exists_minimal_step_partition {M : Type*} [PseudoMetricSpace M]
    {γ : Set.Icc (0 : ℝ) 1 → M} (hγ : Continuous γ) {T : ℝ} (hT : 0 < T) :
    ∃ (n : ℕ), 0 < n ∧ ∃ t : Fin (n + 1) → Set.Icc (0 : ℝ) 1,
      t 0 = 0 ∧ t (Fin.last n) = 1 ∧ StrictMono t ∧
      (∀ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ)) ≤ T) ∧
      (∀ i j : Fin (n + 1), i.1 + 2 ≤ j.1 → T < dist (γ (t i)) (γ (t j))) := by
  classical
  let P : ℕ → Prop := fun n ↦ 0 < n ∧ ∃ t : Fin (n + 1) → Set.Icc (0 : ℝ) 1,
    t 0 = 0 ∧ t (Fin.last n) = 1 ∧ StrictMono t ∧
    ∀ i : Fin n, dist (γ (t i.castSucc)) (γ (t i.succ)) ≤ T
  have hex : ∃ n, P n := by
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hγ) T hT
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδpos; let n := m + 1
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    let t : Fin (n + 1) → Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨(i.1 : ℝ) / n, div_nonneg (Nat.cast_nonneg _) hnR.le,
        (div_le_one hnR).mpr (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩
    refine ⟨n, Nat.succ_pos m, t, Subtype.ext (by simp [t]), Subtype.ext (by simp [t, hnR.ne']),
      fun a b hab ↦ Subtype.mk_lt_mk.mpr (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hnR),
      fun i ↦ (hδ ?_).le⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hdiff : (t i.castSucc).1 - (t i.succ).1 = -(1 / (n : ℝ)) := by
      simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    have hnd : 1 / (n : ℝ) < δ := by simpa [n] using hm
    rw [hdiff]; constructor <;> linarith [one_div_pos.mpr hnR]
  let n₀ := Nat.find hex
  obtain ⟨hn₀_pos, t, ht0, ht1, ht_mono, ht_step⟩ := Nat.find_spec hex
  refine ⟨n₀, hn₀_pos, t, ht0, ht1, ht_mono, ht_step, fun i j hij ↦ ?_⟩
  by_contra hle; push Not at hle
  let d := j.1 - i.1 - 1; let k := n₀ - d; have hj_le : j.1 ≤ n₀ := Nat.le_of_lt_succ j.2
  let s : Fin (k + 1) → Set.Icc (0 : ℝ) 1 := fun m ↦
    if m.1 ≤ i.1 then t ⟨m.1, by omega⟩ else t ⟨m.1 + d, by omega⟩
  refine Nat.find_min hex (by omega : k < n₀) ⟨by omega, s, by simp [s, ht0], ?_, fun a b hab ↦ ?_,
      fun m ↦ ?_⟩
  · have hlast : (⟨k + d, by omega⟩ : Fin (n₀ + 1)) = Fin.last n₀ := by ext; simp [k, d]; omega
    simp only [s, Fin.val_last, show ¬ (k ≤ i.1) by omega, ↓reduceIte]; rw [hlast, ht1]
  · by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1 <;> simp only [s, ha, hb, ↓reduceIte]
    · exact ht_mono (Fin.mk_lt_mk.mpr hab)
    · exact ht_mono (Fin.mk_lt_mk.mpr (by omega))
    · exact absurd ((Nat.le_of_lt hab).trans hb) ha
    · exact ht_mono (Fin.mk_lt_mk.mpr (by omega))
  · have hm_lt := m.2; have hi_lt := i.2
    by_cases hm1 : m.1 + 1 ≤ i.1
    · simp only [s, Fin.val_castSucc, Fin.val_succ, show m.1 ≤ i.1 by omega, hm1, ↓reduceIte]
      exact ht_step ⟨m.1, by omega⟩
    · by_cases hm0 : m.1 ≤ i.1
      · have hm_eq : m.1 = i.1 := by omega
        have hmid : m.1 + 1 + d = j.1 := by dsimp only [d]; omega
        simp only [s, Fin.val_castSucc, Fin.val_succ, hm0, hm1, ↓reduceIte,
          (Fin.ext hm_eq : (⟨m.1, by omega⟩ : Fin (n₀ + 1)) = i),
          (Fin.ext hmid : (⟨m.1 + 1 + d, hmid ▸ j.2⟩ : Fin (n₀ + 1)) = j)]; exact hle
      · have hm_lt' : m.1 + d < n₀ := by dsimp only [k, d] at hm_lt ⊢; omega
        simp only [s, Fin.val_castSucc, Fin.val_succ, hm0, hm1, ↓reduceIte]
        have hb : (⟨m.1 + 1 + d, by omega⟩ : Fin (n₀ + 1)) =
            (⟨m.1 + d, hm_lt'⟩ : Fin n₀).succ := by ext; dsimp; omega
        change dist (γ (t (⟨m.1 + d, hm_lt'⟩ : Fin n₀).castSucc)) (γ (t ⟨m.1 + 1 + d, _⟩)) ≤ T
        rw [hb]; exact ht_step ⟨m.1 + d, hm_lt'⟩

private lemma concat_shortest_walks {W : Type*} {Y : SimpleGraph W} (hY : Y.Connected)
    {kMax : ℕ} : ∀ {n : ℕ} (v : Fin (n + 1) → W),
      (∀ i : Fin n, Y.dist (v i.castSucc) (v i.succ) ≤ kMax) →
      ∃ p : Y.Walk (v 0) (v (Fin.last n)),
        p.length ≤ kMax * n ∧ ∀ w ∈ p.support, ∃ i : Fin (n + 1), Y.dist w (v i) ≤ kMax
  | 0, v, _ => ⟨Walk.nil, by simp, fun w hw ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hw; exact ⟨0, by simp [hw]⟩⟩
  | n + 1, v, hstep => by
      obtain ⟨p₁, hp₁_len, hp₁_supp⟩ :=
        concat_shortest_walks hY (fun i ↦ v i.castSucc) (fun i ↦ hstep i.castSucc)
      obtain ⟨q, hq_len⟩ :=
        hY.exists_walk_length_eq_dist (v (Fin.last n).castSucc) (v (Fin.last (n + 1)))
      let p := (p₁.append q).copy (congrArg v Fin.castSucc_zero) rfl
      refine ⟨p, ?_, fun w hw ↦ ?_⟩
      · have hlen : p.length = p₁.length + q.length := by
          dsimp only [p]; rw [Walk.length_copy, Walk.length_append]
        have hs : Y.dist (v (Fin.last n).castSucc) (v (Fin.last (n + 1))) ≤ kMax := by
          simpa [Fin.succ_last] using hstep (Fin.last n)
        rw [hlen, hq_len]; nlinarith
      · have hw' : w ∈ (p₁.append q).support := by
          dsimp only [p] at hw; rwa [Walk.support_copy] at hw
        rcases List.mem_append.mp (by rwa [Walk.support_append] at hw') with hw₁ | hw₂
        · obtain ⟨i, hi⟩ := hp₁_supp w hw₁; exact ⟨i.castSucc, hi⟩
        · obtain ⟨q₁, _, hq₁₂⟩ := Walk.mem_support_iff_exists_append.mp (List.tail_subset _ hw₂)
          have hq₁_len : q₁.length ≤ q.length := by
            have hl := congrArg Walk.length hq₁₂; rw [Walk.length_append] at hl; omega
          refine ⟨(Fin.last n).castSucc, ?_⟩; rw [SimpleGraph.dist_comm]
          exact (SimpleGraph.dist_le q₁).trans (hq₁_len.trans (hq_len ▸
            by simpa [Fin.succ_last] using hstep (Fin.last n)))

private lemma adj_edges_card_le {V : Type*} (Γ : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel Γ.Adj] {d : ℕ} (hΓ : Γ.HasMaxDegreeLE d) (e₀ : Γ.edgeSet) :
    (Finset.univ.filter fun e : Γ.edgeSet ↦ edgeFst Γ e₀ ∈ e.1 ∨ edgeSnd Γ e₀ ∈ e.1).card ≤
      2 * d := by
  classical
  have hS : ∀ v : V, (Finset.univ.filter fun e : Γ.edgeSet ↦ v ∈ e.1).card ≤ d := fun v ↦ by
    let g : {e : Γ.edgeSet // v ∈ e.1} → Γ.neighborSet v := fun e ↦
      if h : edgeFst Γ e.1 = v then
        ⟨edgeSnd Γ e.1, by have hadj := edgeFst_adj_edgeSnd Γ e.1; rwa [h] at hadj⟩
      else ⟨edgeFst Γ e.1, by
        rcases Sym2.mem_iff.mp (mk_edgeFst_edgeSnd Γ e.1 ▸ e.2) with h1 | h2
        · exact absurd h1.symm h
        · have hadj := (edgeFst_adj_edgeSnd Γ e.1).symm; rwa [← h2] at hadj⟩
    have hg_inj : Function.Injective g := fun e₁ e₂ heq ↦ by
      have hs : ∀ e : {e : Γ.edgeSet // v ∈ e.1}, e.1.1 = s(v, (g e).1) := fun e ↦ by
        rw [← mk_edgeFst_edgeSnd Γ e.1]; dsimp only [g]; split_ifs with h
        · change s(edgeFst Γ e.1, edgeSnd Γ e.1) = s(v, edgeSnd Γ e.1); rw [h]
        · change s(edgeFst Γ e.1, edgeSnd Γ e.1) = s(v, edgeFst Γ e.1)
          rcases Sym2.mem_iff.mp (mk_edgeFst_edgeSnd Γ e.1 ▸ e.2) with h1 | h2
          · exact absurd h1.symm h
          · rw [← h2, Sym2.eq_swap]
      exact Subtype.ext (Subtype.ext ((hs e₁).trans ((congrArg Subtype.val heq) ▸ (hs e₂).symm)))
    have hle : ({e : Γ.edgeSet | v ∈ e.1}).encard ≤ d :=
      ((ENat.card_coe_set_eq _).symm.trans_le (ENat.card_le_card_of_injective hg_inj)).trans
        ((ENat.card_coe_set_eq _).trans_le (hΓ v))
    rw [show {e : Γ.edgeSet | v ∈ e.1} =
      ((Finset.univ.filter fun e : Γ.edgeSet ↦ v ∈ e.1 : Finset Γ.edgeSet) : Set Γ.edgeSet) by
      ext e; simp, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hle; exact hle
  have hsub : (Finset.univ.filter fun e : Γ.edgeSet ↦ edgeFst Γ e₀ ∈ e.1 ∨ edgeSnd Γ e₀ ∈ e.1) ⊆
      (Finset.univ.filter fun e : Γ.edgeSet ↦ edgeFst Γ e₀ ∈ e.1) ∪
      (Finset.univ.filter fun e : Γ.edgeSet ↦ edgeSnd Γ e₀ ∈ e.1) := fun e he ↦ by
    simpa using (Finset.mem_filter.mp he).2
  have h1 := hS (edgeFst Γ e₀); have h2 := hS (edgeSnd Γ e₀)
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

private lemma parity_ball_filter_card_le_one {M : Type*} [PseudoMetricSpace M]
    {n : ℕ} (pt : Fin (n - 1) → M) {x : M} {r₀ T : ℝ} (h2r₀ : 2 * r₀ ≤ T)
    (J : Finset (Fin (n - 1))) (hball : ∀ j ∈ J, x ∈ Metric.ball (pt j) r₀)
    (hP : ∀ a ∈ J, ∀ b ∈ J, a.1 < b.1 → a.1 + 2 ≤ b.1)
    (hfar : ∀ a b : Fin (n - 1), a.1 + 2 ≤ b.1 → T < dist (pt a) (pt b)) : J.card ≤ 1 :=
  Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    by_contra hne
    have hb₁ := Metric.mem_ball.mp (hball j₁ hj₁); have hb₂ := Metric.mem_ball.mp (hball j₂ hj₂)
    have htri := dist_triangle (pt j₁) x (pt j₂); rw [_root_.dist_comm (pt j₁) x] at htri
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · linarith [hfar j₁ j₂ (hP j₁ hj₁ j₂ hj₂ hlt)]
    · rw [_root_.dist_comm] at htri; linarith [hfar j₂ j₁ (hP j₂ hj₂ j₁ hj₁ hgt)]

/-- **Fine-to-coarse transfer (`prop:cw-fine-to-coarse`)**: any $T$-thick topological embedding
of a finite bounded-degree graph into a metric measure space $(M, \mu)$ of controlled growth
quasi-isometric to a connected graph $Y$ yields a coarse $k$-wiring into $Y$ with linearly
controlled diameter and volume. -/
theorem _root_.SimpleGraph.exists_coarse_wiring_of_isThickEmbedding
    {M : Type*} [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} (hμ : HasControlledGrowth μ)
    {W : Type*} {Y : SimpleGraph W} [Fact Y.Connected]
    (hqi : Metric.IsQuasiIsometric M Y.WithGraphDist) (d : ℕ) {T : ℝ} (hT : 0 < T) :
    ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} (Γ : SimpleGraph V) [Finite V], Γ.HasMaxDegreeLE d →
        ∀ φ : TopRealization Γ → M, IsThickEmbedding Γ T φ →
          ∃ ψ : Wiring Γ Y, ψ.IsCoarse k ∧
            ψ.diam ≤ C * embeddingDiam φ ∧ (ψ.volume : ℝ) ≤ C * embeddingVol μ φ := by
  classical
  have hYconn : Y.Connected := Fact.out
  rcases hqi with ⟨L_qi, C_qi, f, hf_emb, _⟩; have hL_pos := hf_emb.pos
  let r₀ : ℝ := min (T / 2) 1
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hT) zero_lt_one
  have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
  have h2r₀_le : 2 * r₀ ≤ T := by linarith [min_le_left (T / 2) 1]
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hμ.exists_pos_lower_ball_bound hr₀_pos
  obtain ⟨C_v, hC_v_pos, hC_v⟩ := hμ.exists_pos_upper_ball_bound
    (add_pos_of_nonneg_of_pos (mul_nonneg hL_pos.le hf_emb.nonneg) hr₀_pos)
  let kStep : ℕ := ⌊L_qi * T + C_qi⌋₊
  have hD_e_pos : 0 < L_qi * (2 * kStep + C_qi) + r₀ := add_pos_of_nonneg_of_pos
    (mul_nonneg hL_pos.le (add_nonneg (by positivity) hf_emb.nonneg)) hr₀_pos
  obtain ⟨C_e, hC_e_pos, hC_e⟩ := hμ.exists_pos_upper_ball_bound hD_e_pos
  let k : ℕ := max 1 (max ⌊C_v / c₀⌋₊ (⌊C_e / c₀⌋₊ * (2 * d)))
  let C_diam : ℝ := max 1 (L_qi + (2 * kStep + C_qi) / T)
  let C_vol : ℝ := ((kStep : ℝ) + 1) * ((1 : ℝ) + d) * (4 * d + 1) / c₀
  let C : ℝ := max C_diam C_vol
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _)
  refine ⟨k, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), C, hC_pos, fun {V} Γ _ hΓ φ hφ ↦ ?_⟩
  by_cases hV_empty : IsEmpty V
  · let ψ : Wiring Γ Y :=
      ⟨fun v ↦ (hV_empty.false v).elim, fun e ↦ (hV_empty.false (edgeFst Γ e)).elim⟩
    have himg : ψ.imageVerts = ∅ := by
      ext w; simp only [Wiring.mem_imageVerts_iff, Set.mem_empty_iff_false, iff_false, not_or]
      exact ⟨fun ⟨v, _⟩ ↦ hV_empty.false v, fun ⟨e, _⟩ ↦ hV_empty.false (edgeFst Γ e)⟩
    refine ⟨ψ, ⟨fun y ↦ ?_, fun e' ↦ ?_⟩,
      ψ.diam_le_of_forall_dist_le hYconn (mul_nonneg hC_pos.le (embeddingDiam_nonneg φ))
        fun y₁ hy₁ ↦ by simp [himg] at hy₁,
      by rw [Wiring.volume_def, himg, Set.ncard_empty, Nat.cast_zero]
         exact mul_nonneg hC_pos.le (embeddingVol_nonneg μ φ)⟩
    · rw [Set.eq_empty_of_forall_notMem (s := ψ.vertexMap ⁻¹' {y}) fun v _ ↦ hV_empty.false v,
        Set.encard_empty]; exact bot_le
    · rw [Set.eq_empty_of_forall_notMem (s := {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges})
        fun e _ ↦ hV_empty.false (edgeFst Γ e), Set.encard_empty]; exact bot_le
  · have hV_ne : Nonempty V := not_isEmpty_iff.mp hV_empty; have : Fintype V := Fintype.ofFinite V
    let vRaw : M → W := fun x ↦ (f x).toVert
    have hdist_Y : ∀ x₁ x₂ : M, (Y.dist (vRaw x₁) (vRaw x₂) : ℝ) ≤ L_qi * dist x₁ x₂ + C_qi :=
      fun x₁ x₂ ↦ by simpa only [dist_withGraphDist, realDist_def, vRaw] using hf_emb.dist_le x₁ x₂
    have hdist_M : ∀ x₁ x₂ : M, L_qi⁻¹ * dist x₁ x₂ - C_qi ≤ (Y.dist (vRaw x₁) (vRaw x₂) : ℝ) :=
      fun x₁ x₂ ↦ by simpa only [dist_withGraphDist, realDist_def, vRaw] using hf_emb.le_dist x₁ x₂
    choose n_e hn_e t_e ht0 ht1 _ ht_step ht_min using fun e : Γ.edgeSet ↦
      exists_minimal_step_partition (hφ.1.continuous.comp (TopRealization.continuous_edgeMap e)) hT
    have hwalks : ∀ e : Γ.edgeSet, ∃ p : Y.Walk (vRaw (φ (TopRealization.vertex (edgeFst Γ e))))
        (vRaw (φ (TopRealization.vertex (edgeSnd Γ e)))), p.length ≤ kStep * n_e e ∧
        ∀ w ∈ p.support, ∃ i : Fin (n_e e + 1),
          Y.dist w (vRaw (φ (TopRealization.edgeMap e (t_e e i)))) ≤ kStep := fun e ↦ by
      have hstep : ∀ i : Fin (n_e e),
          Y.dist (vRaw (φ (TopRealization.edgeMap e (t_e e i.castSucc))))
            (vRaw (φ (TopRealization.edgeMap e (t_e e i.succ)))) ≤ kStep := fun i ↦ Nat.le_floor <|
        (hdist_Y _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (ht_step e i) hL_pos.le) le_rfl)
      obtain ⟨p, hp_len, hp_supp⟩ := concat_shortest_walks (kMax := kStep) hYconn
        (fun i ↦ vRaw (φ (TopRealization.edgeMap e (t_e e i)))) hstep
      exact ⟨p.copy (by simp [ht0 e]) (by simp [ht1 e]), by simpa using hp_len,
        fun w hw ↦ by rw [Walk.support_copy] at hw; exact hp_supp w hw⟩
    choose p_e hp_len hp_supp using hwalks
    let ψ : Wiring Γ Y := ⟨fun v ↦ vRaw (φ (TopRealization.vertex v)), p_e⟩
    have hmul_qi : ∀ {x y : M} {D : ℝ}, L_qi⁻¹ * dist x y - C_qi ≤ D → 0 ≤ D + C_qi →
        dist x y ≤ L_qi * (D + C_qi) := fun {x y D} h1 _ ↦ by
      have h2 := mul_le_mul_of_nonneg_left (by linarith : L_qi⁻¹ * dist x y ≤ D + C_qi) hL_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at h2
    have hψ_coarse : ψ.IsCoarse k := by
      refine ⟨fun y ↦ ?_, fun e' ↦ ?_⟩
      · let S := Finset.univ.filter fun v : V ↦ ψ.vertexMap v = y
        rw [show ψ.vertexMap ⁻¹' {y} = (S : Set V) by ext v; simp [S],
          Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        by_cases hS : S.Nonempty
        · obtain ⟨v₀, hv₀⟩ := hS
          refine (card_le_of_ball_pack μ S (fun v ↦ φ (TopRealization.vertex v)) hc₀_pos
            hC_v_pos.le hc₀
            (fun u _ v _ huv ↦ Metric.ball_disjoint_ball (by linarith [h2r₀_le, hφ.2.1 u v huv]))
            ⟨φ (TopRealization.vertex v₀), fun v hv z hz ↦ ?_, hC_v _⟩).trans
            ((le_max_left _ _).trans (le_max_right _ _))
          have hY0 : Y.dist (ψ.vertexMap v) (ψ.vertexMap v₀) = 0 := by
            simp [(Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv₀).2.symm]
          have hdv : dist (φ (TopRealization.vertex v)) (φ (TopRealization.vertex v₀)) ≤
              L_qi * C_qi := by
            simpa using hmul_qi (D := 0)
              (by simpa [ψ, hY0] using hdist_M (φ (.vertex v)) (φ (.vertex v₀)))
              (by linarith [hf_emb.nonneg])
          exact Metric.mem_ball.mpr
            ((dist_triangle z _ _).trans_lt (by linarith [Metric.mem_ball.mp hz]))
        · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
      · let A := Finset.univ.filter fun e : Γ.edgeSet ↦ e' ∈ (ψ.edgeWalk e).edges
        rw [show {e : Γ.edgeSet | e' ∈ (ψ.edgeWalk e).edges} = (A : Set Γ.edgeSet)
          by ext e; simp [A], Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
        induction e' using Sym2.ind with | _ y₁ y₂ =>
        have hpt : ∀ e ∈ A, ∃ x : TopRealization Γ, x ∈ TopRealization.edgeImage e ∧
            Y.dist y₁ (vRaw (φ x)) ≤ kStep := fun e he ↦ by
          obtain ⟨i, hi⟩ := hp_supp e y₁
            ((ψ.edgeWalk e).fst_mem_support_of_mem_edges (Finset.mem_filter.mp he).2)
          exact ⟨TopRealization.edgeMap e (t_e e i), ⟨t_e e i, rfl⟩, hi⟩
        choose x_e hx_e_mem hx_e_dist using hpt
        let xPt : Γ.edgeSet → M := fun e ↦
          if he : e ∈ A then φ (x_e e he) else φ (TopRealization.vertex (Classical.arbitrary V))
        let FSet := A.powerset.filter fun F : Finset Γ.edgeSet ↦
          (F : Set Γ.edgeSet).Pairwise fun e₁ e₂ ↦ T ≤ dist (xPt e₁) (xPt e₂)
        obtain ⟨F, hF_mem, hF_max⟩ := FSet.exists_max_image Finset.card
          ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
        have hFA := Finset.mem_powerset.mp (Finset.mem_filter.mp hF_mem).1
        have hF_pair := (Finset.mem_filter.mp hF_mem).2
        have hF_card : F.card ≤ ⌊C_e / c₀⌋₊ := by
          by_cases hF_ne : F.Nonempty
          · obtain ⟨e₀, he₀⟩ := hF_ne
            refine card_le_of_ball_pack μ F xPt hc₀_pos hC_e_pos.le hc₀
              (fun e₁ he₁ e₂ he₂ hne ↦
                Metric.ball_disjoint_ball (by linarith [h2r₀_le, hF_pair he₁ he₂ hne]))
              ⟨xPt e₀, fun e he z hz ↦ ?_, hC_e _⟩
            have hA_e := hFA he; have hA_0 := hFA he₀
            have hy_tri : Y.dist (vRaw (xPt e)) (vRaw (xPt e₀)) ≤ 2 * kStep := by
              have ht := hYconn.dist_triangle (u := vRaw (xPt e)) (v := y₁) (w := vRaw (xPt e₀))
              have h1' : Y.dist (vRaw (xPt e)) y₁ ≤ kStep := by
                rw [SimpleGraph.dist_comm]; simpa [xPt, hA_e] using hx_e_dist e hA_e
              have h2' : Y.dist y₁ (vRaw (xPt e₀)) ≤ kStep := by
                simpa [xPt, hA_0] using hx_e_dist e₀ hA_0
              omega
            have hde : dist (xPt e) (xPt e₀) ≤ L_qi * (2 * kStep + C_qi) :=
              hmul_qi ((hdist_M _ _).trans (by exact_mod_cast hy_tri))
                (add_nonneg (by positivity) hf_emb.nonneg)
            exact Metric.mem_ball.mpr
              ((dist_triangle z _ _).trans_lt (by linarith [Metric.mem_ball.mp hz]))
          · simp [Finset.not_nonempty_iff_eq_empty.mp hF_ne]
        have hA_cov : A ⊆ F.biUnion fun e₀ ↦ Finset.univ.filter fun e : Γ.edgeSet ↦
            edgeFst Γ e₀ ∈ e.1 ∨ edgeSnd Γ e₀ ∈ e.1 := fun e he ↦ by
          have hex : ∃ e₀ ∈ F, dist (xPt e) (xPt e₀) < T := by
            by_contra hnone; push Not at hnone
            have he_not : e ∉ F := fun heF ↦ not_lt_of_ge (hnone e heF) (by simpa using hT)
            have hcard_le := hF_max (insert e F) <| Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨he, hFA⟩), by
                rw [Finset.coe_insert, Set.pairwise_insert]
                exact ⟨hF_pair, fun e₀ he₀ _ ↦
                  ⟨hnone e₀ he₀, by rw [_root_.dist_comm]; exact hnone e₀ he₀⟩⟩⟩
            rw [Finset.card_insert_of_notMem he_not] at hcard_le; omega
          obtain ⟨e₀, he₀F, hlt⟩ := hex; have hA0 := hFA he₀F
          obtain ⟨t, ht⟩ := hx_e_mem e he; obtain ⟨t₀, ht₀⟩ := hx_e_mem e₀ hA0
          have hlt' : dist (φ (.edgeMap e t)) (φ (.edgeMap e₀ t₀)) < T := by
            have hx1 : xPt e = φ (x_e e he) := by simp [xPt, he]
            have hx0 : xPt e₀ = φ (x_e e₀ hA0) := by simp [xPt, hA0]
            rwa [ht, ht₀, ← hx1, ← hx0]
          obtain ⟨v, hve, hve₀⟩ : ∃ v : V, v ∈ e.1 ∧ v ∈ e₀.1 := by
            by_contra hdisj; exact not_lt_of_ge (hφ.2.2.2 e e₀ t t₀ fun v hv ↦ hdisj ⟨v, hv⟩) hlt'
          rw [← mk_edgeFst_edgeSnd Γ e₀, Sym2.mem_iff] at hve₀
          exact Finset.mem_biUnion.mpr ⟨e₀, he₀F, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hve₀.elim (fun h ↦ Or.inl (h ▸ hve)) (fun h ↦ Or.inr (h ▸ hve))⟩⟩
        calc A.card ≤ (F.biUnion fun e₀ ↦ Finset.univ.filter fun e : Γ.edgeSet ↦
                edgeFst Γ e₀ ∈ e.1 ∨ edgeSnd Γ e₀ ∈ e.1).card := Finset.card_le_card hA_cov
          _ ≤ ∑ e₀ ∈ F, (Finset.univ.filter fun e : Γ.edgeSet ↦
                edgeFst Γ e₀ ∈ e.1 ∨ edgeSnd Γ e₀ ∈ e.1).card := Finset.card_biUnion_le
          _ ≤ ∑ _e₀ ∈ F, (2 * d) := Finset.sum_le_sum fun e₀ _ ↦ adj_edges_card_le Γ hΓ e₀
          _ ≤ ⌊C_e / c₀⌋₊ * (2 * d) := by simpa using Nat.mul_le_mul_right (2 * d) hF_card
          _ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨ψ, hψ_coarse, ?_, ?_⟩
    · by_cases hSub : Subsingleton V
      · have hE_empty : IsEmpty Γ.edgeSet :=
          ⟨fun e ↦ edgeFst_ne_edgeSnd Γ e (Subsingleton.elim _ _)⟩
        refine ψ.diam_le_of_forall_dist_le hYconn (mul_nonneg hC_pos.le (embeddingDiam_nonneg φ))
          fun y₁ hy₁ y₂ hy₂ ↦ ?_
        rcases Wiring.mem_imageVerts_iff.mp hy₁ with ⟨v₁, rfl⟩ | ⟨e₁, _⟩
        · rcases Wiring.mem_imageVerts_iff.mp hy₂ with ⟨v₂, rfl⟩ | ⟨e₂, _⟩
          · rw [Subsingleton.elim v₁ v₂, SimpleGraph.dist_self, Nat.cast_zero]
            exact mul_nonneg hC_pos.le (embeddingDiam_nonneg φ)
          · exact (hE_empty.false e₂).elim
        · exact (hE_empty.false e₁).elim
      · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hSub
        have hT_diam := embeddingDiam_ge_of_isThickEmbedding hφ
        have hbd := (isCompact_range hφ.1.continuous).isBounded
        have hnear : ∀ y ∈ ψ.imageVerts, ∃ x ∈ Set.range φ, Y.dist y (vRaw x) ≤ kStep :=
          fun y hy ↦ by
            rcases Wiring.mem_imageVerts_iff.mp hy with ⟨v, rfl⟩ | ⟨e, he⟩
            · exact ⟨φ (.vertex v), ⟨_, rfl⟩, by simp [ψ]⟩
            · obtain ⟨i, hi⟩ := hp_supp e y he; exact ⟨φ (.edgeMap e (t_e e i)), ⟨_, rfl⟩, hi⟩
        refine ψ.diam_le_of_forall_dist_le hYconn (mul_nonneg hC_pos.le (embeddingDiam_nonneg φ))
          fun y₁ hy₁ y₂ hy₂ ↦ ?_
        obtain ⟨x₁, hx₁, hd₁⟩ := hnear y₁ hy₁; obtain ⟨x₂, hx₂, hd₂⟩ := hnear y₂ hy₂
        have h12 : (Y.dist (vRaw x₁) (vRaw x₂) : ℝ) ≤ L_qi * embeddingDiam φ + C_qi :=
          (hdist_Y x₁ x₂).trans (add_le_add (mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem hbd hx₁ hx₂) hL_pos.le) le_rfl)
        have htri' : (Y.dist y₁ y₂ : ℝ) ≤ (Y.dist y₁ (vRaw x₁) : ℝ) +
            ((Y.dist (vRaw x₁) (vRaw x₂) : ℝ) + (Y.dist (vRaw x₂) y₂ : ℝ)) := by
          exact_mod_cast (hYconn.dist_triangle.trans (Nat.add_le_add_left hYconn.dist_triangle _))
        have hT_div : 2 * (kStep : ℝ) + C_qi ≤ ((2 * kStep + C_qi) / T) * embeddingDiam φ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hT]
          exact mul_le_mul_of_nonneg_left hT_diam (add_nonneg (by positivity) hf_emb.nonneg)
        have hC_mul : (L_qi + (2 * kStep + C_qi) / T) * embeddingDiam φ ≤ C * embeddingDiam φ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (embeddingDiam_nonneg φ)
        have hd₁' : (Y.dist y₁ (vRaw x₁) : ℝ) ≤ kStep := by exact_mod_cast hd₁
        have hd₂' : (Y.dist (vRaw x₂) y₂ : ℝ) ≤ kStep := by
          rw [SimpleGraph.dist_comm]; exact_mod_cast hd₂
        linarith
    · let Idx := V ⊕ (e : Γ.edgeSet) × Fin (n_e e - 1)
      let pt : Idx → M := fun
        | Sum.inl v => φ (TopRealization.vertex v)
        | Sum.inr ⟨e, j⟩ => φ (TopRealization.edgeMap e (t_e e ⟨j.1 + 1, by omega⟩))
      let embE : (e : Γ.edgeSet) → Fin (n_e e - 1) ↪ (e : Γ.edgeSet) × Fin (n_e e - 1) :=
        fun e ↦ ⟨fun j ↦ ⟨e, j⟩, fun a b hab ↦ by simpa using hab⟩
      have hmult : ∀ x : M, {i : Idx | x ∈ Metric.ball (pt i) r₀}.ncard ≤ 4 * d + 1 := fun x ↦ by
        rw [show {i : Idx | x ∈ Metric.ball (pt i) r₀} =
          ((Finset.univ.filter fun i : Idx ↦ x ∈ Metric.ball (pt i) r₀ : Finset Idx) : Set Idx)
          by ext i; simp, Set.ncard_coe_finset]
        let FV := Finset.univ.filter fun v : V ↦ x ∈ Metric.ball (pt (Sum.inl v)) r₀
        let FE := Finset.univ.filter fun p : (e : Γ.edgeSet) × Fin (n_e e - 1) ↦
          x ∈ Metric.ball (pt (Sum.inr p)) r₀
        have hFV : FV.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
          by_contra huv
          have h1 := Metric.mem_ball.mp (Finset.mem_filter.mp hu).2
          have h2 := Metric.mem_ball.mp (Finset.mem_filter.mp hv).2
          have htri := dist_triangle (pt (Sum.inl u)) x (pt (Sum.inl v))
          rw [_root_.dist_comm (pt (Sum.inl u)) x] at htri; linarith [hφ.2.1 u v huv]
        have hFE : FE.card ≤ 4 * d := by
          by_cases hFE_ne : FE.Nonempty
          · obtain ⟨⟨e₀, j₀⟩, h₀⟩ := hFE_ne
            let E_near := Finset.univ.filter fun e : Γ.edgeSet ↦
              edgeFst Γ e₀ ∈ e.1 ∨ edgeSnd Γ e₀ ∈ e.1
            have hFE_sub : FE ⊆ E_near.biUnion fun e ↦
                (Finset.univ.filter fun j : Fin (n_e e - 1) ↦
                  x ∈ Metric.ball (pt (Sum.inr ⟨e, j⟩)) r₀).map (embE e) := by
              rintro ⟨e, j⟩ hj
              have hlt : dist (pt (Sum.inr ⟨e, j⟩)) (pt (Sum.inr ⟨e₀, j₀⟩)) < T := by
                have h1 := Metric.mem_ball.mp (Finset.mem_filter.mp hj).2
                have h2 := Metric.mem_ball.mp (Finset.mem_filter.mp h₀).2
                have htri := dist_triangle (pt (Sum.inr ⟨e, j⟩)) x (pt (Sum.inr ⟨e₀, j₀⟩))
                rw [_root_.dist_comm (pt (Sum.inr ⟨e, j⟩)) x] at htri; linarith
              obtain ⟨v, hve, hve₀⟩ : ∃ v : V, v ∈ e.1 ∧ v ∈ e₀.1 := by
                by_contra hdisj; exact not_lt_of_ge (hφ.2.2.2 e e₀ _ _ fun v hv ↦ hdisj ⟨v, hv⟩) hlt
              rw [← mk_edgeFst_edgeSnd Γ e₀, Sym2.mem_iff] at hve₀
              exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hve₀.elim (fun h ↦ Or.inl (h ▸ hve)) (fun h ↦ Or.inr (h ▸ hve))⟩,
                Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩⟩
            have hJ_card : ∀ e ∈ E_near, ((Finset.univ.filter fun j : Fin (n_e e - 1) ↦
                  x ∈ Metric.ball (pt (Sum.inr ⟨e, j⟩)) r₀).map (embE e)).card ≤ 2 := fun e _ ↦ by
              rw [Finset.card_map]
              let J_e := Finset.univ.filter fun j : Fin (n_e e - 1) ↦
                x ∈ Metric.ball (pt (Sum.inr ⟨e, j⟩)) r₀
              let J_ev := J_e.filter fun j ↦ Even j.1; let J_od := J_e.filter fun j ↦ Odd j.1
              have hJ_sub : J_e ⊆ J_ev ∪ J_od := fun j hj ↦ by
                rw [Finset.mem_union]; rcases Nat.even_or_odd j.1 with h | h
                · exact Or.inl (Finset.mem_filter.mpr ⟨hj, h⟩)
                · exact Or.inr (Finset.mem_filter.mpr ⟨hj, h⟩)
              have hfar : ∀ a b : Fin (n_e e - 1), a.1 + 2 ≤ b.1 →
                  T < dist (pt (Sum.inr ⟨e, a⟩)) (pt (Sum.inr ⟨e, b⟩)) := fun a b hab ↦
                ht_min e ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ (by dsimp; omega)
              have hJ_ev := parity_ball_filter_card_le_one (fun j ↦ pt (Sum.inr ⟨e, j⟩)) h2r₀_le
                J_ev (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
                (fun a ha b hb hlt ↦ by
                  rcases (Finset.mem_filter.mp ha).2 with ⟨_, h1⟩
                  rcases (Finset.mem_filter.mp hb).2 with ⟨_, h2⟩; omega) hfar
              have hJ_od := parity_ball_filter_card_le_one (fun j ↦ pt (Sum.inr ⟨e, j⟩)) h2r₀_le
                J_od (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
                (fun a ha b hb hlt ↦ by
                  rcases (Finset.mem_filter.mp ha).2 with ⟨_, h1⟩
                  rcases (Finset.mem_filter.mp hb).2 with ⟨_, h2⟩; omega) hfar
              exact ((Finset.card_le_card hJ_sub).trans (Finset.card_union_le _ _)).trans (by omega)
            exact ((Finset.card_le_card hFE_sub).trans Finset.card_biUnion_le).trans
              ((Finset.sum_le_sum hJ_card).trans (by
                have h_enear := adj_edges_card_le Γ hΓ e₀
                dsimp only [E_near]; simp only [Finset.sum_const, smul_eq_mul]; omega))
          · simp [Finset.not_nonempty_iff_eq_empty.mp hFE_ne]
        have hF_split : (Finset.univ.filter fun i : Idx ↦ x ∈ Metric.ball (pt i) r₀) ⊆
            FV.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ FE.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          rintro (v | p) h
          · exact Finset.mem_union_left _ (Finset.mem_map.mpr
              ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_map.mpr
              ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
        exact ((Finset.card_le_card hF_split).trans (Finset.card_union_le _ _)).trans
          (by rw [Finset.card_map, Finset.card_map]; omega)
      have hvol_sum := sum_measure_ball_le_mul_thickening μ Finset.univ pt hr₀_le1
        (S := Set.range φ) (fun i _ ↦ by
          rcases i with v | ⟨e, j⟩
          · exact ⟨TopRealization.vertex v, rfl⟩
          · exact ⟨TopRealization.edgeMap e (t_e e ⟨j.1 + 1, by omega⟩), rfl⟩)
        (4 * d + 1) (fun x ↦ by simpa using hmult x)
      have hlow_en : ((Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal c₀ ≤ ((4 * d + 1 : ℕ) : ℝ≥0∞) * embeddingEVol μ φ := by
        have hc : Fintype.card Idx = Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) := by
          simp [Idx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
        calc ((Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal c₀
            = ∑ _i : Idx, ENNReal.ofReal c₀ := by simp [hc]
          _ ≤ ∑ i : Idx, μ (Metric.ball (pt i) r₀) := Finset.sum_le_sum fun i _ ↦ hc₀ _
          _ ≤ ((4 * d + 1 : ℕ) : ℝ≥0∞) * embeddingEVol μ φ := hvol_sum
      have hevol_ne_top : embeddingEVol μ φ ≠ ⊤ := by
        obtain ⟨R, hR⟩ := (isCompact_range hφ.1.continuous).isBounded.subset_ball
          (φ (TopRealization.vertex (Classical.arbitrary V)))
        obtain ⟨C_R, _, hCR⟩ := hμ.exists_pos_upper_ball_bound (by positivity : 0 < max R 0 + 1)
        have hsub : Metric.thickening 1 (Set.range φ) ⊆
            Metric.ball (φ (TopRealization.vertex (Classical.arbitrary V))) (max R 0 + 1) := by
          intro z hz; obtain ⟨a, ha, hza⟩ := Metric.mem_thickening_iff.mp hz
          have ha' := Metric.mem_ball.mp (hR ha)
          exact Metric.mem_ball.mpr ((dist_triangle z a _).trans_lt (by linarith [le_max_left R 0]))
        exact ((measure_mono hsub).trans (hCR _)).trans_lt ENNReal.ofReal_lt_top |>.ne
      have hlow_real : ((Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) : ℕ) : ℝ) * c₀ ≤
          ((4 * d + 1 : ℕ) : ℝ) * embeddingVol μ φ := by
        have hm := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hevol_ne_top) hlow_en
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc₀_pos.le,
          ENNReal.toReal_mul, ENNReal.toReal_natCast] at hm
      have hhand : Fintype.card Γ.edgeSet ≤ d * Fintype.card V := by
        have h := hΓ.two_mul_card_edgeFinset_le
        have hc : Fintype.card Γ.edgeSet = Γ.edgeFinset.card := (Fintype.card_congr
          ⟨fun e : Γ.edgeSet ↦ (⟨e.1, Γ.mem_edgeFinset.mpr e.2⟩ : Γ.edgeFinset),
            fun e ↦ ⟨e.1, Γ.mem_edgeFinset.mp e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
          (Fintype.card_coe Γ.edgeFinset)
        omega
      have hne_sum : Fintype.card V + ∑ e : Γ.edgeSet, n_e e ≤
          (1 + d) * (Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1)) := by
        have hsplit : ∑ e : Γ.edgeSet, n_e e =
            Fintype.card Γ.edgeSet + ∑ e : Γ.edgeSet, (n_e e - 1) := by
          calc ∑ e : Γ.edgeSet, n_e e = ∑ e : Γ.edgeSet, (1 + (n_e e - 1)) :=
                Finset.sum_congr rfl fun e _ ↦ by have := hn_e e; omega
            _ = Fintype.card Γ.edgeSet + ∑ e : Γ.edgeSet, (n_e e - 1) := by
                simp [Finset.sum_add_distrib]
        rw [hsplit]; let S := ∑ e : Γ.edgeSet, (n_e e - 1)
        calc Fintype.card V + (Fintype.card Γ.edgeSet + S)
            ≤ Fintype.card V + (d * Fintype.card V + (1 + d) * S) :=
                Nat.add_le_add_left (Nat.add_le_add hhand (Nat.le_mul_of_pos_left _ (by omega))) _
          _ = (1 + d) * (Fintype.card V + S) := by ring
      have hvol_psi : ψ.volume ≤ (kStep + 1) * (Fintype.card V + ∑ e : Γ.edgeSet, n_e e) := by
        let VSet := Finset.univ.image ψ.vertexMap
        let ESet := Finset.univ.biUnion fun e : Γ.edgeSet ↦ (ψ.edgeWalk e).support.toFinset
        have himg_sub : ψ.imageVerts ⊆ ((VSet ∪ ESet : Finset W) : Set W) := fun w hw ↦ by
          rcases Wiring.mem_imageVerts_iff.mp hw with ⟨v, rfl⟩ | ⟨e, he⟩
          · exact Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, List.mem_toFinset.mpr he⟩))
        have hE_card : ESet.card ≤ ∑ e : Γ.edgeSet, (kStep + 1) * n_e e :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ ↦ by
            have h1 : (ψ.edgeWalk e).support.toFinset.card ≤ (ψ.edgeWalk e).length + 1 :=
              (List.toFinset_card_le _).trans_eq (Walk.length_support _)
            have hlen := hp_len e; have hne := hn_e e; nlinarith)
        rw [Wiring.volume_def]
        calc ψ.imageVerts.ncard ≤ (VSet ∪ ESet).card :=
              (Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)).trans_eq
                (Set.ncard_coe_finset _)
          _ ≤ VSet.card + ESet.card := Finset.card_union_le _ _
          _ ≤ Fintype.card V + ∑ e : Γ.edgeSet, (kStep + 1) * n_e e :=
              Nat.add_le_add (Finset.card_image_le.trans (by simp)) hE_card
          _ ≤ (kStep + 1) * (Fintype.card V + ∑ e : Γ.edgeSet, n_e e) := by
              rw [← Finset.mul_sum, Nat.mul_add]
              exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
      have hvol_real : (ψ.volume : ℝ) ≤ C_vol * embeddingVol μ φ := by
        have h1 : (ψ.volume : ℝ) ≤ ((kStep : ℝ) + 1) * ((1 : ℝ) + d) *
            ((Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) : ℕ) : ℝ) := by
          exact_mod_cast (hvol_psi.trans (Nat.mul_le_mul_left (kStep + 1) hne_sum)).trans_eq
            (by ring)
        have h2 : ((Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) : ℕ) : ℝ) ≤
            (4 * d + 1) / c₀ * embeddingVol μ φ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
          exact_mod_cast (by simpa using hlow_real :
            ((Fintype.card V + ∑ e : Γ.edgeSet, (n_e e - 1) : ℕ) : ℝ) * c₀ ≤
              (4 * d + 1) * embeddingVol μ φ)
        calc (ψ.volume : ℝ) ≤ ((kStep : ℝ) + 1) * ((1 : ℝ) + d) *
                ((4 * d + 1) / c₀ * embeddingVol μ φ) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = C_vol * embeddingVol μ φ := by simp only [C_vol]; ring
      exact hvol_real.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (embeddingVol_nonneg μ φ))

end FineToCoarse

/-! ### 3. \v{S}varc--Milnor Orbital Graph (`lem:cw-milnor-svarc`) -/

namespace TauCeti.Manifold

open PaperLib.Manifold
  (IsRiemannianGaloisCovering
    exists_eq_and_dist_eq_of_isCoveringMap_of_isLocalRiemannianIsometry)

section OrbitGraph

/-- The **$L$-orbital graph** $\mathcal{G}_{x_0}^L$ on the fiber `proj ⁻¹' {proj x₀}`: two
distinct fiber points are adjacent iff their distance in `M` is at most `L`. -/
def deckOrbitGraph {M N : Type*} [PseudoMetricSpace M] (proj : M → N) (x₀ : M) (L : ℝ) :
    SimpleGraph {y : M // proj y = proj x₀} where
  Adj y₁ y₂ := y₁ ≠ y₂ ∧ dist y₁.1 y₂.1 ≤ L
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem deckOrbitGraph_adj {M N : Type*} [PseudoMetricSpace M] (proj : M → N)
    (x₀ : M) (L : ℝ) (y₁ y₂ : {y : M // proj y = proj x₀}) :
    (deckOrbitGraph proj x₀ L).Adj y₁ y₂ ↔ y₁ ≠ y₂ ∧ dist y₁.1 y₂.1 ≤ L := Iff.rfl

/-- Every closed ball in a complete Riemannian manifold meets each covering fiber over a `T1Space`
in a finite set. -/
lemma finite_closedBall_inter_fiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    [IsRiemannianManifold I M] [CompleteSpace M] {N : Type*} [TopologicalSpace N] [T1Space N]
    {proj : M → N} (hcov : IsCoveringMap proj) (x₀ : M) (L : ℝ) :
    (closedBall x₀ L ∩ proj ⁻¹' {proj x₀}).Finite := by
  have hProper : ProperSpace M := properSpace_of_completeSpace I
  choose ψ hψ_src hψ_eq using fun z : M ↦ hcov.isLocalHomeomorph z
  obtain ⟨F₀, hF₀_sub, hF₀_cov⟩ := ((isCompact_closedBall x₀ L).inter_right
    (isClosed_singleton.preimage hcov.continuous)).elim_nhds_subcover (fun z ↦ (ψ z).source)
    (fun z _ ↦ (ψ z).open_source.mem_nhds (hψ_src z))
  exact F₀.finite_toSet.subset fun w hw ↦ by
    rcases mem_iUnion₂.mp (hF₀_cov hw) with ⟨z, hzF, hw_src⟩
    exact (ψ z).injOn hw_src (hψ_src z) (by
      rw [← hψ_eq z, mem_singleton_iff.mp hw.2, mem_singleton_iff.mp (hF₀_sub z hzF).2]) ▸ hzF

section CompactCovering
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]
  [IsRiemannianManifold J N] [CompactSpace N]

section Volume
variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]

/-- Under a Riemannian Galois covering `proj : M → N` from a complete manifold onto a compact
manifold `N`, the Riemannian volume on `M` has controlled measure growth. -/
theorem hasControlledGrowth_riemannianVolume {proj : M → N}
    (hproj : IsRiemannianGaloisCovering I J proj) :
    HasControlledGrowth (riemannianVolume I M) := by
  classical
  let _ : IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace J x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  let _ : ProperSpace M := properSpace_of_completeSpace I
  intro r hr
  by_cases hM : IsEmpty M
  · exact ⟨⟨1, zero_lt_one, fun x ↦ (hM.false x).elim⟩,
      ⟨1, ENNReal.one_lt_top, fun x ↦ (hM.false x).elim⟩⟩
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hM
    let D : ℝ := Metric.diam (Set.univ : Set N) + 1; have hD_pos : 0 < D := by positivity
    have hlift : ∀ y : M, ∃ z ∈ closedBall x₀ D,
        riemannianVolume I M (ball y r) = riemannianVolume I M (ball z r) := fun y ↦ by
      obtain ⟨z, hzp, hzd⟩ := exists_eq_and_dist_eq_of_isCoveringMap_of_isLocalRiemannianIsometry
        hproj.isLocalRiemannianIsometry hproj.isCoveringMap rfl (proj y)
      obtain ⟨Φ, -, hΦz⟩ := hproj.exists_deck_isometry hzp
      have hpre : (Φ : M → M) ⁻¹' ball y r = ball z r := by
        ext w; simp only [mem_preimage, mem_ball, ← hΦz, (IsometryClass.isometry Φ).dist_eq]
      refine ⟨z, mem_closedBall.mpr (by
        rw [dist_comm, hzd]
        linarith [Metric.dist_le_diam_of_mem isCompact_univ.isBounded
          (mem_univ (proj x₀)) (mem_univ (proj y))]), ?_⟩
      rw [← hpre, Φ.measurePreserving_riemannianVolume.measure_preimage
        isOpen_ball.measurableSet.nullMeasurableSet]
    obtain ⟨F₀, hF₀⟩ := (isCompact_closedBall x₀ D).elim_finite_subcover
      (fun c : M ↦ ball c (r / 2)) (fun _ ↦ isOpen_ball) fun z _ ↦
        mem_iUnion.mpr ⟨z, mem_ball_self (half_pos hr)⟩
    have hF₀_ne : F₀.Nonempty := by
      rcases mem_iUnion₂.mp (hF₀ (mem_closedBall_self hD_pos.le)) with ⟨c, hc, _⟩; exact ⟨c, hc⟩
    let c₀ : ℝ≥0∞ := F₀.inf' hF₀_ne fun c ↦ riemannianVolume I M (ball c (r / 2))
    have hc₀_pos : 0 < c₀ := by
      obtain ⟨c, -, hc⟩ :=
        F₀.exists_mem_eq_inf' hF₀_ne fun c ↦ riemannianVolume I M (ball c (r / 2))
      dsimp only [c₀]; rw [hc]; exact isOpen_ball.measure_pos _ ⟨c, mem_ball_self (half_pos hr)⟩
    refine ⟨⟨c₀, hc₀_pos, fun y ↦ ?_⟩,
      ⟨riemannianVolume I M (ball x₀ (D + r + 1)), measure_ball_lt_top, fun y ↦ ?_⟩⟩
    · obtain ⟨z, hzD, hvol⟩ := hlift y
      rcases mem_iUnion₂.mp (hF₀ hzD) with ⟨c, hcF, hzc⟩
      exact (Finset.inf'_le _ hcF).trans ((measure_mono fun w hw ↦ mem_ball.mpr
        ((dist_triangle w c z).trans_lt (by
          rw [dist_comm c z]; linarith [mem_ball.mp hw, mem_ball.mp hzc]))).trans_eq hvol.symm)
    · obtain ⟨z, hzD, hvol⟩ := hlift y
      exact hvol ▸ measure_mono fun w hw ↦ mem_ball.mpr
        ((dist_triangle w z x₀).trans_lt (by linarith [mem_ball.mp hw, mem_closedBall.mp hzD]))

end Volume

/-- **\v{S}varc--Milnor orbital graph lemma (`lem:cw-milnor-svarc`)**: for a Riemannian Galois
covering `proj : M → N` from a complete manifold onto a compact manifold `N` and `x₀ : M`, there
exists `L₀ > 0` such that for all `L ≥ L₀`, `deckOrbitGraph proj x₀ L` is connected, has finite
maximum degree `≤ Δ`, and is quasi-isometric to `M`. -/
theorem exists_deckOrbitGraph_quasiIsometric {proj : M → N}
    (hproj : IsRiemannianGaloisCovering I J proj) (x₀ : M) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {L : ℝ}, L₀ ≤ L →
      let G := deckOrbitGraph proj x₀ L
      G.Connected ∧ (∃ Δ : ℕ, G.HasMaxDegreeLE Δ) ∧
        ∃ (_ : Fact G.Connected), Metric.IsQuasiIsometric G.WithGraphDist M := by
  classical
  let _ : IsContinuousRiemannianBundle F (fun x : N ↦ TangentSpace J x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  let _ : ProperSpace M := properSpace_of_completeSpace I
  let D : ℝ := Metric.diam (Set.univ : Set N)
  refine ⟨2 * D + 1, by positivity, fun {L} hL ↦ ?_⟩; intro G
  let δ : ℝ := L - 2 * D; have hδ : 1 ≤ δ := by dsimp [δ]; linarith
  have hδpos : 0 < δ := lt_of_lt_of_le zero_lt_one hδ
  have hnear : ∀ z : M, ∃ w : {y : M // proj y = proj x₀}, dist z w.1 ≤ D := fun z ↦ by
    obtain ⟨w, hwp, hwd⟩ := exists_eq_and_dist_eq_of_isCoveringMap_of_isLocalRiemannianIsometry
      hproj.isLocalRiemannianIsometry hproj.isCoveringMap rfl (proj x₀) (q := z)
    exact ⟨⟨w, hwp⟩, hwd ▸
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)⟩
  have hwalk : ∀ y₁ y₂ : {y : M // proj y = proj x₀},
      ∃ p : G.Walk y₁ y₂, (p.length : ℝ) ≤ dist y₁.1 y₂.1 / δ + 1 := fun y₁ y₂ ↦ by
    obtain ⟨v, hv_exp, hv_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist
      (expDomain_eq_univ_of_completeSpace (I := I) y₁.1) y₂.1
    have hv_min : ‖v‖ ≤ dist y₁.1 (riemannianExp I M y₁.1 v) := by rw [hv_exp, hv_norm]
    let m : ℕ := ⌊dist y₁.1 y₂.1 / δ⌋₊ + 1
    have hm_ne : m ≠ 0 := Nat.succ_ne_zero _; have hm_pos : (0 : ℝ) < m := by positivity
    let w : ℕ → {y : M // proj y = proj x₀} := fun k ↦
      if k = 0 then y₁ else if m ≤ k then y₂
      else (hnear (riemannianExp I M y₁.1 (((k : ℝ) / m) • v))).choose
    have hw_dist : ∀ k ≤ m, dist (riemannianExp I M y₁.1 (((k : ℝ) / m) • v)) (w k).1 ≤ D :=
        fun k hk ↦ by
      dsimp only [w]
      split_ifs with hk0 hkm
      · rw [hk0, CharP.cast_eq_zero, zero_div, zero_smul, riemannianExp_zero, dist_self]
        exact Metric.diam_nonneg (s := (Set.univ : Set N))
      · rw [le_antisymm hk hkm, div_self hm_pos.ne', one_smul, hv_exp, dist_self]
        exact Metric.diam_nonneg (s := (Set.univ : Set N))
      · exact (hnear _).choose_spec
    have hadj : ∀ k < m, w k = w (k + 1) ∨ G.Adj (w k) (w (k + 1)) := fun k hk ↦ by
      by_cases heq : w k = w (k + 1); · exact Or.inl heq
      refine Or.inr ⟨heq, ?_⟩
      have h1 := hw_dist k hk.le; have h2 := hw_dist (k + 1) hk
      have hstep : dist (riemannianExp I M y₁.1 (((k : ℝ) / m) • v))
          (riemannianExp I M y₁.1 ((((k + 1 : ℕ) : ℝ) / m) • v)) ≤ δ := by
        rw [dist_riemannianExp_smul_riemannianExp_smul hv_min
          ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hk.le)⟩
          ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hk)⟩, hv_norm]
        have hsub : |((k : ℝ) / m) - (((k + 1 : ℕ) : ℝ) / m)| = 1 / m := by
          push_cast; rw [show (k : ℝ) / m - (k + 1) / m = -(1 / (m : ℝ)) by ring,
            abs_neg, abs_of_pos (one_div_pos.mpr hm_pos)]
        rw [hsub, one_div_mul_eq_div, div_le_iff₀ hm_pos, mul_comm]
        exact (div_le_iff₀ hδpos).mp (by exact_mod_cast (Nat.lt_floor_add_one _).le :
          dist y₁.1 y₂.1 / δ ≤ m)
      have ht1 := dist_triangle (w k).1 (riemannianExp I M y₁.1 (((k : ℝ) / m) • v)) (w (k + 1)).1
      have ht2 := dist_triangle (riemannianExp I M y₁.1 (((k : ℝ) / m) • v))
        (riemannianExp I M y₁.1 ((((k + 1 : ℕ) : ℝ) / m) • v)) (w (k + 1)).1
      rw [dist_comm] at h1; linarith
    have hbuild : ∀ k ≤ m, ∃ p : G.Walk (w 0) (w k), p.length ≤ k := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ ⟨.nil, le_rfl⟩
      | succ k ih =>
        intro hk; obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hk)
        rcases hadj k hk with heq | hadj_k
        · exact ⟨p.copy rfl heq, by simpa using hp.trans (Nat.le_succ _)⟩
        · exact ⟨p.concat hadj_k, by simpa using Nat.succ_le_succ hp⟩
    obtain ⟨p, hp⟩ := hbuild m le_rfl
    refine ⟨p.copy (by simp [w]) (by simp [w, hm_ne]), ?_⟩
    have hm_le : (m : ℝ) ≤ dist y₁.1 y₂.1 / δ + 1 := by
      have : (⌊dist y₁.1 y₂.1 / δ⌋₊ : ℝ) ≤ dist y₁.1 y₂.1 / δ := Nat.floor_le (by positivity)
      dsimp only [m]; push_cast; linarith
    exact (Nat.cast_le.mpr (by simpa using hp)).trans hm_le
  let _ : Nonempty {y : M // proj y = proj x₀} := ⟨⟨x₀, rfl⟩⟩
  have hGconn : G.Connected := ⟨fun y₁ y₂ ↦ ⟨(hwalk y₁ y₂).choose⟩⟩
  let _ : Fact G.Connected := ⟨hGconn⟩
  refine ⟨hGconn, ?_, ⟨hGconn⟩, ?_⟩
  · have hK_fin := finite_closedBall_inter_fiber (I := I) hproj.isCoveringMap x₀ L
    let K₀ := closedBall x₀ L ∩ proj ⁻¹' {proj x₀}
    refine ⟨K₀.ncard, fun y₁ ↦ ?_⟩
    obtain ⟨Φ, hΦ_comp, hΦ_x₀⟩ := hproj.exists_deck_isometry y₁.2.symm
    let f : {y : M // proj y = proj x₀} → M := fun y₂ ↦ Φ.symm y₂.1
    have hmaps : MapsTo f (G.neighborSet y₁) K₀ := fun y₂ hy₂ ↦ by
      have hproj_symm : proj (f y₂) = proj x₀ := by
        have h1 := congrFun hΦ_comp (f y₂)
        simp only [Function.comp_apply, f, Φ.apply_symm_apply] at h1; exact h1.symm.trans y₂.2
      have hd : dist x₀ (f y₂) ≤ L := by
        rw [← (IsometryClass.isometry Φ).dist_eq, hΦ_x₀]; dsimp only [f]
        rw [Φ.apply_symm_apply]; exact (hy₂ : G.Adj y₁ y₂).2
      exact ⟨mem_closedBall.mpr (by rwa [dist_comm]), hproj_symm⟩
    have hinj : Function.Injective (hmaps.restrict f _ _) := fun a b h ↦
      Subtype.ext (Subtype.ext (Φ.symm.injective (congrArg Subtype.val h)))
    exact (((ENat.card_coe_set_eq (G.neighborSet y₁)).symm.trans_le
      (ENat.card_le_card_of_injective hinj)).trans_eq
      ((ENat.card_coe_set_eq K₀).trans hK_fin.cast_ncard_eq.symm))
  · let L_qi : ℝ := max (max L δ⁻¹) 1
    let C_qi : ℝ := max 1 D
    have hL_qi : 1 ≤ L_qi := le_max_right _ _
    have hC_qi : 0 ≤ C_qi := zero_le_one.trans (le_max_left _ _)
    refine ⟨L_qi, C_qi, fun v ↦ v.toVert.1, ⟨hL_qi, hC_qi, fun v₁ v₂ ↦ ?_⟩, fun z ↦ ?_⟩
    · rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
      obtain ⟨q, hq_len⟩ := hGconn.exists_walk_length_eq_dist v₁.toVert v₂.toVert
      have hwalk_dist : ∀ {a b : {y : M // proj y = proj x₀}} (r : G.Walk a b),
          dist a.1 b.1 ≤ L * r.length := fun r ↦ by
        induction r with
        | nil => simp
        | @cons a c b hac r' ih =>
          calc dist a.1 b.1 ≤ dist a.1 c.1 + dist c.1 b.1 := dist_triangle _ _ _
            _ ≤ L + L * r'.length := add_le_add hac.2 ih
            _ = L * (SimpleGraph.Walk.cons hac r').length := by
                rw [SimpleGraph.Walk.length_cons]; push_cast; ring
      have hM_le : dist v₁.toVert.1 v₂.toVert.1 ≤ L * G.dist v₁.toVert v₂.toVert :=
        (hwalk_dist q).trans_eq (by rw [hq_len])
      have hL_le : L ≤ L_qi := (le_max_left L δ⁻¹).trans (le_max_left _ 1)
      have hup : dist v₁.toVert.1 v₂.toVert.1 ≤ L_qi * G.dist v₁.toVert v₂.toVert + C_qi := by
        nlinarith [mul_le_mul_of_nonneg_right hL_le (Nat.cast_nonneg (G.dist v₁.toVert v₂.toVert))]
      obtain ⟨p, hp_len⟩ := hwalk v₁.toVert v₂.toVert
      have hG_le : (G.dist v₁.toVert v₂.toVert : ℝ) ≤ dist v₁.toVert.1 v₂.toVert.1 / δ + 1 :=
        (Nat.cast_le.mpr (SimpleGraph.dist_le p)).trans hp_len
      have hlow : L_qi⁻¹ * G.dist v₁.toVert v₂.toVert - C_qi ≤ dist v₁.toVert.1 v₂.toVert.1 := by
        have hmul1 : L_qi⁻¹ * G.dist v₁.toVert v₂.toVert ≤
            L_qi⁻¹ * (δ⁻¹ * dist v₁.toVert.1 v₂.toVert.1 + 1) :=
          mul_le_mul_of_nonneg_left (by simpa [div_eq_inv_mul] using hG_le)
            (inv_nonneg.mpr (zero_le_one.trans hL_qi))
        have hδ_mul : L_qi⁻¹ * δ⁻¹ ≤ 1 :=
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _))
            (inv_nonneg.mpr (zero_le_one.trans hL_qi))).trans_eq
            (inv_mul_cancel₀ (zero_lt_one.trans_le hL_qi).ne')
        have hmul2 : L_qi⁻¹ * (δ⁻¹ * dist v₁.toVert.1 v₂.toVert.1) ≤
            dist v₁.toVert.1 v₂.toVert.1 := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hδ_mul dist_nonneg
        have hL_inv1 : L_qi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_qi
        linarith [le_max_left (1 : ℝ) D]
      exact ⟨hlow, hup⟩
    · obtain ⟨w, hw⟩ := hnear z
      exact ⟨SimpleGraph.WithGraphDist.ofVert w,
        (by rwa [dist_comm] : dist w.1 z ≤ D).trans (le_max_right (1 : ℝ) D)⟩

end CompactCovering

end OrbitGraph

end TauCeti.Manifold

end
