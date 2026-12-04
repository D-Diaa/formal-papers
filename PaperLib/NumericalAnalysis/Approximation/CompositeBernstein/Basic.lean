module

public import PaperLib.Analysis.Polynomial.Bernstein

/-!
# Composite Bernstein Polynomials

Piecewise Bernstein polynomial curves over strictly increasing knot grids `t : Fin (K + 1) → ℝ`
(`0 < K`) with segment control points `c : Fin K → Fin (N + 1) → E` in a real vector space `E`,
together with deterministic subinterval index selection, knot continuity (`IsKnotContinuous`),
endpoint and knot interpolation, continuity on `[t 0, t (Fin.last K)]`, convex-hull containment,
convex functional bounds, uniform control-point stability, flattening equivalence
`controlPointsEquivFlat`, and concrete `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main definitions

- `PaperLib.Polynomial.compositeBernsteinPiece`: single-segment degree-`N` Bernstein curve
  evaluation on `[t k.castSucc, t k.succ]`.
- `PaperLib.Polynomial.compositeBernsteinIndex`: deterministic subinterval index selector for a
  `K`-segment knot partition.
- `PaperLib.Polynomial.compositeBernstein`: composite Bernstein polynomial curve evaluation.
- `PaperLib.Polynomial.IsKnotContinuous`: knot continuity condition `c_k(N) = c_{k+1}(0)` across
  interior breakpoints.
- `PaperLib.Polynomial.flatControlPoints`, `PaperLib.Polynomial.unflattenControlPoints`,
  `PaperLib.Polynomial.controlPointsEquivFlat`: segment-major flattening and unflattening
  equivalence between `Fin K → Fin (N + 1) → E` and `Fin (K * (N + 1)) → E`.

## Main results

- `PaperLib.Polynomial.compositeBernsteinPiece_def`,
  `PaperLib.Polynomial.compositeBernsteinPiece_apply`,
  `PaperLib.Polynomial.compositeBernsteinPiece_const`,
  `PaperLib.Polynomial.compositeBernsteinPiece_left`,
  `PaperLib.Polynomial.compositeBernsteinPiece_right`,
  `PaperLib.Polynomial.continuous_compositeBernsteinPiece`,
  `PaperLib.Polynomial.compositeBernsteinPiece_mem_convexHull`,
  `PaperLib.Polynomial.convexOn_le_compositeBernsteinPiece`,
  `PaperLib.Polynomial.norm_compositeBernsteinPiece_sub_le`,
  `PaperLib.Polynomial.norm_compositeBernsteinPiece_sub_le_of_le`: single-segment degree-`N`
  Bernstein curve evaluation and geometric/analytic estimates on `[t k.castSucc, t k.succ]`.
- `PaperLib.Polynomial.compositeBernsteinIndex_def`,
  `PaperLib.Polynomial.compositeBernsteinIndex_of_lt_succ_zero`,
  `PaperLib.Polynomial.compositeBernsteinIndex_eq_of_mem_Ico`,
  `PaperLib.Polynomial.compositeBernsteinIndex_eq_iff_of_mem_Ico`,
  `PaperLib.Polynomial.mem_Ico_compositeBernsteinIndex`,
  `PaperLib.Polynomial.mem_Icc_compositeBernsteinIndex`,
  `PaperLib.Polynomial.compositeBernsteinIndex_of_last_le`,
  `PaperLib.Polynomial.compositeBernsteinIndex_last`: deterministic subinterval index selector
  properties and exact interval characterizations.
- `PaperLib.Polynomial.compositeBernstein_def`, `PaperLib.Polynomial.compositeBernstein_apply`,
  `PaperLib.Polynomial.compositeBernstein_const`,
  `PaperLib.Polynomial.compositeBernstein_eq_piece_of_mem_Ico`,
  `PaperLib.Polynomial.compositeBernstein_eq_piece_of_last_le`: composite Bernstein polynomial
  evaluation identities.
- `PaperLib.Polynomial.isKnotContinuous_def`, `PaperLib.Polynomial.isKnotContinuous_iff`,
  `PaperLib.Polynomial.isKnotContinuous_const`: knot continuity characterizations.
- `PaperLib.Polynomial.compositeBernstein_eqOn_Icc`, `PaperLib.Polynomial.compositeBernstein_knot`,
  `PaperLib.Polynomial.compositeBernstein_knot_prev`,
  `PaperLib.Polynomial.compositeBernstein_knot_next`, `PaperLib.Polynomial.compositeBernstein_left`,
  `PaperLib.Polynomial.compositeBernstein_right`,
  `PaperLib.Polynomial.continuousOn_compositeBernstein`: closed-subinterval agreement,
  knot/endpoint interpolation, and global continuity on `[t 0, t (Fin.last K)]`.
- `PaperLib.Polynomial.compositeBernstein_mem_convexHull`,
  `PaperLib.Polynomial.convexOn_le_compositeBernstein`,
  `PaperLib.Polynomial.norm_compositeBernstein_sub_le`,
  `PaperLib.Polynomial.norm_compositeBernstein_sub_le_sum`: convex-hull enclosure, convex-function
  bounds, and control-point stability on `[t 0, t (Fin.last K)]` without requiring knot
  continuity.
- `PaperLib.Polynomial.flatControlPoints_def`, `PaperLib.Polynomial.flatControlPoints_apply`,
  `PaperLib.Polynomial.flatControlPoints_finProdFinEquiv`,
  `PaperLib.Polynomial.unflattenControlPoints_def`,
  `PaperLib.Polynomial.unflattenControlPoints_apply`,
  `PaperLib.Polynomial.unflattenControlPoints_flatControlPoints`,
  `PaperLib.Polynomial.flatControlPoints_unflattenControlPoints`,
  `PaperLib.Polynomial.controlPointsEquivFlat_apply`,
  `PaperLib.Polynomial.controlPointsEquivFlat_symm_apply`,
  `PaperLib.Polynomial.isKnotContinuous_iff_flat`,
  `PaperLib.Polynomial.isKnotContinuous_unflattenControlPoints_iff`: flattening and unflattening
  identities and knot continuity characterizations.

## References

- R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*, Computer Aided
  Geometric Design **29** (2012), 379–419, `doi:10.1016/j.cagd.2012.03.001`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
- L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013, ISBN `978-1-61197-239-9`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial
open scoped Topology

section Piece

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_intervalBernstein_fin (a b : ℝ) (N : ℕ) (s : ℝ) :
    ∑ j : Fin (N + 1), intervalBernstein a b N j s = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ intervalBernstein a b N j s)]
  exact sum_intervalBernstein a b N s

/-- Single-segment degree-`N` Bernstein polynomial curve over the `k`-th subinterval
`[t k.castSucc, t k.succ]` with control points `c : Fin (N + 1) → E`. -/
noncomputable def compositeBernsteinPiece {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin (N + 1) → E) (k : Fin K) (s : ℝ) : E :=
  ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s • c j

/-- Function-level definitional unfolding of `PaperLib.Polynomial.compositeBernsteinPiece`. -/
lemma compositeBernsteinPiece_def {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin (N + 1) → E) (k : Fin K) :
    compositeBernsteinPiece t N c k = fun s ↦
      ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s • c j := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.compositeBernsteinPiece`. -/
lemma compositeBernsteinPiece_apply {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin (N + 1) → E) (k : Fin K) (s : ℝ) :
    compositeBernsteinPiece t N c k s =
      ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s • c j := by
  rfl

/-- A segment with constant control points `fun _ ↦ v` evaluates everywhere to `v`. -/
@[simp]
theorem compositeBernsteinPiece_const {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (v : E)
    (k : Fin K) (s : ℝ) :
    compositeBernsteinPiece t N (fun _ ↦ v) k s = v := by
  rw [compositeBernsteinPiece_apply, ← Finset.sum_smul, sum_intervalBernstein_fin, one_smul]

/-- Left-endpoint interpolation: at `t k.castSucc`, the `k`-th Bernstein piece equals `c 0`. -/
@[simp, grind =]
theorem compositeBernsteinPiece_left {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin (N + 1) → E) (k : Fin K) :
    compositeBernsteinPiece t N c k (t k.castSucc) = c 0 := by
  rw [compositeBernsteinPiece_apply]
  have hsum : ∑ j : Fin (N + 1),
      intervalBernstein (t k.castSucc) (t k.succ) N j (t k.castSucc) • c j =
      ∑ j : Fin (N + 1), if j = 0 then c j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalBernstein_left]
    by_cases hj : j = 0
    · subst hj; simp
    · have hjv : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj, hjv]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Right-endpoint interpolation: when `t k.castSucc < t k.succ`, the `k`-th Bernstein piece
evaluates at `t k.succ` to `c (Fin.last N)`. -/
@[simp, grind =]
theorem compositeBernsteinPiece_right {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) :
    compositeBernsteinPiece t N c k (t k.succ) = c (Fin.last N) := by
  rw [compositeBernsteinPiece_apply]
  have hsum : ∑ j : Fin (N + 1),
      intervalBernstein (t k.castSucc) (t k.succ) N j (t k.succ) • c j =
      ∑ j : Fin (N + 1), if j = Fin.last N then c j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalBernstein_right htk]
    by_cases hj : j = Fin.last N
    · subst hj; simp
    · have hjv : (j : ℕ) ≠ N := fun h ↦ hj (Fin.ext (by simpa [Fin.val_last] using h))
      simp [hj, hjv]
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Global continuity of each Bernstein polynomial segment on `ℝ`. -/
theorem continuous_compositeBernsteinPiece [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (c : Fin (N + 1) → E)
    (k : Fin K) :
    Continuous (compositeBernsteinPiece t N c k) := by
  rw [compositeBernsteinPiece_def]
  exact continuous_finsetSum _ fun j _ ↦
    (continuous_intervalBernstein (t k.castSucc) (t k.succ) N j).smul continuous_const

/-- Convex-hull property for a single Bernstein segment: when `t k.castSucc < t k.succ` and
`s ∈ [t k.castSucc, t k.succ]`, the curve point lies in the convex hull of `c`. -/
theorem compositeBernsteinPiece_mem_convexHull {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) {s : ℝ}
    (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    compositeBernsteinPiece t N c k s ∈ convexHull ℝ (Set.range c) := by
  rw [compositeBernsteinPiece_apply]
  exact (convex_convexHull ℝ (Set.range c)).sum_mem
    (fun j _ ↦ intervalBernstein_nonneg htk N j hs)
    (sum_intervalBernstein_fin (t k.castSucc) (t k.succ) N s)
    (fun j _ ↦ subset_convexHull ℝ (Set.range c) ⟨j, rfl⟩)

/-- Jensen upper bound for a single Bernstein segment: any convex function `f` on `S` bounded by
`r` at all control points `c j ∈ S` remains bounded by `r` on `[t k.castSucc, t k.succ]`. -/
theorem convexOn_le_compositeBernsteinPiece {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) {S : Set E}
    {f : E → ℝ} (hf : ConvexOn ℝ S f) {r : ℝ} (hc : ∀ j, c j ∈ S)
    (hfr : ∀ j, f (c j) ≤ r) {s : ℝ} (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    f (compositeBernsteinPiece t N c k s) ≤ r := by
  rw [compositeBernsteinPiece_apply]
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      0 ≤ intervalBernstein (t k.castSucc) (t k.succ) N j s :=
    fun j _ ↦ intervalBernstein_nonneg htk N j hs
  have hsum : ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s = 1 :=
    sum_intervalBernstein_fin (t k.castSucc) (t k.succ) N s
  calc
    f (∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s • c j)
        ≤ ∑ j : Fin (N + 1),
            intervalBernstein (t k.castSucc) (t k.succ) N j s • f (c j) :=
          hf.map_sum_le hw0 hsum fun j _ ↦ hc j
    _ ≤ ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s * r := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hfr j) (hw0 j hj)
    _ = (∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s) * r :=
          (Finset.sum_mul _ _ _).symm
    _ = r := by rw [hsum, one_mul]

end Piece

section PieceNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Basis-weighted stability estimate for a single Bernstein segment in a normed space. -/
theorem norm_compositeBernsteinPiece_sub_le {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c₁ c₂ : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) {s : ℝ}
    (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    ‖compositeBernsteinPiece t N c₁ k s - compositeBernsteinPiece t N c₂ k s‖ ≤
      ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s * ‖c₁ j - c₂ j‖ := by
  rw [compositeBernsteinPiece_apply, compositeBernsteinPiece_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (intervalBernstein_nonneg htk N j hs)]

/-- Uniform control-point stability estimate for a single Bernstein segment in a normed space. -/
theorem norm_compositeBernsteinPiece_sub_le_of_le {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c₁ c₂ : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) {M : ℝ}
    (hM : ∀ j, ‖c₁ j - c₂ j‖ ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (t k.castSucc) (t k.succ)) :
    ‖compositeBernsteinPiece t N c₁ k s - compositeBernsteinPiece t N c₂ k s‖ ≤ M := by
  have hsum : ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s = 1 :=
    sum_intervalBernstein_fin (t k.castSucc) (t k.succ) N s
  calc
    ‖compositeBernsteinPiece t N c₁ k s - compositeBernsteinPiece t N c₂ k s‖
        ≤ ∑ j : Fin (N + 1),
            intervalBernstein (t k.castSucc) (t k.succ) N j s * ‖c₁ j - c₂ j‖ :=
          norm_compositeBernsteinPiece_sub_le N c₁ c₂ htk hs
    _ ≤ ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s * M :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hM j) (intervalBernstein_nonneg htk N j hs)
    _ = (∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s) * M :=
          (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hsum, one_mul]

end PieceNorm

section Index

private lemma fin_last_sub_one_succ {K : ℕ} (hK : 0 < K) :
    (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).succ = Fin.last K :=
  Fin.ext (by simp [Fin.val_last]; omega)

/-- Deterministic subinterval index selector for a `K`-segment composite Bernstein curve (`0 < K`):
returns the smallest `k : Fin K` satisfying `s < t k.succ`, defaulting to the last segment
`⟨K - 1, Nat.sub_lt hK zero_lt_one⟩` when `s ≥ t k.succ` for all `k`. -/
noncomputable def compositeBernsteinIndex {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ)
    (s : ℝ) : Fin K :=
  let S := Finset.univ.filter fun k : Fin K ↦ s < t k.succ
  if h : S.Nonempty then S.min' h else ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩

/-- Definitional unfolding of `PaperLib.Polynomial.compositeBernsteinIndex`. -/
lemma compositeBernsteinIndex_def {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ) (s : ℝ) :
    compositeBernsteinIndex hK t s =
      let S := Finset.univ.filter fun k : Fin K ↦ s < t k.succ
      if h : S.Nonempty then S.min' h else ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := by
  rfl

/-- Whenever `s < t (⟨0, hK⟩ : Fin K).succ`, `compositeBernsteinIndex` selects segment `0`. -/
theorem compositeBernsteinIndex_of_lt_succ_zero {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ)
    {s : ℝ} (hs : s < t (⟨0, hK⟩ : Fin K).succ) :
    compositeBernsteinIndex hK t s = ⟨0, hK⟩ := by
  let S := Finset.univ.filter fun k : Fin K ↦ s < t k.succ
  have h0 : (⟨0, hK⟩ : Fin K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  have hS : S.Nonempty := ⟨⟨0, hK⟩, h0⟩
  have heq : compositeBernsteinIndex hK t s = S.min' hS := by
    simp only [compositeBernsteinIndex_def, S, hS, ↓reduceDIte]
  rw [heq]
  exact le_antisymm (Finset.min'_le S ⟨0, hK⟩ h0)
    (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))

/-- On `[t 0, t (Fin.last K))`, `s` belongs to the half-open subinterval indexed by
`compositeBernsteinIndex hK t s`. -/
theorem mem_Ico_compositeBernsteinIndex {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    {s : ℝ} (hs : s ∈ Set.Ico (t 0) (t (Fin.last K))) :
    s ∈ Set.Ico (t (compositeBernsteinIndex hK t s).castSucc)
      (t (compositeBernsteinIndex hK t s).succ) := by
  let S := Finset.univ.filter fun k : Fin K ↦ s < t k.succ
  have hlast_mem : (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [fin_last_sub_one_succ hK]
    exact hs.2
  have hS : S.Nonempty := ⟨_, hlast_mem⟩
  have heq : compositeBernsteinIndex hK t s = S.min' hS := by
    simp only [compositeBernsteinIndex_def, S, hS, ↓reduceDIte]
  rw [heq]
  refine ⟨?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
  rcases Nat.eq_zero_or_pos (S.min' hS).val with hk0 | hkpos
  · have hzero : (S.min' hS).castSucc = (0 : Fin (K + 1)) :=
      Fin.ext (by simpa [Fin.val_castSucc] using hk0)
    rw [hzero]
    exact hs.1
  · let j : Fin K := ⟨(S.min' hS).val - 1, by omega⟩
    have hj_lt : j < S.min' hS := by
      rw [Fin.lt_def]
      dsimp [j]
      omega
    have hj_not : j ∉ S := fun hjS ↦ not_le_of_gt hj_lt (Finset.min'_le S j hjS)
    have hnot_lt : ¬ (s < t j.succ) := fun hlt ↦
      hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
    have hj_succ : j.succ = (S.min' hS).castSucc := by
      apply Fin.ext
      simp [j, Fin.val_castSucc]
      omega
    rw [← hj_succ]
    exact le_of_not_gt hnot_lt

/-- Under `StrictMono t`, `compositeBernsteinIndex hK t s = k` whenever
`s ∈ [t k.castSucc, t k.succ)`. -/
theorem compositeBernsteinIndex_eq_of_mem_Ico {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) {k : Fin K} {s : ℝ} (hs : s ∈ Set.Ico (t k.castSucc) (t k.succ)) :
    compositeBernsteinIndex hK t s = k := by
  have hs_dom : s ∈ Set.Ico (t 0) (t (Fin.last K)) :=
    ⟨(ht.monotone (Fin.zero_le _)).trans hs.1,
      hs.2.trans_le (ht.monotone (Fin.le_last _))⟩
  have hmem := mem_Ico_compositeBernsteinIndex hK hs_dom
  rcases lt_trichotomy (compositeBernsteinIndex hK t s) k with hlt | heq | hgt
  · have hle : (compositeBernsteinIndex hK t s).succ ≤ k.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      rw [Fin.lt_def] at hlt
      omega
    exact False.elim (lt_irrefl s ((hmem.2.trans_le (ht.monotone hle)).trans_le hs.1))
  · exact heq
  · have hle : k.succ ≤ (compositeBernsteinIndex hK t s).castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      rw [Fin.lt_def] at hgt
      omega
    exact False.elim (lt_irrefl s ((hs.2.trans_le (ht.monotone hle)).trans_le hmem.1))

/-- Exact characterization of `compositeBernsteinIndex` on `[t 0, t (Fin.last K))` under
`StrictMono t`. -/
theorem compositeBernsteinIndex_eq_iff_of_mem_Ico {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) {s : ℝ} (hs : s ∈ Set.Ico (t 0) (t (Fin.last K))) (k : Fin K) :
    compositeBernsteinIndex hK t s = k ↔ s ∈ Set.Ico (t k.castSucc) (t k.succ) :=
  ⟨fun h ↦ h ▸ mem_Ico_compositeBernsteinIndex hK hs,
    fun h ↦ compositeBernsteinIndex_eq_of_mem_Ico hK ht h⟩

/-- For `s ≥ t (Fin.last K)` under `StrictMono t`, `compositeBernsteinIndex` returns the last
segment `⟨K - 1, Nat.sub_lt hK zero_lt_one⟩`. -/
theorem compositeBernsteinIndex_of_last_le {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) {s : ℝ} (hs : t (Fin.last K) ≤ s) :
    compositeBernsteinIndex hK t s = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := by
  let S := Finset.univ.filter fun k : Fin K ↦ s < t k.succ
  have hS : ¬ S.Nonempty := by
    rintro ⟨k, hk⟩
    have hlt := (Finset.mem_filter.mp hk).2
    have hle : t k.succ ≤ t (Fin.last K) := ht.monotone (Fin.le_last _)
    linarith
  simp only [compositeBernsteinIndex_def, S, hS, ↓reduceDIte]

/-- At the right endpoint `t (Fin.last K)` under `StrictMono t`, `compositeBernsteinIndex`
returns the last segment `⟨K - 1, Nat.sub_lt hK zero_lt_one⟩`. -/
@[simp, grind =]
theorem compositeBernsteinIndex_last {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) :
    compositeBernsteinIndex hK t (t (Fin.last K)) = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ :=
  compositeBernsteinIndex_of_last_le hK ht le_rfl

/-- Under `StrictMono t`, any `s ∈ [t 0, t (Fin.last K)]` belongs to the closed subinterval indexed
by `compositeBernsteinIndex hK t s`. -/
theorem mem_Icc_compositeBernsteinIndex {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) {s : ℝ} (hs : s ∈ Set.Icc (t 0) (t (Fin.last K))) :
    s ∈ Set.Icc (t (compositeBernsteinIndex hK t s).castSucc)
      (t (compositeBernsteinIndex hK t s).succ) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [compositeBernsteinIndex_last hK ht, fin_last_sub_one_succ hK]
    exact ⟨ht.monotone (Fin.le_last _), le_rfl⟩
  · exact Set.Ico_subset_Icc_self (mem_Ico_compositeBernsteinIndex hK ⟨hs.1, hlt⟩)

end Index

section Composite

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Composite Bernstein polynomial curve on `[t 0, t (Fin.last K)]` built from `K` degree-`N`
Bernstein segments over knot vector `t : Fin (K + 1) → ℝ` (`0 < K`) and control points
`c : Fin K → Fin (N + 1) → E`. -/
noncomputable def compositeBernstein {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin K → Fin (N + 1) → E) (s : ℝ) : E :=
  compositeBernsteinPiece t N (c (compositeBernsteinIndex hK t s))
    (compositeBernsteinIndex hK t s) s

/-- Function-level definitional unfolding of `PaperLib.Polynomial.compositeBernstein`. -/
lemma compositeBernstein_def {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin K → Fin (N + 1) → E) :
    compositeBernstein hK t N c = fun s ↦
      compositeBernsteinPiece t N (c (compositeBernsteinIndex hK t s))
        (compositeBernsteinIndex hK t s) s := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.compositeBernstein`. -/
lemma compositeBernstein_apply {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ) (N : ℕ)
    (c : Fin K → Fin (N + 1) → E) (s : ℝ) :
    compositeBernstein hK t N c s =
      compositeBernsteinPiece t N (c (compositeBernsteinIndex hK t s))
        (compositeBernsteinIndex hK t s) s := by
  rfl

/-- Constant control points `fun _ _ ↦ v` produce the constant curve `v`. -/
@[simp]
theorem compositeBernstein_const {K : ℕ} (hK : 0 < K) (t : Fin (K + 1) → ℝ) (N : ℕ)
    (v : E) (s : ℝ) :
    compositeBernstein hK t N (fun _ _ ↦ v) s = v := by
  rw [compositeBernstein_apply, compositeBernsteinPiece_const]

/-- Under `StrictMono t`, on each half-open subinterval `[t k.castSucc, t k.succ)` the composite
Bernstein curve agrees with the `k`-th Bernstein segment. -/
theorem compositeBernstein_eq_piece_of_mem_Ico {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c : Fin K → Fin (N + 1) → E) {k : Fin K} {s : ℝ}
    (hs : s ∈ Set.Ico (t k.castSucc) (t k.succ)) :
    compositeBernstein hK t N c s = compositeBernsteinPiece t N (c k) k s := by
  rw [compositeBernstein_apply, compositeBernsteinIndex_eq_of_mem_Ico hK ht hs]

/-- Under `StrictMono t`, for `s ≥ t (Fin.last K)` the composite Bernstein curve agrees with the
last Bernstein segment. -/
theorem compositeBernstein_eq_piece_of_last_le {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c : Fin K → Fin (N + 1) → E) {s : ℝ}
    (hs : t (Fin.last K) ≤ s) :
    compositeBernstein hK t N c s =
      compositeBernsteinPiece t N (c ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩)
        ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ s := by
  rw [compositeBernstein_apply, compositeBernsteinIndex_of_last_le hK ht hs]

/-- Left-endpoint interpolation: under `StrictMono t`, at `t 0` the composite Bernstein curve
equals `c ⟨0, hK⟩ 0`. -/
@[simp, grind =]
theorem compositeBernstein_left {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (N : ℕ) (c : Fin K → Fin (N + 1) → E) :
    compositeBernstein hK t N c (t 0) = c ⟨0, hK⟩ 0 := by
  have hcast0 : (⟨0, hK⟩ : Fin K).castSucc = 0 := Fin.ext rfl
  have hmem : t 0 ∈ Set.Ico (t (⟨0, hK⟩ : Fin K).castSucc) (t (⟨0, hK⟩ : Fin K).succ) :=
    ⟨le_of_eq (congrArg t hcast0.symm), hcast0 ▸ ht Fin.castSucc_lt_succ⟩
  rw [compositeBernstein_eq_piece_of_mem_Ico hK ht N c hmem]
  exact compositeBernsteinPiece_left t N (c ⟨0, hK⟩) ⟨0, hK⟩

/-- Right-endpoint interpolation: under `StrictMono t`, at `t (Fin.last K)` the composite
Bernstein curve equals `c ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ (Fin.last N)`. -/
@[simp, grind =]
theorem compositeBernstein_right {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (N : ℕ) (c : Fin K → Fin (N + 1) → E) :
    compositeBernstein hK t N c (t (Fin.last K)) =
      c ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ (Fin.last N) := by
  rw [compositeBernstein_eq_piece_of_last_le hK ht N c le_rfl]
  have hlt : t (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).castSucc <
      t (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).succ :=
    ht Fin.castSucc_lt_succ
  simpa [fin_last_sub_one_succ hK] using
    compositeBernsteinPiece_right N (c ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩) hlt

omit [AddCommGroup E] [Module ℝ E] in
/-- Knot continuity predicate on control points `c : Fin K → Fin (N + 1) → E`: consecutive
segments share their joining endpoint `c k (Fin.last N) = c (k + 1) 0`. -/
def IsKnotContinuous {K : ℕ} (N : ℕ) (c : Fin K → Fin (N + 1) → E) : Prop :=
  ∀ k : Fin (K - 1), c ⟨k.val, by omega⟩ (Fin.last N) = c ⟨k.val + 1, by omega⟩ 0

omit [AddCommGroup E] [Module ℝ E] in
/-- Definitional unfolding of `PaperLib.Polynomial.IsKnotContinuous`. -/
lemma isKnotContinuous_def {K : ℕ} (N : ℕ) (c : Fin K → Fin (N + 1) → E) :
    IsKnotContinuous N c =
      (∀ k : Fin (K - 1), c ⟨k.val, by omega⟩ (Fin.last N) = c ⟨k.val + 1, by omega⟩ 0) := by
  rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- Characterization of `PaperLib.Polynomial.IsKnotContinuous` via adjacent endpoint matching. -/
@[grind =]
theorem isKnotContinuous_iff {K : ℕ} {N : ℕ} {c : Fin K → Fin (N + 1) → E} :
    IsKnotContinuous N c ↔
      ∀ k : Fin (K - 1), c ⟨k.val, by omega⟩ (Fin.last N) = c ⟨k.val + 1, by omega⟩ 0 :=
  Iff.rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- Constant control points satisfy `PaperLib.Polynomial.IsKnotContinuous`. -/
theorem isKnotContinuous_const {K N : ℕ} (v : E) :
    IsKnotContinuous N (fun (_ : Fin K) (_ : Fin (N + 1)) ↦ v) := by
  simp [isKnotContinuous_iff]

/-- Closed-subinterval agreement: under `StrictMono t` and `IsKnotContinuous N c`, the composite
Bernstein curve agrees with the `k`-th Bernstein segment on `[t k.castSucc, t k.succ]`. -/
theorem compositeBernstein_eqOn_Icc {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) {c : Fin K → Fin (N + 1) → E} (hc : IsKnotContinuous N c)
    (k : Fin K) :
    Set.EqOn (compositeBernstein hK t N c)
      (compositeBernsteinPiece t N (c k) k) (Set.Icc (t k.castSucc) (t k.succ)) := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have hk_isLt : k.val < K := k.isLt
    by_cases hk_last : k.val + 1 = K
    · have hk_eq : k = ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      have hsucc : k.succ = Fin.last K := Fin.ext (by simp [Fin.val_last, hk_last])
      rw [hsucc, compositeBernstein_eq_piece_of_last_le hK ht N c le_rfl, ← hk_eq]
    · have hk1 : k.val + 1 < K := by omega
      let k' : Fin K := ⟨k.val + 1, hk1⟩
      have hsucc_eq : k.succ = k'.castSucc := Fin.ext (by simp [k'])
      have hmem : t k.succ ∈ Set.Ico (t k'.castSucc) (t k'.succ) :=
        ⟨le_of_eq (congrArg t hsucc_eq),
          by rw [hsucc_eq]; exact ht Fin.castSucc_lt_succ⟩
      rw [compositeBernstein_eq_piece_of_mem_Ico hK ht N c hmem,
        compositeBernsteinPiece_right N (c k) (ht Fin.castSucc_lt_succ),
        hsucc_eq, compositeBernsteinPiece_left]
      exact (hc ⟨k.val, by omega⟩).symm
  · exact compositeBernstein_eq_piece_of_mem_Ico hK ht N c ⟨hs.1, hlt⟩

/-- Right-side interior knot value: under `StrictMono t`, at `t ⟨k.val + 1, _⟩` the composite
Bernstein curve equals the initial control point `c ⟨k.val + 1, _⟩ 0` of the next segment. -/
theorem compositeBernstein_knot_next {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c : Fin K → Fin (N + 1) → E) (k : Fin (K - 1)) :
    compositeBernstein hK t N c (t ⟨k.val + 1, by omega⟩) =
      c ⟨k.val + 1, by omega⟩ 0 := by
  let k' : Fin K := ⟨k.val + 1, by omega⟩
  have hcast : (⟨k.val + 1, by omega⟩ : Fin (K + 1)) = k'.castSucc :=
    Fin.ext (by simp [k'])
  have hmem : t ⟨k.val + 1, by omega⟩ ∈ Set.Ico (t k'.castSucc) (t k'.succ) :=
    ⟨le_of_eq (congrArg t hcast), by rw [hcast]; exact ht Fin.castSucc_lt_succ⟩
  rw [compositeBernstein_eq_piece_of_mem_Ico hK ht N c hmem, hcast, compositeBernsteinPiece_left]

/-- Left-side interior knot value: under `StrictMono t` and `IsKnotContinuous N c`, at
`t ⟨k.val + 1, _⟩` the composite Bernstein curve equals `c ⟨k.val, _⟩ (Fin.last N)`. -/
theorem compositeBernstein_knot_prev {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) {c : Fin K → Fin (N + 1) → E} (hc : IsKnotContinuous N c)
    (k : Fin (K - 1)) :
    compositeBernstein hK t N c (t ⟨k.val + 1, by omega⟩) =
      c ⟨k.val, by omega⟩ (Fin.last N) := by
  rw [compositeBernstein_knot_next hK ht N c k]
  exact (hc k).symm

/-- Interior knot interpolation: under `StrictMono t` and `IsKnotContinuous N c`, at every
interior knot `t ⟨k.val + 1, _⟩` the composite Bernstein curve agrees with both adjacent control
endpoints `c ⟨k.val, _⟩ (Fin.last N)` and `c ⟨k.val + 1, _⟩ 0`. -/
theorem compositeBernstein_knot {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) {c : Fin K → Fin (N + 1) → E} (hc : IsKnotContinuous N c)
    (k : Fin (K - 1)) :
    compositeBernstein hK t N c (t ⟨k.val + 1, by omega⟩) =
        c ⟨k.val, by omega⟩ (Fin.last N) ∧
      compositeBernstein hK t N c (t ⟨k.val + 1, by omega⟩) =
        c ⟨k.val + 1, by omega⟩ 0 :=
  ⟨compositeBernstein_knot_prev hK ht N hc k, compositeBernstein_knot_next hK ht N c k⟩

/-- Global continuity on `[t 0, t (Fin.last K)]`: under `StrictMono t` and
`IsKnotContinuous N c`, `compositeBernstein hK t N c` is continuous on `[t 0, t (Fin.last K)]`. -/
theorem continuousOn_compositeBernstein [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (N : ℕ) {c : Fin K → Fin (N + 1) → E} (hc : IsKnotContinuous N c) :
    ContinuousOn (compositeBernstein hK t N c) (Set.Icc (t 0) (t (Fin.last K))) := by
  have hpiece : ∀ k : Fin K, ContinuousOn (compositeBernstein hK t N c)
      (Set.Icc (t k.castSucc) (t k.succ)) := fun k ↦
    (continuous_compositeBernsteinPiece t N (c k) k).continuousOn.congr
      (compositeBernstein_eqOn_Icc hK ht N hc k)
  have hprefix : ∀ m : ℕ, (hm : m < K) →
      ContinuousOn (compositeBernstein hK t N c)
        (Set.Icc (t 0) (t ⟨m + 1, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hK⟩ : Fin K).castSucc = 0 := Fin.ext (by simp)
      have h1 : (⟨0, hK⟩ : Fin K).succ = ⟨1, by omega⟩ := Fin.ext (by simp)
      simpa [h0, h1] using hpiece ⟨0, hK⟩
    | succ m ih =>
      intro hm
      have hm_lt : m < K := by omega
      have hcont_prev := ih hm_lt
      let k : Fin K := ⟨m + 1, hm⟩
      have hk_cast : k.castSucc = ⟨m + 1, by omega⟩ := Fin.ext (by simp [k])
      have hk_succ : k.succ = ⟨m + 2, by omega⟩ := Fin.ext (by simp [k])
      have hcont_cur : ContinuousOn (compositeBernstein hK t N c)
          (Set.Icc (t ⟨m + 1, by omega⟩) (t ⟨m + 2, by omega⟩)) := by
        simpa [hk_cast, hk_succ] using hpiece k
      have hle1 : t 0 ≤ t ⟨m + 1, by omega⟩ := ht.monotone (Fin.zero_le _)
      have hle2 : t ⟨m + 1, by omega⟩ ≤ t ⟨m + 2, by omega⟩ :=
        ht.monotone (Fin.le_iff_val_le_val.mpr (by simp))
      rw [← Set.Icc_union_Icc_eq_Icc hle1 hle2]
      exact ContinuousOn.union_of_isClosed hcont_prev hcont_cur isClosed_Icc isClosed_Icc
  have hlast : (⟨(K - 1) + 1, by omega⟩ : Fin (K + 1)) = Fin.last K :=
    Fin.ext (by simp [Fin.val_last]; omega)
  simpa [hlast] using hprefix (K - 1) (Nat.sub_lt hK zero_lt_one)

/-- Convex-hull property for composite Bernstein curves (without requiring knot continuity): for
every `s ∈ [t 0, t (Fin.last K)]`, the point `compositeBernstein hK t N c s` lies in the convex
hull of all control points `c k j`. -/
theorem compositeBernstein_mem_convexHull {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c : Fin K → Fin (N + 1) → E) {s : ℝ}
    (hs : s ∈ Set.Icc (t 0) (t (Fin.last K))) :
    compositeBernstein hK t N c s ∈
      convexHull ℝ (Set.range fun p : Fin K × Fin (N + 1) ↦ c p.1 p.2) := by
  let k := compositeBernsteinIndex hK t s
  have hsub : Set.range (c k) ⊆ Set.range fun p : Fin K × Fin (N + 1) ↦ c p.1 p.2 := by
    rintro _ ⟨j, rfl⟩
    exact ⟨(k, j), rfl⟩
  exact convexHull_mono hsub
    (compositeBernsteinPiece_mem_convexHull N (c k) (ht Fin.castSucc_lt_succ)
      (mem_Icc_compositeBernsteinIndex hK ht hs))

/-- Jensen upper bound for composite Bernstein curves (without requiring knot continuity): if `f`
is convex on `S` and `c k j ∈ S` with `f (c k j) ≤ r` for all `k, j`, then
`f (compositeBernstein hK t N c s) ≤ r` on `[t 0, t (Fin.last K)]`. -/
theorem convexOn_le_compositeBernstein {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) {c : Fin K → Fin (N + 1) → E} {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {r : ℝ} (hc : ∀ k j, c k j ∈ S) (hfr : ∀ k j, f (c k j) ≤ r)
    {s : ℝ} (hs : s ∈ Set.Icc (t 0) (t (Fin.last K))) :
    f (compositeBernstein hK t N c s) ≤ r := by
  let k := compositeBernsteinIndex hK t s
  exact convexOn_le_compositeBernsteinPiece N (c k) (ht Fin.castSucc_lt_succ) hf
    (hc k) (hfr k) (mem_Icc_compositeBernsteinIndex hK ht hs)

end Composite

section CompositeNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Basis-weighted stability estimate for composite Bernstein curves in a normed space (without
requiring knot continuity). -/
theorem norm_compositeBernstein_sub_le_sum {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c₁ c₂ : Fin K → Fin (N + 1) → E) {s : ℝ}
    (hs : s ∈ Set.Icc (t 0) (t (Fin.last K))) :
    ‖compositeBernstein hK t N c₁ s - compositeBernstein hK t N c₂ s‖ ≤
      ∑ j : Fin (N + 1),
        intervalBernstein (t (compositeBernsteinIndex hK t s).castSucc)
          (t (compositeBernsteinIndex hK t s).succ) N j s *
          ‖c₁ (compositeBernsteinIndex hK t s) j - c₂ (compositeBernsteinIndex hK t s) j‖ := by
  let k := compositeBernsteinIndex hK t s
  exact norm_compositeBernsteinPiece_sub_le N (c₁ k) (c₂ k) (ht Fin.castSucc_lt_succ)
    (mem_Icc_compositeBernsteinIndex hK ht hs)

/-- Uniform control-point stability estimate for composite Bernstein curves in a normed space
(without requiring knot continuity): if `‖c₁ k j - c₂ k j‖ ≤ M` for all `k, j`, then
`‖compositeBernstein hK t N c₁ s - compositeBernstein hK t N c₂ s‖ ≤ M` on
`[t 0, t (Fin.last K)]`. -/
theorem norm_compositeBernstein_sub_le {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c₁ c₂ : Fin K → Fin (N + 1) → E) {M : ℝ}
    (hM : ∀ k j, ‖c₁ k j - c₂ k j‖ ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (t 0) (t (Fin.last K))) :
    ‖compositeBernstein hK t N c₁ s - compositeBernstein hK t N c₂ s‖ ≤ M := by
  let k := compositeBernsteinIndex hK t s
  exact norm_compositeBernsteinPiece_sub_le_of_le N (c₁ k) (c₂ k) (ht Fin.castSucc_lt_succ)
    (hM k) (mem_Icc_compositeBernsteinIndex hK ht hs)

end CompositeNorm

section Flattening

/-- Flattening two-level composite Bernstein control points `c : Fin K → Fin (N + 1) → E` into
a single vector `Fin (K * (N + 1)) → E` in segment-major order. -/
def flatControlPoints {K N : ℕ} {E : Type*} (c : Fin K → Fin (N + 1) → E) :
    Fin (K * (N + 1)) → E :=
  fun i ↦ let p := finProdFinEquiv.symm i; c p.1 p.2

/-- Function-level definitional unfolding of `PaperLib.Polynomial.flatControlPoints`. -/
lemma flatControlPoints_def {K N : ℕ} {E : Type*} (c : Fin K → Fin (N + 1) → E) :
    flatControlPoints c = fun i ↦ let p := finProdFinEquiv.symm i; c p.1 p.2 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.flatControlPoints` at index `i`. -/
lemma flatControlPoints_apply {K N : ℕ} {E : Type*} (c : Fin K → Fin (N + 1) → E)
    (i : Fin (K * (N + 1))) :
    flatControlPoints c i = c i.divNat i.modNat := by
  rfl

/-- Evaluating `PaperLib.Polynomial.flatControlPoints c` at `finProdFinEquiv (k, j)` recovers
`c k j`. -/
theorem flatControlPoints_finProdFinEquiv {K N : ℕ} {E : Type*} (c : Fin K → Fin (N + 1) → E)
    (k : Fin K) (j : Fin (N + 1)) :
    flatControlPoints c (finProdFinEquiv (k, j)) = c k j := by
  rw [flatControlPoints_def]
  simp

/-- Unflattening a flat control-point vector `v : Fin (K * (N + 1)) → E` into segment-indexed
control points `Fin K → Fin (N + 1) → E`. -/
def unflattenControlPoints (K N : ℕ) {E : Type*} (v : Fin (K * (N + 1)) → E) :
    Fin K → Fin (N + 1) → E :=
  fun k j ↦ v (finProdFinEquiv (k, j))

/-- Function-level definitional unfolding of `PaperLib.Polynomial.unflattenControlPoints`. -/
lemma unflattenControlPoints_def (K N : ℕ) {E : Type*} (v : Fin (K * (N + 1)) → E) :
    unflattenControlPoints K N v = fun k j ↦ v (finProdFinEquiv (k, j)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Polynomial.unflattenControlPoints`. -/
lemma unflattenControlPoints_apply (K N : ℕ) {E : Type*} (v : Fin (K * (N + 1)) → E)
    (k : Fin K) (j : Fin (N + 1)) :
    unflattenControlPoints K N v k j = v (finProdFinEquiv (k, j)) := by
  rfl

/-- Unflattening `flatControlPoints c` recovers `c`. -/
@[simp, grind =]
theorem unflattenControlPoints_flatControlPoints {K N : ℕ} {E : Type*}
    (c : Fin K → Fin (N + 1) → E) :
    unflattenControlPoints K N (flatControlPoints c) = c := by
  funext k j
  rw [unflattenControlPoints_apply, flatControlPoints_finProdFinEquiv]

/-- Flattening `unflattenControlPoints K N v` recovers `v`. -/
@[simp, grind =]
theorem flatControlPoints_unflattenControlPoints {K N : ℕ} {E : Type*}
    (v : Fin (K * (N + 1)) → E) :
    flatControlPoints (unflattenControlPoints K N v) = v := by
  funext i
  change v (finProdFinEquiv (finProdFinEquiv.symm i)) = v i
  rw [finProdFinEquiv.apply_symm_apply]

/-- Equivalence between segment-indexed composite Bernstein control points
`Fin K → Fin (N + 1) → E` and flattened control-point vectors `Fin (K * (N + 1)) → E`. -/
def controlPointsEquivFlat {K N : ℕ} {E : Type*} :
    (Fin K → Fin (N + 1) → E) ≃ (Fin (K * (N + 1)) → E) where
  toFun := flatControlPoints
  invFun := unflattenControlPoints K N
  left_inv := unflattenControlPoints_flatControlPoints
  right_inv := flatControlPoints_unflattenControlPoints

/-- Applying `PaperLib.Polynomial.controlPointsEquivFlat` yields
`PaperLib.Polynomial.flatControlPoints`. -/
@[simp, grind =]
theorem controlPointsEquivFlat_apply {K N : ℕ} {E : Type*}
    (c : Fin K → Fin (N + 1) → E) :
    controlPointsEquivFlat c = flatControlPoints c := by
  rfl

/-- Applying `(PaperLib.Polynomial.controlPointsEquivFlat).symm` yields
`PaperLib.Polynomial.unflattenControlPoints`. -/
@[simp, grind =]
theorem controlPointsEquivFlat_symm_apply {K N : ℕ} {E : Type*}
    (v : Fin (K * (N + 1)) → E) :
    (controlPointsEquivFlat (K := K) (N := N) (E := E)).symm v =
      unflattenControlPoints K N v := by
  rfl

/-- Knot continuity expressed directly on flattened control points. -/
theorem isKnotContinuous_iff_flat {K N : ℕ} {E : Type*} (c : Fin K → Fin (N + 1) → E) :
    IsKnotContinuous N c ↔
      ∀ k : Fin (K - 1),
        flatControlPoints c (finProdFinEquiv (⟨k.val, by omega⟩, Fin.last N)) =
          flatControlPoints c (finProdFinEquiv (⟨k.val + 1, by omega⟩, 0)) := by
  simp only [isKnotContinuous_iff, flatControlPoints_finProdFinEquiv]

/-- Characterization of knot continuity for an unflattened control-point vector. -/
theorem isKnotContinuous_unflattenControlPoints_iff {K N : ℕ} {E : Type*}
    (v : Fin (K * (N + 1)) → E) :
    IsKnotContinuous N (unflattenControlPoints K N v) ↔
      ∀ k : Fin (K - 1),
        v (finProdFinEquiv (⟨k.val, by omega⟩, Fin.last N)) =
          v (finProdFinEquiv (⟨k.val + 1, by omega⟩, 0)) := by
  simp only [isKnotContinuous_iff, unflattenControlPoints_apply]

end Flattening

section Witnesses

private def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then x else y

private lemma planarPt_ofLp_zero (x y : ℝ) : (planarPt x y).ofLp 0 = x := rfl

private lemma planarPt_ofLp_one (x y : ℝ) : (planarPt x y).ofLp 1 = y := rfl

private lemma strictMono_natCast_fin (K : ℕ) : StrictMono (fun i : Fin (K + 1) ↦ (i : ℝ)) :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

/-- Non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: there exist a strictly increasing knot
grid `t : Fin 3 → ℝ` and degree-`1` two-segment control points `c` forming a continuous
piecewise-linear planar trajectory `(0, 0) → (1, 2) → (2, 0)` that satisfies `IsKnotContinuous`,
`ContinuousOn` on `[t 0, t (Fin.last 2)]`, interpolates `(1, 2)` at the domain midpoint and
`(1 / 2, 1)` on the first segment, and lies everywhere inside the convex hull of its control
points. -/
private theorem exists_compositeBernstein_continuousOn_euclideanTwo :
    ∃ (t : Fin 3 → ℝ) (c : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      StrictMono t ∧ IsKnotContinuous 1 c ∧
        ContinuousOn (compositeBernstein (by omega) t 1 c)
          (Set.Icc (t 0) (t (Fin.last 2))) ∧
        compositeBernstein (by omega) t 1 c ((t 0 + t (Fin.last 2)) / 2) =
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) ∧
        compositeBernstein (by omega) t 1 c (1 / 2) =
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 1) ∧
        (∀ s ∈ Set.Icc (t 0) (t (Fin.last 2)),
          compositeBernstein (by omega) t 1 c s ∈
            convexHull ℝ (Set.range fun p : Fin 2 × Fin 2 ↦ c p.1 p.2)) := by
  let t : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let c : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k j ↦
    if k = 0 then (if j = 0 then planarPt 0 0 else planarPt 1 2)
    else (if j = 0 then planarPt 1 2 else planarPt 2 0)
  have ht : StrictMono t := strictMono_natCast_fin 2
  have hc : IsKnotContinuous 1 c := by
    rw [isKnotContinuous_iff]
    intro k
    fin_cases k
    rfl
  refine ⟨t, c, ht, hc, continuousOn_compositeBernstein (by omega) ht 1 hc, ?_, ?_, ?_⟩
  · have hmid : (t 0 + t (Fin.last 2)) / 2 = t ⟨1, by decide⟩ := by
      simp [t]
    rw [hmid]
    exact compositeBernstein_knot_next (by omega) ht 1 c ⟨0, by decide⟩
  · have h0t : t (0 : Fin 2).castSucc = 0 := by simp [t]
    have h1t : t (0 : Fin 2).succ = 1 := by simp [t]
    have hmem : (1 / 2 : ℝ) ∈ Set.Ico (t (0 : Fin 2).castSucc) (t (0 : Fin 2).succ) := by
      rw [h0t, h1t]
      exact ⟨by norm_num, by norm_num⟩
    rw [compositeBernstein_eq_piece_of_mem_Ico (by omega) ht 1 c hmem,
      compositeBernsteinPiece_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    have h0 : intervalBernstein (t (0 : Fin 2).castSucc) (t (0 : Fin 2).succ) 1 0 (1 / 2) =
        1 / 2 := by
      rw [intervalBernstein_apply (ht Fin.castSucc_lt_succ), h0t, h1t]
      norm_num
    have h1 : intervalBernstein (t (0 : Fin 2).castSucc) (t (0 : Fin 2).succ) 1 1 (1 / 2) =
        1 / 2 := by
      rw [intervalBernstein_apply (ht Fin.castSucc_lt_succ), h0t, h1t]
      norm_num
    rw [h0, h1]
    ext i
    fin_cases i <;> simp [c, planarPt_ofLp_zero, planarPt_ofLp_one]
  · intro s hs
    exact compositeBernstein_mem_convexHull (by omega) ht 1 c hs

/-- Sharpness counterexample in `EuclideanSpace ℝ (Fin 2)`: when `IsKnotContinuous` fails across
the interior knot `t 1`, the resulting 2-segment composite Bernstein curve is not continuous on
`[t 0, t (Fin.last 2)]`. -/
private theorem exists_compositeBernstein_not_continuousOn_euclideanTwo :
    ∃ (t : Fin 3 → ℝ) (c : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      StrictMono t ∧ ¬ IsKnotContinuous 1 c ∧
        ¬ ContinuousOn (compositeBernstein (by omega) t 1 c)
          (Set.Icc (t 0) (t (Fin.last 2))) := by
  let t : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let c : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k _ ↦
    if k = 0 then planarPt 0 0 else planarPt 1 0
  have ht : StrictMono t := strictMono_natCast_fin 2
  have hnot_kc : ¬ IsKnotContinuous 1 c := by
    intro hkc
    have heq := (isKnotContinuous_iff.mp hkc) ⟨0, by decide⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) heq
    simp [c, planarPt_ofLp_zero] at h0
  refine ⟨t, c, ht, hnot_kc, fun hcont ↦ ?_⟩
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t ⟨1, by decide⟩ = 1 := by simp [t]
  have ht2 : t (Fin.last 2) = 2 := by simp [t]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (t 0) (t (Fin.last 2)) := by
    rw [ht0, ht2]; exact ⟨zero_le_one, by norm_num⟩
  have hcont_at : ContinuousWithinAt (compositeBernstein (by omega) t 1 c)
      (Set.Icc (t 0) (t (Fin.last 2))) 1 := hcont 1 h1_mem
  let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (t 0) (t (Fin.last 2)) := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    rw [ht0, ht2]
    exact ⟨by linarith, by linarith⟩
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        h0.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hseq_within : Filter.Tendsto seq Filter.atTop
      (nhdsWithin 1 (Set.Icc (t 0) (t (Fin.last 2)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
      (Filter.Eventually.of_forall hseq_mem)
  have hval_tendsto : Filter.Tendsto (fun n ↦ compositeBernstein (by omega) t 1 c (seq n))
      Filter.atTop (nhds (compositeBernstein (by omega) t 1 c 1)) :=
    hcont_at.tendsto.comp hseq_within
  have hseq_eq : ∀ n : ℕ, compositeBernstein (by omega) t 1 c (seq n) = planarPt 0 0 := fun n ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h0t : t (0 : Fin 2).castSucc = 0 := by simp [t]
    have h1t : t (0 : Fin 2).succ = 1 := by simp [t]
    have hmem_Ico : seq n ∈ Set.Ico (t (0 : Fin 2).castSucc) (t (0 : Fin 2).succ) := by
      rw [h0t, h1t]
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    rw [compositeBernstein_eq_piece_of_mem_Ico (by omega) ht 1 c hmem_Ico]
    exact compositeBernsteinPiece_const t 1 (planarPt 0 0) 0 (seq n)
  have h1_eq : compositeBernstein (by omega) t 1 c 1 = planarPt 1 0 := by
    conv_lhs => rw [← ht1]
    exact compositeBernstein_knot_next (by omega) ht 1 c ⟨0, by decide⟩
  simp_rw [hseq_eq, h1_eq] at hval_tendsto
  have heq : planarPt 0 0 = planarPt 1 0 := tendsto_const_nhds_iff.mp hval_tendsto
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) heq
  simp [planarPt_ofLp_zero] at h0

end Witnesses

end PaperLib.Polynomial
