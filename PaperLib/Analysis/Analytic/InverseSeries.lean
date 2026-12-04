module

public import Mathlib.Analysis.Analytic.Composition

import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Formal Multilinear Reversion, Cauchy Majorants, and Banach-Space Inverse Born Series

Given `p : FormalMultilinearSeries 𝕜 E F` between normed spaces over a nontrivially normed field `𝕜`
and `L : F →L[𝕜] E` acting as a linear inverse, left/right inverse, or regularized pseudoinverse of
`p 1`, this module develops the algebraic reversion calculus and quantitative Banach-space
convergence theory of the formal inverse (Born) series (Moskow--Schotland 2008, 2019;
Hoskins--Schotland 2022):

1. `positiveTupleCompositions n m` enumerates positive `n`-tuples summing to `m`, in bijection
   (`compositionLengthEquiv`) with length-`n` elements of `Composition m`.
2. `p.inverseSeries L` recursively reverts `p` along `L`, and `p.inverseSeriesTerm L m y` satisfies
   the degreewise Moskow--Schotland recurrence.
3. `p.inverseSeries L` factors through `(L.compFormalMultilinearSeries p).inverseSeries id`, giving
   right-inverse, left-inverse, and two-sided formal composition identities.
4. `reversionMajorant C M` satisfies a sharp uniform partial-sum bound at
   `moskowSchotlandRadius C M > hoskinsSchotlandRadius C M > 0`, giving Banach-space summability,
   geometric tail bounds, forward-operator specializations, and local exact reconstruction.
5. Explicit scalar witnesses establish reversion of the centered geometric series on `(-1, 1)` and
   divergence of the extremal series for every `y > moskowSchotlandRadius C M`.

## Main declarations

* `FormalMultilinearSeries.positiveTupleCompositions`,
  `FormalMultilinearSeries.compositionLengthEquiv`
* `FormalMultilinearSeries.inverseSeries`, `FormalMultilinearSeries.inverseSeriesTerm`,
  `FormalMultilinearSeries.inverseSeriesTerm_of_two_le`
* `FormalMultilinearSeries.inverseSeries_apply_eq_compFormalMultilinearSeries`,
  `FormalMultilinearSeries.comp_inverseSeries_of_right_inv`,
  `FormalMultilinearSeries.inverseSeries_id_comp_of_left_inv`
* `FormalMultilinearSeries.reversionMajorant`, `FormalMultilinearSeries.moskowSchotlandRadius`,
  `FormalMultilinearSeries.hoskinsSchotlandRadius`,
  `FormalMultilinearSeries.sum_reversionMajorant_mul_moskowSchotlandRadius_pow_le`,
  `FormalMultilinearSeries.summable_inverseSeriesTerm_of_le_moskowSchotlandRadius`,
  `FormalMultilinearSeries.norm_tsum_sub_sum_inverseSeriesTerm_le`,
  `FormalMultilinearSeries.tsum_inverseSeriesTerm_eq`
* `FormalMultilinearSeries.centeredGeometricSeries`,
  `FormalMultilinearSeries.extremalMajorantSeries`,
  `FormalMultilinearSeries.not_summable_extremalMajorantSeries_of_moskowSchotlandRadius_lt`
-/

@[expose] public section

open Filter Finset Set
open scoped ENNReal NNReal Topology

namespace FormalMultilinearSeries

/-! ### 1. Positive Tuple Compositions -/

section Compositions

/-- The finite set of `n`-tuples of positive integers summing to `m`. -/
def positiveTupleCompositions (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m).filter (fun idx ↦ ∑ j, idx j = m)

/-- Definitional unfolding of `positiveTupleCompositions`. -/
theorem positiveTupleCompositions_def (n m : ℕ) :
    positiveTupleCompositions n m =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 m).filter (fun idx ↦ ∑ j, idx j = m) := rfl

@[simp, grind =]
theorem mem_positiveTupleCompositions {n m : ℕ} {idx : Fin n → ℕ} :
    idx ∈ positiveTupleCompositions n m ↔ (∀ j, 1 ≤ idx j) ∧ ∑ j, idx j = m := by
  simp only [positiveTupleCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, hsum⟩ ↦ ⟨fun j ↦ (h1 j).1, hsum⟩, fun ⟨h1, hsum⟩ ↦ ⟨fun j ↦ ⟨h1 j, ?_⟩, hsum⟩⟩
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- When `m < n`, no `n`-tuple of positive integers can sum to `m`. -/
theorem positiveTupleCompositions_eq_empty_of_lt {n m : ℕ} (h : m < n) :
    positiveTupleCompositions n m = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro idx hidx
  rcases mem_positiveTupleCompositions.mp hidx with ⟨h1, hsum⟩
  have hle : n ≤ ∑ j : Fin n, idx j := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h1 j
  omega

/-- The unique `n`-tuple of positive integers summing to `n` is the constant tuple `1`. -/
@[simp]
theorem positiveTupleCompositions_self (n : ℕ) :
    positiveTupleCompositions n n = {fun _ ↦ 1} := by
  ext idx; simp only [mem_positiveTupleCompositions, Finset.mem_singleton]
  refine ⟨fun ⟨h1, hsum⟩ ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hj
  have hgt := Finset.sum_lt_sum (fun k _ ↦ h1 k)
    ⟨j, Finset.mem_univ j, Nat.lt_of_le_of_ne (h1 j) (Ne.symm hj)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    hsum] at hgt
  exact lt_irrefl n hgt

/-- Every coordinate of `idx ∈ positiveTupleCompositions n m` is bounded above by `m - (n - 1)`. -/
theorem apply_le_sub_of_mem_positiveTupleCompositions {n m : ℕ} {idx : Fin n → ℕ}
    (hidx : idx ∈ positiveTupleCompositions n m) (j : Fin n) : idx j ≤ m - (n - 1) := by
  rcases mem_positiveTupleCompositions.mp hidx with ⟨h1, hsum⟩
  have herase : n - 1 ≤ ∑ k ∈ Finset.univ.erase j, idx k := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ j)] using
      Finset.sum_le_sum (s := Finset.univ.erase j) fun k _ ↦ h1 k
  have hadd := (Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans hsum
  omega

/-- For `2 ≤ n`, every coordinate of `idx ∈ positiveTupleCompositions n m` is `< m`. -/
theorem apply_lt_of_mem_positiveTupleCompositions {n m : ℕ} (hn : 2 ≤ n) {idx : Fin n → ℕ}
    (hidx : idx ∈ positiveTupleCompositions n m) (j : Fin n) : idx j < m := by
  have := apply_le_sub_of_mem_positiveTupleCompositions hidx j
  have := (mem_positiveTupleCompositions.mp hidx).1 j; omega

/-- Explicit equivalence between compositions of `m` of length `n` and the subtype of
`positiveTupleCompositions n m`, sending a composition to its block-length tuple. -/
def compositionLengthEquiv (n m : ℕ) :
    { c : Composition m // c.length = n } ≃ { idx // idx ∈ positiveTupleCompositions n m } where
  toFun c :=
    ⟨fun j ↦ c.1.blocksFun (Fin.cast c.2.symm j), mem_positiveTupleCompositions.mpr
      ⟨fun _ ↦ c.1.one_le_blocksFun _,
        ((Fin.castOrderIso c.2.symm).toEquiv.sum_comp c.1.blocksFun).trans c.1.sum_blocksFun⟩⟩
  invFun idx :=
    ⟨{ blocks := List.ofFn idx.1
       blocks_pos := fun hk ↦ by
         obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
         exact (mem_positiveTupleCompositions.mp idx.2).1 j
       blocks_sum := by rw [List.sum_ofFn]; exact (mem_positiveTupleCompositions.mp idx.2).2 },
      List.length_ofFn⟩
  left_inv := by rintro ⟨c, rfl⟩; ext1; ext1; simp [Composition.blocksFun]
  right_inv := by rintro ⟨idx, _⟩; ext j; simp [Composition.blocksFun]

@[simp]
theorem compositionLengthEquiv_apply_coe {n m : ℕ} (c : { c : Composition m // c.length = n })
    (j : Fin n) :
    (compositionLengthEquiv n m c : Fin n → ℕ) j = c.1.blocksFun (Fin.cast c.2.symm j) := rfl

@[simp]
theorem compositionLengthEquiv_symm_blocks {n m : ℕ}
    (idx : { idx // idx ∈ positiveTupleCompositions n m }) :
    ((compositionLengthEquiv n m).symm idx : Composition m).blocks = List.ofFn idx.1 := rfl

private theorem sum_filter_two_le_length_eq {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Composition m → α) (g : (n : ℕ) → (Fin n → ℕ) → α)
    (hfg : ∀ (n : ℕ) (c : Composition m) (hc : c.length = n),
      f c = g n (compositionLengthEquiv n m ⟨c, hc⟩)) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition m ↦ 2 ≤ c.length), f c =
      ∑ n ∈ Finset.Icc 2 m, ∑ idx ∈ positiveTupleCompositions n m, g n idx := by
  let s := Finset.univ.filter fun c : Composition m ↦ 2 ≤ c.length
  have hmaps : ∀ c ∈ s, c.length ∈ Finset.Icc 2 m := fun c hc ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hc).2, c.length_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hfilter : s.filter (fun c ↦ c.length = n) =
      Finset.univ.filter (fun c : Composition m ↦ c.length = n) := by
    ext c; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hn2, h⟩⟩
  rw [hfilter]
  exact Finset.sum_bij
    (fun c hc ↦ (compositionLengthEquiv n m ⟨c, (Finset.mem_filter.mp hc).2⟩).1)
    (fun c hc ↦ (compositionLengthEquiv n m ⟨c, (Finset.mem_filter.mp hc).2⟩).2)
    (fun c₁ hc₁ c₂ hc₂ heq ↦ congrArg Subtype.val
      ((compositionLengthEquiv n m).injective (Subtype.ext heq) :
        (⟨c₁, (Finset.mem_filter.mp hc₁).2⟩ : { c : Composition m // c.length = n }) =
          ⟨c₂, (Finset.mem_filter.mp hc₂).2⟩))
    (fun idx hidx ↦ let c := (compositionLengthEquiv n m).symm ⟨idx, hidx⟩
      ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩,
        congrArg Subtype.val ((compositionLengthEquiv n m).apply_symm_apply ⟨idx, hidx⟩)⟩)
    (fun c hc ↦ hfg n c (Finset.mem_filter.mp hc).2)

private theorem blocksFun_lt_of_two_le_length {m : ℕ} {c : Composition m} (hc : 2 ≤ c.length)
    (i : Fin c.length) : c.blocksFun i < m := by
  have hm : 0 < m := lt_of_lt_of_le (by omega) c.length_le
  have hne : c ≠ Composition.single m hm := by rw [Ne, Composition.eq_single_iff_length hm]; omega
  exact (Composition.ne_single_iff hm).mp hne i

private theorem sum_range_succ_eq_Icc {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ m ∈ Finset.range N, f (m + 1) = ∑ k ∈ Finset.Icc 1 N, f k := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem sum_Icc_two_eq_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 (N + 1), f n = ∑ j ∈ Finset.range N, f (j + 2) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 2), ih, Finset.sum_range_succ]

end Compositions

/-! ### 2. Formal Multilinear Reversion Series and the Moskow--Schotland Recurrence -/

section InverseSeries

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The formal multilinear reversion (inverse Born) series of `p : FormalMultilinearSeries 𝕜 E F`
relative to `L : F →L[𝕜] E`, with `0`-th term `0`, `1`-st term `L`, and higher-order coefficients
defined recursively by summing `L ∘ p_{c.length}` over compositions `c` of length at least `2`. -/
noncomputable def inverseSeries (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) :
    FormalMultilinearSeries 𝕜 F E
  | 0 => 0
  | 1 => (continuousMultilinearCurryFin1 𝕜 F E).symm L
  | m + 2 =>
    let q : FormalMultilinearSeries 𝕜 F E :=
      fun k ↦ if k < m + 2 then inverseSeries p L k else 0;
    - ∑ c ∈ Finset.univ.filter (fun c : Composition (m + 2) ↦ 2 ≤ c.length),
        L.compContinuousMultilinearMap (p.compAlongComposition q c)

@[simp, grind =]
theorem inverseSeries_zero (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) :
    p.inverseSeries L 0 = 0 := by rw [inverseSeries]

/-- The degree-`1` coefficient of `p.inverseSeries L` is `L` curried as a `1`-multilinear map. -/
theorem inverseSeries_one (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) :
    p.inverseSeries L 1 = (continuousMultilinearCurryFin1 𝕜 F E).symm L := by rw [inverseSeries]

@[simp, grind =]
theorem inverseSeries_one_apply (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    (v : Fin 1 → F) : p.inverseSeries L 1 v = L (v 0) := by
  rw [inverseSeries_one, continuousMultilinearCurryFin1_symm_apply]

/-- For `2 ≤ m`, `p.inverseSeries L m` equals minus the sum over `c : Composition m` with
`2 ≤ c.length` of `L.compContinuousMultilinearMap (p.compAlongComposition (p.inverseSeries L) c)`.
-/
theorem inverseSeries_of_two_le (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {m : ℕ} (hm : 2 ≤ m) :
    p.inverseSeries L m =
      - ∑ c ∈ Finset.univ.filter (fun c : Composition m ↦ 2 ≤ c.length),
          L.compContinuousMultilinearMap (p.compAlongComposition (p.inverseSeries L) c) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [inverseSeries]; congr 1
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
  ext v
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    compAlongComposition_apply]
  refine congrArg L (p.congr rfl fun i hi _ ↦ ?_)
  simp [applyComposition, blocksFun_lt_of_two_le_length hc2 ⟨i, hi⟩]

/-- `p.inverseSeries L` ignores the constant term `p 0`. -/
@[simp]
theorem removeZero_inverseSeries (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) :
    p.removeZero.inverseSeries L = p.inverseSeries L := by
  ext1 m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp
    · simp [inverseSeries_one]
    · rw [inverseSeries_of_two_le _ _ (by omega), inverseSeries_of_two_le _ _ (by omega)]; congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
      ext v
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        compAlongComposition_apply, removeZero_of_pos _ (by omega : 0 < c.length)]
      refine congrArg L (p.congr rfl fun i hi _ ↦ ?_)
      simp only [applyComposition]
      rw [ih _ (blocksFun_lt_of_two_le_length hc2 ⟨i, hi⟩)]

/-- Homogeneous degree-`m` diagonal term `(p.inverseSeries L m) (fun _ ↦ y)` of the formal inverse
Born series evaluated at `y : F`. -/
noncomputable def inverseSeriesTerm (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    (m : ℕ) (y : F) : E := p.inverseSeries L m (fun _ ↦ y)

/-- Definitional unfolding of `inverseSeriesTerm`. -/
theorem inverseSeriesTerm_def (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    (m : ℕ) (y : F) : p.inverseSeriesTerm L m y = p.inverseSeries L m (fun _ ↦ y) := rfl

@[simp, grind =]
theorem inverseSeriesTerm_zero (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) (y : F) :
    p.inverseSeriesTerm L 0 y = 0 := by simp [inverseSeriesTerm]

@[simp, grind =]
theorem inverseSeriesTerm_one (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) (y : F) :
    p.inverseSeriesTerm L 1 y = L y := by simp [inverseSeriesTerm]

/-- **Moskow--Schotland recurrence**: for `2 ≤ m` and `y : F`, `p.inverseSeriesTerm L m y` expands
over block counts `2 ≤ n ≤ m` and positive tuple compositions of `m` into `n` parts. -/
theorem inverseSeriesTerm_of_two_le (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {m : ℕ} (hm : 2 ≤ m) (y : F) :
    p.inverseSeriesTerm L m y =
      - ∑ n ∈ Finset.Icc 2 m, ∑ idx ∈ positiveTupleCompositions n m,
          L (p n (fun j ↦ p.inverseSeriesTerm L (idx j) y)) := by
  rw [inverseSeriesTerm_def, inverseSeries_of_two_le p L hm, _root_.neg_apply, _root_.sum_apply]
  congr 1
  refine sum_filter_two_le_length_eq m _ _ fun n c hc ↦ ?_
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    compAlongComposition_apply]
  exact congrArg L (p.congr hc fun i hi1 hi2 ↦ by
    change p.inverseSeries L (c.blocksFun ⟨i, hi1⟩) (fun _ ↦ y) =
      p.inverseSeries L (c.blocksFun (Fin.cast hc.symm ⟨i, hi2⟩)) (fun _ ↦ y)
    rfl)

/-- Explicit quadratic term: `p.inverseSeriesTerm L 2 y = - L (p 2 (fun _ ↦ L y))`. -/
theorem inverseSeriesTerm_two (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) (y : F) :
    p.inverseSeriesTerm L 2 y = - L (p 2 (fun _ ↦ L y)) := by
  rw [inverseSeriesTerm_of_two_le p L le_rfl y]; simp

/-! ### 3. Factorization Through `L` and Formal Composition Identities -/

/-- Precomposition factorization of `inverseSeries`: evaluating `p.inverseSeries L m` at `v` agrees
with `(L.compFormalMultilinearSeries p).inverseSeries id m` at `fun i ↦ L (v i)`. -/
theorem inverseSeries_apply_eq_compFormalMultilinearSeries (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) (m : ℕ) (v : Fin m → F) :
    p.inverseSeries L m v =
      (L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E) m
        (fun i ↦ L (v i)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [inverseSeries_of_two_le _ _ (by omega), inverseSeries_of_two_le _ _ (by omega),
        _root_.neg_apply, _root_.neg_apply, _root_.sum_apply, _root_.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        compAlongComposition_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.compFormalMultilinearSeries_apply]
      exact congrArg L (p.congr rfl fun i hi _ ↦
        ih _ (blocksFun_lt_of_two_le_length hc2 ⟨i, hi⟩) (v ∘ c.embedding ⟨i, hi⟩))

/-- Bundled formal-series form of `inverseSeries_apply_eq_compFormalMultilinearSeries`. -/
theorem inverseSeries_eq_compContinuousLinearMap (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) :
    p.inverseSeries L =
      ((L.compFormalMultilinearSeries p).inverseSeries
        (ContinuousLinearMap.id 𝕜 E)).compContinuousLinearMap L := by
  ext m v; exact inverseSeries_apply_eq_compFormalMultilinearSeries p L m v

/-- Homogeneous term factorization: `p.inverseSeriesTerm L m y` equals the `m`-th `id`-inverse
series term of `L.compFormalMultilinearSeries p` evaluated at `L y`. -/
theorem inverseSeriesTerm_eq_compFormalMultilinearSeries (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) (m : ℕ) (y : F) :
    p.inverseSeriesTerm L m y =
      (L.compFormalMultilinearSeries p).inverseSeriesTerm (ContinuousLinearMap.id 𝕜 E) m (L y) :=
  inverseSeries_apply_eq_compFormalMultilinearSeries p L m (fun _ ↦ y)

private theorem inverseSeries_coe_symm_eq_rightInv (p : FormalMultilinearSeries 𝕜 E F)
    (e : E ≃L[𝕜] F) : p.inverseSeries (e.symm : F →L[𝕜] E) = p.rightInv e 0 := by
  ext1 m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · ext v; simp
    · simp [inverseSeries_one]
    · rw [inverseSeries_of_two_le _ _ (by omega), rightInv_coeff _ _ _ _ (by omega)]
      congr 1; ext v
      simp only [_root_.sum_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
        Function.comp_apply, map_sum, compAlongComposition_apply]
      have hset : (Finset.univ.filter fun c : Composition (k + 2) ↦ 2 ≤ c.length) =
          ({c : Composition (k + 2) | 1 < c.length}.toFinset) := by ext c; simp; omega
      rw [hset]
      refine Finset.sum_congr rfl fun c hc ↦ congrArg e.symm (p.congr rfl fun i hi _ ↦ ?_)
      have hc2 : 2 ≤ c.length := by simp at hc; omega
      simp only [applyComposition]
      rw [ih _ (blocksFun_lt_of_two_le_length hc2 ⟨i, hi⟩)]

/-- Formal right-inverse identity: if `p 0 = 0` and `L` right-inverts `p 1` on `F`, then
`p.comp (p.inverseSeries L) = FormalMultilinearSeries.id 𝕜 F 0`. -/
theorem comp_inverseSeries_of_right_inv (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    (hp0 : p 0 = 0) (hL : ∀ y : F, p 1 (fun _ ↦ L y) = y) :
    p.comp (p.inverseSeries L) = FormalMultilinearSeries.id 𝕜 F 0 := by
  ext m v
  rcases m with _ | _ | k
  · simp [hp0]
  · simp [comp_coeff_one, hL]
  · rw [comp_rightInv_aux1 (by omega : 0 < k + 2), id_apply_of_one_lt _ _ _ (by omega : 1 < k + 2),
      _root_.zero_apply]
    have hset : ({c : Composition (k + 2) | 1 < c.length}.toFinset) =
        Finset.univ.filter (fun c : Composition (k + 2) ↦ 2 ≤ c.length) := by ext c; simp; omega
    rw [hset, inverseSeries_of_two_le p L (by omega)]
    have harg : (fun _ : Fin 1 ↦ (- ∑ c ∈ Finset.univ.filter
        (fun c : Composition (k + 2) ↦ 2 ≤ c.length),
          L.compContinuousMultilinearMap (p.compAlongComposition (p.inverseSeries L) c)) v) =
        fun _ : Fin 1 ↦ L (- ∑ c ∈ Finset.univ.filter
          (fun c : Composition (k + 2) ↦ 2 ≤ c.length),
            p c.length ((p.inverseSeries L).applyComposition c v)) := by
      ext; rw [_root_.neg_apply, _root_.sum_apply, map_neg, map_sum]; rfl
    rw [harg, hL, add_neg_cancel]

/-- Formal left-inverse identity on `E` via `L.compFormalMultilinearSeries p`: if `L` left-inverts
`p 1` on `E`, then the `id`-reversion of `L.compFormalMultilinearSeries p` left-inverts
`L.compFormalMultilinearSeries p`. -/
theorem inverseSeries_id_comp_of_left_inv (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    (hL : ∀ x : E, L (p 1 (fun _ ↦ x)) = x) :
    ((L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E)).comp
        (L.compFormalMultilinearSeries p) = FormalMultilinearSeries.id 𝕜 E 0 := by
  let q := L.compFormalMultilinearSeries p
  have hq1 : q 1 =
      (continuousMultilinearCurryFin1 𝕜 E E).symm (ContinuousLinearEquiv.refl 𝕜 E) := by
    ext v
    rw [show v = fun _ ↦ v 0 from funext fun i ↦ congrArg v (Subsingleton.elim i 0)]
    exact hL (v 0)
  change (q.inverseSeries ((ContinuousLinearEquiv.refl 𝕜 E).symm : E →L[𝕜] E)).comp q = _
  rw [inverseSeries_coe_symm_eq_rightInv, ← leftInv_eq_rightInv q _ 0 hq1, leftInv_comp q _ 0 hq1]

/-- Right-inverse identity when `p 0 = 0` and `p 1` is given by `e : E ≃L[𝕜] F`. -/
theorem comp_inverseSeries_coe_symm (p : FormalMultilinearSeries 𝕜 E F) (e : E ≃L[𝕜] F)
    (hp0 : p 0 = 0) (hp1 : ∀ x : E, p 1 (fun _ ↦ x) = e x) :
    p.comp (p.inverseSeries (e.symm : F →L[𝕜] E)) = FormalMultilinearSeries.id 𝕜 F 0 :=
  comp_inverseSeries_of_right_inv p (e.symm : F →L[𝕜] E) hp0 fun y ↦ by simp [hp1]

/-- Left-inverse identity when `p 1` is given by `e : E ≃L[𝕜] F`. -/
theorem inverseSeries_coe_symm_comp (p : FormalMultilinearSeries 𝕜 E F) (e : E ≃L[𝕜] F)
    (hp1 : ∀ x : E, p 1 (fun _ ↦ x) = e x) :
    (p.inverseSeries (e.symm : F →L[𝕜] E)).comp p = FormalMultilinearSeries.id 𝕜 E 0 := by
  have h1 : p 1 = (continuousMultilinearCurryFin1 𝕜 E F).symm e := by
    ext v
    rw [show v = fun _ ↦ v 0 from funext fun i ↦ congrArg v (Subsingleton.elim i 0), hp1]; rfl
  rw [inverseSeries_coe_symm_eq_rightInv, ← leftInv_eq_rightInv p e 0 h1, leftInv_comp p e 0 h1]

/-- Two-sided formal inverse identity when `p 0 = 0` and `p 1` coincides with `e : E ≃L[𝕜] F`. -/
theorem comp_inverseSeries_and_inverseSeries_comp (p : FormalMultilinearSeries 𝕜 E F)
    (e : E ≃L[𝕜] F) (hp0 : p 0 = 0) (hp1 : ∀ x : E, p 1 (fun _ ↦ x) = e x) :
    p.comp (p.inverseSeries (e.symm : F →L[𝕜] E)) = FormalMultilinearSeries.id 𝕜 F 0 ∧
      (p.inverseSeries (e.symm : F →L[𝕜] E)).comp p = FormalMultilinearSeries.id 𝕜 E 0 :=
  ⟨comp_inverseSeries_coe_symm p e hp0 hp1, inverseSeries_coe_symm_comp p e hp1⟩

end InverseSeries

/-! ### 4. Cauchy Majorants, Moskow--Schotland & Hoskins--Schotland Radii, and Convergence -/

section Majorant

/-- Cauchy majorant sequence for formal multilinear reversion under geometric bounds
`‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1)` (`n ≥ 2`). -/
noncomputable def reversionMajorant (C M : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    let a : ℕ → ℝ := fun k ↦ if k < m + 2 then reversionMajorant C M k else 0;
    ∑ n ∈ Finset.Icc 2 (m + 2),
      C * M ^ (n - 1) * ∑ idx ∈ positiveTupleCompositions n (m + 2), ∏ j, a (idx j)

@[simp, grind =]
theorem reversionMajorant_zero (C M : ℝ) : reversionMajorant C M 0 = 0 := by rw [reversionMajorant]

@[simp, grind =]
theorem reversionMajorant_one (C M : ℝ) : reversionMajorant C M 1 = 1 := by rw [reversionMajorant]

/-- Degreewise recurrence of `reversionMajorant C M` for `2 ≤ m`. -/
theorem reversionMajorant_of_two_le (C M : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    reversionMajorant C M m =
      ∑ n ∈ Finset.Icc 2 m, C * M ^ (n - 1) *
        ∑ idx ∈ positiveTupleCompositions n m, ∏ j, reversionMajorant C M (idx j) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [reversionMajorant]
  refine Finset.sum_congr rfl fun n hn ↦ congrArg (C * M ^ (n - 1) * ·)
    (Finset.sum_congr rfl fun idx hidx ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
  simp [apply_lt_of_mem_positiveTupleCompositions (Finset.mem_Icc.mp hn).1 hidx j]

/-- Explicit quadratic Cauchy majorant coefficient: `reversionMajorant C M 2 = C * M`. -/
theorem reversionMajorant_two (C M : ℝ) : reversionMajorant C M 2 = C * M := by
  rw [reversionMajorant_of_two_le C M le_rfl]; simp

/-- Composition-indexed expansion of `reversionMajorant C M m` for `2 ≤ m`. -/
theorem reversionMajorant_eq_sum_composition (C M : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    reversionMajorant C M m =
      ∑ c ∈ Finset.univ.filter (fun c : Composition m ↦ 2 ≤ c.length),
        C * M ^ (c.length - 1) * ∏ i, reversionMajorant C M (c.blocksFun i) := by
  rw [reversionMajorant_of_two_le C M hm]; simp_rw [Finset.mul_sum]; symm
  refine sum_filter_two_le_length_eq m _ _ fun n c hc ↦ ?_
  subst hc; rfl

/-- Nonnegativity of `reversionMajorant C M m` for `0 ≤ C` and `0 ≤ M`. -/
theorem reversionMajorant_nonneg {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (m : ℕ) :
    0 ≤ reversionMajorant C M m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [reversionMajorant_of_two_le C M (by omega)]
      refine Finset.sum_nonneg fun n hn ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun idx hidx ↦ Finset.prod_nonneg fun j _ ↦
          ih _ (apply_lt_of_mem_positiveTupleCompositions (Finset.mem_Icc.mp hn).1 hidx j))

private theorem sum_Icc_two_reversionMajorant_mul_pow (C M r : ℝ) (L : ℕ) :
    ∑ m ∈ Finset.Icc 2 L, reversionMajorant C M m * r ^ m =
      ∑ n ∈ Finset.Icc 2 L, C * M ^ (n - 1) *
        ∑ m ∈ Finset.Icc n L, ∑ idx ∈ positiveTupleCompositions n m,
          ∏ j, (reversionMajorant C M (idx j) * r ^ (idx j)) := by
  calc
    ∑ m ∈ Finset.Icc 2 L, reversionMajorant C M m * r ^ m
      = ∑ p ∈ (Finset.Icc 2 L).sigma (fun m ↦ Finset.Icc 2 m),
          C * M ^ (p.2 - 1) * ∑ idx ∈ positiveTupleCompositions p.2 p.1,
            ∏ j, (reversionMajorant C M (idx j) * r ^ (idx j)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [reversionMajorant_of_two_le C M (Finset.mem_Icc.mp hm).1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          (mem_positiveTupleCompositions.mp hidx).2]
    _ = ∑ q ∈ (Finset.Icc 2 L).sigma (fun n ↦ Finset.Icc n L),
          C * M ^ (q.1 - 1) * ∑ idx ∈ positiveTupleCompositions q.1 q.2,
            ∏ j, (reversionMajorant C M (idx j) * r ^ (idx j)) :=
        Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by injection h with h1 h2; subst h1 h2; rfl)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩,
            by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega, rfl⟩)
          (fun _ _ ↦ rfl)
    _ = _ := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp
        rw [Finset.mul_sum]

/-- The sharp **Moskow--Schotland convergence radius**
`(2 * C + 1 - 2 * Real.sqrt (C ^ 2 + C)) / M` for the inverse Born majorant series. -/
noncomputable def moskowSchotlandRadius (C M : ℝ) : ℝ :=
  (2 * C + 1 - 2 * Real.sqrt (C ^ 2 + C)) / M

/-- Definitional unfolding of `moskowSchotlandRadius`. -/
theorem moskowSchotlandRadius_def (C M : ℝ) :
    moskowSchotlandRadius C M = (2 * C + 1 - 2 * Real.sqrt (C ^ 2 + C)) / M := rfl

/-- The **Hoskins--Schotland convergence radius**
`(Real.sqrt (16 * C ^ 2 + 1) - 4 * C) / (2 * M)`. -/
noncomputable def hoskinsSchotlandRadius (C M : ℝ) : ℝ :=
  (Real.sqrt (16 * C ^ 2 + 1) - 4 * C) / (2 * M)

/-- Definitional unfolding of `hoskinsSchotlandRadius`. -/
theorem hoskinsSchotlandRadius_def (C M : ℝ) :
    hoskinsSchotlandRadius C M = (Real.sqrt (16 * C ^ 2 + 1) - 4 * C) / (2 * M) := rfl

/-- Strict positivity of `hoskinsSchotlandRadius C M` for `0 ≤ C` and `0 < M`. -/
theorem hoskinsSchotlandRadius_pos {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) :
    0 < hoskinsSchotlandRadius C M := by
  rw [hoskinsSchotlandRadius_def]
  have hlt : 4 * C < Real.sqrt (16 * C ^ 2 + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact div_pos (sub_pos.mpr hlt) (by positivity)

/-- Strict inequality `hoskinsSchotlandRadius C M < moskowSchotlandRadius C M` for all `0 ≤ C` and
`0 < M`. -/
theorem hoskinsSchotlandRadius_lt_moskowSchotlandRadius {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) :
    hoskinsSchotlandRadius C M < moskowSchotlandRadius C M := by
  rw [hoskinsSchotlandRadius_def, moskowSchotlandRadius_def,
    div_lt_iff₀ (by positivity : 0 < 2 * M),
    show (2 * C + 1 - 2 * Real.sqrt (C ^ 2 + C)) / M * (2 * M) =
      2 * (2 * C + 1 - 2 * Real.sqrt (C ^ 2 + C)) by field_simp [hM.ne']]
  set s₁ := Real.sqrt (16 * C ^ 2 + 1)
  set s₂ := Real.sqrt (C ^ 2 + C)
  have hs₁_sq : s₁ ^ 2 = 16 * C ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = C ^ 2 + C := Real.sq_sqrt (by positivity)
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hprod : 8 * s₁ * s₂ < 32 * C ^ 2 + 16 * C + 3 := by
    nlinarith [sq_nonneg C, hs₁_sq, hs₂_sq, mul_nonneg hs₁_nn hs₂_nn]
  nlinarith [hs₁_sq, hs₂_sq, hprod, hs₁_nn, hs₂_nn]

/-- Strict positivity of `moskowSchotlandRadius C M` for `0 ≤ C` and `0 < M`. -/
theorem moskowSchotlandRadius_pos {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) :
    0 < moskowSchotlandRadius C M :=
  (hoskinsSchotlandRadius_pos hC hM).trans (hoskinsSchotlandRadius_lt_moskowSchotlandRadius hC hM)

private theorem sum_reversionMajorant_mul_pow_succ_le {C M r : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (N + 1), reversionMajorant C M m * r ^ m ≤ r + ∑ n ∈ Finset.Icc 2 (N + 1),
      C * M ^ (n - 1) * (∑ k ∈ Finset.Icc 1 N, reversionMajorant C M k * r ^ k) ^ n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by ext m; simp; omega
    rw [hsplit, Finset.sum_insert (by simp), reversionMajorant_one, one_mul, pow_one,
      sum_Icc_two_reversionMajorant_mul_pow]
    gcongr with n hn
    have hdisj : (Finset.Icc n (N + 1) : Set ℕ).PairwiseDisjoint (positiveTupleCompositions n) :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne
        ((mem_positiveTupleCompositions.mp h₁).2.symm.trans (mem_positiveTupleCompositions.mp h₂).2)
    rw [← Finset.sum_biUnion hdisj, Finset.sum_pow']
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun idx hidx ↦ ?_) fun _ _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ mul_nonneg (reversionMajorant_nonneg hC hM _) (by positivity)
    rcases Finset.mem_biUnion.mp hidx with ⟨m, hm, hidx_m⟩
    refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr
      ⟨(mem_positiveTupleCompositions.mp hidx_m).1 j, ?_⟩
    have := apply_le_sub_of_mem_positiveTupleCompositions hidx_m j
    have := (Finset.mem_Icc.mp hm).2; have := (Finset.mem_Icc.mp hn).1; omega

private theorem moskowSchotlandRadius_eq_critical_value {C M : ℝ} (hC : 0 < C) (hM : 0 < M) :
    let g₀ := (1 - Real.sqrt (C / (C + 1))) / M
    moskowSchotlandRadius C M = g₀ - C * M * g₀ ^ 2 / (1 - M * g₀) := by
  intro g₀
  set u := Real.sqrt (C / (C + 1))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hCu : (C + 1) * u ^ 2 = C := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
  have hCu_sqrt : (C + 1) * u = Real.sqrt (C ^ 2 + C) := by
    rw [show C + 1 = Real.sqrt ((C + 1) ^ 2) from (Real.sqrt_sq (by positivity)).symm,
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [show (C + 1 : ℝ) ≠ 0 by positivity]
  have hdenom : 1 - M * g₀ = u := by
    have : M * g₀ = 1 - u := by change M * ((1 - u) / M) = 1 - u; field_simp [hM.ne']
    linarith
  rw [moskowSchotlandRadius_def, hdenom,
    show g₀ - C * M * g₀ ^ 2 / u = ((1 - u) * u - C * (1 - u) ^ 2) / (M * u) by
      change (1 - u) / M - C * M * ((1 - u) / M) ^ 2 / u = _; field_simp [hM.ne', hu_pos.ne'],
    show (1 - u) * u - C * (1 - u) ^ 2 = (2 * C + 1 - 2 * ((C + 1) * u)) * u by nlinarith [hCu],
    hCu_sqrt]
  field_simp [hM.ne', hu_pos.ne']

/-- **Finite-sum majorant domination**: for all `0 ≤ C`, `0 < M`, and `N : ℕ`, the partial sum of
`reversionMajorant C M m * moskowSchotlandRadius C M ^ m` over `1 ≤ m ≤ N` is bounded uniformly by
`(1 - Real.sqrt (C / (C + 1))) / M`. -/
theorem sum_reversionMajorant_mul_moskowSchotlandRadius_pow_le {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, reversionMajorant C M m * moskowSchotlandRadius C M ^ m ≤
      (1 - Real.sqrt (C / (C + 1))) / M := by
  set g₀ := (1 - Real.sqrt (C / (C + 1))) / M
  have hc_lt : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hu_lt : Real.sqrt (C / (C + 1)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by positivity) hc_lt
  have hg₀_pos : 0 < g₀ := div_pos (by linarith) hM
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · rcases N with _ | N
    · simp [hg₀_pos.le]
    · have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by ext m; simp; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hzero : ∑ m ∈ Finset.Icc 2 (N + 1),
          reversionMajorant 0 M m * moskowSchotlandRadius 0 M ^ m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [reversionMajorant_of_two_le 0 M (Finset.mem_Icc.mp hm).1]; simp
      rw [hzero, add_zero]; simp [moskowSchotlandRadius_def, g₀]
  · set R := moskowSchotlandRadius C M
    have hR_pos : 0 < R := moskowSchotlandRadius_pos hC hM
    have hR_eq := moskowSchotlandRadius_eq_critical_value hCpos hM
    have hMg₀ : M * g₀ = 1 - Real.sqrt (C / (C + 1)) := by dsimp [g₀]; field_simp [hM.ne']
    have hMg₀_nn : 0 ≤ M * g₀ := by positivity
    have hMg₀_lt : M * g₀ < 1 := by
      rw [hMg₀]; linarith [Real.sqrt_pos.mpr (show 0 < C / (C + 1) by positivity)]
    induction N with
    | zero => simp [hg₀_pos.le]
    | succ N ih =>
      have hS_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, reversionMajorant C M k * R ^ k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (reversionMajorant_nonneg hC hM.le k) (by positivity)
      calc
        ∑ m ∈ Finset.Icc 1 (N + 1), reversionMajorant C M m * R ^ m
          ≤ R + ∑ n ∈ Finset.Icc 2 (N + 1),
              C * M ^ (n - 1) * (∑ k ∈ Finset.Icc 1 N, reversionMajorant C M k * R ^ k) ^ n :=
            sum_reversionMajorant_mul_pow_succ_le hC hM.le hR_pos.le N
        _ ≤ R + ∑ n ∈ Finset.Icc 2 (N + 1), C * M ^ (n - 1) * g₀ ^ n := by gcongr
        _ = R + C * M * g₀ ^ 2 * ∑ j ∈ Finset.range N, (M * g₀) ^ j := by
            rw [sum_Icc_two_eq_range, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show j + 2 - 1 = j + 1 by omega, pow_succ, pow_add, mul_pow]; ring
        _ ≤ R + C * M * g₀ ^ 2 / (1 - M * g₀) := by
            rw [div_eq_mul_inv]; gcongr
            exact (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
              (summable_geometric_of_lt_one hMg₀_nn hMg₀_lt)).trans_eq
              (tsum_geometric_of_lt_one hMg₀_nn hMg₀_lt)
        _ = g₀ := by linarith [hR_eq]

private theorem sum_range_reversionMajorant_le {C M r : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr : r ≤ moskowSchotlandRadius C M) (N : ℕ) :
    ∑ m ∈ Finset.range N, reversionMajorant C M (m + 1) * r ^ (m + 1) ≤
      (1 - Real.sqrt (C / (C + 1))) / M := by
  rw [sum_range_succ_eq_Icc (fun k ↦ reversionMajorant C M k * r ^ k)]
  exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr k)
    (reversionMajorant_nonneg hC hM.le k)).trans
    (sum_reversionMajorant_mul_moskowSchotlandRadius_pow_le hC hM N)

/-- Summability of `reversionMajorant C M (m + 1) * r ^ (m + 1)` for every
`0 ≤ r ≤ moskowSchotlandRadius C M`. -/
theorem summable_reversionMajorant_mul_pow {C M r : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr : r ≤ moskowSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ reversionMajorant C M (m + 1) * r ^ (m + 1)) :=
  summable_of_sum_range_le
    (fun _ ↦ mul_nonneg (reversionMajorant_nonneg hC hM.le _) (by positivity))
    (sum_range_reversionMajorant_le hC hM hr0 hr)

/-- Total sum bound for `reversionMajorant C M (m + 1) * r ^ (m + 1)` when
`0 ≤ r ≤ moskowSchotlandRadius C M`. -/
theorem tsum_reversionMajorant_mul_pow_le {C M r : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr : r ≤ moskowSchotlandRadius C M) :
    (∑' m : ℕ, reversionMajorant C M (m + 1) * r ^ (m + 1)) ≤
      (1 - Real.sqrt (C / (C + 1))) / M :=
  Real.tsum_le_of_sum_range_le
    (fun _ ↦ mul_nonneg (reversionMajorant_nonneg hC hM.le _) (by positivity))
    (sum_range_reversionMajorant_le hC hM hr0 hr)

/-- Geometric tail bound for the Cauchy reversion majorant series at any
`0 ≤ r ≤ moskowSchotlandRadius C M`. -/
theorem tsum_reversionMajorant_tail_le {C M r : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr : r ≤ moskowSchotlandRadius C M) (N : ℕ) :
    (∑' k : ℕ, reversionMajorant C M (N + 1 + k) * r ^ (N + 1 + k)) ≤
      ((1 - Real.sqrt (C / (C + 1))) / M) * (r / moskowSchotlandRadius C M) ^ (N + 1) := by
  set R := moskowSchotlandRadius C M
  have hR_pos : 0 < R := moskowSchotlandRadius_pos hC hM
  have hsumR := summable_reversionMajorant_mul_pow hC hM hR_pos.le le_rfl
  have hidx_eq : ∀ k : ℕ, k + N + 1 = N + 1 + k := fun _ ↦ by omega
  have hsumR_s : Summable (fun k : ℕ ↦ reversionMajorant C M (N + 1 + k) * R ^ (N + 1 + k)) :=
    ((_root_.summable_nat_add_iff N).mpr hsumR).congr fun k ↦ by rw [hidx_eq k]
  have hsumr_s : Summable (fun k : ℕ ↦ reversionMajorant C M (N + 1 + k) * r ^ (N + 1 + k)) :=
    ((_root_.summable_nat_add_iff N).mpr
      (summable_reversionMajorant_mul_pow hC hM hr0 hr)).congr fun k ↦ by rw [hidx_eq k]
  calc
    (∑' k : ℕ, reversionMajorant C M (N + 1 + k) * r ^ (N + 1 + k))
      ≤ ∑' k : ℕ, reversionMajorant C M (N + 1 + k) * R ^ (N + 1 + k) * (r / R) ^ (N + 1) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hsumr_s (hsumR_s.mul_right _)
        rw [show r ^ (N + 1 + k) = R ^ (N + 1 + k) * (r / R) ^ (N + 1 + k) by
          rw [← mul_pow, mul_div_cancel₀ _ hR_pos.ne'], ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (div_nonneg hr0 hR_pos.le) ((div_le_one hR_pos).mpr hr) (by omega))
          (mul_nonneg (reversionMajorant_nonneg hC hM.le _) (by positivity))
    _ = (∑' k : ℕ, reversionMajorant C M (N + 1 + k) * R ^ (N + 1 + k)) * (r / R) ^ (N + 1) :=
        tsum_mul_right
    _ ≤ ((1 - Real.sqrt (C / (C + 1))) / M) * (r / R) ^ (N + 1) := by
        gcongr
        have hdecomp := hsumR.sum_add_tsum_nat_add N
        have hnn : 0 ≤ ∑ i ∈ Finset.range N, reversionMajorant C M (i + 1) * R ^ (i + 1) :=
          Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (reversionMajorant_nonneg hC hM.le _) (by positivity)
        have hshift : (∑' k : ℕ, reversionMajorant C M (N + 1 + k) * R ^ (N + 1 + k)) =
            ∑' i : ℕ, reversionMajorant C M (i + N + 1) * R ^ (i + N + 1) :=
          tsum_congr fun k ↦ by rw [hidx_eq k]
        linarith [tsum_reversionMajorant_mul_pow_le hC hM hR_pos.le le_rfl]

end Majorant

section BanachConvergence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Operator-norm majorant estimate: if `‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1)`
for `2 ≤ n` (`0 ≤ C`, `0 ≤ M`), then
`‖(L.compFormalMultilinearSeries p).inverseSeries id m‖ ≤ reversionMajorant C M m`. -/
theorem norm_inverseSeries_compFormalMultilinearSeries_le (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1)) (m : ℕ) :
    ‖(L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E) m‖ ≤
      reversionMajorant C M m := by
  let q := L.compFormalMultilinearSeries p
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp
    · rw [inverseSeries_one, reversionMajorant_one, LinearIsometryEquiv.norm_map]
      exact ContinuousLinearMap.norm_id_le
    · rw [inverseSeries_of_two_le q _ (by omega), norm_neg,
        reversionMajorant_eq_sum_composition C M (by omega)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc ↦ ?_)
      have hc2 : 2 ≤ c.length := (Finset.mem_filter.mp hc).2
      have hid : (ContinuousLinearMap.id 𝕜 E).compContinuousMultilinearMap
          (q.compAlongComposition (q.inverseSeries (ContinuousLinearMap.id 𝕜 E)) c) =
            q.compAlongComposition (q.inverseSeries (ContinuousLinearMap.id 𝕜 E)) c := by ext; rfl
      rw [hid]
      refine (q.compAlongComposition_norm _ c).trans (mul_le_mul (hq c.length hc2) ?_
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
      gcongr with i; exact ih _ (blocksFun_lt_of_two_le_length hc2 i)

/-- Homogeneous inverse Born term estimate: under
`‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1)` (`2 ≤ n`), every degree-`m` homogeneous
term satisfies `‖p.inverseSeriesTerm L m y‖ ≤ reversionMajorant C M m * ‖L y‖ ^ m`. -/
theorem norm_inverseSeriesTerm_le (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    (m : ℕ) (y : F) :
    ‖p.inverseSeriesTerm L m y‖ ≤ reversionMajorant C M m * ‖L y‖ ^ m := by
  rw [inverseSeriesTerm_eq_compFormalMultilinearSeries, inverseSeriesTerm_def]
  exact ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp)).trans
    (mul_le_mul_of_nonneg_right
      (norm_inverseSeries_compFormalMultilinearSeries_le p L hC hM hq m) (by positivity))

/-- Lower bound on the convergence radius of
`(L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E)` by
`ENNReal.ofReal (moskowSchotlandRadius C M)`. -/
theorem le_radius_inverseSeries_compFormalMultilinearSeries (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1)) :
    ENNReal.ofReal (moskowSchotlandRadius C M) ≤
      ((L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E)).radius := by
  have hR_pos := moskowSchotlandRadius_pos hC hM
  let r : ℝ≥0 := ⟨moskowSchotlandRadius C M, hR_pos.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hR_pos.le]
  refine FormalMultilinearSeries.le_radius_of_bound _ ((1 - Real.sqrt (C / (C + 1))) / M)
    (r := r) fun m ↦ ?_
  rcases m with _ | m
  · simp only [inverseSeries_zero, norm_zero, zero_mul]
    have hc_lt : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hu_lt : Real.sqrt (C / (C + 1)) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by positivity) hc_lt
    exact div_nonneg (by linarith) hM.le
  · exact (mul_le_mul_of_nonneg_right
      (norm_inverseSeries_compFormalMultilinearSeries_le p L hC hM.le hq (m + 1))
      (by positivity)).trans ((Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (reversionMajorant_nonneg hC hM.le k) (by positivity))
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans
        (sum_reversionMajorant_mul_moskowSchotlandRadius_pow_le hC hM (m + 1)))

/-- Absolute norm summability of `p.inverseSeriesTerm L (m + 1) y` whenever
`‖L y‖ ≤ moskowSchotlandRadius C M`. -/
theorem summable_norm_inverseSeriesTerm_of_le_moskowSchotlandRadius
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    {y : F} (hy : ‖L y‖ ≤ moskowSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ ‖p.inverseSeriesTerm L (m + 1) y‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_inverseSeriesTerm_le p L hC hM.le hq (m + 1) y)
    (summable_reversionMajorant_mul_pow hC hM (norm_nonneg _) hy)

/-- Absolute norm summability of `p.inverseSeriesTerm L (m + 1) y` whenever
`‖L y‖ < hoskinsSchotlandRadius C M`. -/
theorem summable_norm_inverseSeriesTerm_of_lt_hoskinsSchotlandRadius
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    {y : F} (hy : ‖L y‖ < hoskinsSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ ‖p.inverseSeriesTerm L (m + 1) y‖) :=
  summable_norm_inverseSeriesTerm_of_le_moskowSchotlandRadius p L hC hM hq
    (hy.trans (hoskinsSchotlandRadius_lt_moskowSchotlandRadius hC hM)).le

/-- Forward-operator geometric bound reduction: if `‖p n‖ ≤ ν * M ^ n` for `2 ≤ n` and
`‖L‖ * ν * M ≤ C` (`0 < M`), then `‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1)`. -/
theorem norm_compFormalMultilinearSeries_le_of_mul_pow_le (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) {ν M C : ℝ} (hM : 0 < M)
    (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n) (hC : ‖L‖ * ν * M ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1) := by
  calc
    ‖(L.compFormalMultilinearSeries p) n‖ ≤ ‖L‖ * ‖p n‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le L (p n)
    _ ≤ ‖L‖ * (ν * M ^ n) := mul_le_mul_of_nonneg_left (hp n hn) (norm_nonneg L)
    _ = (‖L‖ * ν * M) * M ^ (n - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ']; ring
    _ ≤ C * M ^ (n - 1) := mul_le_mul_of_nonneg_right hC (pow_nonneg hM.le _)

/-- Norm summability of `p.inverseSeriesTerm L (m + 1) y` from forward-operator geometric bounds
`‖p n‖ ≤ ν * M ^ n` (`n ≥ 2`). -/
theorem summable_norm_inverseSeriesTerm_of_forward_bound (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) {ν M C : ℝ} (hν : 0 ≤ ν) (hM : 0 < M)
    (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n) (hC : ‖L‖ * ν * M ≤ C)
    {y : F} (hy : ‖L y‖ ≤ moskowSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ ‖p.inverseSeriesTerm L (m + 1) y‖) :=
  summable_norm_inverseSeriesTerm_of_le_moskowSchotlandRadius p L
    ((mul_nonneg (mul_nonneg (norm_nonneg L) hν) hM.le).trans hC) hM
    (fun _ hn ↦ norm_compFormalMultilinearSeries_le_of_mul_pow_le p L hM hp hC hn) hy

/-- Forward series norm summability on `‖x‖ < 1 / M` under `‖p n‖ ≤ ν * M ^ n` (`2 ≤ n`). -/
theorem summable_norm_forward_of_norm_lt_inv (p : FormalMultilinearSeries 𝕜 E F)
    {ν M : ℝ} (hM : 0 < M) (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n) {x : E} (hx : ‖x‖ < 1 / M) :
    Summable (fun n : ℕ ↦ ‖p (n + 1) (fun _ ↦ x)‖) := by
  rw [← _root_.summable_nat_add_iff 1]
  have hMx : M * ‖x‖ < 1 := by rwa [lt_div_iff₀ hM, mul_comm] at hx
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hMx).mul_left (ν * (M * ‖x‖) ^ 2))
  calc
    ‖p (n + 1 + 1) (fun _ ↦ x)‖ ≤ ‖p (n + 2)‖ * ‖x‖ ^ (n + 2) := by
      simpa using ContinuousMultilinearMap.le_opNorm (p (n + 2)) (fun _ ↦ x)
    _ ≤ (ν * M ^ (n + 2)) * ‖x‖ ^ (n + 2) :=
      mul_le_mul_of_nonneg_right (hp (n + 2) (by omega)) (by positivity)
    _ = ν * (M * ‖x‖) ^ 2 * (M * ‖x‖) ^ n := by rw [pow_add, pow_add, mul_pow, mul_pow]; ring

private theorem sum_Ico_norm_comp_le (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {C M : ℝ} (hC0 : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    (hL : ∀ x : E, L (p 1 (fun _ ↦ x)) = x) {x : E} (hxM : ‖x‖ < 1 / M) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, ‖(L.compFormalMultilinearSeries p).removeZero k‖ * ‖x‖ ^ k ≤
      ‖x‖ + C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) := by
  let q := (L.compFormalMultilinearSeries p).removeZero
  have hMx : M * ‖x‖ < 1 := by rwa [lt_div_iff₀ hM, mul_comm] at hxM
  have h1Mx : 0 < 1 - M * ‖x‖ := by linarith
  rcases le_or_gt N 1 with hN1 | hN1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hN1, Nat.Ico_succ_singleton,
      Finset.sum_singleton, pow_one]
    have hq1 : ‖q 1‖ ≤ 1 := ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ by
      have hv : q 1 v = v 0 := by
        change L (p 1 v) = v 0
        rw [show v = fun _ ↦ v 0 from funext fun i ↦ congrArg v (Subsingleton.elim i 0)]
        exact hL (v 0)
      simp [hv]
    have htail : ∑ k ∈ Finset.Ico 2 N, ‖q k‖ * ‖x‖ ^ k ≤ C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) := by
      calc
        ∑ k ∈ Finset.Ico 2 N, ‖q k‖ * ‖x‖ ^ k
          ≤ ∑ k ∈ Finset.Ico 2 N, (C * M ^ (k - 1)) * ‖x‖ ^ k :=
            Finset.sum_le_sum fun k hk ↦ by
              rw [show q k = (L.compFormalMultilinearSeries p) k from
                removeZero_of_pos _ (by have := (Finset.mem_Ico.mp hk).1; omega)]
              exact mul_le_mul_of_nonneg_right (hq k (Finset.mem_Ico.mp hk).1) (by positivity)
        _ = C * M * ‖x‖ ^ 2 * ∑ j ∈ Finset.range (N - 2), (M * ‖x‖) ^ j := by
            rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show 2 + j - 1 = j + 1 by omega, add_comm 2 j, pow_succ, pow_add, mul_pow]; ring
        _ ≤ C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) := by
            rw [div_eq_mul_inv]; gcongr
            exact (Summable.sum_le_tsum (Finset.range (N - 2)) (fun _ _ ↦ by positivity)
              (summable_geometric_of_lt_one (by positivity) hMx)).trans_eq
              (tsum_geometric_of_lt_one (by positivity) hMx)
    nlinarith [norm_nonneg x]

private theorem summable_compAlongComposition_of_left_inv (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) {C M : ℝ} (hC0 : 0 ≤ C) (hM : 0 < M)
    (hq_bound : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    (hL : ∀ x : E, L (p 1 (fun _ ↦ x)) = x) {x : E} (hxM : ‖x‖ < 1 / M)
    (hxR : ‖x‖ + C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) ≤ moskowSchotlandRadius C M) :
    Summable (fun i : Σ m : ℕ, Composition m ↦
      ‖((L.compFormalMultilinearSeries p).inverseSeries
        (ContinuousLinearMap.id 𝕜 E)).compAlongComposition
          (L.compFormalMultilinearSeries p).removeZero i.2 (fun _ ↦ x)‖) := by
  let q := (L.compFormalMultilinearSeries p).removeZero
  let R := (L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E)
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (1 - Real.sqrt (C / (C + 1))) / M) fun s ↦ ?_
  obtain ⟨N, hsN, hN1⟩ := ((compPartialSumTarget_tendsto_atTop.eventually
    (eventually_ge_atTop s)).and (eventually_ge_atTop 1)).exists
  calc
    ∑ i ∈ s, ‖R.compAlongComposition q i.2 (fun _ ↦ x)‖
      ≤ ∑ i ∈ compPartialSumTarget 0 N N,
          (‖R i.2.length‖ * ∏ j, ‖q (i.2.blocksFun j)‖) * ‖x‖ ^ i.1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsN fun _ _ _ ↦ norm_nonneg _).trans
          (Finset.sum_le_sum fun i _ ↦
            ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp)).trans
              (mul_le_mul_of_nonneg_right (R.compAlongComposition_norm q i.2) (by positivity)))
    _ = ∑ e ∈ compPartialSumSource 0 N N,
          ‖R e.1‖ * ∏ j : Fin e.1, (‖q (e.2 j)‖ * ‖x‖ ^ (e.2 j)) := by
        symm; refine compChangeOfVariables_sum 0 N N _ _ ?_
        rintro ⟨k, f⟩ hf
        have hlen := compChangeOfVariables_length 0 N N hf
        have hpow : ‖x‖ ^ (compChangeOfVariables 0 N N ⟨k, f⟩ hf).1 = ∏ j, ‖x‖ ^ f j := by
          rw [show (compChangeOfVariables 0 N N ⟨k, f⟩ hf).1 = ∑ j, f j from rfl,
            Finset.prod_pow_eq_pow_sum]
        rw [hpow, mul_assoc]; congr 1
        · exact congrArg (fun m ↦ ‖R m‖) hlen.symm
        · rw [Finset.prod_mul_distrib]; congr 1
          exact (((Fin.castOrderIso hlen.symm).toEquiv.prod_comp
            (fun j ↦ ‖q ((compChangeOfVariables 0 N N ⟨k, f⟩ hf).2.blocksFun j)‖)).symm.trans
            (Finset.prod_congr rfl fun j _ ↦
              congrArg (fun m ↦ ‖q m‖) (compChangeOfVariables_blocksFun 0 N N hf j))).symm
    _ = ∑ k ∈ Finset.Ico 1 N, ‖R k‖ * (∑ m ∈ Finset.Ico 1 N, ‖q m‖ * ‖x‖ ^ m) ^ k := by
        rw [compPartialSumSource, ← Finset.sum_sigma' (Finset.Ico 0 N)
          (fun n ↦ Fintype.piFinset fun _ : Fin n ↦ Finset.Ico 1 N)
          (fun k f ↦ ‖R k‖ * ∏ j : Fin k, (‖q (f j)‖ * ‖x‖ ^ (f j))),
          ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) hN1]
        simp [R, Finset.sum_pow', Finset.mul_sum]
    _ ≤ (1 - Real.sqrt (C / (C + 1))) / M :=
        ((Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun _ _ _ ↦
          mul_nonneg (norm_nonneg _)
            (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)).trans
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul
            (norm_inverseSeries_compFormalMultilinearSeries_le p L hC0 hM.le hq_bound k)
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              ((sum_Ico_norm_comp_le p L hC0 hM hq_bound hL hxM N).trans hxR) k)
            (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
            (reversionMajorant_nonneg hC0 hM.le k))).trans
          (sum_reversionMajorant_mul_moskowSchotlandRadius_pow_le hC0 hM N)

section CompleteTarget

variable [CompleteSpace E]

/-- Banach-space summability of `p.inverseSeriesTerm L (m + 1) y` whenever
`‖L y‖ ≤ moskowSchotlandRadius C M`. -/
theorem summable_inverseSeriesTerm_of_le_moskowSchotlandRadius
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    {y : F} (hy : ‖L y‖ ≤ moskowSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ p.inverseSeriesTerm L (m + 1) y) :=
  (summable_norm_inverseSeriesTerm_of_le_moskowSchotlandRadius p L hC hM hq hy).of_norm

/-- Banach-space summability of `p.inverseSeriesTerm L (m + 1) y` whenever
`‖L y‖ < hoskinsSchotlandRadius C M`. -/
theorem summable_inverseSeriesTerm_of_lt_hoskinsSchotlandRadius
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    {y : F} (hy : ‖L y‖ < hoskinsSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ p.inverseSeriesTerm L (m + 1) y) :=
  (summable_norm_inverseSeriesTerm_of_lt_hoskinsSchotlandRadius p L hC hM hq hy).of_norm

/-- Geometric truncation estimate for the Banach-space inverse Born series after `N` terms when
`‖L y‖ ≤ moskowSchotlandRadius C M`. -/
theorem norm_tsum_sub_sum_inverseSeriesTerm_le
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    {y : F} (hy : ‖L y‖ ≤ moskowSchotlandRadius C M) (N : ℕ) :
    ‖(∑' m : ℕ, p.inverseSeriesTerm L (m + 1) y) -
        ∑ m ∈ Finset.range N, p.inverseSeriesTerm L (m + 1) y‖ ≤
      ((1 - Real.sqrt (C / (C + 1))) / M) * (‖L y‖ / moskowSchotlandRadius C M) ^ (N + 1) := by
  have hsum := summable_inverseSeriesTerm_of_le_moskowSchotlandRadius p L hC hM hq hy
  have hsum_norm := summable_norm_inverseSeriesTerm_of_le_moskowSchotlandRadius p L hC hM hq hy
  rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hsn : Summable (fun k : ℕ ↦ ‖p.inverseSeriesTerm L (k + N + 1) y‖) :=
    (_root_.summable_nat_add_iff N).mpr hsum_norm
  have hsm : Summable (fun k : ℕ ↦ reversionMajorant C M (N + 1 + k) * ‖L y‖ ^ (N + 1 + k)) :=
    ((_root_.summable_nat_add_iff N).mpr
      (summable_reversionMajorant_mul_pow hC hM (norm_nonneg _) hy)).congr
      fun k ↦ by rw [show k + N + 1 = N + 1 + k by omega]
  exact (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum (fun k ↦ by
    simpa [show k + N + 1 = N + 1 + k by omega] using
      norm_inverseSeriesTerm_le p L hC hM.le hq (N + 1 + k) y) hsn hsm).trans
    (tsum_reversionMajorant_tail_le hC hM (norm_nonneg _) hy N))

/-- Norm bound on the full inverse Born series sum when `‖L y‖ ≤ moskowSchotlandRadius C M`. -/
theorem norm_tsum_inverseSeriesTerm_le
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hq : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1))
    {y : F} (hy : ‖L y‖ ≤ moskowSchotlandRadius C M) :
    ‖∑' m : ℕ, p.inverseSeriesTerm L (m + 1) y‖ ≤
      ((1 - Real.sqrt (C / (C + 1))) / M) * (‖L y‖ / moskowSchotlandRadius C M) := by
  simpa using norm_tsum_sub_sum_inverseSeriesTerm_le p L hC hM hq hy 0

/-- Banach-space summability of `p.inverseSeriesTerm L (m + 1) y` under forward-operator geometric
bounds `‖p n‖ ≤ ν * M ^ n` (`n ≥ 2`) and `‖L y‖ ≤ moskowSchotlandRadius C M`. -/
theorem summable_inverseSeriesTerm_of_forward_bound (p : FormalMultilinearSeries 𝕜 E F)
    (L : F →L[𝕜] E) {ν M C : ℝ} (hν : 0 ≤ ν) (hM : 0 < M)
    (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n) (hC : ‖L‖ * ν * M ≤ C)
    {y : F} (hy : ‖L y‖ ≤ moskowSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ p.inverseSeriesTerm L (m + 1) y) :=
  (summable_norm_inverseSeriesTerm_of_forward_bound p L hν hM hp hC hy).of_norm

/-- Banach-space summability of `p.inverseSeriesTerm L (m + 1) y` under forward-operator geometric
bounds `‖p n‖ ≤ ν * M ^ n` (`n ≥ 2`) and `‖L y‖ < hoskinsSchotlandRadius C M`. -/
theorem summable_inverseSeriesTerm_of_forward_bound_lt_hoskinsSchotlandRadius
    (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E) {ν M C : ℝ} (hν : 0 ≤ ν) (hM : 0 < M)
    (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n) (hC : ‖L‖ * ν * M ≤ C)
    {y : F} (hy : ‖L y‖ < hoskinsSchotlandRadius C M) :
    Summable (fun m : ℕ ↦ p.inverseSeriesTerm L (m + 1) y) :=
  summable_inverseSeriesTerm_of_forward_bound p L hν hM hp hC
    (hy.trans (hoskinsSchotlandRadius_lt_moskowSchotlandRadius
      ((mul_nonneg (mul_nonneg (norm_nonneg L) hν) hM.le).trans hC) hM)).le

end CompleteTarget

/-! ### 4b. Local Exact Reconstruction When `L ∘ p₁ = id` -/

section Reconstruction

variable [CompleteSpace E] [CompleteSpace F]

/-- **Local exact reconstruction**: suppose `E` and `F` are Banach spaces, `0 ≤ ν`, `0 < M`,
`‖p n‖ ≤ ν * M ^ n` for `2 ≤ n`, `L` left-inverts `p 1`, and `‖L‖ * ν * M ≤ C`. For every `x : E`
with `‖x‖ < 1 / M` and `‖x‖ + C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) < moskowSchotlandRadius C M`,
setting `y := ∑' n : ℕ, p (n + 1) (fun _ ↦ x)` yields `‖L y‖ < moskowSchotlandRadius C M` and
`∑' m : ℕ, p.inverseSeriesTerm L (m + 1) y = x`. -/
theorem tsum_inverseSeriesTerm_eq (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {ν M C : ℝ} (hν : 0 ≤ ν) (hM : 0 < M) (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n)
    (hL : ∀ x : E, L (p 1 (fun _ ↦ x)) = x) (hC : ‖L‖ * ν * M ≤ C)
    {x : E} (hxM : ‖x‖ < 1 / M)
    (hxR : ‖x‖ + C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) < moskowSchotlandRadius C M) :
    let y := ∑' n : ℕ, p (n + 1) (fun _ ↦ x)
    ‖L y‖ < moskowSchotlandRadius C M ∧
      ∑' m : ℕ, p.inverseSeriesTerm L (m + 1) y = x := by
  intro y
  have hC0 : 0 ≤ C := (mul_nonneg (mul_nonneg (norm_nonneg L) hν) hM.le).trans hC
  have hq_bound : ∀ n, 2 ≤ n → ‖(L.compFormalMultilinearSeries p) n‖ ≤ C * M ^ (n - 1) :=
    fun _ hn ↦ norm_compFormalMultilinearSeries_le_of_mul_pow_le p L hM hp hC hn
  let q : FormalMultilinearSeries 𝕜 E E := (L.compFormalMultilinearSeries p).removeZero
  let R : FormalMultilinearSeries 𝕜 E E :=
    (L.compFormalMultilinearSeries p).inverseSeries (ContinuousLinearMap.id 𝕜 E)
  have hfy_sum : Summable (fun n : ℕ ↦ p (n + 1) (fun _ ↦ x)) :=
    (summable_norm_forward_of_norm_lt_inv p hM hp hxM).of_norm
  have hLy_hasSum : HasSum (fun n : ℕ ↦ q (n + 1) (fun _ ↦ x)) (L y) :=
    (L.hasSum hfy_sum.hasSum).congr_fun fun _ ↦ by simp [q]
  have hrange_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖q (n + 1) (fun _ ↦ x)‖ ≤
      ‖x‖ + C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) := fun N ↦ by
    refine (Finset.sum_le_sum fun n _ ↦ by
      simpa using ContinuousMultilinearMap.le_opNorm (q (n + 1)) (fun _ ↦ x)).trans ?_
    have hIcc_eq : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext; simp
    rw [sum_range_succ_eq_Icc (fun k ↦ ‖q k‖ * ‖x‖ ^ k), hIcc_eq]
    exact sum_Ico_norm_comp_le p L hC0 hM hq_bound hL hxM (N + 1)
  have hLy_lt : ‖L y‖ < moskowSchotlandRadius C M := by
    rw [← hLy_hasSum.tsum_eq]
    have hs_norm := summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hrange_le
    exact ((norm_tsum_le_tsum_norm hs_norm).trans
      (Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) hrange_le)).trans_lt hxR
  refine ⟨hLy_lt, ?_⟩
  have hR_rad_le := le_radius_inverseSeries_compFormalMultilinearSeries p L hC0 hM hq_bound
  have hR_pos := moskowSchotlandRadius_pos hC0 hM
  have hR_rad_pos : 0 < R.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR_pos) hR_rad_le
  have hLy_eball : L y ∈ Metric.eball (0 : E) R.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    let r_nn : ℝ≥0 := ⟨moskowSchotlandRadius C M, hR_pos.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hR_pos.le] at hR_rad_le
    exact lt_of_lt_of_le (eNorm_lt_coe.mpr (Subtype.mk_lt_mk.mpr hLy_lt)) hR_rad_le
  have hIco : Tendsto (fun n : ℕ ↦ (n, ∑ a ∈ Finset.Ico 1 n, q a (fun _ ↦ x)))
      atTop (atTop ×ˢ 𝓝 (L y)) := by
    refine tendsto_id.prodMk ((hLy_hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h 1)
        fun b ↦ ⟨b + 1, by omega⟩)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [Function.comp_def]
    rw [sum_range_succ_eq_Icc (fun a ↦ q a (fun _ ↦ x)),
      show Finset.Icc 1 (n - 1) = Finset.Ico 1 n by ext a; simp; omega]
  have hpart : Tendsto (fun n ↦ ∑ i ∈ compPartialSumTarget 0 n n,
      R.compAlongComposition q i.2 (fun _ ↦ x)) atTop (𝓝 (R.sum (L y))) := by
    have h := ((R.hasFPowerSeriesOnBall hR_rad_pos).tendsto_partialSum_prod hLy_eball).comp hIco
    rw [zero_add] at h; exact h.congr fun n ↦ R.comp_partialSum q n n x
  have hsigma : HasSum (fun i : Σ m : ℕ, Composition m ↦
      R.compAlongComposition q i.2 (fun _ ↦ x)) (R.sum (L y)) :=
    tendsto_nhds_of_cauchySeq_of_subseq
      (cauchySeq_finset_of_norm_bounded
        (summable_compAlongComposition_of_left_inv p L hC0 hM hq_bound hL hxM hxR.le)
        fun _ ↦ le_rfl) compPartialSumTarget_tendsto_atTop hpart
  have hcomp : HasSum (fun m : ℕ ↦ (R.comp q) m (fun _ ↦ x)) (R.sum (L y)) :=
    hsigma.sigma fun _ ↦ by simp [FormalMultilinearSeries.comp, hasSum_fintype]
  have hid : HasSum (fun m : ℕ ↦ (R.comp q) m (fun _ ↦ x)) x := by
    have hRq : R.comp q = FormalMultilinearSeries.id 𝕜 E 0 := by
      dsimp [q, R]; rw [comp_removeZero]; exact inverseSeries_id_comp_of_left_inv p L hL
    rw [hRq, show (fun m : ℕ ↦ (FormalMultilinearSeries.id 𝕜 E 0) m (fun _ ↦ x)) =
        fun m : ℕ ↦ if m = 1 then x else 0 from funext fun m ↦ by
      rcases m with _ | _ | k <;> simp [id_apply_of_one_lt]]
    exact hasSum_ite_eq 1 x
  have hR_sum_eq : R.sum (L y) = ∑' m : ℕ, p.inverseSeriesTerm L (m + 1) y := by
    rw [FormalMultilinearSeries.sum, ← (R.summable hLy_eball).sum_add_tsum_nat_add 1]
    simp only [Finset.range_one, Finset.sum_singleton, R, inverseSeries_zero, _root_.zero_apply,
      zero_add]
    exact tsum_congr fun m ↦ (inverseSeriesTerm_eq_compFormalMultilinearSeries p L (m + 1) y).symm
  exact hR_sum_eq.symm.trans (hcomp.unique hid)

/-- Variant of `tsum_inverseSeriesTerm_eq` phrased in terms of `p.sum x` when `p 0 = 0`. -/
theorem tsum_inverseSeriesTerm_sum_eq (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {ν M C : ℝ} (hp0 : p 0 = 0) (hν : 0 ≤ ν) (hM : 0 < M)
    (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n) (hL : ∀ x : E, L (p 1 (fun _ ↦ x)) = x)
    (hC : ‖L‖ * ν * M ≤ C) {x : E} (hxM : ‖x‖ < 1 / M)
    (hxR : ‖x‖ + C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) < moskowSchotlandRadius C M) :
    ‖L (p.sum x)‖ < moskowSchotlandRadius C M ∧
      ∑' m : ℕ, p.inverseSeriesTerm L (m + 1) (p.sum x) = x := by
  have hfull : Summable (fun n : ℕ ↦ p n (fun _ ↦ x)) :=
    (_root_.summable_nat_add_iff 1).mp (summable_norm_forward_of_norm_lt_inv p hM hp hxM).of_norm
  have hpsum : p.sum x = ∑' n : ℕ, p (n + 1) (fun _ ↦ x) := by
    rw [FormalMultilinearSeries.sum, ← hfull.sum_add_tsum_nat_add 1]; simp [hp0]
  rw [hpsum]
  exact tsum_inverseSeriesTerm_eq p L hν hM hp hL hC hxM hxR

/-- Explicit open-ball corollary of `tsum_inverseSeriesTerm_eq` on
`‖x‖ < min (1 / (2 * M)) (moskowSchotlandRadius C M / (2 * (C + 1)))`. -/
theorem tsum_inverseSeriesTerm_eq_of_norm_lt (p : FormalMultilinearSeries 𝕜 E F) (L : F →L[𝕜] E)
    {ν M C : ℝ} (hν : 0 ≤ ν) (hM : 0 < M) (hp : ∀ n, 2 ≤ n → ‖p n‖ ≤ ν * M ^ n)
    (hL : ∀ x : E, L (p 1 (fun _ ↦ x)) = x) (hC : ‖L‖ * ν * M ≤ C)
    {x : E} (hx : ‖x‖ < min (1 / (2 * M)) (moskowSchotlandRadius C M / (2 * (C + 1)))) :
    let y := ∑' n : ℕ, p (n + 1) (fun _ ↦ x)
    ‖L y‖ < moskowSchotlandRadius C M ∧
      ∑' m : ℕ, p.inverseSeriesTerm L (m + 1) y = x := by
  have hC0 : 0 ≤ C := (mul_nonneg (mul_nonneg (norm_nonneg L) hν) hM.le).trans hC
  rcases lt_min_iff.mp hx with ⟨hx1, hx2⟩
  have hxM : ‖x‖ < 1 / M := hx1.trans (by rw [div_lt_div_iff₀ (by positivity) hM]; linarith)
  have hMx_half : M * ‖x‖ < 1 / 2 := by linarith [(lt_div_iff₀ (by positivity : 0 < 2 * M)).mp hx1]
  have hquad : C * M * ‖x‖ ^ 2 / (1 - M * ‖x‖) ≤ C * ‖x‖ := by
    rw [div_le_iff₀ (by linarith)]
    have hle : C * ‖x‖ * (M * ‖x‖) ≤ C * ‖x‖ * (1 - M * ‖x‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show C * M * ‖x‖ ^ 2 = C * ‖x‖ * (M * ‖x‖) by ring]
  have hlin : (C + 1) * ‖x‖ < moskowSchotlandRadius C M / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hx2]
  exact tsum_inverseSeriesTerm_eq p L hν hM hp hL hC hxM
    (by linarith [moskowSchotlandRadius_pos hC0 hM])

end Reconstruction

end BanachConvergence

/-! ### 5. Nontrivial Scalar Witnesses and Sharpness of the Moskow--Schotland Radius -/

section Witnesses

/-- Centered scalar geometric formal multilinear series on `ℝ` (`0` in degree `0` and
`v ↦ ∏ i, v i` in degrees `n + 1`), representing `x ↦ x / (1 - x)` on `(-1, 1)`. -/
noncomputable def centeredGeometricSeries : FormalMultilinearSeries ℝ ℝ ℝ
  | 0 => 0
  | n + 1 => ContinuousMultilinearMap.mkPiAlgebraFin ℝ (n + 1) ℝ

@[simp]
theorem centeredGeometricSeries_zero : centeredGeometricSeries 0 = 0 := rfl

/-- Evaluation of `centeredGeometricSeries (n + 1)` as the product of its inputs. -/
theorem centeredGeometricSeries_succ_apply (n : ℕ) (v : Fin (n + 1) → ℝ) :
    centeredGeometricSeries (n + 1) v = ∏ i, v i := by
  change ContinuousMultilinearMap.mkPiAlgebraFin ℝ (n + 1) ℝ v = ∏ i, v i
  rw [← ContinuousMultilinearMap.mkPiAlgebra_eq_mkPiAlgebraFin]; rfl

private noncomputable def signedGeometricSeries (s : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ
  | 0 => 0
  | m + 1 => (s ^ m) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ (m + 1) ℝ

private theorem hasFPowerSeriesOnBall_signedGeometricSeries {s : ℝ} (hs : |s| = 1) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ x / (1 - s * x)) (signedGeometricSeries s) 0
      ((1 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1) fun m ↦ ?_,
    ENNReal.coe_pos.mpr zero_lt_one, fun {x} hx ↦ ?_⟩
  · rcases m with _ | m <;> simp [signedGeometricSeries, norm_smul, hs]
  · rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hx
    have hx_abs : |x| < 1 := by simpa [← NNReal.coe_lt_coe, Real.norm_eq_abs] using hx
    have hsx : |s * x| < 1 := by rwa [abs_mul, hs, one_mul]
    rw [zero_add]
    have hgeom : HasSum (fun m : ℕ ↦ signedGeometricSeries s (m + 1) (fun _ ↦ x))
        (x / (1 - s * x)) := by
      have hg : HasSum (fun m : ℕ ↦ x * (s * x) ^ m) (x / (1 - s * x)) := by
        simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hsx).mul_left x
      refine hg.congr_fun fun m ↦ ?_
      change ((s ^ m) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ (m + 1) ℝ) (fun _ ↦ x) = _
      rw [_root_.smul_apply, ← ContinuousMultilinearMap.mkPiAlgebra_eq_mkPiAlgebraFin]
      simp [mul_pow, pow_succ']; ring
    have h0 : ∑ i ∈ Finset.range 1, signedGeometricSeries s i (fun _ ↦ x) = 0 := by
      simp [signedGeometricSeries]
    rw [← add_zero (x / (1 - s * x)), ← h0]
    exact (_root_.hasSum_nat_add_iff 1).mp hgeom

/-- Explicit homogeneous terms of the reversion of `centeredGeometricSeries`:
`centeredGeometricSeries.inverseSeriesTerm id (m + 1) y = (-1) ^ m * y ^ (m + 1)`. -/
theorem inverseSeriesTerm_centeredGeometricSeries (m : ℕ) (y : ℝ) :
    centeredGeometricSeries.inverseSeriesTerm (ContinuousLinearMap.id ℝ ℝ) (m + 1) y =
      (-1 : ℝ) ^ m * y ^ (m + 1) := by
  have hc_eq : centeredGeometricSeries = signedGeometricSeries 1 := by
    ext1 (_ | n) <;> simp [centeredGeometricSeries, signedGeometricSeries]
  have hf : HasFPowerSeriesAt (fun x : ℝ ↦ x / (1 - x)) centeredGeometricSeries 0 := by
    rw [hc_eq]
    exact ⟨((1 : ℝ≥0) : ℝ≥0∞), by
      simpa using hasFPowerSeriesOnBall_signedGeometricSeries (s := 1) (by norm_num)⟩
  have hg : HasFPowerSeriesAt (fun z : ℝ ↦ z / (1 + z)) (signedGeometricSeries (-1)) 0 :=
    ⟨((1 : ℝ≥0) : ℝ≥0∞), by
      simpa [sub_neg_eq_add] using
        hasFPowerSeriesOnBall_signedGeometricSeries (s := -1) (by norm_num)⟩
  have hf' : HasFPowerSeriesAt (fun x : ℝ ↦ x / (1 - x)) centeredGeometricSeries
      ((fun z : ℝ ↦ z / (1 + z)) 0) := by simpa using hf
  have hfg := HasFPowerSeriesAt.comp (g := fun x : ℝ ↦ x / (1 - x))
    (f := fun z : ℝ ↦ z / (1 + z)) hf' hg
  have hid_fp : HasFPowerSeriesAt (fun z : ℝ ↦ z) (FormalMultilinearSeries.id ℝ ℝ 0) 0 := by
    refine ⟨((1 : ℝ≥0) : ℝ≥0∞), FormalMultilinearSeries.le_radius_of_bound _ 1 (r := 1) fun k ↦ ?_,
      ENNReal.coe_pos.mpr zero_lt_one, fun {z} _ ↦ ?_⟩
    · rcases k with _ | _ | k <;> simp [FormalMultilinearSeries.id]
    · rw [zero_add, show (fun k : ℕ ↦ (FormalMultilinearSeries.id ℝ ℝ 0) k (fun _ ↦ z)) =
          fun k : ℕ ↦ if k = 1 then z else 0 from funext fun
        | 0 | _ + 2 => rfl
        | 1 => by simp [FormalMultilinearSeries.id]]
      exact hasSum_ite_eq 1 z
  have hev : ∀ᶠ z : ℝ in 𝓝 0, ((fun x : ℝ ↦ x / (1 - x)) ∘ (fun z : ℝ ↦ z / (1 + z))) z = z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
    have h1 : 1 + z ≠ 0 := by linarith [abs_lt.mp hz]
    simp only [Function.comp_apply, show 1 - z / (1 + z) = 1 / (1 + z) by field_simp [h1]; ring]
    field_simp [h1]
  have hcomp_eq := hfg.eq_formalMultilinearSeries_of_eventually hid_fp hev
  have hid_comp_p :
      (ContinuousLinearMap.id ℝ ℝ).compFormalMultilinearSeries centeredGeometricSeries =
        centeredGeometricSeries := by ext1; rfl
  have hleft : (centeredGeometricSeries.inverseSeries (ContinuousLinearMap.id ℝ ℝ)).comp
      centeredGeometricSeries = FormalMultilinearSeries.id ℝ ℝ 0 := by
    simpa only [hid_comp_p] using inverseSeries_id_comp_of_left_inv centeredGeometricSeries
      (ContinuousLinearMap.id ℝ ℝ) fun x ↦ by
        rw [ContinuousLinearMap.id_apply, centeredGeometricSeries_succ_apply]; simp
  have hseries_eq : centeredGeometricSeries.inverseSeries (ContinuousLinearMap.id ℝ ℝ) =
      signedGeometricSeries (-1) := by
    calc
      centeredGeometricSeries.inverseSeries (ContinuousLinearMap.id ℝ ℝ)
        = ((centeredGeometricSeries.inverseSeries (ContinuousLinearMap.id ℝ ℝ)).comp
            centeredGeometricSeries).comp (signedGeometricSeries (-1)) := by
          rw [comp_assoc, hcomp_eq, comp_id]
      _ = signedGeometricSeries (-1) := by rw [hleft]; exact id_comp' _ 0 0 rfl
  rw [inverseSeriesTerm_def, hseries_eq]
  change (((-1 : ℝ) ^ m) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ (m + 1) ℝ) (fun _ ↦ y) = _
  rw [_root_.smul_apply, ← ContinuousMultilinearMap.mkPiAlgebra_eq_mkPiAlgebraFin]; simp

/-- Exact evaluation of the inverse Born series of `centeredGeometricSeries` on `|y| < 1`:
`∑' m : ℕ, centeredGeometricSeries.inverseSeriesTerm id (m + 1) y = y / (1 + y)`. -/
theorem tsum_inverseSeriesTerm_centeredGeometricSeries {y : ℝ} (hy : |y| < 1) :
    (∑' m : ℕ, centeredGeometricSeries.inverseSeriesTerm (ContinuousLinearMap.id ℝ ℝ) (m + 1) y) =
      y / (1 + y) := by
  simp_rw [inverseSeriesTerm_centeredGeometricSeries]
  have h := (hasSum_geometric_of_abs_lt_one (show |-y| < 1 by simpa using hy)).mul_left y
  refine ((show HasSum (fun m : ℕ ↦ y * (-y) ^ m) (y / (1 + y)) by
    simpa [sub_neg_eq_add, div_eq_mul_inv] using h).congr_fun fun m ↦ ?_).tsum_eq
  rw [show (-y) ^ m = (-1 : ℝ) ^ m * y ^ m by rw [← mul_pow]; ring, pow_succ']; ring

/-- Extremal scalar formal multilinear series on `ℝ` with degree-`0` term `0`, degree-`1` term
`id`, and degree-`n` scalar coefficient `- C * M ^ (n - 1)` for `2 ≤ n`. -/
noncomputable def extremalMajorantSeries (C M : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ
  | 0 => 0
  | 1 => ContinuousMultilinearMap.mkPiAlgebraFin ℝ 1 ℝ
  | n + 2 => (-(C * M ^ (n + 1))) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ (n + 2) ℝ

@[simp]
theorem extremalMajorantSeries_zero (C M : ℝ) : extremalMajorantSeries C M 0 = 0 := rfl

/-- Evaluation of `extremalMajorantSeries C M 1` at `v` equals `v 0`. -/
theorem extremalMajorantSeries_one_apply (C M : ℝ) (v : Fin 1 → ℝ) :
    extremalMajorantSeries C M 1 v = v 0 := by
  change ContinuousMultilinearMap.mkPiAlgebraFin ℝ 1 ℝ v = v 0
  rw [← ContinuousMultilinearMap.mkPiAlgebra_eq_mkPiAlgebraFin]; simp

/-- Evaluation of `extremalMajorantSeries C M n` for `2 ≤ n`. -/
theorem extremalMajorantSeries_of_two_le_apply (C M : ℝ) {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ) :
    extremalMajorantSeries C M n v = -(C * M ^ (n - 1)) * ∏ i, v i := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change ((-(C * M ^ (k + 1))) • ContinuousMultilinearMap.mkPiAlgebraFin ℝ (k + 2) ℝ) v = _
  rw [_root_.smul_apply, ← ContinuousMultilinearMap.mkPiAlgebra_eq_mkPiAlgebraFin]; rfl

/-- Exact equality between the homogeneous inverse Born terms of `extremalMajorantSeries C M` and
the Cauchy majorant monomials `reversionMajorant C M m * y ^ m`. -/
theorem inverseSeriesTerm_extremalMajorantSeries (C M : ℝ) (m : ℕ) (y : ℝ) :
    (extremalMajorantSeries C M).inverseSeriesTerm (ContinuousLinearMap.id ℝ ℝ) m y =
      reversionMajorant C M m * y ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [inverseSeriesTerm_of_two_le _ _ (by omega), reversionMajorant_of_two_le C M (by omega),
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      simp only [ContinuousLinearMap.id_apply, extremalMajorantSeries_of_two_le_apply C M hn2]
      rw [Finset.prod_congr rfl fun j _ ↦
        ih _ (apply_lt_of_mem_positiveTupleCompositions hn2 hidx j), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, (mem_positiveTupleCompositions.mp hidx).2]
      ring

private theorem sum_Icc_pow_le_tsum_sub {C M y₁ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hy₁ : 0 ≤ y₁)
    (hsum : Summable (fun m : ℕ ↦ reversionMajorant C M (m + 1) * y₁ ^ (m + 1)))
    {K : ℕ} (hK : 2 ≤ K) :
    let S := ∑' m : ℕ, reversionMajorant C M (m + 1) * y₁ ^ (m + 1)
    ∑ n ∈ Finset.Icc 2 K, C * M ^ (n - 1) * S ^ n ≤ S - y₁ := by
  intro S
  let S_part : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.Icc 1 N, reversionMajorant C M m * y₁ ^ m
  have hSp_eq : ∀ N,
      S_part N = ∑ m ∈ Finset.range N, reversionMajorant C M (m + 1) * y₁ ^ (m + 1) :=
    fun N ↦ (sum_range_succ_eq_Icc (fun k ↦ reversionMajorant C M k * y₁ ^ k) N).symm
  have hSp_le : ∀ N, S_part N ≤ S := fun N ↦ by
    rw [hSp_eq]; exact Summable.sum_le_tsum _
      (fun _ _ ↦ mul_nonneg (reversionMajorant_nonneg hC hM _) (by positivity)) hsum
  have hN_le : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 2 K, C * M ^ (n - 1) * (S_part N) ^ n ≤ S - y₁ := fun N hN ↦ by
    have h2KN : 2 ≤ K * N := by nlinarith
    calc
      ∑ n ∈ Finset.Icc 2 K, C * M ^ (n - 1) * (S_part N) ^ n
        = ∑ n ∈ Finset.Icc 2 K, C * M ^ (n - 1) * ∑ m ∈ Finset.Icc n (K * N),
            ∑ idx ∈ (Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 N)).filter
                (fun idx ↦ ∑ j, idx j = m),
              ∏ j, (reversionMajorant C M (idx j) * y₁ ^ (idx j)) := by
          refine Finset.sum_congr rfl fun n hn ↦ congrArg (C * M ^ (n - 1) * ·) ?_
          rw [Finset.sum_pow']
          have hmaps : ∀ idx ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Icc 1 N),
              (∑ j, idx j) ∈ Finset.Icc n (K * N) := fun idx hidx ↦ by
            rw [Fintype.mem_piFinset] at hidx
            refine Finset.mem_Icc.mpr ⟨by simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
              (Finset.mem_Icc.mp (hidx j)).1, (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
                (Finset.mem_Icc.mp (hidx j)).2).trans (by simp [(Finset.mem_Icc.mp hn).2,
                  Nat.mul_le_mul_right])⟩
          exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ n ∈ Finset.Icc 2 (K * N), C * M ^ (n - 1) * ∑ m ∈ Finset.Icc n (K * N),
            ∑ idx ∈ positiveTupleCompositions n m,
              ∏ j, (reversionMajorant C M (idx j) * y₁ ^ (idx j)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (by nlinarith)) fun _ _ _ ↦
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                Finset.prod_nonneg fun _ _ ↦
                  mul_nonneg (reversionMajorant_nonneg hC hM _) (by positivity))).trans
            (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (fun idx hidx ↦ by
                  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
                    mem_positiveTupleCompositions] at hidx ⊢
                  exact ⟨fun j ↦ (hidx.1 j).1, hidx.2⟩)
                fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                  mul_nonneg (reversionMajorant_nonneg hC hM _) (by positivity)) (by positivity))
      _ = S_part (K * N) - y₁ := by
          rw [← sum_Icc_two_reversionMajorant_mul_pow]
          have hsplit : Finset.Icc 1 (K * N) = insert 1 (Finset.Icc 2 (K * N)) := by
            ext m; simp; omega
          dsimp [S_part]; rw [hsplit, Finset.sum_insert (by simp)]; simp
      _ ≤ S - y₁ := sub_le_sub_right (hSp_le (K * N)) y₁
  have hSt : Tendsto S_part atTop (𝓝 S) := by simpa [← hSp_eq] using hsum.hasSum.tendsto_sum_nat
  have hcont : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 2 K, C * M ^ (n - 1) * t ^ n) := by
    fun_prop
  exact le_of_tendsto ((hcont.tendsto S).comp hSt) ((eventually_ge_atTop 1).mono hN_le)

/-- **Sharpness of `moskowSchotlandRadius`**: when `0 < C` and `0 < M`, the inverse Born series of
`extremalMajorantSeries C M` diverges at every `y > moskowSchotlandRadius C M`. -/
theorem not_summable_extremalMajorantSeries_of_moskowSchotlandRadius_lt
    {C M y : ℝ} (hC : 0 < C) (hM : 0 < M) (hy : moskowSchotlandRadius C M < y) :
    ¬ Summable (fun m : ℕ ↦
        (extremalMajorantSeries C M).inverseSeriesTerm (ContinuousLinearMap.id ℝ ℝ) (m + 1) y) := by
  simp_rw [inverseSeriesTerm_extremalMajorantSeries]
  intro hsum_y
  set y₁ := min y ((2 * C + 1) / M)
  have hR_lt_top : moskowSchotlandRadius C M < (2 * C + 1) / M := by
    rw [moskowSchotlandRadius_def, div_lt_div_iff_of_pos_right hM]
    linarith [Real.sqrt_pos.mpr (show 0 < C ^ 2 + C by positivity)]
  have hy₁_gt : moskowSchotlandRadius C M < y₁ := lt_min hy hR_lt_top
  have hy₁_pos : 0 < y₁ := (moskowSchotlandRadius_pos hC.le hM).trans hy₁_gt
  have hsum : Summable (fun m : ℕ ↦ reversionMajorant C M (m + 1) * y₁ ^ (m + 1)) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (reversionMajorant_nonneg hC.le hM.le _) (by positivity))
      (fun _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₁_pos.le (min_le_left _ _) _)
        (reversionMajorant_nonneg hC.le hM.le _)) hsum_y
  set S := ∑' m : ℕ, reversionMajorant C M (m + 1) * y₁ ^ (m + 1)
  have hS_pos : 0 < S := lt_of_lt_of_le (by simpa using hy₁_pos) (Summable.sum_le_tsum
    (Finset.range 1) (fun _ _ ↦ mul_nonneg (reversionMajorant_nonneg hC.le hM.le _)
      (by positivity)) hsum)
  have htrunc : ∀ K, 2 ≤ K → ∑ n ∈ Finset.Icc 2 K, C * M ^ (n - 1) * S ^ n ≤ S - y₁ :=
    fun _ hK ↦ sum_Icc_pow_le_tsum_sub hC.le hM.le hy₁_pos.le hsum hK
  have hMS_lt : M * S < 1 := by
    by_contra! hMS_ge
    obtain ⟨K, hK⟩ := exists_nat_gt ((S - y₁) / (C / M))
    have hcard : (Finset.Icc 2 (K + 2)).card = K + 1 := by simp
    have hlow : ((K + 1 : ℕ) : ℝ) * (C / M) ≤
        ∑ n ∈ Finset.Icc 2 (K + 2), C * M ^ (n - 1) * S ^ n := by
      rw [show ((K + 1 : ℕ) : ℝ) * (C / M) = ∑ _n ∈ Finset.Icc 2 (K + 2), (C / M) by simp [hcard]]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (Finset.mem_Icc.mp hn).1; omega⟩
      rw [show C * M ^ (j + 1 - 1) * S ^ (j + 1) = (C / M) * (M * S) ^ (j + 1) by
        simp only [Nat.add_sub_cancel, pow_succ', mul_pow]; field_simp [hM.ne']]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hMS_ge)
    have hlt_K : S - y₁ < ((K + 1 : ℕ) : ℝ) * (C / M) :=
      (div_lt_iff₀ (by positivity : 0 < C / M)).mp (by push_cast; linarith)
    linarith [htrunc (K + 2) (by omega)]
  have hgeom_le : C * M * S ^ 2 / (1 - M * S) ≤ S - y₁ := by
    have hlim : Tendsto (fun K : ℕ ↦ C * M * S ^ 2 * ∑ j ∈ Finset.range (K + 1), (M * S) ^ j)
        atTop (𝓝 (C * M * S ^ 2 / (1 - M * S))) := by
      simpa [div_eq_mul_inv] using
        ((hasSum_geometric_of_lt_one (by positivity) hMS_lt).tendsto_sum_nat.comp
          (tendsto_add_atTop_nat 1)).const_mul (C * M * S ^ 2)
    refine le_of_tendsto' hlim fun K ↦ ?_
    have heq : C * M * S ^ 2 * ∑ j ∈ Finset.range (K + 1), (M * S) ^ j =
        ∑ n ∈ Finset.Icc 2 (K + 2), C * M ^ (n - 1) * S ^ n := by
      rw [sum_Icc_two_eq_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show j + 2 - 1 = j + 1 by omega, pow_succ, pow_add, mul_pow]; ring
    exact heq.trans_le (htrunc (K + 2) (by omega))
  have hquad_le : (C + 1) * M * S ^ 2 - (1 + M * y₁) * S + y₁ ≤ 0 := by
    nlinarith [(div_le_iff₀ (by linarith : 0 < 1 - M * S)).mp hgeom_le]
  have hMy₁_le : M * y₁ ≤ 2 * C + 1 := by
    linarith [(le_div_iff₀ hM).mp (min_le_right y ((2 * C + 1) / M))]
  have hMy₁_gt : 2 * C + 1 - 2 * Real.sqrt (C ^ 2 + C) < M * y₁ := by
    rw [moskowSchotlandRadius_def, div_lt_iff₀ hM] at hy₁_gt; linarith
  have hsq_lt : (2 * C + 1 - M * y₁) ^ 2 < 4 * (C ^ 2 + C) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ C ^ 2 + C by positivity), Real.sqrt_nonneg (C ^ 2 + C)]
  have hid : 4 * (C + 1) * M * ((C + 1) * M * S ^ 2 - (1 + M * y₁) * S + y₁) =
      (2 * (C + 1) * M * S - (1 + M * y₁)) ^ 2 + (4 * (C + 1) * M * y₁ - (1 + M * y₁) ^ 2) := by
    ring
  nlinarith [sq_nonneg (2 * (C + 1) * M * S - (1 + M * y₁)), show 0 < 4 * (C + 1) * M by positivity]

end Witnesses

end FormalMultilinearSeries
