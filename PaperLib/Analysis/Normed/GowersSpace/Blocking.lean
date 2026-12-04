module

public import PaperLib.Analysis.Normed.GowersSpace.Space

/-!
# $\ell_1^N$ Block Averages and Successive-Interval Estimates in Gowers' Space

This module develops `(N, 2)`-$\ell_1^N$ block averages in `GowersSpace 𝕜` (Gowers 1994, Lemmas
2–4):

1. **Convex interval hulls and $\ell_1^N$-averages** (`hullIcc`, `IsL1Avg`): interval hull of a
   finite support in `ℕ`, preservation of `IsL1Avg` under coordinate projections `coordProj S` and
   contractive scalar multiples, and the successive-interval projection bound
   `∑ s, ‖coordProj (hullIcc (F s)) v‖ ≤ 2 + 4 * m / N` (`sum_hullIcc_norm_le_of_isL1Avg`),
   yielding `∑ s, pairFunc (cs s) v ≤ 6` whenever `m ≤ N` (`sum_pairFunc_le_six_of_isL1Avg`).
2. **Existence of normalized $\ell_1^N$-averages in every block subspace**
   (`exists_l1_avg_in_block_span`): by iterating normalized `N`-fold block sums to height
   `K = 2 * N + 2` and comparing leaf growth `(2 / N) ^ K * N ^ K = 2 ^ K` against the Schlumprecht
   block lower bound `f(N ^ K) ≤ N * K`, every normalized block sequence admits normalized
   `IsL1Avg N` vectors in its linear span.

## Main definitions

- `PaperLib.GowersTight.hullIcc`: convex interval hull of a finite subset of `ℕ`.
- `PaperLib.GowersTight.IsL1Avg`: predicate for `(N, 2)`-$\ell_1^N$ block averages in
  `GowersSpace 𝕜`.

## Main results

- `PaperLib.GowersTight.IsL1Avg.coordProj`,
  `PaperLib.GowersTight.IsL1Avg.smul_of_norm_le_one`: stability of `IsL1Avg` under coordinate
  projections and contractive scaling.
- `PaperLib.GowersTight.sum_hullIcc_norm_le_of_isL1Avg`,
  `PaperLib.GowersTight.sum_pairFunc_le_of_isL1Avg`,
  `PaperLib.GowersTight.sum_pairFunc_le_six_of_isL1Avg`: successive-interval projection and pairing
  bounds for `IsL1Avg N` vectors.
- `PaperLib.GowersTight.exists_l1_avg_in_block_span`: existence of normalized `IsL1Avg N` vectors
  in every normalized block span.

## References

* W. T. Gowers, *A solution to Banach's hyperplane problem*, Bull. London Math. Soc. **26**
  (1994), 523–530, doi:10.1112/blms/26.6.523.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators

namespace PaperLib.GowersTight

section BlockingAPI

/-! ### Section 1: Interval Hulls and `(N, 2)`-$\ell_1^N$ Block Averages -/

/-- Discrete interval hull `[min S, max S]` of `S : Finset ℕ` (`∅` when `S = ∅`). -/
def hullIcc (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then Finset.Icc (S.min' h) (S.max' h) else ∅

/-- Formula for `hullIcc S` when `S.Nonempty`. -/
theorem hullIcc_of_nonempty {S : Finset ℕ} (h : S.Nonempty) :
    hullIcc S = Finset.Icc (S.min' h) (S.max' h) := by
  simp only [hullIcc, h, ↓reduceDIte]

/-- Formula for `hullIcc S` when `¬ S.Nonempty`. -/
theorem hullIcc_of_not_nonempty {S : Finset ℕ} (h : ¬ S.Nonempty) : hullIcc S = ∅ := by
  simp only [hullIcc, h, ↓reduceDIte]

/-- Every finite set `S : Finset ℕ` is contained in `hullIcc S`. -/
theorem subset_hullIcc (S : Finset ℕ) : S ⊆ hullIcc S := by
  intro x hx
  have hne : S.Nonempty := ⟨x, hx⟩
  simp only [hullIcc, hne, ↓reduceDIte, Finset.mem_Icc]
  exact ⟨S.min'_le x hx, S.le_max' x hx⟩

/-- Strictly ordered finite sets have strictly ordered interval hulls. -/
theorem hullIcc_lt_of_lt {S T : Finset ℕ} (hST : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    ∀ x ∈ hullIcc S, ∀ y ∈ hullIcc T, x < y := by
  intro x hx y hy
  dsimp [hullIcc] at hx hy
  split_ifs at hx with hS
  · split_ifs at hy with hT
    · have hx_le : x ≤ S.max' hS := (Finset.mem_Icc.mp hx).2
      have hy_ge : T.min' hT ≤ y := (Finset.mem_Icc.mp hy).1
      exact lt_of_le_of_lt hx_le
        (lt_of_lt_of_le (hST (S.max' hS) (S.max'_mem hS) (T.min' hT) (T.min'_mem hT)) hy_ge)
    · exact absurd hy (Finset.notMem_empty y)
  · exact absurd hx (Finset.notMem_empty x)

/-- If `suppFunc φ ⊆ S` and `φ` is valid, `pairFunc φ x ≤ ‖coordProj S x‖`. -/
theorem pairFunc_le_norm_coordProj_of_subset {𝕜 : Type*} [RCLike 𝕜] {φ : PreFunc}
    (hφ : IsValidFunc φ) {S : Finset ℕ} (hS : suppFunc φ ⊆ S) (x : GowersSpace 𝕜) :
    pairFunc φ x ≤ ‖coordProj (S : Set ℕ) x‖ := by
  have heq : pairFunc φ x = pairFunc φ (coordProj (S : Set ℕ) x) := by
    rw [pairFunc_def, pairFunc_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnS : n ∈ (S : Set ℕ) := Finset.mem_coe.mpr (hS hn)
    classical
    rw [seqVal_coordProj, seqRestrict_apply]
    simp [hnS]
  rw [heq]
  exact pairFunc_le_norm hφ (coordProj (S : Set ℕ) x)

/-- Pairing with any valid `φ` is bounded by `‖coordProj (hullIcc (suppFunc φ)) x‖`. -/
theorem pairFunc_le_norm_coordProj_hullIcc {𝕜 : Type*} [RCLike 𝕜] {φ : PreFunc}
    (hφ : IsValidFunc φ) (x : GowersSpace 𝕜) :
    pairFunc φ x ≤ ‖coordProj (hullIcc (suppFunc φ) : Set ℕ) x‖ :=
  pairFunc_le_norm_coordProj_of_subset hφ (subset_hullIcc (suppFunc φ)) x

/-- `v : GowersSpace 𝕜` is an `(N, 2)`-$\ell_1^N$ block average if `1 ≤ N`, `‖v‖ ≤ 1`, and
`v = ((N : 𝕜)⁻¹) • ∑ t : Fin N, z t` for vectors `z t` of norm at most `2` supported on strictly
successive intervals `Finset.Icc (a t) (b t)`. -/
def IsL1Avg {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (v : GowersSpace 𝕜) : Prop :=
  1 ≤ N ∧ ‖v‖ ≤ 1 ∧
    ∃ (a b : Fin N → ℕ) (z : Fin N → GowersSpace 𝕜),
      (∀ t : Fin N, a t ≤ b t) ∧
      (∀ (s t : Fin N), s < t → b s < a t) ∧
      (∀ t : Fin N, ‖z t‖ ≤ 2) ∧
      (∀ (t : Fin N) (n : ℕ), n ∉ Finset.Icc (a t) (b t) → seqVal (z t) n = 0) ∧
      v = ((N : 𝕜)⁻¹) • ∑ t : Fin N, z t

/-- Producer for `IsL1Avg`: every unit basis vector `basisVec 𝕜 n` satisfies `IsL1Avg 1`. -/
theorem isL1Avg_basisVec (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : IsL1Avg 1 (basisVec 𝕜 n) := by
  refine ⟨le_rfl, (norm_basisVec n).le, fun _ ↦ n, fun _ ↦ n, fun _ ↦ basisVec 𝕜 n,
    fun _ ↦ le_rfl, fun s t hst ↦ ?_, fun _ ↦ ?_, fun _ m hm ↦ ?_, ?_⟩
  · omega
  · rw [norm_basisVec]
    norm_num
  · have hmn : m ≠ n := by
      intro h
      exact hm (Finset.mem_Icc.mpr ⟨h.ge, h.le⟩)
    rw [seqVal_basisVec, Pi.single_eq_of_ne hmn]
  · simp

/-- `IsL1Avg N v` implies `1 ≤ N`. -/
theorem IsL1Avg.one_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {v : GowersSpace 𝕜}
    (hv : IsL1Avg N v) : 1 ≤ N :=
  hv.1

/-- `IsL1Avg N v` implies `‖v‖ ≤ 1`. -/
theorem IsL1Avg.norm_le_one {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {v : GowersSpace 𝕜}
    (hv : IsL1Avg N v) : ‖v‖ ≤ 1 :=
  hv.2.1

/-- Coordinate projections `coordProj S` preserve `IsL1Avg N`. -/
theorem IsL1Avg.coordProj {𝕜 : Type*} [RCLike 𝕜] (S : Set ℕ) {N : ℕ} {v : GowersSpace 𝕜}
    (hv : IsL1Avg N v) : IsL1Avg N (PaperLib.GowersTight.coordProj S v) := by
  obtain ⟨hN, hnorm, a, b, z, hab, hsucc, hz_norm, hz_supp, rfl⟩ := hv
  refine ⟨hN, (norm_coordProj_le S _).trans hnorm, a, b,
    fun t ↦ PaperLib.GowersTight.coordProj S (z t),
    hab, hsucc, fun t ↦ (norm_coordProj_le S (z t)).trans (hz_norm t), fun t n hn ↦ ?_, ?_⟩
  · classical
    rw [seqVal_coordProj, seqRestrict_apply]
    split_ifs
    · exact hz_supp t n hn
    · rfl
  · rw [map_smul, map_sum]

/-- Scalar multiplication by `c : 𝕜` with `‖c‖ ≤ 1` preserves `IsL1Avg N`. -/
theorem IsL1Avg.smul_of_norm_le_one {𝕜 : Type*} [RCLike 𝕜] {c : 𝕜} (hc : ‖c‖ ≤ 1) {N : ℕ}
    {v : GowersSpace 𝕜} (hv : IsL1Avg N v) : IsL1Avg N (c • v) := by
  obtain ⟨hN, hnorm, a, b, z, hab, hsucc, hz_norm, hz_supp, rfl⟩ := hv
  have hcnorm : ‖c • ((N : 𝕜)⁻¹ • ∑ t : Fin N, z t)‖ ≤ 1 := by
    rw [norm_smul]
    calc ‖c‖ * ‖(N : 𝕜)⁻¹ • ∑ t : Fin N, z t‖
        ≤ 1 * 1 := mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨hN, hcnorm, a, b, fun t ↦ c • z t, hab, hsucc, fun t ↦ ?_, fun t n hn ↦ ?_, ?_⟩
  · rw [norm_smul]
    calc ‖c‖ * ‖z t‖ ≤ 1 * 2 := mul_le_mul hc (hz_norm t) (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  · rw [seqVal_smul, hz_supp t n hn, mul_zero]
  · rw [smul_comm, Finset.smul_sum]

/-! ### Section 2: Successive-Interval Projection Bound (Lemma B.1) -/

/-- For any `(N, 2)`-block average `v` and any `m` strictly ordered finite sets
`F 0 < ... < F (m-1)`, the sum of norms of projections onto `hullIcc (F s)` is at most
`2 + 4 * m / N`. -/
theorem sum_hullIcc_norm_le_of_isL1Avg {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {v : GowersSpace 𝕜}
    (hv : IsL1Avg N v) (F : Fin m → Finset ℕ)
    (hF : ∀ ⦃s₁ s₂ : Fin m⦄, s₁ < s₂ → ∀ x ∈ F s₁, ∀ y ∈ F s₂, x < y) :
    ∑ s : Fin m, ‖coordProj (hullIcc (F s) : Set ℕ) v‖ ≤ 2 + 4 * (m : ℝ) / (N : ℝ) := by
  classical
  obtain ⟨hN, _, a, b, z, hab, hsucc, hz_norm, hz_supp, rfl⟩ := hv
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let H : Fin m → Finset ℕ := fun s ↦ hullIcc (F s)
  have hH_lt : ∀ ⦃s₁ s₂ : Fin m⦄, s₁ < s₂ → ∀ x ∈ H s₁, ∀ y ∈ H s₂, x < y :=
    fun _ _ hlt ↦ hullIcc_lt_of_lt (hF hlt)
  have hH_disj : ∀ {s₁ s₂ : Fin m}, s₁ ≠ s₂ → Disjoint (H s₁) (H s₂) := by
    intro s₁ s₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hH_lt hlt x hx1 x hx2).ne rfl
    · exact (hH_lt hgt x hx2 x hx1).ne rfl
  have hz_disj : ∀ {t₁ t₂ : Fin N}, t₁ ≠ t₂ →
      Disjoint (Finset.Icc (a t₁) (b t₁)) (Finset.Icc (a t₂) (b t₂)) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Icc.mp hx1
    have h2 := Finset.mem_Icc.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := hsucc t₁ t₂ hlt
      omega
    · have hgt' := hsucc t₂ t₁ hgt
      omega
  let Cover : ℕ → Finset (Fin N) := fun n ↦
    Finset.univ.filter fun t : Fin N ↦ n ∈ Finset.Icc (a t) (b t)
  have hCover_le : ∀ n : ℕ, (Cover n).card ≤ 1 := by
    intro n
    refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
    by_contra hne
    exact Finset.disjoint_left.mp (hz_disj hne) (Finset.mem_filter.mp ht₁).2
      (Finset.mem_filter.mp ht₂).2
  let Inside : Fin m → Finset (Fin N) := fun s ↦
    Finset.univ.filter fun t : Fin N ↦ Finset.Icc (a t) (b t) ⊆ H s
  let Straddle : Fin m → Finset (Fin N) := fun s ↦
    Finset.univ.filter fun t : Fin N ↦
      (Finset.Icc (a t) (b t) ∩ H s).Nonempty ∧ ¬ Finset.Icc (a t) (b t) ⊆ H s
  have hStraddle_le : ∀ s : Fin m, (Straddle s).card ≤ 2 := by
    intro s
    by_cases hFs : (F s).Nonempty
    · let ps := (F s).min' hFs
      let qs := (F s).max' hFs
      have hHs_eq : H s = Finset.Icc ps qs := by
        simp only [H, hullIcc, hFs, ↓reduceDIte]
        rfl
      have hsub : Straddle s ⊆ Cover ps ∪ Cover qs := by
        intro t ht
        obtain ⟨⟨x, hx⟩, hnot_sub⟩ := (Finset.mem_filter.mp ht).2
        rw [hHs_eq] at hx hnot_sub
        have hx1 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).1
        have hx2 := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
        by_contra hnot_cov
        rw [Finset.mem_union, not_or] at hnot_cov
        have hps_not : ¬ (a t ≤ ps ∧ ps ≤ b t) := by
          intro hmem
          exact hnot_cov.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.mem_Icc.mpr hmem⟩)
        have hqs_not : ¬ (a t ≤ qs ∧ qs ≤ b t) := by
          intro hmem
          exact hnot_cov.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Finset.mem_Icc.mpr hmem⟩)
        refine hnot_sub fun y hy ↦ ?_
        have hy1 := Finset.mem_Icc.mp hy
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc (Straddle s).card ≤ (Cover ps ∪ Cover qs).card := Finset.card_le_card hsub
        _ ≤ (Cover ps).card + (Cover qs).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hCover_le ps) (hCover_le qs)
    · have hHs_empty : H s = ∅ := by
        simp [H, hullIcc, hFs]
      have hempty : Straddle s = ∅ := by
        ext t
        simp [Straddle, hHs_empty]
      simp [hempty]
  have hrow : ∀ s : Fin m,
      ‖coordProj (H s : Set ℕ) (((N : 𝕜)⁻¹) • ∑ t : Fin N, z t)‖ ≤
        (N : ℝ)⁻¹ * (2 * ((Inside s).card : ℝ) + 4) := by
    intro s
    rw [map_smul, map_sum, norm_smul, norm_inv, RCLike.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
    refine (norm_sum_le Finset.univ _).trans ?_
    have hdisj_IS : Disjoint (Inside s) (Straddle s) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact (Finset.mem_filter.mp ht2).2.2 (Finset.mem_filter.mp ht1).2
    have hzero_out : ∀ t : Fin N, t ∉ Inside s ∪ Straddle s →
        ‖coordProj (H s : Set ℕ) (z t)‖ = 0 := by
      intro t hnot
      rw [Finset.mem_union, not_or] at hnot
      have hnot_in : ¬ Finset.Icc (a t) (b t) ⊆ H s := fun h ↦
        hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      have hnot_ne : ¬ (Finset.Icc (a t) (b t) ∩ H s).Nonempty := fun hne ↦
        hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne, hnot_in⟩)
      have hcz : coordProj (H s : Set ℕ) (z t) = 0 := by
        ext n
        rw [seqVal_coordProj, seqVal_zero, seqRestrict_apply]
        split_ifs with hnH
        · refine hz_supp t n fun hnt ↦
            hnot_ne ⟨n, Finset.mem_inter.mpr ⟨hnt, Finset.mem_coe.mp hnH⟩⟩
        · rfl
      rw [hcz, norm_zero]
    have hsum_eq : ∑ t : Fin N, ‖coordProj (H s : Set ℕ) (z t)‖ =
        ∑ t ∈ Inside s ∪ Straddle s, ‖coordProj (H s : Set ℕ) (z t)‖ := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ hzero_out t hnot
    rw [hsum_eq]
    calc ∑ t ∈ Inside s ∪ Straddle s, ‖coordProj (H s : Set ℕ) (z t)‖
        ≤ ∑ _t ∈ Inside s ∪ Straddle s, (2 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ (norm_coordProj_le _ (z t)).trans (hz_norm t)
      _ = 2 * (((Inside s ∪ Straddle s).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = 2 * (((Inside s).card : ℝ) + ((Straddle s).card : ℝ)) := by
          rw [Finset.card_union_of_disjoint hdisj_IS, Nat.cast_add]
      _ ≤ 2 * (((Inside s).card : ℝ) + 2) := by
          have hst : ((Straddle s).card : ℝ) ≤ 2 := by exact_mod_cast hStraddle_le s
          linarith
      _ = 2 * ((Inside s).card : ℝ) + 4 := by ring
  have hInside_disj :
      ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Inside := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    have ha_mem : a t ∈ Finset.Icc (a t) (b t) := Finset.mem_Icc.mpr ⟨le_rfl, hab t⟩
    exact Finset.disjoint_left.mp (hH_disj hne)
      ((Finset.mem_filter.mp ht1).2 ha_mem) ((Finset.mem_filter.mp ht2).2 ha_mem)
  have hInside_sum : ∑ s : Fin m, (Inside s).card ≤ N := by
    rw [← Finset.card_biUnion hInside_disj]
    calc (Finset.univ.biUnion Inside).card
        ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := Fintype.card_fin N
  calc ∑ s : Fin m, ‖coordProj (H s : Set ℕ) (((N : 𝕜)⁻¹) • ∑ t : Fin N, z t)‖
      ≤ ∑ s : Fin m, (N : ℝ)⁻¹ * (2 * ((Inside s).card : ℝ) + 4) :=
        Finset.sum_le_sum fun s _ ↦ hrow s
    _ = (N : ℝ)⁻¹ * ∑ s : Fin m, (2 * ((Inside s).card : ℝ) + 4) :=
        (Finset.mul_sum _ _ _).symm
    _ = (N : ℝ)⁻¹ * (2 * (∑ s : Fin m, ((Inside s).card : ℝ)) + 4 * (m : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_comm (m : ℝ) 4]
    _ ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ) + 4 * (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
        have hcast : ∑ s : Fin m, ((Inside s).card : ℝ) ≤ (N : ℝ) := by
          rw [← Nat.cast_sum]
          exact Nat.cast_le.mpr hInside_sum
        linarith
    _ = 2 + 4 * (m : ℝ) / (N : ℝ) := by
        field_simp [hN_pos.ne']

/-- Pairing bound `∑ s, pairFunc (cs s) v ≤ 2 + 4 * m / N` for valid block-ordered functionals
against any `(N, 2)`-block average `v`. -/
theorem sum_pairFunc_le_of_isL1Avg {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {v : GowersSpace 𝕜}
    (hv : IsL1Avg N v) {cs : Fin m → PreFunc} (hval : ∀ s : Fin m, IsValidFunc (cs s))
    (hblk : PairwiseBlockLt cs) :
    ∑ s : Fin m, pairFunc (cs s) v ≤ 2 + 4 * (m : ℝ) / (N : ℝ) :=
  (Finset.sum_le_sum fun s _ ↦ pairFunc_le_norm_coordProj_hullIcc (hval s) v).trans
    (sum_hullIcc_norm_le_of_isL1Avg hv (fun s ↦ suppFunc (cs s))
      (pairwiseBlockLt_iff.mp hblk))

/-- When `m ≤ N`, `∑ s, pairFunc (cs s) v ≤ 6` for valid block-ordered `cs : Fin m → PreFunc`. -/
theorem sum_pairFunc_le_six_of_isL1Avg {𝕜 : Type*} [RCLike 𝕜] {N m : ℕ} {v : GowersSpace 𝕜}
    (hv : IsL1Avg N v) (hmN : m ≤ N) {cs : Fin m → PreFunc}
    (hval : ∀ s : Fin m, IsValidFunc (cs s)) (hblk : PairwiseBlockLt cs) :
    ∑ s : Fin m, pairFunc (cs s) v ≤ 6 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h1 := hv.one_le
    positivity
  have hdiv : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hmN)
  calc ∑ s : Fin m, pairFunc (cs s) v
      ≤ 2 + 4 * (m : ℝ) / (N : ℝ) := sum_pairFunc_le_of_isL1Avg hv hval hblk
    _ = 2 + 4 * ((m : ℝ) / (N : ℝ)) := by ring
    _ ≤ 2 + 4 * 1 := by linarith
    _ = 6 := by norm_num

/-! ### Section 3: Existence of Normalized $\ell_1^N$-Averages in Every Block Span -/

private theorem mul_lt_two_pow_double_succ (N : ℕ) :
    N * (2 * N + 2) < 2 ^ (2 * N + 2) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    have heq : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
    rw [heq, pow_add]
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    have hge4 : 4 ≤ 2 ^ (2 * n + 2) := by
      rw [← h4]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h4]
    nlinarith

/-- Every normalized block sequence `u : ℕ → GowersSpace 𝕜` on strictly successive intervals
`Finset.Icc (p r) (q r)` contains a normalized `IsL1Avg N` vector in its linear span supported in
`Finset.Icc (p 0) (q R)` for some `R : ℕ`. -/
theorem exists_l1_avg_in_block_span {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (hN : 1 ≤ N)
    (p q : ℕ → ℕ) (hpq : ∀ r, p r ≤ q r) (hsucc : ∀ r, q r < p (r + 1))
    (u : ℕ → GowersSpace 𝕜) (hnorm : ∀ r, ‖u r‖ = 1)
    (hsupp : ∀ (r n : ℕ), n ∉ Finset.Icc (p r) (q r) → seqVal (u r) n = 0) :
    ∃ R : ℕ, ∃ v ∈ Submodule.span 𝕜 (Set.range u),
      IsL1Avg N v ∧ ‖v‖ = 1 ∧ ∀ n, n ∉ Finset.Icc (p 0) (q R) → seqVal v n = 0 := by
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨0, u 0, Submodule.subset_span ⟨0, rfl⟩, ?_, hnorm 0, hsupp 0⟩
    refine ⟨le_rfl, (hnorm 0).le, fun _ ↦ p 0, fun _ ↦ q 0, fun _ ↦ u 0,
      fun _ ↦ hpq 0, fun s t hst ↦ ?_, fun _ ↦ ?_, fun _ ↦ hsupp 0, ?_⟩
    · omega
    · rw [hnorm 0]
      norm_num
    · simp
  · have hN2 : 2 ≤ N := by omega
    have hp_mono : StrictMono p :=
      strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r) (hsucc r)
    have hq_mono : StrictMono q :=
      strictMono_nat_of_lt_succ fun r ↦ lt_of_lt_of_le (hsucc r) (hpq (r + 1))
    let aIdx : ℕ → ℕ → ℕ := fun l i ↦ N ^ l * i
    let bIdx : ℕ → ℕ → ℕ := fun l i ↦ N ^ l * (i + 1) - 1
    have hpow_pos : ∀ l : ℕ, 1 ≤ N ^ l := fun l ↦ Nat.one_le_pow l N hN
    have habIdx : ∀ l i : ℕ, aIdx l i ≤ bIdx l i := by
      intro l i
      dsimp [aIdx, bIdx]
      have hmul : N ^ l * i + 1 ≤ N ^ l * (i + 1) := by
        rw [Nat.mul_add, mul_one]
        exact Nat.add_le_add_left (hpow_pos l) _
      omega
    have hsuccIdx : ∀ (l i j : ℕ), i < j → bIdx l i < aIdx l j := by
      intro l i j hij
      dsimp [aIdx, bIdx]
      have h1 : N ^ l * (i + 1) ≤ N ^ l * j := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hij)
      have h2 : 1 ≤ N ^ l * (i + 1) := by
        rw [Nat.mul_add, mul_one]
        exact le_trans (hpow_pos l) (Nat.le_add_left _ _)
      omega
    have hchild_bounds : ∀ (l i : ℕ) (t : Fin N),
        aIdx (l + 1) i ≤ aIdx l (N * i + t.1) ∧ bIdx l (N * i + t.1) ≤ bIdx (l + 1) i := by
      intro l i t
      dsimp [aIdx, bIdx]
      have heq1 : N ^ (l + 1) * i = N ^ l * (N * i) := by ring
      have heq2 : N ^ (l + 1) * (i + 1) = N ^ l * (N * i + N) := by ring
      rw [heq1, heq2]
      refine ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _), ?_⟩
      have hle : N ^ l * (N * i + t.1 + 1) ≤ N ^ l * (N * i + N) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    let treeSum : (ℕ → GowersSpace 𝕜) → ℕ → GowersSpace 𝕜 :=
      fun prev i ↦ ∑ t : Fin N, prev (N * i + t.1)
    let treeVec : ℕ → ℕ → GowersSpace 𝕜 :=
      Nat.rec u fun _ prev i ↦ algebraMap ℝ 𝕜 ((‖treeSum prev i‖)⁻¹) • treeSum prev i
    have htree_props : ∀ l i : ℕ,
        treeVec l i ∈ Submodule.span 𝕜 (Set.range u) ∧
        (∀ n, n ∉ Finset.Icc (p (aIdx l i)) (q (bIdx l i)) → seqVal (treeVec l i) n = 0) ∧
        ‖treeVec l i‖ = 1 := by
      intro l
      induction l with
      | zero =>
        intro i
        have ha0 : aIdx 0 i = i := by simp [aIdx]
        have hb0 : bIdx 0 i = i := by simp [bIdx]
        rw [ha0, hb0]
        exact ⟨Submodule.subset_span ⟨i, rfl⟩, hsupp i, hnorm i⟩
      | succ l ih =>
        intro i
        let s := treeSum (treeVec l) i
        have hs_mem : s ∈ Submodule.span 𝕜 (Set.range u) :=
          Submodule.sum_mem _ fun t _ ↦ (ih (N * i + t.1)).1
        have hs_supp : ∀ n, n ∉ Finset.Icc (p (aIdx (l + 1) i)) (q (bIdx (l + 1) i)) →
            seqVal s n = 0 := by
          intro n hn
          dsimp [s, treeSum]
          rw [seqVal_finset_sum]
          refine Finset.sum_eq_zero fun t _ ↦ (ih (N * i + t.1)).2.1 n fun hmem ↦ hn ?_
          have hbds := hchild_bounds l i t
          have hm := Finset.mem_Icc.mp hmem
          exact Finset.mem_Icc.mpr
            ⟨(hp_mono.monotone hbds.1).trans hm.1, hm.2.trans (hq_mono.monotone hbds.2)⟩
        have hs_pos : 0 < ‖s‖ := by
          let J := Finset.Icc (p (aIdx l (N * i))) (q (bIdx l (N * i)))
          have hproj : coordProj (J : Set ℕ) s = treeVec l (N * i) := by
            ext n
            classical
            dsimp [s, treeSum]
            rw [seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
            by_cases hnJ : n ∈ (J : Set ℕ)
            · have hnJ' : n ∈ J := Finset.mem_coe.mp hnJ
              simp only [hnJ, ↓reduceIte]
              refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin N) ?_ ?_
              · intro t _ ht0
                have ht_pos : 0 < t.1 := Nat.pos_of_ne_zero fun h0 ↦ ht0 (Fin.ext h0)
                have hlt_idx : bIdx l (N * i) < aIdx l (N * i + t.1) :=
                  hsuccIdx l (N * i) (N * i + t.1) (by omega)
                have hq_lt_p : q (bIdx l (N * i)) < p (aIdx l (N * i + t.1)) :=
                  lt_of_lt_of_le (hsucc _) (hp_mono.monotone (Nat.succ_le_of_lt hlt_idx))
                refine (ih (N * i + t.1)).2.1 n fun hmem ↦ ?_
                have h1 := (Finset.mem_Icc.mp hnJ').2
                have h2 := (Finset.mem_Icc.mp hmem).1
                omega
              · intro hnot
                exact absurd (Finset.mem_univ _) hnot
            · simp only [hnJ, ↓reduceIte]
              exact ((ih (N * i)).2.1 n fun h ↦ hnJ (Finset.mem_coe.mpr h)).symm
          have h1 : 1 ≤ ‖s‖ := by
            calc (1 : ℝ) = ‖treeVec l (N * i)‖ := ((ih (N * i)).2.2).symm
              _ = ‖coordProj (J : Set ℕ) s‖ := by rw [hproj]
              _ ≤ ‖s‖ := norm_coordProj_le _ s
          linarith
        refine ⟨Submodule.smul_mem _ _ hs_mem, fun n hn ↦ ?_, ?_⟩
        · change seqVal (algebraMap ℝ 𝕜 ((‖s‖)⁻¹) • s) n = 0
          rw [seqVal_smul, hs_supp n hn, mul_zero]
        · change ‖algebraMap ℝ 𝕜 ((‖s‖)⁻¹) • s‖ = 1
          rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
            inv_mul_cancel₀ hs_pos.ne']
    by_contra hno
    have hsum_lt : ∀ l i : ℕ, ‖treeSum (treeVec l) i‖ < (N : ℝ) / 2 := by
      intro l i
      by_contra hge
      push Not at hge
      let s := treeSum (treeVec l) i
      have hs_pos : 0 < ‖s‖ := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        linarith
      refine hno ⟨bIdx (l + 1) i, treeVec (l + 1) i, (htree_props (l + 1) i).1, ?_,
        (htree_props (l + 1) i).2.2, fun n hn ↦ (htree_props (l + 1) i).2.1 n fun hm ↦ hn ?_⟩
      · refine ⟨hN, ((htree_props (l + 1) i).2.2).le,
          fun t ↦ p (aIdx l (N * i + t.1)), fun t ↦ q (bIdx l (N * i + t.1)),
          fun t ↦ algebraMap ℝ 𝕜 ((N : ℝ) * (‖s‖)⁻¹) • treeVec l (N * i + t.1),
          fun t ↦ (hp_mono.monotone (habIdx l _)).trans (hpq _),
          fun t₁ t₂ hlt ↦ ?_, fun t ↦ ?_, fun t n hn ↦ ?_, ?_⟩
        · have hb_lt_a : bIdx l (N * i + t₁.1) < aIdx l (N * i + t₂.1) :=
            hsuccIdx l _ _ (by omega)
          exact lt_of_lt_of_le (hsucc _) (hp_mono.monotone (Nat.succ_le_of_lt hb_lt_a))
        · rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, (htree_props l _).2.2, mul_one,
            abs_of_pos (by positivity)]
          exact (div_le_iff₀ hs_pos).mpr (by linarith)
            |>.trans_eq' (div_eq_mul_inv (N : ℝ) ‖s‖).symm
        · rw [seqVal_smul, (htree_props l (N * i + t.1)).2.1 n hn, mul_zero]
        · have hN_ne : (N : ℝ) ≠ 0 := by positivity
          have hscalar : ((N : 𝕜)⁻¹) * algebraMap ℝ 𝕜 ((N : ℝ) * (‖s‖)⁻¹) =
              algebraMap ℝ 𝕜 ((‖s‖)⁻¹) := by
            have hcast : ((N : 𝕜)⁻¹) = algebraMap ℝ 𝕜 ((N : ℝ)⁻¹) := by
              rw [map_inv₀, map_natCast]
            rw [hcast, ← map_mul]
            congr 1
            field_simp [hN_ne]
          change algebraMap ℝ 𝕜 ((‖s‖)⁻¹) • s = _
          rw [← Finset.smul_sum, smul_smul, hscalar]
      · have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_Icc.mpr ⟨(hp_mono.monotone (Nat.zero_le _)).trans hm'.1, hm'.2⟩
    have hexp : ∀ l i : ℕ, ∃ c : ℕ → ℝ,
        (∀ r ∈ Finset.Ico (aIdx l i) (aIdx l (i + 1)), (2 / (N : ℝ)) ^ l ≤ c r) ∧
        treeVec l i = ∑ r ∈ Finset.Ico (aIdx l i) (aIdx l (i + 1)),
          algebraMap ℝ 𝕜 (c r) • u r := by
      intro l
      induction l with
      | zero =>
        intro i
        refine ⟨fun _ ↦ 1, fun _ _ ↦ by simp, ?_⟩
        have hIco : Finset.Ico (aIdx 0 i) (aIdx 0 (i + 1)) = {i} := by
          ext x
          simp only [aIdx, pow_zero, one_mul, Finset.mem_Ico, Finset.mem_singleton]
          omega
        rw [hIco, Finset.sum_singleton, map_one, one_smul]
        rfl
      | succ l ih =>
        intro i
        choose c_sub hc_ge hc_eq using fun t : Fin N ↦ ih (N * i + t.1)
        let blockIco : Fin N → Finset ℕ := fun t ↦
          Finset.Ico (aIdx l (N * i + t.1)) (aIdx l (N * i + t.1 + 1))
        have hdisj :
            ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint blockIco := by
          intro t₁ _ t₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro r hr1 hr2
          have h1 := Finset.mem_Ico.mp hr1
          have h2 := Finset.mem_Ico.mp hr2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : aIdx l (N * i + t₁.1 + 1) ≤ aIdx l (N * i + t₂.1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          · have hle : aIdx l (N * i + t₂.1 + 1) ≤ aIdx l (N * i + t₁.1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
        have hbiU : Finset.univ.biUnion blockIco =
            Finset.Ico (aIdx (l + 1) i) (aIdx (l + 1) (i + 1)) := by
          ext r
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blockIco, Finset.mem_Ico]
          refine ⟨fun ⟨t, ht1, ht2⟩ ↦ ?_, fun ⟨hr1, hr2⟩ ↦ ?_⟩
          · dsimp [aIdx] at ht1 ht2 ⊢
            have heq1 : N ^ (l + 1) * i = N ^ l * (N * i) := by ring
            have heq2 : N ^ (l + 1) * (i + 1) = N ^ l * (N * i + N) := by ring
            rw [heq1, heq2]
            have hle1 : N ^ l * (N * i) ≤ N ^ l * (N * i + t.1) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            have hle2 : N ^ l * (N * i + t.1 + 1) ≤ N ^ l * (N * i + N) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          · have heq1 : aIdx (l + 1) i = N ^ l * (N * i) := by
              dsimp [aIdx]
              ring
            have heq2 : aIdx (l + 1) (i + 1) = N ^ l * (N * i + N) := by
              dsimp [aIdx]
              ring
            rw [heq1] at hr1
            rw [heq2] at hr2
            let d : ℕ := r - N ^ l * (N * i)
            let qd : ℕ := d / N ^ l
            have hNl_pos : 0 < N ^ l := hpow_pos l
            have hd_lt : d < N * N ^ l := by
              rw [mul_comm N (N ^ l)]
              have hadd : N ^ l * (N * i + N) = N ^ l * (N * i) + N ^ l * N := by ring
              omega
            have hqd_lt : qd < N := (Nat.div_lt_iff_lt_mul hNl_pos).mpr hd_lt
            refine ⟨⟨qd, hqd_lt⟩, ?_, ?_⟩
            · dsimp [aIdx]
              have hmul_le : N ^ l * qd ≤ d := Nat.mul_div_le d (N ^ l)
              rw [Nat.mul_add]
              omega
            · dsimp [aIdx]
              have hlt_succ : d < N ^ l * (qd + 1) := Nat.lt_mul_div_succ d hNl_pos
              have hdist : N ^ l * (N * i + qd + 1) = N ^ l * (N * i) + N ^ l * (qd + 1) := by
                ring
              rw [hdist]
              omega
        classical
        let s := treeSum (treeVec l) i
        let c : ℕ → ℝ := fun r ↦
          if h : ∃ t : Fin N, r ∈ blockIco t then
            (‖s‖)⁻¹ * c_sub (Classical.choose h) r
          else 0
        have hc_on_block : ∀ (t : Fin N) (r : ℕ), r ∈ blockIco t →
            c r = (‖s‖)⁻¹ * c_sub t r := by
          intro t r hr
          have hex : ∃ t' : Fin N, r ∈ blockIco t' := ⟨t, hr⟩
          simp only [c, hex, ↓reduceDIte]
          have ht_eq : Classical.choose hex = t := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj (Finset.mem_univ _) (Finset.mem_univ _) hne)
              (Classical.choose_spec hex) hr
          rw [ht_eq]
        refine ⟨c, fun r hr ↦ ?_, ?_⟩
        · rw [← hbiU, Finset.mem_biUnion] at hr
          obtain ⟨t, _, hrt⟩ := hr
          rw [hc_on_block t r hrt, pow_succ']
          have hs_pos : 0 < ‖s‖ := by
            let J := Finset.Icc (p (aIdx l (N * i))) (q (bIdx l (N * i)))
            have h1 : 1 = ‖treeVec l (N * i)‖ := ((htree_props l (N * i)).2.2).symm
            have hproj_le : ‖coordProj (J : Set ℕ) s‖ ≤ ‖s‖ := norm_coordProj_le _ s
            have hproj_eq : coordProj (J : Set ℕ) s = treeVec l (N * i) := by
              ext n
              dsimp [s, treeSum]
              rw [seqVal_coordProj, seqRestrict_apply, seqVal_finset_sum]
              by_cases hnJ : n ∈ (J : Set ℕ)
              · have hnJ' : n ∈ J := Finset.mem_coe.mp hnJ
                simp only [hnJ, ↓reduceIte]
                refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin N) ?_ ?_
                · intro t' _ ht0
                  have ht_pos : 0 < t'.1 := Nat.pos_of_ne_zero fun h0 ↦ ht0 (Fin.ext h0)
                  have hlt_idx : bIdx l (N * i) < aIdx l (N * i + t'.1) :=
                    hsuccIdx l (N * i) (N * i + t'.1) (by omega)
                  have hq_lt_p : q (bIdx l (N * i)) < p (aIdx l (N * i + t'.1)) :=
                    lt_of_lt_of_le (hsucc _) (hp_mono.monotone (Nat.succ_le_of_lt hlt_idx))
                  refine (htree_props l (N * i + t'.1)).2.1 n fun hmem ↦ ?_
                  have h1' := (Finset.mem_Icc.mp hnJ').2
                  have h2' := (Finset.mem_Icc.mp hmem).1
                  omega
                · intro hnot
                  exact absurd (Finset.mem_univ _) hnot
              · simp only [hnJ, ↓reduceIte]
                exact ((htree_props l (N * i)).2.1 n fun h ↦ hnJ (Finset.mem_coe.mpr h)).symm
            rw [hproj_eq, ← h1] at hproj_le
            linarith
          have hinv_ge : 2 / (N : ℝ) ≤ (‖s‖)⁻¹ := by
            rw [← one_div, div_le_div_iff₀ (by positivity) hs_pos]
            have hlt := hsum_lt l i
            linarith
          exact mul_le_mul hinv_ge (hc_ge t r hrt) (by positivity) (inv_nonneg.mpr hs_pos.le)
        · rw [← hbiU, Finset.sum_biUnion hdisj]
          change algebraMap ℝ 𝕜 ((‖s‖)⁻¹) • ∑ t : Fin N, treeVec l (N * i + t.1) = _
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hc_eq t, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r hrt ↦ ?_
          rw [hc_on_block t r hrt, map_mul, mul_smul]
    let K : ℕ := 2 * N + 2
    obtain ⟨c, hc_ge, hc_eq⟩ := hexp K 0
    have haK0 : aIdx K 0 = 0 := by simp [aIdx]
    have haK1 : aIdx K 1 = N ^ K := by simp [aIdx]
    rw [haK0, haK1, Nat.Ico_zero_eq_range] at hc_ge hc_eq
    have hm2 : 2 ≤ N ^ K := by
      have hK1 : 1 ≤ K := by omega
      calc 2 ≤ N := hN2
        _ = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ K := Nat.pow_le_pow_right (by omega) hK1
    let F : Fin (N ^ K) → Finset ℕ := fun j ↦ Finset.Icc (p j.1) (q j.1)
    let u' : Fin (N ^ K) → GowersSpace 𝕜 := fun j ↦ algebraMap ℝ 𝕜 (c j.1) • u j.1
    have hF : ∀ ⦃i j : Fin (N ^ K)⦄, i < j → ∀ a ∈ F i, ∀ b ∈ F j, a < b := by
      intro i j hij a ha b hb
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hqp : q i.1 < p j.1 :=
        lt_of_lt_of_le (hsucc i.1) (hp_mono.monotone (Nat.succ_le_of_lt hij))
      omega
    have hsupp' : ∀ (j : Fin (N ^ K)) (n : ℕ), n ∉ F j → seqVal (u' j) n = 0 := by
      intro j n hn
      dsimp [u']
      rw [seqVal_smul, hsupp j.1 n hn, mul_zero]
    have hlow := norm_sum_ge_div_schlumprechtWeight hm2 F hF u' hsupp'
    have hsum_u' : ∑ j : Fin (N ^ K), u' j = treeVec K 0 := by
      rw [hc_eq, ← Fin.sum_univ_eq_sum_range (fun r ↦ algebraMap ℝ 𝕜 (c r) • u r) (N ^ K)]
    have hnorm_sum : ‖∑ j : Fin (N ^ K), u' j‖ = 1 := by
      rw [hsum_u']
      exact (htree_props K 0).2.2
    have hsum_norms : (2 : ℝ) ^ K ≤ ∑ j : Fin (N ^ K), ‖u' j‖ := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      calc (2 : ℝ) ^ K
          = ((N : ℝ) ^ K) * ((2 / (N : ℝ)) ^ K) := by
            rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero K hN_pos.ne')]
        _ = ∑ _j : Fin (N ^ K), (2 / (N : ℝ)) ^ K := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        _ ≤ ∑ j : Fin (N ^ K), ‖u' j‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            dsimp [u']
            have hcj : (2 / (N : ℝ)) ^ K ≤ c j.1 := hc_ge j.1 (Finset.mem_range.mpr j.2)
            have hcj_nn : 0 ≤ c j.1 := le_trans (by positivity) hcj
            rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg hcj_nn,
              hnorm j.1, mul_one]
            exact hcj
    have hfm_pos : 0 < schlumprechtWeight (N ^ K) := schlumprechtWeight_pos (by omega)
    have htwo_le_f : (2 : ℝ) ^ K ≤ schlumprechtWeight (N ^ K) := by
      rw [hnorm_sum] at hlow
      have h1 : (1 / schlumprechtWeight (N ^ K)) * (2 : ℝ) ^ K ≤ 1 :=
        (mul_le_mul_of_nonneg_left hsum_norms (one_div_nonneg.mpr hfm_pos.le)).trans hlow
      rwa [one_div, inv_mul_le_iff₀ hfm_pos, mul_one] at h1
    have hf_le : schlumprechtWeight (N ^ K) ≤ ((N * K : ℕ) : ℝ) := by
      refine schlumprechtWeight_le_of_lt_two_pow ?_
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
    have hlt_pow : ((N * K : ℕ) : ℝ) < (2 : ℝ) ^ K := by
      exact_mod_cast mul_lt_two_pow_double_succ N
    linarith

end BlockingAPI

end PaperLib.GowersTight
