module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quality-Maximizing GCD Graph Iteration and Prime Concentration

This module proves the Koukoulopoulos–Maynard quality-maximizing subgraph existence
theorem `exists_maximal_barrierQuality_subgraph` and the prime $p$-adic valuation
concentration dichotomy `prime_concentration_of_maximal_barrierQuality` for primes
$p > 2^{32}$ absent from the structured prime set `G.primes`.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with bipartite graph quality iteration and prime concentration bounds.

## Main results

- `GCDGraphCore.exists_maximal_barrierQuality_subgraph`
- `GCDGraphCore.prime_concentration_of_maximal_barrierQuality`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-- Cauchy–Schwarz inequality in square-root form on a finite index set. -/
lemma sum_rpow_half_mul_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, Real.sqrt (a i * b i)) ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (b i))
  have hlhs :
      (∑ i ∈ s, Real.sqrt (a i) * Real.sqrt (b i)) = ∑ i ∈ s, Real.sqrt (a i * b i) :=
    Finset.sum_congr rfl fun i hi ↦ (Real.sqrt_mul (ha i hi) _).symm
  have hra : (∑ i ∈ s, Real.sqrt (a i) ^ 2) = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  have hrb : (∑ i ∈ s, Real.sqrt (b i) ^ 2) = ∑ i ∈ s, b i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hb i hi)
  rw [hlhs, hra, hrb] at hcs
  have hsq : ∑ i ∈ s, Real.sqrt (a i * b i) ≤
      Real.sqrt ((∑ i ∈ s, a i) * (∑ i ∈ s, b i)) :=
    Real.le_sqrt_of_sq_le hcs
  exact hsq.trans_eq (Real.sqrt_mul (Finset.sum_nonneg ha) _)

private lemma sum_rpow_three_fourths_mul_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i ^ (3 / 4 : ℝ) * b i) ≤
      (∑ i ∈ s, a i) ^ (3 / 4 : ℝ) * (∑ i ∈ s, b i ^ 4) ^ (1 / 4 : ℝ) := by
  have ha_sum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have hb4_sum_nn : 0 ≤ ∑ i ∈ s, b i ^ 4 := Finset.sum_nonneg fun i hi ↦ pow_nonneg (hb i hi) 4
  have h1 :
      (∑ i ∈ s, a i ^ (3 / 4 : ℝ) * b i) ≤
        Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, Real.sqrt (a i) * b i ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ a i ^ (1 / 4 : ℝ) * b i)
    have hlhs :
        (∑ i ∈ s, Real.sqrt (a i) * (a i ^ (1 / 4 : ℝ) * b i)) =
          ∑ i ∈ s, a i ^ (3 / 4 : ℝ) * b i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add' (ha i hi) (by norm_num)]
      congr 2; norm_num
    have hra : (∑ i ∈ s, Real.sqrt (a i) ^ 2) = ∑ i ∈ s, a i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
    have hrb :
        (∑ i ∈ s, (a i ^ (1 / 4 : ℝ) * b i) ^ 2) = ∑ i ∈ s, Real.sqrt (a i) * b i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (a i ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (ha i hi)]
      norm_num
    rw [hlhs, hra, hrb] at hcs
    exact (Real.le_sqrt_of_sq_le hcs).trans_eq (Real.sqrt_mul ha_sum_nn _)
  have h2 :
      (∑ i ∈ s, Real.sqrt (a i) * b i ^ 2) ≤
        Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (a i)) (fun i ↦ b i ^ 2)
    have hra : (∑ i ∈ s, Real.sqrt (a i) ^ 2) = ∑ i ∈ s, a i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
    have hrb : (∑ i ∈ s, (b i ^ 2) ^ 2) = ∑ i ∈ s, b i ^ 4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hra, hrb] at hcs
    exact (Real.le_sqrt_of_sq_le hcs).trans_eq (Real.sqrt_mul ha_sum_nn _)
  have h3 :
      Real.sqrt (∑ i ∈ s, Real.sqrt (a i) * b i ^ 2) ≤
        Real.sqrt (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i ^ 4)) :=
    Real.sqrt_le_sqrt h2
  have h4 :
      Real.sqrt (Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, b i ^ 4)) =
        (∑ i ∈ s, a i) ^ (1 / 4 : ℝ) * (∑ i ∈ s, b i ^ 4) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
    congr 1
    · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha_sum_nn]; norm_num
    · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hb4_sum_nn]; norm_num
  calc (∑ i ∈ s, a i ^ (3 / 4 : ℝ) * b i)
      ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, Real.sqrt (a i) * b i ^ 2) := h1
    _ ≤ Real.sqrt (∑ i ∈ s, a i) *
          ((∑ i ∈ s, a i) ^ (1 / 4 : ℝ) * (∑ i ∈ s, b i ^ 4) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h3.trans_eq h4) (Real.sqrt_nonneg _)
    _ = ((∑ i ∈ s, a i) ^ (1 / 2 : ℝ) * (∑ i ∈ s, a i) ^ (1 / 4 : ℝ)) *
          (∑ i ∈ s, b i ^ 4) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = (∑ i ∈ s, a i) ^ (3 / 4 : ℝ) * (∑ i ∈ s, b i ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add' ha_sum_nn (by norm_num)]
        congr 2; norm_num

private lemma one_sub_rpow_three_fourths_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ (3 / 4 : ℝ) ≤ 1 - (3 / 4 : ℝ) * x := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h34 : 0 ≤ 1 - (3 / 4 : ℝ) * x := by linarith
  have hpoly : (1 - x) ^ 3 ≤ (1 - (3 / 4 : ℝ) * x) ^ 4 := by
    have hdiff : (1 - (3 / 4 : ℝ) * x) ^ 4 - (1 - x) ^ 3 =
        x ^ 2 / 256 * ((9 * x - 88 / 9) ^ 2 + 32 / 81) := by ring
    have hnn : 0 ≤ x ^ 2 / 256 * ((9 * x - 88 / 9) ^ 2 + 32 / 81) := by positivity
    exact sub_nonneg.mp (hdiff ▸ hnn)
  have h4 : ((1 - x) ^ (3 / 4 : ℝ)) ^ 4 ≤ (1 - (3 / 4 : ℝ) * x) ^ 4 := by
    rw [← Real.rpow_natCast ((1 - x) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul h1x]
    norm_num
    exact hpoly
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) h34 h4

/-- Geometric tail bound `∑_{d ∈ S} r ^ d ≤ 2 * r` when `0 ≤ r ≤ 1/2` and `∀ d ∈ S, 1 ≤ d`. -/
lemma geom_tail_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (S : Finset ℕ)
    (hS0 : ∀ d ∈ S, 1 ≤ d) :
    (∑ d ∈ S, r ^ d) ≤ 2 * r := by
  by_cases hS : S.Nonempty
  · let M := S.max' hS
    have hsub : S ⊆ Finset.Icc 1 M := fun d hd ↦
      Finset.mem_Icc.mpr ⟨hS0 d hd, Finset.le_max' S d hd⟩
    have hle : (∑ d ∈ S, r ^ d) ≤ ∑ d ∈ Finset.Icc 1 M, r ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ pow_nonneg hr0 d
    have hgeom : (1 - r) * (∑ d ∈ Finset.Icc 1 M, r ^ d) = r - r ^ (M + 1) := by
      have h1 : (∑ d ∈ Finset.Icc 1 M, r ^ d) = ∑ d ∈ Finset.range M, r ^ (d + 1) := by
        clear hle hsub
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
      rw [h1]
      clear h1 hle hsub
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hpos : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hsum_pos : 0 ≤ ∑ d ∈ Finset.Icc 1 M, r ^ d :=
      Finset.sum_nonneg fun d _ ↦ pow_nonneg hr0 d
    have hrpow : 0 ≤ r ^ (M + 1) := pow_nonneg hr0 _
    have hmul : (1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 M, r ^ d) ≤ r := by
      calc (1 / 2 : ℝ) * (∑ d ∈ Finset.Icc 1 M, r ^ d)
          ≤ (1 - r) * (∑ d ∈ Finset.Icc 1 M, r ^ d) :=
            mul_le_mul_of_nonneg_right hpos hsum_pos
        _ = r - r ^ (M + 1) := hgeom
        _ ≤ r := by linarith
    exact hle.trans (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    linarith

/-- If a prime `p` is not in `q.primeFactors` for `1 ≤ q`, then `padicValNat p q = 0`. -/
lemma padicValNat_eq_zero_of_not_mem_primeFactors {p q : ℕ} (hp : p.Prime)
    (hq : 1 ≤ q) (hnp : p ∉ q.primeFactors) : padicValNat p q = 0 := by
  by_contra h
  apply hnp
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩
  by_contra hdvd
  have hm : multiplicity p q = 0 := multiplicity_eq_zero_of_not_dvd hdvd
  exact h (by simpa [padicValNat] using hm)

private lemma barrierQuality_eq_of_components {G₁ G₂ : BipartiteGCDGraph} (δ₀ : ℝ)
    (hw : G₁.weight = G₂.weight) (hV : G₁.leftVerts = G₂.leftVerts)
    (hW : G₁.rightVerts = G₂.rightVerts) (hE : G₁.edges = G₂.edges)
    (hP : G₁.primes = G₂.primes)
    (hval : ∀ p ∈ G₁.primes, G₁.leftVal p = G₂.leftVal p ∧ G₁.rightVal p = G₂.rightVal p) :
    G₁.barrierQuality δ₀ = G₂.barrierQuality δ₀ := by
  have hLM : G₁.leftMass = G₂.leftMass := by
    rw [BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.leftMass_eq, hw, hV]
  have hRM : G₁.rightMass = G₂.rightMass := by
    rw [BipartiteGCDGraph.rightMass_eq, BipartiteGCDGraph.rightMass_eq, hw, hW]
  have hEM : G₁.edgeMass = G₂.edgeMass := by
    rw [BipartiteGCDGraph.edgeMass_eq, BipartiteGCDGraph.edgeMass_eq, hw, hE]
  have hED : G₁.edgeDensity = G₂.edgeDensity := by
    rw [BipartiteGCDGraph.edgeDensity_eq, BipartiteGCDGraph.edgeDensity_eq, hEM, hLM, hRM]
  have hVP : G₁.valDiffPenalty = G₂.valDiffPenalty := by
    rw [BipartiteGCDGraph.valDiffPenalty_eq, BipartiteGCDGraph.valDiffPenalty_eq, hP]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : p ∈ G₁.primes := hP ▸ hp
    rw [(hval p hp1).1, (hval p hp1).2]
  rw [BipartiteGCDGraph.barrierQuality_eq, BipartiteGCDGraph.barrierQuality_eq,
    hED, hLM, hRM, hVP]

/-- Split an off-diagonal double sum over `S` into upper and lower diagonal shift slices. -/
lemma sum_offdiag_split_le (S : Finset ℕ) (M_idx : ℕ) (hM : ∀ x ∈ S, x ≤ M_idx)
    {f : ℕ → ℕ → ℝ} (hf_nn : ∀ k l, 0 ≤ f k l) :
    (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ l ≠ k), f k l) ≤
      (∑ d ∈ Finset.Icc 1 M_idx, ∑ k ∈ S.filter (fun k ↦ k + d ∈ S), f k (k + d)) +
      (∑ d ∈ Finset.Icc 1 M_idx, ∑ l ∈ S.filter (fun l ↦ l + d ∈ S), f (l + d) l) := by
  have hterm_split : ∀ k ∈ S,
      (∑ l ∈ S.filter (fun l ↦ l ≠ k), f k l) =
        (∑ l ∈ S.filter (fun l ↦ k < l), f k l) +
        (∑ l ∈ S.filter (fun l ↦ l < k), f k l) := fun k _ ↦ by
    have h1 : S.filter (fun l ↦ l ≠ k) =
        S.filter (fun l ↦ k < l) ∪ S.filter (fun l ↦ l < k) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hl : l ∈ S <;> simp [hl]; omega
    rw [h1, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro l hl1 hl2; simp only [Finset.mem_filter] at hl1 hl2; omega
  rw [Finset.sum_congr rfl hterm_split, Finset.sum_add_distrib]
  have hup :
      (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), f k l) ≤
        ∑ d ∈ Finset.Icc 1 M_idx, ∑ k ∈ S.filter (fun k ↦ k + d ∈ S), f k (k + d) := by
    have h1 :
        (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ k < l), f k l) ≤
          ∑ k ∈ S, ∑ d ∈ Finset.Icc 1 M_idx, if k + d ∈ S then f k (k + d) else 0 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hinj :
          ∑ l ∈ S.filter (fun l ↦ k < l), f k l =
            ∑ d ∈ (S.filter (fun l ↦ k < l)).image (fun l ↦ l - k),
              if k + d ∈ S then f k (k + d) else 0 := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hkl := (Finset.mem_filter.mp hl).2
          have hlS := (Finset.mem_filter.mp hl).1
          rw [Nat.add_sub_cancel' hkl.le, ite_eq_left_iff.mpr (fun h ↦ absurd hlS h)]
        · intro l₁ hl₁ l₂ hl₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
          dsimp only at heq; omega
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun d _ _ ↦ ?_)
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
        simp only [Finset.mem_filter] at hl
        have hlM : l ≤ M_idx := hM l hl.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · split_ifs
        · exact hf_nn k (k + d)
        · exact le_rfl
    refine h1.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_filter]
  have hdn :
      (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ l < k), f k l) ≤
        ∑ d ∈ Finset.Icc 1 M_idx, ∑ l ∈ S.filter (fun l ↦ l + d ∈ S), f (l + d) l := by
    have hswap :
        (∑ k ∈ S, ∑ l ∈ S.filter (fun l ↦ l < k), f k l) =
          ∑ l ∈ S, ∑ k ∈ S.filter (fun k ↦ l < k), f k l := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    have h1 :
        (∑ l ∈ S, ∑ k ∈ S.filter (fun k ↦ l < k), f k l) ≤
          ∑ l ∈ S, ∑ d ∈ Finset.Icc 1 M_idx, if l + d ∈ S then f (l + d) l else 0 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hinj :
          ∑ k ∈ S.filter (fun k ↦ l < k), f k l =
            ∑ d ∈ (S.filter (fun k ↦ l < k)).image (fun k ↦ k - l),
              if l + d ∈ S then f (l + d) l else 0 := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hlk := (Finset.mem_filter.mp hk).2
          have hkS := (Finset.mem_filter.mp hk).1
          rw [Nat.add_sub_cancel' hlk.le, ite_eq_left_iff.mpr (fun h ↦ absurd hkS h)]
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
          dsimp only at heq; omega
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun d _ _ ↦ ?_)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
        simp only [Finset.mem_filter] at hk
        have hkM : k ≤ M_idx := hM k hk.1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · split_ifs
        · exact hf_nn (l + d) l
        · exact le_rfl
    refine (hswap.symm ▸ h1).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_filter]
  exact add_le_add hup hdn

/-- Shift-slice upper bound for `∑_{k ∈ T} τ k` under `l^{3/4}` decay in `d`. -/
lemma sum_shift_slice_le (T : Finset ℕ) {a b : ℕ → ℝ} {τ : ℕ → ℝ}
    {p d : ℕ} (hp_pos : (0 : ℝ) < p) {B : ℝ} (hB_nn : 0 ≤ B)
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (ha_sum : ∑ k ∈ T, a k ≤ B) (hb_sum : ∑ k ∈ T, b k ≤ B)
    (hab_up : ∀ k ∈ T, a k * b k ≤ B ^ 2)
    (hτ_le : ∀ k ∈ T,
      τ k ≤ (a k * b k) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 16 : ℝ) * (d : ℝ))) :
    (∑ k ∈ T, τ k) ≤ ((p : ℝ) ^ (-(3 / 16 : ℝ))) ^ d * (Real.sqrt B * B) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 16 : ℝ))
  have hr_eq : (p : ℝ) ^ (-(3 / 16 : ℝ) * (d : ℝ)) = r ^ d := by
    simp only [r, ← Real.rpow_natCast _ d, ← Real.rpow_mul hp_pos.le]
  calc ∑ k ∈ T, τ k
      ≤ ∑ k ∈ T, (a k * b k) ^ (3 / 4 : ℝ) * r ^ d := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          simpa only [hr_eq] using hτ_le k hk
    _ = ∑ k ∈ T, (a k * b k) ^ (1 / 4 : ℝ) * Real.sqrt (a k * b k) * r ^ d := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (mul_nonneg (ha_nn k) (hb_nn k)) (by norm_num)]
          congr 3; norm_num
    _ ≤ ∑ k ∈ T, Real.sqrt B * Real.sqrt (a k * b k) * r ^ d := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (by positivity)
          calc (a k * b k) ^ (1 / 4 : ℝ)
              ≤ (B ^ 2) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (mul_nonneg (ha_nn k) (hb_nn k)) (hab_up k hk) (by norm_num)
            _ = Real.sqrt B := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast B 2, ← Real.rpow_mul hB_nn]
                norm_num
    _ = r ^ d * Real.sqrt B * ∑ k ∈ T, Real.sqrt (a k * b k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ r ^ d * Real.sqrt B * (Real.sqrt (∑ k ∈ T, a k) * Real.sqrt (∑ k ∈ T, b k)) :=
          mul_le_mul_of_nonneg_left
            (sum_rpow_half_mul_le T (fun k _ ↦ ha_nn k) (fun k _ ↦ hb_nn k)) (by positivity)
    _ ≤ r ^ d * Real.sqrt B * (Real.sqrt B * Real.sqrt B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt ha_sum)
            (Real.sqrt_le_sqrt hb_sum) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = r ^ d * (Real.sqrt B * B) := by
          rw [mul_assoc (r ^ d), ← mul_assoc (Real.sqrt B), Real.mul_self_sqrt hB_nn, mul_comm B]

private lemma sum_erase_rpow_three_fourths_le (S_vals : Finset ℕ) (k₀ : ℕ)
    {γ τ : ℕ → ℝ} {p : ℕ} {ε : ℝ} (hp_pos : (0 : ℝ) < p)
    (hp_34_le : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 16777216)
    (hγ_nn : ∀ l, 0 ≤ γ l) (hγ_sum : ∑ l ∈ S_vals.erase k₀, γ l ≤ ε) (hε_nn : 0 ≤ ε)
    (hτ_le : ∀ l ∈ S_vals.erase k₀,
      τ l ≤ γ l ^ (3 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k₀ : ℝ) - (l : ℝ))|)) :
    (∑ l ∈ S_vals.erase k₀, τ l) ≤
      (4 : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 16 : ℝ)) * ε ^ (3 / 4 : ℝ) := by
  let r : ℝ := (p : ℝ) ^ (-(3 / 16 : ℝ))
  have hsum_w4 :
      (∑ l ∈ S_vals.erase k₀, ((p : ℝ) ^ (-(3 / 16 : ℝ) * |((k₀ : ℝ) - (l : ℝ))|)) ^ 4) ≤
        4 * r ^ 4 := by
    have hpart : S_vals.erase k₀ =
        (S_vals.erase k₀).filter (fun l ↦ k₀ < l) ∪
        (S_vals.erase k₀).filter (fun l ↦ l < k₀) := by
      ext l
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      by_cases hl : l ∈ S_vals <;> simp [hl]; omega
    rw [hpart, Finset.sum_union]
    · have hw4_eq : ∀ l : ℕ, ((p : ℝ) ^ (-(3 / 16 : ℝ) * |((k₀ : ℝ) - (l : ℝ))|)) ^ 4 =
          (r ^ 4) ^ (Int.natAbs ((k₀ : ℤ) - (l : ℤ))) := fun l ↦ by
        have habs : |((k₀ : ℝ) - (l : ℝ))| = (Int.natAbs ((k₀ : ℤ) - (l : ℤ)) : ℝ) := by
          rw [show (k₀ : ℝ) - (l : ℝ) = (((k₀ : ℤ) - (l : ℤ) : ℤ) : ℝ) by push_cast; ring,
            ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]
        simp only [r]
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_natCast _ (Int.natAbs _), ← Real.rpow_mul hp_pos.le]
        congr 1; ring
      simp_rw [hw4_eq]
      have hr4 : r ^ 4 = (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
        simp only [r, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]; norm_num
      have h_gt :
          (∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ k₀ < l),
            (r ^ 4) ^ Int.natAbs ((k₀ : ℤ) - (l : ℤ))) ≤ 2 * r ^ 4 := by
        have hinj :
            (∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ k₀ < l),
              (r ^ 4) ^ Int.natAbs ((k₀ : ℤ) - (l : ℤ))) =
              ∑ d ∈ ((S_vals.erase k₀).filter (fun l ↦ k₀ < l)).image (fun l ↦ l - k₀),
                (r ^ 4) ^ d := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hkl : k₀ < l := (Finset.mem_filter.mp hl).2
            have hnat : Int.natAbs ((k₀ : ℤ) - (l : ℤ)) = l - k₀ := by omega
            rw [hnat]
          · intro l₁ hl₁ l₂ hl₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
            dsimp only at heq; omega
        rw [hinj]
        refine geom_tail_sum_le (by positivity) (by linarith [hp_34_le, hr4]) _ fun d hd ↦ ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
        have hkl := (Finset.mem_filter.mp hl).2; omega
      have h_lt :
          (∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ l < k₀),
            (r ^ 4) ^ Int.natAbs ((k₀ : ℤ) - (l : ℤ))) ≤ 2 * r ^ 4 := by
        have hinj :
            (∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ l < k₀),
              (r ^ 4) ^ Int.natAbs ((k₀ : ℤ) - (l : ℤ))) =
              ∑ d ∈ ((S_vals.erase k₀).filter (fun l ↦ l < k₀)).image (fun l ↦ k₀ - l),
                (r ^ 4) ^ d := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hkl : l < k₀ := (Finset.mem_filter.mp hl).2
            have hnat : Int.natAbs ((k₀ : ℤ) - (l : ℤ)) = k₀ - l := by omega
            rw [hnat]
          · intro l₁ hl₁ l₂ hl₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
            dsimp only at heq; omega
        rw [hinj]
        refine geom_tail_sum_le (by positivity) (by linarith [hp_34_le, hr4]) _ fun d hd ↦ ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
        have hkl := (Finset.mem_filter.mp hl).2; omega
      linarith
    · rw [Finset.disjoint_left]
      intro l hl1 hl2; simp only [Finset.mem_filter] at hl1 hl2; omega
  calc ∑ l ∈ S_vals.erase k₀, τ l
      ≤ ∑ l ∈ S_vals.erase k₀,
          γ l ^ (3 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k₀ : ℝ) - (l : ℝ))|) :=
          Finset.sum_le_sum hτ_le
    _ ≤ (∑ l ∈ S_vals.erase k₀, γ l) ^ (3 / 4 : ℝ) *
          (∑ l ∈ S_vals.erase k₀,
            ((p : ℝ) ^ (-(3 / 16 : ℝ) * |((k₀ : ℝ) - (l : ℝ))|)) ^ 4) ^ (1 / 4 : ℝ) :=
          sum_rpow_three_fourths_mul_le _ (fun l _ ↦ hγ_nn l) (fun _ _ ↦ by positivity)
    _ ≤ ε ^ (3 / 4 : ℝ) * (4 * r ^ 4) ^ (1 / 4 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun l _ ↦ hγ_nn l) hγ_sum (by norm_num))
            (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_w4 (by norm_num))
            (by positivity) (by positivity)
    _ = (4 : ℝ) ^ (1 / 4 : ℝ) * r * ε ^ (3 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (pow_nonneg (by positivity) 4),
            ← Real.rpow_natCast r 4, ← Real.rpow_mul (by positivity)]
          norm_num; ring

/-- Existence of a quality-maximizing subgraph `G` of `G₀` whose prime set lies in
`G₀.primePool` and which cannot be strictly improved or extended at any prime
`p ∈ G.primePool \ G.primes`. -/
theorem exists_maximal_barrierQuality_subgraph (G₀ : BipartiteGCDGraph) (δ₀ : ℝ)
    (hG₀ : 0 < G₀.barrierQuality δ₀) :
    ∃ G : BipartiteGCDGraph, isSubgraph G G₀ ∧ G.primes ⊆ G₀.primePool ∧
      G₀.barrierQuality δ₀ ≤ G.barrierQuality δ₀ ∧ 0 < G.barrierQuality δ₀ ∧
      ∀ (p k l : ℕ) (hp : p.Prime) (hp_not : p ∉ G.primes), p ∈ G.primePool →
        (G.subGraphAt p k l hp hp_not).barrierQuality δ₀ < G.barrierQuality δ₀ := by
  classical
  let T := G₀.leftVerts.powerset ×ˢ G₀.rightVerts.powerset ×ˢ
    G₀.edges.powerset ×ˢ G₀.primePool.powerset
  let lv : Finset ℕ → ℕ → ℕ := fun V p ↦
    if p ∈ G₀.primes then G₀.leftVal p else if h : V.Nonempty then padicValNat p h.choose else 0
  let rv : Finset ℕ → ℕ → ℕ := fun W p ↦
    if p ∈ G₀.primes then G₀.rightVal p else if h : W.Nonempty then padicValNat p h.choose else 0
  let T_good := T.filter fun t ↦
    (∀ e ∈ t.2.2.1, e.1 ∈ t.1 ∧ e.2 ∈ t.2.1) ∧
    (∀ p ∈ t.2.2.2, p.Prime) ∧
    G₀.primes ⊆ t.2.2.2 ∧
    (∀ p ∈ t.2.2.2, (∀ v ∈ t.1, padicValNat p v = lv t.1 p) ∧
      (∀ w ∈ t.2.1, padicValNat p w = rv t.2.1 p))
  have ht₀ : (G₀.leftVerts, G₀.rightVerts, G₀.edges, G₀.primes) ∈ T_good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
        Finset.mem_powerset.mpr G₀.primes_subset_primePool⟩⟩⟩,
      G₀.edges_mem, G₀.primes_prime, Finset.Subset.rfl, fun p hp ↦ ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩⟩
    · simp only [lv, hp, ↓reduceIte]
      exact G₀.left_padicVal p hp v hv
    · simp only [rv, hp, ↓reduceIte]
      exact G₀.right_padicVal p hp w hw
  let toGraph : ∀ t ∈ T_good, BipartiteGCDGraph := fun t ht ↦
    let hT := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    let hT2 := Finset.mem_product.mp hT.2
    let hG := (Finset.mem_filter.mp ht).2
    { weight := G₀.weight
      weight_nonneg := G₀.weight_nonneg
      leftVerts := t.1
      rightVerts := t.2.1
      left_pos := fun v hv ↦ G₀.left_pos v (Finset.mem_powerset.mp hT.1 hv)
      right_pos := fun w hw ↦ G₀.right_pos w (Finset.mem_powerset.mp hT2.1 hw)
      edges := t.2.2.1
      edges_mem := hG.1
      primes := t.2.2.2
      primes_prime := hG.2.1
      leftVal := lv t.1
      rightVal := rv t.2.1
      left_padicVal := fun p hp v hv ↦ (hG.2.2.2 p hp).1 v hv
      right_padicVal := fun p hp w hw ↦ (hG.2.2.2 p hp).2 w hw }
  let qVal : (Finset ℕ × Finset ℕ × Finset (ℕ × ℕ) × Finset ℕ) → ℝ := fun t ↦
    if h : t ∈ T_good then (toGraph t h).barrierQuality δ₀ else 0
  obtain ⟨t₁, ht₁, ht₁_max⟩ := T_good.exists_max_image qVal ⟨_, ht₀⟩
  let Q_max := qVal t₁
  let T_top := T_good.filter (fun t ↦ qVal t = Q_max)
  have ht₁_top : t₁ ∈ T_top := Finset.mem_filter.mpr ⟨ht₁, rfl⟩
  obtain ⟨t_star, ht_star_top, ht_star_card⟩ :=
    T_top.exists_max_image (fun t ↦ t.2.2.2.card) ⟨t₁, ht₁_top⟩
  have ht_star_good : t_star ∈ T_good := (Finset.mem_filter.mp ht_star_top).1
  have hq_star : qVal t_star = Q_max := (Finset.mem_filter.mp ht_star_top).2
  let G := toGraph t_star ht_star_good
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · have hT := Finset.mem_product.mp (Finset.mem_filter.mp ht_star_good).1
    have hT2 := Finset.mem_product.mp hT.2
    have hT3 := Finset.mem_product.mp hT2.2
    have hG := (Finset.mem_filter.mp ht_star_good).2
    refine ⟨rfl, Finset.mem_powerset.mp hT.1, Finset.mem_powerset.mp hT2.1,
      Finset.mem_powerset.mp hT3.1, hG.2.2.1, fun p hp ↦ ?_⟩
    exact ⟨by simp [G, toGraph, lv, hp], by simp [G, toGraph, rv, hp]⟩
  · have hT := Finset.mem_product.mp (Finset.mem_filter.mp ht_star_good).1
    have hT2 := Finset.mem_product.mp hT.2
    have hT3 := Finset.mem_product.mp hT2.2
    exact Finset.mem_powerset.mp hT3.2
  · have hG₀_eq : (toGraph _ ht₀).barrierQuality δ₀ = G₀.barrierQuality δ₀ := by
      refine barrierQuality_eq_of_components δ₀ rfl rfl rfl rfl rfl fun p hp ↦ ?_
      exact ⟨by simp [toGraph, lv, hp], by simp [toGraph, rv, hp]⟩
    have h1 := ht₁_max _ ht₀
    simp only [qVal, ht₀, ↓reduceDIte, hG₀_eq] at h1
    have h2 : G.barrierQuality δ₀ = Q_max := by
      simpa [qVal, ht_star_good, G] using hq_star
    linarith
  · have hG₀_eq : (toGraph _ ht₀).barrierQuality δ₀ = G₀.barrierQuality δ₀ := by
      refine barrierQuality_eq_of_components δ₀ rfl rfl rfl rfl rfl fun p hp ↦ ?_
      exact ⟨by simp [toGraph, lv, hp], by simp [toGraph, rv, hp]⟩
    have h1 := ht₁_max _ ht₀
    simp only [qVal, ht₀, ↓reduceDIte, hG₀_eq] at h1
    have h2 : G.barrierQuality δ₀ = Q_max := by
      simpa [qVal, ht_star_good, G] using hq_star
    linarith
  · intro p k l hp hp_not hp_pool
    let H := G.subGraphAt p k l hp hp_not
    by_cases hH_ne : H.leftVerts.Nonempty ∧ H.rightVerts.Nonempty
    · have hG_pool_sub : G.primePool ⊆ G₀.primePool := by
        have hT := Finset.mem_product.mp (Finset.mem_filter.mp ht_star_good).1
        have hT2 := Finset.mem_product.mp hT.2
        have hT3 := Finset.mem_product.mp hT2.2
        intro q hq
        rw [BipartiteGCDGraph.primePool_eq] at hq
        simp only [Finset.mem_union, Finset.mem_biUnion] at hq
        rcases hq with (hq | ⟨v, hv, hqv⟩) | ⟨w, hw, hqw⟩
        · exact Finset.mem_powerset.mp hT3.2 hq
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨v, Finset.mem_powerset.mp hT.1 hv, hqv⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,
            Finset.mem_powerset.mp hT2.1 hw, hqw⟩)
      have hp_pool0 : p ∈ G₀.primePool := hG_pool_sub hp_pool
      have hp_not0 : p ∉ G₀.primes := fun h ↦
        hp_not ((Finset.mem_filter.mp ht_star_good).2.2.2.1 h)
      let t' := (H.leftVerts, H.rightVerts, H.edges, H.primes)
      have ht'_mem : t' ∈ T_good := by
        have hT := Finset.mem_product.mp (Finset.mem_filter.mp ht_star_good).1
        have hT2 := Finset.mem_product.mp hT.2
        have hT3 := Finset.mem_product.mp hT2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
          Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ _)
            (Finset.mem_powerset.mp hT.1)),
          Finset.mem_product.mpr ⟨
          Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ _)
            (Finset.mem_powerset.mp hT2.1)),
          Finset.mem_product.mpr ⟨
          Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ _)
            (Finset.mem_powerset.mp hT3.1)),
          Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
            ⟨hp_pool0, Finset.mem_powerset.mp hT3.2⟩)⟩⟩⟩,
          H.edges_mem, H.primes_prime,
          Finset.Subset.trans (Finset.mem_filter.mp ht_star_good).2.2.2.1
            (Finset.subset_insert p G.primes),
          fun q hq ↦ ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩⟩
        · have hq' : q = p ∨ q ∈ G.primes := by
            simpa [t', H, BipartiteGCDGraph.subGraphAt_primes] using Finset.mem_insert.mp hq
          rcases hq' with rfl | hqG
          · have hvk : padicValNat q v = k := (Finset.mem_filter.mp hv).2
            have hlv_p : lv t'.1 q = k := by
              change (if q ∈ G₀.primes then G₀.leftVal q
                else if h : t'.1.Nonempty then padicValNat q h.choose else 0) = k
              dsimp only [t']; simp only [hp_not0, ↓reduceIte, hH_ne.1, ↓reduceDIte]
              exact (Finset.mem_filter.mp hH_ne.1.choose_spec).2
            rw [hvk, hlv_p]
          · have hvG : v ∈ G.leftVerts := (Finset.mem_filter.mp hv).1
            rw [G.left_padicVal q hqG v hvG]
            by_cases hq0 : q ∈ G₀.primes
            · have hG_eq := ((Finset.mem_filter.mp ht_star_good).2.2.2.2 q hqG).1 v hvG
              rw [G.left_padicVal q hqG v hvG] at hG_eq
              simpa only [lv, hq0, ↓reduceIte] using hG_eq
            · have hlv_q : lv t'.1 q = G.leftVal q := by
                change (if q ∈ G₀.primes then G₀.leftVal q
                  else if h : t'.1.Nonempty then padicValNat q h.choose else 0) = G.leftVal q
                dsimp only [t']; simp only [hq0, ↓reduceIte, hH_ne.1, ↓reduceDIte]
                exact G.left_padicVal q hqG _ (Finset.mem_filter.mp hH_ne.1.choose_spec).1
              exact hlv_q.symm
        · have hq' : q = p ∨ q ∈ G.primes := by
            simpa [t', H, BipartiteGCDGraph.subGraphAt_primes] using Finset.mem_insert.mp hq
          rcases hq' with rfl | hqG
          · have hwl : padicValNat q w = l := (Finset.mem_filter.mp hw).2
            have hrv_p : rv t'.2.1 q = l := by
              change (if q ∈ G₀.primes then G₀.rightVal q
                else if h : t'.2.1.Nonempty then padicValNat q h.choose else 0) = l
              dsimp only [t']; simp only [hp_not0, ↓reduceIte, hH_ne.2, ↓reduceDIte]
              exact (Finset.mem_filter.mp hH_ne.2.choose_spec).2
            rw [hwl, hrv_p]
          · have hwG : w ∈ G.rightVerts := (Finset.mem_filter.mp hw).1
            rw [G.right_padicVal q hqG w hwG]
            by_cases hq0 : q ∈ G₀.primes
            · have hG_eq := ((Finset.mem_filter.mp ht_star_good).2.2.2.2 q hqG).2 w hwG
              rw [G.right_padicVal q hqG w hwG] at hG_eq
              simpa only [rv, hq0, ↓reduceIte] using hG_eq
            · have hrv_q : rv t'.2.1 q = G.rightVal q := by
                change (if q ∈ G₀.primes then G₀.rightVal q
                  else if h : t'.2.1.Nonempty then padicValNat q h.choose else 0) = G.rightVal q
                dsimp only [t']; simp only [hq0, ↓reduceIte, hH_ne.2, ↓reduceDIte]
                exact G.right_padicVal q hqG _ (Finset.mem_filter.mp hH_ne.2.choose_spec).1
              exact hrv_q.symm
      have hH_eq : (toGraph t' ht'_mem).barrierQuality δ₀ = H.barrierQuality δ₀ := by
        refine barrierQuality_eq_of_components δ₀ rfl rfl rfl rfl rfl fun q hq ↦ ?_
        have hqG_or : q = p ∨ q ∈ G.primes := by
          simpa [t', H, BipartiteGCDGraph.subGraphAt_primes] using Finset.mem_insert.mp hq
        rcases hqG_or with rfl | hqG
        · constructor
          · have hlv_p : lv t'.1 q = k := by
              change (if q ∈ G₀.primes then G₀.leftVal q
                else if h : t'.1.Nonempty then padicValNat q h.choose else 0) = k
              dsimp only [t']; simp only [hp_not0, ↓reduceIte, hH_ne.1, ↓reduceDIte]
              exact (Finset.mem_filter.mp hH_ne.1.choose_spec).2
            change lv t'.1 q = Function.update G.leftVal q k q
            rw [hlv_p, Function.update_self]
          · have hrv_p : rv t'.2.1 q = l := by
              change (if q ∈ G₀.primes then G₀.rightVal q
                else if h : t'.2.1.Nonempty then padicValNat q h.choose else 0) = l
              dsimp only [t']; simp only [hp_not0, ↓reduceIte, hH_ne.2, ↓reduceDIte]
              exact (Finset.mem_filter.mp hH_ne.2.choose_spec).2
            change rv t'.2.1 q = Function.update G.rightVal q l q
            rw [hrv_p, Function.update_self]
        · have hne : q ≠ p := fun h ↦ hp_not (h ▸ hqG)
          have hchL := (Finset.mem_filter.mp hH_ne.1.choose_spec).1
          have hchR := (Finset.mem_filter.mp hH_ne.2.choose_spec).1
          constructor
          · change lv t'.1 q = Function.update G.leftVal p k q
            rw [Function.update_of_ne hne]
            by_cases hq0 : q ∈ G₀.primes
            · have hG_eq := ((Finset.mem_filter.mp ht_star_good).2.2.2.2 q hqG).1
                hH_ne.1.choose hchL
              rw [G.left_padicVal q hqG _ hchL] at hG_eq
              simpa only [lv, hq0, ↓reduceIte] using hG_eq.symm
            · change (if q ∈ G₀.primes then G₀.leftVal q
                else if h : t'.1.Nonempty then padicValNat q h.choose else 0) = G.leftVal q
              dsimp only [t']; simp only [hq0, ↓reduceIte, hH_ne.1, ↓reduceDIte]
              exact G.left_padicVal q hqG _ (Finset.mem_filter.mp hH_ne.1.choose_spec).1
          · change rv t'.2.1 q = Function.update G.rightVal p l q
            rw [Function.update_of_ne hne]
            by_cases hq0 : q ∈ G₀.primes
            · have hG_eq := ((Finset.mem_filter.mp ht_star_good).2.2.2.2 q hqG).2
                hH_ne.2.choose hchR
              rw [G.right_padicVal q hqG _ hchR] at hG_eq
              simpa only [rv, hq0, ↓reduceIte] using hG_eq.symm
            · change (if q ∈ G₀.primes then G₀.rightVal q
                else if h : t'.2.1.Nonempty then padicValNat q h.choose else 0) = G.rightVal q
              dsimp only [t']; simp only [hq0, ↓reduceIte, hH_ne.2, ↓reduceDIte]
              exact G.right_padicVal q hqG _ (Finset.mem_filter.mp hH_ne.2.choose_spec).1
      have hle : H.barrierQuality δ₀ ≤ G.barrierQuality δ₀ := by
        have h1 := ht₁_max t' ht'_mem
        have h2 : qVal t_star = Q_max := hq_star
        simp only [qVal, ht'_mem, ↓reduceDIte, hH_eq] at h1
        simp only [qVal, ht_star_good, ↓reduceDIte] at h2
        exact h1.trans_eq h2.symm
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have ht'_top : t' ∈ T_top := by
        refine Finset.mem_filter.mpr ⟨ht'_mem, ?_⟩
        simp only [qVal, ht'_mem, ↓reduceDIte, hH_eq]
        have hG_eq : G.barrierQuality δ₀ = Q_max := by
          simpa [qVal, ht_star_good, G] using hq_star
        exact heq.trans hG_eq
      have hcard := ht_star_card t' ht'_top
      have hcard_eq : t'.2.2.2.card = G.primes.card + 1 := by
        simp [t', H, BipartiteGCDGraph.subGraphAt_primes, Finset.card_insert_of_notMem hp_not, G,
          toGraph]
      have hG_card : t_star.2.2.2.card = G.primes.card := rfl
      omega
    · have h0 : H.barrierQuality δ₀ = 0 := by
        rw [not_and_or] at hH_ne
        rcases hH_ne with hL | hR
        · have hLV : H.leftVerts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
          have hLM : H.leftMass = 0 := by simp [BipartiteGCDGraph.leftMass_eq, hLV]
          simp [BipartiteGCDGraph.barrierQuality_eq, hLM]
        · have hRV : H.rightVerts = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
          have hRM : H.rightMass = 0 := by simp [BipartiteGCDGraph.rightMass_eq, hRV]
          simp [BipartiteGCDGraph.barrierQuality_eq, hRM]
      rw [h0]
      have h2 : G.barrierQuality δ₀ = Q_max := by
        simpa [qVal, ht_star_good, G] using hq_star
      have h1 := ht₁_max _ ht₀
      have hG₀_eq : (toGraph _ ht₀).barrierQuality δ₀ = G₀.barrierQuality δ₀ := by
        refine barrierQuality_eq_of_components δ₀ rfl rfl rfl rfl rfl fun p hp ↦ ?_
        exact ⟨by simp [toGraph, lv, hp], by simp [toGraph, rv, hp]⟩
      simp only [qVal, ht₀, ↓reduceDIte, hG₀_eq] at h1
      linarith

/-- Koukoulopoulos–Maynard prime $p$-adic concentration dichotomy: for a maximally good
bipartite GCD graph `G` and any prime `p > 2 ^ 32` not in `G.primes`, almost all of both
vertex-mass distributions concentrate on a single $p$-adic valuation `k₀`. -/
theorem prime_concentration_of_maximal_barrierQuality (G : BipartiteGCDGraph) (δ₀ : ℝ)
    (hG : 0 < G.barrierQuality δ₀)
    (hmax : ∀ (p k l : ℕ) (hp : p.Prime) (hp_not : p ∉ G.primes), p ∈ G.primePool →
      (G.subGraphAt p k l hp hp_not).barrierQuality δ₀ < G.barrierQuality δ₀)
    {p : ℕ} (hp : p.Prime) (hp_not : p ∉ G.primes) (hp_large : 2 ^ 32 < p) :
    ∃ k₀ : ℕ,
      1 - (∑ v ∈ G.leftVerts with padicValNat p v = k₀, G.weight v) / G.leftMass ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      1 - (∑ w ∈ G.rightVerts with padicValNat p w = k₀, G.weight w) / G.rightMass ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
  classical
  obtain ⟨hδ_gt, hLM_pos, hRM_pos⟩ := (G.barrierQuality_pos_iff δ₀).mp hG
  let α : ℕ → ℝ := fun k ↦
    (∑ v ∈ G.leftVerts with padicValNat p v = k, G.weight v) / G.leftMass
  let β : ℕ → ℝ := fun l ↦
    (∑ w ∈ G.rightVerts with padicValNat p w = l, G.weight w) / G.rightMass
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦
    div_nonneg (Finset.sum_nonneg fun v _ ↦ G.weight_nonneg v) hLM_pos.le
  have hβ_nn : ∀ l, 0 ≤ β l := fun l ↦
    div_nonneg (Finset.sum_nonneg fun w _ ↦ G.weight_nonneg w) hRM_pos.le
  by_cases hp_pool : p ∈ G.primePool
  · let K_vals := G.leftVerts.image (padicValNat p)
    let L_vals := G.rightVerts.image (padicValNat p)
    let S_vals := K_vals ∪ L_vals
    have hα_supp : ∀ k ∉ S_vals, α k = 0 := fun k hk ↦ by
      have hk_not : k ∉ K_vals := fun h ↦ hk (Finset.mem_union_left _ h)
      have hfilt : G.leftVerts.filter (fun v ↦ padicValNat p v = k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact hk_not (Finset.mem_image.mpr ⟨v, (Finset.mem_filter.mp hv).1,
          (Finset.mem_filter.mp hv).2⟩)
      simp [α, hfilt]
    have hβ_supp : ∀ l ∉ S_vals, β l = 0 := fun l hl ↦ by
      have hl_not : l ∉ L_vals := fun h ↦ hl (Finset.mem_union_right _ h)
      have hfilt : G.rightVerts.filter (fun w ↦ padicValNat p w = l) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hl_not (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1,
          (Finset.mem_filter.mp hw).2⟩)
      simp [β, hfilt]
    have hα_sum : ∑ k ∈ S_vals, α k = 1 := by
      have hpart :
          ∑ k ∈ S_vals, ∑ v ∈ G.leftVerts with padicValNat p v = k, G.weight v = G.leftMass :=
        Finset.sum_fiberwise_of_maps_to (g := padicValNat p)
          (fun v hv ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)) G.weight
      dsimp only [α]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hpart, mul_inv_cancel₀ hLM_pos.ne']
    have hβ_sum : ∑ l ∈ S_vals, β l = 1 := by
      have hpart :
          ∑ l ∈ S_vals, ∑ w ∈ G.rightVerts with padicValNat p w = l, G.weight w = G.rightMass :=
        Finset.sum_fiberwise_of_maps_to (g := padicValNat p)
          (fun w hw ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)) G.weight
      dsimp only [β]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [hpart, mul_inv_cancel₀ hRM_pos.ne']
    have hα_le1 : ∀ k, α k ≤ 1 := fun k ↦ by
      by_cases hk : k ∈ S_vals
      · exact (Finset.single_le_sum (fun i _ ↦ hα_nn i) hk).trans_eq hα_sum
      · rw [hα_supp k hk]; exact zero_le_one
    have hβ_le1 : ∀ l, β l ≤ 1 := fun l ↦ by
      by_cases hl : l ∈ S_vals
      · exact (Finset.single_le_sum (fun j _ ↦ hβ_nn j) hl).trans_eq hβ_sum
      · rw [hβ_supp l hl]; exact zero_le_one
    let M : ℝ := G.edgeDensity - δ₀ / 2
    have hM_pos : 0 < M := sub_pos.mpr hδ_gt
    let t : ℕ → ℕ → ℝ := fun k l ↦
      max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) / M
    have ht_nn : ∀ k l, 0 ≤ t k l := fun k l ↦ div_nonneg (le_max_left _ _) hM_pos.le
    have hG_denom_pos : 0 < G.leftMass * G.rightMass := mul_pos hLM_pos hRM_pos
    have ht_bound : ∀ k l,
        t k l ^ 4 * α k * β l * (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) ≤ 1 := by
      intro k l
      have hsub_lt := hmax p k l hp hp_not hp_pool
      have hsub_bq :
          (G.subGraphAt p k l hp hp_not).barrierQuality δ₀ =
            max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) ^ 4 *
              (α k * G.leftMass) * (β l * G.rightMass) *
              ((p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) * G.valDiffPenalty) := by
        have hLM_sub : (G.subGraphAt p k l hp hp_not).leftMass = α k * G.leftMass := by
          dsimp only [α]
          rw [BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.subGraphAt_leftVerts,
            BipartiteGCDGraph.subGraphAt_weight]
          exact (div_mul_cancel₀ _ hLM_pos.ne').symm
        have hRM_sub : (G.subGraphAt p k l hp hp_not).rightMass = β l * G.rightMass := by
          dsimp only [β]
          rw [BipartiteGCDGraph.rightMass_eq, BipartiteGCDGraph.subGraphAt_rightVerts,
            BipartiteGCDGraph.subGraphAt_weight]
          exact (div_mul_cancel₀ _ hRM_pos.ne').symm
        rw [BipartiteGCDGraph.barrierQuality_eq, hLM_sub, hRM_sub,
          G.valDiffPenalty_subGraphAt p k l hp hp_not]
      have hG_bq :
          G.barrierQuality δ₀ = M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty := by
        rw [BipartiteGCDGraph.barrierQuality_eq, max_eq_right hM_pos.le]
      rw [hsub_bq, hG_bq] at hsub_lt
      have hden : 0 < M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty :=
        mul_pos (mul_pos (mul_pos (pow_pos hM_pos 4) hLM_pos) hRM_pos) G.valDiffPenalty_pos
      have hdiv :
          (max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) ^ 4 *
            (α k * G.leftMass) * (β l * G.rightMass) *
            ((p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) * G.valDiffPenalty)) /
            (M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty) ≤ 1 :=
        (div_le_one hden).mpr hsub_lt.le
      have hLHS_eq :
          t k l ^ 4 * α k * β l * (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) =
          (max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) ^ 4 *
            (α k * G.leftMass) * (β l * G.rightMass) *
            ((p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) * G.valDiffPenalty)) /
            (M ^ 4 * G.leftMass * G.rightMass * G.valDiffPenalty) := by
        simp only [t, div_pow]
        field_simp [hM_pos.ne', hLM_pos.ne', hRM_pos.ne', G.valDiffPenalty_pos.ne']
      exact hLHS_eq.symm ▸ hdiv
    have hsum_ge1 : 1 ≤ ∑ k ∈ S_vals, ∑ l ∈ S_vals, α k * β l * t k l := by
      have hedge_part :
          G.edgeMass = ∑ k ∈ S_vals, ∑ l ∈ S_vals,
            (G.subGraphAt p k l hp hp_not).edgeMass := by
        have hbij :
            G.edges = S_vals.biUnion (fun k ↦ S_vals.biUnion (fun l ↦
              (G.subGraphAt p k l hp hp_not).edges)) := by
          ext ⟨v, w⟩
          simp only [Finset.mem_biUnion, BipartiteGCDGraph.subGraphAt_edges, Finset.mem_filter]
          constructor
          · intro hvw
            have hmem := G.edges_mem ⟨v, w⟩ hvw
            exact ⟨padicValNat p v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem.1),
              padicValNat p w, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem.2),
              hvw, rfl, rfl⟩
          · rintro ⟨k, _, l, _, hvw, _, _⟩
            exact hvw
        have hdisj1 : (S_vals : Set ℕ).PairwiseDisjoint (fun k ↦ S_vals.biUnion (fun l ↦
            (G.subGraphAt p k l hp hp_not).edges)) := by
          intro k₁ _ k₂ _ hne
          refine Finset.disjoint_left.mpr fun ⟨v, w⟩ h1 h2 ↦ ?_
          simp only [Finset.mem_biUnion, BipartiteGCDGraph.subGraphAt_edges,
            Finset.mem_filter] at h1 h2
          obtain ⟨_, _, _, hk₁, _⟩ := h1
          obtain ⟨_, _, _, hk₂, _⟩ := h2
          exact hne (hk₁.symm.trans hk₂)
        have hdisj2 : ∀ k ∈ S_vals, (S_vals : Set ℕ).PairwiseDisjoint (fun l ↦
            (G.subGraphAt p k l hp hp_not).edges) := by
          intro k _ l₁ _ l₂ _ hne
          refine Finset.disjoint_left.mpr fun ⟨v, w⟩ h1 h2 ↦ ?_
          simp only [BipartiteGCDGraph.subGraphAt_edges, Finset.mem_filter] at h1 h2
          exact hne (h1.2.2.symm.trans h2.2.2)
        conv_lhs => rw [BipartiteGCDGraph.edgeMass_eq, hbij]
        rw [Finset.sum_biUnion hdisj1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_biUnion (hdisj2 k hk)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [BipartiteGCDGraph.edgeMass_eq, BipartiteGCDGraph.subGraphAt_weight]
      have hterm_eq : ∀ k ∈ S_vals, ∀ l ∈ S_vals,
          (G.subGraphAt p k l hp hp_not).edgeMass / (G.leftMass * G.rightMass) =
            α k * β l * (G.subGraphAt p k l hp hp_not).edgeDensity := fun k _ l _ ↦ by
        let H := G.subGraphAt p k l hp hp_not
        have hL0 : H.leftMass = α k * G.leftMass := by
          dsimp only [H, α]
          rw [BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.subGraphAt_leftVerts,
            BipartiteGCDGraph.subGraphAt_weight]
          exact (div_mul_cancel₀ _ hLM_pos.ne').symm
        have hR0 : H.rightMass = β l * G.rightMass := by
          dsimp only [H, β]
          rw [BipartiteGCDGraph.rightMass_eq, BipartiteGCDGraph.subGraphAt_rightVerts,
            BipartiteGCDGraph.subGraphAt_weight]
          exact (div_mul_cancel₀ _ hRM_pos.ne').symm
        by_cases hLR : H.leftMass * H.rightMass = 0
        · have hLM0 : α k * β l = 0 := by
            rw [hL0, hR0] at hLR
            have hprod0 : (α k * β l) * (G.leftMass * G.rightMass) = 0 := by linarith only [hLR]
            exact (mul_eq_zero.mp hprod0).resolve_right hG_denom_pos.ne'
          have hEM0 : H.edgeMass = 0 := by
            have h := H.edgeMass_le_leftMass_mul_rightMass
            rw [hLR] at h
            exact le_antisymm h H.edgeMass_nonneg
          simp [H, hEM0, hLM0]
        · have hα0 : α k ≠ 0 := fun h ↦ hLR (by rw [hL0, h, zero_mul, zero_mul])
          have hβ0 : β l ≠ 0 := fun h ↦ hLR (by rw [hR0, h, zero_mul, mul_zero])
          rw [BipartiteGCDGraph.edgeDensity_eq, hL0, hR0]
          field_simp [hG_denom_pos.ne', hα0, hβ0]
      have hG_ed : G.edgeDensity = ∑ k ∈ S_vals, ∑ l ∈ S_vals,
          α k * β l * (G.subGraphAt p k l hp hp_not).edgeDensity := by
        rw [BipartiteGCDGraph.edgeDensity_eq, hedge_part]
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        simpa only [div_eq_mul_inv] using hterm_eq k hk l hl
      have hsum_ab : ∑ k ∈ S_vals, ∑ l ∈ S_vals, α k * β l = 1 := by
        simp_rw [← Finset.mul_sum, hβ_sum, mul_one]
        exact hα_sum
      have hM_le : M ≤ ∑ k ∈ S_vals, ∑ l ∈ S_vals,
          α k * β l * max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) := by
        have hM_eq : M = ∑ k ∈ S_vals, ∑ l ∈ S_vals,
            α k * β l * ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← hG_ed]
          have hδ_sum : (∑ k ∈ S_vals, ∑ l ∈ S_vals, α k * β l * (δ₀ / 2)) = δ₀ / 2 := by
            simp_rw [← Finset.sum_mul, hsum_ab, one_mul]
          rw [hδ_sum]
        rw [hM_eq]
        refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (le_max_right _ _)
          (mul_nonneg (hα_nn k) (hβ_nn l))
      rw [← div_self hM_pos.ne']
      calc M / M ≤ (∑ k ∈ S_vals, ∑ l ∈ S_vals,
            α k * β l * max 0 ((G.subGraphAt p k l hp hp_not).edgeDensity - δ₀ / 2)) / M :=
            div_le_div_of_nonneg_right hM_le hM_pos.le
        _ = ∑ k ∈ S_vals, ∑ l ∈ S_vals, α k * β l * t k l := by
            simp_rw [t, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 0 < p := hp.pos; exact_mod_cast this
    have hp_32 : (2 : ℝ) ^ 32 < (p : ℝ) := by exact_mod_cast hp_large
    have hp_rpow_le : (p : ℝ) ^ (-(3 / 16 : ℝ)) ≤ 1 / 64 := by
      have h2_32 : (2 : ℝ) ^ (32 : ℝ) ≤ (p : ℝ) := by
        simpa [Real.rpow_natCast] using hp_32.le
      calc (p : ℝ) ^ (-(3 / 16 : ℝ))
          ≤ ((2 : ℝ) ^ (32 : ℝ)) ^ (-(3 / 16 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2_32 (by norm_num)
        _ = (2 : ℝ) ^ (-(6 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = 1 / 64 := by
            rw [Real.rpow_neg (by norm_num)]; norm_num
    have hp_34_le : (p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 16777216 := by
      have h2_32 : (2 : ℝ) ^ (32 : ℝ) ≤ (p : ℝ) := by
        simpa [Real.rpow_natCast] using hp_32.le
      calc (p : ℝ) ^ (-(3 / 4 : ℝ))
          ≤ ((2 : ℝ) ^ (32 : ℝ)) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2_32 (by norm_num)
        _ = (2 : ℝ) ^ (-(24 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = 1 / 16777216 := by
            rw [Real.rpow_neg (by norm_num)]; norm_num
    have hterm_rpow : ∀ k l,
        α k * β l * t k l ≤
          (α k * β l) ^ (3 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
      intro k l
      by_cases hab0 : α k * β l = 0
      · have h0 : α k * β l * t k l = 0 := by rw [hab0, zero_mul]
        rw [h0, hab0, Real.zero_rpow (by norm_num), zero_mul]
      · have hab_pos : 0 < α k * β l :=
          lt_of_le_of_ne (mul_nonneg (hα_nn k) (hβ_nn l)) (Ne.symm hab0)
        have htp := ht_bound k l
        have h4 : (α k * β l * t k l) ^ 4 ≤
            ((α k * β l) ^ (3 / 4 : ℝ) *
              (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|)) ^ 4 := by
          calc (α k * β l * t k l) ^ 4
              = (α k * β l) ^ 4 * t k l ^ 4 := by ring
            _ = (α k * β l) ^ 3 * (t k l ^ 4 * α k * β l *
                  (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|)) *
                  (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
                have hinv : (p : ℝ) ^ ((3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) *
                    (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) = 1 := by
                  rw [← Real.rpow_add hp_pos]; simp
                calc (α k * β l) ^ 4 * t k l ^ 4
                    = (α k * β l) ^ 3 * (t k l ^ 4 * α k * β l) * 1 := by ring
                  _ = _ := by rw [← hinv]; ring
            _ ≤ (α k * β l) ^ 3 * 1 * (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
                gcongr
            _ = ((α k * β l) ^ (3 / 4 : ℝ) *
                  (p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|)) ^ 4 := by
                have hA : ((α k * β l) ^ (3 / 4 : ℝ)) ^ 4 = (α k * β l) ^ 3 := by
                  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hab_pos.le]; norm_num
                have hB : ((p : ℝ) ^ (-(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))|)) ^ 4 =
                    (p : ℝ) ^ (-(3 / 4 : ℝ) * |((k : ℝ) - (l : ℝ))|) := by
                  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]; ring_nf
                conv_rhs => rw [mul_pow, hA, hB]
                ring
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
    have hdiag_bound : ∀ k l, α k * β l * t k l ≤ (α k * β l) ^ (3 / 4 : ℝ) := fun k l ↦ by
      refine (hterm_rpow k l).trans (mul_le_of_le_one_right
        (Real.rpow_nonneg (mul_nonneg (hα_nn k) (hβ_nn l)) _) ?_)
      have hle0 : -(3 / 16 : ℝ) * |((k : ℝ) - (l : ℝ))| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) hle0
    -- Step 1: Bound total off-diagonal contribution by `1/16`, forcing `∃ k₀, α k₀ * β k₀ > 3/4`.
    have hoff_total :
        (∑ k ∈ S_vals, ∑ l ∈ S_vals.filter (fun l ↦ l ≠ k), α k * β l * t k l) ≤ 1 / 16 := by
      have hS_ne : S_vals.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hα_sum
        linarith only [hα_sum]
      let M_idx := S_vals.max' hS_ne
      have hsub_off := sum_offdiag_split_le S_vals M_idx (fun x hx ↦ Finset.le_max' S_vals x hx)
        (fun k l ↦ mul_nonneg (mul_nonneg (hα_nn k) (hβ_nn l)) (ht_nn k l))
      have hslice_up : ∀ d ∈ Finset.Icc 1 M_idx,
          (∑ k ∈ S_vals.filter (fun k ↦ k + d ∈ S_vals),
            α k * β (k + d) * t k (k + d)) ≤ ((p : ℝ) ^ (-(3 / 16 : ℝ))) ^ d := fun d _ ↦ by
        have hsum_a : ∑ k ∈ S_vals.filter (fun k ↦ k + d ∈ S_vals), α k ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ hα_nn _)).trans_eq hα_sum
        have hsum_b : ∑ k ∈ S_vals.filter (fun k ↦ k + d ∈ S_vals), β (k + d) ≤ 1 := by
          calc _ = ∑ l ∈ (S_vals.filter (fun k ↦ k + d ∈ S_vals)).image (fun k ↦ k + d), β l := by
                  rw [Finset.sum_image]; intro k₁ _ k₂ _ heq; dsimp only at heq; omega
            _ ≤ ∑ l ∈ S_vals, β l := Finset.sum_le_sum_of_subset_of_nonneg
                  (fun l hl ↦ by
                    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
                    exact (Finset.mem_filter.mp hk).2)
                  (fun _ _ _ ↦ hβ_nn _)
            _ = 1 := hβ_sum
        have hres := sum_shift_slice_le (S_vals.filter (fun k ↦ k + d ∈ S_vals))
          (a := α) (b := fun k ↦ β (k + d)) (τ := fun k ↦ α k * β (k + d) * t k (k + d))
          (d := d) hp_pos (by norm_num) hα_nn (fun k ↦ hβ_nn (k + d)) hsum_a hsum_b
          (fun k _ ↦ (mul_le_mul (hα_le1 k) (hβ_le1 (k + d)) (hβ_nn (k + d))
            zero_le_one).trans_eq (by norm_num))
          fun k _ ↦ by
            have habs : |((k : ℝ) - ((k + d : ℕ) : ℝ))| = (d : ℝ) := by
              push_cast; rw [show (k : ℝ) - ((k : ℝ) + d) = -(d : ℝ) by ring, abs_neg,
                abs_of_nonneg (Nat.cast_nonneg d)]
            simpa only [habs] using hterm_rpow k (k + d)
        simpa using hres
      have hslice_dn : ∀ d ∈ Finset.Icc 1 M_idx,
          (∑ l ∈ S_vals.filter (fun l ↦ l + d ∈ S_vals),
            α (l + d) * β l * t (l + d) l) ≤ ((p : ℝ) ^ (-(3 / 16 : ℝ))) ^ d := fun d _ ↦ by
        have hsum_a : ∑ l ∈ S_vals.filter (fun l ↦ l + d ∈ S_vals), α (l + d) ≤ 1 := by
          calc _ = ∑ k ∈ (S_vals.filter (fun l ↦ l + d ∈ S_vals)).image (fun l ↦ l + d), α k := by
                  rw [Finset.sum_image]; intro l₁ _ l₂ _ heq; dsimp only at heq; omega
            _ ≤ ∑ k ∈ S_vals, α k := Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by
                    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
                    exact (Finset.mem_filter.mp hl).2)
                  (fun _ _ _ ↦ hα_nn _)
            _ = 1 := hα_sum
        have hsum_b : ∑ l ∈ S_vals.filter (fun l ↦ l + d ∈ S_vals), β l ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ hβ_nn _)).trans_eq hβ_sum
        have hres := sum_shift_slice_le (S_vals.filter (fun l ↦ l + d ∈ S_vals))
          (a := fun l ↦ α (l + d)) (b := β) (τ := fun l ↦ α (l + d) * β l * t (l + d) l)
          (d := d) hp_pos (by norm_num) (fun l ↦ hα_nn (l + d)) hβ_nn hsum_a hsum_b
          (fun l _ ↦ (mul_le_mul (hα_le1 (l + d)) (hβ_le1 l) (hβ_nn l)
            zero_le_one).trans_eq (by norm_num))
          fun l _ ↦ by
            have habs : |(((l + d : ℕ) : ℝ) - (l : ℝ))| = (d : ℝ) := by
              push_cast; rw [show ((l : ℝ) + d) - (l : ℝ) = (d : ℝ) by ring,
                abs_of_nonneg (Nat.cast_nonneg d)]
            simpa only [habs] using hterm_rpow (l + d) l
        simpa using hres
      have hgeom : (∑ d ∈ Finset.Icc 1 M_idx, ((p : ℝ) ^ (-(3 / 16 : ℝ))) ^ d) ≤
          2 * (p : ℝ) ^ (-(3 / 16 : ℝ)) :=
        geom_tail_sum_le (by positivity) (by linarith only [hp_rpow_le]) _
          (fun d hd ↦ (Finset.mem_Icc.mp hd).1)
      calc _ ≤ (∑ d ∈ Finset.Icc 1 M_idx,
                ∑ k ∈ S_vals.filter (fun k ↦ k + d ∈ S_vals), α k * β (k + d) * t k (k + d)) +
              (∑ d ∈ Finset.Icc 1 M_idx,
                ∑ l ∈ S_vals.filter (fun l ↦ l + d ∈ S_vals), α (l + d) * β l * t (l + d) l) :=
              hsub_off
        _ ≤ (∑ d ∈ Finset.Icc 1 M_idx, ((p : ℝ) ^ (-(3 / 16 : ℝ))) ^ d) +
              (∑ d ∈ Finset.Icc 1 M_idx, ((p : ℝ) ^ (-(3 / 16 : ℝ))) ^ d) :=
            add_le_add (Finset.sum_le_sum hslice_up) (Finset.sum_le_sum hslice_dn)
        _ ≤ 2 * (p : ℝ) ^ (-(3 / 16 : ℝ)) + 2 * (p : ℝ) ^ (-(3 / 16 : ℝ)) :=
            add_le_add hgeom hgeom
        _ ≤ 1 / 16 := by linarith only [hp_rpow_le]
    have hdiag_ge : (15 / 16 : ℝ) ≤ ∑ k ∈ S_vals, α k * β k * t k k := by
      have hsplit :
          (∑ k ∈ S_vals, ∑ l ∈ S_vals, α k * β l * t k l) =
            (∑ k ∈ S_vals, α k * β k * t k k) +
            (∑ k ∈ S_vals, ∑ l ∈ S_vals.filter (fun l ↦ l ≠ k), α k * β l * t k l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_erase_add S_vals (fun l ↦ α k * β l * t k l) hk, add_comm]
        congr 1
        refine Finset.sum_congr
          (by ext l; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]) fun _ _ ↦ rfl
      linarith only [hsum_ge1, hsplit, hoff_total]
    have hS_ne : S_vals.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hα_sum
      linarith
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := S_vals.exists_max_image (fun k ↦ α k * β k) hS_ne
    have hmax_rpow : (15 / 16 : ℝ) ≤ (α k₀ * β k₀) ^ (1 / 4 : ℝ) := by
      calc (15 / 16 : ℝ) ≤ ∑ k ∈ S_vals, α k * β k * t k k := hdiag_ge
        _ ≤ ∑ k ∈ S_vals, (α k * β k) ^ (3 / 4 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hdiag_bound k k
        _ = ∑ k ∈ S_vals, (α k * β k) ^ (1 / 4 : ℝ) * Real.sqrt (α k * β k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add' (mul_nonneg (hα_nn k) (hβ_nn k)) (by norm_num)]
            congr 2; norm_num
        _ ≤ ∑ k ∈ S_vals, (α k₀ * β k₀) ^ (1 / 4 : ℝ) * Real.sqrt (α k * β k) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact Real.rpow_le_rpow (mul_nonneg (hα_nn k) (hβ_nn k)) (hk₀_max k hk) (by norm_num)
        _ = (α k₀ * β k₀) ^ (1 / 4 : ℝ) * ∑ k ∈ S_vals, Real.sqrt (α k * β k) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (α k₀ * β k₀) ^ (1 / 4 : ℝ) *
              (Real.sqrt (∑ k ∈ S_vals, α k) * Real.sqrt (∑ k ∈ S_vals, β k)) :=
            mul_le_mul_of_nonneg_left
              (sum_rpow_half_mul_le S_vals (fun k _ ↦ hα_nn k) (fun k _ ↦ hβ_nn k))
              (Real.rpow_nonneg (mul_nonneg (hα_nn k₀) (hβ_nn k₀)) _)
        _ = (α k₀ * β k₀) ^ (1 / 4 : ℝ) := by rw [hα_sum, hβ_sum]; simp
    have hk₀_prod : (3 / 4 : ℝ) < α k₀ * β k₀ := by
      have h4 : (15 / 16 : ℝ) ^ 4 ≤ ((α k₀ * β k₀) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hmax_rpow 4
      rw [← Real.rpow_natCast ((α k₀ * β k₀) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (mul_nonneg (hα_nn k₀) (hβ_nn k₀))] at h4
      norm_num at h4
      linarith
    have hαk₀_gt : (3 / 4 : ℝ) < α k₀ := by
      nlinarith [hα_nn k₀, hβ_nn k₀, hβ_le1 k₀]
    have hβk₀_gt : (3 / 4 : ℝ) < β k₀ := by
      nlinarith [hα_nn k₀, hβ_nn k₀, hα_le1 k₀]
    -- Step 2: Refine around `k₀` to get `O(p^{-3/4})`.
    let εL := 1 - α k₀
    let εR := 1 - β k₀
    let ε := max εL εR
    have hεL_nn : 0 ≤ εL := sub_nonneg.mpr (hα_le1 k₀)
    have hεR_nn : 0 ≤ εR := sub_nonneg.mpr (hβ_le1 k₀)
    have hεL_lt : εL < 1 / 4 := by dsimp only [εL]; linarith
    have hεR_lt : εR < 1 / 4 := by dsimp only [εR]; linarith
    have hε_nn : 0 ≤ ε := le_max_of_le_left hεL_nn
    have hε_lt : ε < 1 / 4 := max_lt hεL_lt hεR_lt
    have hεL_le : εL ≤ ε := le_max_left _ _
    have hεR_le : εR ≤ ε := le_max_right _ _
    have hsum_α_erase : ∑ k ∈ S_vals.erase k₀, α k = εL := by
      have h1 := Finset.add_sum_erase S_vals α hk₀_mem
      rw [hα_sum] at h1
      dsimp only [εL]; linarith
    have hsum_β_erase : ∑ l ∈ S_vals.erase k₀, β l = εR := by
      have h1 := Finset.add_sum_erase S_vals β hk₀_mem
      rw [hβ_sum] at h1
      dsimp only [εR]; linarith
    have hpiece_center : α k₀ * β k₀ * t k₀ k₀ ≤ 1 - (3 / 4 : ℝ) * ε := by
      have h1 : α k₀ = 1 - εL := by dsimp only [εL]; ring
      have h2 : β k₀ = 1 - εR := by dsimp only [εR]; ring
      have h34_L := one_sub_rpow_three_fourths_le hεL_nn (hεL_lt.le.trans (by norm_num))
      have h34_R := one_sub_rpow_three_fourths_le hεR_nn (hεR_lt.le.trans (by norm_num))
      have hmul_rpow :
          (α k₀ * β k₀) ^ (3 / 4 : ℝ) ≤ (1 - (3 / 4 : ℝ) * εL) * (1 - (3 / 4 : ℝ) * εR) := by
        rw [Real.mul_rpow (hα_nn k₀) (hβ_nn k₀), h1, h2]
        exact mul_le_mul h34_L h34_R
          (Real.rpow_nonneg (sub_nonneg.mpr (hεR_lt.le.trans (by norm_num))) _) (by linarith)
      have hpoly : (1 - (3 / 4 : ℝ) * εL) * (1 - (3 / 4 : ℝ) * εR) ≤ 1 - (3 / 4 : ℝ) * ε := by
        rcases le_total εL εR with hLR | hRL
        · rw [show ε = εR from max_eq_right hLR]
          nlinarith [hεL_nn, hεR_lt]
        · rw [show ε = εL from max_eq_left hRL]
          nlinarith [hεR_nn, hεL_lt]
      exact (hdiag_bound k₀ k₀).trans (hmul_rpow.trans hpoly)
    have hpiece_diag :
        (∑ k ∈ S_vals.erase k₀, α k * β k * t k k) ≤ (1 / 2 : ℝ) * ε := by
      have hα_er : ∀ k ∈ S_vals.erase k₀, α k ≤ ε := fun k hk ↦
        (Finset.single_le_sum (fun i _ ↦ hα_nn i) hk).trans (hsum_α_erase.le.trans hεL_le)
      have hβ_er : ∀ k ∈ S_vals.erase k₀, β k ≤ ε := fun k hk ↦
        (Finset.single_le_sum (fun i _ ↦ hβ_nn i) hk).trans (hsum_β_erase.le.trans hεR_le)
      calc _ ≤ ∑ k ∈ S_vals.erase k₀, (α k * β k) ^ (3 / 4 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ hdiag_bound k k
        _ = ∑ k ∈ S_vals.erase k₀, (α k * β k) ^ (1 / 4 : ℝ) * Real.sqrt (α k * β k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Real.sqrt_eq_rpow,
                ← Real.rpow_add' (mul_nonneg (hα_nn k) (hβ_nn k)) (by norm_num)]
              congr 2; norm_num
        _ ≤ ∑ k ∈ S_vals.erase k₀, Real.sqrt ε * Real.sqrt (α k * β k) := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
              have hsq : α k * β k ≤ ε ^ 2 := by
                calc α k * β k ≤ ε * ε :=
                      mul_le_mul (hα_er k hk) (hβ_er k hk) (hβ_nn k) hε_nn
                  _ = ε ^ 2 := by ring
              calc (α k * β k) ^ (1 / 4 : ℝ)
                  ≤ (ε ^ 2) ^ (1 / 4 : ℝ) :=
                    Real.rpow_le_rpow (mul_nonneg (hα_nn k) (hβ_nn k)) hsq (by norm_num)
                _ = Real.sqrt ε := by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_nn]
                    norm_num
        _ = Real.sqrt ε * ∑ k ∈ S_vals.erase k₀, Real.sqrt (α k * β k) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt ε * (Real.sqrt (∑ k ∈ S_vals.erase k₀, α k) *
                Real.sqrt (∑ k ∈ S_vals.erase k₀, β k)) :=
              mul_le_mul_of_nonneg_left
                (sum_rpow_half_mul_le (S_vals.erase k₀) (fun k _ ↦ hα_nn k) (fun k _ ↦ hβ_nn k))
                (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ε * (Real.sqrt ε * Real.sqrt ε) := by
              rw [hsum_α_erase, hsum_β_erase]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hεL_le)
                (Real.sqrt_le_sqrt hεR_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)
        _ = Real.sqrt ε * ε := by
              rw [← mul_assoc (Real.sqrt ε), Real.mul_self_sqrt hε_nn, mul_comm ε]
        _ ≤ (1 / 2 : ℝ) * ε := by
              have hsqrt_le : Real.sqrt ε ≤ 1 / 2 := by
                rw [Real.sqrt_le_iff]
                exact ⟨by norm_num, by linarith⟩
              exact mul_le_mul_of_nonneg_right hsqrt_le hε_nn
    let r : ℝ := (p : ℝ) ^ (-(3 / 16 : ℝ))
    have hrow_k0 :
        (∑ l ∈ S_vals.erase k₀, α k₀ * β l * t k₀ l) ≤
          (4 : ℝ) ^ (1 / 4 : ℝ) * r * ε ^ (3 / 4 : ℝ) := by
      refine sum_erase_rpow_three_fourths_le S_vals k₀ hp_pos hp_34_le hβ_nn
        (hsum_β_erase.le.trans hεR_le) hε_nn fun l _ ↦ ?_
      refine (hterm_rpow k₀ l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Real.rpow_le_rpow (mul_nonneg (hα_nn k₀) (hβ_nn l))
        (mul_le_of_le_one_left (hβ_nn l) (hα_le1 k₀)) (by norm_num)
    have hcol_k0 :
        (∑ k ∈ S_vals.erase k₀, α k * β k₀ * t k k₀) ≤
          (4 : ℝ) ^ (1 / 4 : ℝ) * r * ε ^ (3 / 4 : ℝ) := by
      refine sum_erase_rpow_three_fourths_le S_vals k₀ hp_pos hp_34_le hα_nn
        (hsum_α_erase.le.trans hεL_le) hε_nn fun k _ ↦ ?_
      rw [abs_sub_comm (k₀ : ℝ) (k : ℝ)]
      refine (hterm_rpow k k₀).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact Real.rpow_le_rpow (mul_nonneg (hα_nn k) (hβ_nn k₀))
        (mul_le_of_le_one_right (hα_nn k) (hβ_le1 k₀)) (by norm_num)
    have hoff_rest :
        (∑ k ∈ S_vals.erase k₀, ∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ l ≠ k),
          α k * β l * t k l) ≤ (1 / 32 : ℝ) * ε := by
      let S' := S_vals.erase k₀
      let M_idx := S_vals.max' hS_ne
      have hα_er : ∀ k ∈ S', α k ≤ ε := fun k hk ↦
        (Finset.single_le_sum (fun i _ ↦ hα_nn i) hk).trans (hsum_α_erase.le.trans hεL_le)
      have hβ_er : ∀ l ∈ S', β l ≤ ε := fun l hl ↦
        (Finset.single_le_sum (fun i _ ↦ hβ_nn i) hl).trans (hsum_β_erase.le.trans hεR_le)
      have hsub_off := sum_offdiag_split_le S' M_idx
        (fun x hx ↦ Finset.le_max' S_vals x (Finset.erase_subset _ _ hx))
        (fun k l ↦ mul_nonneg (mul_nonneg (hα_nn k) (hβ_nn l)) (ht_nn k l))
      have hsqrt_le : Real.sqrt ε ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      have hslice_up : ∀ d ∈ Finset.Icc 1 M_idx,
          (∑ k ∈ S'.filter (fun k ↦ k + d ∈ S'), α k * β (k + d) * t k (k + d)) ≤
            r ^ d * (1 / 2 * ε) := fun d _ ↦ by
        have hsum_a : ∑ k ∈ S'.filter (fun k ↦ k + d ∈ S'), α k ≤ ε :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ hα_nn _)).trans (hsum_α_erase.le.trans hεL_le)
        have hsum_b : ∑ k ∈ S'.filter (fun k ↦ k + d ∈ S'), β (k + d) ≤ ε := by
          calc _ = ∑ l ∈ (S'.filter (fun k ↦ k + d ∈ S')).image (fun k ↦ k + d), β l := by
                  rw [Finset.sum_image]; intro k₁ _ k₂ _ heq; dsimp only at heq; omega
            _ ≤ ∑ l ∈ S', β l := Finset.sum_le_sum_of_subset_of_nonneg
                  (fun l hl ↦ by
                    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
                    exact (Finset.mem_filter.mp hk).2)
                  (fun _ _ _ ↦ hβ_nn _)
            _ ≤ ε := hsum_β_erase.le.trans hεR_le
        have hres := sum_shift_slice_le (S'.filter (fun k ↦ k + d ∈ S'))
          (a := α) (b := fun k ↦ β (k + d)) (τ := fun k ↦ α k * β (k + d) * t k (k + d))
          (d := d) hp_pos hε_nn hα_nn (fun k ↦ hβ_nn (k + d)) hsum_a hsum_b
          (fun k hk ↦ by
            have hk1 := (Finset.mem_filter.mp hk).1
            have hk2 := (Finset.mem_filter.mp hk).2
            calc α k * β (k + d) ≤ ε * ε :=
                  mul_le_mul (hα_er k hk1) (hβ_er (k + d) hk2) (hβ_nn _) hε_nn
              _ = ε ^ 2 := by ring)
          fun k _ ↦ by
            have habs : |((k : ℝ) - ((k + d : ℕ) : ℝ))| = (d : ℝ) := by
              push_cast; rw [show (k : ℝ) - ((k : ℝ) + d) = -(d : ℝ) by ring, abs_neg,
                abs_of_nonneg (Nat.cast_nonneg d)]
            simpa only [habs] using hterm_rpow k (k + d)
        exact hres.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt_le hε_nn) (by positivity))
      have hslice_dn : ∀ d ∈ Finset.Icc 1 M_idx,
          (∑ l ∈ S'.filter (fun l ↦ l + d ∈ S'), α (l + d) * β l * t (l + d) l) ≤
            r ^ d * (1 / 2 * ε) := fun d _ ↦ by
        have hsum_a : ∑ l ∈ S'.filter (fun l ↦ l + d ∈ S'), α (l + d) ≤ ε := by
          calc _ = ∑ k ∈ (S'.filter (fun l ↦ l + d ∈ S')).image (fun l ↦ l + d), α k := by
                  rw [Finset.sum_image]; intro l₁ _ l₂ _ heq; dsimp only at heq; omega
            _ ≤ ∑ k ∈ S', α k := Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by
                    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
                    exact (Finset.mem_filter.mp hl).2)
                  (fun _ _ _ ↦ hα_nn _)
            _ ≤ ε := hsum_α_erase.le.trans hεL_le
        have hsum_b : ∑ l ∈ S'.filter (fun l ↦ l + d ∈ S'), β l ≤ ε :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ hβ_nn _)).trans (hsum_β_erase.le.trans hεR_le)
        have hres := sum_shift_slice_le (S'.filter (fun l ↦ l + d ∈ S'))
          (a := fun l ↦ α (l + d)) (b := β) (τ := fun l ↦ α (l + d) * β l * t (l + d) l)
          (d := d) hp_pos hε_nn (fun l ↦ hα_nn (l + d)) hβ_nn hsum_a hsum_b
          (fun l hl ↦ by
            have hl1 := (Finset.mem_filter.mp hl).1
            have hl2 := (Finset.mem_filter.mp hl).2
            calc α (l + d) * β l ≤ ε * ε :=
                  mul_le_mul (hα_er (l + d) hl2) (hβ_er l hl1) (hβ_nn l) hε_nn
              _ = ε ^ 2 := by ring)
          fun l _ ↦ by
            have habs : |(((l + d : ℕ) : ℝ) - (l : ℝ))| = (d : ℝ) := by
              push_cast; rw [show ((l : ℝ) + d) - (l : ℝ) = (d : ℝ) by ring,
                abs_of_nonneg (Nat.cast_nonneg d)]
            simpa only [habs] using hterm_rpow (l + d) l
        exact hres.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqrt_le hε_nn) (by positivity))
      have hgeom : (∑ d ∈ Finset.Icc 1 M_idx, r ^ d) ≤ 2 * r :=
        geom_tail_sum_le (by positivity) (by linarith only [hp_rpow_le]) _
          (fun d hd ↦ (Finset.mem_Icc.mp hd).1)
      calc _ ≤ (∑ d ∈ Finset.Icc 1 M_idx, r ^ d * (1 / 2 * ε)) +
              (∑ d ∈ Finset.Icc 1 M_idx, r ^ d * (1 / 2 * ε)) :=
              hsub_off.trans
                (add_le_add (Finset.sum_le_sum hslice_up) (Finset.sum_le_sum hslice_dn))
        _ = (∑ d ∈ Finset.Icc 1 M_idx, r ^ d) * ε := by
              rw [← Finset.sum_mul, ← mul_add]; ring
        _ ≤ (2 * r) * ε := mul_le_mul_of_nonneg_right hgeom hε_nn
        _ ≤ (1 / 32 : ℝ) * ε := mul_le_mul_of_nonneg_right (by linarith only [hp_rpow_le]) hε_nn
    have hsplit_all :
        (∑ k ∈ S_vals, ∑ l ∈ S_vals, α k * β l * t k l) =
          α k₀ * β k₀ * t k₀ k₀ +
          (∑ l ∈ S_vals.erase k₀, α k₀ * β l * t k₀ l) +
          (∑ k ∈ S_vals.erase k₀, α k * β k₀ * t k k₀) +
          (∑ k ∈ S_vals.erase k₀, α k * β k * t k k) +
          (∑ k ∈ S_vals.erase k₀, ∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ l ≠ k),
            α k * β l * t k l) := by
      rw [← Finset.add_sum_erase S_vals (fun k ↦ ∑ l ∈ S_vals, α k * β l * t k l) hk₀_mem,
        ← Finset.add_sum_erase S_vals (fun l ↦ α k₀ * β l * t k₀ l) hk₀_mem]
      have hinner : ∀ k ∈ S_vals.erase k₀,
          (∑ l ∈ S_vals, α k * β l * t k l) =
            α k * β k₀ * t k k₀ + α k * β k * t k k +
            ∑ l ∈ (S_vals.erase k₀).filter (fun l ↦ l ≠ k), α k * β l * t k l := fun k hk ↦ by
        have hk_mem : k ∈ S_vals.erase k₀ := hk
        rw [← Finset.add_sum_erase S_vals (fun l ↦ α k * β l * t k l) hk₀_mem,
          ← Finset.add_sum_erase (S_vals.erase k₀) (fun l ↦ α k * β l * t k l) hk_mem]
        have hfilt : (S_vals.erase k₀).erase k =
            (S_vals.erase k₀).filter (fun l ↦ l ≠ k) := by
          ext l; simp only [Finset.mem_erase, Finset.mem_filter, ne_comm]; tauto
        rw [hfilt]; ring
      rw [Finset.sum_congr rfl hinner]
      simp_rw [Finset.sum_add_distrib]
      ring
    have h732 : (7 / 32 : ℝ) * ε ≤ 2 * (4 : ℝ) ^ (1 / 4 : ℝ) * r * ε ^ (3 / 4 : ℝ) := by
      linarith only [hsum_ge1, hsplit_all, hpiece_center, hrow_k0, hcol_k0, hpiece_diag, hoff_rest]
    have hε_bound : ε ≤ (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
      by_cases hε0 : ε = 0
      · rw [hε0]; positivity
      · have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn (Ne.symm hε0)
        have h14 : ε ^ (1 / 4 : ℝ) ≤ (64 / 7 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) * r := by
          have hmul : (7 / 32 : ℝ) * ε ^ (1 / 4 : ℝ) * ε ^ (3 / 4 : ℝ) ≤
              (2 * (4 : ℝ) ^ (1 / 4 : ℝ) * r) * ε ^ (3 / 4 : ℝ) := by
            have hadd : ε ^ (1 / 4 : ℝ) * ε ^ (3 / 4 : ℝ) = ε := by
              rw [← Real.rpow_add hε_pos]; norm_num
            rw [mul_assoc, hadd]; linarith only [h732]
          have hdiv :=
            (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hε_pos (3 / 4 : ℝ))).mp hmul
          linarith only [hdiv]
        have h4 : (ε ^ (1 / 4 : ℝ)) ^ 4 ≤ ((64 / 7 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) * r) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h14 4
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hε_nn] at h4
        norm_num at h4
        have hrhs : ((64 / 7 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ) * r) ^ 4 =
            ((64 / 7 : ℝ) ^ 4 * 4) * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul (by norm_num)]
          simp only [r, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hp_pos.le]
          norm_num
        have hconst : (64 / 7 : ℝ) ^ 4 * 4 ≤ 32768 := by norm_num
        calc ε ≤ ((64 / 7 : ℝ) ^ 4 * 4) * (p : ℝ) ^ (-(3 / 4 : ℝ)) := h4.trans_eq hrhs
          _ ≤ 32768 * (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
    exact ⟨k₀, hεL_le.trans hε_bound, hεR_le.trans hε_bound⟩
  · -- Case `p ∉ G.primePool`: `padicValNat p v = 0` for all `v ∈ G.leftVerts`, `w ∈ G.rightVerts`.
    refine ⟨0, ?_, ?_⟩
    · have hL_eq : ∑ v ∈ G.leftVerts with padicValNat p v = 0, G.weight v = G.leftMass := by
        rw [BipartiteGCDGraph.leftMass_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv0 : padicValNat p v = 0 := padicValNat_eq_zero_of_not_mem_primeFactors hp
          (G.left_pos v hv) fun hpf ↦ hp_pool (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨v, hv, hpf⟩)))
        simp [hv0]
      rw [hL_eq, div_self hLM_pos.ne', sub_self]
      positivity
    · have hR_eq : ∑ w ∈ G.rightVerts with padicValNat p w = 0, G.weight w = G.rightMass := by
        rw [BipartiteGCDGraph.rightMass_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hw0 : padicValNat p w = 0 := padicValNat_eq_zero_of_not_mem_primeFactors hp
          (G.right_pos w hw) fun hpf ↦ hp_pool (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨w, hw, hpf⟩))
        simp [hw0]
      rw [hR_eq, div_self hRM_pos.ne', sub_self]
      positivity

/-! ### Section 4: Non-Degenerate Witnesses -/

section Witnesses

example : ∃ G : BipartiteGCDGraph, 0 < G.barrierQuality 0 ∧
    ∀ p : ℕ, p.Prime → p ∉ G.primes → 2 ^ 32 < p →
      ∃ k₀ : ℕ,
        1 - (∑ v ∈ G.leftVerts with padicValNat p v = k₀, G.weight v) / G.leftMass ≤
          (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) ∧
        1 - (∑ w ∈ G.rightVerts with padicValNat p w = k₀, G.weight w) / G.rightMass ≤
          (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
  let G₀ := mkGCDGraph (fun _ ↦ 1) (fun _ ↦ zero_le_one) {2, 3} {2, 3}
    (by decide) (by decide) {(2, 2), (3, 3)} (by decide)
  have hG₀_pos : 0 < G₀.barrierQuality 0 := by
    rw [BipartiteGCDGraph.barrierQuality_eq, BipartiteGCDGraph.edgeDensity_eq,
      BipartiteGCDGraph.leftMass_eq, BipartiteGCDGraph.rightMass_eq,
      BipartiteGCDGraph.edgeMass_eq, valDiffPenalty_mkGCDGraph]
    simp [G₀]
  obtain ⟨G, _, _, _, hG_pos, hmax⟩ := exists_maximal_barrierQuality_subgraph G₀ 0 hG₀_pos
  exact ⟨G, hG_pos, fun p hp hp_not hp32 ↦
    prime_concentration_of_maximal_barrierQuality G 0 hG_pos hmax hp hp_not hp32⟩

end Witnesses

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
