module

public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.LayerMatching
public import Mathlib.Analysis.Real.Sqrt

/-!
# Balanced Linear-Size Matchings on Boolean Hypercubes

This module derives the balanced linear-size Bollobás–Leader matching corollary on
`SimpleGraph.hypercubeGraph d` together with joint-satisfiability and sharpness witnesses,
proved under standard Lean axioms from
`PaperLib.SimpleGraph.exists_disjoint_edgeBoundaryFinset_hypercubeGraph`:

1. **Balanced linear-size matching isoperimetry**: for every `c > 0`, there exists `c' > 0` such
   that for every dimension `d ≥ 1` and every balanced cut `A ⊆ V(Q_d)` satisfying
   `c * 2 ^ d ≤ A.card` and `c * 2 ^ d ≤ Aᶜ.card`, `hypercubeGraph d` admits a cross-cut
   matching between `A` and `Aᶜ` of size at least `c' * (2 ^ d / √d)`, proved via the exact
   second moment `∑ i, (d - 2 * i) ^ 2 * d.choose i = d * 2 ^ d` of Hamming weight.
2. **Non-vacuity and sharpness witnesses**: coordinate half-cubes in every dimension `d ≥ 1`
   jointly satisfy `(A.card : ℝ) = 2 ^ d / 2 = (Aᶜ.card : ℝ)`, every valid linear constant
   for `c ≤ 1 / 2` satisfies `c' ≤ 1 / 2`, and on `Q₄` the radius-`1` Hamming ball has
   cardinality `5` (`11` in its complement) and exact maximum cross-cut matching size `4`.

## Main results

* `PaperLib.SimpleGraph.exists_disjoint_edgeBoundaryFinset_hypercubeGraph_linear`
* `PaperLib.SimpleGraph.exists_isMatching_crossing_hypercubeGraph_linear`
* `PaperLib.SimpleGraph.exists_balanced_half_cube`
* `PaperLib.SimpleGraph.le_half_of_forall_balanced_linear_bound`
* `PaperLib.SimpleGraph.exists_disjoint_edgeBoundaryFinset_ball_four`
* `PaperLib.SimpleGraph.card_le_four_of_disjoint_edgeBoundaryFinset_ball_four`

## References

* B. Bollobás and I. Leader, *Compressions and isoperimetric inequalities*, J. Combin. Theory
  Ser. A **56** (1991), 47–62. DOI: `10.1016/0097-3165(91)90021-8`.
* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory
  **1**(3) (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
* P. Hall, *On representatives of subsets*, J. London Math. Soc. **s1-10** (1935), 26–30.
  DOI: `10.1112/jlms/s1-10.37.26`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

section LinearCorollary

private lemma two_mul_levelSum_gt_two_pow_of_le_two_mul {d k : ℕ} (h2k : d ≤ 2 * k) :
    2 ^ d < 2 * levelSum d (k + 1) := by
  by_cases hkd : d ≤ k
  · have hsub : Finset.range (d + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_mono (by omega)
    have hle : 2 ^ d ≤ levelSum d (k + 1) := by
      rw [← Nat.sum_range_choose d, levelSum_def]
      exact Finset.sum_le_sum_of_subset hsub
    have hpos : 0 < 2 ^ d := by positivity
    omega
  · push Not at hkd
    have hsplit : 2 ^ d =
        levelSum d (k + 1) + ∑ j ∈ Finset.Ico (k + 1) (d + 1), d.choose j := by
      rw [← Nat.sum_range_choose d, levelSum_def,
        ← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ d + 1)]
    have htail : ∑ j ∈ Finset.Ico (k + 1) (d + 1), d.choose j ≤ levelSum d k := by
      rw [levelSum_def]
      have hmap : ∑ j ∈ Finset.Ico (k + 1) (d + 1), d.choose j =
          ∑ i ∈ (Finset.Ico (k + 1) (d + 1)).image (fun j ↦ d - j), d.choose i := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          exact (Nat.choose_symm (by omega : j ≤ d)).symm
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
          dsimp only at heq
          omega
      rw [hmap]
      refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    have hpos : 0 < d.choose k := Nat.choose_pos (by omega)
    have hsucc : levelSum d (k + 1) = levelSum d k + d.choose k := levelSum_succ d k
    omega

private lemma sum_centered_sq_mul_choose (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), ((d : ℝ) - 2 * (i : ℝ)) ^ 2 * (d.choose i : ℝ) =
      (d : ℝ) * (2 : ℝ) ^ d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hsum0 : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) = (2 : ℝ) ^ d := by
      exact_mod_cast Nat.sum_range_choose d
    have hsum1 : ∑ i ∈ Finset.range (d + 1), (i : ℝ) * (d.choose i : ℝ) =
        (d : ℝ) * (2 : ℝ) ^ (d - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      have hnat : ∑ i ∈ Finset.range (m + 2), i * (m + 1).choose i = (m + 1) * 2 ^ m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_mul, Nat.add_zero]
        trans ∑ j ∈ Finset.range (m + 1), (m + 1) * m.choose j
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h := (Nat.add_one_mul_choose_eq m j).symm
          linarith
        · rw [← Finset.mul_sum, Nat.sum_range_choose]
      simpa using congrArg (Nat.cast (R := ℝ)) hnat
    rcases eq_or_lt_of_le hd1 with hd_one | hd2
    · subst hd_one
      norm_num [Finset.sum_range_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
      have hsum2 : ∑ i ∈ Finset.range (m + 2 + 1),
          (i : ℝ) * ((i : ℝ) - 1) * ((m + 2).choose i : ℝ) =
            (m + 2 : ℝ) * (m + 1 : ℝ) * (2 : ℝ) ^ m := by
        have hnat : ∑ i ∈ Finset.range (m + 3), i * (i - 1) * (m + 2).choose i =
            (m + 2) * (m + 1) * 2 ^ m := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_self, Nat.mul_zero]
          trans ∑ j ∈ Finset.range (m + 1), (m + 2) * (m + 1) * m.choose j
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 := (Nat.add_one_mul_choose_eq (m + 1) (j + 1)).symm
            have h2 := (Nat.add_one_mul_choose_eq m j).symm
            have hsub : j + 2 - 1 = j + 1 := rfl
            calc
              (j + 2) * (j + 2 - 1) * (m + 2).choose (j + 2)
                  = (j + 1) * ((m + 2).choose (j + 2) * (j + 2)) := by rw [hsub]; ring
              _ = (j + 1) * ((m + 2) * (m + 1).choose (j + 1)) := by rw [h1]
              _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
              _ = (m + 2) * ((m + 1) * m.choose j) := by rw [h2]
              _ = (m + 2) * (m + 1) * m.choose j := by ring
          · rw [← Finset.mul_sum, Nat.sum_range_choose]
        have hcast := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast at hcast
        rw [← hcast]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases i with _ | i
        · simp
        · simp [Nat.cast_add]
      have hexpand : ∑ i ∈ Finset.range (m + 2 + 1),
          ((m + 2 : ℝ) - 2 * (i : ℝ)) ^ 2 * ((m + 2).choose i : ℝ) =
          (m + 2 : ℝ) ^ 2 * (∑ i ∈ Finset.range (m + 2 + 1), ((m + 2).choose i : ℝ)) -
            4 * ((m + 2 : ℝ) - 1) *
              (∑ i ∈ Finset.range (m + 2 + 1), (i : ℝ) * ((m + 2).choose i : ℝ)) +
            4 * (∑ i ∈ Finset.range (m + 2 + 1),
              (i : ℝ) * ((i : ℝ) - 1) * ((m + 2).choose i : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hsub1 : m + 2 - 1 = m + 1 := rfl
      rw [hsub1] at hsum1
      push_cast at hsum1 ⊢
      rw [hexpand, hsum0, hsum1, hsum2]
      have hp1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      have hp2 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
      rw [hp1, hp2]
      ring

private lemma choose_mono_up_to_half {d i k : ℕ} (hik : i ≤ k) (h2k : 2 * k ≤ d + 1) :
    d.choose i ≤ d.choose k := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · rfl
    · have him : i ≤ m := by omega
      have hstep : d.choose m ≤ d.choose (m + 1) := by
        have hrel : (m + 1) * d.choose (m + 1) = (d - m) * d.choose m := by
          have h := Nat.choose_succ_right_eq d m
          linarith
        have h1 : (m + 1) * d.choose m ≤ (d - m) * d.choose m :=
          Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_left (h1.trans hrel.symm.le) (by omega)
      exact (ih him (by omega)).trans hstep

private lemma exists_disjoint_edgeBoundaryFinset_hypercubeGraph_linear_half {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ (A : Finset (Fin d → Bool)),
        c * (2 : ℝ) ^ d ≤ (A.card : ℝ) →
        (A.card : ℝ) ≤ (2 : ℝ) ^ d / 2 →
        ∃ F : Finset (Sym2 (Fin d → Bool)),
          F ⊆ (hypercubeGraph d).edgeBoundaryFinset A ∧
          (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
            Disjoint (e₁ : Set (Fin d → Bool)) (e₂ : Set (Fin d → Bool))) ∧
          c' * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) ≤ (F.card : ℝ) := by
  let B : ℝ := Real.sqrt (2 / c)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (div_pos two_pos hc)
  have hB_sq : B ^ 2 = 2 / c := Real.sq_sqrt (div_nonneg zero_le_two hc.le)
  let D₀ : ℕ := ⌊4 * B ^ 2⌋₊ + 1
  let c' : ℝ := min (c / (8 * (B + 2))) (1 / (2 : ℝ) ^ D₀)
  have hc'_pos : 0 < c' := lt_min (div_pos hc (by positivity)) (by positivity)
  refine ⟨c', hc'_pos, fun d hd1 A hA_lo hA_hi ↦ ?_⟩
  have hA_pos : 1 ≤ A.card := by
    have hR : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le (by positivity) hA_lo
    have hnat : 0 < A.card := by exact_mod_cast hR
    omega
  have h2A : 2 * A.card ≤ 2 ^ d := by
    have hR : 2 * (A.card : ℝ) ≤ (2 : ℝ) ^ d := by linarith
    exact_mod_cast hR
  have hA_lt_pow : A.card < 2 ^ d := by
    have : 0 < 2 ^ d := by positivity
    omega
  let validK : Finset ℕ := (Finset.range d).filter fun k ↦ levelSum d (k + 1) ≤ A.card
  have h0_mem : 0 ∈ validK := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    simpa [levelSum_def] using hA_pos
  let k : ℕ := validK.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ validK := Finset.max'_mem validK ⟨0, h0_mem⟩
  have hk_lt_d : k < d := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_lo : levelSum d (k + 1) ≤ A.card := (Finset.mem_filter.mp hk_mem).2
  have hk_hi : A.card < levelSum d (k + 2) := by
    by_cases hk1_lt : k + 1 < d
    · by_contra hge
      push Not at hge
      have hmem1 : k + 1 ∈ validK :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hge⟩
      have hle_max := Finset.le_max' validK (k + 1) hmem1
      omega
    · rw [show k + 2 = d + 1 by omega, levelSum_def, Nat.sum_range_choose]
      exact hA_lt_pow
  have hck1_pos : 0 < d.choose (k + 1) := Nat.choose_pos (by omega)
  have hck1_real : (0 : ℝ) < (d.choose (k + 1) : ℝ) := by exact_mod_cast hck1_pos
  let t : ℝ := ((A.card : ℝ) - (levelSum d (k + 1) : ℝ)) / (d.choose (k + 1) : ℝ)
  have ht0 : 0 ≤ t := by
    refine div_nonneg ?_ hck1_real.le
    have h : (levelSum d (k + 1) : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hk_lo
    linarith
  have ht1 : t < 1 := by
    rw [div_lt_one hck1_real]
    have hsucc : levelSum d (k + 2) = levelSum d (k + 1) + d.choose (k + 1) :=
      levelSum_succ d (k + 1)
    have hR : (A.card : ℝ) < (levelSum d (k + 1) : ℝ) + (d.choose (k + 1) : ℝ) := by
      exact_mod_cast (hsucc ▸ hk_hi)
    linarith
  have hA_eq : (A.card : ℝ) =
      (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) + t * (d.choose (k + 1) : ℝ) := by
    have hsum : (∑ i ∈ Finset.range (k + 1), (d.choose i : ℝ)) = (levelSum d (k + 1) : ℝ) := by
      rw [levelSum_def, Nat.cast_sum]
    rw [hsum]
    dsimp only [t]
    field_simp [hck1_real.ne']
    ring
  obtain ⟨F, hF_sub, hF_disj, hF_card⟩ :=
    exists_disjoint_edgeBoundaryFinset_hypercubeGraph ht0 ht1 hA_eq hA_hi
  have h2k1 : 2 * k + 1 ≤ d := by
    by_contra hnot
    have hgt := two_mul_levelSum_gt_two_pow_of_le_two_mul (by omega : d ≤ 2 * k)
    omega
  have hchoose_mono : (d.choose k : ℝ) ≤ (d.choose (k + 1) : ℝ) := by
    exact_mod_cast choose_mono_up_to_half (Nat.le_succ k) (by omega)
  have hck_le_F : (d.choose k : ℝ) ≤ (F.card : ℝ) := by
    nlinarith only [ht0, hchoose_mono, hF_card]
  refine ⟨F, hF_sub, hF_disj, le_trans ?_ hck_le_F⟩
  have hsqrt_ge_one : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  by_cases hd_large : 4 * B ^ 2 ≤ (d : ℝ)
  · let S₁ : Finset ℕ := (Finset.range (k + 2)).filter fun i ↦
      B * Real.sqrt (d : ℝ) < (d : ℝ) - 2 * (i : ℝ)
    let S₂ : Finset ℕ := (Finset.range (k + 2)).filter fun i ↦
      ¬ (B * Real.sqrt (d : ℝ) < (d : ℝ) - 2 * (i : ℝ))
    have hpart_sum :
        (∑ i ∈ S₁, (d.choose i : ℝ)) + (∑ i ∈ S₂, (d.choose i : ℝ)) =
          (levelSum d (k + 2) : ℝ) := by
      rw [Finset.sum_filter_add_sum_filter_not, levelSum_def, Nat.cast_sum]
    have hS₁_bound : ∑ i ∈ S₁, (d.choose i : ℝ) ≤ (c / 2) * (2 : ℝ) ^ d := by
      have hS₁_sub : S₁ ⊆ Finset.range (d + 1) :=
        (Finset.filter_subset _ _).trans (Finset.range_mono (by omega : k + 2 ≤ d + 1))
      have hsq_sum :
          (2 / c) * (d : ℝ) * (∑ i ∈ S₁, (d.choose i : ℝ)) ≤ (d : ℝ) * (2 : ℝ) ^ d := by
        rw [← hB_sq, Finset.mul_sum]
        calc
          ∑ i ∈ S₁, B ^ 2 * (d : ℝ) * (d.choose i : ℝ)
              ≤ ∑ i ∈ S₁, ((d : ℝ) - 2 * (i : ℝ)) ^ 2 * (d.choose i : ℝ) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hgt : B * Real.sqrt (d : ℝ) < (d : ℝ) - 2 * (i : ℝ) :=
                  (Finset.mem_filter.mp hi).2
                have hpos_lhs : 0 < B * Real.sqrt (d : ℝ) := by positivity
                have hsq_le : (B * Real.sqrt (d : ℝ)) ^ 2 ≤ ((d : ℝ) - 2 * (i : ℝ)) ^ 2 := by
                  nlinarith only [hgt, hpos_lhs]
                have hrew : (B * Real.sqrt (d : ℝ)) ^ 2 = B ^ 2 * (d : ℝ) := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
                rw [← hrew]
                exact mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _)
          _ ≤ ∑ i ∈ Finset.range (d + 1), ((d : ℝ) - 2 * (i : ℝ)) ^ 2 * (d.choose i : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun j _ _ ↦ ?_
                positivity
          _ = (d : ℝ) * (2 : ℝ) ^ d := sum_centered_sq_mul_choose d
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hdiv_pos : 0 < (2 / c) * (d : ℝ) := by positivity
      have h1 : ∑ i ∈ S₁, (d.choose i : ℝ) ≤
          ((d : ℝ) * (2 : ℝ) ^ d) / ((2 / c) * (d : ℝ)) :=
        (le_div_iff₀ hdiv_pos).mpr (by linarith only [hsq_sum])
      have h2 : ((d : ℝ) * (2 : ℝ) ^ d) / ((2 / c) * (d : ℝ)) = (c / 2) * (2 : ℝ) ^ d := by
        field_simp [hc.ne', hd_pos.ne']
      linarith only [h1, h2]
    have hlevel_gt : c * (2 : ℝ) ^ d ≤ (levelSum d (k + 2) : ℝ) := by
      have hlt : (A.card : ℝ) < (levelSum d (k + 2) : ℝ) := by exact_mod_cast hk_hi
      linarith only [hA_lo, hlt]
    have hS₂_sum_lo : (c / 2) * (2 : ℝ) ^ d ≤ ∑ i ∈ S₂, (d.choose i : ℝ) := by
      linarith only [hpart_sum, hS₁_bound, hlevel_gt]
    have hS₂_nonempty : S₂.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hS₂_sum_lo
      have hpos : 0 < (c / 2) * (2 : ℝ) ^ d := by positivity
      linarith only [hS₂_sum_lo, hpos]
    obtain ⟨i₀, hi₀⟩ := hS₂_nonempty
    have hi₀_lt : i₀ < k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1
    have hi₀_le : (d : ℝ) - 2 * (i₀ : ℝ) ≤ B * Real.sqrt (d : ℝ) :=
      le_of_not_gt (Finset.mem_filter.mp hi₀).2
    have hBsqrt_le_half : B * Real.sqrt (d : ℝ) ≤ (d : ℝ) / 2 := by
      have hsq : (B * Real.sqrt (d : ℝ)) ^ 2 ≤ ((d : ℝ) / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        nlinarith only [hd_large, show (0 : ℝ) ≤ (d : ℝ) by positivity]
      nlinarith only [hsq, show 0 ≤ (d : ℝ) / 2 by positivity,
        show 0 ≤ B * Real.sqrt (d : ℝ) by positivity]
    have hk1_quarter : (d : ℝ) / 4 ≤ ((k + 1 : ℕ) : ℝ) := by
      have hi₀_k1 : (i₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i₀ ≤ k + 1)
      linarith only [hi₀_le, hBsqrt_le_half, hi₀_k1]
    let L : ℕ := ⌊B * Real.sqrt (d : ℝ)⌋₊ + 2
    have hS₂_card_nat : S₂.card ≤ L := by
      rw [← Finset.card_range L]
      refine Finset.card_le_card_of_injOn (fun i ↦ k + 1 - i) ?_ ?_
      · intro i hiS₂
        have hi_lt : i < k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.mem_coe.mp hiS₂)).1
        have hi_gap : (d : ℝ) - 2 * (i : ℝ) ≤ B * Real.sqrt (d : ℝ) :=
          le_of_not_gt (Finset.mem_filter.mp (Finset.mem_coe.mp hiS₂)).2
        have h2k_real : 2 * ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
          exact_mod_cast (show 2 * (k + 1) ≤ d + 1 by omega)
        have hsub_cast : (((k + 1 - i : ℕ)) : ℝ) = ((k + 1 : ℕ) : ℝ) - (i : ℝ) :=
          Nat.cast_sub (by omega : i ≤ k + 1)
        have hfloor : B * Real.sqrt (d : ℝ) < (⌊B * Real.sqrt (d : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hlt_L : (((k + 1 - i : ℕ)) : ℝ) < (L : ℝ) := by
          have hL_cast : (L : ℝ) = (⌊B * Real.sqrt (d : ℝ)⌋₊ : ℝ) + 2 := by
            simp [L, Nat.cast_add]
          linarith only [hi_gap, h2k_real, hsub_cast, hfloor, hL_cast]
        have hlt_nat : k + 1 - i < L := by exact_mod_cast hlt_L
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_nat)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h₁ : i₁ < k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.mem_coe.mp hi₁)).1
        have h₂ : i₂ < k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.mem_coe.mp hi₂)).1
        dsimp only at heq
        omega
    have hS₂_card_real : (S₂.card : ℝ) ≤ (B + 2) * Real.sqrt (d : ℝ) := by
      have h1 : (S₂.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hS₂_card_nat
      have h2 : (L : ℝ) ≤ B * Real.sqrt (d : ℝ) + 2 := by
        have hfl : (⌊B * Real.sqrt (d : ℝ)⌋₊ : ℝ) ≤ B * Real.sqrt (d : ℝ) :=
          Nat.floor_le (by positivity)
        have hL_cast : (L : ℝ) = (⌊B * Real.sqrt (d : ℝ)⌋₊ : ℝ) + 2 := by
          simp [L, Nat.cast_add]
        linarith only [hfl, hL_cast]
      nlinarith only [h1, h2, hsqrt_ge_one]
    have hS₂_sum_hi :
        ∑ i ∈ S₂, (d.choose i : ℝ) ≤ (B + 2) * Real.sqrt (d : ℝ) * (d.choose (k + 1) : ℝ) := by
      calc
        ∑ i ∈ S₂, (d.choose i : ℝ) ≤ ∑ _i ∈ S₂, (d.choose (k + 1) : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < k + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          exact_mod_cast choose_mono_up_to_half (by omega : i ≤ k + 1) (by omega)
        _ = (S₂.card : ℝ) * (d.choose (k + 1) : ℝ) := by simp
        _ ≤ (B + 2) * Real.sqrt (d : ℝ) * (d.choose (k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hS₂_card_real (Nat.cast_nonneg _)
    have hck1_lo :
        (c / (2 * (B + 2))) * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) ≤ (d.choose (k + 1) : ℝ) := by
      have hpos_denom : 0 < (B + 2) * Real.sqrt (d : ℝ) := by positivity
      have h1 : ((c / 2) * (2 : ℝ) ^ d) / ((B + 2) * Real.sqrt (d : ℝ)) ≤
          (d.choose (k + 1) : ℝ) :=
        (div_le_iff₀ hpos_denom).mpr (by linarith only [hS₂_sum_lo, hS₂_sum_hi])
      have hrew : ((c / 2) * (2 : ℝ) ^ d) / ((B + 2) * Real.sqrt (d : ℝ)) =
          (c / (2 * (B + 2))) * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) := by
        field_simp
      linarith only [h1, hrew]
    have hck_quarter : (1 / 4 : ℝ) * (d.choose (k + 1) : ℝ) ≤ (d.choose k : ℝ) := by
      have hrel : ((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ) =
          ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) := by
        have h := Nat.choose_succ_right_eq d k
        have hnat : (k + 1) * d.choose (k + 1) = (d - k) * d.choose k := by linarith
        exact_mod_cast hnat
      have hdk_le : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have h1 : ((d : ℝ) / 4) * (d.choose (k + 1) : ℝ) ≤ (d : ℝ) * (d.choose k : ℝ) := by
        calc
          ((d : ℝ) / 4) * (d.choose (k + 1) : ℝ)
              ≤ ((k + 1 : ℕ) : ℝ) * (d.choose (k + 1) : ℝ) :=
                mul_le_mul_of_nonneg_right hk1_quarter (Nat.cast_nonneg _)
          _ = ((d - k : ℕ) : ℝ) * (d.choose k : ℝ) := hrel
          _ ≤ (d : ℝ) * (d.choose k : ℝ) :=
                mul_le_mul_of_nonneg_right hdk_le (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_left (by linarith only [h1]) hd_pos
    have hc'_le : c' ≤ c / (8 * (B + 2)) := min_le_left _ _
    have hpos_frac : 0 ≤ (2 : ℝ) ^ d / Real.sqrt (d : ℝ) := by positivity
    calc
      c' * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ))
          ≤ (c / (8 * (B + 2))) * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hc'_le hpos_frac
      _ = (1 / 4 : ℝ) * ((c / (2 * (B + 2))) * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ))) := by
            field_simp; norm_num
      _ ≤ (1 / 4 : ℝ) * (d.choose (k + 1) : ℝ) :=
            mul_le_mul_of_nonneg_left hck1_lo (by norm_num)
      _ ≤ (d.choose k : ℝ) := hck_quarter
  · push Not at hd_large
    have hd_le_D₀ : d ≤ D₀ := by
      have hfl : (d : ℝ) < (⌊4 * B ^ 2⌋₊ : ℝ) + 1 :=
        lt_trans hd_large (Nat.lt_floor_add_one _)
      have hnat : d < ⌊4 * B ^ 2⌋₊ + 1 := by exact_mod_cast hfl
      omega
    have hck_ge_one : (1 : ℝ) ≤ (d.choose k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk_lt_d.le)
    have hpow_le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ D₀ :=
      pow_le_pow_right₀ (by norm_num) hd_le_D₀
    have hdiv_le : (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ D₀ := by
      calc
        (2 : ℝ) ^ d / Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ d / 1 :=
          div_le_div_of_nonneg_left (by positivity) one_pos hsqrt_ge_one
        _ = (2 : ℝ) ^ d := div_one _
        _ ≤ (2 : ℝ) ^ D₀ := hpow_le
    have hc'_le : c' ≤ 1 / (2 : ℝ) ^ D₀ := min_le_right _ _
    have hpos_frac : 0 ≤ (2 : ℝ) ^ d / Real.sqrt (d : ℝ) := by positivity
    calc
      c' * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ))
          ≤ (1 / (2 : ℝ) ^ D₀) * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hc'_le hpos_frac
      _ ≤ (1 / (2 : ℝ) ^ D₀) * (2 : ℝ) ^ D₀ :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
      _ ≤ (d.choose k : ℝ) := hck_ge_one

/-- **Balanced linear-size hypercube matching isoperimetry** (`Finset (Sym2 _)` form): for every
`c > 0`, there exists `c' > 0` such that for every dimension `d ≥ 1` and every `A ⊆ V(Q_d)` with
`c * 2 ^ d ≤ |A|` and `c * 2 ^ d ≤ |Aᶜ|`, `(hypercubeGraph d).edgeBoundaryFinset A` contains
pairwise vertex-disjoint cross-cut edges `F` with `c' * (2 ^ d / √d) ≤ (F.card : ℝ)`. -/
theorem exists_disjoint_edgeBoundaryFinset_hypercubeGraph_linear {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ (A : Finset (Fin d → Bool)),
        c * (2 : ℝ) ^ d ≤ (A.card : ℝ) →
        c * (2 : ℝ) ^ d ≤ ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) →
        ∃ F : Finset (Sym2 (Fin d → Bool)),
          F ⊆ (hypercubeGraph d).edgeBoundaryFinset A ∧
          (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
            Disjoint (e₁ : Set (Fin d → Bool)) (e₂ : Set (Fin d → Bool))) ∧
          c' * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) ≤ (F.card : ℝ) := by
  obtain ⟨c', hc', hhalf⟩ := exists_disjoint_edgeBoundaryFinset_hypercubeGraph_linear_half hc
  refine ⟨c', hc', fun d hd1 A hA hAc ↦ ?_⟩
  by_cases hle : (A.card : ℝ) ≤ (2 : ℝ) ^ d / 2
  · exact hhalf d hd1 A hA hle
  · push Not at hle
    have hsum_card : A.card + (Aᶜ : Finset (Fin d → Bool)).card = 2 ^ d := by
      have h := Finset.card_add_card_compl A
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
      exact h
    have hsum_real : (A.card : ℝ) + ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) = (2 : ℝ) ^ d := by
      exact_mod_cast hsum_card
    have hAc_le : ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) ≤ (2 : ℝ) ^ d / 2 := by linarith
    obtain ⟨F, hF_sub, hF_disj, hF_card⟩ := hhalf d hd1 Aᶜ hAc hAc_le
    rw [edgeBoundaryFinset_compl] at hF_sub
    exact ⟨F, hF_sub, hF_disj, hF_card⟩

/-- **Balanced linear-size hypercube matching isoperimetry** (`Subgraph.IsMatching` form): for
every `c > 0`, there exists `c' > 0` such that for every dimension `d ≥ 1` and every `A ⊆ V(Q_d)`
with `c * 2 ^ d ≤ |A|` and `c * 2 ^ d ≤ |Aᶜ|`, `hypercubeGraph d` contains a matching subgraph `M`
whose edges all cross `(A, Aᶜ)` with `c' * (2 ^ d / √d) ≤ (M.edgeSet.ncard : ℝ)`. -/
theorem exists_isMatching_crossing_hypercubeGraph_linear {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (d : ℕ), 1 ≤ d →
      ∀ (A : Finset (Fin d → Bool)),
        c * (2 : ℝ) ^ d ≤ (A.card : ℝ) →
        c * (2 : ℝ) ^ d ≤ ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) →
        ∃ M : (hypercubeGraph d).Subgraph, M.IsMatching ∧
          (∀ ⦃u v : Fin d → Bool⦄, M.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) ∧
          c' * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) ≤ (M.edgeSet.ncard : ℝ) := by
  obtain ⟨c', hc', hlin⟩ := exists_disjoint_edgeBoundaryFinset_hypercubeGraph_linear hc
  refine ⟨c', hc', fun d hd1 A hA hAc ↦ ?_⟩
  obtain ⟨F, hF_sub, hF_disj, hF_card⟩ := hlin d hd1 A hA hAc
  obtain ⟨M, hM, hcross, hm⟩ :=
    (exists_isMatching_crossing_iff_subset_edgeBoundaryFinset A F.card).mpr
      ⟨F, hF_sub, hF_disj, le_rfl⟩
  refine ⟨M, hM, hcross, hF_card.trans ?_⟩
  exact_mod_cast hm

end LinearCorollary

section BalancedWitnesses

/-- Non-vacuity of balanced vertex cuts in every positive dimension `d ≥ 1`: the coordinate
half-cube `H₀ = {x : Fin d → Bool | x 0 = false}` satisfies
`(H₀.card : ℝ) = (2 : ℝ) ^ d / 2` and `((H₀ᶜ).card : ℝ) = (2 : ℝ) ^ d / 2`, so for every
`c ≤ 1 / 2` the balanced-cut hypotheses hold jointly. -/
theorem exists_balanced_half_cube {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Finset (Fin d → Bool),
      (A.card : ℝ) = (2 : ℝ) ^ d / 2 ∧
      ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) = (2 : ℝ) ^ d / 2 := by
  let i₀ : Fin d := ⟨0, hd⟩
  let A : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ x i₀ = false
  have heq : A.card = (Aᶜ : Finset (Fin d → Bool)).card := by
    refine Finset.card_bij (fun x _ ↦ Function.update x i₀ true) ?_ ?_ ?_
    · intro x _
      simp [A]
    · intro x₁ hx₁ x₂ hx₂ heq_u
      have h₁ : x₁ i₀ = false := (Finset.mem_filter.mp hx₁).2
      have h₂ : x₂ i₀ = false := (Finset.mem_filter.mp hx₂).2
      calc
        x₁ = Function.update (Function.update x₁ i₀ true) i₀ false := by
          ext j
          by_cases hj : j = i₀
          · subst hj
            simp [h₁]
          · simp [hj]
        _ = Function.update (Function.update x₂ i₀ true) i₀ false := by rw [heq_u]
        _ = x₂ := by
          ext j
          by_cases hj : j = i₀
          · subst hj
            simp [h₂]
          · simp [hj]
    · intro y hy
      refine ⟨Function.update y i₀ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      have hy_true : y i₀ = true := by
        have hy_not : ¬ y i₀ = false := by simpa [A] using hy
        exact Bool.eq_true_of_not_eq_false hy_not
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [hy_true]
      · simp [hj]
  have hsum : A.card + (Aᶜ : Finset (Fin d → Bool)).card = 2 ^ d := by
    have h := Finset.card_add_card_compl A
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact h
  have hsum_real : (A.card : ℝ) + ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast hsum
  have heq_real : (A.card : ℝ) = ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) := by
    exact_mod_cast heq
  exact ⟨A, by linarith, by linarith⟩

/-- Universal upper bound on the balanced linear-size matching constant: if `c ≤ 1 / 2` and `c'`
satisfies the balanced linear-size bound across all dimensions `d ≥ 1`, then `c' ≤ 1 / 2`. -/
theorem le_half_of_forall_balanced_linear_bound {c c' : ℝ} (hc_half : c ≤ 1 / 2)
    (hbound : ∀ (d : ℕ), 1 ≤ d →
      ∀ (A : Finset (Fin d → Bool)),
        c * (2 : ℝ) ^ d ≤ (A.card : ℝ) →
        c * (2 : ℝ) ^ d ≤ ((Aᶜ : Finset (Fin d → Bool)).card : ℝ) →
        ∃ F : Finset (Sym2 (Fin d → Bool)),
          F ⊆ (hypercubeGraph d).edgeBoundaryFinset A ∧
          (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
            Disjoint (e₁ : Set (Fin d → Bool)) (e₂ : Set (Fin d → Bool))) ∧
          c' * ((2 : ℝ) ^ d / Real.sqrt (d : ℝ)) ≤ (F.card : ℝ)) :
    c' ≤ 1 / 2 := by
  obtain ⟨A, hA_eq, hAc_eq⟩ := exists_balanced_half_cube (d := 1) le_rfl
  norm_num at hA_eq hAc_eq
  have hA_lo : c * (2 : ℝ) ^ 1 ≤ (A.card : ℝ) := by rw [hA_eq]; norm_num; linarith
  have hAc_lo : c * (2 : ℝ) ^ 1 ≤ ((Aᶜ : Finset (Fin 1 → Bool)).card : ℝ) := by
    rw [hAc_eq]; norm_num; linarith
  obtain ⟨F, hF_sub, hF_disj, hF_card⟩ := hbound 1 le_rfl A hA_lo hAc_lo
  have hA_card : A.card = 1 := hA_eq
  have hF_le : F.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    by_contra hne
    have hmemA : ∀ e ∈ F, ∃ u ∈ A, u ∈ (e : Set (Fin 1 → Bool)) := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨_, (⟨huA, _⟩ | ⟨hvA, _⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub he)
      · exact ⟨u, huA, Sym2.mem_mk_left u v⟩
      · exact ⟨v, hvA, Sym2.mem_mk_right u v⟩
    obtain ⟨u₁, hu₁A, hu₁e⟩ := hmemA e₁ he₁
    obtain ⟨u₂, hu₂A, hu₂e⟩ := hmemA e₂ he₂
    have hu_eq : u₁ = u₂ := Finset.card_le_one.mp (le_of_eq hA_card) u₁ hu₁A u₂ hu₂A
    exact Set.disjoint_left.mp (hF_disj e₁ he₁ e₂ he₂ hne) hu₁e (hu_eq ▸ hu₂e)
  have hF_real : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF_le
  have hsqrt1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
  rw [hsqrt1] at hF_card
  linarith

/-- Concrete balanced realization on `Q₄`: the radius-`1` Hamming ball
`B₁ = {x : Fin 4 → Bool | cubeWeight x ≤ 1}` has cardinality `5` and complement cardinality `11`
(hence satisfies `(1 / 4 : ℝ) * 2 ^ 4 ≤ B₁.card` and `(1 / 4 : ℝ) * 2 ^ 4 ≤ B₁ᶜ.card`), and
`(hypercubeGraph 4).edgeBoundaryFinset B₁` contains `4` pairwise vertex-disjoint edges. -/
theorem exists_disjoint_edgeBoundaryFinset_ball_four :
    let B₁ : Finset (Fin 4 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x ≤ 1
    B₁.card = 5 ∧ (B₁ᶜ : Finset (Fin 4 → Bool)).card = 11 ∧
      ∃ F : Finset (Sym2 (Fin 4 → Bool)),
        F ⊆ (hypercubeGraph 4).edgeBoundaryFinset B₁ ∧
        (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
          Disjoint (e₁ : Set (Fin 4 → Bool)) (e₂ : Set (Fin 4 → Bool))) ∧
        4 ≤ F.card := by
  intro B₁
  have hB₁_eq : B₁ = simplicialSegment 4 (levelSum 4 2) := by
    rw [simplicialSegment_levelSum]
    ext x
    simp [B₁]
  have hcard : B₁.card = 5 := by
    rw [hB₁_eq, card_simplicialSegment (levelSum_le_two_pow 4 2), levelSum_def]
    decide
  have hcompl_card : (B₁ᶜ : Finset (Fin 4 → Bool)).card = 11 := by
    have h := Finset.card_add_card_compl B₁
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    omega
  refine ⟨hcard, hcompl_card, ?_⟩
  obtain ⟨F, hF_sub, hF_disj, hF_card⟩ :=
    exists_disjoint_edgeBoundaryFinset_hypercubeGraph (d := 4) (k := 1) (t := 0) (A := B₁)
      le_rfl zero_lt_one
      (by
        rw [hcard]
        norm_num [Finset.sum_range_succ])
      (by
        rw [hcard]
        norm_num)
  refine ⟨F, hF_sub, hF_disj, ?_⟩
  have hc1 : (4 : ℕ).choose 1 = 4 := by decide
  have hc2 : (4 : ℕ).choose 2 = 6 := by decide
  rw [hc1, hc2] at hF_card
  norm_num at hF_card
  exact hF_card

/-- Sharpness of the `Q₄` witness: for the radius-`1` Hamming ball
`B₁ = {x : Fin 4 → Bool | cubeWeight x ≤ 1}` in `Q₄`, every family
`F ⊆ (hypercubeGraph 4).edgeBoundaryFinset B₁` of pairwise vertex-disjoint edges has
`F.card ≤ 4`. -/
theorem card_le_four_of_disjoint_edgeBoundaryFinset_ball_four
    {F : Finset (Sym2 (Fin 4 → Bool))}
    (hF_sub : F ⊆ (hypercubeGraph 4).edgeBoundaryFinset
      (Finset.univ.filter fun x : Fin 4 → Bool ↦ cubeWeight x ≤ 1))
    (hF_disj : ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ →
      Disjoint (e₁ : Set (Fin 4 → Bool)) (e₂ : Set (Fin 4 → Bool))) :
    F.card ≤ 4 := by
  let B₁ : Finset (Fin 4 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x ≤ 1
  let W₁ : Finset (Fin 4 → Bool) := Finset.univ.filter fun x ↦ cubeWeight x = 1
  have hW₁_card : W₁.card = 4 := by
    rw [card_filter_cubeWeight_eq]
    decide
  have hin : ∀ e : {e // e ∈ F}, ∃ u : Fin 4 → Bool, u ∈ e.1 ∧ u ∈ B₁ ∧ u ∈ W₁ := by
    rintro ⟨e, heF⟩
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨huv, (⟨huB, hvB⟩ | ⟨hvB, huB⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp (hF_sub heF)
    · have hu_wt : cubeWeight u ≤ 1 := (Finset.mem_filter.mp huB).2
      have hv_wt : ¬ cubeWeight v ≤ 1 :=
        fun h ↦ hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hadj_wt := cubeWeight_adj huv
      have hu1 : cubeWeight u = 1 := by omega
      exact ⟨u, Sym2.mem_mk_left u v, huB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
    · have hv_wt : cubeWeight v ≤ 1 := (Finset.mem_filter.mp hvB).2
      have hu_wt : ¬ cubeWeight u ≤ 1 :=
        fun h ↦ huB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hadj_wt := cubeWeight_adj huv
      have hv1 : cubeWeight v = 1 := by omega
      exact ⟨v, Sym2.mem_mk_right u v, hvB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩⟩
  let inPt : {e // e ∈ F} → {u // u ∈ W₁} := fun e ↦
    ⟨(hin e).choose, (hin e).choose_spec.2.2⟩
  have hinj : Function.Injective inPt := by
    intro e₁ e₂ heq
    by_contra hne
    have hval : (inPt e₁).1 = (inPt e₂).1 := congrArg Subtype.val heq
    have hm₁ : (inPt e₁).1 ∈ (e₁.1 : Set (Fin 4 → Bool)) := (hin e₁).choose_spec.1
    have hm₂ : (inPt e₁).1 ∈ (e₂.1 : Set (Fin 4 → Bool)) := hval ▸ (hin e₂).choose_spec.1
    exact Set.disjoint_left.mp
      (hF_disj e₁.1 e₁.2 e₂.1 e₂.2 (fun h ↦ hne (Subtype.ext h))) hm₁ hm₂
  have hle : F.card ≤ W₁.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective inPt hinj
  omega

end BalancedWitnesses

end PaperLib.SimpleGraph
