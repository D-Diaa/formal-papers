/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GreedyBasis.Lorentz
public import PaperLib.Analysis.GreedyBasis.Characterizations

/-!
# Greedy Dyadic Slices and Coordinate-Democracy Bounds

Develops the dyadic greedy-slice decomposition and coordinate-times-left-democracy lower bounds for
unconditional Markushevich bases in `p`-subadditive quasi-normed spaces (`p`-Banach spaces):

1. **Positive-integer intervals and greedy dyadic slices**: `GreedyBasis.pnatIcc`,
   `GreedyBasis.MarkushevichBasis.dyadicSlice`, `norm_proj_dyadicSlice_le`,
   `tail_norm_rpow_le_tsum_dyadicSlice`, `sigmaError_two_pow_sub_one_rpow_le`, and
   `dyadic_lorentz_block_sum_le`.
2. **Unit-sign convexity and left-democracy bounds**: `norm_unitSign_sum_le_four_rpow`,
   `decreasingCoord_mul_leftDemocracy_le_sigmaError`,
   `decreasingCoord_zero_mul_leftDemocracy_one_le`, and
   `decreasingCoord_mul_leftDemocracy_le_of_doubling`.

## Main declarations

- `GreedyBasis.pnatIcc`, `GreedyBasis.sum_pnatIcc`
- `GreedyBasis.MarkushevichBasis.dyadicSlice`,
  `GreedyBasis.MarkushevichBasis.norm_proj_dyadicSlice_le`,
  `GreedyBasis.MarkushevichBasis.tail_norm_rpow_le_tsum_dyadicSlice`,
  `GreedyBasis.MarkushevichBasis.sigmaError_two_pow_sub_one_rpow_le`,
  `GreedyBasis.MarkushevichBasis.dyadic_lorentz_block_sum_le`
- `GreedyBasis.MarkushevichBasis.norm_unitSign_sum_le_four_rpow`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord_mul_leftDemocracy_le_sigmaError`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord_zero_mul_leftDemocracy_one_le`,
  `GreedyBasis.MarkushevichBasis.decreasingCoord_mul_leftDemocracy_le_of_doubling`
-/

public section

open Filter Finset Function Set
open scoped ENNReal Topology

namespace GreedyBasis

/-- The finite set `{1, ..., N}` of positive integers `ℕ+`. -/
def pnatIcc (N : ℕ) : Finset ℕ+ :=
  (Finset.Icc (1 : ℕ) N).attach.map
    ⟨fun x : {n // n ∈ Finset.Icc (1 : ℕ) N} ↦ (⟨x.1, (Finset.mem_Icc.mp x.2).1⟩ : ℕ+),
     fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩

theorem sum_pnatIcc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ pnatIcc N, f k = ∑ n ∈ Finset.Icc (1 : ℕ) N, f n := by
  rw [pnatIcc, Finset.sum_map]
  exact Finset.sum_attach (Finset.Icc (1 : ℕ) N) f

theorem mem_pnatIcc {N : ℕ} {k : ℕ+} : k ∈ pnatIcc N ↔ (k : ℕ) ≤ N := by
  simp only [pnatIcc, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨n, hn⟩, h⟩
    have hkn : n = (k : ℕ) := congrArg PNat.val h
    exact hkn ▸ (Finset.mem_Icc.mp hn).2
  · intro hkN
    exact ⟨⟨k, Finset.mem_Icc.mpr ⟨k.pos, hkN⟩⟩, PNat.eq rfl⟩

namespace MarkushevichBasis

/-! ### Section 1: Greedy dyadic slices and `p`-subadditive tail bounds -/

/-- The `j`-th greedy dyadic index slice: `{0}` for `j = 0`, and `[2 ^ j - 1, 2 ^ (j + 1) - 1)` for
`j ≥ 1`, so `(dyadicSlice j).card = 2 ^ j` and `⋃_{j < R} dyadicSlice j = [0, 2 ^ R - 1)`. -/
def dyadicSlice : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => Finset.Ico (2 ^ (j + 1) - 1) (2 ^ (j + 2) - 1)

theorem dyadicSlice_card (j : ℕ) : (dyadicSlice j).card = 2 ^ j := by
  cases j with
  | zero => simp [dyadicSlice]
  | succ j =>
    simp only [dyadicSlice, Nat.card_Ico]
    have hpow : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ zero_lt_two
    have hpow2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    omega

theorem dyadicSlice_biUnion (R : ℕ) :
    (Finset.range R).biUnion dyadicSlice = Finset.range (2 ^ R - 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih, Finset.union_comm]
    ext i
    simp only [Finset.mem_union, Finset.mem_range]
    cases R with
    | zero => simp [dyadicSlice]
    | succ R =>
      simp only [dyadicSlice, Finset.mem_Ico]
      have hpow : 1 ≤ 2 ^ (R + 1) := Nat.one_le_pow _ _ zero_lt_two
      have hpow2 : 2 ^ (R + 2) = 2 * 2 ^ (R + 1) := by ring
      omega

theorem dyadicSlice_disjoint : Pairwise (Disjoint on dyadicSlice) := by
  intro j₁ j₂ hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  change Disjoint (dyadicSlice j₁) (dyadicSlice j₂)
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  have h1 : i < 2 ^ (j₁ + 1) - 1 := by
    cases j₁ with
    | zero =>
      simp only [dyadicSlice, Finset.mem_singleton] at hi₁
      subst hi₁; norm_num
    | succ j₁ =>
      simp only [dyadicSlice, Finset.mem_Ico] at hi₁
      exact hi₁.2
  have h2 : 2 ^ j₂ - 1 ≤ i := by
    cases j₂ with
    | zero => omega
    | succ j₂ =>
      simp only [dyadicSlice, Finset.mem_Ico] at hi₂
      exact hi₂.1
  have hpos : 1 ≤ 2 ^ (j₁ + 1) := Nat.one_le_pow _ _ zero_lt_two
  have hle : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right zero_lt_two hlt
  omega

theorem dyadicSlice_min_ge (j : ℕ) : ∀ i ∈ dyadicSlice j, 2 ^ j - 1 ≤ i := by
  intro i hi
  cases j with
  | zero => simp [dyadicSlice] at hi; omega
  | succ j => simp [dyadicSlice] at hi; omega

/-- Upper bound for the coordinate projection of `x` onto the `j`-th greedy dyadic slice in a
`p`-subadditive quasi-normed space. -/
theorem norm_proj_dyadicSlice_le {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [Norm X] [UniformSpace X] [Bornology X] {b : MarkushevichBasis 𝕜 X} {K p : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    {x : X} {π : ℕ → ℕ} (hπ : b.IsGreedyOrdering x π) (j : ℕ) :
    ‖b.proj ((dyadicSlice j).image π) x‖ ≤
      NormedSpace.pConvexityConst p * b.rightDemocracy (2 ^ j) *
        b.decreasingCoord hX (2 ^ j - 1) x := by
  classical
  have hinj := ((b.isGreedyOrdering_iff x π).mp hπ).1
  let c₀ : ℝ := b.decreasingCoord hX (2 ^ j - 1) x
  have hc₀_nn : 0 ≤ c₀ := b.decreasingCoord_nonneg hX (2 ^ j - 1) x
  have hc_le : ∀ i ∈ dyadicSlice j, ‖b.coord (π i) x‖ ≤ c₀ := fun i hi ↦ by
    rw [← b.decreasingCoord_eq_of_isGreedyOrdering hX hπ i]
    exact b.decreasingCoord_antitone hX x (dyadicSlice_min_ge j i hi)
  by_cases hc₀_zero : c₀ = 0
  · have hproj0 : b.proj ((dyadicSlice j).image π) x = 0 := by
      rw [b.proj_def]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      have h0 : ‖b.coord (π i) x‖ = 0 :=
        le_antisymm ((hc_le i hi).trans_eq hc₀_zero) (norm_nonneg _)
      rw [norm_eq_zero.mp h0, zero_smul]
    rw [hproj0, hX.norm_zero, show b.decreasingCoord hX (2 ^ j - 1) x = 0 from hc₀_zero, mul_zero]
  · have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀_nn (Ne.symm hc₀_zero)
    let a : ℕ → 𝕜 := fun i ↦ ((c₀⁻¹ : ℝ) : 𝕜) * b.coord (π i) x
    have ha : ∀ i ∈ dyadicSlice j, ‖a i‖ ≤ 1 := fun i hi ↦ by
      dsimp only [a]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hc₀_pos),
        inv_mul_le_iff₀ hc₀_pos, mul_one]
      exact hc_le i hi
    have hM : ∀ ε : ℕ → 𝕜, (∀ i ∈ dyadicSlice j, ‖ε i‖ = 1) →
        ‖∑ i ∈ dyadicSlice j, ε i • b (π i)‖ ≤ b.rightDemocracy (2 ^ j) := fun ε hε ↦ by
      let δ : ℕ → 𝕜 := fun n ↦ if h : ∃ i ∈ dyadicSlice j, π i = n then
        ε (Classical.choose h) else 1
      have hδ_eq : ∀ i ∈ dyadicSlice j, δ (π i) = ε i := fun i hi ↦ by
        have hex : ∃ i' ∈ dyadicSlice j, π i' = π i := ⟨i, hi, rfl⟩
        dsimp only [δ]; rw [dite_eq_left hex]
        have hch := Classical.choose_spec hex
        rw [hinj hch.2]
      have hsum_eq : ∑ i ∈ dyadicSlice j, ε i • b (π i) =
          b.indicatorSum δ ((dyadicSlice j).image π) := by
        rw [b.indicatorSum_def, Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hδ_eq i hi]
      have hδ_unit : IsUnitSignOn δ ((dyadicSlice j).image π) :=
        (isUnitSignOn_iff δ _).mpr fun n hn ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
          rw [hδ_eq i hi]; exact hε i hi
      rw [hsum_eq, b.rightDemocracy_def]
      exact le_csSup (b.bddAbove_rightDemocracy_set hX (2 ^ j))
        ⟨(dyadicSlice j).image π, δ,
          Finset.card_image_le.trans_eq (dyadicSlice_card j), hδ_unit, rfl⟩
    have hconv := hp.norm_sum_smul_le_of_norm_le_one hX.isQuasiNorm (dyadicSlice j)
      (fun i ↦ b (π i)) a ha hM
    have hrewrite : b.proj ((dyadicSlice j).image π) x =
        ((c₀ : ℝ) : 𝕜) • ∑ i ∈ dyadicSlice j, a i • b (π i) := by
      rw [b.proj_def, Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [a]; rw [smul_smul, ← mul_assoc, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hc₀_pos.ne', RCLike.ofReal_one, one_mul]
    rw [hrewrite, hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hc₀_pos]
    calc c₀ * ‖∑ i ∈ dyadicSlice j, a i • b (π i)‖
        ≤ c₀ * (NormedSpace.pConvexityConst p * b.rightDemocracy (2 ^ j)) :=
          mul_le_mul_of_nonneg_left hconv hc₀_pos.le
      _ = NormedSpace.pConvexityConst p * b.rightDemocracy (2 ^ j) * c₀ := by ring

/-- `p`-subadditive telescoping bound for the greedy tail error along dyadic slices. -/
theorem tail_norm_rpow_le_tsum_dyadicSlice {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X] {b : MarkushevichBasis 𝕜 X} {K p K_u : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) {x : X} {π : ℕ → ℕ} (hπ : b.IsGreedyOrdering x π) (r : ℕ) :
    ENNReal.ofReal (‖x - b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ ^ p) ≤
      ∑' j : ℕ, if r ≤ j then
        ENNReal.ofReal (‖b.proj ((dyadicSlice j).image π) x‖ ^ p) else 0 := by
  classical
  have hinj := ((b.isGreedyOrdering_iff x π).mp hπ).1
  have hcont : Continuous (fun z : X ↦ ‖z‖ ^ p) :=
    (hp.continuous_norm hX).rpow_const fun _ ↦ Or.inr hp.pos.le
  have htend : Tendsto (fun R : ℕ ↦
      ‖b.proj ((Finset.range (2 ^ R - 1)).image π) x -
        b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ ^ p)
      atTop (𝓝 (‖x - b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ ^ p)) := by
    have hsubseq : Tendsto (fun R : ℕ ↦ 2 ^ R - 1) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M + 1, fun R hR ↦ by
        have := Nat.lt_two_pow_self (n := R); omega⟩
    have htproj := (hu.tendsto_proj_greedyOrdering hX hπ).comp hsubseq
    exact (hcont.tendsto _).comp <| (hX.tendsto_iff_norm_sub_tendsto).mpr <|
      ((hX.tendsto_iff_norm_sub_tendsto).mp htproj).congr fun R ↦ by
        congr 1; dsimp only [Function.comp_apply]; abel
  have hstep : ∀ R : ℕ, r ≤ R →
      ENNReal.ofReal
        (‖b.proj ((Finset.range (2 ^ R - 1)).image π) x -
            b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ ^ p) ≤
        ∑' j : ℕ, if r ≤ j then
          ENNReal.ofReal (‖b.proj ((dyadicSlice j).image π) x‖ ^ p) else 0 := fun R hR ↦ by
    have hsplit :
        b.proj ((Finset.range (2 ^ R - 1)).image π) x -
            b.proj ((Finset.range (2 ^ r - 1)).image π) x =
          ∑ j ∈ Finset.Ico r R, b.proj ((dyadicSlice j).image π) x := by
      have hbi_eq : Finset.range R = Finset.range r ∪ Finset.Ico r R := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj1 : Disjoint (Finset.range r) (Finset.Ico r R) := by
        rw [Finset.disjoint_left]; intro j hj₁ hj₂
        exact absurd (Finset.mem_Ico.mp hj₂).1 (not_le_of_gt (Finset.mem_range.mp hj₁))
      have hdisj_img :
          Pairwise (Disjoint on fun j ↦ (dyadicSlice j).image π) := by
        intro j₁ j₂ hne
        change Disjoint ((dyadicSlice j₁).image π) ((dyadicSlice j₂).image π)
        rw [Finset.disjoint_left]
        intro n hn₁ hn₂
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hn₁
        obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hn₂
        exact Finset.disjoint_left.mp (dyadicSlice_disjoint hne) hi₁ (hinj heq ▸ hi₂)
      have himg_bi : ∀ M : ℕ,
          ((Finset.range M).biUnion dyadicSlice).image π =
            (Finset.range M).biUnion fun j ↦ (dyadicSlice j).image π := fun M ↦ by
        ext n; simp only [Finset.mem_image, Finset.mem_biUnion]
        constructor
        · rintro ⟨i, ⟨j, hj, hi⟩, rfl⟩; exact ⟨j, hj, i, hi, rfl⟩
        · rintro ⟨j, hj, i, hi, rfl⟩; exact ⟨i, ⟨j, hj, hi⟩, rfl⟩
      rw [b.proj_def, b.proj_def, ← dyadicSlice_biUnion R, ← dyadicSlice_biUnion r,
        himg_bi R, himg_bi r,
        Finset.sum_biUnion (hdisj_img.set_pairwise _),
        Finset.sum_biUnion (hdisj_img.set_pairwise _), hbi_eq, Finset.sum_union hdisj1]
      simp only [b.proj_def, add_sub_cancel_left]
    have hp_le :
        ‖b.proj ((Finset.range (2 ^ R - 1)).image π) x -
            b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ ^ p ≤
          ∑ j ∈ Finset.Ico r R, ‖b.proj ((dyadicSlice j).image π) x‖ ^ p := by
      rw [hsplit]; exact hp.norm_sum_rpow_le hX.norm_zero _ _
    refine (ENNReal.ofReal_le_ofReal hp_le).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (hX.norm_nonneg _) p)]
    have hcongr :
        (∑ j ∈ Finset.Ico r R, ENNReal.ofReal (‖b.proj ((dyadicSlice j).image π) x‖ ^ p)) =
          ∑ j ∈ Finset.Ico r R, if r ≤ j then
            ENNReal.ofReal (‖b.proj ((dyadicSlice j).image π) x‖ ^ p) else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (Finset.mem_Ico.mp hj).1]
    rw [hcongr]
    exact sum_le_tsum (Finset.Ico r R)
  by_cases htop :
      (∑' j : ℕ, if r ≤ j then
        ENNReal.ofReal (‖b.proj ((dyadicSlice j).image π) x‖ ^ p) else 0) = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto htend (eventually_atTop.mpr ⟨r, fun R hR ↦
      (ENNReal.ofReal_le_iff_le_toReal htop).mp (hstep R hR)⟩))

/-- `p`-power upper bound for `sigmaError (2 ^ r - 1) x` in terms of `rightDemocracy` and
`decreasingCoord` at dyadic indices. -/
theorem sigmaError_two_pow_sub_one_rpow_le {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p K_u : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) {x : X} {π : ℕ → ℕ} (hπ : b.IsGreedyOrdering x π) (r : ℕ) :
    ENNReal.ofReal (b.sigmaError (2 ^ r - 1) x ^ p) ≤
      ENNReal.ofReal (NormedSpace.pConvexityConst p ^ p) *
        ∑' j : ℕ, if r ≤ j then
          ENNReal.ofReal ((b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x) ^ p)
        else 0 := by
  classical
  have hinj := ((b.isGreedyOrdering_iff x π).mp hπ).1
  have hcard : ((Finset.range (2 ^ r - 1)).image π).card = 2 ^ r - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hσ_le : b.sigmaError (2 ^ r - 1) x ≤ ‖x - b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ :=
    (b.sigmaError_le_distToSpan hX hcard x).trans (b.distToSpan_le_norm_sub_proj hX _ x)
  have hσ_pow : b.sigmaError (2 ^ r - 1) x ^ p ≤
      ‖x - b.proj ((Finset.range (2 ^ r - 1)).image π) x‖ ^ p :=
    Real.rpow_le_rpow (b.sigmaError_nonneg hX _ x) hσ_le hp.pos.le
  refine (ENNReal.ofReal_le_ofReal hσ_pow).trans
    ((tail_norm_rpow_le_tsum_dyadicSlice hX hp hu hπ r).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  split_ifs with hrj
  · have hproj := norm_proj_dyadicSlice_le hX hp hπ j
    have hAp_nn : 0 ≤ NormedSpace.pConvexityConst p := (NormedSpace.pConvexityConst_pos hp.pos).le
    have hrhs_nn : 0 ≤ b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x :=
      mul_nonneg (b.rightDemocracy_nonneg hX _) (b.decreasingCoord_nonneg hX _ x)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hAp_nn p)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖b.proj ((dyadicSlice j).image π) x‖ ^ p
        ≤ (NormedSpace.pConvexityConst p *
            (b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x)) ^ p := by
          rw [← mul_assoc]
          exact Real.rpow_le_rpow (hX.norm_nonneg _) hproj hp.pos.le
      _ = NormedSpace.pConvexityConst p ^ p *
            (b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x) ^ p :=
          Real.mul_rpow hAp_nn hrhs_nn
  · simp

/-- Dyadic condensation of the discrete Lorentz series with weight `k ^ α * h_r(k)`, using the
automatic `2 ^ (1 / p)`-doubling of `rightDemocracy` in any `p`-subadditive quasi-normed space. -/
theorem dyadic_lorentz_block_sum_le {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p α r₀ : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hα : 0 < α) (hr₀ : 0 < r₀) (x : X) :
    (∑' j : ℕ, ENNReal.ofReal
      (((2 : ℝ) ^ ((j : ℝ) * α) * b.rightDemocracy (2 ^ j) *
        b.decreasingCoord hX (2 ^ j - 1) x) ^ r₀)) ≤
      ENNReal.ofReal (1 + (2 : ℝ) ^ ((α + 1 / p) * r₀ + 1)) *
        ∑' k : ℕ+,
          ENNReal.ofReal (((k : ℝ) ^ α * b.rightDemocracy k *
            b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀) / (k : ENNReal) := by
  set S_lor : ENNReal := ∑' k : ℕ+,
    ENNReal.ofReal (((k : ℝ) ^ α * b.rightDemocracy k *
      b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀) / (k : ENNReal)
  have hterm_ge : ∀ N : ℕ,
      ENNReal.ofReal (∑ k ∈ Finset.Icc (1 : ℕ) N,
        ((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ)) ≤
        S_lor := fun N ↦ by
    have hnn : ∀ k ∈ Finset.Icc (1 : ℕ) N,
        0 ≤ ((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ) :=
      fun k _ ↦ div_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (b.rightDemocracy_nonneg hX k)) (b.decreasingCoord_nonneg hX (k - 1) x)) r₀)
        (Nat.cast_nonneg k)
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    have hcongr :
        ∑ k ∈ Finset.Icc (1 : ℕ) N, ENNReal.ofReal
          (((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ)) =
        ∑ k ∈ pnatIcc N,
          ENNReal.ofReal (((k : ℝ) ^ α * b.rightDemocracy k *
            b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀) / (k : ENNReal) := by
      rw [sum_pnatIcc N (fun n ↦ ENNReal.ofReal
        (((n : ℝ) ^ α * b.rightDemocracy n *
          b.decreasingCoord hX (n - 1) x) ^ r₀) / (n : ENNReal))]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast]
    rw [hcongr]
    exact sum_le_tsum (pnatIcc N)
  have hj0 :
      ENNReal.ofReal (((2 : ℝ) ^ ((0 : ℝ) * α) * b.rightDemocracy (2 ^ 0) *
        b.decreasingCoord hX (2 ^ 0 - 1) x) ^ r₀) ≤ 1 * S_lor := by
    simpa using hterm_ge 1
  have hj_succ : ∀ R : ℕ,
      (∑ m ∈ Finset.range R, ENNReal.ofReal
        (((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
          b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((α + 1 / p) * r₀ + 1)) * S_lor := fun R ↦ by
    have hblock : ∀ m : ℕ,
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
          b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀ ≤
          (2 : ℝ) ^ ((α + 1 / p) * r₀ + 1) *
            ∑ k ∈ Finset.Icc (2 ^ m : ℕ) (2 ^ (m + 1) - 1),
              ((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ) :=
      fun m ↦ by
        have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ zero_lt_two
        have hcard : (Finset.Icc (2 ^ m : ℕ) (2 ^ (m + 1) - 1)).card = 2 ^ m := by
          rw [Nat.card_Icc]
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        have hpt : ∀ k ∈ Finset.Icc (2 ^ m : ℕ) (2 ^ (m + 1) - 1),
            (((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
              b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤
              (2 : ℝ) ^ ((α + 1 / p) * r₀) *
                (((k : ℝ) ^ α * b.rightDemocracy k *
                  b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ)) := fun k hk ↦ by
          obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (h2m_pos.trans hklo)
          have hk_hi : (k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
            have : k ≤ 2 ^ (m + 1) := by omega
            exact_mod_cast this
          have hpow_le : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) ≤ (2 : ℝ) ^ α * (k : ℝ) ^ α := by
            have h1 : (2 : ℝ) ^ (m + 1 : ℕ) ≤ 2 * (k : ℝ) := by
              have : 2 ^ (m + 1) ≤ 2 * k := by rw [pow_succ']; omega
              exact_mod_cast this
            calc (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α)
                = ((2 : ℝ) ^ (m + 1 : ℕ)) ^ α := by
                  rw [← Real.rpow_natCast 2 (m + 1), ← Real.rpow_mul zero_le_two]
              _ ≤ (2 * (k : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
              _ = (2 : ℝ) ^ α * (k : ℝ) ^ α := Real.mul_rpow zero_le_two hk_pos.le
          have hr_le : b.rightDemocracy (2 ^ (m + 1)) ≤
              (2 : ℝ) ^ (1 / p) * b.rightDemocracy k := by
            calc b.rightDemocracy (2 ^ (m + 1))
                = b.rightDemocracy (2 * 2 ^ m) := by rw [pow_succ']
              _ ≤ (2 : ℝ) ^ (1 / p) * b.rightDemocracy (2 ^ m) :=
                  b.rightDemocracy_two_mul_le hX hp _
              _ ≤ (2 : ℝ) ^ (1 / p) * b.rightDemocracy k :=
                  mul_le_mul_of_nonneg_left (b.rightDemocracy_mono hX hklo) (by positivity)
          have hc_le : b.decreasingCoord hX (2 ^ (m + 1) - 1) x ≤
              b.decreasingCoord hX (k - 1) x :=
            b.decreasingCoord_antitone hX x (by omega)
          have hbase_le :
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
                b.decreasingCoord hX (2 ^ (m + 1) - 1) x ≤
              (2 : ℝ) ^ (α + 1 / p) *
                ((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) := by
            have h12 : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) ≤
                ((2 : ℝ) ^ α * (k : ℝ) ^ α) * ((2 : ℝ) ^ (1 / p) * b.rightDemocracy k) :=
              mul_le_mul hpow_le hr_le (b.rightDemocracy_nonneg hX _) (by positivity)
            have h123 := mul_le_mul h12 hc_le (b.decreasingCoord_nonneg hX _ x)
              (mul_nonneg (by positivity) (mul_nonneg (by positivity)
                (b.rightDemocracy_nonneg hX k)))
            refine h123.trans_eq ?_
            rw [Real.rpow_add two_pos]
            ring
          have hrpow_le :
              ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
                b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀ ≤
              (2 : ℝ) ^ ((α + 1 / p) * r₀) *
                ((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) ^ r₀ := by
            have h0 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by positivity)
              (b.rightDemocracy_nonneg hX _)) (b.decreasingCoord_nonneg hX _ x)) hbase_le hr₀.le
            rwa [Real.mul_rpow (by positivity) (mul_nonneg (mul_nonneg (by positivity)
              (b.rightDemocracy_nonneg hX k)) (b.decreasingCoord_nonneg hX _ x)),
              ← Real.rpow_mul zero_le_two] at h0
          rw [← mul_div_assoc]
          exact div_le_div₀
            (mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg
              (mul_nonneg (by positivity) (b.rightDemocracy_nonneg hX k))
              (b.decreasingCoord_nonneg hX _ x)) r₀))
            hrpow_le hk_pos hk_hi
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum] at hsum
        have hratio : ((2 ^ m : ℕ) : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by
          rw [pow_succ']; push_cast; have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hne]
        have hmul2 := mul_le_mul_of_nonneg_left hsum zero_le_two
        refine (le_of_eq ?_).trans (hmul2.trans_eq ?_)
        · have h2m : 2 * (((2 ^ m : ℕ) : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) = 1 := by
            rw [hratio]; norm_num
          calc _ = (2 * (((2 ^ m : ℕ) : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
                (((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
                  b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀) := by rw [h2m, one_mul]
            _ = _ := by ring
        · rw [← mul_assoc, Real.rpow_add two_pos, Real.rpow_one, mul_comm (2 : ℝ)]
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ R - 1) =
        (Finset.range R).biUnion fun m ↦ Finset.Icc (2 ^ m : ℕ) (2 ^ (m + 1) - 1) := by
      induction R with
      | zero => simp
      | succ R ih =>
        rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]
        have : 1 ≤ 2 ^ R := Nat.one_le_pow _ _ zero_lt_two
        have : 2 ^ (R + 1) = 2 * 2 ^ R := by ring
        omega
    have hdisj :
        Pairwise (Disjoint on fun m : ℕ ↦ Finset.Icc (2 ^ m : ℕ) (2 ^ (m + 1) - 1)) := by
      intro m₁ m₂ hne
      wlog hlt : m₁ < m₂ generalizing m₁ m₂
      · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
      change Disjoint (Finset.Icc (2 ^ m₁ : ℕ) (2 ^ (m₁ + 1) - 1))
        (Finset.Icc (2 ^ m₂ : ℕ) (2 ^ (m₂ + 1) - 1))
      rw [Finset.disjoint_left]; intro k hk₁ hk₂
      simp only [Finset.mem_Icc] at hk₁ hk₂
      have : 1 ≤ 2 ^ (m₁ + 1) := Nat.one_le_pow _ _ zero_lt_two
      have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right zero_lt_two hlt
      omega
    have hsum_real :
        (∑ m ∈ Finset.range R,
          ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
            b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀) ≤
          (2 : ℝ) ^ ((α + 1 / p) * r₀ + 1) *
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ R - 1),
              ((k : ℝ) ^ α * b.rightDemocracy k *
                b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ) := by
      calc _ ≤ ∑ m ∈ Finset.range R, (2 : ℝ) ^ ((α + 1 / p) * r₀ + 1) *
              ∑ k ∈ Finset.Icc (2 ^ m : ℕ) (2 ^ (m + 1) - 1),
                ((k : ℝ) ^ α * b.rightDemocracy k *
                  b.decreasingCoord hX (k - 1) x) ^ r₀ / (k : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ hblock m
        _ = _ := by rw [← Finset.mul_sum, hsplit, Finset.sum_biUnion (hdisj.set_pairwise _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg
      (by positivity) (b.rightDemocracy_nonneg hX _)) (b.decreasingCoord_nonneg hX _ x)) r₀)]
    refine (ENNReal.ofReal_le_ofReal hsum_real).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hterm_ge (2 ^ R - 1)) _
  have htsum_split :
      (∑' j : ℕ, ENNReal.ofReal
        (((2 : ℝ) ^ ((j : ℝ) * α) * b.rightDemocracy (2 ^ j) *
          b.decreasingCoord hX (2 ^ j - 1) x) ^ r₀)) =
        ENNReal.ofReal (((2 : ℝ) ^ ((0 : ℝ) * α) * b.rightDemocracy (2 ^ 0) *
          b.decreasingCoord hX (2 ^ 0 - 1) x) ^ r₀) +
        ∑' m : ℕ, ENNReal.ofReal
          (((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
            b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀) := by
    have h1 := CompleteLattice.summable.sum_add_tsum_nat_add'
      (f := fun j : ℕ ↦ ENNReal.ofReal
        (((2 : ℝ) ^ ((j : ℝ) * α) * b.rightDemocracy (2 ^ j) *
          b.decreasingCoord hX (2 ^ j - 1) x) ^ r₀)) (k := 1)
    simpa only [Finset.sum_range_one, Nat.cast_zero] using h1.symm
  have htail_le :
      (∑' m : ℕ, ENNReal.ofReal
        (((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * α) * b.rightDemocracy (2 ^ (m + 1)) *
          b.decreasingCoord hX (2 ^ (m + 1) - 1) x) ^ r₀)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((α + 1 / p) * r₀ + 1)) * S_lor := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hj_succ
  rw [htsum_split]
  calc _ ≤ 1 * S_lor + ENNReal.ofReal ((2 : ℝ) ^ ((α + 1 / p) * r₀ + 1)) * S_lor :=
        add_le_add hj0 htail_le
    _ = (1 + ENNReal.ofReal ((2 : ℝ) ^ ((α + 1 / p) * r₀ + 1))) * S_lor := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (1 + (2 : ℝ) ^ ((α + 1 / p) * r₀ + 1)) * S_lor := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]

/-! ### Section 2: Unit-sign convexity and coordinate-times-left-democracy bounds -/

/-- Passing from `[0, 1]`-subset sums (`‖∑_{n ∈ F} v n‖ ≤ B` for `F ⊆ S`) to arbitrary unit-sign
sums (`‖ε n‖ = 1`) in a `p`-subadditive quasi-normed space over `𝕜 ∈ {ℝ, ℂ}`, incurring the
universal factor `4 ^ (1 / p) * A_p` by splitting into positive/negative real and imaginary
parts. -/
theorem norm_unitSign_sum_le_four_rpow {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {K p B : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (hp : NormedSpace.IsPSubadditiveNorm X p) (hB : 0 ≤ B)
    (S : Finset ℕ) (v : ℕ → X)
    (hsub : ∀ F ⊆ S, ‖∑ n ∈ F, v n‖ ≤ B)
    (ε : ℕ → 𝕜) (hε : ∀ n ∈ S, ‖ε n‖ = 1) :
    ‖∑ n ∈ S, ε n • v n‖ ≤ (4 : ℝ) ^ (1 / p) * NormedSpace.pConvexityConst p * B := by
  have hAp_pos : 0 < NormedSpace.pConvexityConst p := NormedSpace.pConvexityConst_pos hp.pos
  have hreal : ∀ f : ℕ → ℝ, (∀ n ∈ S, |f n| ≤ 1) →
      ‖∑ n ∈ S, ((f n : ℝ) : 𝕜) • v n‖ ≤
        (2 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p * B) := fun f hf ↦ by
    have hsplit : ∑ n ∈ S, ((f n : ℝ) : 𝕜) • v n =
        (∑ n ∈ S, ((max (f n) 0 : ℝ) : 𝕜) • v n) +
          (-(∑ n ∈ S, ((max (-f n) 0 : ℝ) : 𝕜) • v n)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← neg_smul, ← add_smul, ← sub_eq_add_neg, ← RCLike.ofReal_sub]; congr 2
      rcases le_total 0 (f n) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hIcc : ∀ g : ℕ → ℝ, (∀ n ∈ S, 0 ≤ g n ∧ g n ≤ 1) →
        ‖∑ n ∈ S, ((g n : ℝ) : 𝕜) • v n‖ ≤ NormedSpace.pConvexityConst p * B := fun g hg ↦
      hp.norm_sum_smul_le_of_mem_Icc hX.isQuasiNorm S v g hg hsub
    have h1 := hIcc (fun n ↦ max (f n) 0) fun n hn ↦
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf n hn)) zero_le_one⟩
    have h2 : ‖-(∑ n ∈ S, ((max (-f n) 0 : ℝ) : 𝕜) • v n)‖ ≤
        NormedSpace.pConvexityConst p * B := by
      rw [hX.norm_neg]
      exact hIcc (fun n ↦ max (-f n) 0) fun n hn ↦
        ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf n hn)) zero_le_one⟩
    set B₀ : ℝ := NormedSpace.pConvexityConst p * B
    have hB₀_nn : 0 ≤ B₀ := mul_nonneg hAp_pos.le hB
    rw [hsplit]
    have hpow : ‖(∑ n ∈ S, ((max (f n) 0 : ℝ) : 𝕜) • v n) +
        (-(∑ n ∈ S, ((max (-f n) 0 : ℝ) : 𝕜) • v n))‖ ^ p ≤ 2 * B₀ ^ p := by
      calc _ ≤ ‖∑ n ∈ S, ((max (f n) 0 : ℝ) : 𝕜) • v n‖ ^ p +
              ‖-(∑ n ∈ S, ((max (-f n) 0 : ℝ) : 𝕜) • v n)‖ ^ p := hp.norm_add_rpow_le _ _
        _ ≤ B₀ ^ p + B₀ ^ p := add_le_add (Real.rpow_le_rpow (hX.norm_nonneg _) h1 hp.pos.le)
            (Real.rpow_le_rpow (hX.norm_nonneg _) h2 hp.pos.le)
        _ = 2 * B₀ ^ p := by ring
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hpow
      (one_div_pos.mpr hp.pos).le
    rwa [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hB₀_nn p),
      ← Real.rpow_mul hB₀_nn, mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hroot
  have hre_im : ∑ n ∈ S, ε n • v n =
      (∑ n ∈ S, ((RCLike.re (ε n) : ℝ) : 𝕜) • v n) +
        (RCLike.I : 𝕜) • ∑ n ∈ S, ((RCLike.im (ε n) : ℝ) : 𝕜) • v n := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul, ← add_smul, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  set B₁ : ℝ := (2 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p * B)
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg (by positivity) (mul_nonneg hAp_pos.le hB)
  have hre := hreal (fun n ↦ RCLike.re (ε n)) fun n hn ↦
    (RCLike.abs_re_le_norm _).trans_eq (hε n hn)
  have him : ‖(RCLike.I : 𝕜) • ∑ n ∈ S, ((RCLike.im (ε n) : ℝ) : 𝕜) • v n‖ ≤ B₁ := by
    rw [hX.norm_smul]
    exact ((mul_le_mul_of_nonneg_right (by rw [RCLike.norm_I]; split_ifs <;> norm_num)
      (hX.norm_nonneg _)).trans_eq (one_mul _)).trans
      (hreal (fun n ↦ RCLike.im (ε n)) fun n hn ↦ (RCLike.abs_im_le_norm _).trans_eq (hε n hn))
  rw [hre_im]
  have hpow : ‖(∑ n ∈ S, ((RCLike.re (ε n) : ℝ) : 𝕜) • v n) +
      (RCLike.I : 𝕜) • ∑ n ∈ S, ((RCLike.im (ε n) : ℝ) : 𝕜) • v n‖ ^ p ≤ 2 * B₁ ^ p := by
    calc _ ≤ ‖∑ n ∈ S, ((RCLike.re (ε n) : ℝ) : 𝕜) • v n‖ ^ p +
            ‖(RCLike.I : 𝕜) • ∑ n ∈ S, ((RCLike.im (ε n) : ℝ) : 𝕜) • v n‖ ^ p :=
          hp.norm_add_rpow_le _ _
      _ ≤ B₁ ^ p + B₁ ^ p := add_le_add (Real.rpow_le_rpow (hX.norm_nonneg _) hre hp.pos.le)
          (Real.rpow_le_rpow (hX.norm_nonneg _) him hp.pos.le)
      _ = 2 * B₁ ^ p := by ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hpow
    (one_div_pos.mpr hp.pos).le
  rw [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    Real.mul_rpow zero_le_two (Real.rpow_nonneg hB₁_nn p),
    ← Real.rpow_mul hB₁_nn, mul_one_div_cancel hp.pos.ne', Real.rpow_one] at hroot
  refine hroot.trans_eq ?_
  dsimp only [B₁]
  rw [← mul_assoc, ← Real.mul_rpow zero_le_two zero_le_two]
  norm_num; ring

/-- Key lower-embedding inequality: for `2 * m ≤ k`, `decreasingCoord (k - 1) x * h_l(m)`
is controlled by `sigmaError m x` for any unconditional basis in a `p`-Banach space. -/
theorem decreasingCoord_mul_leftDemocracy_le_sigmaError {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p K_u : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) (x : X) {m k : ℕ} (hmk : 2 * m ≤ k) :
    b.decreasingCoord hX (k - 1) x * b.leftDemocracy m ≤
      (4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u * b.sigmaError m x := by
  classical
  obtain ⟨hKu0, hKu_bound⟩ := (b.isUnconditionalWith_iff K_u).mp hu
  obtain ⟨π, hπ⟩ := b.exists_isGreedyOrdering hX x
  have hinj := ((b.isGreedyOrdering_iff x π).mp hπ).1
  set C_p : ℝ := (4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u
  have hAp_pos : 0 < NormedSpace.pConvexityConst p := NormedSpace.pConvexityConst_pos hp.pos
  have hCp_pos : 0 < C_p := by positivity
  set μ : ℝ := b.decreasingCoord hX (k - 1) x
  have hμ_nn : 0 ≤ μ := b.decreasingCoord_nonneg hX (k - 1) x
  by_cases hμ0 : μ = 0
  · rw [hμ0, zero_mul]
    exact mul_nonneg hCp_pos.le (b.sigmaError_nonneg hX m x)
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    rw [← div_le_iff₀' hCp_pos, b.sigmaError_def]
    refine le_csInf ⟨‖x‖, Finset.range m, fun _ ↦ 0, Finset.card_range m, by simp⟩ ?_
    rintro _ ⟨B, c, hBcard, rfl⟩
    rw [div_le_iff₀' hCp_pos]
    let z : X := ∑ n ∈ B, c n • b n
    let A : Finset ℕ := (Finset.range k).image π
    have hA_card : A.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    let S : Finset ℕ := A \ B
    have hS_card : m ≤ S.card := by
      have h1 : S.card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
      have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hcoord_ge : ∀ n ∈ S, μ ≤ ‖b.coord n (x - z)‖ := fun n hn ↦ by
      obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hnA
      have hi_le : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
      rw [map_sub, b.coord_sum, ite_eq_right hnB, sub_zero,
        ← b.decreasingCoord_eq_of_isGreedyOrdering hX hπ i]
      exact b.decreasingCoord_antitone hX x hi_le
    let d : ℕ → 𝕜 := fun n ↦ ((μ : ℝ) : 𝕜) * (b.coord n (x - z))⁻¹
    have hd_norm : ∀ n ∈ S, ‖d n‖ ≤ 1 := fun n hn ↦ by
      have hge := hcoord_ge n hn
      have hpos : 0 < ‖b.coord n (x - z)‖ := hμ_pos.trans_le hge
      dsimp only [d]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hμ_pos, norm_inv, mul_inv_le_iff₀ hpos, one_mul]
      exact hge
    have hconv := hp.norm_sum_smul_le_of_norm_le_one hX.isQuasiNorm S
      (fun n ↦ b.coord n (x - z) • b n) d hd_norm fun ε hε ↦
        norm_unitSign_sum_le_four_rpow hX hp (mul_nonneg hKu0.le (hX.norm_nonneg _)) S
          (fun n ↦ b.coord n (x - z) • b n)
          (fun F _ ↦ by simpa only [b.proj_def] using hKu_bound F (x - z)) ε hε
    have hsum_ind :
        ∑ n ∈ S, d n • (b.coord n (x - z) • b n) =
          ((μ : ℝ) : 𝕜) • b.indicatorSum (fun _ ↦ 1) S := by
      rw [b.indicatorSum_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnz : b.coord n (x - z) ≠ 0 := norm_pos_iff.mp (hμ_pos.trans_le (hcoord_ge n hn))
      dsimp only [d]
      rw [one_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hnz, mul_one]
    have hld : b.leftDemocracy m ≤ ‖b.indicatorSum (fun _ ↦ 1) S‖ := by
      rw [b.leftDemocracy_def]
      exact csInf_le (b.bddBelow_leftDemocracy_set hX m)
        ⟨S, fun _ ↦ 1, hS_card, isUnitSign_const_one.isUnitSignOn S, rfl⟩
    calc μ * b.leftDemocracy m
        ≤ μ * ‖b.indicatorSum (fun _ ↦ 1) S‖ := mul_le_mul_of_nonneg_left hld hμ_pos.le
      _ = ‖((μ : ℝ) : 𝕜) • b.indicatorSum (fun _ ↦ 1) S‖ := by
          rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hμ_pos]
      _ = ‖∑ n ∈ S, d n • (b.coord n (x - z) • b n)‖ := by rw [hsum_ind]
      _ ≤ NormedSpace.pConvexityConst p *
            ((4 : ℝ) ^ (1 / p) * NormedSpace.pConvexityConst p * (K_u * ‖x - z‖)) := hconv
      _ = C_p * ‖x - z‖ := by dsimp only [C_p]; ring

/-- Base `k = 1` bound: `decreasingCoord 0 x * h_l(1) ≤ K_u * ‖x‖`. -/
theorem decreasingCoord_zero_mul_leftDemocracy_one_le {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K K_u : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hu : b.IsUnconditionalWith K_u) (x : X) :
    b.decreasingCoord hX 0 x * b.leftDemocracy 1 ≤ K_u * ‖x‖ := by
  classical
  obtain ⟨_, hKu_bound⟩ := (b.isUnconditionalWith_iff K_u).mp hu
  obtain ⟨π, hπ⟩ := b.exists_isGreedyOrdering hX x
  rw [b.decreasingCoord_eq_of_isGreedyOrdering hX hπ 0]
  calc ‖b.coord (π 0) x‖ * b.leftDemocracy 1
      ≤ ‖b.coord (π 0) x‖ * ‖b (π 0)‖ :=
        mul_le_mul_of_nonneg_left (b.leftDemocracy_one_le_norm_basis hX (π 0)) (norm_nonneg _)
    _ = ‖b.proj {π 0} x‖ := by rw [b.proj_def, Finset.sum_singleton, hX.norm_smul]
    _ ≤ K_u * ‖x‖ := hKu_bound {π 0} x

/-- Combining `decreasingCoord_mul_leftDemocracy_le_sigmaError` with `d`-doubling of `h_l` gives
`decreasingCoord (k - 1) x * h_l(k) ≤ C * sigmaError (k / 2) x` for all `k ≥ 2`. -/
theorem decreasingCoord_mul_leftDemocracy_le_of_doubling {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p K_u d : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) (hd : 1 ≤ d)
    (hdoub : ∀ m : ℕ, 1 ≤ m → b.leftDemocracy (2 * m) ≤ d * b.leftDemocracy m)
    (x : X) {k : ℕ} (hk : 2 ≤ k) :
    b.decreasingCoord hX (k - 1) x * b.leftDemocracy k ≤
      d ^ 2 * ((4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u) *
        b.sigmaError (k / 2) x := by
  have hm1 : 1 ≤ k / 2 := by omega
  have h2m : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have hk_le_4m : k ≤ 2 * (2 * (k / 2)) := by omega
  have hld_le : b.leftDemocracy k ≤ d ^ 2 * b.leftDemocracy (k / 2) := by
    calc b.leftDemocracy k
        ≤ b.leftDemocracy (2 * (2 * (k / 2))) := b.leftDemocracy_mono hX hk_le_4m
      _ ≤ d * b.leftDemocracy (2 * (k / 2)) := hdoub (2 * (k / 2)) (by omega)
      _ ≤ d * (d * b.leftDemocracy (k / 2)) :=
          mul_le_mul_of_nonneg_left (hdoub (k / 2) hm1) (zero_le_one.trans hd)
      _ = d ^ 2 * b.leftDemocracy (k / 2) := by ring
  calc b.decreasingCoord hX (k - 1) x * b.leftDemocracy k
      ≤ b.decreasingCoord hX (k - 1) x * (d ^ 2 * b.leftDemocracy (k / 2)) :=
        mul_le_mul_of_nonneg_left hld_le (b.decreasingCoord_nonneg hX (k - 1) x)
    _ = d ^ 2 * (b.decreasingCoord hX (k - 1) x * b.leftDemocracy (k / 2)) := by ring
    _ ≤ d ^ 2 *
          (((4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u) *
            b.sigmaError (k / 2) x) :=
        mul_le_mul_of_nonneg_left
          (decreasingCoord_mul_leftDemocracy_le_sigmaError hX hp hu x h2m) (sq_nonneg d)
    _ = d ^ 2 * ((4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u) *
          b.sigmaError (k / 2) x := by ring

end MarkushevichBasis

end GreedyBasis
