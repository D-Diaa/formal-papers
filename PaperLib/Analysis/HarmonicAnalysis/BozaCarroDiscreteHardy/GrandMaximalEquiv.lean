/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.WhitneyPartition
public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteGrandMaximal

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Grand Maximal Characterization of Discrete Hardy Spaces on `ℤ^n`

Converse embedding `H^p_{max, s}(ℤ^n) ↪ H^{p, ∞, s}_{at}(ℤ^n)` and full grand maximal
characterization of `H^p(ℤ^n)` (`n ≥ 1`, `0 < p ≤ 1`, `s ≥ ⌊n(p⁻¹ - 1)⌋`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Weighted polynomial projections and grand maximal bounds**: `η_w`-weighted orthogonal
   projections onto `polySubmodule n s`, vanishing on disjoint neighborhoods, and uniform `ℓ^∞`
   bounds on `whitneyStar w` via `discreteScaleConv`.
2. **Converse atomic decomposition**: telescoping smooth approximations `g_k`, cross-projections
   `P_{k, m, w}`, `(p, ∞, s)`-atomic summation, and
   `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_tsum_discreteGrandMaximal`.
3. **Full characterization**: two-sided `p`-energy and space equivalence between
   `H^p_{max, s}(ℤ^n)` and `H^{p, ∞, s}_{at}(ℤ^n)`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.weightedPolyProj`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.sum_weightedPolyProj_ortho`,
  `PaperLib.BozaCarroDiscreteHardy.sum_weightedPolyProj_finset_zero`,
  `PaperLib.BozaCarroDiscreteHardy.weightedPolyProj_eq_zero_of_support_disjoint`,
  `PaperLib.BozaCarroDiscreteHardy.exists_weightedPolyProj_star_bound`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_tsum_discreteGrandMaximal`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_le_mul_eLpNorm_discreteGrandMaximal`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyENorm_le_mul_eLpNorm_discreteGrandMaximal`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteGrandMaximal.memDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.memDiscreteGrandMaximal_iff_memDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.discreteAtomicHardyEPow_equiv_discreteGrandMaximal`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal ContDiff Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Weighted Polynomial Projections and Grand Maximal Estimates -/

section WeightedProjection

private lemma star_mem_polySubmodule {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n d) : (fun j ↦ star (P j)) ∈ polySubmodule n d := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp hP
  exact isPolyOfDeg_iff.mpr ⟨fun β ↦ star (c β), by
    ext j; simp [multiPow_def, star_sum, star_mul', star_prod, star_pow]⟩

private noncomputable def weightedL2 {n : ℕ} (w : ℕ × (Fin n → ℤ)) (η : (Fin n → ℤ) → ℝ)
    (f : (Fin n → ℤ) → ℂ) : EuclideanSpace ℂ ↥(whitneyStar w) :=
  WithLp.toLp 2 fun j : ↥(whitneyStar w) ↦ (√(η j.1) : ℂ) * f j.1

private noncomputable def weightedL2Linear {n : ℕ} (w : ℕ × (Fin n → ℤ)) (η : (Fin n → ℤ) → ℝ) :
    ((Fin n → ℤ) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ↥(whitneyStar w) where
  toFun := weightedL2 w η
  map_add' _ _ := by ext j; simp [weightedL2, mul_add]
  map_smul' _ _ := by ext j; simp [weightedL2]; ring

private noncomputable def weightedPolySubmodule {n : ℕ} (w : ℕ × (Fin n → ℤ))
    (η : (Fin n → ℤ) → ℝ) (s : ℕ) : Submodule ℂ (EuclideanSpace ℂ ↥(whitneyStar w)) :=
  (polySubmodule n s).map (weightedL2Linear w η)

private noncomputable instance instHasOrthoProjWeightedPoly {n : ℕ} (w : ℕ × (Fin n → ℤ))
    (η : (Fin n → ℤ) → ℝ) (s : ℕ) : (weightedPolySubmodule w η s).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Weighted orthogonal polynomial projection of `f` onto `polySubmodule n s` with weight `η` on
`whitneyStar w` (evaluated to the constant `f w.2` when `w.1 = 0`). -/
noncomputable def weightedPolyProj {n : ℕ} (w : ℕ × (Fin n → ℤ)) (η : (Fin n → ℤ) → ℝ)
    (s : ℕ) (f : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  if w.1 = 0 then fun _ ↦ f w.2
  else Classical.choose ((Submodule.mem_map).mp (Submodule.starProjection_apply_mem
    (weightedPolySubmodule w η s) (weightedL2 w η f)))

/-- `weightedPolyProj w η s f` is a polynomial of total degree at most `s`. -/
theorem weightedPolyProj_mem_polySubmodule {n : ℕ} (w : ℕ × (Fin n → ℤ))
    (η : (Fin n → ℤ) → ℝ) (s : ℕ) (f : (Fin n → ℤ) → ℂ) :
    weightedPolyProj w η s f ∈ polySubmodule n s := by
  dsimp only [weightedPolyProj]; split_ifs
  · exact const_mem_polySubmodule _
  · exact (Classical.choose_spec ((Submodule.mem_map).mp (Submodule.starProjection_apply_mem
      (weightedPolySubmodule w η s) (weightedL2 w η f)))).1

private lemma weightedPolyProj_eq_starProj {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : 0 < w.1)
    (η : (Fin n → ℤ) → ℝ) (s : ℕ) (f : (Fin n → ℤ) → ℂ) :
    weightedL2 w η (weightedPolyProj w η s f) =
      (weightedPolySubmodule w η s).starProjection (weightedL2 w η f) := by
  dsimp only [weightedPolyProj]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw.ne']
  exact (Classical.choose_spec ((Submodule.mem_map).mp (Submodule.starProjection_apply_mem
    (weightedPolySubmodule w η s) (weightedL2 w η f)))).2

/-- At Whitney scale `0`, `weightedPolyProj w η s f` is the constant value `f w.2`. -/
theorem weightedPolyProj_zero_apply {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : w.1 = 0)
    (η : (Fin n → ℤ) → ℝ) (s : ℕ) (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    weightedPolyProj w η s f j = f w.2 := by
  dsimp only [weightedPolyProj]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]

/-- Evaluates `weightedPolyProj (0, k) η s f` to `f k`. -/
@[simp] theorem weightedPolyProj_zero_fst {n : ℕ} (k : Fin n → ℤ) (η : (Fin n → ℤ) → ℝ)
    (s : ℕ) (f : (Fin n → ℤ) → ℂ) (j : Fin n → ℤ) :
    weightedPolyProj (0, k) η s f j = f k :=
  weightedPolyProj_zero_apply rfl η s f j

/-- `η`-weighted orthogonality of `f - weightedPolyProj w η s f` to `polySubmodule n s`. -/
theorem sum_weightedPolyProj_ortho {n : ℕ} (w : ℕ × (Fin n → ℤ)) {η : (Fin n → ℤ) → ℝ}
    (hη_nonneg : ∀ j, 0 ≤ η j) (s : ℕ) (f : (Fin n → ℤ) → ℂ) {Q : (Fin n → ℤ) → ℂ}
    (hQ : Q ∈ polySubmodule n s) :
    ∑ j ∈ whitneyStar w, Q j * (f j - weightedPolyProj w η s f j) * (η j : ℂ) = 0 := by
  by_cases h0 : w.1 = 0
  · rw [whitneyStar_zero h0]; simp [weightedPolyProj_zero_apply h0]
  · have horth := Submodule.starProjection_inner_eq_zero (K := weightedPolySubmodule w η s)
      (weightedL2 w η f) (weightedL2 w η (fun j ↦ star (Q j)))
      (Submodule.mem_map.mpr ⟨_, star_mem_polySubmodule hQ, rfl⟩)
    have horth' : inner ℂ (weightedL2 w η (fun j ↦ star (Q j))) (weightedL2 w η f -
        (weightedPolySubmodule w η s).starProjection (weightedL2 w η f)) = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [← weightedPolyProj_eq_starProj (Nat.pos_of_ne_zero h0) η s f, PiLp.inner_apply] at horth'
    rw [← Finset.sum_coe_sort (whitneyStar w)
      fun j ↦ Q j * (f j - weightedPolyProj w η s f j) * (η j : ℂ), ← horth']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : ((√(η j.1) : ℂ)) * (√(η j.1) : ℂ) = (η j.1 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hη_nonneg j.1)
    dsimp only [weightedL2, PiLp.sub_apply]
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, starRingEnd_apply, star_star, ← hsq]
    ring

private lemma eq_zero_of_sum_star_mul_eta_eq_zero {n s : ℕ} {w : ℕ × (Fin n → ℤ)}
    (hw : rMin s ≤ w.1) {η : (Fin n → ℤ) → ℝ} (hη0 : ∀ j, 0 ≤ η j)
    (hη_pos : ∀ j ∈ whitneyCube w, 0 < η j) {S : (Fin n → ℤ) → ℂ}
    (hS_mem : S ∈ polySubmodule n s)
    (hnorm_sum : ∑ j ∈ whitneyStar w, star (S j) * S j * (η j : ℂ) = 0) :
    ∀ j : Fin n → ℤ, S j = 0 := by
  have hre_sum : ∑ j ∈ whitneyStar w, (η j * ‖S j‖ ^ 2) = 0 := by
    rw [← Complex.zero_re, ← hnorm_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hScube0 : ∀ j ∈ whitneyCube w, S j = 0 := fun j hj ↦ by
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hη0 i) (sq_nonneg _)).mp hre_sum j (whitneyCube_subset_whitneyStar w hj)
    exact (mul_eq_zero.mp hmul0).elim (fun hη ↦ absurd hη (hη_pos j hj).ne')
      (fun hS ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hS))
  obtain ⟨_, _, hC⟩ := exists_poly_taylorCoeff_markov_le n s
  obtain ⟨c, hc_eq, hc_bd⟩ := hC (dyadicCorner w.1 w.2) (2 ^ w.1)
    ((le_two_pow_rMin s).trans (Nat.pow_le_pow_right two_pos hw)) S hS_mem
  have hc0 : ∀ β ∈ polyIdxFinset n s, c β = 0 := fun β hβ ↦ by
    have hbd := hc_bd β hβ
    have hcube0 : ∑ i ∈ discreteCube (dyadicCorner w.1 w.2) (2 ^ w.1), ‖S i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hScube0 i hi, norm_zero, sq, mul_zero]
    rw [hcube0, mul_zero, Real.sqrt_zero, mul_zero] at hbd
    have hL_pos : (0 : ℝ) < ((2 ^ w.1 : ℕ) : ℝ) ^ ∑ l : Fin n, β l := by positivity
    exact (mul_eq_zero.mp (le_antisymm hbd (mul_nonneg (norm_nonneg _) hL_pos.le))).elim
      norm_eq_zero.mp fun hL0 ↦ absurd hL0 hL_pos.ne'
  intro j; rw [hc_eq j]
  exact Finset.sum_eq_zero fun β hβ ↦ by rw [hc0 β hβ, zero_mul]

/-- Finite sum of `weightedPolyProj w η s (f_i i)` vanishes when `∑ i, f_i i` is `η`-orthogonal
to `polySubmodule n s`. -/
theorem sum_weightedPolyProj_finset_zero {n s : ℕ} {w : ℕ × (Fin n → ℤ)}
    (hw : rMin s ≤ w.1) {η : (Fin n → ℤ) → ℝ} (hη0 : ∀ j, 0 ≤ η j)
    (hη_pos : ∀ j ∈ whitneyCube w, 0 < η j) {ι : Type*} (F : Finset ι)
    (f_i : ι → (Fin n → ℤ) → ℂ) {g : (Fin n → ℤ) → ℂ}
    (hg_sum : ∀ j ∈ whitneyStar w, g j = ∑ i ∈ F, f_i i j)
    (hg_orth : ∀ Q ∈ polySubmodule n s, ∑ j ∈ whitneyStar w, Q j * g j * (η j : ℂ) = 0) :
    ∀ j : Fin n → ℤ, ∑ i ∈ F, weightedPolyProj w η s (f_i i) j = 0 := by
  let S : (Fin n → ℤ) → ℂ := ∑ i ∈ F, weightedPolyProj w η s (f_i i)
  have hS_apply : ∀ j, S j = ∑ i ∈ F, weightedPolyProj w η s (f_i i) j := fun j ↦
    Finset.sum_apply j F _
  have hS_mem : S ∈ polySubmodule n s :=
    Submodule.sum_mem _ fun i _ ↦ weightedPolyProj_mem_polySubmodule w η s (f_i i)
  let Q : (Fin n → ℤ) → ℂ := fun j ↦ star (S j); have hQ_mem := star_mem_polySubmodule hS_mem
  have hsum_orth := Finset.sum_eq_zero (s := F) fun i _ ↦
    sum_weightedPolyProj_ortho w hη0 s (f_i i) hQ_mem
  rw [Finset.sum_comm] at hsum_orth
  have hdiff : ∑ j ∈ whitneyStar w, Q j * (g j - S j) * (η j : ℂ) = 0 := by
    rw [← hsum_orth]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hg_sum j hj, ← hS_apply j]
  have hnorm_sum : ∑ j ∈ whitneyStar w, star (S j) * S j * (η j : ℂ) = 0 := by
    have h0 := sub_eq_zero.mpr ((hg_orth Q hQ_mem).trans hdiff.symm)
    rw [← Finset.sum_sub_distrib] at h0
    convert h0 using 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [Q]; ring
  intro j; rw [← hS_apply j]
  exact eq_zero_of_sum_star_mul_eta_eq_zero hw hη0 hη_pos hS_mem hnorm_sum j

/-- `weightedPolyProj w η s f` vanishes when `η` and `f` have disjoint supports on
`whitneyStar w`. -/
theorem weightedPolyProj_eq_zero_of_support_disjoint {n s : ℕ} {w : ℕ × (Fin n → ℤ)}
    (hw : rMin s ≤ w.1) {η : (Fin n → ℤ) → ℝ} (hη0 : ∀ j, 0 ≤ η j)
    (hη_pos : ∀ j ∈ whitneyCube w, 0 < η j) {f : (Fin n → ℤ) → ℂ}
    (hdisj : ∀ j ∈ whitneyStar w, η j = 0 ∨ f j = 0) :
    ∀ j : Fin n → ℤ, weightedPolyProj w η s f j = 0 := by
  let P := weightedPolyProj w η s f
  have hP_mem := weightedPolyProj_mem_polySubmodule w η s f
  have horth := sum_weightedPolyProj_ortho w hη0 s f (star_mem_polySubmodule hP_mem)
  have hf0 : ∀ j ∈ whitneyStar w, star (P j) * f j * (η j : ℂ) = 0 := fun j hj ↦ by
    rcases hdisj j hj with hη | hf
    · simp [hη]
    · simp [hf]
  have hnorm_sum : ∑ j ∈ whitneyStar w, star (P j) * P j * (η j : ℂ) = 0 := by
    have hsub : ∑ j ∈ whitneyStar w, (star (P j) * f j * (η j : ℂ) -
        star (P j) * P j * (η j : ℂ)) = 0 := by
      rw [← horth]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [Finset.sum_sub_distrib, Finset.sum_eq_zero hf0, zero_sub, neg_eq_zero] at hsub
    exact hsub
  exact eq_zero_of_sum_star_mul_eta_eq_zero hw hη0 hη_pos hP_mem hnorm_sum

private lemma exists_poly_dilCube_norm_le (n s M_dil : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Fin n → ℤ) (L : ℕ), s + 1 ≤ L →
      ∀ (P : (Fin n → ℤ) → ℂ), P ∈ polySubmodule n s → ∀ j ∈ dilCube M_dil a L,
        ‖P j‖ ≤ C * √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := exists_poly_taylorCoeff_markov_le n s
  let C : ℝ := max 1 ((polyIdxFinset n s).card : ℝ) * ((M_dil : ℝ) + 1) ^ s * C₀
  refine ⟨C, by positivity, fun a L hL P hP j hj ↦ ?_⟩
  obtain ⟨c, hc_eq, hc_bd⟩ := hC₀_bd a L hL P hP
  let M₂ : ℝ := √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (by omega : 0 < L))
  have hmp_bd : ∀ β ∈ polyIdxFinset n s,
      ‖multiPow (j - a) β‖ ≤ ((M_dil : ℝ) + 1) ^ s * (L : ℝ) ^ ∑ l : Fin n, β l := fun β hβ ↦ by
    have h_prod : ∀ S : Finset (Fin n), ∏ l ∈ S, |(j l : ℝ) - (a l : ℝ)| ^ β l ≤
        ∏ l ∈ S, (((M_dil : ℝ) + 1) * (L : ℝ)) ^ β l := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert l S hl ih =>
        rw [Finset.prod_insert hl, Finset.prod_insert hl]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by
            have hjl := mem_dilCube_real.mp hj l; rw [abs_le]; constructor <;> nlinarith) _)
          ih (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [multiPow_def, norm_prod]
    calc ∏ l : Fin n, ‖((j l - a l : ℤ) : ℂ) ^ β l‖
        = ∏ l : Fin n, |(j l : ℝ) - (a l : ℝ)| ^ β l :=
          Finset.prod_congr rfl fun l _ ↦ by rw [norm_pow, Complex.norm_intCast]; push_cast; rfl
      _ ≤ ∏ l : Fin n, (((M_dil : ℝ) + 1) * (L : ℝ)) ^ β l := h_prod Finset.univ
      _ = ((M_dil : ℝ) + 1) ^ (∑ l : Fin n, β l) * (L : ℝ) ^ (∑ l : Fin n, β l) := by
          rw [Finset.prod_pow_eq_pow_sum, mul_pow]
      _ ≤ ((M_dil : ℝ) + 1) ^ s * (L : ℝ) ^ (∑ l : Fin n, β l) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith) (mem_polyIdxFinset.mp hβ)) (by positivity)
  rw [hc_eq j]
  calc ‖∑ β ∈ polyIdxFinset n s, c β * multiPow (j - a) β‖
      ≤ ∑ β ∈ polyIdxFinset n s, ‖c β‖ * ‖multiPow (j - a) β‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ ≤ ∑ β ∈ polyIdxFinset n s, ((M_dil : ℝ) + 1) ^ s * (‖c β‖ * (L : ℝ) ^ ∑ l : Fin n, β l) :=
        Finset.sum_le_sum fun β hβ ↦
          (mul_le_mul_of_nonneg_left (hmp_bd β hβ) (norm_nonneg _)).trans_eq (by ring)
    _ ≤ ∑ _β ∈ polyIdxFinset n s, ((M_dil : ℝ) + 1) ^ s * (C₀ * M₂) :=
        Finset.sum_le_sum fun β hβ ↦ mul_le_mul_of_nonneg_left (hc_bd β hβ) (by positivity)
    _ ≤ C * M₂ := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C]
        calc ((polyIdxFinset n s).card : ℝ) * (((M_dil : ℝ) + 1) ^ s * (C₀ * M₂))
            = ((polyIdxFinset n s).card : ℝ) * ((M_dil : ℝ) + 1) ^ s * C₀ * M₂ := by ring
          _ ≤ max 1 ((polyIdxFinset n s).card : ℝ) * ((M_dil : ℝ) + 1) ^ s * C₀ * M₂ := by
              gcongr; exact le_max_right _ _

private lemma exists_monoReal_deriv_bound (n s : ℕ) :
    ∃ B > (0 : ℝ), ∀ β ∈ polyIdxFinset n s, ∀ u : Fin n → ℝ, (∀ l, |u l| ≤ 11) →
      ∀ d ≤ s + 1, ∀ z : Fin n → ℝ, (∀ l, |z l| ≤ 3 / 4) →
        ‖iteratedFDeriv ℝ d (fun w : Fin n → ℝ ↦ ∏ l, (u l - 16 * w l) ^ β l) z‖ ≤ B := by
  classical
  let K_v : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (-27 : ℝ) 27
  have hB_each : ∀ β : Fin n → ℕ, ∃ B_β ≥ (0 : ℝ), ∀ d ≤ s + 1, ∀ v ∈ K_v,
      ‖iteratedFDeriv ℝ d (fun v : Fin n → ℝ ↦ ∏ l : Fin n, (v l) ^ β l) v‖ ≤ B_β := fun β ↦
    (contDiff_prod fun l _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).pow (β l)).contDiffOn
      |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
        (isCompact_univ_pi fun _ ↦ isCompact_Icc) (Set.subset_univ _)
  choose B_β hB_β0 hB_β using hB_each
  let B : ℝ := max 1 (16 ^ (s + 1) * ∑ β ∈ polyIdxFinset n s, B_β β)
  refine ⟨B, zero_lt_one.trans_le (le_max_left 1 _), fun β hβ u hu d hd z hz ↦ ?_⟩
  let base : (Fin n → ℝ) → ℝ := fun v ↦ ∏ l : Fin n, (v l) ^ β l
  have hbase_cd : ContDiff ℝ (s + 1 : ℕ) base :=
    contDiff_prod fun l _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l).pow (β l)
  have heq : (fun w : Fin n → ℝ ↦ ∏ l, (u l - 16 * w l) ^ β l) =
      fun w ↦ (fun v ↦ base (u + v)) ((-16 : ℝ) • w) := by
    ext w; exact Finset.prod_congr rfl fun l _ ↦ by
      simp [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg]
  have hsm := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ)
    (f := fun v ↦ base (u + v)) (-16 : ℝ)
    ((hbase_cd.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast hd))) z
  rw [heq, hsm, iteratedFDeriv_comp_add_left, norm_smul, Real.norm_eq_abs, abs_pow]
  have hv_mem : u + (-16 : ℝ) • z ∈ K_v := fun l _ ↦ by
    have hul := abs_le.mp (hu l); have hzl := abs_le.mp (hz l)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]; constructor <;> linarith
  have h16 : |(-16 : ℝ)| ^ d ≤ (16 : ℝ) ^ (s + 1) := by
    rw [abs_neg, abs_of_pos (by norm_num)]; exact pow_le_pow_right₀ (by norm_num) hd
  calc |(-16 : ℝ)| ^ d * ‖iteratedFDeriv ℝ d base (u + (-16 : ℝ) • z)‖
      ≤ 16 ^ (s + 1) * B_β β :=
        mul_le_mul h16 (hB_β β d hd _ hv_mem) (norm_nonneg _) (by positivity)
    _ ≤ 16 ^ (s + 1) * ∑ β' ∈ polyIdxFinset n s, B_β β' :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun β' _ ↦ hB_β0 β') hβ) (by positivity)
    _ ≤ B := le_max_right 1 _

private lemma exists_weightedPolyProj_test_bound {n s : ℕ} (hn : 1 ≤ n) :
    ∃ C_test₀ > (0 : ℝ), ∀ (Ω : Finset (Fin n → ℤ)) (w : ℕ × (Fin n → ℤ)),
      w ∈ whitneyCubes s Ω → rMin s ≤ w.1 → ∀ (y : Fin n → ℤ),
        (∀ l : Fin n, |(y l : ℝ) - whitneyCenter w l| ≤ 10.5 * ((2 ^ w.1 : ℕ) : ℝ)) →
      ∀ (P : (Fin n → ℤ) → ℂ) (c : (Fin n → ℕ) → ℂ),
        (∀ j, P j = ∑ β ∈ polyIdxFinset n s, c β * multiPow (j - dyadicCorner w.1 w.2) β) →
        ∀ {M₂ C_mk : ℝ}, 0 < M₂ → 0 < C_mk →
          (∀ β ∈ polyIdxFinset n s,
            ‖c β‖ * ((2 ^ w.1 : ℕ) : ℝ) ^ (∑ l : Fin n, β l) ≤ C_mk * M₂) →
          ∀ (ψ : (Fin n → ℝ) → ℝ), ContDiff ℝ (s + 1 : ℕ) ψ → ∀ {C_ψ : ℝ}, 1 ≤ C_ψ →
            (∀ d ≤ s + 1, ∀ z : Fin n → ℝ, ‖iteratedFDeriv ℝ d
              (fun u ↦ ψ ((fun l ↦ (y l : ℝ)) - (16 * ((2 ^ w.1 : ℕ) : ℝ)) • u)) z‖ ≤ C_ψ) →
            ∀ (b : (Fin n → ℤ) → ℂ),
              let η := fun j ↦ whitneyEta (whitneyCubes s Ω) w (fun l ↦ (j l : ℝ))
              ∃ φ : (Fin n → ℝ) → ℂ, IsDiscreteSmoothTest n s φ ∧
                ∑ j ∈ whitneyStar w, (η j : ℂ) * star (P j) * (ψ (fun l ↦ (j l : ℝ)) : ℂ) * b j =
                  ((M₂ * (C_test₀ * C_mk * C_ψ) * (16 * ((2 ^ w.1 : ℕ) : ℝ)) ^ n : ℝ) : ℂ) *
                    discreteScaleConv (16 * ((2 ^ w.1 : ℕ) : ℝ)) φ b y := by
  obtain ⟨C_η, hCη0, hCη⟩ := exists_whitneyEta_rescaled_deriv_bound n s hn (M_R := 16) (by norm_num)
  obtain ⟨B_mn, _, hBmn⟩ := exists_monoReal_deriv_bound n s
  let C_prod := 2 ^ (s + 1) * C_η; let C_P_fac := ((polyIdxFinset n s).card : ℝ) * B_mn
  let C_test₀ := max 1 (2 ^ (s + 1) * C_P_fac * C_prod)
  refine ⟨C_test₀, zero_lt_one.trans_le (le_max_left 1 _),
    fun Ω w hw hwr y hy P c hc_eq M₂ C_mk hM₂_pos hCmk0 hc_bd ψ hψ_cd C_ψ hCψ hψ_d b ↦ ?_⟩
  let L : ℕ := 2 ^ w.1; let a := dyadicCorner w.1 w.2; have hL_pos : 0 < L := pow_pos two_pos w.1
  have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hw_pos : 0 < w.1 := (rMin_pos s).trans hwr
  let R : ℝ := 16 * (L : ℝ); have hR_pos : 0 < R := by dsimp only [R]; linarith
  let yR : Fin n → ℝ := fun l ↦ (y l : ℝ); let u₀ : Fin n → ℝ :=
    fun l ↦ (yR l - (a l : ℝ)) / (L : ℝ)
  have hu₀_bd : ∀ l, |u₀ l| ≤ 11 := fun l ↦ by
    have hyl := abs_le.mp (hy l); rw [whitneyCenter_of_pos hw_pos] at hyl
    dsimp only [u₀, yR, a]; rw [abs_div, abs_of_pos hL_r, div_le_iff₀ hL_r, abs_le]
    constructor <;> linarith
  let P_real : (Fin n → ℝ) → ℂ := fun z ↦ ∑ β ∈ polyIdxFinset n s,
    (star (c β) * (L : ℂ) ^ (∑ l : Fin n, β l) / (M₂ : ℂ)) *
      ((∏ l : Fin n, (u₀ l - 16 * z l) ^ β l : ℝ) : ℂ)
  let aff : (Fin n → ℝ) → Fin n → ℝ := fun z ↦ yR - R • z
  have haff_cd : ContDiff ℝ (s + 1 : ℕ) aff := contDiff_const.sub (contDiff_id.const_smul R)
  let g_test : (Fin n → ℝ) → ℂ :=
    fun z ↦ ((whitneyEta (whitneyCubes s Ω) w (aff z) * ψ (aff z) : ℝ) : ℂ)
  let C_test := C_test₀ * C_mk * C_ψ
  have hCtest_pos : 0 < C_test :=
    mul_pos (mul_pos (zero_lt_one.trans_le (le_max_left 1 _)) hCmk0) (zero_lt_one.trans_le hCψ)
  let φ : (Fin n → ℝ) → ℂ := fun z ↦ (C_test⁻¹ : ℂ) * (P_real z * g_test z)
  have hg_zero : ∀ z : Fin n → ℝ, (∃ l, 3 / 4 ≤ |z l|) →
      whitneyEta (whitneyCubes s Ω) w (aff z) = 0 := fun z ⟨l, hl⟩ ↦
    whitneyEta_eq_zero_of_notMem_vbox (whitneyCubes s Ω) w fun hvb ↦ by
      have hvb' := mem_whitneyVBox.mp hvb l
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_pos.ne'] at hvb'
      have h1 := abs_lt.mp hvb'; have h2 := abs_le.mp (hy l)
      dsimp only [aff, yR, R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h16 : (16 : ℝ) * (L : ℝ) * |z l| < (47 / 4 : ℝ) * (L : ℝ) := by
        rcases le_or_gt 0 (z l) with hz | hz <;>
          [rw [abs_of_nonneg hz]; rw [abs_of_neg hz]] <;> linarith
      nlinarith
  have hφ_test : IsDiscreteSmoothTest n s φ := by
    let K : Set (Fin n → ℝ) := {z | ∀ l, |z l| ≤ 3 / 4}
    let U : Set (Fin n → ℝ) := {z | ∀ l, |z l| < 1}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ l : Fin n, {z : Fin n → ℝ | |z l| < 1} by ext z; simp [U]]
      exact isOpen_iInter_of_finite fun l ↦
        isOpen_lt (continuous_abs.comp (continuous_apply l)) continuous_const
    have hK_closed : IsClosed K := by
      rw [show K = ⋂ l : Fin n, {z : Fin n → ℝ | |z l| ≤ 3 / 4} by ext z; simp [K]]
      exact isClosed_iInter fun l ↦
        isClosed_le (continuous_abs.comp (continuous_apply l)) continuous_const
    have hKU : K ⊆ U := fun z hz l ↦ (hz l).trans_lt (by norm_num)
    have hgtK : tsupport g_test ⊆ K := hK_closed.closure_subset_iff.mpr fun z hz ↦ by
      by_contra hnot; simp only [K, Set.mem_ofPred_eq, not_forall] at hnot
      obtain ⟨l, hl⟩ := hnot
      exact hz (by dsimp only [g_test]; rw [hg_zero z ⟨l, (not_le.mp hl).le⟩, zero_mul,
        Complex.ofReal_zero])
    have hmono_cd : ∀ β : Fin n → ℕ,
        ContDiff ℝ (s + 1 : ℕ) (fun z : Fin n → ℝ ↦ ∏ l : Fin n, (u₀ l - 16 * z l) ^ β l) :=
      fun β ↦ contDiff_prod fun l _ ↦
        (contDiff_const.sub (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) l))).pow _
    have hP_cd : ContDiff ℝ (s + 1 : ℕ) P_real := ContDiff.sum fun β _ ↦
      contDiff_const.mul (Complex.ofRealLI.toContinuousLinearMap.contDiff.comp (hmono_cd β))
    have hg_cd_r : ContDiff ℝ (s + 1 : ℕ)
        (fun z ↦ whitneyEta (whitneyCubes s Ω) w (aff z) * ψ (aff z)) :=
      ((contDiff_whitneyEta (whitneyCubes s Ω) w (s + 1)).comp haff_cd).mul (hψ_cd.comp haff_cd)
    have hg_cd : ContDiff ℝ (s + 1 : ℕ) g_test :=
      Complex.ofRealLI.toContinuousLinearMap.contDiff.comp hg_cd_r
    have hP_bd : ∀ d ≤ s + 1, ∀ z ∈ K, ‖iteratedFDeriv ℝ d P_real z‖ ≤ C_P_fac * C_mk :=
      fun d hd z hzK ↦ by
      have hsum_d := congrFun (iteratedFDeriv_sum (u := polyIdxFinset n s) (i := d)
        (f := fun β z ↦ (star (c β) * (L : ℂ) ^ (∑ l : Fin n, β l) / (M₂ : ℂ)) *
          ((∏ l : Fin n, (u₀ l - 16 * z l) ^ β l : ℝ) : ℂ)) fun β _ ↦
        (contDiff_const.mul (Complex.ofRealLI.toContinuousLinearMap.contDiff.comp
          (hmono_cd β))).of_le (by exact_mod_cast hd)) z
      dsimp only [P_real]; rw [hsum_d, Finset.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ C_mk * B_mn)
        fun β hβ ↦ ?_).trans_eq (by simp [C_P_fac]; ring))
      let sc := star (c β) * (L : ℂ) ^ (∑ l : Fin n, β l) / (M₂ : ℂ)
      let mono_r : (Fin n → ℝ) → ℝ := fun z ↦ ∏ l : Fin n, (u₀ l - 16 * z l) ^ β l
      have hmono_c : ContDiff ℝ (s + 1 : ℕ) (fun z ↦ (mono_r z : ℂ)) :=
        Complex.ofRealLI.toContinuousLinearMap.contDiff.comp (hmono_cd β)
      rw [show (fun z ↦ sc * (mono_r z : ℂ)) = sc • fun z ↦ (mono_r z : ℂ) from rfl,
        iteratedFDeriv_const_smul_apply (hmono_c.contDiffAt.of_le (by exact_mod_cast hd)),
          norm_smul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) hCmk0.le
      · dsimp only [sc]; rw [norm_div, norm_mul, norm_star, norm_pow, Complex.norm_natCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM₂_pos, div_le_iff₀ hM₂_pos]
        exact hc_bd β hβ
      · rw [show (fun z ↦ (mono_r z : ℂ)) = (⇑Complex.ofRealLI) ∘ mono_r from rfl,
          LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
            (n := ((s + 1 : ℕ) : ℕ∞ω)) (hmono_cd β).contDiffAt (by exact_mod_cast hd)]
        exact hBmn β hβ u₀ hu₀_bd d hd z hzK
    have hg_bd' : ∀ d ≤ s + 1, ∀ z : Fin n → ℝ, ‖iteratedFDeriv ℝ d g_test z‖ ≤ C_prod * C_ψ :=
      fun d hd z ↦ by
      rw [show g_test = ⇑Complex.ofRealLI ∘ (fun z ↦ whitneyEta (whitneyCubes s Ω) w (aff z) *
          ψ (aff z)) from rfl, LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
          (n := ((s + 1 : ℕ) : ℕ∞ω)) hg_cd_r.contDiffAt (by exact_mod_cast hd)]
      exact (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset isOpen_univ (Set.subset_univ _)
        ((contDiff_whitneyEta (whitneyCubes s Ω) w (s + 1)).comp haff_cd).contDiffOn
        (hψ_cd.comp haff_cd) (Set.subset_univ _) (by exact_mod_cast hd) hCη0.le
        (fun i hi z' _ ↦ hCη Ω w hw yR R hR_pos (by dsimp only [R]; linarith) i (hi.trans hd) z')
        (fun i hi z' ↦ hψ_d i (hi.trans hd) z') z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) hCη0.le) (by linarith))
    refine ⟨(contDiff_const.mul (hP_cd.mul hg_cd)), fun x ⟨l, hl⟩ ↦ ?_, fun d hd z ↦ ?_⟩
    · dsimp only [φ, g_test]; rw [hg_zero x ⟨l, by linarith⟩, zero_mul, Complex.ofReal_zero,
        mul_zero, mul_zero]
    · dsimp only [φ]
      rw [show (fun z ↦ (C_test⁻¹ : ℂ) * (P_real z * g_test z)) =
          (C_test⁻¹ : ℂ) • (fun z ↦ P_real z * g_test z) from rfl,
        iteratedFDeriv_const_smul_apply ((hP_cd.mul hg_cd).contDiffAt.of_le (by exact_mod_cast hd)),
        norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCtest_pos,
        inv_mul_le_one₀ hCtest_pos]
      refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset hU_open hKU hP_cd.contDiffOn
        hg_cd hgtK (by exact_mod_cast hd) (by positivity)
        (fun i hi z' hz' ↦ hP_bd i (hi.trans hd) z' hz')
        (fun i hi z' ↦ hg_bd' i (hi.trans hd) z') z).trans ?_
      have h2d : (2 : ℝ) ^ d ≤ 2 ^ (s + 1) := pow_le_pow_right₀ one_le_two hd
      calc 2 ^ d * (C_P_fac * C_mk) * (C_prod * C_ψ)
          ≤ 2 ^ (s + 1) * (C_P_fac * C_mk) * (C_prod * C_ψ) := by gcongr
        _ ≤ C_test := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_max_right 1 (2 ^ (s + 1) * C_P_fac * C_prod)) hCmk0.le) (zero_le_one.trans hCψ)
            linarith
  refine ⟨φ, hφ_test, ?_⟩
  have hP_eval : ∀ j : Fin n → ℤ,
      P_real (fun l ↦ ((y l - j l : ℤ) : ℝ) / R) = (M₂⁻¹ : ℂ) * star (P j) := fun j ↦ by
    have hsub_eq : ∀ l : Fin n, u₀ l - 16 * (((y l - j l : ℤ) : ℝ) / R) =
        ((j l - a l : ℤ) : ℝ) / (L : ℝ) := fun l ↦ by
      dsimp only [u₀, yR, R]; field_simp [hL_r.ne']; push_cast; ring
    dsimp only [P_real]; simp_rw [hsub_eq, hc_eq j, star_sum, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hprod_eq : (∏ l : Fin n, (((j l - a l : ℤ) : ℝ) / (L : ℝ)) ^ β l : ℝ) =
        (∏ l : Fin n, ((j l - a l : ℤ) : ℝ) ^ β l) / (L : ℝ) ^ (∑ l : Fin n, β l) := by
      simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    have hmp : star (multiPow (j - a) β) = ((∏ l, ((j l - a l : ℤ) : ℝ) ^ β l : ℝ) : ℂ) := by
      simp [multiPow_def, star_prod, star_pow]
    rw [hprod_eq, hmp]; have hL_c : (L : ℂ) ^ (∑ l : Fin n, β l) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast hL_pos.ne')
    have hM_c : (M₂ : ℂ) ≠ 0 := by exact_mod_cast hM₂_pos.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]; field_simp [hL_c,
      hM_c]
  rw [discreteScaleConv_def]
  have haff_eval : ∀ j : Fin n → ℤ, aff (fun l ↦ ((y l - j l : ℤ) : ℝ) / R) = fun l ↦ (j l : ℝ) :=
    fun j ↦ by
      ext l; simp only [aff, yR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hR_pos.ne']; push_cast; ring
  have htsum_eq : ∑' j : Fin n → ℤ, φ (fun l ↦ ((y l - j l : ℤ) : ℝ) / R) * b j =
      ∑ j ∈ whitneyStar w, φ (fun l ↦ ((y l - j l : ℤ) : ℝ) / R) * b j :=
    tsum_eq_sum fun j hj ↦ by
      dsimp only [φ, g_test]; rw [haff_eval j, whitneyEta_eq_zero_of_notMem_star _ _ hj]; simp
  rw [htsum_eq, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [φ, g_test]; rw [haff_eval j, hP_eval j]
  have hRn_c : ((R ^ (-(n : ℝ)) : ℝ) : ℂ) * ((R : ℂ) ^ n) = 1 := by
    exact_mod_cast (by rw [← Real.rpow_natCast R n, ← Real.rpow_add hR_pos, neg_add_cancel,
      Real.rpow_zero] : (R ^ (-(n : ℝ)) : ℝ) * R ^ n = 1)
  have hM_c : (M₂ : ℂ) ≠ 0 := by exact_mod_cast hM₂_pos.ne'
  have hC_c : (C_test : ℂ) ≠ 0 := by exact_mod_cast hCtest_pos.ne'
  push_cast
  calc (whitneyEta (whitneyCubes s Ω) w (fun l ↦ (j l : ℝ)) : ℂ) * star (P j) *
          (ψ (fun l ↦ (j l : ℝ)) : ℂ) * b j
      = (M₂ : ℂ) * (C_test : ℂ) * (((R ^ (-(n : ℝ)) : ℝ) : ℂ) * (R : ℂ) ^ n) *
          ((C_test : ℂ)⁻¹ * (((M₂ : ℂ)⁻¹ * star (P j)) *
            ((whitneyEta (whitneyCubes s Ω) w (fun l ↦ (j l : ℝ)) : ℂ) *
              (ψ (fun l ↦ (j l : ℝ)) : ℂ))) * b j) := by
        rw [hRn_c, mul_one]; field_simp [hM_c, hC_c]
    _ = _ := by dsimp only [C_test, R, L]; push_cast; ring

/-- Uniform `ℓ^∞` bound on `whitneyStar w` for `weightedPolyProj` applied to `(b + g_rem) * ψ`
when `w ∈ whitneyCubes s Ω` has `rMin s ≤ w.1` and `y` is an anchor point. -/
theorem exists_weightedPolyProj_star_bound (n s : ℕ) (hn : 1 ≤ n) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ (Ω : Finset (Fin n → ℤ)) (w : ℕ × (Fin n → ℤ)),
        w ∈ whitneyCubes s Ω → rMin s ≤ w.1 → ∀ (y : Fin n → ℤ),
          (∀ l : Fin n, |(y l : ℝ) - whitneyCenter w l| ≤ 10.5 * ((2 ^ w.1 : ℕ) : ℝ)) →
        ∀ (b g_rem : (Fin n → ℤ) → ℂ) (ψ : (Fin n → ℝ) → ℝ),
          ContDiff ℝ (s + 1 : ℕ) ψ → (∀ x, |ψ x| ≤ 1) →
          ∀ {C_ψ M_b B_rem : ℝ}, 1 ≤ C_ψ → 0 ≤ M_b → 0 ≤ B_rem →
            discreteGrandMaximalENorm n s b y ≤ ENNReal.ofReal M_b →
            (∀ j ∈ whitneyStar w, ‖g_rem j‖ ≤ B_rem) →
            (∀ d ≤ s + 1, ∀ z : Fin n → ℝ, ‖iteratedFDeriv ℝ d
              (fun u ↦ ψ ((fun l ↦ (y l : ℝ)) - (16 * ((2 ^ w.1 : ℕ) : ℝ)) • u)) z‖ ≤ C_ψ) →
            ∀ j ∈ whitneyStar w,
              ‖weightedPolyProj w (fun i ↦ whitneyEta (whitneyCubes s Ω) w (fun l ↦ (i l : ℝ))) s
                (fun i ↦ (b i + g_rem i) * (ψ (fun l ↦ (i l : ℝ)) : ℂ)) j‖ ≤
                C₁ * C_ψ * M_b + C₂ * B_rem := by
  obtain ⟨C_mk, hCmk0, hCmk⟩ := exists_poly_taylorCoeff_markov_le n s
  obtain ⟨C_d1, hCd1, hCd1_bd⟩ := exists_poly_dilCube_norm_le n s 1
  obtain ⟨C_test₀, _, hTest⟩ := exists_weightedPolyProj_test_bound (n := n) (s := s) hn
  let c₀_inv : ℝ := (((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n : ℕ)
  let C₁₀ := c₀_inv * 16 ^ n * (C_test₀ * C_mk); let C₂₀ := c₀_inv * 3 ^ n * C_d1
  refine ⟨C_d1 * C₁₀, by positivity, C_d1 * C₂₀, by positivity,
    fun Ω w hw hwr y hy b g_rem ψ hψ_cd hψ_1 C_ψ M_b B_rem hCψ hMb hBrem hb_bd hg_bd hψ_d j hj ↦ ?_⟩
  let η : (Fin n → ℤ) → ℝ := fun i ↦ whitneyEta (whitneyCubes s Ω) w (fun l ↦ (i l : ℝ))
  let f : (Fin n → ℤ) → ℂ := fun i ↦ (b i + g_rem i) * (ψ (fun l ↦ (i l : ℝ)) : ℂ)
  let P := weightedPolyProj w η s f; let L := 2 ^ w.1; let a := dyadicCorner w.1 w.2
  have hL_pos : 0 < L := pow_pos two_pos w.1
  have hw_pos : 0 < w.1 := (rMin_pos s).trans hwr
  have hsL : s + 1 ≤ L := (le_two_pow_rMin s).trans (Nat.pow_le_pow_right two_pos hwr)
  have hP_mem := weightedPolyProj_mem_polySubmodule w η s f
  have hstar : whitneyStar w = dilCube 1 a L := whitneyStar_of_pos hw_pos
  let M₂ := √(((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2)
  have hP_j : ‖P j‖ ≤ C_d1 * M₂ := hCd1_bd a L hsL P hP_mem j (hstar ▸ hj)
  by_cases hM₂0 : M₂ = 0
  · refine hP_j.trans ?_; rw [hM₂0, mul_zero]; positivity
  have hM₂_pos : 0 < M₂ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hM₂0)
  have hη0 : ∀ i, 0 ≤ η i := fun i ↦ whitneyEta_nonneg _ _ _
  have hc₀_le : ∑ i ∈ whitneyCube w, ‖P i‖ ^ 2 ≤ c₀_inv * ∑ i ∈ whitneyStar w, η i * ‖P i‖ ^ 2 := by
    calc ∑ i ∈ whitneyCube w, ‖P i‖ ^ 2
        = c₀_inv * ∑ i ∈ whitneyCube w, c₀_inv⁻¹ * ‖P i‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ c₀_inv * ∑ i ∈ whitneyCube w, η i * ‖P i‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
            (whitneyEta_ge_of_mem_cube hn s Ω hw hi) (sq_nonneg _)) (by positivity)
      _ ≤ c₀_inv * ∑ i ∈ whitneyStar w, η i * ‖P i‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (whitneyCube_subset_whitneyStar w) fun i _ _ ↦
            mul_nonneg (hη0 i) (sq_nonneg _)) (by positivity)
  have hinner_eq : ∑ i ∈ whitneyStar w, (η i * ‖P i‖ ^ 2 : ℝ) =
      (∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * f i).re := by
    have hsum_c : ∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * P i =
        ∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * f i := by
      have h0 : ∑ i ∈ whitneyStar w, ((η i : ℂ) * star (P i) * f i -
          (η i : ℂ) * star (P i) * P i) = 0 := by
        rw [← sum_weightedPolyProj_ortho w hη0 s f (star_mem_polySubmodule hP_mem)]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact (sub_eq_zero.mp (by rw [Finset.sum_sub_distrib] at h0; exact h0)).symm
    rw [← congrArg Complex.re hsum_c, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  let S_b := ∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * (ψ (fun l ↦ (i l : ℝ)) : ℂ) * b i
  let S_g := ∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * (ψ (fun l ↦ (i l : ℝ)) : ℂ) * g_rem i
  have hsum_split : ∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * f i = S_b + S_g := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [f]; ring
  have hSg_bd : ‖S_g‖ ≤ (3 ^ n * C_d1 * B_rem) * (L ^ n : ℕ) * M₂ := by
    calc ‖S_g‖
        ≤ ∑ i ∈ whitneyStar w,
            ‖(η i : ℂ) * star (P i) * (ψ (fun l ↦ (i l : ℝ)) : ℂ) * g_rem i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ whitneyStar w, (C_d1 * M₂) * B_rem := Finset.sum_le_sum fun i hi ↦ by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hη0 i), Complex.norm_real, Real.norm_eq_abs, norm_star]
          have h1 := whitneyEta_le_one _ hw (fun l ↦ (i l : ℝ))
          have h2 := hψ_1 (fun l ↦ (i l : ℝ)); have h3 := hg_bd i hi
          have hP_bd : ‖P i‖ ≤ C_d1 * M₂ := hCd1_bd a L hsL P hP_mem i (hstar ▸ hi)
          calc η i * ‖P i‖ * |ψ fun l ↦ (i l : ℝ)| * ‖g_rem i‖
              ≤ 1 * (C_d1 * M₂) * 1 * B_rem := by gcongr
            _ = (C_d1 * M₂) * B_rem := by ring
      _ = (3 ^ n * C_d1 * B_rem) * (L ^ n : ℕ) * M₂ := by
          rw [Finset.sum_const, nsmul_eq_mul, hstar, card_dilCube]; push_cast; ring
  obtain ⟨c, hc_eq, hc_bd⟩ := hCmk a L hsL P hP_mem
  obtain ⟨φ, hφ_test, hconv_eq⟩ :=
    hTest Ω w hw hwr y hy P c hc_eq hM₂_pos hCmk0 hc_bd ψ hψ_cd hCψ hψ_d b
  let R : ℝ := 16 * (L : ℝ); have hL1_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have hconv_bd : ‖discreteScaleConv R φ b y‖ ≤ M_b := by
    have he_le : ‖discreteScaleConv R φ b y‖ₑ ≤ ENNReal.ofReal M_b :=
      (le_iSup₂_of_le φ hφ_test (le_iSup
        (fun R' : {R' : ℝ // 1 ≤ R'} ↦ ‖discreteScaleConv R'.1 φ b y‖ₑ)
        ⟨R, by dsimp only [R]; linarith⟩)).trans hb_bd
    rw [← ofReal_norm] at he_le; exact (ENNReal.ofReal_le_ofReal_iff hMb).mp he_le
  have hSb_bd : ‖S_b‖ ≤ (16 ^ n * (C_test₀ * C_mk) * C_ψ * M_b) * (L ^ n : ℕ) * M₂ := by
    change ‖∑ i ∈ whitneyStar w, (η i : ℂ) * star (P i) * (ψ (fun l ↦ (i l : ℝ)) : ℂ) * b i‖ ≤ _
    rw [hconv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < M₂ * (C_test₀ * C_mk * C_ψ) * (16 * (L : ℝ)) ^ n)]
    calc M₂ * (C_test₀ * C_mk * C_ψ) * (16 * (L : ℝ)) ^ n * ‖discreteScaleConv R φ b y‖
        ≤ M₂ * (C_test₀ * C_mk * C_ψ) * (16 * (L : ℝ)) ^ n * M_b := by gcongr
      _ = (16 ^ n * (C_test₀ * C_mk) * C_ψ * M_b) * ((L ^ n : ℕ) : ℝ) * M₂ := by
          rw [mul_pow]; push_cast; ring
  have hM₂_sq : (L ^ n : ℕ) * M₂ ^ 2 ≤ c₀_inv *
      ((16 ^ n * (C_test₀ * C_mk) * C_ψ * M_b + 3 ^ n * C_d1 * B_rem) * (L ^ n : ℕ) * M₂) := by
    calc ((L ^ n : ℕ) : ℝ) * M₂ ^ 2
        = ((L ^ n : ℕ) : ℝ) * (((L ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube a L, ‖P i‖ ^ 2) := by
          dsimp only [M₂]; rw [Real.sq_sqrt (by positivity)]
      _ = ∑ i ∈ whitneyCube w, ‖P i‖ ^ 2 := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, whitneyCube_def,
            discreteDyadicCube_def]; rfl
      _ ≤ c₀_inv * ∑ i ∈ whitneyStar w, η i * ‖P i‖ ^ 2 := hc₀_le
      _ ≤ c₀_inv * ‖S_b + S_g‖ := by
          rw [hinner_eq, hsum_split]; exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
            (by positivity)
      _ ≤ c₀_inv * (‖S_b‖ + ‖S_g‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ _ := by gcongr; linarith
  have hpos_fac : 0 < ((L ^ n : ℕ) : ℝ) * M₂ := mul_pos (by positivity) hM₂_pos
  have hfinal : M₂ ≤ C₁₀ * C_ψ * M_b + C₂₀ * B_rem :=
    (by nlinarith : M₂ ≤ c₀_inv * (16 ^ n * (C_test₀ * C_mk) * C_ψ * M_b +
      3 ^ n * C_d1 * B_rem)).trans_eq (by dsimp only [C₁₀, C₂₀]; ring)
  exact hP_j.trans ((mul_le_mul_of_nonneg_left hfinal hCd1.le).trans_eq (by ring))

end WeightedProjection

/-! ### 2. Converse Embedding `H^p_{max, s}(ℤ^n) ↪ H^{p, ∞, s}_{at}(ℤ^n)` -/

section ConverseEmbedding

private noncomputable def gmEta {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (w : ℕ × (Fin n → ℤ)) (j : Fin n → ℤ) : ℝ :=
  whitneyEta (whitneyCubes s Ω) w (fun l ↦ (j l : ℝ))

private lemma gmEta_nonneg {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ)) (w : ℕ × (Fin n → ℤ))
    (j : Fin n → ℤ) : 0 ≤ gmEta s Ω w j := whitneyEta_nonneg _ _ _

private lemma gmEta_le_one {n : ℕ} (s : ℕ) {Ω : Finset (Fin n → ℤ)} {w : ℕ × (Fin n → ℤ)}
    (hw : w ∈ whitneyCubes s Ω) (j : Fin n → ℤ) : gmEta s Ω w j ≤ 1 := whitneyEta_le_one _ hw _

private lemma gmEta_eq_zero_of_notMem_star {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (w : ℕ × (Fin n → ℤ)) {j : Fin n → ℤ} (hj : j ∉ whitneyStar w) :
    gmEta s Ω w j = 0 := whitneyEta_eq_zero_of_notMem_star _ _ hj

private lemma gmEta_eq_zero_of_notMem_vbox {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (w : ℕ × (Fin n → ℤ)) {j : Fin n → ℤ} (hj : (fun l ↦ (j l : ℝ)) ∉ whitneyVBox w) :
    gmEta s Ω w j = 0 := whitneyEta_eq_zero_of_notMem_vbox _ _ hj

private lemma gmEta_eq_zero_of_notMem {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {Ω : Finset (Fin n → ℤ)}
    {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s Ω) {j : Fin n → ℤ} (hj : j ∉ Ω) :
    gmEta s Ω w j = 0 :=
  gmEta_eq_zero_of_notMem_star s Ω w fun h ↦ hj ((whitneyCubes_partition hn s Ω).1 w hw h)

private lemma norm_le_toReal_mul_of_enorm_le {C : ℝ≥0∞} (hC : C ≠ ⊤) {M : ℝ} (hM : 0 ≤ M)
    {x : ℂ} (hx : ‖x‖ₑ ≤ C * ENNReal.ofReal M) : ‖x‖ ≤ C.toReal * M := by
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hx
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rwa [ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg hM)] at hreal

private lemma norm_sum_whitneyEta_mul_le {n s : ℕ} (hn : 1 ≤ n) {Ω : Finset (Fin n → ℤ)}
    {j : Fin n → ℤ} (hj : j ∈ Ω) (f : ℕ × (Fin n → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ w ∈ whitneyCubes s Ω, j ∈ whitneyStar w → ‖f w‖ ≤ B) :
    ‖∑ w ∈ whitneyCubes s Ω, f w * (gmEta s Ω w j : ℂ)‖ ≤
      (((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n : ℕ) * B := by
  obtain ⟨w₀, hw₀, hjw₀⟩ := (whitneyCubes_partition hn s Ω).2.1 j hj
  classical
  let F := (whitneyCubes s Ω).filter fun w ↦ (whitneyVBox w₀ ∩ whitneyVBox w).Nonempty
  have hsum_eq : ∑ w ∈ whitneyCubes s Ω, f w * (gmEta s Ω w j : ℂ) =
      ∑ w ∈ F, f w * (gmEta s Ω w j : ℂ) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hwF ↦ ?_
    have hnot_box : (fun l ↦ (j l : ℝ)) ∉ whitneyVBox w := fun hvb ↦
      hwF (Finset.mem_filter.mpr ⟨hw, ⟨_, whitneyCube_mem_whitneyVBox hjw₀, hvb⟩⟩)
    rw [gmEta_eq_zero_of_notMem_vbox _ _ _ hnot_box, Complex.ofReal_zero, mul_zero]
  rw [hsum_eq]
  calc ‖∑ w ∈ F, f w * (gmEta s Ω w j : ℂ)‖
      ≤ ∑ w ∈ F, ‖f w * (gmEta s Ω w j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _w ∈ F, B := Finset.sum_le_sum fun w hw ↦ by
        have hw_mem := (Finset.mem_filter.mp hw).1
        by_cases hstar : j ∈ whitneyStar w
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (gmEta_nonneg _ _ _ _)]
          exact (mul_le_mul (hf w hw_mem hstar) (gmEta_le_one s hw_mem j)
            (gmEta_nonneg _ _ _ _) hB).trans_eq (mul_one _)
        · rw [gmEta_eq_zero_of_notMem_star s _ _ hstar, Complex.ofReal_zero, mul_zero,
            norm_zero]; exact hB
    _ = (F.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast whitneyVBox_neighbor_card_le hn hw₀) hB

private noncomputable def gmProj {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (w : ℕ × (Fin n → ℤ)) (b : (Fin n → ℤ) → ℂ) : (Fin n → ℤ) → ℂ :=
  weightedPolyProj w (gmEta s Ω w) s b

private noncomputable def gmApprox {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
    (j : Fin n → ℤ) : ℂ :=
  if j ∈ gmOmegaFin hp₀ hb k then
    ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
      gmProj s (gmOmegaFin hp₀ hb k) w b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ)
  else b j

private lemma gmApprox_eq_sub {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ) (j : Fin n → ℤ) :
    gmApprox hp₀ hb k j = b j - ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
      (b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) := by
  dsimp only [gmApprox]; split_ifs with hj
  · have hsum1 : ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
        (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) = 1 := by
      exact_mod_cast sum_whitneyEta_eq_one hn s (gmOmegaFin hp₀ hb k) hj
    have hsplit : ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
        (b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) *
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) =
        b j * (∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ)) -
        ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
          gmProj s (gmOmegaFin hp₀ hb k) w b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit, hsum1, mul_one]; ring
  · have h0 : ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
        (b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) *
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by rw [gmEta_eq_zero_of_notMem hn s hw hj]; simp
    rw [h0, sub_zero]

private noncomputable def gmCrossProj {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
    (m w : ℕ × (Fin n → ℤ)) : (Fin n → ℤ) → ℂ :=
  weightedPolyProj m (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m) s
    (fun i ↦ (b i - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b i) *
      (gmEta s (gmOmegaFin hp₀ hb k) w i : ℂ))

private noncomputable def gmAtomPart {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
    (w : ℕ × (Fin n → ℤ)) (j : Fin n → ℤ) : ℂ :=
  (b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) -
    ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
      ((b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
        (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) - gmCrossProj hp₀ hb k m w j) *
        (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ)

private lemma exists_gmProj_star_bound (n s : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) :
    ∃ C_P > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ)
      (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
      (w : ℕ × (Fin n → ℤ)), w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k) →
        ∀ j ∈ whitneyStar w, ‖gmProj s (gmOmegaFin hp₀ hb k) w b j‖ ≤ C_P * (2 : ℝ) ^ k := by
  obtain ⟨C_dist, hCdist_top, hCdist_pos, hCdist⟩ :=
    norm_apply_le_mul_discreteGrandMaximal_of_dist n s (10 * ((s : ℝ) + 1))
  obtain ⟨C₁, _, C₂, _, hStar⟩ := exists_weightedPolyProj_star_bound n s hn
  let C_P := max C_dist.toReal C₁
  have hCdist_r : 0 < C_dist.toReal := ENNReal.toReal_pos hCdist_pos.ne' hCdist_top
  refine ⟨C_P, lt_of_lt_of_le hCdist_r (le_max_left _ _), fun b hb k w hw j hj ↦ ?_⟩
  obtain ⟨y, hy_not, hy0, hyr⟩ := whitney_anchor hn hw
  have hy_le : discreteGrandMaximalENorm n s b y ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
    by_contra hlt; push Not at hlt; exact hy_not ((mem_gmOmegaFin hp₀ hb).mpr hlt)
  rcases whitneyCubes_scale_zero_or_ge hw with h0 | hr
  · have hreal := norm_le_toReal_mul_of_enorm_le hCdist_top (by positivity)
      ((hCdist b w.2 y (hy0 h0)).trans (mul_le_mul_of_nonneg_left hy_le bot_le))
    rw [gmProj, weightedPolyProj_zero_apply h0]
    exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hconst_d : ∀ d ≤ s + 1, ∀ z : Fin n → ℝ,
        ‖iteratedFDeriv ℝ d (fun _ : Fin n → ℝ ↦ (1 : ℝ)) z‖ ≤ 1 := fun d _ z ↦ by
      cases d with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ d' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero d')]
    have hbd := hStar (gmOmegaFin hp₀ hb k) w hw hr y (hyr hr) b 0 (fun _ ↦ 1)
      contDiff_const (fun _ ↦ by norm_num) (C_ψ := 1) (M_b := (2 : ℝ) ^ k) (B_rem := 0)
      le_rfl (by positivity) le_rfl hy_le (fun _ _ ↦ by simp) hconst_d j hj
    have hbd' : ‖gmProj s (gmOmegaFin hp₀ hb k) w b j‖ ≤ C₁ * (2 : ℝ) ^ k := by
      dsimp only [gmProj]
      rw [show gmEta s (gmOmegaFin hp₀ hb k) w = fun i ↦
        whitneyEta (whitneyCubes s (gmOmegaFin hp₀ hb k)) w (fun l ↦ (i l : ℝ)) from rfl]
      simpa using hbd
    exact hbd'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma exists_gmApprox_norm_le (n s : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) :
    ∃ C_g > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ)
      (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
      (j : Fin n → ℤ), ‖gmApprox hp₀ hb k j‖ ≤ C_g * (2 : ℝ) ^ k := by
  obtain ⟨C_pt, hCpt_top, hCpt_pos, hCpt⟩ := norm_apply_le_mul_discreteGrandMaximal n s
  obtain ⟨C_P, _, hP_bd⟩ := exists_gmProj_star_bound n s hn hp₀
  let M_nb : ℕ := ((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n
  let C_g : ℝ := max C_pt.toReal ((M_nb : ℝ) * C_P)
  have hCpt_r : 0 < C_pt.toReal := ENNReal.toReal_pos hCpt_pos.ne' hCpt_top
  refine ⟨C_g, lt_of_lt_of_le hCpt_r (le_max_left _ _), fun b hb k j ↦ ?_⟩
  dsimp only [gmApprox]; split_ifs with hj
  · exact (norm_sum_whitneyEta_mul_le hn hj (fun w ↦ gmProj s (gmOmegaFin hp₀ hb k) w b j)
      (by positivity) (fun w hw hstar ↦ hP_bd b hb k w hw j hstar)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hj_le : discreteGrandMaximalENorm n s b j ≤ ENNReal.ofReal ((2 : ℝ) ^ k) := by
      by_contra hlt; push Not at hlt; exact hj ((mem_gmOmegaFin hp₀ hb).mpr hlt)
    have hreal := norm_le_toReal_mul_of_enorm_le hCpt_top (by positivity)
      ((hCpt b j).trans (mul_le_mul_of_nonneg_left hj_le bot_le))
    exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma gmCrossProj_sum_eq_zero {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {b : (Fin n → ℤ) → ℂ} (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤)
    (k : ℤ) {m : ℕ × (Fin n → ℤ)} (hm : m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)))
    (j : Fin n → ℤ) :
    ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k), gmCrossProj hp₀ hb k m w j = 0 := by
  rcases whitneyCubes_scale_zero_or_ge hm with hm0 | hmr
  · refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [gmCrossProj, weightedPolyProj_zero_apply hm0, gmProj, weightedPolyProj_zero_apply hm0,
      sub_self, zero_mul]
  · refine sum_weightedPolyProj_finset_zero hmr
      (fun i ↦ gmEta_nonneg s (gmOmegaFin hp₀ hb (k + 1)) m i)
      (fun i hi ↦ lt_of_lt_of_le (inv_pos.mpr (by positivity :
        (0 : ℝ) < (((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n : ℕ)))
        (whitneyEta_ge_of_mem_cube hn s _ hm hi))
      (whitneyCubes s (gmOmegaFin hp₀ hb k))
      (fun w i ↦ (b i - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b i) *
        (gmEta s (gmOmegaFin hp₀ hb k) w i : ℂ))
      (g := fun i ↦ b i - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b i)
      (fun i hi ↦ ?_) (fun Q hQ ↦ ?_) j
    · have hi_om : i ∈ gmOmegaFin hp₀ hb k :=
        gmOmegaFin_mono hp₀ hb (by omega : k ≤ k + 1)
          ((whitneyCubes_partition hn s _).1 m hm hi)
      have hsum1 : ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
          (gmEta s (gmOmegaFin hp₀ hb k) w i : ℂ) = 1 := by
        exact_mod_cast sum_whitneyEta_eq_one hn s (gmOmegaFin hp₀ hb k) hi_om
      rw [← Finset.mul_sum, hsum1, mul_one]
    · exact sum_weightedPolyProj_ortho m (fun i ↦ gmEta_nonneg _ _ _ i) s b hQ

private lemma sum_gmAtomPart_eq_sub {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {b : (Fin n → ℤ) → ℂ} (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤)
    (k : ℤ) (j : Fin n → ℤ) :
    ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k), gmAtomPart hp₀ hb k w j =
      gmApprox hp₀ hb (k + 1) j - gmApprox hp₀ hb k j := by
  rw [gmApprox_eq_sub hn hp₀ hb (k + 1) j, gmApprox_eq_sub hn hp₀ hb k j]
  have hzero : ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
      ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
        gmCrossProj hp₀ hb k m w j * (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [← Finset.sum_mul, gmCrossProj_sum_eq_zero hn hp₀ hb k hm j, zero_mul]
  have hmid : ∀ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
      (b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
        (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) =
      ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
        (b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) *
          (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) := fun m hm ↦ by
    by_cases hstar : j ∈ whitneyStar m
    · have hj_om : j ∈ gmOmegaFin hp₀ hb k :=
        gmOmegaFin_mono hp₀ hb (by omega : k ≤ k + 1)
          ((whitneyCubes_partition hn s _).1 m hm hstar)
      have hsum1 : ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) = 1 := by
        exact_mod_cast sum_whitneyEta_eq_one hn s (gmOmegaFin hp₀ hb k) hj_om
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
    · rw [gmEta_eq_zero_of_notMem_star s _ m hstar, Complex.ofReal_zero, mul_zero]
      exact (Finset.sum_eq_zero fun _ _ ↦ mul_zero _).symm
  rw [Finset.sum_congr rfl hmid]
  calc ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k), gmAtomPart hp₀ hb k w j
      = ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
          ((b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) *
            (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ)) -
        ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
          ∑ w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k),
            ((b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
              (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) - gmCrossProj hp₀ hb k m w j) *
              (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) := by
        simp_rw [gmAtomPart, Finset.sum_sub_distrib,
          Finset.sum_comm (s := whitneyCubes s (gmOmegaFin hp₀ hb k))]
    _ = _ := by simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [hzero, sub_zero]; ring

private lemma gmCrossProj_eq_zero_of_disjoint {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {b : (Fin n → ℤ) → ℂ} (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤)
    (k : ℤ) {m w : ℕ × (Fin n → ℤ)} (hm : m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)))
    (hdisj : whitneyVBox w ∩ whitneyVBox m = ∅) (j : Fin n → ℤ) :
    gmCrossProj hp₀ hb k m w j = 0 := by
  rcases whitneyCubes_scale_zero_or_ge hm with hm0 | hmr
  · rw [gmCrossProj, weightedPolyProj_zero_apply hm0, gmProj, weightedPolyProj_zero_apply hm0,
      sub_self, zero_mul]
  · refine weightedPolyProj_eq_zero_of_support_disjoint hmr (fun i ↦ gmEta_nonneg _ _ _ i)
      (fun i hi ↦ lt_of_lt_of_le (inv_pos.mpr (by positivity :
        (0 : ℝ) < (((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n : ℕ)))
        (whitneyEta_ge_of_mem_cube hn s _ hm hi)) (fun i _ ↦ ?_) j
    by_cases hvm : (fun l ↦ (i l : ℝ)) ∈ whitneyVBox m
    · right
      have hvw : (fun l ↦ (i l : ℝ)) ∉ whitneyVBox w := fun hw ↦ by
        have hmem : (fun l ↦ (i l : ℝ)) ∈ whitneyVBox w ∩ whitneyVBox m := ⟨hw, hvm⟩
        rw [hdisj] at hmem; exact hmem
      rw [gmEta_eq_zero_of_notMem_vbox _ _ _ hvw, Complex.ofReal_zero, mul_zero]
    · left; exact gmEta_eq_zero_of_notMem_vbox _ _ _ hvm

private lemma exists_gmCrossProj_star_bound (n s : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) :
    ∃ C_cr > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ)
      (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
      (w : ℕ × (Fin n → ℤ)), w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k) →
      ∀ (m : ℕ × (Fin n → ℤ)), m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)) →
      (whitneyVBox w ∩ whitneyVBox m).Nonempty →
      ∀ j ∈ whitneyStar m, ‖gmCrossProj hp₀ hb k m w j‖ ≤ C_cr * (2 : ℝ) ^ (k + 1) := by
  let M_R : ℝ := 32 * ((s : ℝ) + 1)
  obtain ⟨C_η, _, hCη⟩ := exists_whitneyEta_rescaled_deriv_bound n s hn (M_R := M_R)
    (by dsimp only [M_R]; linarith)
  obtain ⟨C₁, _, C₂, _, hStar⟩ := exists_weightedPolyProj_star_bound n s hn
  obtain ⟨C_P, _, hP_bd⟩ := exists_gmProj_star_bound n s hn hp₀
  let C_ψ := max 1 C_η
  refine ⟨C₁ * C_ψ + C₂ * C_P, by positivity, fun b hb k w hw m hm hinter j hj ↦ ?_⟩
  rcases whitneyCubes_scale_zero_or_ge hm with hm0 | hmr
  · rw [gmCrossProj, weightedPolyProj_zero_apply hm0, gmProj, weightedPolyProj_zero_apply hm0,
      sub_self, zero_mul, norm_zero]; positivity
  · obtain ⟨y, hy_not, _, hyr⟩ := whitney_anchor hn hm
    have hy_le : discreteGrandMaximalENorm n s b y ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
      by_contra hlt; push Not at hlt; exact hy_not ((mem_gmOmegaFin hp₀ hb).mpr hlt)
    have hscale : ((2 ^ m.1 : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) * ((2 ^ w.1 : ℕ) : ℝ) := by
      exact_mod_cast whitneyVBox_scale_le hn
        (gmOmegaFin_mono hp₀ hb (by omega : k ≤ k + 1)) hw hm hinter
    have hR_le : 16 * ((2 ^ m.1 : ℕ) : ℝ) ≤ M_R * ((2 ^ w.1 : ℕ) : ℝ) := by
      dsimp only [M_R]; linarith
    have hR_pos : (0 : ℝ) < 16 * ((2 ^ m.1 : ℕ) : ℝ) := by positivity
    have hbd := hStar (gmOmegaFin hp₀ hb (k + 1)) m hm hmr y (hyr hmr) b
      (-gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b)
      (whitneyEta (whitneyCubes s (gmOmegaFin hp₀ hb k)) w) (contDiff_whitneyEta _ _ _)
      (fun x ↦ abs_le.mpr ⟨by
          linarith [whitneyEta_nonneg (whitneyCubes s (gmOmegaFin hp₀ hb k)) w x],
        whitneyEta_le_one _ hw x⟩)
      (C_ψ := C_ψ) (M_b := (2 : ℝ) ^ (k + 1)) (B_rem := C_P * (2 : ℝ) ^ (k + 1))
      (le_max_left 1 C_η) (by positivity) (by positivity) hy_le
      (fun i hi ↦ by rw [Pi.neg_apply, norm_neg]; exact hP_bd b hb (k + 1) m hm i hi)
      (fun d hd z ↦ (hCη (gmOmegaFin hp₀ hb k) w hw (fun l ↦ (y l : ℝ))
        (16 * ((2 ^ m.1 : ℕ) : ℝ)) hR_pos hR_le d hd z).trans (le_max_right 1 C_η)) j hj
    dsimp only [gmCrossProj, gmEta]; simp_rw [sub_eq_add_neg]; exact hbd.trans_eq (by ring)

private def gmDilFactor (s : ℕ) : ℕ := 6 * (s + 1) + 3

private def gmAtomCube {n : ℕ} (s : ℕ) (w : ℕ × (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  dilCube (gmDilFactor s) (dyadicCorner w.1 w.2) (2 ^ w.1)

private lemma abs_sub_whitneyCenter_le_of_mem_star {n : ℕ} {m : ℕ × (Fin n → ℤ)}
    {j : Fin n → ℤ} (hj : j ∈ whitneyStar m) (l : Fin n) :
    |(j l : ℝ) - whitneyCenter m l| ≤ (3 / 2 : ℝ) * ((2 ^ m.1 : ℕ) : ℝ) := by
  by_cases hm0 : m.1 = 0
  · rw [whitneyStar_zero hm0, Finset.mem_singleton] at hj
    rw [hj, whitneyCenter_zero hm0, sub_self, abs_zero]; positivity
  · have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm0
    rw [whitneyStar_of_pos hm_pos, mem_dilCube_real] at hj
    have hjl := hj l; rw [whitneyCenter_of_pos hm_pos]; simp only [Nat.cast_one] at hjl
    rw [abs_le]; constructor <;> linarith

private lemma whitneyStar_subset_gmAtomCube {n : ℕ} (s : ℕ) (w : ℕ × (Fin n → ℤ)) :
    whitneyStar w ⊆ gmAtomCube s w := by
  by_cases h0 : w.1 = 0
  · intro j hj; rw [whitneyStar_zero h0, Finset.mem_singleton] at hj; subst hj
    refine mem_dilCube_real.mpr fun l ↦ ?_
    rw [h0, dyadicCorner_zero, pow_zero, Nat.cast_one, mul_one]
    have hM : (0 : ℝ) ≤ (gmDilFactor s : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  · rw [whitneyStar_of_pos (Nat.pos_of_ne_zero h0)]
    exact dilCube_mono (by dsimp only [gmDilFactor]; omega) _ _

private lemma whitneyStar_subset_gmAtomCube_of_inter {n s : ℕ} (hn : 1 ≤ n)
    {Ω₁ Ω₂ : Finset (Fin n → ℤ)} (hΩ : Ω₂ ⊆ Ω₁) {w m : ℕ × (Fin n → ℤ)}
    (hw : w ∈ whitneyCubes s Ω₁) (hm : m ∈ whitneyCubes s Ω₂)
    (hinter : (whitneyVBox w ∩ whitneyVBox m).Nonempty) :
    whitneyStar m ⊆ gmAtomCube s w := fun j hj ↦ by
  obtain ⟨x, hxw, hxm⟩ := hinter
  have hscale : ((2 ^ m.1 : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) * ((2 ^ w.1 : ℕ) : ℝ) := by
    exact_mod_cast whitneyVBox_scale_le hn hΩ hw hm ⟨x, hxw, hxm⟩
  refine mem_dilCube_real.mpr fun l ↦ ?_
  have hjm := abs_le.mp (abs_sub_whitneyCenter_le_of_mem_star hj l)
  have hxw_l := abs_lt.mp (whitneyVBox_abs_lt hxw l)
  have hxm_l := abs_lt.mp (whitneyVBox_abs_lt hxm l)
  have hcw : |(whitneyCenter w l) - (dyadicCorner w.1 w.2 l : ℝ)| ≤
      (1 / 2 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ) := by
    by_cases hw0 : w.1 = 0
    · rw [whitneyCenter_zero hw0, hw0, dyadicCorner_zero, sub_self, abs_zero]; positivity
    · rw [whitneyCenter_of_pos (Nat.pos_of_ne_zero hw0), add_sub_cancel_left,
        abs_of_nonneg (by positivity), one_div, div_eq_inv_mul]
  have hcw' := abs_le.mp hcw
  have hL_pos : (0 : ℝ) < ((2 ^ w.1 : ℕ) : ℝ) := by positivity
  have hM_ge : (6 * ((s : ℝ) + 1) + 5 / 2 : ℝ) < (gmDilFactor s : ℝ) := by
    dsimp only [gmDilFactor]; push_cast; linarith
  have htri : |(j l : ℝ) - (dyadicCorner w.1 w.2 l : ℝ)| <
      (gmDilFactor s : ℝ) * ((2 ^ w.1 : ℕ) : ℝ) := by
    have h1 : |(j l : ℝ) - (dyadicCorner w.1 w.2 l : ℝ)| ≤
        ((11 / 4 : ℝ) * ((2 ^ m.1 : ℕ) : ℝ) + (7 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ)) := by
      rw [abs_le]; constructor <;> linarith
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
    exact (h1.trans (by nlinarith)).trans_lt (mul_lt_mul_of_pos_right hM_ge hL_pos)
  rcases abs_lt.mp htri with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩

private lemma gmAtomPart_eq_zero_of_notMem_cube {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {b : (Fin n → ℤ) → ℂ} (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤)
    {k : ℤ} {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k))
    {j : Fin n → ℤ} (hj : j ∉ gmAtomCube s w) : gmAtomPart hp₀ hb k w j = 0 := by
  have hj_w : j ∉ whitneyStar w := fun h ↦ hj (whitneyStar_subset_gmAtomCube s w h)
  dsimp only [gmAtomPart]
  rw [gmEta_eq_zero_of_notMem_star s _ w hj_w, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [mul_zero, zero_sub]
  by_cases hst_m : j ∈ whitneyStar m
  · have hdisj : whitneyVBox w ∩ whitneyVBox m = ∅ := by
      by_contra hne; rw [← Set.not_nonempty_iff_eq_empty, not_not] at hne
      exact hj (whitneyStar_subset_gmAtomCube_of_inter hn
        (gmOmegaFin_mono hp₀ hb (by omega : k ≤ k + 1)) hw hm hne hst_m)
    rw [gmCrossProj_eq_zero_of_disjoint hn hp₀ hb k hm hdisj j, neg_zero, zero_mul]
  · rw [gmEta_eq_zero_of_notMem_star s _ m hst_m, Complex.ofReal_zero, mul_zero]

private lemma gmAtomPart_moment_eq_zero {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {b : (Fin n → ℤ) → ℂ} (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤)
    {k : ℤ} {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k))
    {β : Fin n → ℕ} (hβ : (∑ l : Fin n, β l) ≤ s) :
    ∑ j ∈ gmAtomCube s w, multiPow j β * gmAtomPart hp₀ hb k w j = 0 := by
  let Q : (Fin n → ℤ) → ℂ := fun j ↦ multiPow j β
  have hQ_mem : Q ∈ polySubmodule n s := multiPow_mem_polySubmodule hβ
  have hsub_star : ∀ j ∈ gmAtomCube s w,
      Q j * gmAtomPart hp₀ hb k w j =
        Q j * (b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) *
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) -
        ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
          Q j * ((b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
            (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) - gmCrossProj hp₀ hb k m w j) *
            (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) := fun j _ ↦ by
    dsimp only [gmAtomPart]; rw [mul_sub, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [Finset.sum_congr rfl hsub_star, Finset.sum_sub_distrib, Finset.sum_comm]
  have h1 : ∑ j ∈ gmAtomCube s w, Q j * (b j - gmProj s (gmOmegaFin hp₀ hb k) w b j) *
      (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) = 0 := by
    rw [← Finset.sum_subset (whitneyStar_subset_gmAtomCube s w) fun j _ hj ↦ by
      rw [gmEta_eq_zero_of_notMem_star s _ w hj, Complex.ofReal_zero, mul_zero]]
    exact sum_weightedPolyProj_ortho w (fun j ↦ gmEta_nonneg _ _ _ j) s b hQ_mem
  have h2 : ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)), ∑ j ∈ gmAtomCube s w,
      Q j * ((b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
        (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) - gmCrossProj hp₀ hb k m w j) *
        (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    by_cases hdisj : whitneyVBox w ∩ whitneyVBox m = ∅
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [gmCrossProj_eq_zero_of_disjoint hn hp₀ hb k hm hdisj j, sub_zero]
      by_cases hvw : (fun l ↦ (j l : ℝ)) ∈ whitneyVBox w
      · have hvm : (fun l ↦ (j l : ℝ)) ∉ whitneyVBox m := fun h ↦ by
          have hmem : (fun l ↦ (j l : ℝ)) ∈ whitneyVBox w ∩ whitneyVBox m := ⟨hvw, h⟩
          rw [hdisj] at hmem; exact hmem
        rw [gmEta_eq_zero_of_notMem_vbox _ _ _ hvm, Complex.ofReal_zero, mul_zero]
      · rw [gmEta_eq_zero_of_notMem_vbox _ _ _ hvw, Complex.ofReal_zero, mul_zero,
          mul_zero, zero_mul]
    · rw [← Set.not_nonempty_iff_eq_empty, not_not] at hdisj
      have hsub_m : whitneyStar m ⊆ gmAtomCube s w :=
        whitneyStar_subset_gmAtomCube_of_inter hn
          (gmOmegaFin_mono hp₀ hb (by omega : k ≤ k + 1)) hw hm hdisj
      rw [← Finset.sum_subset hsub_m fun j _ hj ↦ by
        rw [gmEta_eq_zero_of_notMem_star s _ m hj, Complex.ofReal_zero, mul_zero]]
      exact sum_weightedPolyProj_ortho m (fun j ↦ gmEta_nonneg _ _ _ j) s _ hQ_mem
  rw [h1, h2, sub_zero]

private lemma exists_gmAtomPart_norm_le (n s : ℕ) (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p) :
    ∃ C_A > (0 : ℝ), ∀ (b : (Fin n → ℤ) → ℂ)
      (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ)
      (w : ℕ × (Fin n → ℤ)), w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k) →
        ∀ j : Fin n → ℤ, ‖gmAtomPart hp₀ hb k w j‖ ≤ C_A * (2 : ℝ) ^ (k + 1) := by
  obtain ⟨C_pt, hCpt_top, hCpt_pos, hCpt⟩ := norm_apply_le_mul_discreteGrandMaximal n s
  obtain ⟨C_P, hCP_pos, hP_bd⟩ := exists_gmProj_star_bound n s hn hp₀
  obtain ⟨C_cr, _, hCr_bd⟩ := exists_gmCrossProj_star_bound n s hn hp₀
  let M_nb : ℕ := ((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n
  let C_A : ℝ := max (C_pt.toReal + C_P) (C_P + (M_nb : ℝ) * (C_P + C_cr))
  have hCpt_r : 0 < C_pt.toReal := ENNReal.toReal_pos hCpt_pos.ne' hCpt_top
  refine ⟨C_A, by positivity, fun b hb k w hw j ↦ ?_⟩
  by_cases hj_k1 : j ∈ gmOmegaFin hp₀ hb (k + 1)
  · have hsum1 : ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
        (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) = 1 := by
      exact_mod_cast sum_whitneyEta_eq_one hn s (gmOmegaFin hp₀ hb (k + 1)) hj_k1
    have hsplit : gmAtomPart hp₀ hb k w j =
        -(gmProj s (gmOmegaFin hp₀ hb k) w b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ)) +
        ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
          (gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) +
            gmCrossProj hp₀ hb k m w j) * (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) := by
      have hb_eq : b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) =
          ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)), b j *
            (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) *
            (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) := by
              rw [← Finset.mul_sum, hsum1, mul_one]
      have hterm_eq : ∀ m : ℕ × (Fin n → ℤ),
          ((b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
            (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) - gmCrossProj hp₀ hb k m w j) *
            (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) =
          b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) *
            (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) -
          (gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) +
            gmCrossProj hp₀ hb k m w j) * (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) :=
        fun m ↦ by ring
      dsimp only [gmAtomPart]; simp_rw [hterm_eq, Finset.sum_sub_distrib, ← hb_eq]; ring
    have hterm1 : ‖-(gmProj s (gmOmegaFin hp₀ hb k) w b j *
        (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ))‖ ≤ C_P * (2 : ℝ) ^ (k + 1) := by
      rw [norm_neg]; by_cases hstar : j ∈ whitneyStar w
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gmEta_nonneg _ _ _ _)]
        have h2le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ one_le_two (by omega)
        exact (mul_le_mul ((hP_bd b hb k w hw j hstar).trans
          (mul_le_mul_of_nonneg_left h2le hCP_pos.le)) (gmEta_le_one s hw j)
          (gmEta_nonneg _ _ _ _) (by positivity)).trans_eq (mul_one _)
      · rw [gmEta_eq_zero_of_notMem_star s _ w hstar, Complex.ofReal_zero, mul_zero, norm_zero]
        positivity
    have hterm2 := norm_sum_whitneyEta_mul_le hn hj_k1 (fun m ↦
        gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j * (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) +
          gmCrossProj hp₀ hb k m w j) (B := (C_P + C_cr) * (2 : ℝ) ^ (k + 1)) (by positivity)
      fun m hm hst_m ↦ by
        have hη_bd : ‖gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j *
            (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ)‖ ≤ C_P * (2 : ℝ) ^ (k + 1) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gmEta_nonneg _ _ _ _)]
          exact (mul_le_mul (hP_bd b hb (k + 1) m hm j hst_m) (gmEta_le_one s hw j)
            (gmEta_nonneg _ _ _ _) (by positivity)).trans_eq (mul_one _)
        have hCr_m : ‖gmCrossProj hp₀ hb k m w j‖ ≤ C_cr * (2 : ℝ) ^ (k + 1) := by
          by_cases hdisj : whitneyVBox w ∩ whitneyVBox m = ∅
          · rw [gmCrossProj_eq_zero_of_disjoint hn hp₀ hb k hm hdisj j, norm_zero]; positivity
          · rw [← Set.not_nonempty_iff_eq_empty, not_not] at hdisj
            exact hCr_bd b hb k w hw m hm hdisj j hst_m
        exact (norm_add_le _ _).trans ((add_le_add hη_bd hCr_m).trans_eq (add_mul _ _ _).symm)
    rw [hsplit]
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans (by
      dsimp only [C_A]; rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have hsum_zero : ∑ m ∈ whitneyCubes s (gmOmegaFin hp₀ hb (k + 1)),
        ((b j - gmProj s (gmOmegaFin hp₀ hb (k + 1)) m b j) *
          (gmEta s (gmOmegaFin hp₀ hb k) w j : ℂ) - gmCrossProj hp₀ hb k m w j) *
          (gmEta s (gmOmegaFin hp₀ hb (k + 1)) m j : ℂ) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [gmEta_eq_zero_of_notMem hn s hm hj_k1, Complex.ofReal_zero, mul_zero]
    rw [gmAtomPart, hsum_zero, sub_zero]; by_cases hstar : j ∈ whitneyStar w
    · have hb_le : discreteGrandMaximalENorm n s b j ≤ ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
        by_contra hlt; push Not at hlt; exact hj_k1 ((mem_gmOmegaFin hp₀ hb).mpr hlt)
      have hb_pt := norm_le_toReal_mul_of_enorm_le hCpt_top (by positivity)
        ((hCpt b j).trans (mul_le_mul_of_nonneg_left hb_le bot_le))
      have hP_le := (hP_bd b hb k w hw j hstar).trans (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ one_le_two (by omega : k ≤ k + 1)) hCP_pos.le)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gmEta_nonneg _ _ _ _)]
      have hsub_le :=
        (norm_sub_le _ _).trans ((add_le_add hb_pt hP_le).trans_eq (add_mul _ _ _).symm)
      have hCA_le : C_pt.toReal + C_P ≤ C_A := le_max_left _ _
      exact (mul_le_mul hsub_le (gmEta_le_one s hw j) (gmEta_nonneg _ _ _ _)
        (by positivity)).trans (by rw [mul_one]; gcongr)
    · rw [gmEta_eq_zero_of_notMem_star s _ w hstar, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity

private lemma summable_norm_of_summable_rpow {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {lam : ℕ → ℂ} (hsum_rpow : Summable fun t : ℕ ↦ ‖lam t‖ ^ p) :
    Summable fun t : ℕ ↦ ‖lam t‖ := by
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hsum_rpow.tendsto_atTop_zero 1 zero_lt_one
  rw [← summable_nat_add_iff M₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff M₀).mpr hsum_rpow)
  have hk1 : ‖lam (k + M₀)‖ ^ p < 1 := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      hM₀ (k + M₀) (Nat.le_add_left M₀ k)
  have hn1 : ‖lam (k + M₀)‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : (1 : ℝ) ≤ ‖lam (k + M₀)‖ ^ p := Real.one_le_rpow hgt.le hp₀.le
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (lam (k + M₀))) with hz | hpos
  · rw [← hz, Real.zero_rpow hp₀.ne']
  · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hn1 hp₁

private noncomputable def gmCNorm (n s : ℕ) (p C_A : ℝ) : ℝ :=
  2 * C_A * (((2 * gmDilFactor s + 1) ^ n : ℕ) : ℝ) ^ p⁻¹

private noncomputable def gmDecompConst (n s : ℕ) (p C_A : ℝ) : ℝ :=
  gmCNorm n s p C_A ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹

private lemma exists_gmAtomicDecomp_of_tsum_lt_top {n s : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {C_g C_A : ℝ} (_hCg_pos : 0 < C_g) (hCA_pos : 0 < C_A)
    {b : (Fin n → ℤ) → ℂ} (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤)
    (hCg : ∀ k j, ‖gmApprox hp₀ hb k j‖ ≤ C_g * (2 : ℝ) ^ k)
    (hCA : ∀ k (w : ℕ × (Fin n → ℤ)), w ∈ whitneyCubes s (gmOmegaFin hp₀ hb k) →
      ∀ j, ‖gmAtomPart hp₀ hb k w j‖ ≤ C_A * (2 : ℝ) ^ (k + 1)) :
    ∃ (lam : ℕ → ℂ) (Q : ℕ → Finset (Fin n → ℤ)) (a : ℕ → (Fin n → ℤ) → ℂ),
      IsDiscreteAtomicDecomp p ∞ s b lam Q a ∧
      ∑' t : ℕ, ‖lam t‖ₑ ^ p ≤ ENNReal.ofReal (gmDecompConst n s p C_A) *
        ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p := by
  classical
  let K_dil : ℕ := (2 * gmDilFactor s + 1) ^ n; let c_norm := gmCNorm n s p C_A
  have hKdil_pos : 0 < K_dil := pow_pos (by dsimp only [gmDilFactor]; omega) n
  have hcnorm_pos : 0 < c_norm := by dsimp only [c_norm, gmCNorm]; positivity
  obtain ⟨K_max, hK_max⟩ := exists_gmMaxScale hp₀ hb
  let k_seq : ℕ → ℤ := fun m ↦ K_max - ((m : ℤ) + 1)
  let W : ℤ → Finset (ℕ × (Fin n → ℤ)) := fun k ↦ whitneyCubes s (gmOmegaFin hp₀ hb k)
  let N : ℕ → ℕ := fun m ↦ (W (k_seq m)).card
  let e : ∀ m : ℕ, Fin (N m) ≃ ↥(W (k_seq m)) := fun m ↦ (W (k_seq m)).equivFin.symm
  let lam_w : ℤ → ℕ × (Fin n → ℤ) → ℂ := fun k w ↦
    ((c_norm * (2 : ℝ) ^ k * ((whitneyCube (n := n) w).card : ℝ) ^ p⁻¹ : ℝ) : ℂ)
  let a_w : ℤ → ℕ × (Fin n → ℤ) → (Fin n → ℤ) → ℂ := fun k w ↦
    (lam_w k w)⁻¹ • gmAtomPart hp₀ hb k w
  let lam : ℕ → ℂ := fun t ↦ if hr : t.unpair.2 < N t.unpair.1 then
    lam_w (k_seq t.unpair.1) (e t.unpair.1 ⟨t.unpair.2, hr⟩).1 else 0
  let Q : ℕ → Finset (Fin n → ℤ) := fun t ↦ if hr : t.unpair.2 < N t.unpair.1 then
    gmAtomCube s (e t.unpair.1 ⟨t.unpair.2, hr⟩).1 else discreteCube 0 1
  let a : ℕ → (Fin n → ℤ) → ℂ := fun t ↦ if hr : t.unpair.2 < N t.unpair.1 then
    a_w (k_seq t.unpair.1) (e t.unpair.1 ⟨t.unpair.2, hr⟩).1 else 0
  have hlam_pos : ∀ (k : ℤ) (w : ℕ × (Fin n → ℤ)),
      0 < c_norm * (2 : ℝ) ^ k * ((whitneyCube (n := n) w).card : ℝ) ^ p⁻¹ := fun k w ↦
    mul_pos (mul_pos hcnorm_pos (by positivity))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (whitneyCube_nonempty w).card_pos) _)
  have hlam_ne : ∀ (k : ℤ) (w : ℕ × (Fin n → ℤ)), lam_w k w ≠ 0 := fun k w ↦
    Complex.ofReal_ne_zero.mpr (hlam_pos k w).ne'
  have hatom : ∀ t : ℕ, IsDiscretePQAtom p ∞ s (Q t) (a t) := fun t ↦ by
    dsimp only [Q, a]; split_ifs with hr
    · let m := t.unpair.1; let w := (e m ⟨t.unpair.2, hr⟩).1
      have hw : w ∈ W (k_seq m) := (e m ⟨t.unpair.2, hr⟩).2
      rw [isDiscretePQAtom_top_iff]; refine ⟨?_, ?_, ?_, ?_⟩
      · exact isDiscreteCube_dilCube _ _ (Nat.one_le_pow w.1 2 two_pos)
      · intro j hj; dsimp only [a_w]; rw [Pi.smul_apply, smul_eq_mul,
          gmAtomPart_eq_zero_of_notMem_cube hn hp₀ hb hw hj, mul_zero]
      · intro j; dsimp only [a_w, Pi.smul_apply, smul_eq_mul, lam_w]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlam_pos _ _)]
        have hcard_eq : ((gmAtomCube s w).card : ℝ) = (K_dil : ℝ) * ((whitneyCube w).card : ℝ) := by
          dsimp only [gmAtomCube, K_dil]; rw [card_dilCube, card_whitneyCube,
            mul_pow]; push_cast; rfl
        have hcard_rpow : ((gmAtomCube s w).card : ℝ) ^ (-p⁻¹) =
            ((K_dil : ℝ) ^ p⁻¹ * ((whitneyCube w).card : ℝ) ^ p⁻¹)⁻¹ := by
          rw [hcard_eq, Real.rpow_neg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        have hA_le := (hCA (k_seq m) w hw j).trans_eq
          (by rw [zpow_add₀ two_ne_zero, zpow_one]; ring : C_A * 2 ^ (k_seq m + 1) =
            (2 * C_A) * (2 : ℝ) ^ (k_seq m))
        rw [hcard_rpow]
        refine (mul_le_mul_of_nonneg_left hA_le (inv_nonneg.mpr (hlam_pos _ _).le)).trans_eq ?_
        have h1 : (K_dil : ℝ) ^ p⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
        have h2 : ((whitneyCube w).card : ℝ) ^ p⁻¹ ≠ 0 :=
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (whitneyCube_nonempty w).card_pos) _).ne'
        dsimp only [m, w, c_norm, gmCNorm, K_dil]
        field_simp [(by positivity : (2 : ℝ) ^ (k_seq t.unpair.1) ≠ 0), hCA_pos.ne', h1, h2]
      · intro β hβ; dsimp only [a_w]
        calc ∑ j ∈ gmAtomCube s w,
              multiPow j β * ((lam_w (k_seq m) w)⁻¹ • gmAtomPart hp₀ hb (k_seq m) w) j
            = (lam_w (k_seq m) w)⁻¹ *
                ∑ j ∈ gmAtomCube s w, multiPow j β * gmAtomPart hp₀ hb (k_seq m) w j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [Pi.smul_apply, smul_eq_mul]; ring
          _ = 0 := by rw [gmAtomPart_moment_eq_zero hn hp₀ hb hw hβ, mul_zero]
    · exact isDiscretePQAtom_zero p ∞ s (isDiscreteCube_discreteCube 0 le_rfl)
  have hsum_lam_le : ∑' t : ℕ, ‖lam t‖ₑ ^ p ≤
      ENNReal.ofReal (gmDecompConst n s p C_A) *
        ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p := by
    have hpair : ∑' t : ℕ, ‖lam t‖ₑ ^ p = ∑' m : ℕ, ∑' r : ℕ, ‖lam (Nat.pair m r)‖ₑ ^ p := by
      rw [← (Nat.pairEquiv.tsum_eq fun t ↦ ‖lam t‖ₑ ^ p)]
      exact tsum_prod (f := fun m r ↦ ‖lam (Nat.pair m r)‖ₑ ^ p)
    have hrow : ∀ m : ℕ, ∑' r : ℕ, ‖lam (Nat.pair m r)‖ₑ ^ p = ENNReal.ofReal (c_norm ^ p) *
        (ENNReal.ofReal (((2 : ℝ) ^ k_seq m) ^ p) * ((gmOmegaFin hp₀ hb (k_seq m)).card : ℝ≥0∞)) :=
      fun m ↦ by
      have hterm : ∀ r : ℕ, ‖lam (Nat.pair m r)‖ₑ ^ p =
          if hr : r < N m then ‖lam_w (k_seq m) (e m ⟨r, hr⟩).1‖ₑ ^ p else 0 := fun r ↦ by
        dsimp only [lam]; rw [Nat.unpair_pair]; split_ifs with hr
        · rfl
        · rw [eNorm_zero, ENNReal.zero_rpow_of_pos hp₀]
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.range (N m)) fun r hr ↦
          dite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hr,
        ← Finset.sum_fin_eq_sum_range (c := fun r : Fin (N m) ↦ ‖lam_w (k_seq m) (e m r).1‖ₑ ^ p),
        Fintype.sum_equiv (e m) _ (fun w ↦ ‖lam_w (k_seq m) w.1‖ₑ ^ p) (fun _ ↦ rfl),
        Finset.sum_coe_sort (W (k_seq m)) fun w ↦ ‖lam_w (k_seq m) w‖ₑ ^ p]
      have hterm_w : ∀ w : ℕ × (Fin n → ℤ), ‖lam_w (k_seq m) w‖ₑ ^ p =
          ENNReal.ofReal (c_norm ^ p) * ENNReal.ofReal (((2 : ℝ) ^ k_seq m) ^ p) *
            ((whitneyCube w).card : ℝ≥0∞) := fun w ↦ by
        have hw_nn : 0 ≤ ((whitneyCube w).card : ℝ) := Nat.cast_nonneg _
        have h1 : ‖lam_w (k_seq m) w‖ =
            c_norm * (2 : ℝ) ^ k_seq m * ((whitneyCube w).card : ℝ) ^ p⁻¹ := by
          dsimp only [lam_w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlam_pos _ _)]
        rw [← ofReal_norm, h1, ENNReal.ofReal_rpow_of_nonneg (hlam_pos _ _).le hp₀.le,
          Real.mul_rpow (mul_nonneg hcnorm_pos.le (by positivity)) (Real.rpow_nonneg hw_nn _),
          Real.mul_rpow hcnorm_pos.le (by positivity), ← Real.rpow_mul hw_nn,
          inv_mul_cancel₀ hp₀.ne', Real.rpow_one,
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hcnorm_pos.le _)
            (Real.rpow_nonneg (by positivity) _)),
          ENNReal.ofReal_mul (Real.rpow_nonneg hcnorm_pos.le _), ENNReal.ofReal_natCast]
      simp_rw [hterm_w, ← Finset.mul_sum, mul_assoc]
      congr 2; exact_mod_cast (whitneyCubes_partition hn s (gmOmegaFin hp₀ hb (k_seq m))).2.2.2
    have hinj : Function.Injective k_seq := fun m₁ m₂ hm ↦ by dsimp only [k_seq] at hm; omega
    have hsupp : Function.support (fun k : ℤ ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) *
        ((gmOmegaFin hp₀ hb k).card : ℝ≥0∞)) ⊆ Set.range k_seq := fun k hk ↦ by
      by_contra hnot
      have hk_ge : K_max ≤ k := by
        by_contra hlt; push Not at hlt
        exact hnot ⟨(K_max - k - 1).toNat, by dsimp only [k_seq]; omega⟩
      apply hk; dsimp only; rw [hK_max k hk_ge, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [hpair]; simp_rw [hrow, ENNReal.tsum_mul_left, hinj.tsum_eq hsupp]
    exact (mul_le_mul_of_nonneg_left (tsum_zpow_card_gmOmegaFin_le hp₀ hb) bot_le).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hcnorm_pos.le _)]; rfl)
  have hsum_rpow : Summable fun t : ℕ ↦ ‖lam t‖ ^ p := by
    have hne_top : ∑' t : ℕ, ‖lam t‖ₑ ^ p ≠ ⊤ :=
      (hsum_lam_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)).ne
    convert ENNReal.summable_toReal hne_top using 1; ext t; rw [← ENNReal.toReal_rpow, toReal_eNorm]
  have hsum_lam := summable_norm_of_summable_rpow hp₀ hp₁ hsum_rpow
  have hdecomp : IsDiscreteAtomicDecomp p ∞ s b lam Q a := by
    refine ⟨hatom, hsum_rpow, fun j ↦ ?_⟩
    have hs_j : Summable fun t : ℕ ↦ lam t * a t j :=
      Summable.of_norm_bounded hsum_lam fun t ↦ by
        have hcard1 : (1 : ℝ) ≤ ((Q t).card : ℝ) := by
          exact_mod_cast (hatom t).isDiscreteCube.card_pos
        have ha_le1 : ‖a t j‖ ≤ 1 := ((hatom t).norm_le_card_top j).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hcard1 (neg_nonpos.mpr (inv_nonneg.mpr hp₀.le)))
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ha_le1
    let S : ℕ → Finset ℕ := fun M ↦
      (Finset.range M).biUnion fun m ↦ (Finset.range (N m)).image fun r ↦ Nat.pair m r
    have hS_union : ∀ M : ℕ, ∑ t ∈ Finset.range M ∪ S M, lam t * a t j =
        ∑ t ∈ S M, lam t * a t j := fun M ↦ by
      symm; refine Finset.sum_subset Finset.subset_union_right fun t ht htS ↦ ?_
      have htM : t < M := Finset.mem_range.mp ((Finset.mem_union.mp ht).resolve_right htS)
      have hnot_r : ¬ t.unpair.2 < N t.unpair.1 := fun hr ↦ htS (Finset.mem_biUnion.mpr
        ⟨t.unpair.1, Finset.mem_range.mpr ((Nat.unpair_left_le t).trans_lt htM),
          Finset.mem_image.mpr ⟨t.unpair.2, Finset.mem_range.mpr hr, Nat.pair_unpair t⟩⟩)
      rw [show lam t = 0 from dite_eq_right_iff.mpr fun h ↦ absurd h hnot_r, zero_mul]
    have hS_eval : ∀ M : ℕ, ∑ t ∈ S M, lam t * a t j =
        b j - gmApprox hp₀ hb (K_max - (M : ℤ)) j := fun M ↦ by
      have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
          (fun m ↦ (Finset.range (N m)).image fun r ↦ Nat.pair m r) := fun m₁ _ m₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro t ht₁ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨r₂, _, hpeq⟩
        exact hne (congrArg Prod.fst ((Nat.unpair_pair m₁ r₁).symm.trans
          ((congrArg Nat.unpair hpeq.symm).trans (Nat.unpair_pair m₂ r₂))))
      have hrow_sum : ∀ m : ℕ, ∑ t ∈ (Finset.range (N m)).image (Nat.pair m), lam t * a t j =
          gmApprox hp₀ hb (K_max - (m : ℤ)) j -
            gmApprox hp₀ hb (K_max - ((m + 1 : ℕ) : ℤ)) j := fun m ↦ by
        rw [Finset.sum_image fun r₁ _ r₂ _ h ↦ congrArg Prod.snd ((Nat.unpair_pair m r₁).symm.trans
          ((congrArg Nat.unpair h).trans (Nat.unpair_pair m r₂)))]
        have hterm_eq : ∀ r : ℕ, lam (Nat.pair m r) * a (Nat.pair m r) j =
            if hr : r < N m then gmAtomPart hp₀ hb (k_seq m) (e m ⟨r, hr⟩).1 j else 0 :=
          fun r ↦ by
          dsimp only [lam, a]; rw [Nat.unpair_pair]; split_ifs with hr
          · dsimp only [a_w]; rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hlam_ne _ _)]
          · rw [zero_mul]
        simp_rw [hterm_eq]
        rw [← Finset.sum_fin_eq_sum_range (c := fun r : Fin (N m) ↦
            gmAtomPart hp₀ hb (k_seq m) (e m r).1 j),
          Fintype.sum_equiv (e m) _ (fun w ↦ gmAtomPart hp₀ hb (k_seq m) w.1 j) (fun _ ↦ rfl),
          Finset.sum_coe_sort (W (k_seq m)) fun w ↦ gmAtomPart hp₀ hb (k_seq m) w j,
          sum_gmAtomPart_eq_sub hn hp₀ hb (k_seq m) j]
        dsimp only [k_seq]
        rw [show K_max - ((m : ℤ) + 1) + 1 = K_max - (m : ℤ) by ring,
          show (K_max - ((m : ℤ) + 1)) = K_max - ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [Finset.sum_biUnion hdisj, Finset.sum_congr rfl fun m _ ↦ hrow_sum m,
        Finset.sum_range_sub' (fun m ↦ gmApprox hp₀ hb (K_max - (m : ℤ)) j) M]
      simp only [Nat.cast_zero, sub_zero, gmApprox, hK_max K_max le_rfl, Finset.notMem_empty,
        ↓reduceIte]
    have ht_zero : Tendsto (fun M : ℕ ↦ gmApprox hp₀ hb (K_max - (M : ℤ)) j) atTop (𝓝 0) := by
      have hpow : Tendsto (fun M : ℕ ↦ (C_g * (2 : ℝ) ^ K_max) * ((2 : ℝ)⁻¹) ^ M) atTop (𝓝 0) :=
        by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (C_g * (2 : ℝ) ^ K_max)
      refine squeeze_zero_norm (fun M ↦ (hCg (K_max - (M : ℤ)) j).trans_eq ?_) hpow
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast, inv_pow]; ring
    have ht_bj : Tendsto (fun M : ℕ ↦ ∑ t ∈ S M, lam t * a t j) atTop (𝓝 (b j)) := by
      simp_rw [hS_eval]; simpa using tendsto_const_nhds.sub ht_zero
    have ht_cof : Tendsto (fun M : ℕ ↦ Finset.range M ∪ S M) atTop atTop :=
      tendsto_atTop_atTop.mpr fun A ↦ ⟨A.sup id + 1, fun M hM t ht ↦
        Finset.mem_union_left _ (Finset.mem_range.mpr (lt_of_le_of_lt (A.le_sup (f := id) ht) hM))⟩
    have ht_tsum : Tendsto (fun M : ℕ ↦ ∑ t ∈ S M, lam t * a t j) atTop
        (𝓝 (∑' t : ℕ, lam t * a t j)) := by simp_rw [← hS_union]; exact hs_j.hasSum.comp ht_cof
    rw [← tendsto_nhds_unique ht_tsum ht_bj]; exact hs_j.hasSum
  exact ⟨lam, Q, a, hdecomp, hsum_lam_le⟩

end ConverseEmbedding

/-! ### 3. Main Grand Maximal Characterization and Witnesses -/

section MainTheorems

/-- Converse grand maximal embedding: for `n ≥ 1`, `0 < p ≤ 1`, and `s : ℕ`,
`‖b‖_{H^{p, ∞, s}_{at}}^p ≲_{n, p, s} ∑_{j ∈ ℤ^n} (M_s^* b(j))^p`. -/
theorem discreteAtomicHardyEPow_le_mul_tsum_discreteGrandMaximal {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (s : ℕ) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p ∞ s b ≤
        ENNReal.ofReal C * ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p := by
  obtain ⟨C_g, hCg_pos, hCg⟩ := exists_gmApprox_norm_le n s hn hp₀
  obtain ⟨C_A, hCA_pos, hCA⟩ := exists_gmAtomPart_norm_le n s hn hp₀
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-p) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hp₀))
  have hC_pos : 0 < gmDecompConst n s p C_A := by
    dsimp only [gmDecompConst, gmCNorm]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) p) (inv_pos.mpr h1sub_pos)
  refine ⟨gmDecompConst n s p C_A, hC_pos, fun b ↦ ?_⟩
  by_cases htop : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  · have hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤ :=
      lt_top_iff_ne_top.mpr htop
    obtain ⟨_, _, _, hdecomp, hsum⟩ :=
      exists_gmAtomicDecomp_of_tsum_lt_top hn hp₀ hp₁ hCg_pos hCA_pos hb (hCg b hb) (hCA b hb)
    exact (discreteAtomicHardyEPow_le_of_decomp hdecomp).trans hsum

/-- `eLpNorm`-power form of the converse grand maximal embedding. -/
theorem discreteAtomicHardyEPow_le_mul_eLpNorm_discreteGrandMaximal {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (s : ℕ) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p ∞ s b ≤
        ENNReal.ofReal C *
          eLpNorm (discreteGrandMaximalENorm n s b) (ENNReal.ofReal p) Measure.count ^ p := by
  obtain ⟨C, hC_pos, hC⟩ := discreteAtomicHardyEPow_le_mul_tsum_discreteGrandMaximal hn hp₀ hp₁ s
  refine ⟨C, hC_pos, fun b ↦ (hC b).trans_eq ?_⟩
  rw [eLpNorm_discreteGrandMaximalENorm_eq hp₀, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]

/-- Quasinorm form of the converse grand maximal embedding:
`‖b‖_{H^{p, ∞, s}_{at}} ≲_{n, p, s} ‖M_s^* b‖_{ℓ^p}`. -/
theorem discreteAtomicHardyENorm_le_mul_eLpNorm_discreteGrandMaximal {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (s : ℕ) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyENorm n p ∞ s b ≤
        ENNReal.ofReal C *
          eLpNorm (discreteGrandMaximalENorm n s b) (ENNReal.ofReal p) Measure.count := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    discreteAtomicHardyEPow_le_mul_eLpNorm_discreteGrandMaximal hn hp₀ hp₁ s
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, fun b ↦ ?_⟩
  rw [discreteAtomicHardyENorm_def,
    ← ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le (one_div_nonneg.mpr hp₀.le)]
  refine (ENNReal.rpow_le_rpow (hC₀ b) (one_div_nonneg.mpr hp₀.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]

/-- Space-level converse embedding `H^p_{max, s}(ℤ^n) ⊆ H^{p, ∞, s}_{at}(ℤ^n)` for `n ≥ 1` and
`0 < p ≤ 1`. -/
theorem MemDiscreteGrandMaximal.memDiscreteAtomicHardy {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteGrandMaximal n p s b) : MemDiscreteAtomicHardy n p ∞ s b := by
  obtain ⟨C, _, hC⟩ := discreteAtomicHardyEPow_le_mul_tsum_discreteGrandMaximal hn hp₀ hp₁ s
  rw [memDiscreteGrandMaximal_iff] at hb
  exact (hC b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2)

/-- Full space characterization `H^p_{max, s}(ℤ^n) = H^{p, ∞, s}_{at}(ℤ^n)` for `n ≥ 1`,
`0 < p ≤ 1`, and `s ≥ discreteHardyOrder n p`. -/
theorem memDiscreteGrandMaximal_iff_memDiscreteAtomicHardy {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s)
    (b : (Fin n → ℤ) → ℂ) :
    MemDiscreteGrandMaximal n p s b ↔ MemDiscreteAtomicHardy n p ∞ s b :=
  ⟨fun hb ↦ hb.memDiscreteAtomicHardy hn hp₀ hp₁,
    fun hb ↦ hb.memDiscreteGrandMaximal hn hp₀ hp₁ hs⟩

/-- Two-sided `p`-energy equivalence between the discrete atomic Hardy space `H^{p, ∞, s}_{at}` and
the discrete grand maximal Hardy space `H^p_{max, s}` for `n ≥ 1`, `0 < p ≤ 1`, and
`s ≥ discreteHardyOrder n p`. -/
theorem discreteAtomicHardyEPow_equiv_discreteGrandMaximal {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteAtomicHardyEPow n p ∞ s b ≤
          ENNReal.ofReal C₁ * (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) ∧
        (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) ≤
          ENNReal.ofReal C₂ * discreteAtomicHardyEPow n p ∞ s b := by
  obtain ⟨C₁, hC₁, h1⟩ := discreteAtomicHardyEPow_le_mul_tsum_discreteGrandMaximal hn hp₀ hp₁ s
  obtain ⟨C₂, hC₂, h2⟩ :=
    tsum_discreteGrandMaximalENorm_rpow_le_discreteAtomicHardyEPow hn hp₀ hp₁ hs
  exact ⟨C₁, hC₁, C₂, hC₂, fun b ↦ ⟨h1 b, h2 b⟩⟩

/-- Simultaneous nontriviality witness for the grand maximal / atomic Hardy equivalence: there
exists a nonzero `b` belonging to both `H^p_{max, s}(ℤ^n)` and `H^{p, ∞, s}_{at}(ℤ^n)` with
strictly positive energies. -/
private theorem exists_nonzero_memDiscreteGrandMaximal_equiv_witness {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ b : (Fin n → ℤ) → ℂ, b ≠ 0 ∧
      MemDiscreteGrandMaximal n p s b ∧ MemDiscreteAtomicHardy n p ∞ s b ∧
      0 < (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) ∧
      0 < discreteAtomicHardyEPow n p ∞ s b := by
  obtain ⟨b, hne, hb_at⟩ :=
    exists_nonzero_memDiscreteAtomicHardy hn hp₀ hp₁ (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) s
  have hb_gm := (memDiscreteGrandMaximal_iff_memDiscreteAtomicHardy hn hp₀ hp₁ hs b).mpr hb_at
  have hpos_at : 0 < discreteAtomicHardyEPow n p ∞ s b :=
    pos_iff_ne_zero.mpr (mt (discreteAtomicHardyEPow_eq_zero_iff hp₀ hp₁ le_top s).mp hne)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  obtain ⟨_, _, _, hCpt⟩ := norm_apply_le_mul_discreteGrandMaximal n s
  have hgm_j₀ : 0 < discreteGrandMaximalENorm n s b j₀ := by
    by_contra h0; push Not at h0
    have hbd := hCpt b j₀; rw [le_antisymm h0 bot_le, mul_zero, nonpos_iff_eq_zero] at hbd
    exact hj₀ (norm_eq_zero.mp (by simpa using hbd))
  have hne_top : discreteGrandMaximalENorm n s b j₀ ^ p ≠ ⊤ := ne_top_of_le_ne_top
    ((memDiscreteGrandMaximal_iff b).mp hb_gm).2.ne
    (le_tsum (fun j ↦ discreteGrandMaximalENorm n s b j ^ p) j₀)
  have hpos_gm : 0 < ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p :=
    lt_of_lt_of_le (ENNReal.rpow_pos hgm_j₀ fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos hp₀] at hne_top; exact hne_top rfl)
      (le_tsum (fun j ↦ discreteGrandMaximalENorm n s b j ^ p) j₀)
  exact ⟨b, hne, hb_gm, hb_at, hpos_gm, hpos_at⟩

end MainTheorems

end PaperLib.BozaCarroDiscreteHardy
