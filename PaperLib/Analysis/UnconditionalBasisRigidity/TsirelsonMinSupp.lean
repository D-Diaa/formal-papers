module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonLower
public import PaperLib.Analysis.UnconditionalBasisRigidity.Tightness

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Minimum-Support Block Equivalence in Tsirelson Spaces and Their Duals

This module establishes the Casazza–Shura minimum-support block equivalence theorem for both
primal `p`-convexified Tsirelson spaces `TsirelsonConvexified 𝕜 p` (`1 ≤ p < ∞`) and their
continuous dual spaces `StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)` / `TsirelsonDual 𝕜 s`
(`1 < s ≤ ∞`), proving that every normalized block sequence of the canonical basis is equivalent
(with uniform constants depending only on `p`) to the subsequence of canonical basis vectors
(or coordinate functionals) indexed by the minimum support points `pMin r`:

1. **Primal minimum-support bounds and equivalence** (`TsirelsonConvexified`):
   - `TsirelsonConvexified.norm_sum_block_minSupp_bounds` with uniform constants
     `(1 + (6 : ℝ) ^ (1 / p))⁻¹` and `1 + (108 : ℝ) ^ (1 / p)`,
   - `TsirelsonConvexified.areEquivalentSeq_basisVec_of_block`.
2. **Dual minimum-support bounds and equivalence** (`StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)`
   and `TsirelsonDual 𝕜 s`):
   - `TsirelsonConvexified.dual_block_eq_comp_proj`,
   - `TsirelsonConvexified.norm_sum_dual_block_minSupp_bounds` with uniform constants
     `(2 * (1 + (108 : ℝ) ^ (1 / p)))⁻¹` and `1 + (6 : ℝ) ^ (1 / p)`,
   - `TsirelsonConvexified.areEquivalentSeq_coordCLM_of_block`,
   - `TsirelsonDual.areEquivalentSeq_of_block`, and the canonical duality equivalence
     `TsirelsonDual.topEquivStrongDual : TsirelsonDual 𝕜 ⊤ ≃L[𝕜] StrongDual 𝕜 (TsirelsonSpace 𝕜)`.

## Main declarations

- `TsirelsonConvexified.norm_sum_block_minSupp_bounds`,
  `TsirelsonConvexified.areEquivalentSeq_basisVec_of_block`
- `TsirelsonConvexified.norm_sum_dual_block_minSupp_bounds`,
  `TsirelsonConvexified.areEquivalentSeq_coordCLM_of_block`
- `TsirelsonDual.areEquivalentSeq_of_block`, `TsirelsonDual.topEquivStrongDual`
-/

@[expose] public section

noncomputable section

open Finset Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace TsirelsonConvexified

section PrimalMinSupp

private lemma strictMono_pMin_of_block {pMin qMax : ℕ → ℕ}
    (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1)) : StrictMono pMin :=
  strictMono_nat_of_lt_succ fun r ↦ lt_of_le_of_lt (hpq r).1 (hpq r).2

private lemma strictMono_qMax_of_block {pMin qMax : ℕ → ℕ}
    (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1)) : StrictMono qMax :=
  strictMono_nat_of_lt_succ fun r ↦ lt_of_lt_of_le (hpq r).2 (hpq (r + 1)).1

private lemma one_le_pMin_of_ne_zero {pMin qMax : ℕ → ℕ}
    (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1)) {r : ℕ} (hr : r ≠ 0) :
    1 ≤ pMin r := by
  have h1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have h0 : 0 < pMin 1 := lt_of_le_of_lt (Nat.zero_le (qMax 0)) (hpq 0).2
  exact Nat.succ_le_of_lt (lt_of_lt_of_le h0 ((strictMono_pMin_of_block hpq).monotone h1))

private lemma disjoint_Icc_of_block {pMin qMax : ℕ → ℕ}
    (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1)) {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (Finset.Icc (pMin r₁) (qMax r₁)) (Finset.Icc (pMin r₂) (qMax r₂)) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [Finset.mem_Icc] at h1 h2
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hstep : qMax r₁ < pMin r₂ :=
      lt_of_lt_of_le (hpq r₁).2 ((strictMono_pMin_of_block hpq).monotone hlt)
    omega
  · have hstep : qMax r₂ < pMin r₁ :=
      lt_of_lt_of_le (hpq r₂).2 ((strictMono_pMin_of_block hpq).monotone hgt)
    omega

private lemma norm_le_norm_add_of_disjoint_coord {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (u v : TsirelsonConvexified 𝕜 p) (hdisj : ∀ n, u n = 0 ∨ v n = 0) :
    ‖u‖ ≤ ‖u + v‖ :=
  norm_le_of_norm_coord_le fun n ↦ by
    rcases hdisj n with hu | hv
    · simp [hu]
    · simp [hv]

private lemma norm_finset_sum_block_rpow_eq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → TsirelsonConvexified 𝕜 p}
    (hy_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → y r n = 0)
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ r ∈ A, a r • y r‖ₑ ^ p =
      Tsirelson.tENorm (fun n ↦ ∑ r ∈ A, ‖a r‖ ^ p * ‖y r n‖ ^ p) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  rw [enorm_eq_convexENorm, Tsirelson.convexENorm_rpow_eq_one]
  congr 1; ext n
  rw [finset_sum_apply]
  by_cases hex : ∃ r₀ ∈ A, n ∈ Finset.Icc (pMin r₀) (qMax r₀)
  · obtain ⟨r₀, hr₀A, hr₀n⟩ := hex
    have hother : ∀ r ∈ A, r ≠ r₀ → (a r • y r) n = 0 := fun r _ hrne ↦ by
      have hnot : n ∉ Finset.Icc (pMin r) (qMax r) :=
        Finset.disjoint_right.1 (disjoint_Icc_of_block hpq hrne) hr₀n
      simp [smul_apply, hy_supp r n hnot]
    have hpow_other : ∀ r ∈ A, r ≠ r₀ → ‖a r‖ ^ p * ‖y r n‖ ^ p = 0 := fun r _ hrne ↦ by
      have hnot : n ∉ Finset.Icc (pMin r) (qMax r) :=
        Finset.disjoint_right.1 (disjoint_Icc_of_block hpq hrne) hr₀n
      simp [hy_supp r n hnot, Real.zero_rpow hp0.ne']
    rw [Finset.sum_eq_single r₀ hother (fun h ↦ absurd hr₀A h),
      Finset.sum_eq_single r₀ hpow_other (fun h ↦ absurd hr₀A h)]
    simp [smul_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  · push Not at hex
    have hzero1 : ∑ r ∈ A, (a r • y r) n = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [smul_apply, hy_supp r n (hex r hr)]
    have hzero2 : ∑ r ∈ A, ‖a r‖ ^ p * ‖y r n‖ ^ p = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        simp [hy_supp r n (hex r hr), Real.zero_rpow hp0.ne']
    rw [hzero1, hzero2, norm_zero, Real.zero_rpow hp0.ne']

private lemma norm_finset_sum_basisVec_rpow_eq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ₑ ^ p =
      Tsirelson.tENorm (fun n ↦ ∑ r ∈ A, if n = pMin r then ‖a r‖ ^ p else 0) := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  rw [enorm_eq_convexENorm, Tsirelson.convexENorm_rpow_eq_one]
  congr 1; ext n
  rw [finset_sum_apply]
  by_cases hex : ∃ r₀ ∈ A, n = pMin r₀
  · obtain ⟨r₀, hr₀A, hr₀n⟩ := hex
    have hinj := (strictMono_pMin_of_block hpq).injective
    have h1 : ∀ r ∈ A, r ≠ r₀ → (a r • basisVec 𝕜 p (pMin r)) n = 0 := fun r _ hrne ↦ by
      have hne : n ≠ pMin r := fun h ↦ hrne (hinj (h.symm.trans hr₀n))
      simp [smul_apply, basisVec_apply, hne]
    have h2 : ∀ r ∈ A, r ≠ r₀ → (if n = pMin r then ‖a r‖ ^ p else 0) = 0 := fun r _ hrne ↦ by
      have hne : n ≠ pMin r := fun h ↦ hrne (hinj (h.symm.trans hr₀n))
      simp [hne]
    rw [Finset.sum_eq_single r₀ h1 (fun h ↦ absurd hr₀A h),
      Finset.sum_eq_single r₀ h2 (fun h ↦ absurd hr₀A h)]
    simp [smul_apply, basisVec_apply, hr₀n]
  · push Not at hex
    have hzero1 : ∑ r ∈ A, (a r • basisVec 𝕜 p (pMin r)) n = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [smul_apply, basisVec_apply, hex r hr]
    have hzero2 : ∑ r ∈ A, (if n = pMin r then ‖a r‖ ^ p else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [hex r hr]
    rw [hzero1, hzero2, norm_zero, Real.zero_rpow hp0.ne']

private lemma norm_sum_block_pos_lower {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → TsirelsonConvexified 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → y r n = 0)
    (A : Finset ℕ) (hApos : ∀ r ∈ A, r ≠ 0) (a : ℕ → 𝕜) :
    ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ ≤
      (6 : ℝ) ^ (1 / p) * ‖∑ r ∈ A, a r • y r‖ := by
  classical
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have hinj := (strictMono_pMin_of_block hpq).injective
  let s : Finset ℕ := A.image pMin
  have hs : ∀ k ∈ s, 1 ≤ k := fun k hk ↦ by
    obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.1 hk
    exact one_le_pMin_of_ne_zero hpq (hApos r hrA)
  let pick (k : ℕ) : ℕ := if h : ∃ r ∈ A, pMin r = k then h.choose else 0
  have hpick_spec {r : ℕ} (hrA : r ∈ A) : pick (pMin r) = r := by
    have hex : ∃ r' ∈ A, pMin r' = pMin r := ⟨r, hrA, rfl⟩
    simp only [pick, hex, ↓reduceDIte]
    exact hinj hex.choose_spec.2
  let v (k j : ℕ) : ℝ := ‖y (pick k) j‖ ^ p
  let c (k : ℕ) : ℝ := ‖a (pick k)‖ ^ p
  have hv_nn : ∀ k ∈ s, ∀ j, 0 ≤ v k j := fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hv_supp : ∀ k ∈ s, ∀ j, j < k → v k j = 0 := fun k hk j hj ↦ by
    obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.1 hk
    have hnot : j ∉ Finset.Icc (pMin r) (qMax r) := fun hmem ↦ by
      rw [Finset.mem_Icc] at hmem; omega
    simp [v, hpick_spec hrA, hy_supp r j hnot, Real.zero_rpow hp0.ne']
  have hv_norm : ∀ k ∈ s, 1 ≤ Tsirelson.modENorm (v k) := fun k hk ↦ by
    have h1 : (1 : ℝ≥0∞) = Tsirelson.tENorm (v k) := by
      rw [← ENNReal.ofReal_one]
      have hy1 : ‖y (pick k)‖ₑ ^ p = 1 := by
        rw [← ofReal_norm, hy_norm, ENNReal.ofReal_one, ENNReal.one_rpow]
      have hsingle := norm_finset_sum_block_rpow_eq hpq hy_supp {pick k} (fun _ ↦ 1)
      simpa [hy1, v] using hsingle
    rw [h1]
    exact Tsirelson.tENorm_le_modENorm (v k)
  have hc_nn : ∀ k, 0 ≤ c k := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hmaster := Tsirelson.tENorm_le_modENorm_sum_of_right_supported hs hv_nn hv_supp hv_norm hc_nn
  have hmod := Tsirelson.modENorm_le_six_mul_tENorm (fun j ↦ ∑ k ∈ s, c k * v k j)
  have hLHS_eq : Tsirelson.restrict s c =
      fun n ↦ ∑ r ∈ A, if n = pMin r then ‖a r‖ ^ p else 0 := by
    ext n
    simp only [Tsirelson.restrict_apply]
    by_cases hns : n ∈ s
    · obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.1 hns
      simp only [hns, ↓reduceIte, c, hpick_spec hrA]
      symm
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hrne
        have : pMin r ≠ pMin r' := fun h ↦ hrne (hinj h).symm
        simp [this]
      · intro h; exact absurd hrA h
    · simp only [hns, ↓reduceIte]
      symm
      exact Finset.sum_eq_zero fun r hrA ↦ by
        have : n ≠ pMin r := fun h ↦ hns (h ▸ Finset.mem_image_of_mem pMin hrA)
        simp [this]
  have hRHS_eq : (fun j ↦ ∑ k ∈ s, c k * v k j) =
      fun n ↦ ∑ r ∈ A, ‖a r‖ ^ p * ‖y r n‖ ^ p := by
    ext j
    simp only [s]
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun r hrA ↦ ?_
    simp [c, v, hpick_spec hrA]
  have henorm : ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ₑ ^ p ≤
      (6 : ℝ≥0∞) * ‖∑ r ∈ A, a r • y r‖ₑ ^ p := by
    rw [norm_finset_sum_basisVec_rpow_eq hpq A a, norm_finset_sum_block_rpow_eq hpq hy_supp A a,
      ← hLHS_eq, ← hRHS_eq]
    exact hmaster.trans hmod
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
    (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)) henorm
  rw [← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    toReal_eNorm, show ((6 : ℝ≥0∞).toReal) = (6 : ℝ) by norm_num] at hreal
  calc ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖
      = (‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (6 * ‖∑ r ∈ A, a r • y r‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hreal (by positivity)
    _ = (6 : ℝ) ^ (1 / p) * ‖∑ r ∈ A, a r • y r‖ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma norm_sum_block_pos_upper {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → TsirelsonConvexified 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → y r n = 0)
    (A : Finset ℕ) (hApos : ∀ r ∈ A, r ≠ 0) (a : ℕ → 𝕜) :
    ‖∑ r ∈ A, a r • y r‖ ≤
      (108 : ℝ) ^ (1 / p) * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ := by
  classical
  have hp1 : (1 : ℝ) ≤ p := Fact.out
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  by_cases hAne : A.Nonempty
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hAne.card_pos.ne'
    let e : Fin (m + 1) ≃o A := A.orderIsoOfFin hm
    let rseq (i : Fin (m + 1)) : ℕ := (e i).1
    let p' (i : Fin (m + 1)) : ℕ := pMin (rseq i)
    let q' (i : Fin (m + 1)) : ℕ := qMax (rseq i)
    have hrseq_mono : StrictMono rseq := e.strictMono
    have hp'_mono : StrictMono p' := (strictMono_pMin_of_block hpq).comp hrseq_mono
    have hq'_mono : StrictMono q' := (strictMono_qMax_of_block hpq).comp hrseq_mono
    have hp'1 : ∀ i, 1 ≤ p' i := fun i ↦ one_le_pMin_of_ne_zero hpq (hApos _ (e i).2)
    have hq'1 : ∀ i, 1 ≤ q' i := fun i ↦ (hp'1 i).trans (hpq (rseq i)).1
    let w (i : Fin (m + 1)) (n : ℕ) : ℝ := ‖a (rseq i)‖ ^ p * ‖y (rseq i) n‖ ^ p
    have hw_le (i : Fin (m + 1)) (n : ℕ) (hne : w i n ≠ 0) : n ≤ q' i := by
      by_contra hlt; push Not at hlt
      have hnot : n ∉ Finset.Icc (p' i) (q' i) := fun hmem ↦ by
        rw [Finset.mem_Icc] at hmem; omega
      exact hne (by simp [w, hy_supp (rseq i) n hnot, Real.zero_rpow hp0.ne'])
    have hw_gt {i j : Fin (m + 1)} (hij : i < j) (n : ℕ) (hne : w j n ≠ 0) : q' i < n := by
      have hyn : y (rseq j) n ≠ 0 := fun hy0 ↦ by
        simp [w, hy0, Real.zero_rpow hp0.ne'] at hne
      have hmem : n ∈ Finset.Icc (p' j) (q' j) := by
        by_contra hnot; exact hyn (hy_supp (rseq j) n hnot)
      have hqi_lt_pj : q' i < p' j :=
        lt_of_lt_of_le (hpq (rseq i)).2 ((strictMono_pMin_of_block hpq).monotone (hrseq_mono hij))
      exact lt_of_lt_of_le hqi_lt_pj (Finset.mem_Icc.1 hmem).1
    have hblock := Tsirelson.tENorm_block_sum_le hq'_mono hq'1 hw_le hw_gt
    have htNorm_w (i : Fin (m + 1)) : Tsirelson.tNorm (w i) = ‖a (rseq i)‖ ^ p := by
      have h1 : Tsirelson.tENorm (fun n ↦ ‖y (rseq i) n‖ ^ p) = 1 := by
        have hy1 : ‖y (rseq i)‖ₑ ^ p = 1 := by
          rw [← ofReal_norm, hy_norm, ENNReal.ofReal_one, ENNReal.one_rpow]
        have hsingle := norm_finset_sum_block_rpow_eq hpq hy_supp {rseq i} (fun _ ↦ 1)
        simpa [hy1] using hsingle.symm
      have hw_eq : w i = (‖a (rseq i)‖ ^ p) • (fun n ↦ ‖y (rseq i) n‖ ^ p) := rfl
      rw [hw_eq, Tsirelson.tNorm_smul, _root_.abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Tsirelson.tNorm_def, h1, ENNReal.toReal_one, mul_one]
    have hpull := Tsirelson.tENorm_universal_pullback_le hq'_mono hp'_mono (hq'1 0) (hp'1 0)
      (fun j ↦ (lt_of_lt_of_le (hpq (rseq j.castSucc)).2
        ((strictMono_pMin_of_block hpq).monotone (hrseq_mono j.castSucc_lt_succ))).le)
      (a := fun i ↦ ‖a (rseq i)‖ ^ p)
      (fun i ↦ Real.rpow_nonneg (norm_nonneg (a (rseq i))) p)
    have hsum_w : (fun n ↦ ∑ i : Fin (m + 1), w i n) =
        fun n ↦ ∑ r ∈ A, ‖a r‖ ^ p * ‖y r n‖ ^ p := by
      ext n
      rw [← Finset.sum_coe_sort A]
      exact Equiv.sum_comp e.toEquiv (fun x : A ↦ ‖a x.1‖ ^ p * ‖y x.1 n‖ ^ p)
    have hsum_q : (fun n ↦ ∑ i : Fin (m + 1), if n = q' i then Tsirelson.tNorm (w i) else 0) =
        fun n ↦ ∑ i : Fin (m + 1), if n = q' i then ‖a (rseq i)‖ ^ p else 0 := by
      ext n; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [htNorm_w i]
    have hsum_p : (fun n ↦ ∑ i : Fin (m + 1), if n = p' i then ‖a (rseq i)‖ ^ p else 0) =
        fun n ↦ ∑ r ∈ A, if n = pMin r then ‖a r‖ ^ p else 0 := by
      ext n
      rw [← Finset.sum_coe_sort A]
      exact Equiv.sum_comp e.toEquiv (fun x : A ↦ if n = pMin x.1 then ‖a x.1‖ ^ p else 0)
    have henorm : ‖∑ r ∈ A, a r • y r‖ₑ ^ p ≤
        (108 : ℝ≥0∞) * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ₑ ^ p := by
      rw [norm_finset_sum_block_rpow_eq hpq hy_supp A a, norm_finset_sum_basisVec_rpow_eq hpq A a,
        ← hsum_w, ← hsum_p]
      calc Tsirelson.tENorm (fun n ↦ ∑ i : Fin (m + 1), w i n)
          ≤ 36 * Tsirelson.tENorm
              (fun n ↦ ∑ i : Fin (m + 1), if n = q' i then Tsirelson.tNorm (w i) else 0) :=
            hblock
        _ = 36 * Tsirelson.tENorm
              (fun n ↦ ∑ i : Fin (m + 1), if n = q' i then ‖a (rseq i)‖ ^ p else 0) := by
            rw [hsum_q]
        _ ≤ 36 * (3 * Tsirelson.tENorm
              (fun n ↦ ∑ i : Fin (m + 1), if n = p' i then ‖a (rseq i)‖ ^ p else 0)) :=
            mul_le_mul_right hpull _
        _ = 108 * Tsirelson.tENorm
              (fun n ↦ ∑ i : Fin (m + 1), if n = p' i then ‖a (rseq i)‖ ^ p else 0) := by
            rw [← mul_assoc]; norm_num
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top)) henorm
    rw [← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      toReal_eNorm, show ((108 : ℝ≥0∞).toReal) = (108 : ℝ) by norm_num] at hreal
    calc ‖∑ r ∈ A, a r • y r‖
        = (‖∑ r ∈ A, a r • y r‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ ≤ (108 * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hreal (by positivity)
      _ = (108 : ℝ) ^ (1 / p) * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
              ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hAne]; simp

/-- **Casazza–Shura minimum-support finite-sum bounds (primal)**: every normalized block sequence
`y` in `TsirelsonConvexified 𝕜 p` supported on successive intervals `[pMin r, qMax r]` satisfies
uniform finite-sum norm bounds against `fun r ↦ basisVec 𝕜 p (pMin r)` depending only on `p`. -/
theorem norm_sum_block_minSupp_bounds {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → TsirelsonConvexified 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → y r n = 0)
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    (1 + (6 : ℝ) ^ (1 / p))⁻¹ * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ ≤
        ‖∑ r ∈ A, a r • y r‖ ∧
      ‖∑ r ∈ A, a r • y r‖ ≤
        (1 + (108 : ℝ) ^ (1 / p)) * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ := by
  classical
  have hc1_pos : (0 : ℝ) < 1 + (6 : ℝ) ^ (1 / p) := by positivity
  by_cases h0 : 0 ∈ A
  · let Apos := A.erase 0
    have hApos : ∀ r ∈ Apos, r ≠ 0 := fun r hr ↦ Finset.ne_of_mem_erase hr
    let x₀ : TsirelsonConvexified 𝕜 p := a 0 • y 0
    let xPos : TsirelsonConvexified 𝕜 p := ∑ r ∈ Apos, a r • y r
    let z₀ : TsirelsonConvexified 𝕜 p := a 0 • basisVec 𝕜 p (pMin 0)
    let zPos : TsirelsonConvexified 𝕜 p := ∑ r ∈ Apos, a r • basisVec 𝕜 p (pMin r)
    have hsum_x : ∑ r ∈ A, a r • y r = x₀ + xPos :=
      (Finset.add_sum_erase A (fun r ↦ a r • y r) h0).symm
    have hsum_z : ∑ r ∈ A, a r • basisVec 𝕜 p (pMin r) = z₀ + zPos :=
      (Finset.add_sum_erase A (fun r ↦ a r • basisVec 𝕜 p (pMin r)) h0).symm
    have hx₀_eq_z₀ : ‖x₀‖ = ‖z₀‖ := by simp [x₀, z₀, norm_smul, hy_norm 0]
    have hxDisj : ∀ n, x₀ n = 0 ∨ xPos n = 0 := fun n ↦ by
      by_cases hn : n ∈ Finset.Icc (pMin 0) (qMax 0)
      · right; rw [finset_sum_apply]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hnot : n ∉ Finset.Icc (pMin r) (qMax r) :=
          Finset.disjoint_left.1 (disjoint_Icc_of_block hpq (hApos r hr).symm) hn
        simp [smul_apply, hy_supp r n hnot]
      · left; simp [x₀, smul_apply, hy_supp 0 n hn]
    have hzDisj : ∀ n, z₀ n = 0 ∨ zPos n = 0 := fun n ↦ by
      by_cases hn : n = pMin 0
      · right; rw [finset_sum_apply]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : pMin 0 ≠ pMin r :=
          ((strictMono_pMin_of_block hpq) (Nat.pos_of_ne_zero (hApos r hr))).ne
        simp [smul_apply, basisVec_apply, hn, hne]
      · left; simp [z₀, smul_apply, basisVec_apply, hn]
    have hx₀_le : ‖x₀‖ ≤ ‖x₀ + xPos‖ := norm_le_norm_add_of_disjoint_coord x₀ xPos hxDisj
    have hxPos_le : ‖xPos‖ ≤ ‖x₀ + xPos‖ := by
      rw [add_comm]
      exact norm_le_norm_add_of_disjoint_coord xPos x₀ fun n ↦ (hxDisj n).symm
    have hz₀_le : ‖z₀‖ ≤ ‖z₀ + zPos‖ := norm_le_norm_add_of_disjoint_coord z₀ zPos hzDisj
    have hzPos_le : ‖zPos‖ ≤ ‖z₀ + zPos‖ := by
      rw [add_comm]
      exact norm_le_norm_add_of_disjoint_coord zPos z₀ fun n ↦ (hzDisj n).symm
    have hlowPos := norm_sum_block_pos_lower hpq hy_norm hy_supp Apos hApos a
    have hupPos := norm_sum_block_pos_upper hpq hy_norm hy_supp Apos hApos a
    rw [hsum_x, hsum_z]
    constructor
    · rw [inv_mul_le_iff₀ hc1_pos]
      calc ‖z₀ + zPos‖
          ≤ ‖z₀‖ + ‖zPos‖ := norm_add_le z₀ zPos
        _ = ‖x₀‖ + ‖zPos‖ := by rw [hx₀_eq_z₀]
        _ ≤ ‖x₀ + xPos‖ + (6 : ℝ) ^ (1 / p) * ‖xPos‖ := add_le_add hx₀_le hlowPos
        _ ≤ ‖x₀ + xPos‖ + (6 : ℝ) ^ (1 / p) * ‖x₀ + xPos‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hxPos_le (by positivity))
        _ = (1 + (6 : ℝ) ^ (1 / p)) * ‖x₀ + xPos‖ := by ring
    · calc ‖x₀ + xPos‖
          ≤ ‖x₀‖ + ‖xPos‖ := norm_add_le x₀ xPos
        _ = ‖z₀‖ + ‖xPos‖ := by rw [hx₀_eq_z₀]
        _ ≤ ‖z₀ + zPos‖ + (108 : ℝ) ^ (1 / p) * ‖zPos‖ := add_le_add hz₀_le hupPos
        _ ≤ ‖z₀ + zPos‖ + (108 : ℝ) ^ (1 / p) * ‖z₀ + zPos‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hzPos_le (by positivity))
        _ = (1 + (108 : ℝ) ^ (1 / p)) * ‖z₀ + zPos‖ := by ring
  · have hApos : ∀ r ∈ A, r ≠ 0 := fun r hr h ↦ h0 (h ▸ hr)
    have hlow := norm_sum_block_pos_lower hpq hy_norm hy_supp A hApos a
    have hup := norm_sum_block_pos_upper hpq hy_norm hy_supp A hApos a
    constructor
    · rw [inv_mul_le_iff₀ hc1_pos]
      exact hlow.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _))
    · exact hup.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _))

/-- **Casazza–Shura minimum-support equivalence (primal)**: every normalized block sequence `y` in
`TsirelsonConvexified 𝕜 p` supported on successive intervals `[pMin r, qMax r]` is equivalent to
the canonical subsequence `fun r ↦ basisVec 𝕜 p (pMin r)`. -/
theorem areEquivalentSeq_basisVec_of_block {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {y : ℕ → TsirelsonConvexified 𝕜 p} (hy_norm : ∀ r, ‖y r‖ = 1)
    (hy_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → y r n = 0) :
    NormedSpace.AreEquivalentSeq 𝕜 y (fun r ↦ basisVec 𝕜 p (pMin r)) := by
  refine NormedSpace.areEquivalentSeq_iff_exists_norm_sum_bounds.2 ?_
  have hc1_pos : (0 : ℝ) < 1 + (6 : ℝ) ^ (1 / p) := by positivity
  have hc2_pos : (0 : ℝ) < 1 + (108 : ℝ) ^ (1 / p) := by positivity
  refine ⟨(1 + (108 : ℝ) ^ (1 / p))⁻¹, inv_pos.mpr hc2_pos,
    1 + (6 : ℝ) ^ (1 / p), hc1_pos, fun A a ↦ ?_⟩
  have h := norm_sum_block_minSupp_bounds hpq hy_norm hy_supp A a
  constructor
  · rw [inv_mul_le_iff₀ hc2_pos]; exact h.2
  · rw [← inv_mul_le_iff₀ hc1_pos]; exact h.1

end PrimalMinSupp

section DualMinSupp

/-- Every bounded linear functional `z : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)` supported on
`I` (`∀ n ∉ I, z (basisVec 𝕜 p n) = 0`) factors through the finite coordinate projection onto
`I`: `z ((unconditionalBasis 𝕜 p).proj I x) = z x`. -/
theorem dual_block_eq_comp_proj {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (z : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)) (I : Finset ℕ)
    (hz : ∀ n, n ∉ I → z (basisVec 𝕜 p n) = 0) (x : TsirelsonConvexified 𝕜 p) :
    z ((unconditionalBasis 𝕜 p).proj I x) = z x := by
  have hexp : HasSum (fun n ↦ coordCLM 𝕜 p n x • basisVec 𝕜 p n) x := by
    simpa only [unconditionalBasis_coord, unconditionalBasis_apply] using
      (unconditionalBasis 𝕜 p).expansion x
  have hmap : HasSum (fun n ↦ z (coordCLM 𝕜 p n x • basisVec 𝕜 p n)) (z x) :=
    hexp.map z z.continuous
  have hfin : HasSum (fun n ↦ z (coordCLM 𝕜 p n x • basisVec 𝕜 p n))
      (∑ n ∈ I, z (coordCLM 𝕜 p n x • basisVec 𝕜 p n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [map_smul, hz n hn, smul_zero]
  rw [GeneralSchauderBasis.proj_apply, map_sum]
  simpa only [unconditionalBasis_coord, unconditionalBasis_apply] using hfin.unique hmap

private noncomputable def dualUnitPhase {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  if z = 0 then 1 else ((‖z‖ : ℝ) : 𝕜) / z

private lemma norm_dualUnitPhase {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖dualUnitPhase z‖ = 1 := by
  unfold dualUnitPhase
  split_ifs with h
  · simp
  · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.2 h)]

private lemma dualUnitPhase_mul_eq_norm {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    dualUnitPhase z * z = (‖z‖ : 𝕜) := by
  unfold dualUnitPhase
  split_ifs with h
  · simp [h]
  · rw [div_mul_cancel₀ _ h]

private lemma exists_supported_unit_dual_pair {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    (z : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)) (hz_norm : ‖z‖ = 1) (I : Finset ℕ)
    (hz_supp : ∀ n, n ∉ I → z (basisVec 𝕜 p n) = 0) :
    ∃ y : TsirelsonConvexified 𝕜 p,
      ‖y‖ = 1 ∧ (∀ n, n ∉ I → y n = 0) ∧ ∃ α : ℝ, 1 / 2 < α ∧ z y = (α : 𝕜) := by
  have hex : ∃ u : TsirelsonConvexified 𝕜 p, ‖u‖ ≤ 1 ∧ 1 / 2 < ‖z u‖ := by
    by_contra hno
    push Not at hno
    have hle : ‖z‖ ≤ 1 / 2 :=
      ContinuousLinearMap.opNorm_le_bound z (by norm_num) fun x ↦ by
        by_cases hx : x = 0
        · simp [hx]
        · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
          have hu := hno (((‖x‖ : ℝ) : 𝕜)⁻¹ • x) (by
            rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hxpos,
              inv_mul_cancel₀ hxpos.ne'])
          rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hxpos,
            inv_mul_le_iff₀ hxpos] at hu
          linarith
    linarith [hz_norm]
  obtain ⟨u, hu_le, hu⟩ := hex
  let P : TsirelsonConvexified 𝕜 p →L[𝕜] TsirelsonConvexified 𝕜 p :=
    (unconditionalBasis 𝕜 p).proj I
  let v : TsirelsonConvexified 𝕜 p := P u
  have hv_le : ‖v‖ ≤ 1 := by
    calc ‖P u‖ ≤ ‖P‖ * ‖u‖ := P.le_opNorm u
      _ ≤ 1 * 1 := mul_le_mul (norm_unconditionalBasis_proj_le 𝕜 p I) hu_le
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hzv : 1 / 2 < ‖z v‖ := by
    rwa [show z v = z u from dual_block_eq_comp_proj z I hz_supp u]
  have hv_pos : 0 < ‖v‖ := by
    by_contra hle
    have hv0 : v = 0 := norm_le_zero_iff.1 (not_lt.1 hle)
    rw [hv0, map_zero, norm_zero] at hzv; linarith
  let w : 𝕜 := z v
  let rot : 𝕜 := dualUnitPhase w * (((‖v‖ : ℝ) : 𝕜)⁻¹)
  let y : TsirelsonConvexified 𝕜 p := rot • v
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, norm_mul, norm_dualUnitPhase, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hv_pos, one_mul, inv_mul_cancel₀ hv_pos.ne']
  have hy_supp : ∀ n, n ∉ I → y n = 0 := fun n hn ↦ by
    simp only [y, smul_apply, v, P, unconditionalBasis_proj_apply, Tsirelson.restrict_apply, hn,
      ↓reduceIte, mul_zero]
  have hzy : z y = (‖v‖⁻¹ * ‖w‖ : ℝ) := by
    rw [show y = rot • v from rfl, map_smul, smul_eq_mul,
      show rot * z v = (((‖v‖ : ℝ) : 𝕜)⁻¹) * (dualUnitPhase w * w) by dsimp [rot, w]; ring,
      dualUnitPhase_mul_eq_norm]
    push_cast; rfl
  have hα : 1 / 2 < ‖v‖⁻¹ * ‖w‖ := by
    calc (1 / 2 : ℝ) < ‖w‖ := hzv
      _ = 1 * ‖w‖ := (one_mul _).symm
      _ ≤ ‖v‖⁻¹ * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((one_le_inv₀ hv_pos).2 hv_le) (norm_nonneg _)
  exact ⟨y, hy_norm, hy_supp, ‖v‖⁻¹ * ‖w‖, hα, hzy⟩

private lemma norm_sum_dual_block_minSupp_lower {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {z : ℕ → StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)} (hz_norm : ∀ r, ‖z r‖ = 1)
    (hz_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → z r (basisVec 𝕜 p n) = 0)
    (A : Finset ℕ) (c : ℕ → 𝕜) :
    (2 * (1 + (108 : ℝ) ^ (1 / p)))⁻¹ * ‖∑ r ∈ A, c r • coordCLM 𝕜 p (pMin r)‖ ≤
      ‖∑ r ∈ A, c r • z r‖ := by
  classical
  let F : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) := ∑ r ∈ A, c r • z r
  let G : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) := ∑ r ∈ A, c r • coordCLM 𝕜 p (pMin r)
  let I : ℕ → Finset ℕ := fun r ↦ Finset.Icc (pMin r) (qMax r)
  have hlow_coeff : 0 < 2 * (1 + (108 : ℝ) ^ (1 / p)) := by positivity
  have hpair : ∀ r : ℕ, ∃ y : TsirelsonConvexified 𝕜 p,
      ‖y‖ = 1 ∧ (∀ n, n ∉ I r → y n = 0) ∧ ∃ α : ℝ, 1 / 2 < α ∧ z r y = (α : 𝕜) :=
    fun r ↦ exists_supported_unit_dual_pair (z r) (hz_norm r) (I r) (hz_supp r)
  choose y hy_norm hy_supp hα using hpair
  choose α hα_gt hzy using hα
  have hlow : ‖G‖ ≤ 2 * (1 + (108 : ℝ) ^ (1 / p)) * ‖F‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    let a (r : ℕ) : 𝕜 := u (pMin r) / (α r : 𝕜)
    let v : TsirelsonConvexified 𝕜 p := ∑ r ∈ A, a r • y r
    have hz_y (r s : ℕ) : z r (y s) = if r = s then (α r : 𝕜) else 0 := by
      split_ifs with hrs
      · subst hrs; exact hzy r
      · rw [← dual_block_eq_comp_proj (z r) (I r) (hz_supp r) (y s)]
        have hy0 : (unconditionalBasis 𝕜 p).proj (I r) (y s) = 0 := by
          ext n
          rw [unconditionalBasis_proj_apply, Tsirelson.restrict_apply]
          split_ifs with hn
          · exact hy_supp s n (Finset.disjoint_left.1 (disjoint_Icc_of_block hpq hrs) hn)
          · rfl
        rw [hy0, map_zero]
    have hFv_eq : F v = G u := by
      simp only [F, G, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
        coordCLM_apply]
      refine Finset.sum_congr rfl fun r hrA ↦ ?_
      have hzv : z r v = u (pMin r) := by
        dsimp only [v]
        rw [map_sum]
        simp_rw [map_smul, smul_eq_mul, hz_y r]
        rw [Finset.sum_eq_single r]
        · have hα0 : (α r : 𝕜) ≠ 0 := mod_cast (show α r ≠ 0 by linarith [hα_gt r])
          simp only [↓reduceIte, a, div_mul_cancel₀ _ hα0]
        · intro s _ hsne; simp [Ne.symm hsne]
        · intro hr; exact absurd hrA hr
      rw [hzv]
    have hv_bound :
        ‖v‖ ≤ (1 + (108 : ℝ) ^ (1 / p)) * ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ :=
      (norm_sum_block_minSupp_bounds hpq hy_norm hy_supp A a).2
    have ha_coord : ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ ≤ 2 * ‖u‖ := by
      have hcoord : ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖ ≤ ‖(2 : 𝕜) • u‖ :=
        norm_le_of_norm_coord_le fun n ↦ by
          rw [finset_sum_apply, smul_apply]
          by_cases hex : ∃ r₀ ∈ A, n = pMin r₀
          · obtain ⟨r₀, hr₀A, hr₀n⟩ := hex
            have hinj := (strictMono_pMin_of_block hpq).injective
            have hα_pos : 0 < α r₀ := by linarith [hα_gt r₀]
            have hinv : (α r₀)⁻¹ ≤ 2 := by
              rw [← one_div, div_le_iff₀ hα_pos]; linarith [hα_gt r₀]
            rw [Finset.sum_eq_single r₀]
            · rw [hr₀n]
              simp only [smul_apply, basisVec_apply, Pi.single_apply, ↓reduceIte, mul_one,
                a, norm_div, RCLike.norm_ofReal, abs_of_pos hα_pos, norm_mul, RCLike.norm_ofNat]
              rw [div_eq_mul_inv, mul_comm ‖u (pMin r₀)‖ _]
              exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
            · intro r _ hrne
              have hne : n ≠ pMin r := fun h ↦ hrne (hinj (h.symm.trans hr₀n))
              simp [smul_apply, basisVec_apply, hne]
            · intro h; exact absurd hr₀A h
          · push Not at hex
            have hzero : ∑ r ∈ A, (a r • basisVec 𝕜 p (pMin r)) n = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by simp [smul_apply, basisVec_apply, hex r hr]
            rw [hzero, norm_zero]
            exact norm_nonneg _
      calc ‖∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)‖
          ≤ ‖(2 : 𝕜) • u‖ := hcoord
        _ = 2 * ‖u‖ := by rw [norm_smul, RCLike.norm_ofNat]
    calc ‖G u‖ = ‖F v‖ := by rw [hFv_eq]
      _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
      _ ≤ ‖F‖ * ((1 + (108 : ℝ) ^ (1 / p)) * (2 * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (hv_bound.trans (mul_le_mul_of_nonneg_left ha_coord (by positivity))) (norm_nonneg F)
      _ = 2 * (1 + (108 : ℝ) ^ (1 / p)) * ‖F‖ * ‖u‖ := by ring
  rwa [inv_mul_le_iff₀ hlow_coeff]

private lemma norm_sum_dual_block_minSupp_upper {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {z : ℕ → StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)} (hz_norm : ∀ r, ‖z r‖ = 1)
    (hz_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → z r (basisVec 𝕜 p n) = 0)
    (A : Finset ℕ) (c : ℕ → 𝕜) :
    ‖∑ r ∈ A, c r • z r‖ ≤ (1 + (6 : ℝ) ^ (1 / p)) * ‖∑ r ∈ A, c r • coordCLM 𝕜 p (pMin r)‖ := by
  classical
  let F : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) := ∑ r ∈ A, c r • z r
  let G : StrongDual 𝕜 (TsirelsonConvexified 𝕜 p) := ∑ r ∈ A, c r • coordCLM 𝕜 p (pMin r)
  let I : ℕ → Finset ℕ := fun r ↦ Finset.Icc (pMin r) (qMax r)
  let P : ℕ → TsirelsonConvexified 𝕜 p →L[𝕜] TsirelsonConvexified 𝕜 p :=
    fun r ↦ (unconditionalBasis 𝕜 p).proj (I r)
  have hup_coeff : 0 ≤ 1 + (6 : ℝ) ^ (1 / p) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hup_coeff (norm_nonneg G)) fun x ↦ ?_
  let xr : ℕ → TsirelsonConvexified 𝕜 p := fun r ↦ P r x
  have hxr_apply (r m : ℕ) : xr r m = Tsirelson.restrict (I r) x m := by
    dsimp only [xr, P]; exact unconditionalBasis_proj_apply 𝕜 p (I r) x m
  let yr : ℕ → TsirelsonConvexified 𝕜 p := fun r ↦
    if hx : xr r = 0 then basisVec 𝕜 p (pMin r) else (((‖xr r‖ : ℝ) : 𝕜)⁻¹) • xr r
  have hyr_norm (r : ℕ) : ‖yr r‖ = 1 := by
    dsimp only [yr]; split_ifs with hx
    · simp
    · have hpos : 0 < ‖xr r‖ := norm_pos_iff.2 hx
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hyr_supp (r n : ℕ) (hn : n ∉ I r) : yr r n = 0 := by
    dsimp only [yr]; split_ifs with hx
    · have hnot : n ≠ pMin r := fun h ↦ hn (h ▸ Finset.left_mem_Icc.2 (hpq r).1)
      simp [basisVec_apply, hnot]
    · rw [smul_apply, hxr_apply r n, Tsirelson.restrict_apply]
      simp only [hn, ↓reduceIte, mul_zero]
  let a (r : ℕ) : 𝕜 := dualUnitPhase (c r) * (‖xr r‖ : 𝕜)
  let w : TsirelsonConvexified 𝕜 p := ∑ r ∈ A, a r • basisVec 𝕜 p (pMin r)
  have hGw : G w = (∑ r ∈ A, ‖c r‖ * ‖xr r‖ : ℝ) := by
    rw [show G w = ∑ r ∈ A, c r * w (pMin r) by
      simp only [G, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
        coordCLM_apply]]
    push_cast
    refine Finset.sum_congr rfl fun r hrA ↦ ?_
    have hw_r : w (pMin r) = a r := by
      simp only [w, finset_sum_apply, smul_apply, basisVec_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsne
        have hne : pMin r ≠ pMin s := ((strictMono_pMin_of_block hpq).injective.ne hsne).symm
        simp [hne]
      · intro hr; exact absurd hrA hr
    rw [hw_r, show c r * a r = (dualUnitPhase (c r) * c r) * (‖xr r‖ : 𝕜) by dsimp [a]; ring,
      dualUnitPhase_mul_eq_norm]
  have hsum_ay_norm : ‖∑ r ∈ A, a r • yr r‖ ≤ ‖x‖ := by
    refine norm_le_of_norm_coord_le fun n ↦ ?_
    rw [finset_sum_apply]
    by_cases hex : ∃ r₀ ∈ A, n ∈ I r₀
    · obtain ⟨r₀, hr₀A, hr₀n⟩ := hex
      have hother : ∀ r ∈ A, r ≠ r₀ → (a r • yr r) n = 0 := fun r _ hrne ↦ by
        have hnot : n ∉ I r := Finset.disjoint_right.1 (disjoint_Icc_of_block hpq hrne) hr₀n
        simp [smul_apply, hyr_supp r n hnot]
      rw [Finset.sum_eq_single r₀ hother (fun h ↦ absurd hr₀A h)]
      by_cases hx0 : xr r₀ = 0
      · simp [a, hx0]
      · have hpos : 0 < ‖xr r₀‖ := norm_pos_iff.2 hx0
        have hmul : a r₀ * yr r₀ n = dualUnitPhase (c r₀) * xr r₀ n := by
          simp only [a, yr, hx0, ↓reduceDIte, smul_apply]
          have h1 : (‖xr r₀‖ : 𝕜) * (((‖xr r₀‖ : ℝ) : 𝕜)⁻¹) = 1 :=
            mul_inv_cancel₀ (mod_cast hpos.ne')
          calc dualUnitPhase (c r₀) * (‖xr r₀‖ : 𝕜) * ((((‖xr r₀‖ : ℝ) : 𝕜)⁻¹) * xr r₀ n)
              = dualUnitPhase (c r₀) * ((‖xr r₀‖ : 𝕜) * (((‖xr r₀‖ : ℝ) : 𝕜)⁻¹)) * xr r₀ n := by
                  ring
            _ = dualUnitPhase (c r₀) * xr r₀ n := by rw [h1, mul_one]
        rw [smul_apply, hmul, norm_mul, norm_dualUnitPhase, one_mul,
          hxr_apply r₀ n, Tsirelson.restrict_apply]
        simp only [hr₀n, ↓reduceIte, le_rfl]
    · push Not at hex
      have hzero : ∑ r ∈ A, (a r • yr r) n = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by simp [smul_apply, hyr_supp r n (hex r hr)]
      rw [hzero, norm_zero]
      exact norm_nonneg _
  have hw_norm : ‖w‖ ≤ (1 + (6 : ℝ) ^ (1 / p)) * ‖x‖ := by
    have hmin := (norm_sum_block_minSupp_bounds hpq hyr_norm hyr_supp A a).1
    rw [inv_mul_le_iff₀ (by positivity)] at hmin
    exact hmin.trans (mul_le_mul_of_nonneg_left hsum_ay_norm hup_coeff)
  have hFx_le : ‖F x‖ ≤ ∑ r ∈ A, ‖c r‖ * ‖xr r‖ := by
    simp only [F, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul, ← dual_block_eq_comp_proj (z r) (I r) (hz_supp r) x]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact ((z r).le_opNorm (xr r)).trans (by rw [hz_norm r, one_mul])
  calc ‖F x‖ ≤ ∑ r ∈ A, ‖c r‖ * ‖xr r‖ := hFx_le
    _ = ‖G w‖ := by
        rw [hGw, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun r _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ ‖G‖ * ‖w‖ := G.le_opNorm w
    _ ≤ ‖G‖ * ((1 + (6 : ℝ) ^ (1 / p)) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hw_norm (norm_nonneg G)
    _ = (1 + (6 : ℝ) ^ (1 / p)) * ‖G‖ * ‖x‖ := by ring

/-- **Casazza–Shura minimum-support finite-sum bounds (dual)**: every normalized block sequence
`z` in `StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)` supported on successive intervals
`[pMin r, qMax r]` satisfies uniform finite-sum norm bounds against
`fun r ↦ coordCLM 𝕜 p (pMin r)` depending only on `p`. -/
theorem norm_sum_dual_block_minSupp_bounds {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {z : ℕ → StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)} (hz_norm : ∀ r, ‖z r‖ = 1)
    (hz_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → z r (basisVec 𝕜 p n) = 0)
    (A : Finset ℕ) (c : ℕ → 𝕜) :
    (2 * (1 + (108 : ℝ) ^ (1 / p)))⁻¹ * ‖∑ r ∈ A, c r • coordCLM 𝕜 p (pMin r)‖ ≤
        ‖∑ r ∈ A, c r • z r‖ ∧
      ‖∑ r ∈ A, c r • z r‖ ≤
        (1 + (6 : ℝ) ^ (1 / p)) * ‖∑ r ∈ A, c r • coordCLM 𝕜 p (pMin r)‖ :=
  ⟨norm_sum_dual_block_minSupp_lower hpq hz_norm hz_supp A c,
    norm_sum_dual_block_minSupp_upper hpq hz_norm hz_supp A c⟩

/-- **Casazza–Shura minimum-support equivalence (dual of `TsirelsonConvexified 𝕜 p`)**:
every normalized block sequence `z` in `StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)` supported on
successive intervals `[pMin r, qMax r]` is equivalent to `fun r ↦ coordCLM 𝕜 p (pMin r)`. -/
theorem areEquivalentSeq_coordCLM_of_block {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} [Fact (1 ≤ p)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {z : ℕ → StrongDual 𝕜 (TsirelsonConvexified 𝕜 p)} (hz_norm : ∀ r, ‖z r‖ = 1)
    (hz_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) → z r (basisVec 𝕜 p n) = 0) :
    NormedSpace.AreEquivalentSeq 𝕜 z (fun r ↦ coordCLM 𝕜 p (pMin r)) := by
  refine NormedSpace.areEquivalentSeq_iff_exists_norm_sum_bounds.2 ?_
  have hc1_pos : (0 : ℝ) < 2 * (1 + (108 : ℝ) ^ (1 / p)) := by positivity
  have hc2_pos : (0 : ℝ) < 1 + (6 : ℝ) ^ (1 / p) := by positivity
  refine ⟨(1 + (6 : ℝ) ^ (1 / p))⁻¹, inv_pos.mpr hc2_pos,
    2 * (1 + (108 : ℝ) ^ (1 / p)), hc1_pos, fun A c ↦ ?_⟩
  have h := norm_sum_dual_block_minSupp_bounds hpq hz_norm hz_supp A c
  constructor
  · rw [inv_mul_le_iff₀ hc2_pos]; exact h.2
  · rw [← inv_mul_le_iff₀ hc1_pos]; exact h.1

end DualMinSupp

end TsirelsonConvexified

namespace TsirelsonDual

/-- Evaluating the `n`-th coordinate functional of `TsirelsonDual.unconditionalBasis 𝕜 s` on
`f : TsirelsonDual 𝕜 s` returns `f (TsirelsonConvexified.basisVec 𝕜 (conjExp s) n)`. -/
@[simp]
theorem unconditionalBasis_coord_apply {𝕜 : Type*} [RCLike 𝕜] {s : ℝ≥0∞} [Fact (1 < s)]
    (f : TsirelsonDual 𝕜 s) (n : ℕ) :
    (unconditionalBasis 𝕜 s).coord n f =
      f (TsirelsonConvexified.basisVec 𝕜 (conjExp s) n) := by
  let e : TsirelsonDual 𝕜 s →L[𝕜] 𝕜 :=
    ContinuousLinearMap.apply 𝕜 𝕜 (TsirelsonConvexified.basisVec 𝕜 (conjExp s) n)
  have hmap : HasSum (fun i ↦ e ((unconditionalBasis 𝕜 s).coord i f •
      (unconditionalBasis 𝕜 s) i)) (e f) :=
    ((unconditionalBasis 𝕜 s).expansion f).map e e.continuous
  have hsum : HasSum (fun i ↦ if i = n then (unconditionalBasis 𝕜 s).coord n f else 0) (e f) := by
    refine hmap.congr_fun fun i ↦ ?_
    classical
    simp only [e, ContinuousLinearMap.apply_apply, map_smul, unconditionalBasis_apply,
      TsirelsonConvexified.coordCLM_apply, TsirelsonConvexified.basisVec_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases hin : i = n <;> simp [hin]
  exact (hsum.unique (hasSum_ite_eq n ((unconditionalBasis 𝕜 s).coord n f))).symm

/-- **Casazza–Shura minimum-support equivalence in `TsirelsonDual 𝕜 s`**: every normalized
block sequence `z` of the canonical basis of `TsirelsonDual 𝕜 s` (`1 < s ≤ ∞`) supported on
successive intervals `[pMin r, qMax r]` is equivalent to the minimum-support subsequence
`fun r ↦ unconditionalBasis 𝕜 s (pMin r)`. -/
theorem areEquivalentSeq_of_block {𝕜 : Type*} [RCLike 𝕜] {s : ℝ≥0∞} [Fact (1 < s)]
    {pMin qMax : ℕ → ℕ} (hpq : ∀ r : ℕ, pMin r ≤ qMax r ∧ qMax r < pMin (r + 1))
    {z : ℕ → TsirelsonDual 𝕜 s} (hz_norm : ∀ r, ‖z r‖ = 1)
    (hz_supp : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) →
      (unconditionalBasis 𝕜 s).coord n (z r) = 0) :
    NormedSpace.AreEquivalentSeq 𝕜 z (fun r ↦ unconditionalBasis 𝕜 s (pMin r)) := by
  have hz_supp' : ∀ r n, n ∉ Finset.Icc (pMin r) (qMax r) →
      z r (TsirelsonConvexified.basisVec 𝕜 (conjExp s) n) = 0 := fun r n hn ↦ by
    simpa [unconditionalBasis_coord_apply] using hz_supp r n hn
  simpa [unconditionalBasis_apply] using
    TsirelsonConvexified.areEquivalentSeq_coordCLM_of_block (𝕜 := 𝕜) (p := conjExp s)
      hpq hz_norm hz_supp'

scoped instance instFactOneLtTopENNReal : Fact ((1 : ℝ≥0∞) < ⊤) := ⟨ENNReal.one_lt_top⟩

/-- Canonical topological `𝕜`-linear isomorphism identifying `TsirelsonDual 𝕜 ⊤` with
`StrongDual 𝕜 (TsirelsonSpace 𝕜)`. -/
def topEquivStrongDual (𝕜 : Type*) [RCLike 𝕜] :
    TsirelsonDual 𝕜 ⊤ ≃L[𝕜] StrongDual 𝕜 (TsirelsonSpace 𝕜) :=
  let e : TsirelsonSpace 𝕜 ≃ₗᵢ[𝕜] TsirelsonConvexified 𝕜 (conjExp ⊤) :=
    (TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_top).symm
  let eSymm : TsirelsonConvexified 𝕜 (conjExp ⊤) ≃ₗᵢ[𝕜] TsirelsonSpace 𝕜 :=
    TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_top
  let toCLM : TsirelsonDual 𝕜 ⊤ →L[𝕜] StrongDual 𝕜 (TsirelsonSpace 𝕜) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.comp e.toContinuousLinearEquiv.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext x; simp
        map_smul' := fun _ _ ↦ by ext x; simp }
      1 (fun f ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
        exact (f.le_opNorm (e x)).trans_eq (by rw [e.norm_map]))
  let invCLM : StrongDual 𝕜 (TsirelsonSpace 𝕜) →L[𝕜] TsirelsonDual 𝕜 ⊤ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ g.comp eSymm.toContinuousLinearEquiv.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext y; simp
        map_smul' := fun _ _ ↦ by ext y; simp }
      1 (fun g ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun y ↦ ?_
        exact (g.le_opNorm (eSymm y)).trans_eq (by rw [eSymm.norm_map]))
  ContinuousLinearEquiv.equivOfInverse toCLM invCLM
    (fun f ↦ by ext y; simp [toCLM, invCLM, e, eSymm])
    (fun g ↦ by ext x; simp [toCLM, invCLM, e, eSymm])

@[simp]
theorem topEquivStrongDual_apply (𝕜 : Type*) [RCLike 𝕜] (f : TsirelsonDual 𝕜 ⊤)
    (x : TsirelsonSpace 𝕜) :
    topEquivStrongDual 𝕜 f x =
      f ((TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_top).symm x) := rfl

@[simp]
theorem topEquivStrongDual_symm_apply (𝕜 : Type*) [RCLike 𝕜]
    (g : StrongDual 𝕜 (TsirelsonSpace 𝕜)) (y : TsirelsonConvexified 𝕜 (conjExp ⊤)) :
    (topEquivStrongDual 𝕜).symm g y =
      g (TsirelsonConvexified.castExpEquiv (𝕜 := 𝕜) conjExp_top y) := rfl

theorem topEquivStrongDual_unconditionalBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    topEquivStrongDual 𝕜 (unconditionalBasis 𝕜 ⊤ n) =
      TsirelsonConvexified.coordCLM 𝕜 1 n := by
  ext x
  rw [topEquivStrongDual_apply, unconditionalBasis_apply]
  simp

end TsirelsonDual
