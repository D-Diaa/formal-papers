/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteGrandMaximal

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DyadicMaximal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Discrete Dyadic Whitney Decomposition and Smooth Partition of Unity on `ℤ^n`

Superlevel sets of the discrete grand maximal function, dyadic Whitney cube decompositions on
`ℤ^n` with non-unit minimum interior scale `2^{r_min} ≥ s + 1`, and `C^{s+1}` smooth partitions
of unity with uniform rescaled derivative bounds, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Superlevel sets and layer-cake sum**: finiteness of `gmOmegaFin`, monotonicity in scale,
   eventual emptiness above `K_max`, and the `ℓ^p` superlevel estimate
   `∑_{k ∈ ℤ} 2^{kp} |Ω_k| ≲_p ∑_{j ∈ ℤ^n} (M_s^* b(j))^p`.
2. **Discrete dyadic Whitney decomposition**: finite disjoint dyadic partition `whitneyCubes` of
   `Ω`, anchors outside `Ω`, open neighborhoods `whitneyVBox`, dyadic level comparison, and bounded
   neighbor cardinality.
3. **Smooth bump partition of unity**: smooth `C^{s+1}` partition of unity `whitneyEta` adapted to
   `whitneyCubes` with uniform rescaled derivative bounds.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.gmOmegaFin`,
  `PaperLib.BozaCarroDiscreteHardy.rMin`,
  `PaperLib.BozaCarroDiscreteHardy.dilCube`,
  `PaperLib.BozaCarroDiscreteHardy.dyadicCorner`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyCubes`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyCube`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyStar`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyCenter`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyVBox`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyEta`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.gmOmegaFin_mono`,
  `PaperLib.BozaCarroDiscreteHardy.exists_gmMaxScale`,
  `PaperLib.BozaCarroDiscreteHardy.tsum_zpow_card_gmOmegaFin_le`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyCubes_partition`,
  `PaperLib.BozaCarroDiscreteHardy.whitney_anchor`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyVBox_scale_le`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyVBox_neighbor_card_le`,
  `PaperLib.BozaCarroDiscreteHardy.sum_whitneyEta_eq_one`,
  `PaperLib.BozaCarroDiscreteHardy.whitneyEta_ge_of_mem_cube`,
  `PaperLib.BozaCarroDiscreteHardy.exists_whitneyEta_rescaled_deriv_bound`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal ContDiff Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Superlevel Sets and Layer-Cake Sum -/

section SuperlevelSets

private lemma gmOmegaSet_finite {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ) :
    {j : Fin n → ℤ |
      ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm n s b j}.Finite := by
  let t := ENNReal.ofReal ((2 : ℝ) ^ k) ^ p
  have ht_pos : 0 < t := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
    ENNReal.ofReal_ne_top
  have ht_top : t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp₀.le ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) / t).toReal
  by_contra hinf; obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hle : (F.card : ℝ≥0∞) * t ≤ ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun j hj ↦
      ENNReal.rpow_le_rpow (hF_sub hj).le hp₀.le).trans (sum_le_tsum F)
  have hle_div :
      (N : ℝ≥0∞) ≤ (∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p) / t := by
    rw [← hF_card]; exact (ENNReal.le_div_iff_mul_le (Or.inl ht_pos.ne') (Or.inl ht_top)).mpr hle
  have hN_le := ENNReal.toReal_mono (ENNReal.div_ne_top hb.ne ht_pos.ne') hle_div
  rw [ENNReal.toReal_natCast] at hN_le; linarith

/-- Finite superlevel set `{j : Fin n → ℤ | 2^k < M_s^* b(j)}` when `∑' j, (M_s^* b(j))^p < ⊤`. -/
noncomputable def gmOmegaFin {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) (k : ℤ) :
    Finset (Fin n → ℤ) :=
  (gmOmegaSet_finite hp₀ hb k).toFinset

@[simp] theorem mem_gmOmegaFin {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) {k : ℤ}
    {j : Fin n → ℤ} :
    j ∈ gmOmegaFin hp₀ hb k ↔ ENNReal.ofReal ((2 : ℝ) ^ k) < discreteGrandMaximalENorm n s b j :=
  Set.Finite.mem_toFinset _

/-- Antitonicity of grand maximal superlevel sets: `gmOmegaFin k₂ ⊆ gmOmegaFin k₁` when
`k₁ ≤ k₂`. -/
theorem gmOmegaFin_mono {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) {k₁ k₂ : ℤ}
    (hk : k₁ ≤ k₂) :
    gmOmegaFin hp₀ hb k₂ ⊆ gmOmegaFin hp₀ hb k₁ := fun _ hj ↦
  (mem_gmOmegaFin hp₀ hb).mpr <| (ENNReal.ofReal_le_ofReal
    (zpow_le_zpow_right₀ one_le_two hk)).trans_lt ((mem_gmOmegaFin hp₀ hb).mp hj)

/-- Eventual emptiness of grand maximal superlevel sets above a maximal threshold `K_max`. -/
theorem exists_gmMaxScale {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) :
    ∃ K_max : ℤ, ∀ k : ℤ, K_max ≤ k → gmOmegaFin hp₀ hb k = ∅ := by
  let S := ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p
  obtain ⟨N, hN⟩ := exists_nat_gt (S.toReal ^ p⁻¹)
  refine ⟨N, fun k hk ↦ Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_⟩
  rw [mem_gmOmegaFin] at hj
  have hle : ENNReal.ofReal ((2 : ℝ) ^ k) ^ p ≤ S := (ENNReal.rpow_le_rpow hj.le hp₀.le).trans
    (le_tsum (fun i ↦ discreteGrandMaximalENorm n s b i ^ p) j)
  have hpow_le : (N : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le : (N : ℝ) ≤ (2 : ℝ) ^ N).trans
      (by simpa only [zpow_natCast] using zpow_le_zpow_right₀ one_le_two hk)
  have hr_le : ((2 : ℝ) ^ k) ^ p ≤ S.toReal := by
    have h1 := ENNReal.toReal_mono hb.ne hle
    rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at h1
  have hN_le : (N : ℝ) ≤ S.toReal ^ p⁻¹ := hpow_le.trans
    ((by rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp₀.ne', Real.rpow_one] :
      (2 : ℝ) ^ k = (((2 : ℝ) ^ k) ^ p) ^ p⁻¹).le.trans
      (Real.rpow_le_rpow (by positivity) hr_le (inv_nonneg.mpr hp₀.le)))
  linarith

private lemma tsum_zpow_rpow_eq_of_le {p : ℝ} (hp₀ : 0 < p) (k_max : ℤ) :
    ∑' k : ℤ, (if k ≤ k_max then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) =
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-p))⁻¹ * ENNReal.ofReal (((2 : ℝ) ^ k_max) ^ p) := by
  have h2p_lt : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_lt_zero.mpr hp₀)
  have h2p_nonneg : 0 ≤ (2 : ℝ) ^ (-p) := by positivity
  let e_sub : {k : ℤ // k ≤ k_max} ≃ ℕ :=
    ⟨fun k ↦ (k_max - k.1).toNat, fun r ↦ ⟨k_max - r, by omega⟩,
      fun k ↦ Subtype.ext (by have := k.2; dsimp only; omega), fun r ↦ by dsimp only; omega⟩
  have hbij : ∑' k : ℤ, (if k ≤ k_max then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) =
      ∑' r : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k_max - (r : ℤ))) ^ p) := by
    rw [show (fun k : ℤ ↦ if k ≤ k_max then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) =
        ({k : ℤ | k ≤ k_max}).indicator (fun k ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ p)) from
        funext fun k ↦ by simp [Set.indicator], ← tsum_subtype {k : ℤ | k ≤ k_max}]
    refine (tsum_congr fun k ↦ ?_).symm.trans (e_sub.tsum_eq fun r ↦
      ENNReal.ofReal (((2 : ℝ) ^ (k_max - (r : ℤ))) ^ p))
    have hk : (k : ℤ) ≤ k_max := k.2
    congr 3; change k_max - ((k_max - (k : ℤ)).toNat : ℤ) = (k : ℤ); omega
  have hgeom : ∀ r : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (k_max - (r : ℤ))) ^ p) =
      ENNReal.ofReal (((2 : ℝ) ^ k_max) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ (-p)) ^ r := fun r ↦ by
    rw [← ENNReal.ofReal_pow h2p_nonneg, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg,
      Real.mul_rpow (by positivity) (by positivity)]
    congr 1; rw [zpow_natCast, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) r,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hbij]; simp_rw [hgeom, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 h2p_nonneg, ENNReal.ofReal_inv_of_pos (sub_pos.mpr h2p_lt), mul_comm]

/-- Discrete layer-cake estimate:
`∑_{k ∈ ℤ} 2^{kp} |Ω_k| ≤ (1 - 2^{-p})⁻¹ ∑_{j ∈ ℤ^n} (M_s^* b(j))^p`. -/
theorem tsum_zpow_card_gmOmegaFin_le {n s : ℕ} {p : ℝ} (hp₀ : 0 < p) {b : (Fin n → ℤ) → ℂ}
    (hb : ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p < ⊤) :
    ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) * ((gmOmegaFin hp₀ hb k).card : ℝ≥0∞) ≤
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-p))⁻¹ *
        ∑' j : Fin n → ℤ, discreteGrandMaximalENorm n s b j ^ p := by
  have hcard_eq : ∀ k : ℤ,
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) * ((gmOmegaFin hp₀ hb k).card : ℝ≥0∞) =
        ∑' j : Fin n → ℤ,
          if j ∈ gmOmegaFin hp₀ hb k then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0 := fun k ↦ by
    rw [tsum_eq_sum (s := gmOmegaFin hp₀ hb k) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj,
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [hcard_eq]; rw [tsum_comm, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun j ↦ ?_
  let M := discreteGrandMaximalENorm n s b j
  have hM_top : M ≠ ⊤ := fun htop ↦ by
    have hp : M ^ p ≠ ⊤ :=
      ne_top_of_le_ne_top hb.ne (le_tsum (fun i ↦ discreteGrandMaximalENorm n s b i ^ p) j)
    rw [htop, ENNReal.top_rpow_of_pos hp₀] at hp; exact hp rfl
  by_cases hM0 : M = 0
  · simp [mem_gmOmegaFin, M, hM0]
  · have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 hM_top
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let k_max : ℤ := ⌈Real.log M.toReal / Real.log 2⌉ - 1
    have h2max_lt : (2 : ℝ) ^ k_max < M.toReal := by
      refine (Real.log_lt_log_iff (by positivity) hM_pos).mp ?_
      rw [Real.log_zpow, ← lt_div_iff₀ hlog2]; exact Int.lt_ceil.mp (sub_one_lt _)
    refine (tsum_le_tsum (g := fun k : ℤ ↦
        if k ≤ k_max then ENNReal.ofReal (((2 : ℝ) ^ k) ^ p) else 0) fun k ↦ ?_).trans ?_
    · by_cases hk : j ∈ gmOmegaFin hp₀ hb k
      · have hk_real : (2 : ℝ) ^ k < M.toReal := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp
          ((ENNReal.ofReal_toReal hM_top).symm ▸ (mem_gmOmegaFin hp₀ hb).mp hk)
        have hceil := Int.lt_ceil.mpr ((lt_div_iff₀ hlog2).mpr
          ((Real.log_lt_log (by positivity) hk_real).trans_eq' (Real.log_zpow 2 k)))
        simp [hk, show k ≤ k_max by omega]
      · simp [hk]
    · rw [tsum_zpow_rpow_eq_of_le hp₀ k_max]; refine mul_le_mul_of_nonneg_left ?_ bot_le
      change ENNReal.ofReal (((2 : ℝ) ^ k_max) ^ p) ≤ M ^ p
      rw [← ENNReal.ofReal_toReal hM_top,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp₀.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) h2max_lt.le hp₀.le)

end SuperlevelSets

/-! ### 2. Discrete Dyadic Whitney Decomposition -/

section WhitneyDecomp

/-- Minimum non-unit dyadic Whitney exponent `max 1 ⌈log₂(s + 1)⌉` ensuring `2^{rMin s} ≥ s + 1`. -/
@[expose] def rMin (s : ℕ) : ℕ := max 1 (Nat.clog 2 (s + 1))

/-- Definitional equation for `rMin`. -/
theorem rMin_def (s : ℕ) : rMin s = max 1 (Nat.clog 2 (s + 1)) := rfl

@[simp] theorem rMin_zero : rMin 0 = 1 := by simp [rMin_def]

/-- Lower bound `1 ≤ rMin s` ensuring non-unit minimum interior Whitney scale. -/
theorem rMin_pos (s : ℕ) : 1 ≤ rMin s := le_max_left 1 _

/-- Lower bound `s + 1 ≤ 2 ^ rMin s`. -/
theorem le_two_pow_rMin (s : ℕ) : s + 1 ≤ 2 ^ rMin s :=
  (Nat.le_pow_clog one_lt_two (s + 1)).trans (Nat.pow_le_pow_right two_pos (le_max_right 1 _))

/-- Upper bound `2 ^ rMin s ≤ 2 * (s + 1)`. -/
theorem two_pow_rMin_le (s : ℕ) : 2 ^ rMin s ≤ 2 * (s + 1) := by
  by_cases hs : s = 0
  · subst hs; norm_num [rMin]
  · have hc : 0 < Nat.clog 2 (s + 1) := Nat.clog_pos one_lt_two (by omega)
    rw [show rMin s = Nat.clog 2 (s + 1) from max_eq_right hc]
    have hlt := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Nat.sub_lt hc zero_lt_one)
    have hpow : 2 ^ Nat.clog 2 (s + 1) = 2 * 2 ^ (Nat.clog 2 (s + 1) - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc, pow_succ']
    omega

/-- `m`-dilated discrete cube `∏ l, [a l - m L, a l + (m + 1) L)` of side `(2m + 1) L`. -/
@[expose] def dilCube {n : ℕ} (m : ℕ) (a : Fin n → ℤ) (L : ℕ) : Finset (Fin n → ℤ) :=
  discreteCube (fun l ↦ a l - (m : ℤ) * L) ((2 * m + 1) * L)

/-- Definitional equation for `dilCube`. -/
theorem dilCube_def {n : ℕ} (m : ℕ) (a : Fin n → ℤ) (L : ℕ) :
    dilCube m a L = discreteCube (fun l ↦ a l - (m : ℤ) * L) ((2 * m + 1) * L) := rfl

@[simp] theorem mem_dilCube {n : ℕ} {m : ℕ} {a j : Fin n → ℤ} {L : ℕ} :
    j ∈ dilCube m a L ↔
      ∀ l : Fin n, a l - (m : ℤ) * L ≤ j l ∧ j l < a l + ((m : ℤ) + 1) * L := by
  simp only [dilCube, mem_discreteCube]
  exact forall_congr' fun l ↦ by
    rw [show a l - (m : ℤ) * (L : ℤ) + ((2 * m + 1) * L : ℕ) = a l + ((m : ℤ) + 1) * L by
      push_cast; ring]

/-- Real-coordinate membership characterization for the `m`-dilated discrete cube `dilCube`. -/
theorem mem_dilCube_real {n : ℕ} {m : ℕ} {a j : Fin n → ℤ} {L : ℕ} :
    j ∈ dilCube m a L ↔ ∀ l : Fin n, (a l : ℝ) - (m : ℝ) * (L : ℝ) ≤ (j l : ℝ) ∧
        (j l : ℝ) < (a l : ℝ) + ((m : ℝ) + 1) * (L : ℝ) := by
  rw [mem_dilCube]; exact forall_congr' fun l ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

@[simp] theorem card_dilCube {n : ℕ} (m : ℕ) (a : Fin n → ℤ) (L : ℕ) :
    (dilCube m a L).card = ((2 * m + 1) * L) ^ n := card_discreteCube _ _

@[simp] theorem dilCube_zero {n : ℕ} (a : Fin n → ℤ) (L : ℕ) :
    dilCube 0 a L = discreteCube a L := by
  ext j; simp [mem_dilCube, mem_discreteCube]

/-- Any `m`-dilated cube of side length `L ≥ 1` satisfies `IsDiscreteCube`. -/
theorem isDiscreteCube_dilCube {n : ℕ} (m : ℕ) (a : Fin n → ℤ) {L : ℕ} (hL : 1 ≤ L) :
    IsDiscreteCube (dilCube m a L) :=
  isDiscreteCube_discreteCube _ (hL.trans (Nat.le_mul_of_pos_left L (by omega)))

/-- Monotonicity of `dilCube m a L` in the dilation parameter `m`. -/
theorem dilCube_mono {n : ℕ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (a : Fin n → ℤ) (L : ℕ) :
    dilCube m₁ a L ⊆ dilCube m₂ a L := fun _ hj ↦ mem_dilCube_real.mpr fun l ↦ by
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  have h1 := (mem_dilCube_real.mp hj l).1; have h2 := (mem_dilCube_real.mp hj l).2
  constructor <;> nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

/-- Lower-left corner `u l * 2^r` of the discrete dyadic cube `discreteDyadicCube r u`. -/
@[expose] def dyadicCorner {n : ℕ} (r : ℕ) (u : Fin n → ℤ) : Fin n → ℤ :=
  fun l ↦ u l * (2 ^ r : ℤ)

/-- Definitional equation for `dyadicCorner`. -/
theorem dyadicCorner_def {n : ℕ} (r : ℕ) (u : Fin n → ℤ) :
    dyadicCorner r u = fun l ↦ u l * (2 ^ r : ℤ) := rfl

/-- Coordinatewise evaluation of `dyadicCorner r u`. -/
theorem dyadicCorner_apply {n : ℕ} (r : ℕ) (u : Fin n → ℤ) (l : Fin n) :
    dyadicCorner r u l = u l * (2 ^ r : ℤ) := rfl

@[simp] theorem dyadicCorner_zero {n : ℕ} (u : Fin n → ℤ) : dyadicCorner 0 u = u := by
  ext l; simp [dyadicCorner_apply]

/-- Rewriting `discreteDyadicCube r u` as a `0`-dilated cube at `dyadicCorner r u`. -/
theorem discreteDyadicCube_eq_dilCube_zero {n : ℕ} (r : ℕ) (u : Fin n → ℤ) :
    discreteDyadicCube r u = dilCube 0 (dyadicCorner r u) (2 ^ r) := by
  rw [discreteDyadicCube_def, dilCube_zero]; rfl

/-- Real-coordinate membership characterization for `discreteDyadicCube r u`. -/
theorem mem_discreteDyadicCube_real {n : ℕ} {r : ℕ} {u j : Fin n → ℤ} :
    j ∈ discreteDyadicCube r u ↔ ∀ l : Fin n, (dyadicCorner r u l : ℝ) ≤ (j l : ℝ) ∧
        (j l : ℝ) < (dyadicCorner r u l : ℝ) + ((2 ^ r : ℕ) : ℝ) := by
  rw [discreteDyadicCube_def, mem_discreteCube]; exact forall_congr' fun l ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

private noncomputable def whitneyScaleSet {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (j : Fin n → ℤ) : Finset ℕ :=
  (Finset.Icc (rMin s) Ω.card).filter fun r ↦
    dilCube 4 (dyadicCorner r (discreteDyadicCubeIndex r j)) (2 ^ r) ⊆ Ω

private noncomputable def whitneyScale {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (j : Fin n → ℤ) : ℕ :=
  if h : (whitneyScaleSet s Ω j).Nonempty then (whitneyScaleSet s Ω j).max' h else 0

private lemma whitneyScale_eq_zero_or_ge {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ))
    (j : Fin n → ℤ) : whitneyScale s Ω j = 0 ∨ rMin s ≤ whitneyScale s Ω j := by
  dsimp only [whitneyScale]; split_ifs with h
  · exact Or.inr (Finset.mem_Icc.mp (Finset.mem_filter.mp ((whitneyScaleSet s Ω j).max'_mem h)).1).1
  · exact Or.inl rfl

private lemma le_whitneyScale_of_subset {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {j : Fin n → ℤ} {r : ℕ} (hr : rMin s ≤ r)
    (hsub : dilCube 4 (dyadicCorner r (discreteDyadicCubeIndex r j)) (2 ^ r) ⊆ Ω) :
    r ≤ whitneyScale s Ω j := by
  have hcard : r ≤ Ω.card := (Nat.lt_two_pow_self (n := r)).le.trans <|
    (Nat.le_mul_of_pos_left _ (by positivity)).trans <|
      ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (by positivity) hn)).trans
        ((card_dilCube 4 _ _).symm ▸ Finset.card_le_card hsub)
  have hmem : r ∈ whitneyScaleSet s Ω j :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr, hcard⟩, hsub⟩
  dsimp only [whitneyScale]; split_ifs with h
  · exact Finset.le_max' _ r hmem
  · exact absurd ⟨r, hmem⟩ h

private lemma whitneyScale_dil4_subset {n : ℕ} {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {j : Fin n → ℤ} (hpos : 0 < whitneyScale s Ω j) :
    dilCube 4 (dyadicCorner (whitneyScale s Ω j) (discreteDyadicCubeIndex (whitneyScale s Ω j) j))
      (2 ^ whitneyScale s Ω j) ⊆ Ω := by
  dsimp only [whitneyScale] at hpos ⊢; split_ifs with h
  · exact (Finset.mem_filter.mp ((whitneyScaleSet s Ω j).max'_mem h)).2
  · rw [dite_eq_right_iff.mpr fun hh ↦ absurd hh h] at hpos; omega

private lemma whitneyScale_not_succ {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {j : Fin n → ℤ} (hpos : 0 < whitneyScale s Ω j) :
    ¬ dilCube 4 (dyadicCorner (whitneyScale s Ω j + 1)
      (discreteDyadicCubeIndex (whitneyScale s Ω j + 1) j)) (2 ^ (whitneyScale s Ω j + 1)) ⊆ Ω :=
  fun hsub ↦ by
    have hr := (whitneyScale_eq_zero_or_ge s Ω j).elim (fun hz ↦ absurd hz hpos.ne') id
    have := le_whitneyScale_of_subset hn (hr.trans (Nat.le_succ _)) hsub; omega

private lemma whitneyScale_not_rMin_of_zero {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {j : Fin n → ℤ} (hz : whitneyScale s Ω j = 0) :
    ¬ dilCube 4 (dyadicCorner (rMin s) (discreteDyadicCubeIndex (rMin s) j)) (2 ^ rMin s) ⊆ Ω :=
  fun hsub ↦ by have := le_whitneyScale_of_subset hn le_rfl hsub; have := rMin_pos s; omega

/-- Finite dyadic Whitney decomposition `(r, u)` covering `Ω : Finset (Fin n → ℤ)`. -/
noncomputable def whitneyCubes {n : ℕ} (s : ℕ) (Ω : Finset (Fin n → ℤ)) :
    Finset (ℕ × (Fin n → ℤ)) :=
  Ω.image fun j ↦ (whitneyScale s Ω j, discreteDyadicCubeIndex (whitneyScale s Ω j) j)

@[simp] theorem whitneyCubes_empty {n : ℕ} (s : ℕ) :
    whitneyCubes s (∅ : Finset (Fin n → ℤ)) = ∅ := by simp [whitneyCubes]

/-- Every Whitney cube scale satisfies `w.1 = 0` or `rMin s ≤ w.1`. -/
theorem whitneyCubes_scale_zero_or_ge {n : ℕ} {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s Ω) : w.1 = 0 ∨ rMin s ≤ w.1 := by
  rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
  exact whitneyScale_eq_zero_or_ge s Ω j

/-- Underlying dyadic cube `discreteDyadicCube w.1 w.2` associated to Whitney parameter `w`. -/
@[expose] def whitneyCube {n : ℕ} (w : ℕ × (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  discreteDyadicCube w.1 w.2

/-- Definitional equation for `whitneyCube`. -/
theorem whitneyCube_def {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    whitneyCube w = discreteDyadicCube w.1 w.2 := rfl

@[simp] theorem card_whitneyCube {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    (whitneyCube w).card = (2 ^ w.1) ^ n := card_discreteDyadicCube _ _

@[simp] theorem whitneyCube_zero_fst {n : ℕ} (k : Fin n → ℤ) :
    whitneyCube (0, k) = {k} := discreteDyadicCube_zero k

/-- At scale `w.1 = 0`, `whitneyCube w` is the singleton `{w.2}`. -/
theorem whitneyCube_zero {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : w.1 = 0) :
    whitneyCube w = {w.2} := by
  rw [whitneyCube_def, hw, discreteDyadicCube_zero]

/-- Every `whitneyCube w` satisfies `IsDiscreteCube`. -/
theorem isDiscreteCube_whitneyCube {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    IsDiscreteCube (whitneyCube w) := isDiscreteCube_discreteDyadicCube w.1 w.2

/-- Every `whitneyCube w` is nonempty. -/
theorem whitneyCube_nonempty {n : ℕ} (w : ℕ × (Fin n → ℤ)) : (whitneyCube w).Nonempty :=
  (isDiscreteCube_whitneyCube w).nonempty

/-- Expanded Whitney lattice neighborhood: `{w.2}` if `w.1 = 0`, else the 1-dilated dyadic cube. -/
@[expose] def whitneyStar {n : ℕ} (w : ℕ × (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  if w.1 = 0 then {w.2} else dilCube 1 (dyadicCorner w.1 w.2) (2 ^ w.1)

/-- Definitional equation for `whitneyStar`. -/
theorem whitneyStar_def {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    whitneyStar w = if w.1 = 0 then {w.2} else dilCube 1 (dyadicCorner w.1 w.2) (2 ^ w.1) := rfl

@[simp] theorem whitneyStar_zero_fst {n : ℕ} (k : Fin n → ℤ) :
    whitneyStar (0, k) = {k} := by simp [whitneyStar]

/-- At scale `w.1 = 0`, `whitneyStar w` is the singleton `{w.2}`. -/
theorem whitneyStar_zero {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : w.1 = 0) :
    whitneyStar w = {w.2} := by
  dsimp only [whitneyStar]; exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

/-- For `0 < w.1`, `whitneyStar w` equals the `1`-dilated cube `dilCube 1 (dyadicCorner ...)`. -/
theorem whitneyStar_of_pos {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : 0 < w.1) :
    whitneyStar w = dilCube 1 (dyadicCorner w.1 w.2) (2 ^ w.1) := by
  dsimp only [whitneyStar]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hw.ne'

/-- Inclusion `whitneyCube w ⊆ whitneyStar w` for every Whitney parameter `w`. -/
theorem whitneyCube_subset_whitneyStar {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    whitneyCube w ⊆ whitneyStar w := by
  dsimp only [whitneyCube, whitneyStar]; split_ifs with hr
  · rw [hr, discreteDyadicCube_zero]
  · rw [discreteDyadicCube_eq_dilCube_zero]; exact dilCube_mono zero_le_one _ _

private lemma whitneyStar_subset_dil4 {n : ℕ} (w : ℕ × (Fin n → ℤ)) (hr : 0 < w.1) :
    whitneyStar w ⊆ dilCube 4 (dyadicCorner w.1 w.2) (2 ^ w.1) := by
  rw [whitneyStar_of_pos hr]; exact dilCube_mono (by norm_num) _ _

private lemma whitneyScale_eq_on_cube {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {j₁ j₂ : Fin n → ℤ} (hj₁ : j₁ ∈ Ω) (hj₂ : j₂ ∈ discreteDyadicCube (whitneyScale s Ω j₁)
      (discreteDyadicCubeIndex (whitneyScale s Ω j₁) j₁)) :
    whitneyScale s Ω j₂ = whitneyScale s Ω j₁ ∧
      discreteDyadicCubeIndex (whitneyScale s Ω j₂) j₂ =
        discreteDyadicCubeIndex (whitneyScale s Ω j₁) j₁ := by
  rcases whitneyScale_eq_zero_or_ge s Ω j₁ with hr1 | hr1
  · rw [hr1, discreteDyadicCube_zero, discreteDyadicCubeIndex_zero, Finset.mem_singleton] at hj₂
    subst hj₂; exact ⟨rfl, rfl⟩
  · have hpos1 : 0 < whitneyScale s Ω j₁ := (rMin_pos s).trans hr1
    have hidx1 := mem_discreteDyadicCube_iff_index_eq.mp hj₂
    have hle12 : whitneyScale s Ω j₁ ≤ whitneyScale s Ω j₂ :=
      le_whitneyScale_of_subset hn hr1 (hidx1.symm ▸ whitneyScale_dil4_subset hpos1)
    by_cases heq : whitneyScale s Ω j₁ = whitneyScale s Ω j₂
    · exact ⟨heq.symm, by rw [← heq, hidx1]⟩
    · have hne : (whitneyScale s Ω j₁, discreteDyadicCubeIndex (whitneyScale s Ω j₁) j₁) ≠
          (whitneyScale s Ω j₂, discreteDyadicCubeIndex (whitneyScale s Ω j₂) j₂) :=
        fun h ↦ heq (congrArg Prod.fst h)
      rcases discreteDyadicCube_nested_or_disjoint (whitneyScale s Ω j₁) (whitneyScale s Ω j₂)
          (discreteDyadicCubeIndex (whitneyScale s Ω j₁) j₁)
          (discreteDyadicCubeIndex (whitneyScale s Ω j₂) j₂) with h12 | h21 | hdisj
      · have hidx2 := mem_discreteDyadicCube_iff_index_eq.mp (h12 (mem_discreteDyadicCube_self _ _))
        have := le_whitneyScale_of_subset hn (hr1.trans hle12)
          (hidx2.symm ▸ whitneyScale_dil4_subset (hpos1.trans_le hle12)); omega
      · have := dyadicCube_sub_lt_scale hn h21 hne.symm; omega
      · exact False.elim ((Finset.disjoint_left.mp hdisj) hj₂ (mem_discreteDyadicCube_self _ _))

private lemma whitneyCubes_mem_iff {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {w : ℕ × (Fin n → ℤ)} : w ∈ whitneyCubes s Ω ↔
      (w.1 = 0 ∧ w.2 ∈ Ω ∧ whitneyScale s Ω w.2 = 0) ∨ (rMin s ≤ w.1 ∧
        dilCube 4 (dyadicCorner w.1 w.2) (2 ^ w.1) ⊆ Ω ∧
        ∀ j ∈ discreteDyadicCube w.1 w.2, whitneyScale s Ω j = w.1) := by
  constructor
  · intro hw; rcases Finset.mem_image.mp hw with ⟨j, hjΩ, rfl⟩
    rcases whitneyScale_eq_zero_or_ge s Ω j with hr | hr
    · exact Or.inl ⟨hr, by simpa [hr, discreteDyadicCubeIndex_zero] using hjΩ,
        by simp [hr, discreteDyadicCubeIndex_zero]⟩
    · exact Or.inr ⟨hr, whitneyScale_dil4_subset ((rMin_pos s).trans hr),
        fun j' hj' ↦ (whitneyScale_eq_on_cube hn hjΩ hj').1⟩
  · rintro (⟨hw0, hwΩ, hws⟩ | ⟨_, hsub, hall⟩)
    · exact Finset.mem_image.mpr ⟨w.2, hwΩ, by
        ext <;> simp [hw0, hws, discreteDyadicCubeIndex_zero]⟩
    · let j := dyadicCorner w.1 w.2
      have hj_cube : j ∈ discreteDyadicCube w.1 w.2 :=
        mem_discreteDyadicCube_real.mpr fun l ↦ ⟨le_rfl, by simp [j]⟩
      have hjΩ : j ∈ Ω := hsub (dilCube_mono zero_le_four _ _
        (discreteDyadicCube_eq_dilCube_zero w.1 w.2 ▸ hj_cube))
      exact Finset.mem_image.mpr ⟨j, hjΩ, by
        ext <;> simp [hall j hj_cube, mem_discreteDyadicCube_iff_index_eq.mp hj_cube]⟩

/-- Partition properties of `whitneyCubes`: expanded stars stay in `Ω`, cubes cover `Ω`, are
pairwise disjoint, and their cardinalities sum to `Ω.card`. -/
theorem whitneyCubes_partition {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (Ω : Finset (Fin n → ℤ)) :
    (∀ w ∈ whitneyCubes s Ω, whitneyStar w ⊆ Ω) ∧
    (∀ j ∈ Ω, ∃ w ∈ whitneyCubes s Ω, j ∈ whitneyCube w) ∧
    (whitneyCubes s Ω : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint whitneyCube ∧
    ∑ w ∈ whitneyCubes s Ω, (whitneyCube w).card = Ω.card := by
  have hstar : ∀ w ∈ whitneyCubes s Ω, whitneyStar w ⊆ Ω := fun w hw ↦ by
    rcases (whitneyCubes_mem_iff hn).mp hw with ⟨hw0, hwΩ, _⟩ | ⟨hwr, hsub, _⟩
    · rw [whitneyStar_zero hw0]; exact Finset.singleton_subset_iff.mpr hwΩ
    · exact (whitneyStar_subset_dil4 w ((rMin_pos s).trans hwr)).trans hsub
  have hcov : ∀ j ∈ Ω, ∃ w ∈ whitneyCubes s Ω, j ∈ whitneyCube w := fun j hj ↦
    ⟨(whitneyScale s Ω j, discreteDyadicCubeIndex (whitneyScale s Ω j) j),
      Finset.mem_image.mpr ⟨j, hj, rfl⟩, mem_discreteDyadicCube_self _ _⟩
  have hdisj : (whitneyCubes s Ω : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint whitneyCube := by
    intro w₁ hw₁ w₂ hw₂ hne; change Disjoint (whitneyCube w₁) (whitneyCube w₂)
    rw [Finset.disjoint_left]; intro x hx₁ hx₂; apply hne
    have h0_eq : ∀ w : ℕ × (Fin n → ℤ), w.1 = 0 → x ∈ whitneyCube w → x = w.2 :=
      fun w h0 hx ↦ by
        dsimp only [whitneyCube] at hx
        rwa [h0, discreteDyadicCube_zero, Finset.mem_singleton] at hx
    rcases (whitneyCubes_mem_iff hn).mp hw₁ with ⟨h10, _, h1s⟩ | ⟨_, _, h1all⟩
    · have hx_eq := h0_eq w₁ h10 hx₁
      rcases (whitneyCubes_mem_iff hn).mp hw₂ with ⟨h20, _, _⟩ | ⟨_, _, h2all⟩
      · have hx_eq2 := h0_eq w₂ h20 hx₂; ext <;> simp [h10, h20, ← hx_eq, hx_eq2]
      · have h2 := h2all x hx₂; have hr := rMin_pos s; rw [hx_eq, h1s] at h2; omega
    · have hx1 := h1all x hx₁; have hx1_idx := mem_discreteDyadicCube_iff_index_eq.mp hx₁
      rcases (whitneyCubes_mem_iff hn).mp hw₂ with ⟨h20, _, h2s⟩ | ⟨_, _, h2all⟩
      · have hx_eq2 := h0_eq w₂ h20 hx₂; have hr := rMin_pos s
        rw [← hx_eq2] at h2s; rw [h2s] at hx1; omega
      · have hx2 := h2all x hx₂; have hx2_idx := mem_discreteDyadicCube_iff_index_eq.mp hx₂
        ext <;> [exact hx1.symm.trans hx2; rw [← hx1_idx, ← hx2_idx, hx1.symm.trans hx2]]
  have hcard : ∑ w ∈ whitneyCubes s Ω, (whitneyCube w).card = Ω.card := by
    rw [← Finset.card_biUnion hdisj]; congr 1; ext j; simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨w, hw, hj⟩ ↦ hstar w hw (whitneyCube_subset_whitneyStar w hj), hcov j⟩
  exact ⟨hstar, hcov, hdisj, hcard⟩

/-- Euclidean center in `ℝ^n` of the Whitney cube `w`. -/
@[expose] noncomputable def whitneyCenter {n : ℕ} (w : ℕ × (Fin n → ℤ)) (l : Fin n) : ℝ :=
  if w.1 = 0 then (w.2 l : ℝ) else (dyadicCorner w.1 w.2 l : ℝ) + ((2 ^ w.1 : ℕ) : ℝ) / 2

/-- Definitional equation for `whitneyCenter`. -/
theorem whitneyCenter_def {n : ℕ} (w : ℕ × (Fin n → ℤ)) (l : Fin n) :
    whitneyCenter w l =
      if w.1 = 0 then (w.2 l : ℝ) else (dyadicCorner w.1 w.2 l : ℝ) + ((2 ^ w.1 : ℕ) : ℝ) / 2 :=
  rfl

@[simp] theorem whitneyCenter_zero_fst {n : ℕ} (k : Fin n → ℤ) (l : Fin n) :
    whitneyCenter (0, k) l = (k l : ℝ) := by simp [whitneyCenter]

/-- At scale `w.1 = 0`, the Whitney center coincides with the lattice coordinate `(w.2 l : ℝ)`. -/
theorem whitneyCenter_zero {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : w.1 = 0) (l : Fin n) :
    whitneyCenter w l = (w.2 l : ℝ) := by
  dsimp only [whitneyCenter]; exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

/-- For `0 < w.1`, the Whitney center is `dyadicCorner w.1 w.2 l + 2^{w.1} / 2`. -/
theorem whitneyCenter_of_pos {n : ℕ} {w : ℕ × (Fin n → ℤ)} (hw : 0 < w.1) (l : Fin n) :
    whitneyCenter w l = (dyadicCorner w.1 w.2 l : ℝ) + ((2 ^ w.1 : ℕ) : ℝ) / 2 := by
  dsimp only [whitneyCenter]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hw.ne'

/-- Every Whitney cube `w ∈ whitneyCubes s Ω` has an anchor point `y ∉ Ω` within distance
`10(s + 1)` (if `w.1 = 0`) or `10.5 · 2^{w.1}` (if `rMin s ≤ w.1`). -/
theorem whitney_anchor {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s Ω) : ∃ y : Fin n → ℤ, y ∉ Ω ∧
      (w.1 = 0 → ∀ l : Fin n, |((w.2 l : ℤ) - y l : ℝ)| ≤ 10 * ((s : ℝ) + 1)) ∧
      (rMin s ≤ w.1 →
        ∀ l : Fin n, |(y l : ℝ) - whitneyCenter w l| ≤ 10.5 * ((2 ^ w.1 : ℕ) : ℝ)) := by
  rcases (whitneyCubes_mem_iff hn).mp hw with ⟨hw0, _, hws⟩ | ⟨hwr, _, hall⟩
  · have hnot := whitneyScale_not_rMin_of_zero hn hws; rw [Finset.not_subset] at hnot
    obtain ⟨y, hy_dil, hy_not⟩ := hnot
    refine ⟨y, hy_not, fun _ l ↦ ?_, fun hle _ ↦ absurd hle (by have := rMin_pos s; omega)⟩
    have hj_in := mem_discreteDyadicCube_real.mp (mem_discreteDyadicCube_self (rMin s) w.2) l
    have hy_in := mem_dilCube_real.mp hy_dil l
    have hL : ((2 ^ rMin s : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast two_pow_rMin_le s
    simp only [Nat.cast_ofNat] at hy_in; rw [abs_le]; constructor <;> linarith
  · let j₀ := dyadicCorner w.1 w.2
    have hs_eq := hall j₀ (mem_discreteDyadicCube_real.mpr fun l ↦ ⟨le_rfl, by simp [j₀]⟩)
    have hr_pos : 0 < w.1 := (rMin_pos s).trans hwr
    have hnot := whitneyScale_not_succ hn (hs_eq.symm ▸ hr_pos)
    rw [hs_eq, Finset.not_subset] at hnot; obtain ⟨y, hy_dil, hy_not⟩ := hnot
    refine ⟨y, hy_not, fun h0 _ ↦ absurd h0 hr_pos.ne', fun _ l ↦ ?_⟩
    have hj_p := mem_discreteDyadicCube_real.mp (mem_discreteDyadicCube_self (w.1 + 1) j₀) l
    have hy_in := mem_dilCube_real.mp hy_dil l
    have h2p : ((2 ^ (w.1 + 1) : ℕ) : ℝ) = 2 * ((2 ^ w.1 : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_succ'] : 2 ^ (w.1 + 1) = 2 * 2 ^ w.1)
    dsimp only [j₀] at hj_p; simp only [Nat.cast_ofNat] at hy_in
    rw [whitneyCenter_of_pos hr_pos, abs_le]; constructor <;> linarith

/-- Open box in `ℝ^n` strictly containing the support of the Whitney bump `whitneyTheta w`. -/
@[expose] noncomputable def whitneyVBox {n : ℕ} (w : ℕ × (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  {x | ∀ l : Fin n, |x l - whitneyCenter w l| <
    if w.1 = 0 then 1 / 2 else (5 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ)}

/-- Definitional equation for `whitneyVBox`. -/
theorem whitneyVBox_def {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    whitneyVBox w = {x | ∀ l : Fin n, |x l - whitneyCenter w l| <
      if w.1 = 0 then 1 / 2 else (5 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ)} := rfl

@[simp] theorem mem_whitneyVBox {n : ℕ} {w : ℕ × (Fin n → ℤ)} {x : Fin n → ℝ} :
    x ∈ whitneyVBox w ↔ ∀ l : Fin n, |x l - whitneyCenter w l| <
      if w.1 = 0 then 1 / 2 else (5 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ) := Iff.rfl

private lemma isOpen_whitneyVBox {n : ℕ} (w : ℕ × (Fin n → ℤ)) : IsOpen (whitneyVBox w) := by
  rw [show whitneyVBox w = ⋂ l : Fin n, {x : Fin n → ℝ | |x l - whitneyCenter w l| <
      if w.1 = 0 then 1 / 2 else (5 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ)} by ext x; simp [whitneyVBox]]
  exact isOpen_iInter_of_finite fun l ↦
    isOpen_lt (continuous_abs.comp ((continuous_apply l).sub continuous_const)) continuous_const

/-- Uniform coordinatewise half-width bound `|x l - whitneyCenter w l| < (5/4) * 2^{w.1}` on
`whitneyVBox w`. -/
theorem whitneyVBox_abs_lt {n : ℕ} {w : ℕ × (Fin n → ℤ)} {x : Fin n → ℝ}
    (hx : x ∈ whitneyVBox w) (l : Fin n) :
    |x l - whitneyCenter w l| < (5 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ) := by
  have hx' := hx l; split_ifs at hx' with h0
  · rw [h0, pow_zero, Nat.cast_one]; exact hx'.trans (by norm_num)
  · exact hx'

/-- Every lattice point in `whitneyCube w` lies in `whitneyVBox w`. -/
theorem whitneyCube_mem_whitneyVBox {n : ℕ} {w : ℕ × (Fin n → ℤ)} {j : Fin n → ℤ}
    (hj : j ∈ whitneyCube w) : (fun l ↦ (j l : ℝ)) ∈ whitneyVBox w := fun l ↦ by
  dsimp only [whitneyCube, whitneyCenter] at hj ⊢; split_ifs with h0
  · rw [h0, discreteDyadicCube_zero, Finset.mem_singleton] at hj; subst hj; norm_num
  · have hjl := mem_discreteDyadicCube_real.mp hj l
    have hL : (0 : ℝ) < ((2 ^ w.1 : ℕ) : ℝ) := by exact_mod_cast pow_pos two_pos w.1
    rw [abs_lt]; constructor <;> linarith

/-- Any lattice point lying in `whitneyVBox w` belongs to `whitneyStar w`. -/
theorem mem_whitneyStar_of_mem_whitneyVBox_int {n : ℕ} {w : ℕ × (Fin n → ℤ)}
    {j : Fin n → ℤ} (hj : (fun l ↦ (j l : ℝ)) ∈ whitneyVBox w) : j ∈ whitneyStar w := by
  dsimp only [whitneyStar]; split_ifs with h0
  · rw [Finset.mem_singleton]; ext l
    have ha := abs_lt.mp (by simpa [whitneyVBox, whitneyCenter, h0] using hj l)
    have hdiff : |w.2 l - j l| < 1 := by
      exact_mod_cast (by rw [abs_lt]; constructor <;> linarith : |(w.2 l : ℝ) - (j l : ℝ)| < 1)
    rw [abs_lt] at hdiff; omega
  · refine mem_dilCube_real.mpr fun l ↦ ?_
    have hl := abs_lt.mp (by simpa [whitneyVBox, whitneyCenter, h0, dyadicCorner_apply] using hj l)
    dsimp only [dyadicCorner]; push_cast; constructor <;> linarith

/-- Dyadic scale comparison across nested superlevel sets `Ω₂ ⊆ Ω₁`: overlapping `whitneyVBox`es
satisfy `2^{w₂.1} ≤ 2(s + 1) 2^{w₁.1}`. -/
theorem whitneyVBox_scale_le {n : ℕ} (hn : 1 ≤ n) {s : ℕ}
    {Ω₁ Ω₂ : Finset (Fin n → ℤ)} (hΩ : Ω₂ ⊆ Ω₁) {w₁ w₂ : ℕ × (Fin n → ℤ)}
    (hw₁ : w₁ ∈ whitneyCubes s Ω₁) (hw₂ : w₂ ∈ whitneyCubes s Ω₂)
    (hinter : (whitneyVBox w₁ ∩ whitneyVBox w₂).Nonempty) :
    2 ^ w₂.1 ≤ 2 * (s + 1) * 2 ^ w₁.1 := by
  obtain ⟨x, hx₁, hx₂⟩ := hinter
  rcases (whitneyCubes_mem_iff hn).mp hw₁ with ⟨h10, _, h1s⟩ | ⟨h1r, _, hall1⟩
  · rcases (whitneyCubes_mem_iff hn).mp hw₂ with ⟨h20, _, _⟩ | ⟨h2r, hsub2, _⟩
    · rw [h10, h20, pow_zero, mul_one]; omega
    · have h2_pos : 0 < w₂.1 := (rMin_pos s).trans h2r
      rw [h10, pow_zero, mul_one]; by_contra hgt; push Not at hgt
      have hmin_lt : rMin s < w₂.1 := by
        by_contra hle; push Not at hle
        linarith [Nat.pow_le_pow_right two_pos hle, two_pow_rMin_le s]
      have hj_dil : w₁.2 ∈ dilCube 1 (dyadicCorner w₂.1 w₂.2) (2 ^ w₂.1) :=
        mem_dilCube_real.mpr fun l ↦ by
          have ha := abs_lt.mp (by simpa [whitneyVBox, whitneyCenter, h10] using hx₁ l)
          have hb := abs_lt.mp (whitneyVBox_abs_lt hx₂ l)
          rw [whitneyCenter_of_pos h2_pos] at hb
          have hL2 : (2 : ℝ) ≤ ((2 ^ w₂.1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_self_pow h2_pos.ne' 2
          constructor <;> simp only [Nat.cast_one] <;> linarith
      refine whitneyScale_not_rMin_of_zero hn h1s fun z hz ↦ ?_
      refine hΩ (hsub2 (mem_dilCube_real.mpr fun l ↦ ?_))
      have hz0 := mem_discreteDyadicCube_real.mp (mem_discreteDyadicCube_self (rMin s) w₁.2) l
      have hz_in := mem_dilCube_real.mp hz l; have hj_in := mem_dilCube_real.mp hj_dil l
      have hL_le : (2 : ℝ) * ((2 ^ rMin s : ℕ) : ℝ) ≤ ((2 ^ w₂.1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right two_pos hmin_lt).trans_eq' (by rw [pow_succ'])
      push_cast at hz0 hL_le hz_in hj_in ⊢; constructor <;> linarith
  · have hle : w₂.1 ≤ w₁.1 + 1 := by
      rcases (whitneyCubes_mem_iff hn).mp hw₂ with ⟨_, _, _⟩ | ⟨h2r, hsub2, _⟩
      · omega
      · have h1_pos : 0 < w₁.1 := (rMin_pos s).trans h1r
        have h2_pos : 0 < w₂.1 := (rMin_pos s).trans h2r
        by_contra hlt; push Not at hlt; let j₁ := dyadicCorner w₁.1 w₁.2
        have hs₁ := hall1 j₁ (mem_discreteDyadicCube_real.mpr fun l ↦ ⟨le_rfl, by simp [j₁]⟩)
        refine whitneyScale_not_succ hn (hs₁.symm ▸ h1_pos) (hs₁ ▸ fun z hz ↦
          hΩ (hsub2 (mem_dilCube_real.mpr fun l ↦ by
            have hj_p :=
              mem_discreteDyadicCube_real.mp (mem_discreteDyadicCube_self (w₁.1 + 1) j₁) l
            have hz_in := mem_dilCube_real.mp hz l
            have h2p : ((2 ^ (w₁.1 + 1) : ℕ) : ℝ) = 2 * ((2 ^ w₁.1 : ℕ) : ℝ) := by
              exact_mod_cast (by rw [pow_succ'] : 2 ^ (w₁.1 + 1) = 2 * 2 ^ w₁.1)
            have h4L : 4 * ((2 ^ w₁.1 : ℕ) : ℝ) ≤ ((2 ^ w₂.1 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.pow_le_pow_right two_pos hlt).trans_eq'
                (by rw [Nat.succ_eq_add_one, add_assoc, pow_add]; ring)
            have ha := abs_lt.mp (whitneyVBox_abs_lt hx₁ l)
            have hb := abs_lt.mp (whitneyVBox_abs_lt hx₂ l)
            dsimp only [j₁] at hj_p hz_in
            rw [whitneyCenter_of_pos h1_pos] at ha
            rw [whitneyCenter_of_pos h2_pos] at hb
            push_cast at hj_p h2p h4L ha hb hz_in ⊢; constructor <;> linarith)))
    calc 2 ^ w₂.1 ≤ 2 ^ (w₁.1 + 1) := Nat.pow_le_pow_right two_pos hle
      _ = 2 * 2 ^ w₁.1 := by ring
      _ ≤ 2 * (s + 1) * 2 ^ w₁.1 := by nlinarith [Nat.one_le_pow w₁.1 2 two_pos]

private lemma whitneyCube_subset_box_of_vbox {n : ℕ} (hn : 1 ≤ n) {s : ℕ}
    {Ω : Finset (Fin n → ℤ)} {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s Ω)
    {x : Fin n → ℝ} (hx : x ∈ whitneyVBox w) {j : Fin n → ℤ} (hj : j ∈ whitneyCube w) (l : Fin n) :
    |(j l : ℝ) - x l| ≤ (7 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ) := by
  have hx_l := abs_lt.mp (whitneyVBox_abs_lt hx l)
  rcases (whitneyCubes_mem_iff hn).mp hw with ⟨h0, _, _⟩ | ⟨hr, _, _⟩
  · dsimp only [whitneyCube] at hj; rw [h0, discreteDyadicCube_zero, Finset.mem_singleton] at hj
    rw [whitneyCenter_zero h0, h0, pow_zero, Nat.cast_one, mul_one] at hx_l
    rw [hj, h0, pow_zero, Nat.cast_one, mul_one, abs_le]; constructor <;> linarith
  · have hj_l := mem_discreteDyadicCube_real.mp hj l; have hpos : 0 < w.1 := (rMin_pos s).trans hr
    rw [whitneyCenter_of_pos hpos] at hx_l
    rw [abs_le]; constructor <;> linarith

private lemma mem_discreteCube_floor_of_abs {n : ℕ} {c : Fin n → ℝ} {L₀ K : ℕ} (hL₀ : 1 ≤ L₀)
    {j : Fin n → ℤ} (h : ∀ l : Fin n, |(j l : ℝ) - c l| ≤ (K : ℝ) * (L₀ : ℝ)) :
    j ∈ discreteCube (fun l ↦ Int.floor (c l) - (K : ℤ) * L₀) ((2 * K + 1) * L₀) := by
  rw [mem_discreteCube]; intro l; have hfl := Int.floor_le (c l)
  have hlt := Int.lt_floor_add_one (c l); have hL0 : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL₀
  rcases abs_le.mp (h l) with ⟨hj1, hj2⟩
  exact ⟨by exact_mod_cast (by push_cast; linarith :
      ((Int.floor (c l) - (K : ℤ) * L₀ : ℤ) : ℝ) ≤ (j l : ℝ)),
    by exact_mod_cast (by push_cast; linarith :
      (j l : ℝ) < ((Int.floor (c l) - (K : ℤ) * L₀ + ((2 * K + 1) * L₀ : ℕ) : ℤ) : ℝ))⟩

/-- Bounded overlap of Whitney neighborhoods: each `whitneyVBox w₀` intersects at most
`((2(s + 1))(14(s + 1) + 9))^n` boxes `whitneyVBox w` (`w ∈ whitneyCubes s Ω`). -/
theorem whitneyVBox_neighbor_card_le {n : ℕ} (hn : 1 ≤ n) {s : ℕ} {Ω : Finset (Fin n → ℤ)}
    {w₀ : ℕ × (Fin n → ℤ)} (hw₀ : w₀ ∈ whitneyCubes s Ω) : let := Classical.propDecidable
    ((whitneyCubes s Ω).filter fun w ↦ (whitneyVBox w₀ ∩ whitneyVBox w).Nonempty).card ≤
      ((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n := by
  classical
  let N := (whitneyCubes s Ω).filter fun w ↦ (whitneyVBox w₀ ∩ whitneyVBox w).Nonempty
  let K : ℕ := 7 * (s + 1) + 4
  let a_box : Fin n → ℤ := fun l ↦ Int.floor (whitneyCenter w₀ l) - (K : ℤ) * ((2 ^ w₀.1 : ℕ) : ℤ)
  have hdisj : (N : Set (ℕ × (Fin n → ℤ))).PairwiseDisjoint whitneyCube :=
    (whitneyCubes_partition hn s Ω).2.2.1.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hsub : N.biUnion whitneyCube ⊆ discreteCube a_box ((2 * K + 1) * 2 ^ w₀.1) := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨w, hw, hjw⟩
    have hw_mem := (Finset.mem_filter.mp hw).1
    obtain ⟨x, hx₀, hxw⟩ := (Finset.mem_filter.mp hw).2
    have hle_L : ((2 ^ w.1 : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) * ((2 ^ w₀.1 : ℕ) : ℝ) := by
      exact_mod_cast whitneyVBox_scale_le hn (Subset.refl Ω) hw₀ hw_mem ⟨x, hx₀, hxw⟩
    exact mem_discreteCube_floor_of_abs (Nat.one_le_pow w₀.1 2 two_pos) (K := K) fun l ↦ by
      have hjx := whitneyCube_subset_box_of_vbox hn hw_mem hxw hjw l
      have hxc := (whitneyVBox_abs_lt hx₀ l).le
      have hL0 : (0 : ℝ) ≤ ((2 ^ w₀.1 : ℕ) : ℝ) := by positivity
      calc |(j l : ℝ) - whitneyCenter w₀ l|
          ≤ |(j l : ℝ) - x l| + |x l - whitneyCenter w₀ l| := abs_sub_le _ _ _
        _ ≤ (7 / 4 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ) + (5 / 4 : ℝ) * ((2 ^ w₀.1 : ℕ) : ℝ) :=
          add_le_add hjx hxc
        _ ≤ (K : ℝ) * ((2 ^ w₀.1 : ℕ) : ℝ) := by
            rw [show (K : ℝ) = 7 * ((s : ℝ) + 1) + 4 by dsimp only [K]; push_cast; ring]; nlinarith
  have hvol : N.card * (2 ^ w₀.1) ^ n ≤ (2 * (s + 1)) ^ n * ((2 * K + 1) * 2 ^ w₀.1) ^ n := by
    calc N.card * (2 ^ w₀.1) ^ n = ∑ _w ∈ N, (2 ^ w₀.1) ^ n := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ N, (2 * (s + 1)) ^ n * (whitneyCube w).card := Finset.sum_le_sum fun w hw ↦ by
          obtain ⟨x, hx₀, hxw⟩ := (Finset.mem_filter.mp hw).2
          have hle :=
            whitneyVBox_scale_le hn (Subset.refl Ω) (Finset.mem_filter.mp hw).1 hw₀ ⟨x, hxw, hx₀⟩
          dsimp only [whitneyCube]; rw [card_discreteDyadicCube, ← mul_pow]
          exact Nat.pow_le_pow_left hle n
      _ = (2 * (s + 1)) ^ n * (N.biUnion whitneyCube).card := by
          rw [← Finset.mul_sum, Finset.card_biUnion hdisj]
      _ ≤ (2 * (s + 1)) ^ n * ((2 * K + 1) * 2 ^ w₀.1) ^ n :=
          (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans_eq (by rw [card_discreteCube])
  rw [mul_pow (2 * K + 1) (2 ^ w₀.1) n, ← mul_assoc, ← mul_pow] at hvol
  exact (Nat.le_of_mul_le_mul_right hvol (pow_pos (pow_pos two_pos _) n)).trans_eq (by
    dsimp only [K]; ring_nf)

end WhitneyDecomp

/-! ### 3. Smooth Bump Partition of Unity -/

section SmoothPartition

private noncomputable def bumpCutoffInv (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 0 else Real.smoothTransition (2 * t - 1) / t

private lemma bumpCutoffInv_zero : bumpCutoffInv 0 = 0 := by
  dsimp only [bumpCutoffInv]; split_ifs with h
  · rfl
  · exfalso; linarith

private lemma bumpCutoffInv_nonneg (t : ℝ) : 0 ≤ bumpCutoffInv t := by
  dsimp only [bumpCutoffInv]; split_ifs
  · exact le_rfl
  · exact div_nonneg (Real.smoothTransition.nonneg _) (by linarith)

private lemma bumpCutoffInv_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpCutoffInv t = t⁻¹ := by
  dsimp only [bumpCutoffInv]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (ht.trans h) (by norm_num),
    Real.smoothTransition.one_of_one_le (by linarith), one_div]

private lemma mul_bumpCutoffInv_le_one {t : ℝ} : t * bumpCutoffInv t ≤ 1 := by
  dsimp only [bumpCutoffInv]; split_ifs
  · rw [mul_zero]; exact zero_le_one
  · rw [mul_div_cancel₀ _ (by linarith)]; exact Real.smoothTransition.le_one _

private lemma contDiff_bumpCutoffInv (N : ℕ) : ContDiff ℝ (N : ℕ) bumpCutoffInv := by
  rw [contDiff_iff_contDiffAt]; intro t; rcases lt_or_ge t (1 / 2) with ht | ht
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht) fun y hy ↦ by
        dsimp only [bumpCutoffInv]; exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hy) h)
  · have hg : ContDiffAt ℝ (N : ℕ) (fun y : ℝ ↦ Real.smoothTransition (2 * y - 1) / y) t :=
      (((Real.smoothTransition.contDiff (n := N)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).div
        contDiffAt_id (by linarith)
    refine hg.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (by linarith : (1 / 3 : ℝ) < t)) fun y hy ↦ ?_)
    dsimp only [bumpCutoffInv]; split_ifs with hy2
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]
    · rfl

private noncomputable def bump1D (isUnit : Bool) : ContDiffBump (0 : ℝ) :=
  if isUnit then ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  else ⟨1 / 2, 9 / 8, by norm_num, by norm_num⟩

private noncomputable def thetaProd (n : ℕ) (u : Bool) (x : Fin n → ℝ) : ℝ :=
  ∏ l : Fin n, bump1D u (x l)

private lemma thetaProd_nonneg {n : ℕ} (u : Bool) (x : Fin n → ℝ) : 0 ≤ thetaProd n u x :=
  Finset.prod_nonneg fun _ _ ↦ (bump1D u).nonneg

private lemma thetaProd_le_one {n : ℕ} (u : Bool) (x : Fin n → ℝ) : thetaProd n u x ≤ 1 :=
  (Finset.prod_induction (fun l ↦ bump1D u (x l)) (fun a ↦ 0 ≤ a ∧ a ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
      ⟨mul_nonneg ha0 hb0, (mul_le_mul_of_nonneg_right ha1 hb0).trans (by linarith)⟩)
    ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ ⟨(bump1D u).nonneg, (bump1D u).le_one⟩).2

private lemma thetaProd_eq_one {n : ℕ} {u : Bool} {x : Fin n → ℝ}
    (h : ∀ l, |x l| ≤ (bump1D u).rIn) : thetaProd n u x = 1 :=
  Finset.prod_eq_one fun l _ ↦ (bump1D u).one_of_mem_closedBall (by simpa [Real.dist_eq] using h l)

private lemma thetaProd_eq_zero_of_le {n : ℕ} {u : Bool} {x : Fin n → ℝ}
    (h : ∃ l, (bump1D u).rOut ≤ |x l|) : thetaProd n u x = 0 := by
  rcases h with ⟨l, hl⟩
  exact Finset.prod_eq_zero (Finset.mem_univ l)
    ((bump1D u).zero_of_le_dist (by simpa [Real.dist_eq]))

private lemma contDiff_thetaProd (n : ℕ) (u : Bool) (N : ℕ) : ContDiff ℝ (N : ℕ) (thetaProd n u) :=
  contDiff_prod fun l _ ↦ ((bump1D u).contDiff (n := N)).comp (contDiff_apply ℝ _ l)

private lemma exists_thetaProd_deriv_bound (n s : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (u : Bool) (d : ℕ), d ≤ s + 1 → ∀ x : Fin n → ℝ,
      ‖iteratedFDeriv ℝ d (thetaProd n u) x‖ ≤ B := by
  have hcs : ∀ u : Bool, HasCompactSupport (thetaProd n u) := fun u ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → ℝ) 2)
      fun x hx ↦ (Metric.mem_closedBall.mpr <| by
        rw [dist_zero_right]; refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun l ↦ ?_
        by_contra hgt; push Not at hgt; rw [Real.norm_eq_abs] at hgt
        exact hx (thetaProd_eq_zero_of_le ⟨l, (by cases u <;> norm_num [bump1D] :
          (bump1D u).rOut ≤ 2).trans hgt.le⟩))
  obtain ⟨B₁, _, hB₁⟩ :=
    (hcs true).exists_bound_iteratedFDeriv_of_contDiff (contDiff_thetaProd n true (s + 1))
  obtain ⟨B₂, _, hB₂⟩ :=
    (hcs false).exists_bound_iteratedFDeriv_of_contDiff (contDiff_thetaProd n false (s + 1))
  exact ⟨max 1 (max B₁ B₂), le_max_left 1 _, fun u d hd x ↦ by
    cases u <;> [exact (hB₂ d hd x).trans ((le_max_right B₁ B₂).trans (le_max_right 1 _));
      exact (hB₁ d hd x).trans ((le_max_left B₁ B₂).trans (le_max_right 1 _))]⟩

private noncomputable def whitneyTheta {n : ℕ} (w : ℕ × (Fin n → ℤ)) (x : Fin n → ℝ) : ℝ :=
  thetaProd n (decide (w.1 = 0)) (fun l ↦ (x l - whitneyCenter w l) / ((2 ^ w.1 : ℕ) : ℝ))

private lemma whitneyTheta_nonneg {n : ℕ} (w : ℕ × (Fin n → ℤ)) (x : Fin n → ℝ) :
    0 ≤ whitneyTheta w x := thetaProd_nonneg _ _

private lemma whitneyTheta_le_one {n : ℕ} (w : ℕ × (Fin n → ℤ)) (x : Fin n → ℝ) :
    whitneyTheta w x ≤ 1 := thetaProd_le_one _ _

private lemma contDiff_whitneyTheta {n : ℕ} (w : ℕ × (Fin n → ℤ)) (N : ℕ) :
    ContDiff ℝ (N : ℕ) (whitneyTheta w) := by
  rw [show whitneyTheta w = fun x ↦ thetaProd n (decide (w.1 = 0))
      (((2 ^ w.1 : ℕ) : ℝ)⁻¹ • (x - whitneyCenter w)) from funext fun x ↦ by
    dsimp only [whitneyTheta]; congr 1; ext l; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]]
  exact (contDiff_thetaProd n _ N).comp ((contDiff_id.sub contDiff_const).const_smul _)

private noncomputable def whitneyClosedBox {n : ℕ} (w : ℕ × (Fin n → ℤ)) : Set (Fin n → ℝ) :=
  if w.1 = 0 then {x | ∀ l : Fin n, |x l - (w.2 l : ℝ)| ≤ 3 / 8}
  else {x | ∀ l : Fin n, |x l - whitneyCenter w l| ≤ (9 / 8 : ℝ) * ((2 ^ w.1 : ℕ) : ℝ)}

private lemma isClosed_whitneyClosedBox {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    IsClosed (whitneyClosedBox w) := by
  have h : ∀ (c : Fin n → ℝ) (r : ℝ), IsClosed {x : Fin n → ℝ | ∀ l : Fin n, |x l - c l| ≤ r} :=
    fun c r ↦ by
      rw [show {x : Fin n → ℝ | ∀ l : Fin n, |x l - c l| ≤ r} =
          ⋂ l : Fin n, {x : Fin n → ℝ | |x l - c l| ≤ r} by ext x; simp]
      exact isClosed_iInter fun l ↦ isClosed_le
        (continuous_abs.comp ((continuous_apply l).sub continuous_const)) continuous_const
  dsimp only [whitneyClosedBox]; split_ifs <;> exact h _ _

private lemma whitneyClosedBox_subset_whitneyVBox {n : ℕ} (w : ℕ × (Fin n → ℤ)) :
    whitneyClosedBox w ⊆ whitneyVBox w := fun x hx ↦ by
  by_cases h0 : w.1 = 0
  · simp only [whitneyClosedBox, h0, ↓reduceIte, Set.mem_ofPred_eq, mem_whitneyVBox,
      whitneyCenter_zero] at hx ⊢
    exact fun l ↦ (hx l).trans_lt (by norm_num)
  · simp only [whitneyClosedBox, h0, ↓reduceIte, Set.mem_ofPred_eq, mem_whitneyVBox] at hx ⊢
    have hL : (0 : ℝ) < ((2 ^ w.1 : ℕ) : ℝ) := by exact_mod_cast pow_pos two_pos w.1
    exact fun l ↦ (hx l).trans_lt (by nlinarith)

private lemma whitneyTheta_eq_zero_of_notMem_closedBox {n : ℕ} {w : ℕ × (Fin n → ℤ)}
    {x : Fin n → ℝ} (hx : x ∉ whitneyClosedBox w) : whitneyTheta w x = 0 := by
  dsimp only [whitneyClosedBox, whitneyTheta] at hx ⊢
  have hL : (0 : ℝ) < ((2 ^ w.1 : ℕ) : ℝ) := by exact_mod_cast pow_pos two_pos w.1
  refine thetaProd_eq_zero_of_le ?_; split_ifs at hx with h0
  · simp only [Set.mem_ofPred_eq, not_forall] at hx; obtain ⟨l, hl⟩ := hx; refine ⟨l, ?_⟩
    have hrOut : (bump1D (decide (w.1 = 0))).rOut = 3 / 8 := by simp [bump1D, h0]
    rw [hrOut, whitneyCenter_zero h0, h0, pow_zero, Nat.cast_one, div_one]
    exact (not_le.mp hl).le
  · simp only [Set.mem_ofPred_eq, not_forall] at hx; obtain ⟨l, hl⟩ := hx; push Not at hl
    have hrOut : (bump1D (decide (w.1 = 0))).rOut = 9 / 8 := by simp [bump1D, h0]
    exact ⟨l, by rw [hrOut, abs_div, abs_of_pos hL, le_div_iff₀ hL]; exact hl.le⟩

private lemma whitneyTheta_eq_zero_of_notMem_vbox {n : ℕ} {w : ℕ × (Fin n → ℤ)}
    {x : Fin n → ℝ} (hx : x ∉ whitneyVBox w) : whitneyTheta w x = 0 :=
  whitneyTheta_eq_zero_of_notMem_closedBox fun h ↦ hx (whitneyClosedBox_subset_whitneyVBox w h)

private lemma whitneyTheta_eq_one_of_mem_cube {n : ℕ} {w : ℕ × (Fin n → ℤ)}
    {j : Fin n → ℤ} (hj : j ∈ whitneyCube w) : whitneyTheta w (fun l ↦ (j l : ℝ)) = 1 := by
  dsimp only [whitneyTheta]; refine thetaProd_eq_one fun l ↦ ?_; by_cases h0 : w.1 = 0
  · dsimp only [whitneyCube] at hj; rw [h0, discreteDyadicCube_zero, Finset.mem_singleton] at hj
    subst hj; simp [whitneyCenter, bump1D, h0]
  · have hL : (0 : ℝ) < ((2 ^ w.1 : ℕ) : ℝ) := by exact_mod_cast pow_pos two_pos w.1
    have hjl := mem_discreteDyadicCube_real.mp hj l
    have hrIn : (bump1D (decide (w.1 = 0))).rIn = 1 / 2 := by simp [bump1D, h0]
    rw [hrIn, whitneyCenter_of_pos (Nat.pos_of_ne_zero h0), abs_div, abs_of_pos hL, div_le_iff₀ hL,
      abs_le]
    constructor <;> linarith

private lemma whitneyTheta_eq_zero_of_notMem_star {n : ℕ} {w : ℕ × (Fin n → ℤ)}
    {j : Fin n → ℤ} (hj : j ∉ whitneyStar w) : whitneyTheta w (fun l ↦ (j l : ℝ)) = 0 :=
  whitneyTheta_eq_zero_of_notMem_vbox fun h ↦ hj (mem_whitneyStar_of_mem_whitneyVBox_int h)

private lemma norm_iteratedFDeriv_whitneyTheta_comp {n s : ℕ} {B M_R : ℝ} (_hB : 0 ≤ B)
    (hMR : 1 ≤ M_R) (hB_bd : ∀ u d, d ≤ s + 1 → ∀ x : Fin n → ℝ,
      ‖iteratedFDeriv ℝ d (thetaProd n u) x‖ ≤ B)
    (w : ℕ × (Fin n → ℤ)) (y : Fin n → ℝ) {R : ℝ} (hR : 0 < R)
    (hR_le : R ≤ M_R * ((2 ^ w.1 : ℕ) : ℝ)) {d : ℕ} (hd : d ≤ s + 1) (x : Fin n → ℝ) :
    ‖iteratedFDeriv ℝ d (fun z : Fin n → ℝ ↦ whitneyTheta w (y - R • z)) x‖ ≤ M_R ^ d * B := by
  let L : ℝ := ((2 ^ w.1 : ℕ) : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; exact_mod_cast pow_pos two_pos w.1
  let c_s : ℝ := -R / L
  have hc_abs : |c_s| ≤ M_R := by
    dsimp only [c_s]; rwa [abs_div, abs_neg, abs_of_pos hR, abs_of_pos hL_pos, div_le_iff₀ hL_pos]
  let base := thetaProd n (decide (w.1 = 0)); let a₀ : Fin n → ℝ :=
    fun l ↦ (y l - whitneyCenter w l) / L
  have heq : (fun z : Fin n → ℝ ↦ whitneyTheta w (y - R • z)) =
      fun z ↦ (fun u ↦ base (a₀ + u)) (c_s • z) := by
    ext z; dsimp only [whitneyTheta, base, a₀, c_s]; congr 1; ext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [L]; ring
  have hsm := congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (E := Fin n → ℝ) (F := ℝ)
    (f := fun u ↦ base (a₀ + u)) c_s
    (((contDiff_thetaProd n _ (s + 1)).comp
      (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast hd))) x
  rw [heq, hsm, iteratedFDeriv_comp_add_left, norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hc_abs d) (hB_bd _ d hd _)
    (norm_nonneg _) (pow_nonneg (by linarith) d)

/-- Smooth Whitney partition-of-unity function `η_w(x)` relative to a finite collection `W`. -/
noncomputable def whitneyEta {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ)))
    (w : ℕ × (Fin n → ℤ)) (x : Fin n → ℝ) : ℝ :=
  whitneyTheta w x * bumpCutoffInv (∑ m ∈ W, whitneyTheta m x)

@[simp] theorem whitneyEta_empty {n : ℕ} (w : ℕ × (Fin n → ℤ)) (x : Fin n → ℝ) :
    whitneyEta ∅ w x = 0 := by
  simp [whitneyEta, bumpCutoffInv_zero]

/-- Nonnegativity of the Whitney partition-of-unity function `whitneyEta`. -/
theorem whitneyEta_nonneg {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ))) (w : ℕ × (Fin n → ℤ))
    (x : Fin n → ℝ) : 0 ≤ whitneyEta W w x :=
  mul_nonneg (whitneyTheta_nonneg w x) (bumpCutoffInv_nonneg _)

/-- Upper bound `whitneyEta W w x ≤ 1` whenever `w ∈ W`. -/
theorem whitneyEta_le_one {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ))) {w : ℕ × (Fin n → ℤ)}
    (hw : w ∈ W) (x : Fin n → ℝ) : whitneyEta W w x ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ ↦ whitneyTheta_nonneg m x) hw)
    (bumpCutoffInv_nonneg _)).trans mul_bumpCutoffInv_le_one

/-- Smoothness `ContDiff ℝ N (whitneyEta W w)` for all orders `N : ℕ`. -/
theorem contDiff_whitneyEta {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ)))
    (w : ℕ × (Fin n → ℤ)) (N : ℕ) : ContDiff ℝ (N : ℕ) (whitneyEta W w) :=
  (contDiff_whitneyTheta w N).mul
    ((contDiff_bumpCutoffInv N).comp (ContDiff.sum fun m _ ↦ contDiff_whitneyTheta m N))

/-- Lattice support property: `whitneyEta W w j = 0` for `j ∉ whitneyStar w`. -/
theorem whitneyEta_eq_zero_of_notMem_star {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ)))
    (w : ℕ × (Fin n → ℤ)) {j : Fin n → ℤ} (hj : j ∉ whitneyStar w) :
    whitneyEta W w (fun l ↦ (j l : ℝ)) = 0 := by
  rw [whitneyEta, whitneyTheta_eq_zero_of_notMem_star hj, zero_mul]

/-- Euclidean support property: `whitneyEta W w x = 0` for `x ∉ whitneyVBox w`. -/
theorem whitneyEta_eq_zero_of_notMem_vbox {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ)))
    (w : ℕ × (Fin n → ℤ)) {x : Fin n → ℝ} (hx : x ∉ whitneyVBox w) :
    whitneyEta W w x = 0 := by
  rw [whitneyEta, whitneyTheta_eq_zero_of_notMem_vbox hx, zero_mul]

/-- Partition-of-unity identity `∑ w ∈ whitneyCubes s Ω, whitneyEta ... w j = 1` on `Ω`. -/
theorem sum_whitneyEta_eq_one {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (Ω : Finset (Fin n → ℤ))
    {j : Fin n → ℤ} (hj : j ∈ Ω) :
    ∑ w ∈ whitneyCubes s Ω, whitneyEta (whitneyCubes s Ω) w (fun l ↦ (j l : ℝ)) = 1 := by
  obtain ⟨w₀, hw₀, hjw₀⟩ := (whitneyCubes_partition hn s Ω).2.1 j hj
  have h1_le : 1 ≤ ∑ m ∈ whitneyCubes s Ω, whitneyTheta m (fun l ↦ (j l : ℝ)) :=
    (whitneyTheta_eq_one_of_mem_cube hjw₀).symm.trans_le
      (Finset.single_le_sum (fun m _ ↦ whitneyTheta_nonneg m _) hw₀)
  simp only [whitneyEta, ← Finset.sum_mul, bumpCutoffInv_of_one_le h1_le]
  exact mul_inv_cancel₀ (by linarith)

/-- Global sub-partition bound `∑ w ∈ W, whitneyEta W w x ≤ 1` for every `x : Fin n → ℝ`. -/
theorem sum_whitneyEta_le_one {n : ℕ} (W : Finset (ℕ × (Fin n → ℤ))) (x : Fin n → ℝ) :
    ∑ w ∈ W, whitneyEta W w x ≤ 1 := by
  simp only [whitneyEta, ← Finset.sum_mul]
  exact mul_bumpCutoffInv_le_one

/-- Uniform positive lower bound for `whitneyEta (whitneyCubes s Ω) w j` on `whitneyCube w`. -/
theorem whitneyEta_ge_of_mem_cube {n : ℕ} (hn : 1 ≤ n) (s : ℕ) (Ω : Finset (Fin n → ℤ))
    {w : ℕ × (Fin n → ℤ)} (hw : w ∈ whitneyCubes s Ω) {j : Fin n → ℤ} (hj : j ∈ whitneyCube w) :
    ((((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n : ℕ) : ℝ)⁻¹ ≤
      whitneyEta (whitneyCubes s Ω) w (fun l ↦ (j l : ℝ)) := by
  classical
  let x : Fin n → ℝ := fun l ↦ (j l : ℝ)
  let F := (whitneyCubes s Ω).filter fun m ↦ x ∈ whitneyVBox m
  have hx_w : x ∈ whitneyVBox w := whitneyCube_mem_whitneyVBox hj
  have hF_sub : F ⊆ (whitneyCubes s Ω).filter fun m ↦ (whitneyVBox w ∩ whitneyVBox m).Nonempty :=
    fun m hm ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, ⟨x, hx_w,
      (Finset.mem_filter.mp hm).2⟩⟩
  have hsum_eq : ∑ m ∈ whitneyCubes s Ω, whitneyTheta m x = ∑ m ∈ F, whitneyTheta m x := by
    symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦
      whitneyTheta_eq_zero_of_notMem_vbox fun h ↦ hm (Finset.mem_filter.mpr ⟨‹_›, h⟩)
  have hsum_le : ∑ m ∈ whitneyCubes s Ω, whitneyTheta m x ≤
      (((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n : ℕ) := by
    rw [hsum_eq]
    calc ∑ m ∈ F, whitneyTheta m x ≤ ∑ _m ∈ F, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ whitneyTheta_le_one m x
      _ = (F.card : ℝ) := by simp
      _ ≤ _ := by
          exact_mod_cast (Finset.card_le_card hF_sub).trans (whitneyVBox_neighbor_card_le hn hw)
  have h1_le : 1 ≤ ∑ m ∈ whitneyCubes s Ω, whitneyTheta m x :=
    (whitneyTheta_eq_one_of_mem_cube hj).symm.trans_le
      (Finset.single_le_sum (fun m _ ↦ whitneyTheta_nonneg m x) hw)
  dsimp only [whitneyEta]; rw [whitneyTheta_eq_one_of_mem_cube hj, one_mul,
    bumpCutoffInv_of_one_le h1_le]
  exact inv_anti₀ (by linarith) hsum_le

/-- Uniform rescaled `C^{s+1}` derivative bound for
`z ↦ whitneyEta (whitneyCubes s Ω) w (y - R • z)` whenever `0 < R ≤ M_R * 2^{w.1}`. -/
theorem exists_whitneyEta_rescaled_deriv_bound (n s : ℕ) (hn : 1 ≤ n)
    {M_R : ℝ} (hMR : 1 ≤ M_R) :
    ∃ C_η > (0 : ℝ), ∀ (Ω : Finset (Fin n → ℤ)) (w : ℕ × (Fin n → ℤ)),
      w ∈ whitneyCubes s Ω → ∀ (y : Fin n → ℝ) (R : ℝ), 0 < R →
        R ≤ M_R * ((2 ^ w.1 : ℕ) : ℝ) → ∀ d ≤ s + 1, ∀ x : Fin n → ℝ,
          ‖iteratedFDeriv ℝ d (fun z ↦ whitneyEta (whitneyCubes s Ω) w (y - R • z)) x‖ ≤ C_η := by
  classical
  obtain ⟨B, hB1, hB_bd⟩ := exists_thetaProd_deriv_bound n s
  let M_nb := ((2 * (s + 1)) * (14 * (s + 1) + 9)) ^ n
  have hcd_sig :
      ContDiffOn ℝ (s + 1 : ℕ) bumpCutoffInv (Set.Ioo (-1 : ℝ) ((M_nb + 1 : ℕ) : ℝ)) :=
    (contDiff_bumpCutoffInv (s + 1)).contDiffOn
  have hK_sub : Set.Icc (0 : ℝ) (M_nb : ℝ) ⊆ Set.Ioo (-1 : ℝ) ((M_nb + 1 : ℕ) : ℝ) :=
    fun t ⟨ht0, ht1⟩ ↦ ⟨by linarith, by push_cast at ht1 ⊢; linarith⟩
  obtain ⟨C_sig, _, hCsig⟩ :=
    hcd_sig.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_Ioo isCompact_Icc hK_sub
  let M_R' := 2 * ((s : ℝ) + 1) * M_R
  have hMR' : 1 ≤ M_R' := by nlinarith [(show (1 : ℝ) ≤ 2 * ((s : ℝ) + 1) by linarith)]
  let D_S := max 1 ((M_nb : ℝ) * (M_R' ^ (s + 1) * B))
  let C_f := ((s + 1).factorial : ℝ) * C_sig * D_S ^ (s + 1); let C_g := M_R ^ (s + 1) * B
  refine ⟨max 1 (2 ^ (s + 1) * C_f * C_g), zero_lt_one.trans_le (le_max_left 1 _),
    fun Ω w hw y R hR hR_le d hd x ↦ ?_⟩
  let W := whitneyCubes s Ω; let aff : (Fin n → ℝ) → Fin n → ℝ := fun z ↦ y - R • z
  have haff_cont : Continuous aff :=
    continuous_const.sub ((continuous_const : Continuous fun _ : Fin n → ℝ ↦ R).smul continuous_id)
  let U := aff ⁻¹' whitneyVBox w; let K := aff ⁻¹' whitneyClosedBox w
  have hU_open : IsOpen U := (isOpen_whitneyVBox w).preimage haff_cont
  have hKU : K ⊆ U := Set.preimage_mono (whitneyClosedBox_subset_whitneyVBox w)
  let N_w := W.filter fun m ↦ (whitneyVBox w ∩ whitneyVBox m).Nonempty
  let f := fun z ↦ bumpCutoffInv (∑ m ∈ W, whitneyTheta m (aff z))
  let f_N := fun z ↦ bumpCutoffInv (∑ m ∈ N_w, whitneyTheta m (aff z))
  let g := fun z ↦ whitneyTheta w (aff z)
  have hgK : tsupport g ⊆ K :=
    ((isClosed_whitneyClosedBox w).preimage haff_cont).closure_subset_iff.mpr fun z hz ↦ by
      by_contra hnot; exact hz (whitneyTheta_eq_zero_of_notMem_closedBox hnot)
  have haff_cd : ContDiff ℝ (s + 1 : ℕ) aff := contDiff_const.sub (contDiff_id.const_smul R)
  have hf_cd : ContDiffOn ℝ (s + 1 : ℕ) f U := ((contDiff_bumpCutoffInv (s + 1)).comp
    (ContDiff.sum fun m _ ↦ (contDiff_whitneyTheta m (s + 1)).comp haff_cd)).contDiffOn
  have hg_cd : ContDiff ℝ (s + 1 : ℕ) g := (contDiff_whitneyTheta w (s + 1)).comp haff_cd
  have hgD : ∀ i ≤ d, ∀ z : Fin n → ℝ, ‖iteratedFDeriv ℝ i g z‖ ≤ C_g := fun i hi z ↦
    (norm_iteratedFDeriv_whitneyTheta_comp
      (by linarith) hMR hB_bd w y hR hR_le (hi.trans hd) z).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hMR (hi.trans hd)) (by linarith))
  have hf_eqOn : Set.EqOn f f_N U := fun z hz ↦ by
    dsimp only [f, f_N]; congr 1; symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmN ↦
      whitneyTheta_eq_zero_of_notMem_vbox fun hm_box ↦ hmN (Finset.mem_filter.mpr ⟨hm, ⟨aff z, hz,
        hm_box⟩⟩)
  have hfC : ∀ i ≤ d, ∀ z ∈ K, ‖iteratedFDeriv ℝ i f z‖ ≤ C_f := fun i hi z hzK ↦ by
    have hEq_nhds : f =ᶠ[𝓝 z] f_N := eventually_of_mem (hU_open.mem_nhds (hKU hzK)) hf_eqOn
    rw [(hEq_nhds.iteratedFDeriv (𝕜 := ℝ) i).self_of_nhds]
    let S_N : (Fin n → ℝ) → ℝ := fun u ↦ ∑ m ∈ N_w, whitneyTheta m (aff u)
    have hSN_mem : S_N z ∈ Set.Icc (0 : ℝ) (M_nb : ℝ) :=
      ⟨Finset.sum_nonneg fun m _ ↦ whitneyTheta_nonneg m _, by
        calc ∑ m ∈ N_w, whitneyTheta m (aff z) ≤ ∑ _m ∈ N_w, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ whitneyTheta_le_one m _
          _ = (N_w.card : ℝ) := by simp
          _ ≤ (M_nb : ℝ) := by exact_mod_cast whitneyVBox_neighbor_card_le hn hw⟩
    have hSN_cd : ContDiff ℝ (s + 1 : ℕ) S_N :=
      ContDiff.sum fun m _ ↦ (contDiff_whitneyTheta m (s + 1)).comp haff_cd
    have hSN_deriv : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j S_N z‖ ≤ D_S ^ j := fun j hj1 hji ↦ by
      have hsum_j := congrFun (iteratedFDeriv_sum (u := N_w) (i := j) (f :=
        fun m u ↦ whitneyTheta m (aff u))
        fun m _ ↦ ((contDiff_whitneyTheta m (s + 1)).comp haff_cd).of_le
          (by exact_mod_cast (hji.trans (hi.trans hd)))) z
      dsimp only [S_N]; rw [hsum_j, Finset.sum_apply]
      calc ‖∑ m ∈ N_w, iteratedFDeriv ℝ j (fun u ↦ whitneyTheta m (aff u)) z‖
          ≤ ∑ m ∈ N_w, ‖iteratedFDeriv ℝ j (fun u ↦ whitneyTheta m (aff u)) z‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ N_w, (M_R' ^ (s + 1) * B) := Finset.sum_le_sum fun m hm ↦ by
            obtain ⟨u₀, hu₀w, hu₀m⟩ := (Finset.mem_filter.mp hm).2
            have hLm : ((2 ^ w.1 : ℕ) : ℝ) ≤ 2 * ((s : ℝ) + 1) * ((2 ^ m.1 : ℕ) : ℝ) := by
              exact_mod_cast whitneyVBox_scale_le hn (Subset.refl Ω)
                (Finset.mem_filter.mp hm).1 hw ⟨u₀, hu₀m, hu₀w⟩
            have hRm : R ≤ M_R' * ((2 ^ m.1 : ℕ) : ℝ) :=
              hR_le.trans ((mul_le_mul_of_nonneg_left hLm (by linarith)).trans_eq
                (by dsimp only [M_R']; ring))
            exact (norm_iteratedFDeriv_whitneyTheta_comp (by linarith) hMR' hB_bd m y hR hRm
              (hji.trans (hi.trans hd)) z).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hMR' (hji.trans (hi.trans hd))) (by linarith))
        _ = (N_w.card : ℝ) * (M_R' ^ (s + 1) * B) := by simp
        _ ≤ (M_nb : ℝ) * (M_R' ^ (s + 1) * B) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast whitneyVBox_neighbor_card_le hn hw)
              (by positivity)
        _ ≤ D_S ^ j := (le_max_right 1 _).trans
            ((pow_one D_S).symm.le.trans (pow_le_pow_right₀ (le_max_left 1 _) hj1))
    have hcomp := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
      ((contDiff_bumpCutoffInv (s + 1)).contDiffAt.of_le (by exact_mod_cast (hi.trans hd)))
      (hSN_cd.contDiffAt.of_le (by exact_mod_cast (hi.trans hd)))
      (fun j hj ↦ hCsig j (hj.trans (hi.trans hd)) _ hSN_mem) hSN_deriv
    refine hcomp.trans ?_
    have hfac_le : (i.factorial : ℝ) ≤ ((s + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (hi.trans hd)
    have hDS_le : D_S ^ i ≤ D_S ^ (s + 1) := pow_le_pow_right₀ (le_max_left 1 _) (hi.trans hd)
    dsimp only [C_f]; gcongr
  rw [show (fun z ↦ whitneyEta (whitneyCubes s Ω) w (y - R • z)) = fun z ↦ f z * g z from
    funext fun z ↦ mul_comm _ _]
  refine (TauCeti.norm_iteratedFDeriv_mul_le_of_tsupport_subset hU_open hKU hf_cd hg_cd hgK
    (by exact_mod_cast hd) (by positivity) hfC hgD x).trans ?_
  calc 2 ^ d * C_f * C_g ≤ 2 ^ (s + 1) * C_f * C_g := by gcongr; exact one_le_two
    _ ≤ max 1 (2 ^ (s + 1) * C_f * C_g) := le_max_right 1 _

end SmoothPartition

end PaperLib.BozaCarroDiscreteHardy
