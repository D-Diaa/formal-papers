/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.NearSteinbergHull

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDeltaLaplacian

/-!
# Near-Steinberg Converse Criterion and Vertex Characterization Assembly

This module proves the converse direction of the Liu–Truong–Xiao–Zhao near-Steinberg criterion
on `\underline{\Delta}_{k_0}` and assembles all five parts of the near-Steinberg vertex
characterization (`ghostNearSteinbergVertices`) from the local deformations, degree increment
monotonicity, `Δ - Δ'` quadratic lower bounds, and `Δ / Δ'` duality reflection.

## Main definitions

This module introduces no new definitions; it proves theorems on the canonical carriers
`ModularForm.GhostSeries.IsGhostDeltaVertex`, `ModularForm.GhostSeries.nearSteinbergInterval`,
`ModularForm.GhostSeries.IsGhostPolygonVertex`, and `ModularForm.GhostSeries.ghostExp`.

## Main results

* `PaperLib.ModularForm.GhostSeries.exists_mem_nearSteinberg_of_not_isGhostDeltaVertex`: if
  `0 ≤ ℓ < (d_{k_0}^{new} / 2).toNat` is not a vertex of `\underline{\Delta}_{k_0}`, then
  `\frac{1}{2} d_{k_0}^{Iw} + ℓ ∈ nS_{w_{k_0}, k_1}` for some `k_1 > k_0`, and
  `\frac{1}{2} d_{k_0}^{Iw} - ℓ ∈ nS_{w_{k_0}, k_2}` for some `k_2 < k_0`.
* `PaperLib.ModularForm.GhostSeries.ghostNearSteinbergVertices`: full five-part assembly of the
  near-Steinberg exclusion, vertex characterization, interval nestedness, `\underline{\Delta}_{k_0}`
  non-vertex criterion, and multiplicity affine linearity theorem.

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Proposition 5.16, Theorem 5.19,
  and Proposition 5.26.
-/

public section

open ModularForm.GhostSeries Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

private lemma padicNormAddVal_sub_comm {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] (x y : K) :
    padicNormAddVal p K (x - y) = padicNormAddVal p K (y - x) := by
  by_cases hxy : x - y = 0
  · have hyx : y - x = 0 := by rw [← neg_sub x y, hxy, neg_zero]
    simp [hxy, hyx]
  · have hyx : y - x ≠ 0 := by intro h; exact hxy (by rw [← neg_sub y x, h, neg_zero])
    rw [padicNormAddVal_apply_of_ne_zero hxy, padicNormAddVal_apply_of_ne_zero hyx,
      norm_sub_rev]

private lemma ghostSupportBound_mono_nat {p m n : ℕ} (hmn : m ≤ n) :
    ghostSupportBound p m ≤ ghostSupportBound p n := by
  rw [ghostSupportBound_eq, ghostSupportBound_eq]
  exact Nat.mul_le_mul_left (p + 1) (by omega)

private lemma unitSlope_ghostDeltaSeq_eq_increment {p : ℕ} [Fact p.Prime] (a s k₀ j : ℕ)
    (hj : 1 ≤ j) :
    TauCeti.unitSlope (ghostDeltaSeq p a s k₀)
        (((newClassicalRank p a s k₀ / 2).toNat + j) - 1) =
      ghostDeltaIncrement p a s k₀ j := by
  set L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  rw [TauCeti.unitSlope_def, ghostDeltaIncrement_eq, ghostDelta_eq, ghostDelta_eq]
  dsimp only
  have h1 : (((L_max + j - 1 : ℕ) + 1 : ℕ)) = ((L_max : ℤ) + (j : ℤ)).toNat := by omega
  have h2 : (L_max + j - 1 : ℕ) = ((L_max : ℤ) + ((j : ℤ) - 1)).toNat := by omega
  change (ghostDeltaSeq p a s k₀ ((L_max + j - 1) + 1)).untop₀ -
      (ghostDeltaSeq p a s k₀ (L_max + j - 1)).untop₀ =
    (ghostDeltaSeq p a s k₀ ((L_max : ℤ) + (j : ℤ)).toNat).untop₀ -
      (ghostDeltaSeq p a s k₀ ((L_max : ℤ) + ((j : ℤ) - 1)).toNat).untop₀
  rw [h1, h2]

private lemma ghostDeltaIncrement_const_on_nonvertex {p : ℕ} [Fact p.Prime] {a s k₀ : ℕ}
    (ℓ_lo ℓ_hi : ℕ) (hℓ_lt : ℓ_lo < ℓ_hi)
    (hℓ_hi_le : ℓ_hi ≤ (newClassicalRank p a s k₀ / 2).toNat)
    (hnonvtx : ∀ j : ℕ, ℓ_lo < j → j < ℓ_hi → ¬ IsGhostDeltaVertex p a s k₀ (j : ℤ)) :
    ∀ j : ℕ, ℓ_lo + 1 ≤ j → j ≤ ℓ_hi →
      ghostDeltaIncrement p a s k₀ j = ghostDeltaIncrement p a s k₀ ℓ_hi := by
  set L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  have hnew_nn : 0 ≤ newClassicalRank p a s k₀ := by
    by_contra hneg
    have : L_max = 0 := by dsimp [L_max]; omega
    omega
  have hnew_even : newClassicalRank p a s k₀ = 2 * (L_max : ℤ) := by
    have hdef := newClassicalRank_eq p a s k₀
    dsimp [L_max]; omega
  have hstep : ∀ j : ℕ, ℓ_lo + 1 ≤ j → j < ℓ_hi →
      ghostDeltaIncrement p a s k₀ j = ghostDeltaIncrement p a s k₀ (j + 1) := by
    intro j hj1 hj2
    have h1j : 1 ≤ j := by omega
    have hj_lt_L : j < L_max := lt_of_lt_of_le hj2 hℓ_hi_le
    have hmono := ghostDeltaIncrement_mono (p := p) a s k₀ h1j (Nat.le_succ j) (by omega)
    have hnv := hnonvtx j (by omega) hj2
    rw [isGhostDeltaVertex_iff] at hnv
    dsimp only at hnv
    push Not at hnv
    have habs_lt : |(j : ℤ)| < (L_max : ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
    have hslope_le := hnv.2 habs_lt
    have hidx1 : ((L_max : ℤ) + (j : ℤ)).toNat - 1 = (L_max + j) - 1 := by omega
    have hidx2 : ((L_max : ℤ) + (j : ℤ)).toNat = (L_max + (j + 1)) - 1 := by omega
    rw [hidx1, hidx2] at hslope_le
    change TauCeti.unitSlope (ghostDeltaSeq p a s k₀)
        (((newClassicalRank p a s k₀ / 2).toNat + (j + 1)) - 1) ≤
      TauCeti.unitSlope (ghostDeltaSeq p a s k₀)
        (((newClassicalRank p a s k₀ / 2).toNat + j) - 1) at hslope_le
    rw [unitSlope_ghostDeltaSeq_eq_increment a s k₀ j h1j,
      unitSlope_ghostDeltaSeq_eq_increment a s k₀ (j + 1) (by omega)] at hslope_le
    exact le_antisymm hmono hslope_le
  have hind : ∀ d j : ℕ, j = ℓ_hi - d → ℓ_lo + 1 ≤ j → j ≤ ℓ_hi →
      ghostDeltaIncrement p a s k₀ j = ghostDeltaIncrement p a s k₀ ℓ_hi := by
    intro d
    induction d with
    | zero =>
      intro j hj _ _
      simp only [Nat.sub_zero] at hj
      rw [hj]
    | succ d ih =>
      intro j hj hj1 hj2
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · rfl
      · have hj_succ : j + 1 = ℓ_hi - d := by omega
        rw [hstep j hj1 hlt, ih (j + 1) hj_succ (by omega) hlt]
  intro j hj1 hj2
  exact hind (ℓ_hi - j) j (by omega) hj1 hj2

private lemma ghostDelta_eq_add_mul_of_interval {p : ℕ} [Fact p.Prime] {a s k₀ : ℕ}
    (ℓ_lo ℓ_hi : ℕ) (hℓ_lt : ℓ_lo < ℓ_hi)
    (hℓ_hi_le : ℓ_hi ≤ (newClassicalRank p a s k₀ / 2).toNat)
    (hnonvtx : ∀ j : ℕ, ℓ_lo < j → j < ℓ_hi → ¬ IsGhostDeltaVertex p a s k₀ (j : ℤ)) :
    ∀ m : ℕ, ℓ_lo ≤ m → m ≤ ℓ_hi →
      ghostDelta p a s k₀ (m : ℤ) =
        ghostDelta p a s k₀ (ℓ_lo : ℤ) +
          ((m - ℓ_lo : ℕ) : ℝ) * ghostDeltaIncrement p a s k₀ ℓ_hi := by
  have hconst := ghostDeltaIncrement_const_on_nonvertex ℓ_lo ℓ_hi hℓ_lt hℓ_hi_le hnonvtx
  have hind : ∀ d m : ℕ, m = ℓ_lo + d → m ≤ ℓ_hi →
      ghostDelta p a s k₀ (m : ℤ) =
        ghostDelta p a s k₀ (ℓ_lo : ℤ) +
          ((m - ℓ_lo : ℕ) : ℝ) * ghostDeltaIncrement p a s k₀ ℓ_hi := by
    intro d
    induction d with
    | zero =>
      intro m hm _
      simp only [Nat.add_zero] at hm
      subst hm
      simp
    | succ d ih =>
      intro m hm hm_le
      have hm1 : m = (ℓ_lo + d) + 1 := by omega
      have hprev := ih (ℓ_lo + d) rfl (by omega)
      have hinc := hconst (ℓ_lo + d + 1) (by omega) (by omega)
      rw [ghostDeltaIncrement_eq] at hinc
      have hsub_cast : ((ℓ_lo + d + 1 : ℕ) : ℤ) - 1 = ((ℓ_lo + d : ℕ) : ℤ) := by omega
      rw [hsub_cast] at hinc
      have hsub1 : (ℓ_lo + d + 1) - ℓ_lo = d + 1 := by omega
      have hsub2 : ℓ_lo + d - ℓ_lo = d := by omega
      rw [hm1, hsub1]
      rw [hsub2] at hprev
      push_cast at hprev hinc ⊢
      linarith
  intro m hm1 hm2
  exact hind (m - ℓ_lo) m (by omega) hm2

private lemma ghostNewtonPolygon_le_padicNormAddVal_of_norm_le_inv_p {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (a s : ℕ) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ ≤ (p : ℝ)⁻¹) (m : ℕ) :
    ghostNewtonPolygon p a s w_star m ≤
      padicNormAddVal p K
        (Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
          (ghostCoeffPoly p a s m)) := by
  set ι : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  set seq : ℕ → WithTop ℝ := fun n ↦
    padicNormAddVal p K (Polynomial.eval₂ ι w_star (ghostCoeffPoly p a s n))
  have hadm : TauCeti.IsAdmissible seq := by
    refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun n ↦ ?_⟩
    dsimp only [seq]
    set cn := Polynomial.eval₂ ι w_star (ghostCoeffPoly p a s n)
    by_cases hcn : cn = 0
    · simp [hcn]
    · rw [padicNormAddVal_apply_of_ne_zero hcn, WithTop.coe_le_coe]
      have hnorm : ‖cn‖ ≤ ((p : ℝ)⁻¹) ^ (ghostCoeffPoly p a s n).natDegree :=
        norm_eval₂_ghostCoeffPoly_le_inv_p hp2 a s n hw
      have hinv_le : (p : ℝ)⁻¹ ≤ 1 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        exact inv_le_one_of_one_le₀ hp1
      have hcn_le1 : ‖cn‖ ≤ 1 :=
        hnorm.trans (pow_le_one₀ (by positivity) hinv_le)
      have hlog_np : Real.log ‖cn‖ ≤ 0 := Real.log_nonpos (norm_nonneg cn) hcn_le1
      have hlogp : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      have hdiv : 0 ≤ -Real.log ‖cn‖ / Real.log (p : ℝ) := div_nonneg (by linarith) hlogp.le
      linarith
  have hle := TauCeti.lowerConvexEnvelope_le hadm m
  rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
  simp_rw [coeff_evalGhostSeries]
  exact hle

private lemma ghostExp_center_add {p a s k₀ L_max : ℕ} (hp : 2 < p) (hs : s < p - 1)
    (hnew : newClassicalRank p a s k₀ = 2 * (L_max : ℤ))
    {r : ℤ} (hr : |r| ≤ (L_max : ℤ)) :
    (ghostExp p a s (((k₀ : ℤ) + 1 - deltaShift p a s + r).toNat) k₀ : ℤ) =
      (L_max : ℤ) - |r| := by
  set c₀ : ℤ := (k₀ : ℤ) + 1 - deltaShift p a s
  set d_ur : ℤ := unramifiedClassicalRank p a s k₀
  set d_iw : ℤ := 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s
  have hur_nn : 0 ≤ d_ur := unramifiedClassicalRank_nonneg_of_lt a hp hs k₀
  have hnew_def := newClassicalRank_eq p a s k₀
  have hc₀_sub : d_ur = c₀ - (L_max : ℤ) := by dsimp [c₀, d_ur] at *; omega
  have hd_iw_eq : d_iw = 2 * c₀ := by dsimp [c₀, d_iw]; ring
  have hm_nonneg : 0 ≤ c₀ + r := by
    have := (abs_le.mp hr).1
    omega
  set m : ℕ := (c₀ + r).toNat
  have hm_cast : (m : ℤ) = c₀ + r := Int.toNat_of_nonneg hm_nonneg
  rw [ghostExp_eq]
  rcases eq_or_lt_of_le hr with heq | hlt
  · have hr_eq : r = (L_max : ℤ) ∨ r = -(L_max : ℤ) := by
      rcases abs_cases r with ⟨_, _⟩ | ⟨_, _⟩ <;> [left; right] <;> omega
    have hL_abs : (L_max : ℤ) - |r| = 0 := by omega
    rw [hL_abs]
    rcases eq_or_ne m 0 with hm0 | hm_pos
    · rw [ite_eq_left hm0]; rfl
    · rw [ite_eq_right hm_pos]
      dsimp only
      have hnot : ¬ (d_ur < (m : ℤ) ∧ (m : ℤ) < d_iw - d_ur) := by
        rcases hr_eq with h1 | h2 <;> omega
      rw [ite_eq_right hnot]
      rfl
  · have hm_pos : m ≠ 0 := by
      have habs := abs_lt.mp hlt
      omega
    have hcond : d_ur < (m : ℤ) ∧ (m : ℤ) < d_iw - d_ur := by
      have habs := abs_lt.mp hlt
      omega
    rw [ite_eq_right hm_pos]
    dsimp only
    rw [ite_eq_left hcond]
    have hmin_eq : min ((m : ℤ) - d_ur) (d_iw - d_ur - (m : ℤ)) = (L_max : ℤ) - |r| := by
      rw [hm_cast, hc₀_sub, hd_iw_eq]
      have halg : min (c₀ + r - (c₀ - (L_max : ℤ))) (2 * c₀ - (c₀ - (L_max : ℤ)) - (c₀ + r)) =
          min ((L_max : ℤ) + r) ((L_max : ℤ) - r) := by
        congr 1 <;> ring
      rw [halg]
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0, min_eq_right (by omega)]
      · rw [abs_of_neg hr0, min_eq_left (by omega)]; ring
    rw [hmin_eq]
    exact Int.toNat_of_nonneg (by omega)

private lemma ghostDeltaPrime_add_eq_sum {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (k₀ B_max : ℕ) (r : ℤ)
    (hB : ghostSupportBound p (((k₀ : ℤ) + 1 - deltaShift p a s + r).toNat) ≤ B_max) :
    ghostDeltaPrime p a s k₀ r + ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (r : ℝ) =
      ∑ k' ∈ (Finset.range B_max).erase k₀,
        (ghostExp p a s (((k₀ : ℤ) + 1 - deltaShift p a s + r).toNat) k' : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) -
              ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
  set m : ℕ := ((k₀ : ℤ) + 1 - deltaShift p a s + r).toNat
  set B_m : ℕ := ghostSupportBound p m
  set w : ℕ → ℚ_[p] := fun k' ↦ ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])
  rw [ghostDeltaPrime_eq]
  have hr_sub : (padicNormAddVal p ℚ_[p]
      (((∏ k' ∈ (Finset.range B_m).erase k₀,
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
          ghostExp p a s m k').eval
        (weightPoint p (ghostWeight p a s k₀ : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
      ∑ k' ∈ (Finset.range B_m).erase k₀,
        (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w k₀ - w k')).untop₀ := by
    have heval_eq :
        (algebraMap ℤ_[p] ℚ_[p]
          ((∏ k' ∈ (Finset.range B_m).erase k₀,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s m k').eval
            (weightPoint p (ghostWeight p a s k₀ : ℤ)))) =
        ∏ k' ∈ (Finset.range B_m).erase k₀, (w k₀ - w k') ^ ghostExp p a s m k' := by
      rw [Polynomial.eval_prod, map_prod]
      refine Finset.prod_congr rfl fun k' _ ↦ ?_
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        map_pow, map_sub, w]
      rfl
    change (padicNormAddVal p ℚ_[p]
      (algebraMap ℤ_[p] ℚ_[p] _)).untop₀ = _
    rw [heval_eq, AddValuation.map_prod]
    have hterm_ne_top : ∀ k' ∈ (Finset.range B_m).erase k₀,
        padicNormAddVal p ℚ_[p] ((w k₀ - w k') ^ ghostExp p a s m k') ≠ ⊤ := by
      intro k' hk'
      have hkne : k₀ ≠ k' := (Finset.mem_erase.mp hk').1.symm
      have hwne := ghostWeight_point_sub_ne_zero (by omega : p ≠ 2) a s hkne
      have hpow_ne : (w k₀ - w k') ^ ghostExp p a s m k' ≠ 0 := pow_ne_zero _ hwne
      rw [padicNormAddVal_apply_of_ne_zero hpow_ne]
      exact WithTop.coe_ne_top
    have huntop_sum : ∀ (S : Finset ℕ) (f : ℕ → WithTop ℝ),
        (∀ x ∈ S, f x ≠ ⊤) → (∑ x ∈ S, f x).untop₀ = ∑ x ∈ S, (f x).untop₀ := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have hx_ne : f x ≠ ⊤ := hf x (Finset.mem_insert_self _ _)
        have hsum_ne : (∑ y ∈ S, f y) ≠ ⊤ := by
          intro htop
          obtain ⟨y, hy, hy_top⟩ := WithTop.sum_eq_top.mp htop
          exact hf y (Finset.mem_insert_of_mem hy) hy_top
        rw [WithTop.untop₀_add hx_ne hsum_ne, ih (fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))]
    rw [huntop_sum _ _ hterm_ne_top]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hkne : k₀ ≠ k' := (Finset.mem_erase.mp hk').1.symm
    have hwne := ghostWeight_point_sub_ne_zero (by omega : p ≠ 2) a s hkne
    exact padicNormAddVal_pow_untop₀ hwne _
  have hsub_sum :
      ∑ k' ∈ (Finset.range B_m).erase k₀,
        (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w k₀ - w k')).untop₀ =
      ∑ k' ∈ (Finset.range B_max).erase k₀,
        (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w k₀ - w k')).untop₀ := by
    refine Finset.sum_subset (Finset.erase_subset_erase k₀ (Finset.range_mono hB)) ?_
    intro k' hk'_mem hk'_not
    have hk'_ge : B_m ≤ k' := by
      have hk1 : k' ∈ Finset.range B_max := Finset.mem_of_mem_erase hk'_mem
      have hk2 : k' ≠ k₀ := (Finset.mem_erase.mp hk'_mem).1
      rw [Finset.mem_range] at hk1
      by_contra hlt
      exact hk'_not (Finset.mem_erase.mpr ⟨hk2, Finset.mem_range.mpr (by omega)⟩)
    rw [ghostExp_eq_zero_of_ge_bound hp ha hs hk'_ge]
    simp
  rw [hr_sub, hsub_sum]
  ring

private lemma exists_nonint_rat_btwn {a b : ℝ} (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ ∀ z : ℤ, (q : ℝ) ≠ (z : ℝ) := by
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_rat_btwn hab
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_rat_btwn (lt_min hr₁_lt (lt_add_one (r₁ : ℝ)))
  have hr₂_lt_b : (r₂ : ℝ) < b := lt_of_lt_of_le hr₂_lt (min_le_left _ _)
  have hr₂_lt_r1 : (r₂ : ℝ) < (r₁ : ℝ) + 1 := lt_of_lt_of_le hr₂_lt (min_le_right _ _)
  by_cases h1 : ∃ z : ℤ, (r₁ : ℝ) = (z : ℝ)
  · obtain ⟨z₁, hz₁⟩ := h1
    refine ⟨r₂, hr₁_gt.trans hr₂_gt, hr₂_lt_b, fun z₂ hz₂ ↦ ?_⟩
    have hz12 : (z₁ : ℝ) < (z₂ : ℝ) := by rw [← hz₁, ← hz₂]; exact hr₂_gt
    have hz21 : (z₂ : ℝ) < (z₁ : ℝ) + 1 := by rw [← hz₁, ← hz₂]; exact hr₂_lt_r1
    have hlt1 : z₁ < z₂ := by exact_mod_cast hz12
    have hlt2 : z₂ < z₁ + 1 := by exact_mod_cast hz21
    omega
  · push Not at h1
    exact ⟨r₁, hr₁_gt, hr₁_lt, h1⟩

private lemma padicComplex_add_weight_val_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp2 : p ≠ 2)
    (k₀ : ℕ) {π : ℂ_[p]} (hπ_ne : π ≠ 0) {q : ℚ}
    (hq_val : (padicNormAddVal p ℂ_[p] π).untop₀ = (q : ℝ))
    (hq_nonint : ∀ z : ℤ, (q : ℝ) ≠ (z : ℝ)) :
    let ι : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]
    let w_k : ℕ → ℚ_[p] := fun k' ↦ ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])
    let w_π : ℂ_[p] := ι (w_k k₀) + π
    ∀ k' : ℕ, w_π ≠ ι (w_k k') ∧
      (padicNormAddVal p ℂ_[p] (w_π - ι (w_k k'))).untop₀ =
        if k' = k₀ then (q : ℝ)
        else min (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ (q : ℝ) := by
  intro ι w_k w_π k'
  by_cases hk' : k' = k₀
  · subst hk'
    have hsub : w_π - ι (w_k k') = π := by dsimp [w_π]; ring
    refine ⟨?_, ?_⟩
    · intro heq; exact hπ_ne (by rw [← hsub, heq, sub_self])
    · rw [hsub, hq_val, ite_eq_left rfl]
  · have hwne : w_k k₀ - w_k k' ≠ 0 := ghostWeight_point_sub_ne_zero hp2 a s (Ne.symm hk')
    set d : ℚ_[p] := w_k k₀ - w_k k'
    have hsub : w_π - ι (w_k k') = ι d + π := by
      dsimp [w_π, d]; rw [map_sub]; ring
    have hnorm_d : ‖ι d‖ = ‖d‖ := norm_algebraMap' ℂ_[p] d
    have hid_ne : ι d ≠ 0 := by rw [ne_eq, ← norm_eq_zero, hnorm_d, norm_eq_zero]; exact hwne
    have hval_d_eq : (padicNormAddVal p ℂ_[p] (ι d)).untop₀ =
        (padicNormAddVal p ℚ_[p] d).untop₀ := by
      rw [padicNormAddVal_apply_of_ne_zero hid_ne, padicNormAddVal_apply_of_ne_zero hwne,
        WithTop.untop₀_coe, WithTop.untop₀_coe, hnorm_d]
    have hv_nat : ∃ m : ℕ, (padicNormAddVal p ℚ_[p] d).untop₀ = (m : ℝ) := by
      have hfac := padicNormAddVal_weight_sub_eq_factorization (a := a) (s := s) hp2
        (Ne.symm hk')
      exact ⟨_, hfac⟩
    obtain ⟨m, hm⟩ := hv_nat
    have hv_ne_q : (padicNormAddVal p ℚ_[p] d).untop₀ ≠ (q : ℝ) := by
      rw [hm]; exact fun h ↦ hq_nonint (m : ℤ) (by push_cast; exact h.symm)
    have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hnorm_π : ‖π‖ = (p : ℝ) ^ (-(q : ℝ)) := by
      rw [norm_eq_rpow_padicNormAddVal (p := p) hπ_ne, hq_val]
    have hnorm_id : ‖ι d‖ = (p : ℝ) ^ (-(padicNormAddVal p ℚ_[p] d).untop₀) := by
      rw [norm_eq_rpow_padicNormAddVal (p := p) hid_ne, hval_d_eq]
    have hnorm_ne : ‖ι d‖ ≠ ‖π‖ := by
      rcases lt_or_gt_of_ne hv_ne_q with hlt | hgt
      · exact ne_of_gt (by
          rw [hnorm_id, hnorm_π]; exact Real.rpow_lt_rpow_of_exponent_lt hp1_r (by linarith))
      · exact ne_of_lt (by
          rw [hnorm_id, hnorm_π]; exact Real.rpow_lt_rpow_of_exponent_lt hp1_r (by linarith))
    have hsum_norm : ‖ι d + π‖ = max ‖ι d‖ ‖π‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hnorm_ne
    have hsum_ne : ι d + π ≠ 0 := by
      rw [ne_eq, ← norm_eq_zero, hsum_norm]
      exact ne_of_gt (lt_max_of_lt_right (norm_pos_iff.mpr hπ_ne))
    refine ⟨?_, ?_⟩
    · intro heq; exact hsum_ne (by rw [← hsub, heq, sub_self])
    · rw [hsub, ite_eq_right hk', padicNormAddVal_apply_of_ne_zero hsum_ne, WithTop.untop₀_coe]
      rcases lt_or_gt_of_ne hv_ne_q with hlt | hgt
      · have hnorm_lt : ‖π‖ < ‖ι d‖ := by
          rw [hnorm_id, hnorm_π]; exact Real.rpow_lt_rpow_of_exponent_lt hp1_r (by linarith)
        have hmax : max ‖ι d‖ ‖π‖ = ‖ι d‖ := max_eq_left hnorm_lt.le
        rw [hsum_norm, hmax, min_eq_left hlt.le, hnorm_d, ← WithTop.untop₀_coe
          (-Real.log ‖d‖ / Real.log (p : ℝ)), ← padicNormAddVal_apply_of_ne_zero hwne]
      · have hnorm_lt : ‖ι d‖ < ‖π‖ := by
          rw [hnorm_id, hnorm_π]; exact Real.rpow_lt_rpow_of_exponent_lt hp1_r (by linarith)
        have hmax : max ‖ι d‖ ‖π‖ = ‖π‖ := max_eq_right hnorm_lt.le
        rw [hsum_norm, hmax, min_eq_right hgt.le, ← WithTop.untop₀_coe
          (-Real.log ‖π‖ / Real.log (p : ℝ)), ← padicNormAddVal_apply_of_ne_zero hπ_ne, hq_val]

private lemma nearSteinbergInterval_subset_of_le_val {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (k' : ℕ) (w₀ : ℚ_[p]) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] {w_star : K}
    (hne : w_star ≠ algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))
    (hle : (padicNormAddVal p K
        (w_star - algebraMap ℚ_[p] K
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ ≤
      (padicNormAddVal p ℚ_[p]
        (w₀ - ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀)
    {n : ℕ} (hmem : (n : ℝ) ∈ nearSteinbergInterval p a s w_star k') :
    (n : ℝ) ∈ nearSteinbergInterval p a s w₀ k' := by
  rw [mem_nearSteinbergInterval_nat_iff] at hmem ⊢
  obtain ⟨L, hL1, h2L, hdist, hcond⟩ := hmem
  refine ⟨L, hL1, h2L, hdist, ?_⟩
  rcases hcond with heq | hval
  · exact absurd heq hne
  · right; exact hval.trans hle

private lemma not_mem_nearSteinberg_self_of_lt_inc {p : ℕ} [Fact p.Prime] {a s : ℕ}
    (k₀ ℓ_lo ℓ ℓ_hi : ℕ) (hℓ_lo_lt : ℓ_lo < ℓ) (hℓ_lt : ℓ < ℓ_hi)
    (hconst : ∀ j : ℕ, ℓ_lo + 1 ≤ j → j ≤ ℓ_hi →
      ghostDeltaIncrement p a s k₀ j = ghostDeltaIncrement p a s k₀ ℓ_hi)
    {w_π : ℂ_[p]}
    (hne : w_π ≠ algebraMap ℚ_[p] ℂ_[p]
      ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))
    (hlt_mu : (padicNormAddVal p ℂ_[p]
        (w_π - algebraMap ℚ_[p] ℂ_[p]
          ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ <
      ghostDeltaIncrement p a s k₀ ℓ_hi)
    {n : ℕ} (habs : |(n : ℤ) - ((k₀ : ℤ) + 1 - deltaShift p a s)| = (ℓ : ℤ)) :
    (n : ℝ) ∉ nearSteinbergInterval p a s w_π k₀ := by
  intro hmem
  rw [mem_nearSteinbergInterval_nat_iff] at hmem
  obtain ⟨L, _hL1, h2L, hdist, hcond⟩ := hmem
  rcases hcond with heq | hval
  · exact hne heq
  · have hL_le : L ≤ ℓ_lo := by
      by_contra hL_gt
      have hL_ge : ℓ_lo + 1 ≤ L := by omega
      have hmu_le : ghostDeltaIncrement p a s k₀ ℓ_hi ≤ ghostDeltaIncrement p a s k₀ L := by
        rcases le_or_gt L ℓ_hi with hle | hgt
        · rw [hconst L hL_ge hle]
        · have h1ℓ_hi : 1 ≤ ℓ_hi := by omega
          exact ghostDeltaIncrement_mono a s k₀ h1ℓ_hi hgt.le h2L
      linarith
    have : |(n : ℤ) - ((k₀ : ℤ) + 1 - deltaShift p a s)| < (L : ℤ) := by
      exact_mod_cast hdist
    omega

private lemma eval₂_ghostCoeffPoly_ne_zero_of_all_ne {p : ℕ} [Fact p.Prime] (a s m : ℕ)
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {w_star : K}
    (hne : ∀ k' : ℕ, w_star ≠ algebraMap ℚ_[p] K
      ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) :
    Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
      (ghostCoeffPoly p a s m) ≠ 0 := by
  rw [ghostCoeffPoly_eq]
  let φ := Polynomial.eval₂RingHom ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
  change φ _ ≠ 0
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro k' _
  dsimp [φ]
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    RingHom.comp_apply]
  exact pow_ne_zero _ (sub_ne_zero.mpr (hne k'))

private lemma chord_eq_zero_of_affine {n_lo n n_hi : ℕ} (h1 : n_lo ≤ n) (h2 : n ≤ n_hi)
    (f : ℕ → ℝ) (u v : ℝ) (hf_lo : f n_lo = u * (n_lo : ℝ) + v)
    (hf : f n = u * (n : ℝ) + v) (hf_hi : f n_hi = u * (n_hi : ℝ) + v) :
    ((n - n_lo : ℕ) : ℝ) * f n_hi + ((n_hi - n : ℕ) : ℝ) * f n_lo =
      ((n_hi - n_lo : ℕ) : ℝ) * f n := by
  have h13 : n_lo ≤ n_hi := le_trans h1 h2
  rw [hf_lo, hf, hf_hi, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h13]
  ring

private lemma chord_sum_eq_zero_of_affine {S : Finset ℕ} {n_lo n n_hi : ℕ}
    (h1 : n_lo ≤ n) (h2 : n ≤ n_hi) (g : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (haff : ∀ k' ∈ S, ∃ u v : ℝ,
      g n_lo k' = u * (n_lo : ℝ) + v ∧ g n k' = u * (n : ℝ) + v ∧
        g n_hi k' = u * (n_hi : ℝ) + v) :
    ((n - n_lo : ℕ) : ℝ) * (∑ k' ∈ S, g n_hi k' * c k') +
        ((n_hi - n : ℕ) : ℝ) * (∑ k' ∈ S, g n_lo k' * c k') =
      ((n_hi - n_lo : ℕ) : ℝ) * (∑ k' ∈ S, g n k' * c k') := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  obtain ⟨u, v, hlo, hm, hhi⟩ := haff k' hk'
  have hce := chord_eq_zero_of_affine h1 h2 (fun m ↦ g m k') u v hlo hm hhi
  calc
    ((n - n_lo : ℕ) : ℝ) * (g n_hi k' * c k') +
        ((n_hi - n : ℕ) : ℝ) * (g n_lo k' * c k') =
      (((n - n_lo : ℕ) : ℝ) * g n_hi k' + ((n_hi - n : ℕ) : ℝ) * g n_lo k') * c k' := by ring
    _ = (((n_hi - n_lo : ℕ) : ℝ) * g n k') * c k' := by rw [hce]
    _ = ((n_hi - n_lo : ℕ) : ℝ) * (g n k' * c k') := by ring

private lemma chord_delta_quad_le {p : ℕ} [Fact p.Prime] {a s k₀ : ℕ}
    (ℓ_lo ℓ ℓ_hi : ℕ) (hℓ1 : ℓ_lo < ℓ) (hℓ2 : ℓ < ℓ_hi)
    (hℓ_hi_le : ℓ_hi ≤ (newClassicalRank p a s k₀ / 2).toNat)
    (hvtx_lo : IsGhostDeltaVertex p a s k₀ (ℓ_lo : ℤ))
    (hvtx_hi : IsGhostDeltaVertex p a s k₀ (ℓ_hi : ℤ))
    (hdelta_aff : ∀ m : ℕ, ℓ_lo ≤ m → m ≤ ℓ_hi →
      ghostDelta p a s k₀ (m : ℤ) =
        ghostDelta p a s k₀ (ℓ_lo : ℤ) +
          ((m - ℓ_lo : ℕ) : ℝ) * ghostDeltaIncrement p a s k₀ ℓ_hi)
    (q : ℝ) :
    let F : ℤ → ℝ := fun r ↦ ghostDeltaPrime p a s k₀ r - |(r : ℝ)| * q
    ((ℓ - ℓ_lo : ℕ) : ℝ) * F (ℓ_hi : ℤ) + ((ℓ_hi - ℓ : ℕ) : ℝ) * F (ℓ_lo : ℤ) ≤
      ((ℓ_hi - ℓ_lo : ℕ) : ℝ) * F (ℓ : ℤ) := by
  intro F
  have hdp_lo : ghostDeltaPrime p a s k₀ (ℓ_lo : ℤ) = ghostDelta p a s k₀ (ℓ_lo : ℤ) :=
    (ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_lo).symm
  have hdp_hi : ghostDeltaPrime p a s k₀ (ℓ_hi : ℤ) = ghostDelta p a s k₀ (ℓ_hi : ℤ) :=
    (ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx_hi).symm
  have hd_le : ghostDelta p a s k₀ (ℓ : ℤ) ≤ ghostDeltaPrime p a s k₀ (ℓ : ℤ) :=
    ghostDelta_le_ghostDeltaPrime a s k₀
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hℓ2.le.trans hℓ_hi_le)
  have hd_mid := hdelta_aff ℓ hℓ1.le hℓ2.le
  have hd_hi := hdelta_aff ℓ_hi (le_trans hℓ1.le hℓ2.le) le_rfl
  have hF_lo : F (ℓ_lo : ℤ) = ghostDelta p a s k₀ (ℓ_lo : ℤ) - (ℓ_lo : ℝ) * q := by
    dsimp [F]; rw [hdp_lo, abs_of_nonneg (by positivity)]; push_cast; rfl
  have hF_hi : F (ℓ_hi : ℤ) =
      ghostDelta p a s k₀ (ℓ_lo : ℤ) + ((ℓ_hi - ℓ_lo : ℕ) : ℝ) * ghostDeltaIncrement p a s k₀ ℓ_hi -
        (ℓ_hi : ℝ) * q := by
    dsimp [F]; rw [hdp_hi, hd_hi, abs_of_nonneg (by positivity)]; push_cast; rfl
  have hF_mid_ge :
      ghostDelta p a s k₀ (ℓ_lo : ℤ) + ((ℓ - ℓ_lo : ℕ) : ℝ) * ghostDeltaIncrement p a s k₀ ℓ_hi -
        (ℓ : ℝ) * q ≤ F (ℓ : ℤ) := by
    dsimp [F]; rw [abs_of_nonneg (by positivity), ← hd_mid]; push_cast; linarith
  have hcoeff_nn : (0 : ℝ) ≤ ((ℓ_hi - ℓ_lo : ℕ) : ℝ) := by positivity
  have hrhs_ge := mul_le_mul_of_nonneg_left hF_mid_ge hcoeff_nn
  have hcast1 : ((ℓ - ℓ_lo : ℕ) : ℝ) = (ℓ : ℝ) - (ℓ_lo : ℝ) := Nat.cast_sub hℓ1.le
  have hcast2 : ((ℓ_hi - ℓ : ℕ) : ℝ) = (ℓ_hi : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓ2.le
  have hcast3 : ((ℓ_hi - ℓ_lo : ℕ) : ℝ) = (ℓ_hi : ℝ) - (ℓ_lo : ℝ) :=
    Nat.cast_sub (le_trans hℓ1.le hℓ2.le)
  rw [hF_lo, hF_hi]
  rw [hcast1, hcast3] at hrhs_ge
  rw [hcast1, hcast2, hcast3]
  linarith

private lemma not_isGhostPolygonVertex_of_chord_F {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (_ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k₀ L_max B_max ℓ_lo ℓ ℓ_hi : ℕ)
    (hnew : newClassicalRank p a s k₀ = 2 * (L_max : ℤ))
    (_hℓ1 : ℓ_lo < ℓ) (_hℓ2 : ℓ < ℓ_hi) (hℓ_hi_le : ℓ_hi ≤ L_max)
    {w_π : ℂ_[p]} (hw_inv : ‖w_π‖ ≤ (p : ℝ)⁻¹)
    (hne_all : ∀ k' : ℕ, w_π ≠ algebraMap ℚ_[p] ℂ_[p]
      ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))
    (S_lt : Finset ℕ) (q : ℝ)
    (hv_eq : ∀ k' ∈ Finset.range B_max,
      (padicNormAddVal p ℂ_[p]
        (w_π - algebraMap ℚ_[p] ℂ_[p]
          ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ =
      if k' = k₀ then q
      else if k' ∈ S_lt then
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
      else q)
    (hk₀_in : k₀ ∈ Finset.range B_max)
    (hB_max : ghostSupportBound p (((k₀ : ℤ) + 1 - deltaShift p a s + (L_max : ℤ)).toNat) ≤ B_max)
    (haff_ex : ∀ k' ∈ (Finset.range B_max).erase k₀ \ S_lt, ∃ u v : ℤ,
      ∀ n' : ℕ, |(n' : ℤ) - ((k₀ : ℤ) + 1 - deltaShift p a s)| ≤ (ℓ_hi : ℤ) →
        (ghostExp p a s n' k' : ℤ) = u * (n' : ℤ) + v)
    (n_lo n n_hi : ℕ) (r_lo r_mid r_hi : ℤ)
    (hr_lo_abs : |r_lo| ≤ (ℓ_hi : ℤ)) (hr_mid_abs : |r_mid| ≤ (ℓ_hi : ℤ))
    (hr_hi_abs : |r_hi| ≤ (ℓ_hi : ℤ))
    (hn_lo : (n_lo : ℤ) = (k₀ : ℤ) + 1 - deltaShift p a s + r_lo)
    (hn_mid : (n : ℤ) = (k₀ : ℤ) + 1 - deltaShift p a s + r_mid)
    (hn_hi : (n_hi : ℤ) = (k₀ : ℤ) + 1 - deltaShift p a s + r_hi)
    (hlt1 : n_lo < n) (hlt2 : n < n_hi)
    (hF_rel :
      let F : ℤ → ℝ := fun r ↦ ghostDeltaPrime p a s k₀ r - |(r : ℝ)| * q
      ((n - n_lo : ℕ) : ℝ) * F r_hi + ((n_hi - n : ℕ) : ℝ) * F r_lo ≤
        ((n_hi - n_lo : ℕ) : ℝ) * F r_mid) :
    ¬ IsGhostPolygonVertex p a s w_π n := by
  intro hvtx
  set ι_ℚ : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]
  set ι : ℤ_[p] →+* ℂ_[p] := ι_ℚ.comp (algebraMap ℤ_[p] ℚ_[p])
  set w_k : ℕ → ℚ_[p] := fun k' ↦ ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])
  set c₀ : ℤ := (k₀ : ℤ) + 1 - deltaShift p a s
  set V : ℕ → ℝ := fun m ↦
    (padicNormAddVal p ℂ_[p] (Polynomial.eval₂ ι w_π (ghostCoeffPoly p a s m))).untop₀
  set S_rest : Finset ℕ := (Finset.range B_max).erase k₀ \ S_lt
  have hw_lt1 : ‖w_π‖ < 1 :=
    hw_inv.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hp2_lt : 2 < p := by omega
  have ha_lt : a < p - 1 := by omega
  have hV_formula : ∀ (m : ℕ) (r : ℤ), |r| ≤ (ℓ_hi : ℤ) → (m : ℤ) = c₀ + r →
      V m = (ghostDeltaPrime p a s k₀ r - |(r : ℝ)| * q) +
        (((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (r : ℝ) + (L_max : ℝ) * q) +
        ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) *
          (q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀) := by
    intro m r hr_abs hm_eq
    have hr_L : |r| ≤ (L_max : ℤ) := hr_abs.trans (by exact_mod_cast hℓ_hi_le)
    have hm_toNat : m = (c₀ + r).toNat := by omega
    have hm_le_top : m ≤ (c₀ + (L_max : ℤ)).toNat := by
      have := (abs_le.mp hr_L).2; omega
    have hB_m : ghostSupportBound p m ≤ B_max :=
      (ghostSupportBound_mono_nat hm_le_top).trans hB_max
    have hev_ne := eval₂_ghostCoeffPoly_ne_zero_of_all_ne a s m hne_all
    have hsum := (padicNormAddVal_eval₂_eq_sum hp2_lt ha_lt hs w_π hB_m hev_ne).2
    have hm_V : V m = ∑ k' ∈ Finset.range B_max, (ghostExp p a s m k' : ℝ) *
        (padicNormAddVal p ℂ_[p] (w_π - ι_ℚ (w_k k'))).untop₀ := by
      dsimp [V, ι, ι_ℚ, w_k]; exact hsum
    have hsplit_k0 : ∑ k' ∈ Finset.range B_max, (ghostExp p a s m k' : ℝ) *
          (padicNormAddVal p ℂ_[p] (w_π - ι_ℚ (w_k k'))).untop₀ =
        (ghostExp p a s m k₀ : ℝ) * q +
          ∑ k' ∈ (Finset.range B_max).erase k₀, (ghostExp p a s m k' : ℝ) *
            (if k' ∈ S_lt then (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ else q) := by
      rw [← Finset.add_sum_erase (Finset.range B_max) _ hk₀_in]
      have hterm0 : (ghostExp p a s m k₀ : ℝ) *
            (padicNormAddVal p ℂ_[p] (w_π - ι_ℚ (w_k k₀))).untop₀ =
          (ghostExp p a s m k₀ : ℝ) * q := by
        rw [hv_eq k₀ hk₀_in, ite_eq_left rfl]
      rw [hterm0]
      congr 1
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hk'_in := Finset.mem_of_mem_erase hk'
      have hk'_ne := (Finset.mem_erase.mp hk').1
      rw [hv_eq k' hk'_in, ite_eq_right hk'_ne]
    have hsplit_S :
        ∑ k' ∈ (Finset.range B_max).erase k₀, (ghostExp p a s m k' : ℝ) *
            (if k' ∈ S_lt then (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ else q) =
          ∑ k' ∈ (Finset.range B_max).erase k₀,
            (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ +
          ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) *
            (q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀) := by
      have hsdiff_sum (f : ℕ → ℝ) :
          ∑ k' ∈ (Finset.range B_max).erase k₀, f k' =
            ∑ k' ∈ S_rest, f k' + ∑ k' ∈ (Finset.range B_max).erase k₀ ∩ S_lt, f k' := by
        have hsd := Finset.sum_sdiff (f := f) (s₁ := (Finset.range B_max).erase k₀ ∩ S_lt)
          (s₂ := (Finset.range B_max).erase k₀) Finset.inter_subset_left
        have hs1 : (Finset.range B_max).erase k₀ \ ((Finset.range B_max).erase k₀ ∩ S_lt) =
            S_rest := by
          ext k'; simp [S_rest]; tauto
        rw [hs1] at hsd
        exact hsd.symm
      rw [hsdiff_sum]
      have h1 : ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) *
            (if k' ∈ S_lt then (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ else q) =
          ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) * q := by
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        rw [ite_eq_right (Finset.mem_sdiff.mp hk').2]
      have h2 : ∑ k' ∈ (Finset.range B_max).erase k₀ ∩ S_lt, (ghostExp p a s m k' : ℝ) *
            (if k' ∈ S_lt then (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ else q) =
          ∑ k' ∈ (Finset.range B_max).erase k₀ ∩ S_lt,
            (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ := by
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        rw [ite_eq_left (Finset.mem_inter.mp hk').2]
      have h3 : ∑ k' ∈ (Finset.range B_max).erase k₀,
            (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ =
          ∑ k' ∈ S_rest,
              (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ +
            ∑ k' ∈ (Finset.range B_max).erase k₀ ∩ S_lt,
              (ghostExp p a s m k' : ℝ) * (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ :=
        hsdiff_sum _
      have hdiff : ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) *
            (q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀) =
          ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) * q -
            ∑ k' ∈ S_rest, (ghostExp p a s m k' : ℝ) *
              (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k' _ ↦ by ring
      rw [h1, h2, h3, hdiff]
      ring
    have hdp_sum := ghostDeltaPrime_add_eq_sum hp2_lt ha_lt hs k₀ B_max r
      (by rw [← hm_toNat]; exact hB_m)
    rw [← hm_toNat] at hdp_sum
    have hexp0 := ghostExp_center_add hp2_lt hs hnew hr_L
    rw [← hm_toNat] at hexp0
    have hexp0_r : (ghostExp p a s m k₀ : ℝ) = (L_max : ℝ) - |(r : ℝ)| := by
      have : ((ghostExp p a s m k₀ : ℤ) : ℝ) = ((L_max : ℤ) - |r| : ℝ) := by exact_mod_cast hexp0
      push_cast at this
      exact this
    rw [hm_V, hsplit_k0, hsplit_S, ← hdp_sum, hexp0_r]
    ring
  have hV_lo := hV_formula n_lo r_lo hr_lo_abs hn_lo
  have hV_mid := hV_formula n r_mid hr_mid_abs hn_mid
  have hV_hi := hV_formula n_hi r_hi hr_hi_abs hn_hi
  have hlin_chord :
      ((n - n_lo : ℕ) : ℝ) *
          (((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (r_hi : ℝ) + (L_max : ℝ) * q) +
        ((n_hi - n : ℕ) : ℝ) *
          (((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (r_lo : ℝ) + (L_max : ℝ) * q) =
      ((n_hi - n_lo : ℕ) : ℝ) *
        (((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (r_mid : ℝ) + (L_max : ℝ) * q) := by
    have hr_lo_e : (r_lo : ℝ) = (n_lo : ℝ) - (c₀ : ℝ) := by
      have : r_lo = (n_lo : ℤ) - c₀ := by omega
      exact_mod_cast this
    have hr_mid_e : (r_mid : ℝ) = (n : ℝ) - (c₀ : ℝ) := by
      have : r_mid = (n : ℤ) - c₀ := by omega
      exact_mod_cast this
    have hr_hi_e : (r_hi : ℝ) = (n_hi : ℝ) - (c₀ : ℝ) := by
      have : r_hi = (n_hi : ℤ) - c₀ := by omega
      exact_mod_cast this
    rw [hr_lo_e, hr_mid_e, hr_hi_e]
    exact chord_eq_zero_of_affine hlt1.le hlt2.le
      (fun m ↦ ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * ((m : ℝ) - (c₀ : ℝ)) + (L_max : ℝ) * q)
      (((ghostWeight p a s k₀ : ℝ) - 2) / 2)
      ((L_max : ℝ) * q - ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (c₀ : ℝ))
      (by ring) (by ring) (by ring)
  have hrest_chord :
      ((n - n_lo : ℕ) : ℝ) *
          (∑ k' ∈ S_rest, (ghostExp p a s n_hi k' : ℝ) *
            (q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀)) +
        ((n_hi - n : ℕ) : ℝ) *
          (∑ k' ∈ S_rest, (ghostExp p a s n_lo k' : ℝ) *
            (q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀)) =
      ((n_hi - n_lo : ℕ) : ℝ) *
        (∑ k' ∈ S_rest, (ghostExp p a s n k' : ℝ) *
          (q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀)) := by
    refine chord_sum_eq_zero_of_affine hlt1.le hlt2.le
      (fun m k' ↦ (ghostExp p a s m k' : ℝ))
      (fun k' ↦ q - (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀) ?_
    intro k' hk'
    obtain ⟨u, v, huv⟩ := haff_ex k' hk'
    refine ⟨(u : ℝ), (v : ℝ), ?_, ?_, ?_⟩
    · have := huv n_lo (by rw [hn_lo]; ring_nf; exact hr_lo_abs)
      exact_mod_cast this
    · have := huv n (by rw [hn_mid]; ring_nf; exact hr_mid_abs)
      exact_mod_cast this
    · have := huv n_hi (by rw [hn_hi]; ring_nf; exact hr_hi_abs)
      exact_mod_cast this
  have hV_chord :
      ((n - n_lo : ℕ) : ℝ) * V n_hi + ((n_hi - n : ℕ) : ℝ) * V n_lo ≤
        ((n_hi - n_lo : ℕ) : ℝ) * V n := by
    rw [hV_lo, hV_mid, hV_hi]
    linarith
  have hNP_ne : ∀ m : ℕ, ghostNewtonPolygon p a s w_π m ≠ ⊤ :=
    fun m ↦ ghostNewtonPolygon_ne_top hp2_lt ha_lt hs hw_lt1.le m
  have hNP_le : ∀ m : ℕ, (ghostNewtonPolygon p a s w_π m).untop₀ ≤ V m := by
    intro m
    have hle := ghostNewtonPolygon_le_padicNormAddVal_of_norm_le_inv_p (by omega) a s hw_inv m
    have hev_ne := eval₂_ghostCoeffPoly_ne_zero_of_all_ne a s m hne_all
    have hval_ne : padicNormAddVal p ℂ_[p]
        (Polynomial.eval₂ ι w_π (ghostCoeffPoly p a s m)) ≠ ⊤ := by
      rw [padicNormAddVal_apply_of_ne_zero hev_ne]; exact WithTop.coe_ne_top
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (hNP_ne m)
    obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp hval_ne
    have hxy_top : (x : WithTop ℝ) ≤ (y : WithTop ℝ) := by
      rw [hx, hy]
      exact hle
    have hxy : x ≤ y := WithTop.coe_le_coe.mp hxy_top
    simpa [V, ι, ι_ℚ, ← hx, ← hy] using hxy
  have hNP_mid : (ghostNewtonPolygon p a s w_π n).untop₀ = V n := by
    have heq := ghostNewtonPolygon_eq_at_vertex hvtx
    dsimp [V, ι, ι_ℚ]; rw [heq]
  have hNP_chord :
      ((n - n_lo : ℕ) : ℝ) * (ghostNewtonPolygon p a s w_π n_hi).untop₀ +
          ((n_hi - n : ℕ) : ℝ) * (ghostNewtonPolygon p a s w_π n_lo).untop₀ ≤
        ((n_hi - n_lo : ℕ) : ℝ) * (ghostNewtonPolygon p a s w_π n).untop₀ := by
    have h1 := mul_le_mul_of_nonneg_left (hNP_le n_hi) (by positivity : (0 : ℝ) ≤ (n - n_lo : ℕ))
    have h2 := mul_le_mul_of_nonneg_left (hNP_le n_lo) (by positivity : (0 : ℝ) ≤ (n_hi - n : ℕ))
    rw [hNP_mid]
    linarith
  have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_π) := by
    rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
    exact TauCeti.isConvexSeq_lowerConvexEnvelope _
  have hfalse := unitSlope_lt_false_of_chord_ge hconv hlt1 hlt2
    (hNP_ne n_lo) (hNP_ne n) (hNP_ne n_hi) hNP_chord
  rw [isGhostPolygonVertex_iff] at hvtx
  exact hfalse hvtx.2.2.2

/-- **Converse of the `\underline{\Delta}_{k_0}` non-vertex criterion** (`[LTXZ24]`, Proposition
5.16 / Theorem 5.19): for `p ≥ 7`, `1 ≤ a ≤ p - 4`, `s < p - 1`, and `0 ≤ ℓ < (d_{k_0}^{new} /
2).toNat`, if `¬ IsGhostDeltaVertex p a s k₀ ℓ`, then `\frac{1}{2} d_{k_0}^{Iw} + ℓ ∈
nS_{w_{k_0}, k₁}` for some `k₁ > k₀` and `\frac{1}{2} d_{k_0}^{Iw} - ℓ ∈ nS_{w_{k_0}, k₂}` for
some `k₂ < k₀`. -/
theorem exists_mem_nearSteinberg_of_not_isGhostDeltaVertex
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) (k₀ ℓ : ℕ) (hℓ_lt : ℓ < (newClassicalRank p a s k₀ / 2).toNat)
    (hnot_vtx : ¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ)) :
    (∃ k₁ > k₀, (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
      nearSteinbergInterval p a s
        ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₁) ∧
    (∃ k₂ < k₀, (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
      nearSteinbergInterval p a s
        ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₂) := by
  classical
  set L_max : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  have hL_max_pos : 1 ≤ L_max := by omega
  have hnew_pos : 2 ≤ newClassicalRank p a s k₀ := by
    have : 1 ≤ newClassicalRank p a s k₀ / 2 := by dsimp [L_max] at hL_max_pos; omega
    omega
  have hnew_even : newClassicalRank p a s k₀ = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k₀
    dsimp [L_max]; omega
  have hvtx0 : IsGhostDeltaVertex p a s k₀ 0 :=
    isGhostDeltaVertex_zero hp ha1 ha2 hs hnew_pos
  have hvtx_max : IsGhostDeltaVertex p a s k₀ (L_max : ℤ) := by
    rw [isGhostDeltaVertex_iff]
    dsimp only
    left
    rw [abs_of_nonneg (by positivity)]
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    rw [hℓ0] at hnot_vtx
    exact hnot_vtx hvtx0
  set V_left : Finset ℕ := (Finset.Icc 0 ℓ).filter fun j ↦ IsGhostDeltaVertex p a s k₀ (j : ℤ)
  have hV_left_ne : V_left.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le ℓ⟩, hvtx0⟩⟩
  set ℓ_lo : ℕ := V_left.max' hV_left_ne
  have hℓ_lo_mem := Finset.max'_mem V_left hV_left_ne
  have hℓ_lo_le : ℓ_lo ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ_lo_mem).1).2
  have hvtx_lo : IsGhostDeltaVertex p a s k₀ (ℓ_lo : ℤ) := (Finset.mem_filter.mp hℓ_lo_mem).2
  have hℓ_lo_lt : ℓ_lo < ℓ := by
    rcases eq_or_lt_of_le hℓ_lo_le with heq | hlt
    · exfalso; rw [heq] at hvtx_lo; exact hnot_vtx hvtx_lo
    · exact hlt
  set V_right : Finset ℕ :=
    (Finset.Icc (ℓ + 1) L_max).filter fun j ↦ IsGhostDeltaVertex p a s k₀ (j : ℤ)
  have hV_right_ne : V_right.Nonempty :=
    ⟨L_max, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_lt, le_rfl⟩, hvtx_max⟩⟩
  set ℓ_hi : ℕ := V_right.min' hV_right_ne
  have hℓ_hi_mem := Finset.min'_mem V_right hV_right_ne
  have hℓ_lt_hi : ℓ < ℓ_hi := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ_hi_mem).1).1
    omega
  have hℓ_hi_le : ℓ_hi ≤ L_max := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ_hi_mem).1).2
  have hvtx_hi : IsGhostDeltaVertex p a s k₀ (ℓ_hi : ℤ) := (Finset.mem_filter.mp hℓ_hi_mem).2
  have hnonvtx : ∀ j : ℕ, ℓ_lo < j → j < ℓ_hi → ¬ IsGhostDeltaVertex p a s k₀ (j : ℤ) := by
    intro j hj1 hj2 hjv
    rcases le_or_gt j ℓ with hj_le | hj_gt
    · have hj_mem : j ∈ V_left :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj_le⟩, hjv⟩
      have := Finset.le_max' V_left j hj_mem
      omega
    · have hj_mem : j ∈ V_right :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjv⟩
      have := Finset.min'_le V_right j hj_mem
      omega
  have hconst := ghostDeltaIncrement_const_on_nonvertex ℓ_lo ℓ_hi (lt_trans hℓ_lo_lt hℓ_lt_hi)
    hℓ_hi_le hnonvtx
  have hdelta_aff := ghostDelta_eq_add_mul_of_interval ℓ_lo ℓ_hi (lt_trans hℓ_lo_lt hℓ_lt_hi)
    hℓ_hi_le hnonvtx
  set μ : ℝ := ghostDeltaIncrement p a s k₀ ℓ_hi
  have hμ_ge : (3 : ℝ) / 2 ≤ μ := by
    have h1hi : 1 ≤ ℓ_hi := by omega
    have h2hi : 2 * (ℓ_hi : ℤ) ≤ newClassicalRank p a s k₀ := by omega
    have hinc := ghostDeltaIncrement_ge_half_add_one hp ha1 ha2 hs h1hi h2hi
    have hhi_r : (1 : ℝ) ≤ (ℓ_hi : ℝ) := by exact_mod_cast h1hi
    linarith
  set c₀ : ℤ := (k₀ : ℤ) + 1 - deltaShift p a s
  have hc₀_sub : (L_max : ℤ) ≤ c₀ := by
    have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k₀
    have := newClassicalRank_eq p a s k₀
    dsimp [c₀] at *; omega
  set B_max : ℕ := ghostSupportBound p ((c₀ + (L_max : ℤ)).toNat)
  have hk₀_in : k₀ ∈ Finset.range B_max := by
    refine Finset.mem_range.mpr ?_
    have hd_le : deltaShift p a s ≤ 1 := (deltaShift_bounds a s (by omega) hs).2
    have hB_def : B_max = (p + 1) * ((c₀ + (L_max : ℤ)).toNat + 2) :=
      ghostSupportBound_eq p _
    have : (k₀ : ℤ) ≤ c₀ := by dsimp [c₀]; omega
    have hpos : (k₀ : ℤ) + 1 ≤ (c₀ + (L_max : ℤ)).toNat := by omega
    nlinarith [show p ≥ 7 from hp]
  set w_k : ℕ → ℚ_[p] := fun k' ↦ ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])
  set S_lt : Finset ℕ := (Finset.range B_max).filter fun k' ↦
    k' ≠ k₀ ∧ (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ < μ
  let f_sup : ℕ → ℕ := fun k' ↦ (Int.natAbs ((k₀ : ℤ) - (k' : ℤ))).factorization p + 1
  set N_below : ℕ := S_lt.sup f_sup
  have hN_below_lt : (N_below : ℝ) < μ := by
    by_cases hS_empty : S_lt = ∅
    · simp only [N_below, hS_empty, Finset.sup_empty, bot_eq_zero', Nat.cast_zero]
      linarith
    · have hS_ne : S_lt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hlt_all : ∀ k' ∈ S_lt, (f_sup k' : ℝ) < μ := by
        intro k' hk'
        have hk'_spec := (Finset.mem_filter.mp hk').2
        have hfac := padicNormAddVal_weight_sub_eq_factorization (a := a) (s := s)
          (by omega : p ≠ 2) hk'_spec.1.symm
        have hcast : (f_sup k' : ℝ) = (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ := by
          dsimp [f_sup]; exact_mod_cast hfac.symm
        rw [hcast]
        exact hk'_spec.2
      obtain ⟨k', hk', hmax⟩ := Finset.exists_mem_eq_sup S_lt hS_ne f_sup
      have hN_eq : N_below = f_sup k' := hmax
      rw [hN_eq]
      exact_mod_cast hlt_all k' hk'
  set m_below : ℝ := max 1 (N_below : ℝ)
  have hm_below_ge1 : 1 ≤ m_below := le_max_left _ _
  have hm_below_lt : m_below < μ := max_lt (by linarith) hN_below_lt
  obtain ⟨q, hq_gt, hq_lt, hq_nonint⟩ := exists_nonint_rat_btwn hm_below_lt
  obtain ⟨π, hπ_ne, hπ_val⟩ :=
    exists_padicComplex_addValuation_eq p q.num q.den (Nat.succ_le_of_lt q.pos)
  have hπ_val_q : (padicNormAddVal p ℂ_[p] π).untop₀ = (q : ℝ) := by
    rw [hπ_val, ← Rat.cast_def]
  set ι_ℚ : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]
  set w_π : ℂ_[p] := ι_ℚ (w_k k₀) + π
  have hw_π_inv : ‖w_π‖ ≤ (p : ℝ)⁻¹ := by
    have hnorm1 : ‖ι_ℚ (w_k k₀)‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_algebraMap']
      exact norm_weightPoint_le (by omega) _
    have hnorm2 : ‖π‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_eq_rpow_padicNormAddVal (p := p) hπ_ne, hπ_val_q]
      have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      have hle := Real.rpow_le_rpow_of_exponent_le hp1_r (by linarith : -(q : ℝ) ≤ -1)
      simpa [Real.rpow_neg_one] using hle
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hnorm1 hnorm2)
  have hw_π_lt1 : ‖w_π‖ < 1 :=
    hw_π_inv.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hval_all := padicComplex_add_weight_val_eq (a := a) (s := s) (by omega) k₀ hπ_ne
    hπ_val_q hq_nonint
  have hne_all : ∀ k' : ℕ, w_π ≠ ι_ℚ (w_k k') := fun k' ↦ (hval_all k').1
  have hv_eq : ∀ k' ∈ Finset.range B_max,
      (padicNormAddVal p ℂ_[p] (w_π - ι_ℚ (w_k k'))).untop₀ =
      if k' = k₀ then (q : ℝ)
      else if k' ∈ S_lt then (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀
      else (q : ℝ) := by
    intro k' hk'
    rw [(hval_all k').2]
    by_cases hk0 : k' = k₀
    · simp [hk0]
    · rw [ite_eq_right hk0, ite_eq_right hk0]
      by_cases hkS : k' ∈ S_lt
      · rw [ite_eq_left hkS]
        have hfac := padicNormAddVal_weight_sub_eq_factorization (a := a) (s := s)
          (by omega : p ≠ 2) (Ne.symm hk0)
        have hle_N : f_sup k' ≤ N_below := Finset.le_sup (f := f_sup) hkS
        have hle_q : (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ ≤ (q : ℝ) := by
          have hcast : (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ = (f_sup k' : ℝ) := by
            dsimp [f_sup]; exact_mod_cast hfac
          rw [hcast]
          have h1 : (f_sup k' : ℝ) ≤ (N_below : ℝ) := by exact_mod_cast hle_N
          exact h1.trans ((le_max_right 1 _).trans hq_gt.le)
        exact min_eq_left hle_q
      · rw [ite_eq_right hkS]
        have hge_mu : μ ≤ (padicNormAddVal p ℚ_[p] (w_k k₀ - w_k k')).untop₀ := by
          by_contra hlt_mu
          push Not at hlt_mu
          exact hkS (Finset.mem_filter.mpr ⟨hk', hk0, hlt_mu⟩)
        exact min_eq_right (hq_lt.le.trans hge_mu)
  have hsub_nS : ∀ k' : ℕ, k' ≠ k₀ → ∀ m : ℕ,
      (m : ℝ) ∈ nearSteinbergInterval p a s w_π k' →
        (m : ℝ) ∈ nearSteinbergInterval p a s (w_k k₀) k' := by
    intro k' hk' m hmem
    refine nearSteinbergInterval_subset_of_le_val k' (w_k k₀) (hne_all k') ?_ hmem
    rw [(hval_all k').2, ite_eq_right hk']
    exact min_le_left _ _
  have haff_ex : ∀ k' ∈ (Finset.range B_max).erase k₀ \ S_lt, ∃ u v : ℤ,
      ∀ n' : ℕ, |(n' : ℤ) - c₀| ≤ (ℓ_hi : ℤ) → (ghostExp p a s n' k' : ℤ) = u * (n' : ℤ) + v := by
    intro k' hk'
    have hk'_mem := (Finset.mem_sdiff.mp hk').1
    have hk'_not := (Finset.mem_sdiff.mp hk').2
    have hk'_ne : k' ≠ k₀ := (Finset.mem_erase.mp hk'_mem).1
    have hk'_range := Finset.mem_of_mem_erase hk'_mem
    have hge_mu : μ ≤ (padicNormAddVal p ℚ_[p] (w_k k' - w_k k₀)).untop₀ := by
      rw [congrArg WithTop.untop₀ (padicNormAddVal_sub_comm (w_k k') (w_k k₀))]
      by_contra hlt_mu
      push Not at hlt_mu
      exact hk'_not (Finset.mem_filter.mpr ⟨hk'_range, hk'_ne, hlt_mu⟩)
    exact ghostExp_affine_of_le_val hp ha1 ha2 hs hk'_ne (by omega : 1 ≤ ℓ_hi)
      (by omega : 2 * (ℓ_hi : ℤ) ≤ newClassicalRank p a s k₀) hge_mu
  have hnot_self : ∀ {m : ℕ}, |(m : ℤ) - c₀| = (ℓ : ℤ) →
      (m : ℝ) ∉ nearSteinbergInterval p a s w_π k₀ := by
    intro m habs
    refine not_mem_nearSteinberg_self_of_lt_inc k₀ ℓ_lo ℓ ℓ_hi hℓ_lo_lt hℓ_lt_hi hconst
      (hne_all k₀) ?_ habs
    rw [(hval_all k₀).2, ite_eq_left rfl]
    exact hq_lt
  have hF_chord := chord_delta_quad_le ℓ_lo ℓ ℓ_hi hℓ_lo_lt hℓ_lt_hi hℓ_hi_le hvtx_lo hvtx_hi
    hdelta_aff (q : ℝ)
  have hF_even : ∀ r : ℤ, |r| ≤ (ℓ_hi : ℤ) →
      ghostDeltaPrime p a s k₀ (-r) - |((-r : ℤ) : ℝ)| * (q : ℝ) =
        ghostDeltaPrime p a s k₀ r - |(r : ℝ)| * (q : ℝ) := by
    intro r hr
    rw [ghostDeltaPrime_neg_eq hp ha1 ha2 hs k₀ (by omega)]
    push_cast
    rw [abs_neg]
  constructor
  · by_contra hno
    push Not at hno
    set n_lo : ℕ := (c₀ + (ℓ_lo : ℤ)).toNat
    set n : ℕ := (c₀ + (ℓ : ℤ)).toNat
    set n_hi : ℕ := (c₀ + (ℓ_hi : ℤ)).toNat
    have hn_lo : (n_lo : ℤ) = c₀ + (ℓ_lo : ℤ) := Int.toNat_of_nonneg (by omega)
    have hn_mid : (n : ℤ) = c₀ + (ℓ : ℤ) := Int.toNat_of_nonneg (by omega)
    have hn_hi : (n_hi : ℤ) = c₀ + (ℓ_hi : ℤ) := Int.toNat_of_nonneg (by omega)
    have hn_pos : 1 ≤ n := by omega
    have hnot_n : ∀ k' : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_π k' := by
      intro k' hmem
      by_cases hk' : k' = k₀
      · subst hk'
        exact hnot_self (by rw [hn_mid]; ring_nf; rw [abs_of_nonneg (by positivity)]) hmem
      · have hmem0 := hsub_nS k' hk' n hmem
        have hmem0' : (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
            nearSteinbergInterval p a s (w_k k₀) k' := by
          have : (n : ℝ) = (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast hn_mid
          rwa [← this]
        have hk_gt : k₀ < k' :=
          (not_isGhostDeltaVertex_of_mem_nearSteinberg hp ha1 ha2 hs hℓ_lt hk'
            (Or.inl hmem0')).1 hmem0'
        exact hno k' hk_gt hmem0'
    have hvtx_n := isGhostPolygonVertex_of_not_mem_nearSteinberg hp ha1 ha2 hs hw_π_lt1 hn_pos
      hnot_n
    have hF_rel :
        let F : ℤ → ℝ := fun r ↦ ghostDeltaPrime p a s k₀ r - |(r : ℝ)| * (q : ℝ)
        ((n - n_lo : ℕ) : ℝ) * F (ℓ_hi : ℤ) + ((n_hi - n : ℕ) : ℝ) * F (ℓ_lo : ℤ) ≤
          ((n_hi - n_lo : ℕ) : ℝ) * F (ℓ : ℤ) := by
      have hs1 : n - n_lo = ℓ - ℓ_lo := by omega
      have hs2 : n_hi - n = ℓ_hi - ℓ := by omega
      have hs3 : n_hi - n_lo = ℓ_hi - ℓ_lo := by omega
      rw [hs1, hs2, hs3]
      exact hF_chord
    exact not_isGhostPolygonVertex_of_chord_F hp ha1 ha2 hs k₀ L_max B_max ℓ_lo ℓ ℓ_hi
      hnew_even hℓ_lo_lt hℓ_lt_hi hℓ_hi_le hw_π_inv hne_all S_lt (q : ℝ) hv_eq hk₀_in le_rfl
      haff_ex n_lo n n_hi (ℓ_lo : ℤ) (ℓ : ℤ) (ℓ_hi : ℤ)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (hℓ_lo_lt.le.trans hℓ_lt_hi.le))
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hℓ_lt_hi.le)
      (by rw [abs_of_nonneg (by positivity)]) hn_lo hn_mid hn_hi (by omega) (by omega) hF_rel
      hvtx_n
  · by_contra hno
    push Not at hno
    set n_lo : ℕ := (c₀ - (ℓ_hi : ℤ)).toNat
    set n : ℕ := (c₀ - (ℓ : ℤ)).toNat
    set n_hi : ℕ := (c₀ - (ℓ_lo : ℤ)).toNat
    have hn_lo : (n_lo : ℤ) = c₀ + -(ℓ_hi : ℤ) := by
      have : 0 ≤ c₀ - (ℓ_hi : ℤ) := by omega
      omega
    have hn_mid : (n : ℤ) = c₀ + -(ℓ : ℤ) := by
      have : 0 ≤ c₀ - (ℓ : ℤ) := by omega
      omega
    have hn_hi : (n_hi : ℤ) = c₀ + -(ℓ_lo : ℤ) := by
      have : 0 ≤ c₀ - (ℓ_lo : ℤ) := by omega
      omega
    have hn_pos : 1 ≤ n := by omega
    have hnot_n : ∀ k' : ℕ, (n : ℝ) ∉ nearSteinbergInterval p a s w_π k' := by
      intro k' hmem
      by_cases hk' : k' = k₀
      · subst hk'
        exact hnot_self (by rw [hn_mid]; ring_nf; rw [abs_neg, abs_of_nonneg (by positivity)]) hmem
      · have hmem0 := hsub_nS k' hk' n hmem
        have hmem0' : (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
            nearSteinbergInterval p a s (w_k k₀) k' := by
          have : (n : ℝ) = (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast show (n : ℤ) = (k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) by omega
          rwa [← this]
        have hk_lt : k' < k₀ :=
          (not_isGhostDeltaVertex_of_mem_nearSteinberg hp ha1 ha2 hs hℓ_lt hk'
            (Or.inr hmem0')).2.1 hmem0'
        exact hno k' hk_lt hmem0'
    have hvtx_n := isGhostPolygonVertex_of_not_mem_nearSteinberg hp ha1 ha2 hs hw_π_lt1 hn_pos
      hnot_n
    have hF_rel :
        let F : ℤ → ℝ := fun r ↦ ghostDeltaPrime p a s k₀ r - |(r : ℝ)| * (q : ℝ)
        ((n - n_lo : ℕ) : ℝ) * F (-(ℓ_lo : ℤ)) + ((n_hi - n : ℕ) : ℝ) * F (-(ℓ_hi : ℤ)) ≤
          ((n_hi - n_lo : ℕ) : ℝ) * F (-(ℓ : ℤ)) := by
      dsimp only
      rw [hF_even ℓ_lo
          (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (hℓ_lo_lt.le.trans hℓ_lt_hi.le)),
        hF_even ℓ_hi (by rw [abs_of_nonneg (by positivity)]),
        hF_even ℓ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hℓ_lt_hi.le)]
      have hs1 : n - n_lo = ℓ_hi - ℓ := by omega
      have hs2 : n_hi - n = ℓ - ℓ_lo := by omega
      have hs3 : n_hi - n_lo = ℓ_hi - ℓ_lo := by omega
      rw [hs1, hs2, hs3, add_comm]
      exact hF_chord
    exact not_isGhostPolygonVertex_of_chord_F hp ha1 ha2 hs k₀ L_max B_max ℓ_lo ℓ ℓ_hi
      hnew_even hℓ_lo_lt hℓ_lt_hi hℓ_hi_le hw_π_inv hne_all S_lt (q : ℝ) hv_eq hk₀_in le_rfl
      haff_ex n_lo n n_hi (-(ℓ_hi : ℤ)) (-(ℓ : ℤ)) (-(ℓ_lo : ℤ))
      (by rw [abs_neg, abs_of_nonneg (by positivity)])
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast hℓ_lt_hi.le)
      (by rw [abs_neg, abs_of_nonneg (by positivity)]
          exact_mod_cast (hℓ_lo_lt.le.trans hℓ_lt_hi.le))
      hn_lo hn_mid hn_hi (by omega) (by omega) hF_rel hvtx_n

/-- **Liu–Truong–Xiao–Zhao near-Steinberg vertex characterization, interval nestedness, and
multiplicity linearity** (`[LTXZ24]`, Proposition 5.16, Theorem 5.19, and Proposition 5.26),
proved unconditionally from ghost degree-increment monotonicity and the `Δ - Δ'` duality and
quadratic lower bounds. -/
theorem ghostNearSteinbergVertices
    (p : ℕ) [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4)
    (hs : s < p - 1) {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K]
    {w_star : K} (hw : ‖w_star‖ < 1) :
    (∀ k_bullet k'_bullet : ℕ, k'_bullet ≠ k_bullet →
      1 ≤ nearSteinbergRadius p a s w_star k_bullet →
      ghostDeltaIncrement p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet) ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
      |(k'_bullet : ℤ) - (k_bullet : ℤ)| > (nearSteinbergRadius p a s w_star k_bullet : ℤ) ∧
        |unramifiedClassicalRank p a s k'_bullet -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
            (nearSteinbergRadius p a s w_star k_bullet : ℤ) ∧
        |(2 * (k'_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k'_bullet) -
          ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≥
            (nearSteinbergRadius p a s w_star k_bullet : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (IsGhostPolygonVertex p a s w_star n ↔
        ¬ ∃ k_bullet : ℕ, (n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet)) ∧
    (∀ k₁ k₂ : ℕ,
      Disjoint (nearSteinbergInterval p a s w_star k₁)
        (nearSteinbergInterval p a s w_star k₂) ∨
      nearSteinbergInterval p a s w_star k₁ ⊆ nearSteinbergInterval p a s w_star k₂ ∨
      nearSteinbergInterval p a s w_star k₂ ⊆ nearSteinbergInterval p a s w_star k₁) ∧
    (∀ k₀ ℓ : ℕ, ℓ < (newClassicalRank p a s k₀ / 2).toNat →
      (¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) ↔
        ∃ k₁ > k₀, (((k₀ : ℤ) + 1 - deltaShift p a s + (ℓ : ℤ) : ℤ) : ℝ) ∈
          nearSteinbergInterval p a s
            ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₁) ∧
      (¬ IsGhostDeltaVertex p a s k₀ (ℓ : ℤ) ↔
        ∃ k₂ < k₀, (((k₀ : ℤ) + 1 - deltaShift p a s - (ℓ : ℤ) : ℤ) : ℝ) ∈
          nearSteinbergInterval p a s
            ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) k₂)) ∧
    (∀ k_bullet k'_bullet : ℕ, k'_bullet ≠ k_bullet →
      1 ≤ nearSteinbergRadius p a s w_star k_bullet →
      ghostDeltaIncrement p a s k_bullet (nearSteinbergRadius p a s w_star k_bullet) ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k'_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ →
      ∃ u v : ℤ, ∀ n' : ℕ,
        |(n' : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤
          (nearSteinbergRadius p a s w_star k_bullet : ℤ) →
        (ghostExp p a s n' k'_bullet : ℤ) = u * (n' : ℤ) + v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k_bullet k'_bullet hk_ne hL1 hval
    have h2L := (nearSteinbergRadius_spec hL1).2.1
    exact nearSteinberg_exclusion hp ha1 ha2 hs hk_ne hL1 h2L hval
  · intro n hn
    constructor
    · intro hvtx ⟨k_bullet, hk⟩
      exact isGhostPolygonVertex_not_mem_nearSteinberg hp ha1 ha2 hs hw hn hvtx hk
    · intro hnot
      push Not at hnot
      exact isGhostPolygonVertex_of_not_mem_nearSteinberg hp ha1 ha2 hs hw hn hnot
  · intro k₁ k₂
    exact nearSteinbergInterval_nested hp ha1 ha2 hs w_star k₁ k₂
  · intro k₀ ℓ hℓ_lt
    have hcon := exists_mem_nearSteinberg_of_not_isGhostDeltaVertex p hp ha1 ha2 hs k₀ ℓ hℓ_lt
    refine ⟨⟨fun hnv ↦ (hcon hnv).1,
      fun ⟨k₁, hk₁, hmem⟩ ↦ ?_⟩,
      ⟨fun hnv ↦ (hcon hnv).2,
      fun ⟨k₂, hk₂, hmem⟩ ↦ ?_⟩⟩
    · exact (not_isGhostDeltaVertex_of_mem_nearSteinberg hp ha1 ha2 hs hℓ_lt hk₁.ne'
        (Or.inl hmem)).2.2
    · exact (not_isGhostDeltaVertex_of_mem_nearSteinberg hp ha1 ha2 hs hℓ_lt hk₂.ne
        (Or.inr hmem)).2.2
  · intro k_bullet k'_bullet hk_ne hL1 hval
    have h2L := (nearSteinbergRadius_spec hL1).2.1
    exact ghostExp_affine_of_le_val hp ha1 ha2 hs hk_ne hL1 h2L hval

end PaperLib.ModularForm.GhostSeries
