/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostLagrangeChords

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ghost Hermite–Lagrange Summand Bounds

This module proves that every Hermite–Lagrange interpolation summand bounded by
`Δ_{k, d_k^new / 2 - i} - Δ'_{k, d_k^new / 2 - m_n(k)}` lies on or above `NP(G_{a, s}(w_⋆, -))`
(and strictly above at vertices) as well as `\underline{Δ}_{k_0}` (and strictly above at vertices
of `\underline{Δ}_{k_0}`).

## Main declarations

* `ModularForm.GhostSeries.ghostLagrangeSummand_above_newtonPolygon`
* `ModularForm.GhostSeries.ghostLagrangeSummand_above_deltaHull`
-/

public section

open scoped BigOperators

namespace ModularForm.GhostSeries

private lemma affine_zero_of_interior_zero {n_minus n n_plus : ℕ} (hlt1 : n_minus < n)
    (hlt2 : n < n_plus) {f : ℕ → ℕ} (hfn : f n = 0) {u v : ℤ}
    (haff : ∀ m : ℕ, n_minus ≤ m → m ≤ n_plus → (f m : ℤ) = u * (m : ℤ) + v) :
    ∀ m : ℕ, n_minus ≤ m → m ≤ n_plus → f m = 0 := by
  have h0_m : (0 : ℤ) ≤ u * (n_minus : ℤ) + v := by
    rw [← haff n_minus le_rfl (hlt1.trans hlt2).le]; positivity
  have h0_p : (0 : ℤ) ≤ u * (n_plus : ℤ) + v := by
    rw [← haff n_plus (hlt1.trans hlt2).le le_rfl]; positivity
  have h0_n : u * (n : ℤ) + v = 0 := by
    rw [← haff n hlt1.le hlt2.le, hfn]; rfl
  have hu0 : u = 0 := by
    have hm : u * ((n_minus : ℤ) - (n : ℤ)) ≥ 0 := by linarith
    have hp : u * ((n_plus : ℤ) - (n : ℤ)) ≥ 0 := by linarith
    have d1 : (n_minus : ℤ) - (n : ℤ) < 0 := by omega
    have d2 : 0 < (n_plus : ℤ) - (n : ℤ) := by omega
    nlinarith
  have hv0 : v = 0 := by rw [hu0, zero_mul, zero_add] at h0_n; exact h0_n
  intro m hm1 hm2
  have hm0 := haff m hm1 hm2
  rw [hu0, hv0] at hm0
  omega

private lemma padicNormAddVal_mul_untop₀_aux {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (padicNormAddVal p K (x * y)).untop₀ =
      (padicNormAddVal p K x).untop₀ + (padicNormAddVal p K y).untop₀ := by
  rw [padicNormAddVal_apply_of_ne_zero (mul_ne_zero hx hy),
    padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.untop₀_coe, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  ring

private lemma padicNormAddVal_pow_untop₀_aux {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x : K} {m : ℕ} (hxm : x ^ m ≠ 0) :
    (padicNormAddVal p K (x ^ m)).untop₀ = (m : ℝ) * (padicNormAddVal p K x).untop₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ'] at hxm ⊢
    have hx : x ≠ 0 := left_ne_zero_of_mul hxm
    have hm : x ^ m ≠ 0 := right_ne_zero_of_mul hxm
    rw [padicNormAddVal_mul_untop₀_aux hx hm, ih hm]
    push_cast; ring

private lemma padicNormAddVal_algebraMap_padic_aux {p : ℕ} [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] (x : ℚ_[p]) :
    padicNormAddVal p K (algebraMap ℚ_[p] K x) = padicNormAddVal p ℚ_[p] x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxK : algebraMap ℚ_[p] K x ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ_[p] K) (RingHom.injective _)).mpr hx
    rw [padicNormAddVal_apply_of_ne_zero hxK, padicNormAddVal_apply_of_ne_zero hx, norm_algebraMap']

private lemma norm_lt_of_padicNormAddVal_lt_aux {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : (padicNormAddVal p K y).untop₀ < (padicNormAddVal p K x).untop₀) :
    ‖x‖ < ‖y‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  rw [padicNormAddVal_apply_of_ne_zero hx, padicNormAddVal_apply_of_ne_zero hy,
    WithTop.untop₀_coe, WithTop.untop₀_coe, div_lt_div_iff_of_pos_right hlogp, neg_lt_neg_iff]
    at hlt
  exact (Real.log_lt_log_iff (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)).mp hlt

private lemma norm_add_eq_right_of_norm_lt_aux {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (hlt : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_eq_right hlt.le).le) ?_
  have h := IsUltrametricDist.norm_add_le_max (-a) (a + b)
  rw [neg_add_cancel_left, norm_neg] at h
  rcases max_cases ‖a‖ ‖a + b‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith

private lemma nearSteinbergRadius_spec_s {p : ℕ} [Fact p.Prime] {a s : ℕ} {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} {k_bullet : ℕ}
    (hL : 1 ≤ nearSteinbergRadius p a s w_star k_bullet) :
    let L := nearSteinbergRadius p a s w_star k_bullet
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    L ≤ L_max ∧
      2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet ∧
      (w_star = w_k ∨
        ghostDeltaIncrement p a s k_bullet L ≤ (padicNormAddVal p K (w_star - w_k)).untop₀) ∧
      (∀ r : ℕ, L < r → r ≤ L_max →
        w_star ≠ w_k ∧
          (padicNormAddVal p K (w_star - w_k)).untop₀ <
            ghostDeltaIncrement p a s k_bullet r) := by
  classical
  intro L L_max w_k
  let P_pred : ℕ → Prop := fun r ↦
    w_star = w_k ∨
      ghostDeltaIncrement p a s k_bullet r ≤ (padicNormAddVal p K (w_star - w_k)).untop₀
  let S := (Finset.Icc 1 L_max).filter P_pred
  have hL_sup : nearSteinbergRadius p a s w_star k_bullet = S.sup id := by
    rw [nearSteinbergRadius_eq]; dsimp only
    congr 1; ext r; simp only [S, P_pred, w_k, @Finset.mem_filter]; rfl
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : nearSteinbergRadius p a s w_star k_bullet = 0 := by rw [hL_sup, hemp]; rfl
    omega
  obtain ⟨r_max, hr_mem, hr_eq⟩ := S.exists_mem_eq_sup hS_ne id
  have hL_eq_rm : L = r_max := by dsimp [L, id] at hr_eq ⊢; rw [hL_sup, hr_eq]
  have hL_mem : L ∈ S := hL_eq_rm ▸ hr_mem
  obtain ⟨hL_icc, hL_pred⟩ := (Finset.mem_filter.mp hL_mem).imp Finset.mem_Icc.mp id
  have h2L : 2 * (L : ℤ) ≤ newClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet
    have hnn : 0 ≤ newClassicalRank p a s k_bullet := by
      by_contra hneg
      have h0 : L_max = 0 := by dsimp [L_max]; omega
      omega
    dsimp [L_max] at hL_icc; omega
  refine ⟨hL_icc.2, h2L, hL_pred, fun r hr_gt hr_le ↦ ?_⟩
  have hr_not_S : r ∉ S := by
    intro hmem
    have hle : id r ≤ S.sup id := Finset.le_sup (f := id) hmem
    dsimp [id] at hle
    rw [← hL_sup] at hle
    dsimp [L] at hr_gt; omega
  have hr_icc : r ∈ Finset.Icc 1 L_max := Finset.mem_Icc.mpr ⟨by omega, hr_le⟩
  have hnot_P : ¬ P_pred r := fun hp ↦ hr_not_S (Finset.mem_filter.mpr ⟨hr_icc, hp⟩)
  dsimp [P_pred] at hnot_P
  push Not at hnot_P
  exact hnot_P

private lemma unramifiedClassicalRank_nonneg_s {p a s : ℕ} (hp : 2 < p) (hs : s < p - 1)
    (k_bullet : ℕ) : 0 ≤ unramifiedClassicalRank p a s k_bullet := by
  have hs_z : (s : ℤ) < (p : ℤ) - 1 := by omega
  have hu_lt := modSubOne_lt hp ((a : ℤ) + (s : ℤ))
  have hu_z : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) < (p : ℤ) - 1 := by omega
  have hd1 : deltaShift p a s ≤ 1 := by
    rw [deltaShift_eq]
    have hlt2 : ((s : ℤ) + (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ)) / ((p : ℤ) - 1) < 2 :=
      Int.ediv_lt_of_lt_mul (by omega) (by omega)
    omega
  have ht1 : urShift1 p a s ≤ (p : ℤ) + 1 := by rw [urShift1_eq]; split_ifs <;> omega
  have ht2 : urShift2 p a s ≤ (p : ℤ) + 1 := by rw [urShift2_eq]; split_ifs <;> omega
  rw [unramifiedClassicalRank_eq]
  have h1 : -1 ≤ ((k_bullet : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  have h2 : -1 ≤ ((k_bullet : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
    Int.le_ediv_of_mul_le (by omega) (by omega)
  omega

private lemma ghostHatFactor_eq_insert_mul {p : ℕ} [Fact p.Prime] (a s : ℕ) (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (m : ℕ) {S : Finset ℕ} {kb : ℕ} (hkb : kb ∉ S) :
    ghostHatFactor p a s m S =
      ghostHatFactor p a s m (insert kb S) *
        (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
          ghostExp p a s m kb := by
  rw [ghostHatFactor_eq, ghostHatFactor_eq]
  rcases lt_or_ge kb (ghostSupportBound p m) with hlt | hge
  · have hnot_mem : kb ∉ (Finset.range (ghostSupportBound p m)) \ insert kb S :=
      fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self kb S)
    have hins : (Finset.range (ghostSupportBound p m)) \ S =
        insert kb ((Finset.range (ghostSupportBound p m)) \ insert kb S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxS⟩
        rcases eq_or_ne x kb with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, fun hor ↦ hor.elim hne hxS⟩
      · rintro (rfl | ⟨hx, hx_not⟩)
        · exact ⟨hlt, hkb⟩
        · exact ⟨hx, fun hxS ↦ hx_not (Or.inr hxS)⟩
    rw [hins, Finset.prod_insert hnot_mem, mul_comm]
  · rw [ghostExp_eq_zero_of_ge_bound hp ha hs hge, pow_zero, mul_one]
    congr 1
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxS⟩
      exact ⟨hx, fun hor ↦ hor.elim (by omega) hxS⟩
    · rintro ⟨hx, hx_not⟩
      exact ⟨hx, fun hxS ↦ hx_not (Or.inr hxS)⟩

private lemma wk_eval_sub_ghostDeltaPrime {p : ℕ} [Fact p.Prime] (a s : ℕ) (hp : 2 < p)
    (ha : a < p - 1) (hs : s < p - 1) (k_bullet m : ℕ) {S₀ : Finset ℕ}
    (hS₀ : S₀ = ∅ ∨ ∃ k₀ : ℕ, k₀ ≠ k_bullet ∧ S₀ = {k₀}) :
    let wk_zp := weightPoint p (ghostWeight p a s k_bullet : ℤ)
    let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s m (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀ -
    ghostDeltaPrime p a s k_bullet ((m : ℤ) - c_k) =
    ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m : ℝ) - (c_k : ℝ)) -
      ∑ k₀ ∈ S₀, (ghostExp p a s m k₀ : ℝ) *
        (padicNormAddVal p ℚ_[p]
          ((wk_zp : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ := by
  intro wk_zp c_k
  rcases hS₀ with rfl | ⟨k₀, hk₀_ne, rfl⟩
  · simp only [Finset.insert_empty, Finset.sum_empty, sub_zero]
    have hidx : ((k_bullet : ℤ) + 1 - deltaShift p a s + ((m : ℤ) - c_k)).toNat = m := by
      dsimp [c_k]; omega
    have hdp : ghostDeltaPrime p a s k_bullet ((m : ℤ) - c_k) =
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s m {k_bullet}).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀ -
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (((m : ℤ) - c_k : ℤ) : ℝ) := by
      rw [ghostDeltaPrime_eq, hidx, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
    rw [hdp]; push_cast; ring
  · rw [Finset.sum_singleton, padicNormAddVal_ghostHatFactor_pair_eval hp ha hs m hk₀_ne]
    dsimp [c_k, wk_zp]; push_cast; ring

private abbrev IsPuncturedSpec (p : ℕ) [Fact p.Prime] (a s n k_bullet : ℕ) {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] (w_star : K) (S₀ : Finset ℕ) : Prop :=
  S₀ = ∅ ∨ ∃ k₀ : ℕ, k₀ ≠ k_bullet ∧ S₀ = {k₀} ∧
    w_star = algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) ∧
    ghostExp p a s n k₀ ≠ 0

private abbrev HasPuncturedChordDominance (p a s n : ℕ) (S₀ : Finset ℕ) (Y : ℕ → WithTop ℝ)
    (P_real : ℝ) : Prop :=
  ∃ n_minus n_plus : ℕ, n_minus < n ∧ n < n_plus ∧ Y n_minus ≠ ⊤ ∧ Y n_plus ≠ ⊤ ∧
    (∀ k₀ ∈ S₀, unramifiedClassicalRank p a s k₀ ≤ (n_minus : ℤ) ∧
      (n_plus : ℤ) ≤ 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k₀) ∧
    (((n - n_minus : ℕ) : ℝ) * (Y n_plus).untop₀ +
        ((n_plus - n : ℕ) : ℝ) * (Y n_minus).untop₀) /
      ((n_plus - n_minus : ℕ) : ℝ) ≤ P_real

/-- Case A chord dominance: when `(n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet`, the
Hermite–Lagrange summand at `n` lies on or above the `[c_k - L, c_k + L]` chord. -/
private lemma summand_caseA_chord {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1)
    {n k_bullet i : ℕ} (hi : i < ghostExp p a s n k_bullet) {vA : ℝ}
    (hvA : ghostDelta p a s k_bullet
        (((newClassicalRank p a s k_bullet / 2).toNat - i : ℕ) : ℤ) -
      ghostDeltaPrime p a s k_bullet
        (((newClassicalRank p a s k_bullet / 2).toNat - ghostExp p a s n k_bullet : ℕ) : ℤ) ≤ vA)
    {S₀ : Finset ℕ} (hk_not_S₀ : k_bullet ∉ S₀)
    (hS₀_spec : IsPuncturedSpec p a s n k_bullet w_star S₀)
    (hno_zero : Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
      (ghostHatFactor p a s n (insert k_bullet S₀)) ≠ 0)
    (hi_wk : i = 0 ∨ w_star ≠
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))
    (hcaseA : (n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet) :
    let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    let Y : ℕ → WithTop ℝ := fun m ↦
      padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s m S₀))
    let P_real : ℝ := vA + (i : ℝ) * (padicNormAddVal p K (w_star - w_k)).untop₀ +
      (padicNormAddVal p K
        (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n (insert k_bullet S₀)))).untop₀
    HasPuncturedChordDominance p a s n S₀ Y P_real := by
  intro ι_K w_k Y P_real
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  have hm_ne : ghostExp p a s n k_bullet ≠ 0 := by omega
  obtain ⟨_, hexp_z, h2abs⟩ := ghostExp_eq_half_new_sub_abs hm_ne
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  set m_nk : ℕ := ghostExp p a s n k_bullet
  set c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  change (ghostExp p a s n k_bullet : ℤ) = newClassicalRank p a s k_bullet / 2 - |(n : ℤ) - c_k|
    at hexp_z
  change 2 * |(n : ℤ) - c_k| + 2 ≤ newClassicalRank p a s k_bullet at h2abs
  have habs_nn : 0 ≤ |(n : ℤ) - c_k| := abs_nonneg _
  set ℓ_abs : ℕ := Int.natAbs ((n : ℤ) - c_k)
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
  have hℓ_sub : L_max - m_nk = ℓ_abs := by
    have : (ℓ_abs : ℤ) = |(n : ℤ) - c_k| := Int.natCast_natAbs _
    dsimp [m_nk]; omega
  set v_wk : ℝ := (padicNormAddVal p K (w_star - w_k)).untop₀
  set wk_zp := weightPoint p (ghostWeight p a s k_bullet : ℤ)
  set wk_qp : ℚ_[p] := (wk_zp : ℚ_[p])
  have hmega_w := ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw
  set L : ℕ := nearSteinbergRadius p a s w_star k_bullet
  have hL_pos : 1 ≤ L := by
    by_contra h0
    rw [nearSteinbergInterval_eq] at hcaseA
    simp [L, show L = 0 by omega] at hcaseA
  obtain ⟨hL_le_max, h2L, hL_pred, _⟩ := nearSteinbergRadius_spec_s hL_pos
  have hc_minus_nn : 0 ≤ c_k - (L : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet
    have := unramifiedClassicalRank_nonneg_s (a := a) hp2 hs k_bullet
    dsimp [c_k]; omega
  set n_minus : ℕ := (c_k - (L : ℤ)).toNat
  set n_plus : ℕ := (c_k + (L : ℤ)).toNat
  have hnm_z : (n_minus : ℤ) = c_k - (L : ℤ) := Int.toNat_of_nonneg hc_minus_nn
  have hnp_z : (n_plus : ℤ) = c_k + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hn_in : n_minus < n ∧ n < n_plus := by
    rw [nearSteinbergInterval_eq] at hcaseA
    simp only [L, show L ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hcaseA
    have h1 : c_k - (L : ℤ) < (n : ℤ) := by exact_mod_cast hcaseA.1
    have h2 : (n : ℤ) < c_k + (L : ℤ) := by exact_mod_cast hcaseA.2
    exact ⟨by omega, by omega⟩
  have hS₀_hull : ∀ k₀ ∈ S₀, unramifiedClassicalRank p a s k₀ ≤ (n_minus : ℤ) ∧
      (n_plus : ℤ) ≤ 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k₀ := by
    intro k₀ hk₀_in
    rcases hS₀_spec with rfl | ⟨k₀', hk₀'_ne, hsing, hw_eq_k₀, hexp_k₀⟩
    · simp at hk₀_in
    · rw [hsing, Finset.mem_singleton] at hk₀_in; subst hk₀_in
      have hw_ne_wk : w_star ≠ w_k := by
        rw [hw_eq_k₀]; intro heq
        have hw_eq := weightPoint_injective hp2_ne
          (PadicInt.coe_inj.mp ((RingHom.injective (algebraMap ℚ_[p] K)) heq))
        rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
        have hmul : ((p - 1 : ℕ) : ℤ) * (k₀ : ℤ) = ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) := by
          push_cast at hw_eq ⊢; linarith
        exact hk₀'_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul))
      have hinc_k₀ : ghostDeltaIncrement p a s k_bullet L ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) - wk_qp)).untop₀ := by
        have hv : ghostDeltaIncrement p a s k_bullet L ≤
            (padicNormAddVal p K (w_star - w_k)).untop₀ :=
          hL_pred.resolve_left hw_ne_wk
        have hveq : (padicNormAddVal p K (w_star - w_k)).untop₀ =
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) - wk_qp)).untop₀ := by
          dsimp [w_k, wk_qp]
          rw [hw_eq_k₀, ← map_sub, padicNormAddVal_algebraMap_padic_aux]
        rwa [← hveq]
      obtain ⟨_, hex_ur, hex_hi⟩ := hmega_w.1 k_bullet k₀ hk₀'_ne hL_pos hinc_k₀
      have hex_ur' : |unramifiedClassicalRank p a s k₀ - c_k| ≥ (L : ℤ) := hex_ur
      have hex_hi' : |(2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k₀) - c_k| ≥ (L : ℤ) := hex_hi
      have hn_k₀ : unramifiedClassicalRank p a s k₀ < (n : ℤ) ∧
          (n : ℤ) < 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k₀ := by
        have hn0 : n ≠ 0 := by obtain ⟨hn1, _, _⟩ := ghostExp_eq_half_new_sub_abs hexp_k₀; omega
        rw [ghostExp_eq] at hexp_k₀
        simp only [hn0, ↓reduceIte] at hexp_k₀
        by_contra hnot; rw [ite_eq_right hnot] at hexp_k₀; exact hexp_k₀ rfl
      refine ⟨?_, ?_⟩
      · rcases abs_cases (unramifiedClassicalRank p a s k₀ - c_k) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          (rw [h] at hex_ur'; omega)
      · rcases abs_cases ((2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s k₀) - c_k) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          (rw [h] at hex_hi'; omega)
  have hno_root_A : ∀ kb ∉ insert k_bullet S₀,
      w_star = algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
      ∀ n' : ℕ, |(n' : ℤ) - c_k| ≤ (L : ℤ) → ghostExp p a s n' kb = 0 := by
    intro kb hkb_not hw_eq_kb
    have hkb_ne : kb ≠ k_bullet := fun heq ↦ hkb_not (heq ▸ Finset.mem_insert_self _ _)
    have hw_ne_wk : w_star ≠ w_k := by
      rw [hw_eq_kb]; intro heq
      have hw_eq := weightPoint_injective hp2_ne
        (PadicInt.coe_inj.mp ((RingHom.injective (algebraMap ℚ_[p] K)) heq))
      rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
      have hmul : ((p - 1 : ℕ) : ℤ) * (kb : ℤ) = ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) := by
        push_cast at hw_eq ⊢; linarith
      exact hkb_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul))
    have hinc_kb : ghostDeltaIncrement p a s k_bullet L ≤
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) - wk_qp)).untop₀ := by
      have hv : ghostDeltaIncrement p a s k_bullet L ≤
          (padicNormAddVal p K (w_star - w_k)).untop₀ :=
        hL_pred.resolve_left hw_ne_wk
      have hveq : (padicNormAddVal p K (w_star - w_k)).untop₀ =
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) - wk_qp)).untop₀ := by
        dsimp [w_k, wk_qp]
        rw [hw_eq_kb, ← map_sub, padicNormAddVal_algebraMap_padic_aux]
      rwa [← hveq]
    obtain ⟨u_z, v_z, huv⟩ := hmega_w.2.2.2.2 k_bullet kb hkb_ne hL_pos hinc_kb
    have h0_at_n : ghostExp p a s n kb = 0 := by
      by_contra hexp_pos
      have hfac := ghostHatFactor_eq_insert_mul a s hp2 (by omega) hs n hkb_not
      have hev := congrArg (Polynomial.eval₂ ι_K w_star) hfac
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C] at hev
      have hsub0 : w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) = 0 := by
        rw [hw_eq_kb]; exact sub_self _
      rw [hsub0, zero_pow hexp_pos, mul_zero] at hev
      exact hno_zero hev
    intro n' hn'
    have hn'_bds := abs_le.mp hn'
    exact affine_zero_of_interior_zero hn_in.1 hn_in.2 h0_at_n
      (fun m hm1 hm2 ↦ huv m (abs_le.mpr ⟨by omega, by omega⟩)) n' (by omega) (by omega)
  obtain ⟨u₁, v₁, huv₁⟩ := ghostShifting_differs_by_linear hp ha1 ha2 hs hw hL_pos
    (Finset.mem_insert_self k_bullet S₀) hno_root_A
  have hexp_end : ∀ n_e : ℕ, (n_e = n_minus ∨ n_e = n_plus) →
      ghostExp p a s n_e k_bullet = L_max - L := by
    intro n_e hne_or
    have hur_eq : unramifiedClassicalRank p a s k_bullet = c_k - (L_max : ℤ) := by
      have := newClassicalRank_eq p a s k_bullet; dsimp [c_k]; omega
    have hL_le_max' : L ≤ L_max := hL_le_max
    rcases eq_or_lt_of_le hL_le_max' with hL_eq | hL_lt
    · rw [hL_eq, Nat.sub_self, ghostExp_eq]
      dsimp only
      split_ifs with h0 hcond
      · rfl
      · exfalso; rw [hur_eq] at hcond
        rcases hne_or with rfl | rfl <;> [rw [hnm_z] at hcond; rw [hnp_z] at hcond] <;>
          (rw [hL_eq] at hcond; dsimp [c_k] at hcond; omega)
      · rfl
    · have hne_pos : 1 ≤ n_e := by
        have hnn := unramifiedClassicalRank_nonneg_s (a := a) hp2 hs k_bullet
        rcases hne_or with rfl | rfl <;> omega
      rw [ghostExp_eq]
      simp only [show n_e ≠ 0 by omega, ↓reduceIte]
      have hcond : unramifiedClassicalRank p a s k_bullet < (n_e : ℤ) ∧
          (n_e : ℤ) < 2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k_bullet := by
        rw [hur_eq]
        rcases hne_or with rfl | rfl <;> (dsimp [c_k] at hnm_z hnp_z ⊢; omega)
      rw [ite_eq_left hcond, hur_eq]
      rcases hne_or with rfl | rfl <;> (dsimp [c_k] at hnm_z hnp_z ⊢; omega)
  have hL_eq_of_eq : w_star = w_k → L = L_max := by
    intro hw_eq
    by_contra hne_max
    obtain ⟨hne_wk, _⟩ :=
      (nearSteinbergRadius_spec_s hL_pos).2.2.2 L_max (lt_of_le_of_ne hL_le_max hne_max) le_rfl
    exact hne_wk hw_eq
  have hY_end : ∀ n_e : ℕ, (n_e = n_minus ∨ n_e = n_plus) →
      Y n_e ≠ ⊤ ∧
        (Y n_e).untop₀ = ((L_max - L : ℕ) : ℝ) * v_wk +
          (padicNormAddVal p K
            (Polynomial.eval₂ ι_K w_star
              (ghostHatFactor p a s n_e (insert k_bullet S₀)))).untop₀ := by
    intro n_e hne_or
    have habs_e : |(n_e : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) := by
      change |(n_e : ℤ) - c_k| ≤ (L : ℤ)
      rcases hne_or with rfl | rfl <;> (refine abs_le.mpr ⟨by omega, by omega⟩)
    obtain ⟨hev_S_ne, _⟩ := huv₁ n_e habs_e
    have hfac := ghostHatFactor_eq_insert_mul a s hp2 (by omega) hs n_e hk_not_S₀
    have heval_Y : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n_e S₀) =
        Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n_e (insert k_bullet S₀)) *
          (w_star - w_k) ^ (L_max - L) := by
      rw [hfac, hexp_end n_e hne_or, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rfl
    have hpow_ne : (w_star - w_k) ^ (L_max - L) ≠ 0 := by
      by_cases heq : w_star = w_k
      · rw [hL_eq_of_eq heq, Nat.sub_self, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ (sub_ne_zero.mpr heq)
    dsimp [Y]; rw [heval_Y]
    exact ⟨by rw [padicNormAddVal_apply_of_ne_zero (mul_ne_zero hev_S_ne hpow_ne)]
              exact WithTop.coe_ne_top,
      by rw [padicNormAddVal_mul_untop₀_aux hev_S_ne hpow_ne,
             padicNormAddVal_pow_untop₀_aux hpow_ne, add_comm]⟩
  refine ⟨n_minus, n_plus, hn_in.1, hn_in.2, (hY_end n_minus (Or.inl rfl)).1,
    (hY_end n_plus (Or.inr rfl)).1, hS₀_hull, ?_⟩
  rw [(hY_end n_minus (Or.inl rfl)).2, (hY_end n_plus (Or.inr rfl)).2]
  set Q'_m : ℝ := ((L_max - L : ℕ) : ℝ) * v_wk +
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s n_minus (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀
  set Q'_p : ℝ := ((L_max - L : ℕ) : ℝ) * v_wk +
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s n_plus (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀
  set P'_val : ℝ := vA + (i : ℝ) * v_wk +
    (padicNormAddVal p ℚ_[p]
      (((ghostHatFactor p a s n (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀
  have habs_n_L : |(n : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) := by
    change |(n : ℤ) - c_k| ≤ (L : ℤ); exact abs_le.mpr ⟨by omega, by omega⟩
  have habs_m_L : |(n_minus : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) := by
    change |(n_minus : ℤ) - c_k| ≤ (L : ℤ); exact abs_le.mpr ⟨by omega, by omega⟩
  have habs_p_L : |(n_plus : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) := by
    change |(n_plus : ℤ) - c_k| ≤ (L : ℤ); exact abs_le.mpr ⟨by omega, by omega⟩
  refine chord_le_of_affine_diff hn_in.1 hn_in.2 (P'_val := P'_val) (R'_m := Q'_m)
    (R'_p := Q'_p) (u := u₁) (v := v₁)
    (by have := (huv₁ n habs_n_L).2; dsimp [P_real, P'_val]; linarith)
    (by have := (huv₁ n_minus habs_m_L).2; dsimp [Q'_m]; linarith)
    (by have := (huv₁ n_plus habs_p_L).2; dsimp [Q'_p]; linarith) ?_
  have hS₀_pair : S₀ = ∅ ∨ ∃ k₀ : ℕ, k₀ ≠ k_bullet ∧ S₀ = {k₀} := by
    rcases hS₀_spec with rfl | ⟨k₀, hk₀_ne, hsing, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k₀, hk₀_ne, hsing⟩
  have hexp_S₀_aff : ∃ u₂ v₂ : ℝ,
      ∀ m : ℕ, |(m : ℤ) - ((k_bullet : ℤ) + 1 - deltaShift p a s)| ≤ (L : ℤ) →
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m : ℝ) - (c_k : ℝ)) -
          (∑ k₀ ∈ S₀, (ghostExp p a s m k₀ : ℝ) *
            (padicNormAddVal p ℚ_[p]
              (wk_qp - ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀) =
          u₂ * (m : ℝ) + v₂ := by
    rcases hS₀_spec with rfl | ⟨k₀, hk₀_ne, rfl, hw_eq_k₀, _⟩
    · refine ⟨((ghostWeight p a s k_bullet : ℝ) - 2) / 2,
        -(((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (c_k : ℝ)), fun m _ ↦ ?_⟩
      simp only [Finset.sum_empty, sub_zero]; ring
    · have hw_ne_wk : w_star ≠ w_k := by
        rw [hw_eq_k₀]; intro heq
        have hw_eq := weightPoint_injective hp2_ne
          (PadicInt.coe_inj.mp ((RingHom.injective (algebraMap ℚ_[p] K)) heq))
        rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
        have hmul : ((p - 1 : ℕ) : ℤ) * (k₀ : ℤ) = ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) := by
          push_cast at hw_eq ⊢; linarith
        exact hk₀_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul))
      have hinc_k₀ : ghostDeltaIncrement p a s k_bullet L ≤
          (padicNormAddVal p ℚ_[p]
            (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) - wk_qp)).untop₀ := by
        have hv : ghostDeltaIncrement p a s k_bullet L ≤
            (padicNormAddVal p K (w_star - w_k)).untop₀ :=
          hL_pred.resolve_left hw_ne_wk
        have hveq : (padicNormAddVal p K (w_star - w_k)).untop₀ =
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) - wk_qp)).untop₀ := by
          dsimp [w_k, wk_qp]
          rw [hw_eq_k₀, ← map_sub, padicNormAddVal_algebraMap_padic_aux]
        rwa [← hveq]
      obtain ⟨uz, vz, huvz⟩ := hmega_w.2.2.2.2 k_bullet k₀ hk₀_ne hL_pos hinc_k₀
      set v_kk₀ := (padicNormAddVal p ℚ_[p]
        (wk_qp - ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
      refine ⟨((ghostWeight p a s k_bullet : ℝ) - 2) / 2 - (uz : ℝ) * v_kk₀,
        -(((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (c_k : ℝ)) - (vz : ℝ) * v_kk₀,
        fun m hm ↦ ?_⟩
      rw [Finset.sum_singleton]
      have hm_r : (ghostExp p a s m k₀ : ℝ) = (uz : ℝ) * (m : ℝ) + (vz : ℝ) := by
        exact_mod_cast huvz m hm
      rw [hm_r]; ring
  obtain ⟨u₂, v₂, huv₂⟩ := hexp_S₀_aff
  set Q''_m : ℝ := ((L_max - L : ℕ) : ℝ) * v_wk +
    ghostDeltaPrime p a s k_bullet ((n_minus : ℤ) - c_k)
  set Q''_p : ℝ := ((L_max - L : ℕ) : ℝ) * v_wk +
    ghostDeltaPrime p a s k_bullet ((n_plus : ℤ) - c_k)
  set P''_val : ℝ := vA + (i : ℝ) * v_wk + ghostDeltaPrime p a s k_bullet ((n : ℤ) - c_k)
  refine chord_le_of_affine_diff hn_in.1 hn_in.2 (P'_val := P''_val) (R'_m := Q''_m)
    (R'_p := Q''_p) (u := u₂) (v := v₂)
    (by have h1 := wk_eval_sub_ghostDeltaPrime a s hp2 (by omega) hs k_bullet n hS₀_pair
        have h2 := huv₂ n habs_n_L; dsimp [P'_val, P''_val, c_k, wk_qp] at h1 h2 ⊢; linarith)
    (by have h1 := wk_eval_sub_ghostDeltaPrime a s hp2 (by omega) hs k_bullet n_minus hS₀_pair
        have h2 := huv₂ n_minus habs_m_L; dsimp [Q'_m, Q''_m, c_k, wk_qp] at h1 h2 ⊢; linarith)
    (by have h1 := wk_eval_sub_ghostDeltaPrime a s hp2 (by omega) hs k_bullet n_plus hS₀_pair
        have h2 := huv₂ n_plus habs_p_L; dsimp [Q'_p, Q''_p, c_k, wk_qp] at h1 h2 ⊢; linarith) ?_
  have hdp_m : ghostDeltaPrime p a s k_bullet ((n_minus : ℤ) - c_k) =
      ghostDelta p a s k_bullet (L : ℤ) := by
    rw [hnm_z, show c_k - (L : ℤ) - c_k = -(L : ℤ) by ring,
      ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet
        (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h2L),
      ← ghostDelta_eq_ghostDeltaPrime_of_vertex (isGhostDeltaVertex_nearSteinbergRadius hL_pos)]
  have hdp_p : ghostDeltaPrime p a s k_bullet ((n_plus : ℤ) - c_k) =
      ghostDelta p a s k_bullet (L : ℤ) := by
    rw [hnp_z, show c_k + (L : ℤ) - c_k = (L : ℤ) by ring,
      ← ghostDelta_eq_ghostDeltaPrime_of_vertex (isGhostDeltaVertex_nearSteinbergRadius hL_pos)]
  have hdp_n : ghostDeltaPrime p a s k_bullet ((n : ℤ) - c_k) =
      ghostDeltaPrime p a s k_bullet ((L_max - m_nk : ℕ) : ℤ) := by
    rw [hℓ_sub]
    rcases le_or_gt 0 ((n : ℤ) - c_k) with hnn | hneg
    · congr 1; rw [Int.natCast_natAbs, abs_of_nonneg hnn]
    · have hz : (n : ℤ) - c_k = -(ℓ_abs : ℤ) := by
        have : (ℓ_abs : ℤ) = -((n : ℤ) - c_k) := by rw [Int.natCast_natAbs, abs_of_neg hneg]
        omega
      rw [hz, ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet
        (by have : (ℓ_abs : ℤ) = |(n : ℤ) - c_k| := Int.natCast_natAbs _
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)]
  have hchord_const : (((n - n_minus : ℕ) : ℝ) * Q''_p + ((n_plus - n : ℕ) : ℝ) * Q''_m) /
      ((n_plus - n_minus : ℕ) : ℝ) =
      ((L_max - L : ℕ) : ℝ) * v_wk + ghostDelta p a s k_bullet (L : ℤ) := by
    dsimp [Q''_m, Q''_p]; rw [hdp_m, hdp_p]
    have hd_sum : ((n_plus - n_minus : ℕ) : ℝ) =
        ((n - n_minus : ℕ) : ℝ) + ((n_plus - n : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n_plus - n_minus = (n - n_minus) + (n_plus - n))
    have hd_pos : 0 < ((n_plus - n_minus : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n_plus - n_minus)
    rw [div_eq_iff hd_pos.ne', hd_sum]; ring
  rw [hchord_const]; dsimp [P''_val]; rw [hdp_n]
  by_cases hw_eq : w_star = w_k
  · have hi0 : i = 0 := hi_wk.resolve_right (not_not.mpr hw_eq)
    have hvA0 := hvA
    change ghostDelta p a s k_bullet ((L_max - i : ℕ) : ℤ) -
      ghostDeltaPrime p a s k_bullet ((L_max - m_nk : ℕ) : ℤ) ≤ vA at hvA0
    rw [hi0, Nat.sub_zero] at hvA0
    rw [hL_eq_of_eq hw_eq, hi0, Nat.sub_self]; push_cast; linarith
  · have hconv_L := ghostDelta_add_mul_val_ge_of_nearSteinberg hL_pos hw_eq
      (L' := L_max - i) (by omega)
    have hcast_sub : ((L_max - L : ℕ) : ℝ) = (L_max : ℝ) - (L : ℝ) := Nat.cast_sub hL_le_max
    have hcast_i : ((L_max - i : ℕ) : ℝ) = (L_max : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    rw [hcast_sub]; rw [hcast_i] at hconv_L
    dsimp [v_wk, w_k] at hconv_L ⊢; linarith

/-- Case B point-or-chord dominance: when `(n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet`,
the Hermite–Lagrange summand at `n` either strictly dominates `Y n` vertically (always when `n`
avoids all `S₀ᶜ` near-Steinberg intervals) or dominates the maximal near-Steinberg chord `[n_-,
n_+]` of `\underline{Δ}_k` via double shifting through `w_{k'}`. -/
private lemma summand_caseB_point_or_chord {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1)
    {n k_bullet i : ℕ} (hi : i < ghostExp p a s n k_bullet) {vA : ℝ}
    (hvA : ghostDelta p a s k_bullet
        (((newClassicalRank p a s k_bullet / 2).toNat - i : ℕ) : ℤ) -
      ghostDeltaPrime p a s k_bullet
        (((newClassicalRank p a s k_bullet / 2).toNat - ghostExp p a s n k_bullet : ℕ) : ℤ) ≤ vA)
    {S₀ : Finset ℕ} (hk_not_S₀ : k_bullet ∉ S₀)
    (hS₀_spec : IsPuncturedSpec p a s n k_bullet w_star S₀)
    (hno_zero : Polynomial.eval₂ ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) w_star
      (ghostHatFactor p a s n (insert k_bullet S₀)) ≠ 0)
    (hcaseB : (n : ℝ) ∉ nearSteinbergInterval p a s w_star k_bullet) :
    let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    let Y : ℕ → WithTop ℝ := fun m ↦
      padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s m S₀))
    let P_real : ℝ := vA + (i : ℝ) * (padicNormAddVal p K (w_star - w_k)).untop₀ +
      (padicNormAddVal p K
        (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n (insert k_bullet S₀)))).untop₀
    ((∀ kb : ℕ, kb ∉ S₀ → (n : ℝ) ∉ nearSteinbergInterval p a s w_star kb) →
      Y n ≠ ⊤ ∧ (Y n).untop₀ < P_real) ∧
    ((Y n ≠ ⊤ ∧ (Y n).untop₀ < P_real) ∨
      HasPuncturedChordDominance p a s n S₀ Y P_real) := by
  intro ι_K w_k Y P_real
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  have hm_ne : ghostExp p a s n k_bullet ≠ 0 := by omega
  obtain ⟨hn1, hexp_z, h2abs⟩ := ghostExp_eq_half_new_sub_abs hm_ne
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  set m_nk : ℕ := ghostExp p a s n k_bullet
  set c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  change (ghostExp p a s n k_bullet : ℤ) = newClassicalRank p a s k_bullet / 2 - |(n : ℤ) - c_k|
    at hexp_z
  change 2 * |(n : ℤ) - c_k| + 2 ≤ newClassicalRank p a s k_bullet at h2abs
  have habs_nn : 0 ≤ |(n : ℤ) - c_k| := abs_nonneg _
  set ℓ_abs : ℕ := Int.natAbs ((n : ℤ) - c_k)
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
  have hℓ_sub : L_max - m_nk = ℓ_abs := by
    have : (ℓ_abs : ℤ) = |(n : ℤ) - c_k| := Int.natCast_natAbs _
    dsimp [m_nk]; omega
  set v_wk : ℝ := (padicNormAddVal p K (w_star - w_k)).untop₀
  set wk_zp := weightPoint p (ghostWeight p a s k_bullet : ℤ)
  set wk_qp : ℚ_[p] := (wk_zp : ℚ_[p])
  have hwk_lt1 : ‖wk_qp‖ < 1 :=
    (norm_weightPoint_le hp2_ne _).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hmega_wk := ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hwk_lt1
  have hw_ne_wk : w_star ≠ w_k := by
    intro hw_eq
    have hL_max_pos : 1 ≤ L_max := by omega
    have hL_eq : nearSteinbergRadius p a s w_star k_bullet = L_max := by
      apply le_antisymm
      · by_cases h0 : nearSteinbergRadius p a s w_star k_bullet = 0
        · omega
        · exact (nearSteinbergRadius_spec_s (by omega)).1
      · classical
        rw [nearSteinbergRadius_eq]
        dsimp only
        refine Finset.le_sup (f := id) ?_
        rw [@Finset.mem_filter]
        exact ⟨Finset.mem_Icc.mpr ⟨hL_max_pos, le_rfl⟩, Or.inl hw_eq⟩
    apply hcaseB
    rw [nearSteinbergInterval_eq]
    simp only [hL_eq, show L_max ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo]
    have habs := abs_lt.mp (by omega : |(n : ℤ) - c_k| < (L_max : ℤ))
    exact ⟨by exact_mod_cast (by omega : c_k - (L_max : ℤ) < (n : ℤ)),
      by exact_mod_cast (by omega : (n : ℤ) < c_k + (L_max : ℤ))⟩
  have hYn : Y n ≠ ⊤ ∧
      (Y n).untop₀ = (m_nk : ℝ) * v_wk +
        (padicNormAddVal p K
          (Polynomial.eval₂ ι_K w_star
            (ghostHatFactor p a s n (insert k_bullet S₀)))).untop₀ := by
    have hfac := ghostHatFactor_eq_insert_mul a s hp2 (by omega) hs n hk_not_S₀
    have heval_Y : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n S₀) =
        Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n (insert k_bullet S₀)) *
          (w_star - w_k) ^ m_nk := by
      rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rfl
    have hpow_ne : (w_star - w_k) ^ m_nk ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw_ne_wk)
    dsimp [Y]; rw [heval_Y]
    exact ⟨by rw [padicNormAddVal_apply_of_ne_zero (mul_ne_zero hno_zero hpow_ne)]
              exact WithTop.coe_ne_top,
      by rw [padicNormAddVal_mul_untop₀_aux hno_zero hpow_ne,
             padicNormAddVal_pow_untop₀_aux hpow_ne, add_comm]⟩
  have hv_lt_inc : v_wk < ghostDeltaIncrement p a s k_bullet (ℓ_abs + 1) := by
    have h1 := ((mem_nearSteinbergInterval_nat_iff_increment a s w_star k_bullet hn1).not).mp
      hcaseB
    push Not at h1
    exact (h1 hm_ne).2
  have hstrict_of_lt : ((m_nk - i : ℕ) : ℝ) * v_wk < vA → Y n ≠ ⊤ ∧ (Y n).untop₀ < P_real := by
    intro hlt
    refine ⟨hYn.1, ?_⟩
    rw [hYn.2]; dsimp [P_real]
    have hsub : ((m_nk - i : ℕ) : ℝ) = (m_nk : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
    rw [hsub] at hlt; nlinarith
  by_cases hvtx_k : IsGhostDeltaVertex p a s k_bullet (ℓ_abs : ℤ)
  · have hlt := (caseB_strict_when_val_le hp ha1 ha2 hs hi hv_lt_inc (Or.inl hvtx_k)).trans_le hvA
    exact ⟨fun _ ↦ hstrict_of_lt hlt, Or.inl (hstrict_of_lt hlt)⟩
  · obtain ⟨k', hk'_ne, hn_in_k', hc'_nn, hnm_lt, hnp_gt, hchord_del⟩ :=
      exists_max_nearSteinberg_delta_chord hp ha1 ha2 hs hm_ne hvtx_k
    set L' : ℕ := nearSteinbergRadius p a s wk_qp k'
    set c_k' : ℤ := (k' : ℤ) + 1 - deltaShift p a s
    set n_minus : ℕ := (c_k' - (L' : ℤ)).toNat
    set n_plus : ℕ := (c_k' + (L' : ℤ)).toNat
    set wk'_zp := weightPoint p (ghostWeight p a s k' : ℤ)
    set wk'_qp : ℚ_[p] := (wk'_zp : ℚ_[p])
    set w_k' : K := algebraMap ℚ_[p] K wk'_qp
    set v_kk' : ℝ := (padicNormAddVal p ℚ_[p] (wk_qp - wk'_qp)).untop₀
    rcases le_or_gt v_wk v_kk' with hv_le | hv_gt
    · have hlt := (caseB_strict_when_val_le hp ha1 ha2 hs hi hv_lt_inc
        (Or.inr ⟨k', hk'_ne, hn_in_k', hv_le⟩)).trans_le hvA
      exact ⟨fun _ ↦ hstrict_of_lt hlt, Or.inl (hstrict_of_lt hlt)⟩
    · have hwk_ne_k' : wk_qp ≠ wk'_qp := by
        intro heq
        have hw_eq := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp heq)
        rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
        have hmul : ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) = ((p - 1 : ℕ) : ℤ) * (k' : ℤ) := by
          push_cast at hw_eq ⊢; linarith
        exact hk'_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)).symm
      have hk'_not_S₀ : k' ∉ S₀ := by
        intro hk'_in
        rcases hS₀_spec with rfl | ⟨k₀, _, hsing, hw_eq_k₀, _⟩
        · simp at hk'_in
        · rw [hsing, Finset.mem_singleton] at hk'_in; subst hk'_in
          have hsub_ne1 : wk'_qp - wk_qp ≠ 0 := sub_ne_zero.mpr hwk_ne_k'.symm
          have hsub_ne2 : wk_qp - wk'_qp ≠ 0 := sub_ne_zero.mpr hwk_ne_k'
          have heq_v : v_wk = v_kk' := by
            dsimp [v_wk, v_kk', w_k, wk_qp, wk'_qp]
            rw [hw_eq_k₀, ← map_sub, padicNormAddVal_algebraMap_padic_aux,
              padicNormAddVal_apply_of_ne_zero hsub_ne1,
              padicNormAddVal_apply_of_ne_zero hsub_ne2, norm_sub_rev]
          linarith
      have hwk_K_ne_k' : w_k - w_k' ≠ 0 := by
        dsimp [w_k, w_k']; rw [← map_sub]
        exact (map_ne_zero_iff (algebraMap ℚ_[p] K) (RingHom.injective _)).mpr
          (sub_ne_zero.mpr hwk_ne_k')
      have hv_wk_k'_K : (padicNormAddVal p K (w_k - w_k')).untop₀ = v_kk' := by
        dsimp [w_k, w_k', v_kk']; rw [← map_sub, padicNormAddVal_algebraMap_padic_aux]
      have hnorm_lt_wk : ‖w_star - w_k‖ < ‖w_k - w_k'‖ :=
        norm_lt_of_padicNormAddVal_lt_aux (sub_ne_zero.mpr hw_ne_wk) hwk_K_ne_k'
          (by rwa [hv_wk_k'_K])
      have hnorm_w_k' : ‖w_star - w_k'‖ = ‖w_k - w_k'‖ := by
        rw [show w_star - w_k' = (w_star - w_k) + (w_k - w_k') by ring]
        exact norm_add_eq_right_of_norm_lt_aux hnorm_lt_wk
      have hw_ne_k' : w_star ≠ w_k' :=
        sub_ne_zero.mp (norm_pos_iff.mp (by rw [hnorm_w_k']; exact norm_pos_iff.mpr hwk_K_ne_k'))
      have hv_w_k' : (padicNormAddVal p K (w_star - w_k')).untop₀ = v_kk' := by
        rw [padicNormAddVal_apply_of_ne_zero (sub_ne_zero.mpr hw_ne_k'),
          ← hv_wk_k'_K, padicNormAddVal_apply_of_ne_zero hwk_K_ne_k',
          WithTop.untop₀_coe, WithTop.untop₀_coe, hnorm_w_k']
      have hradius_eq : nearSteinbergRadius p a s w_star k' = L' := by
        classical
        dsimp [L']
        rw [nearSteinbergRadius_eq, nearSteinbergRadius_eq]
        dsimp only
        congr 1; ext r
        simp only [@Finset.mem_filter, and_congr_right_iff]
        intro _
        have hf1 : ¬ (w_star = w_k') := hw_ne_k'
        have hf2 : ¬ (wk_qp = wk'_qp) := hwk_ne_k'
        change (w_star = w_k' ∨
            ghostDeltaIncrement p a s k' r ≤ (padicNormAddVal p K (w_star - w_k')).untop₀) ↔
          (wk_qp = wk'_qp ∨
            ghostDeltaIncrement p a s k' r ≤ (padicNormAddVal p ℚ_[p] (wk_qp - wk'_qp)).untop₀)
        rw [hv_w_k']
        exact ⟨fun h ↦ Or.inr (h.resolve_left hf1), fun h ↦ Or.inr (h.resolve_left hf2)⟩
      have hn_in_w_k' : (n : ℝ) ∈ nearSteinbergInterval p a s w_star k' := by
        have hn_tmp := hn_in_k'
        rw [nearSteinbergInterval_eq] at hn_tmp ⊢
        dsimp only at hn_tmp ⊢
        rwa [hradius_eq]
      refine ⟨fun hnot_ns ↦ False.elim (hnot_ns k' hk'_not_S₀ hn_in_w_k'), Or.inr ?_⟩
      have hL'_pos : 1 ≤ L' := by
        by_contra h0
        have hL'0 : L' = 0 := by omega
        have hn_tmp := hn_in_k'
        rw [nearSteinbergInterval_eq] at hn_tmp
        dsimp only at hn_tmp
        change (n : ℝ) ∈ (if L' = 0 then ∅ else _) at hn_tmp
        rw [hL'0] at hn_tmp
        simp at hn_tmp
      obtain ⟨_, _, hL'_pred, _⟩ := nearSteinbergRadius_spec_s (w_star := wk_qp) hL'_pos
      have hinc_L' : ghostDeltaIncrement p a s k' L' ≤ v_kk' := hL'_pred.resolve_left hwk_ne_k'
      have hnm_z : (n_minus : ℤ) = c_k' - (L' : ℤ) := Int.toNat_of_nonneg hc'_nn
      have hnp_z : (n_plus : ℤ) = c_k' + (L' : ℤ) := Int.toNat_of_nonneg (by omega)
      have hS₀_hull : ∀ k₀ ∈ S₀, unramifiedClassicalRank p a s k₀ ≤ (n_minus : ℤ) ∧
          (n_plus : ℤ) ≤ 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k₀ := by
        intro k₀ hk₀_in
        rcases hS₀_spec with rfl | ⟨k₀', _, hsing, hw_eq_k₀, hexp_k₀⟩
        · simp at hk₀_in
        · subst hsing; rw [Finset.mem_singleton] at hk₀_in; subst hk₀_in
          have hk₀_ne_k' : k₀ ≠ k' := fun heq ↦ hk'_not_S₀ (heq ▸ Finset.mem_singleton_self _)
          have hinc_k₀ : ghostDeltaIncrement p a s k' L' ≤
              (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  wk'_qp)).untop₀ := by
            have hv : (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) - wk'_qp)).untop₀ =
                v_kk' := by
              rw [← padicNormAddVal_algebraMap_padic_aux K, map_sub, ← hw_eq_k₀]
              exact hv_w_k'
            rwa [hv]
          obtain ⟨_, hex_ur, hex_hi⟩ := hmega_wk.1 k' k₀ hk₀_ne_k' hL'_pos hinc_k₀
          have hex_ur' : |unramifiedClassicalRank p a s k₀ - c_k'| ≥ (L' : ℤ) := hex_ur
          have hex_hi' : |(2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k₀) - c_k'| ≥ (L' : ℤ) := hex_hi
          have hn_k₀ : unramifiedClassicalRank p a s k₀ < (n : ℤ) ∧
              (n : ℤ) < 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
                unramifiedClassicalRank p a s k₀ := by
            rw [ghostExp_eq] at hexp_k₀
            simp only [show n ≠ 0 by omega, ↓reduceIte] at hexp_k₀
            by_contra hnot; rw [ite_eq_right hnot] at hexp_k₀; exact hexp_k₀ rfl
          refine ⟨?_, ?_⟩
          · rcases abs_cases (unramifiedClassicalRank p a s k₀ - c_k') with ⟨h, _⟩ | ⟨h, _⟩ <;>
              (rw [h] at hex_ur'; omega)
          · rcases abs_cases ((2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k₀) - c_k') with ⟨h, _⟩ | ⟨h, _⟩ <;>
              (rw [h] at hex_hi'; omega)
      set S₃ : Finset ℕ := insert k' (insert k_bullet S₀)
      have hk'_not_ins : k' ∉ insert k_bullet S₀ := by simp [hk'_ne, hk'_not_S₀]
      have hL'_w : 1 ≤ nearSteinbergRadius p a s w_star k' := by rwa [hradius_eq]
      have hno_root_w : ∀ kb ∉ S₃,
          w_star = algebraMap ℚ_[p] K
            ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
          ∀ n' : ℕ, |(n' : ℤ) - ((k' : ℤ) + 1 - deltaShift p a s)| ≤
            (nearSteinbergRadius p a s w_star k' : ℤ) → ghostExp p a s n' kb = 0 := by
        intro kb hkb_not hw_eq_kb
        have hkb_ne_k' : kb ≠ k' := fun heq ↦ hkb_not (heq ▸ Finset.mem_insert_self _ _)
        have hinc_kb : ghostDeltaIncrement p a s k' L' ≤
            (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) - wk'_qp)).untop₀ := by
          have hv : (padicNormAddVal p ℚ_[p]
              (((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) - wk'_qp)).untop₀ =
              v_kk' := by
            rw [← padicNormAddVal_algebraMap_padic_aux K, map_sub, ← hw_eq_kb]
            exact hv_w_k'
          rwa [hv]
        obtain ⟨uz, vz, huvz⟩ := hmega_wk.2.2.2.2 k' kb hkb_ne_k' hL'_pos hinc_kb
        have h0_n : ghostExp p a s n kb = 0 := by
          by_contra hexp_pos
          have hkb_not1 : kb ∉ insert k_bullet S₀ :=
            fun hm ↦ hkb_not (Finset.mem_insert_of_mem hm)
          have hfac := ghostHatFactor_eq_insert_mul a s hp2 (by omega) hs n hkb_not1
          have hev := congrArg (Polynomial.eval₂ ι_K w_star) hfac
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C] at hev
          have hsub0 : w_star - ι_K (weightPoint p (ghostWeight p a s kb : ℤ)) = 0 := by
            rw [hw_eq_kb]; exact sub_self _
          rw [hsub0, zero_pow hexp_pos, mul_zero] at hev
          exact hno_zero hev
        intro n' hn'
        rw [hradius_eq] at hn'
        change |(n' : ℤ) - c_k'| ≤ (L' : ℤ) at hn'
        have hn'_bds := abs_le.mp hn'
        exact affine_zero_of_interior_zero hnm_lt hnp_gt h0_n
          (fun m hm1 hm2 ↦ huvz m (abs_le.mpr ⟨by omega, by omega⟩)) n' (by omega) (by omega)
      have hno_root_wk : ∀ kb ∉ S₃,
          wk_qp = algebraMap ℚ_[p] ℚ_[p]
            ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) →
          ∀ n' : ℕ, |(n' : ℤ) - ((k' : ℤ) + 1 - deltaShift p a s)| ≤ (L' : ℤ) →
            ghostExp p a s n' kb = 0 := by
        intro kb hkb_not heq_wk
        exfalso
        have hw_eq := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp heq_wk)
        rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
        have hmul : ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) = ((p - 1 : ℕ) : ℤ) * (kb : ℤ) := by
          push_cast at hw_eq ⊢; linarith
        have hkb_eq : kb = k_bullet := Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul).symm
        exact hkb_not (Finset.mem_insert_of_mem (hkb_eq ▸ Finset.mem_insert_self _ _))
      obtain ⟨uw, vw, huvw⟩ := ghostShifting_differs_by_linear hp ha1 ha2 hs hw hL'_w
        (Finset.mem_insert_self k' _) hno_root_w
      obtain ⟨uk, vk, huvk⟩ := ghostShifting_differs_by_linear hp ha1 ha2 hs hwk_lt1 hL'_pos
        (Finset.mem_insert_self k' _) hno_root_wk
      have hshift_ins : ∀ m : ℕ, |(m : ℤ) - c_k'| ≤ (L' : ℤ) →
          Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s m (insert k_bullet S₀)) ≠ 0 ∧
          (padicNormAddVal p K
            (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s m (insert k_bullet S₀)))).untop₀ -
          (padicNormAddVal p ℚ_[p]
            (((ghostHatFactor p a s m (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀ =
            (uw - uk) * (m : ℝ) + (vw - vk) := by
        intro m hm
        have hm_w : |(m : ℤ) - ((k' : ℤ) + 1 - deltaShift p a s)| ≤
            (nearSteinbergRadius p a s w_star k' : ℤ) := by rwa [hradius_eq]
        obtain ⟨hw_S₃_ne, hw_S₃_eq⟩ := huvw m hm_w
        obtain ⟨_, hk_S₃_eq⟩ := huvk m hm
        have hfac_m := ghostHatFactor_eq_insert_mul a s hp2 (by omega) hs m hk'_not_ins
        have hev_w : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s m (insert k_bullet S₀)) =
            Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s m S₃) *
              (w_star - w_k') ^ ghostExp p a s m k' := by
          rw [hfac_m, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
            Polynomial.eval₂_X, Polynomial.eval₂_C]
          rfl
        have hev_wk :
            (((ghostHatFactor p a s m (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p]) =
            (((ghostHatFactor p a s m S₃).eval wk_zp : ℤ_[p]) : ℚ_[p]) *
              (wk_qp - wk'_qp) ^ ghostExp p a s m k' := by
          rw [hfac_m]
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, PadicInt.coe_mul, PadicInt.coe_pow,
            PadicInt.coe_sub]
          rfl
        have hpow_w_ne : (w_star - w_k') ^ ghostExp p a s m k' ≠ 0 :=
          pow_ne_zero _ (sub_ne_zero.mpr hw_ne_k')
        have hpow_wk_ne : (wk_qp - wk'_qp) ^ ghostExp p a s m k' ≠ 0 :=
          pow_ne_zero _ (sub_ne_zero.mpr hwk_ne_k')
        have hk_S₃_ne' : (((ghostHatFactor p a s m S₃).eval wk_zp : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
          eval_ghostHatFactor_ne_zero hp2 m
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hk_id : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]))
            wk_qp (ghostHatFactor p a s m S₃) =
            (((ghostHatFactor p a s m S₃).eval wk_zp : ℤ_[p]) : ℚ_[p]) := by
          simpa [wk_qp, Polynomial.eval₂_id] using
            (Polynomial.hom_eval₂ (ghostHatFactor p a s m S₃) (RingHom.id ℤ_[p])
              (algebraMap ℤ_[p] ℚ_[p]) wk_zp).symm
        rw [hk_id] at hk_S₃_eq
        refine ⟨by rw [hev_w]; exact mul_ne_zero hw_S₃_ne hpow_w_ne, ?_⟩
        rw [hev_w, hev_wk, padicNormAddVal_mul_untop₀_aux hw_S₃_ne hpow_w_ne,
          padicNormAddVal_pow_untop₀_aux hpow_w_ne,
          padicNormAddVal_mul_untop₀_aux hk_S₃_ne' hpow_wk_ne,
          padicNormAddVal_pow_untop₀_aux hpow_wk_ne, hv_w_k']
        linarith
      have hY_B3 : ∀ n_e : ℕ, (n_e = n_minus ∨ n_e = n_plus) →
          Y n_e ≠ ⊤ ∧
            (Y n_e).untop₀ = (ghostExp p a s n_e k_bullet : ℝ) * v_wk +
              (padicNormAddVal p K
                (Polynomial.eval₂ ι_K w_star
                  (ghostHatFactor p a s n_e (insert k_bullet S₀)))).untop₀ := by
        intro n_e hne_or
        have hm : |(n_e : ℤ) - c_k'| ≤ (L' : ℤ) := by
          rcases hne_or with rfl | rfl <;> (exact abs_le.mpr ⟨by omega, by omega⟩)
        obtain ⟨hev_ne, _⟩ := hshift_ins n_e hm
        have hfac := ghostHatFactor_eq_insert_mul a s hp2 (by omega) hs n_e hk_not_S₀
        have heval_Y : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n_e S₀) =
            Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n_e (insert k_bullet S₀)) *
              (w_star - w_k) ^ ghostExp p a s n_e k_bullet := by
          rw [hfac, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
            Polynomial.eval₂_X, Polynomial.eval₂_C]
          rfl
        have hpow_ne : (w_star - w_k) ^ ghostExp p a s n_e k_bullet ≠ 0 :=
          pow_ne_zero _ (sub_ne_zero.mpr hw_ne_wk)
        dsimp [Y]; rw [heval_Y]
        exact ⟨by rw [padicNormAddVal_apply_of_ne_zero (mul_ne_zero hev_ne hpow_ne)]
                  exact WithTop.coe_ne_top,
          by rw [padicNormAddVal_mul_untop₀_aux hev_ne hpow_ne,
                 padicNormAddVal_pow_untop₀_aux hpow_ne, add_comm]⟩
      refine ⟨n_minus, n_plus, hnm_lt, hnp_gt, (hY_B3 n_minus (Or.inl rfl)).1,
        (hY_B3 n_plus (Or.inr rfl)).1, hS₀_hull, ?_⟩
      rw [(hY_B3 n_minus (Or.inl rfl)).2, (hY_B3 n_plus (Or.inr rfl)).2]
      set R'_m : ℝ := (ghostExp p a s n_minus k_bullet : ℝ) * v_wk +
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n_minus (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) :
            ℚ_[p])).untop₀
      set R'_p : ℝ := (ghostExp p a s n_plus k_bullet : ℝ) * v_wk +
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n_plus (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) :
            ℚ_[p])).untop₀
      set P'_val : ℝ := vA + (i : ℝ) * v_wk +
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s n (insert k_bullet S₀)).eval wk_zp : ℤ_[p]) : ℚ_[p])).untop₀
      have habs_n' : |(n : ℤ) - c_k'| ≤ (L' : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have habs_m' : |(n_minus : ℤ) - c_k'| ≤ (L' : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have habs_p' : |(n_plus : ℤ) - c_k'| ≤ (L' : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      refine chord_le_of_affine_diff hnm_lt hnp_gt (P'_val := P'_val) (R'_m := R'_m)
        (R'_p := R'_p) (u := uw - uk) (v := vw - vk)
        (by have := (hshift_ins n habs_n').2; dsimp [P_real, P'_val]; linarith)
        (by have := (hshift_ins n_minus habs_m').2; dsimp [R'_m]; linarith)
        (by have := (hshift_ins n_plus habs_p').2; dsimp [R'_p]; linarith) ?_
      obtain ⟨ukb, vkb, huvkb⟩ := hmega_wk.2.2.2.2 k' k_bullet hk'_ne.symm hL'_pos hinc_L'
      have hS₀_pair : S₀ = ∅ ∨ ∃ k₀ : ℕ, k₀ ≠ k_bullet ∧ S₀ = {k₀} := by
        rcases hS₀_spec with rfl | ⟨k₀, hk₀_ne, hsing, _, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨k₀, hk₀_ne, hsing⟩
      have hexp_B3_aff : ∃ u₂ v₂ : ℝ, ∀ m : ℕ, |(m : ℤ) - c_k'| ≤ (L' : ℤ) →
          (ghostExp p a s m k_bullet : ℝ) * v_wk +
            (((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m : ℝ) - (c_k : ℝ)) -
              ∑ k₀ ∈ S₀, (ghostExp p a s m k₀ : ℝ) *
                (padicNormAddVal p ℚ_[p]
                  (wk_qp - ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) :
                    ℚ_[p]))).untop₀) =
            u₂ * (m : ℝ) + v₂ := by
        rcases hS₀_spec with rfl | ⟨k₀, _, rfl, hw_eq_k₀, _⟩
        · refine ⟨(ukb : ℝ) * v_wk + ((ghostWeight p a s k_bullet : ℝ) - 2) / 2,
            (vkb : ℝ) * v_wk - ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (c_k : ℝ),
            fun m hm ↦ ?_⟩
          simp only [Finset.sum_empty, sub_zero]
          have hm_kb : (ghostExp p a s m k_bullet : ℝ) = (ukb : ℝ) * (m : ℝ) + (vkb : ℝ) := by
            exact_mod_cast huvkb m hm
          rw [hm_kb]; ring
        · have hk₀_ne_k' : k₀ ≠ k' := fun heq ↦ hk'_not_S₀ (heq ▸ Finset.mem_singleton_self _)
          have hinc_k₀ : ghostDeltaIncrement p a s k' L' ≤
              (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) -
                  wk'_qp)).untop₀ := by
            have hv : (padicNormAddVal p ℚ_[p]
                (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) - wk'_qp)).untop₀ =
                v_kk' := by
              rw [← padicNormAddVal_algebraMap_padic_aux K, map_sub, ← hw_eq_k₀]
              exact hv_w_k'
            rwa [hv]
          obtain ⟨uk₀, vk₀, huvk₀⟩ := hmega_wk.2.2.2.2 k' k₀ hk₀_ne_k' hL'_pos hinc_k₀
          set v_kk₀ := (padicNormAddVal p ℚ_[p]
            (wk_qp - ((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
          refine ⟨(ukb : ℝ) * v_wk + ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 -
              (uk₀ : ℝ) * v_kk₀,
            (vkb : ℝ) * v_wk - ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (c_k : ℝ) -
              (vk₀ : ℝ) * v_kk₀, fun m hm ↦ ?_⟩
          rw [Finset.sum_singleton]
          have hm_kb : (ghostExp p a s m k_bullet : ℝ) = (ukb : ℝ) * (m : ℝ) + (vkb : ℝ) := by
            exact_mod_cast huvkb m hm
          have hm_k₀ : (ghostExp p a s m k₀ : ℝ) = (uk₀ : ℝ) * (m : ℝ) + (vk₀ : ℝ) := by
            exact_mod_cast huvk₀ m hm
          rw [hm_kb, hm_k₀]; ring
      obtain ⟨u₂, v₂, huv₂⟩ := hexp_B3_aff
      set R''_m : ℝ := ghostDeltaPrime p a s k_bullet ((n_minus : ℤ) - c_k)
      set R''_p : ℝ := ghostDeltaPrime p a s k_bullet ((n_plus : ℤ) - c_k)
      set P''_val : ℝ := vA + ((i : ℝ) - (m_nk : ℝ)) * v_wk +
        ghostDeltaPrime p a s k_bullet ((n : ℤ) - c_k)
      refine chord_le_of_affine_diff hnm_lt hnp_gt (P'_val := P''_val) (R'_m := R''_m)
        (R'_p := R''_p) (u := u₂) (v := v₂)
        (by have h1 := wk_eval_sub_ghostDeltaPrime a s hp2 (by omega) hs k_bullet n hS₀_pair
            have h2 := huv₂ n habs_n'; dsimp [P'_val, P''_val, m_nk, c_k, wk_qp] at h1 h2 ⊢
            linarith)
        (by have h1 := wk_eval_sub_ghostDeltaPrime a s hp2 (by omega) hs k_bullet n_minus hS₀_pair
            have h2 := huv₂ n_minus habs_m'; dsimp [R'_m, R''_m, c_k, wk_qp] at h1 h2 ⊢; linarith)
        (by have h1 := wk_eval_sub_ghostDeltaPrime a s hp2 (by omega) hs k_bullet n_plus hS₀_pair
            have h2 := huv₂ n_plus habs_p'; dsimp [R'_p, R''_p, c_k, wk_qp] at h1 h2 ⊢; linarith)
        ?_
      rw [hchord_del]; dsimp [P''_val]
      have hℓ_z : (ℓ_abs : ℤ) = |(n : ℤ) - c_k| := Int.natCast_natAbs _
      have hdel_n : ghostDelta p a s k_bullet ((n : ℤ) - c_k) =
          ghostDelta p a s k_bullet ((L_max - m_nk : ℕ) : ℤ) := by
        rw [hℓ_sub]
        rcases le_or_gt 0 ((n : ℤ) - c_k) with hnn | hneg
        · congr 1; rw [hℓ_z, abs_of_nonneg hnn]
        · have hz : (n : ℤ) - c_k = -(ℓ_abs : ℤ) := by
            rw [hℓ_z, abs_of_neg hneg]; ring
          rw [hz, ghostDelta_neg_eq hp ha1 ha2 hs k_bullet
            (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)]
      have hdp_n : ghostDeltaPrime p a s k_bullet ((n : ℤ) - c_k) =
          ghostDeltaPrime p a s k_bullet ((L_max - m_nk : ℕ) : ℤ) := by
        rw [hℓ_sub]
        rcases le_or_gt 0 ((n : ℤ) - c_k) with hnn | hneg
        · congr 1; rw [hℓ_z, abs_of_nonneg hnn]
        · have hz : (n : ℤ) - c_k = -(ℓ_abs : ℤ) := by
            rw [hℓ_z, abs_of_neg hneg]; ring
          rw [hz, ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet
            (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)]
      rw [hdel_n, hdp_n]
      have hv_lt_del : ((m_nk - i : ℕ) : ℝ) * v_wk <
          ghostDelta p a s k_bullet ((L_max - i : ℕ) : ℤ) -
            ghostDelta p a s k_bullet ((L_max - m_nk : ℕ) : ℤ) := by
        rw [hℓ_sub]
        have hsum_eq : ℓ_abs + (m_nk - i) = L_max - i := by omega
        rw [← hsum_eq]
        suffices ∀ d : ℕ, 1 ≤ d → ℓ_abs + d ≤ L_max - i →
            (d : ℝ) * v_wk <
              ghostDelta p a s k_bullet ((ℓ_abs + d : ℕ) : ℤ) -
                ghostDelta p a s k_bullet (ℓ_abs : ℤ) by
          exact this (m_nk - i) (by omega) hsum_eq.le
        intro d hd1
        induction d with
        | zero => omega
        | succ d ih =>
          intro hd_le
          have hst : v_wk < ghostDelta p a s k_bullet ((ℓ_abs + d + 1 : ℕ) : ℤ) -
              ghostDelta p a s k_bullet ((ℓ_abs + d : ℕ) : ℤ) := by
            have hm := hv_lt_inc.trans_le (ghostDeltaIncrement_mono a s k_bullet (by omega)
              (by omega : ℓ_abs + 1 ≤ ℓ_abs + d + 1) (by omega))
            rw [ghostDeltaIncrement_eq] at hm
            rwa [show ((ℓ_abs + d + 1 : ℕ) : ℤ) - 1 = ((ℓ_abs + d : ℕ) : ℤ) by omega] at hm
          rcases eq_or_ne d 0 with rfl | hd_ne
          · simpa using hst
          · have ih' := ih (by omega) (by omega)
            have harg : ((ℓ_abs + (d + 1) : ℕ) : ℤ) = ((ℓ_abs + d + 1 : ℕ) : ℤ) := by omega
            have hcd : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
            rw [harg, hcd]; linarith
      have hsub_r : ((m_nk - i : ℕ) : ℝ) = (m_nk : ℝ) - (i : ℝ) := Nat.cast_sub hi.le
      rw [hsub_r] at hv_lt_del; linarith

private lemma isAdmissible_ghostSeq_s {p : ℕ} [Fact p.Prime] (a s : ℕ) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1) :
    TauCeti.IsAdmissible
      (fun j ↦ padicNormAddVal p K
        ((evalGhostSeries p a s ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p]))
          w_star).coeff j)) := by
  refine TauCeti.isAdmissible_iff.mpr ⟨0, 0, fun j ↦ ?_⟩
  rw [coeff_evalGhostSeries]
  set ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  set cj := Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s j)
  by_cases hcj : cj = 0
  · simp [hcj]
  · rw [padicNormAddVal_apply_of_ne_zero hcj, zero_mul, add_zero, WithTop.coe_le_coe]
    have hnorm_cj : ‖cj‖ ≤ 1 := by
      dsimp [cj]
      rw [ghostCoeffPoly_eq]
      let φ := Polynomial.eval₂RingHom ι_K w_star
      change ‖φ _‖ ≤ 1
      rw [map_prod, norm_prod]
      have h1 : ∀ S : Finset ℕ,
          (∏ kb ∈ S, ‖φ ((Polynomial.X -
              Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                ghostExp p a s j kb)‖) ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert kb S hkb ih =>
          rw [Finset.prod_insert hkb]
          have hfk : ‖φ ((Polynomial.X -
              Polynomial.C (weightPoint p (ghostWeight p a s kb : ℤ))) ^
                ghostExp p a s j kb)‖ ≤ 1 := by
            dsimp [φ]
            simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
              Polynomial.eval₂_C, norm_pow]
            refine pow_le_one₀ (norm_nonneg _) ?_
            rw [sub_eq_add_neg]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw.le ?_)
            rw [norm_neg]; dsimp [ι_K]
            rw [norm_algebraMap', PadicInt.norm_coe]
            exact PadicInt.norm_le_one _
          exact (mul_le_mul hfk ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            zero_le_one).trans (by norm_num)
      exact h1 _
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg cj) hnorm_cj))
      (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).le

/-- **Hermite–Lagrange summand bound above `NP(G(w_⋆, -))`**
(`P:each summand of Lagrange lie above NP (1)`): for `7 ≤ p`, `1 ≤ a ≤ p - 4`, `s < p - 1`,
`‖w_star‖ < 1`, `i < m_n(k)`, and `A : K` with `v_p(A) ≥ Δ_{k, d_k^new / 2 - i} -
Δ'_{k, d_k^new / 2 - m_n(k)}`, the valuation of `A * (w_⋆ - w_k)^i * g_{n, \hat k}(w_⋆)` lies on
or above `NP(G(w_⋆, -))(n)`, and strictly above `v_p(g_n(w_⋆))` whenever `(n, v_p(g_n(w_⋆)))` is a
vertex of `NP(G(w_⋆, -))`. -/
theorem ghostLagrangeSummand_above_newtonPolygon {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {w_star : K} (hw : ‖w_star‖ < 1)
    {n k_bullet i : ℕ} (hi : i < ghostExp p a s n k_bullet) {A : K}
    (hA : ((ghostDelta p a s k_bullet
          (((newClassicalRank p a s k_bullet / 2).toNat - i : ℕ) : ℤ) -
        ghostDeltaPrime p a s k_bullet
          (((newClassicalRank p a s k_bullet / 2).toNat -
            ghostExp p a s n k_bullet : ℕ) : ℤ) : ℝ) : WithTop ℝ) ≤ padicNormAddVal p K A) :
    let ι_K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
    let w_k : K :=
      algebraMap ℚ_[p] K ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p])
    let summand : K :=
      A * (w_star - w_k) ^ i * Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n {k_bullet})
    ghostNewtonPolygon p a s w_star n ≤ padicNormAddVal p K summand ∧
      (IsGhostPolygonVertex p a s w_star n →
        padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostCoeffPoly p a s n)) <
          padicNormAddVal p K summand) := by
  intro ι_K w_k summand
  have hadm := isAdmissible_ghostSeq_s (p := p) a s hw
  by_cases hsum0 : summand = 0
  · refine ⟨by rw [hsum0, AddValuation.map_zero]; exact le_top, fun hvtx ↦ ?_⟩
    rw [hsum0, AddValuation.map_zero, ← ghostNewtonPolygon_eq_at_vertex hvtx,
      WithTop.lt_top_iff_ne_top]
    obtain ⟨hn1, hprev, hnext, _⟩ := (isGhostPolygonVertex_iff p a s w_star n).mp hvtx
    have hconv : TauCeti.IsConvexSeq (ghostNewtonPolygon p a s w_star) := by
      rw [ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
      exact TauCeti.isConvexSeq_lowerConvexEnvelope _
    exact hconv.ne_top_of_le_of_le hprev hnext (by omega) (by omega)
  · have hA_ne : A ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hsum0)
    have hpow_ne : (w_star - w_k) ^ i ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hsum0)
    have hhat_ne : Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n {k_bullet}) ≠ 0 :=
      right_ne_zero_of_mul hsum0
    have hi_wk : i = 0 ∨ w_star ≠ w_k := by
      rcases eq_or_ne i 0 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr fun heq ↦ hpow_ne (by rw [heq, sub_self, zero_pow hne])
    have hvA : ghostDelta p a s k_bullet
          (((newClassicalRank p a s k_bullet / 2).toNat - i : ℕ) : ℤ) -
        ghostDeltaPrime p a s k_bullet
          (((newClassicalRank p a s k_bullet / 2).toNat -
            ghostExp p a s n k_bullet : ℕ) : ℤ) ≤ (padicNormAddVal p K A).untop₀ := by
      rw [padicNormAddVal_apply_of_ne_zero hA_ne] at hA ⊢
      rwa [WithTop.untop₀_coe, ← WithTop.coe_le_coe]
    have hhat_emp : ∀ m : ℕ, ghostHatFactor p a s m ∅ = ghostCoeffPoly p a s m := by
      intro m; rw [ghostHatFactor_eq, Finset.sdiff_empty, ghostCoeffPoly_eq]
    have hsum_val : padicNormAddVal p K summand =
        (((padicNormAddVal p K A).untop₀ +
          (i : ℝ) * (padicNormAddVal p K (w_star - w_k)).untop₀ +
          (padicNormAddVal p K
            (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n {k_bullet}))).untop₀ : ℝ) :
            WithTop ℝ) := by
      have h12_ne : A * (w_star - w_k) ^ i ≠ 0 := mul_ne_zero hA_ne hpow_ne
      have hsum_ne : padicNormAddVal p K summand ≠ ⊤ := by
        rw [padicNormAddVal_apply_of_ne_zero hsum0]; exact WithTop.coe_ne_top
      rw [← WithTop.coe_untop₀_of_ne_top hsum_ne]
      congr 1; dsimp [summand]
      rw [padicNormAddVal_mul_untop₀_aux h12_ne hhat_ne,
        padicNormAddVal_mul_untop₀_aux hA_ne hpow_ne, padicNormAddVal_pow_untop₀_aux hpow_ne]
    by_cases hcaseA : (n : ℝ) ∈ nearSteinbergInterval p a s w_star k_bullet
    · obtain ⟨nm, np, hlt1, hlt2, hYm, hYp, _, hchord⟩ :=
        summand_caseA_chord hp ha1 ha2 hs hw hi hvA (Finset.notMem_empty k_bullet)
          (Or.inl rfl) (by simpa using hhat_ne) hi_wk hcaseA
      refine ⟨?_, fun hvtx ↦ False.elim
        (((ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw).2.1 n
          ((isGhostPolygonVertex_iff p a s w_star n).mp hvtx).1).mp hvtx ⟨k_bullet, hcaseA⟩)⟩
      rw [hsum_val, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
      refine (lowerConvexEnvelope_le_chord hadm hlt1 hlt2
        (by simpa [coeff_evalGhostSeries, hhat_emp] using hYm)
        (by simpa [coeff_evalGhostSeries, hhat_emp] using hYp)).trans ?_
      rw [WithTop.coe_le_coe]; simpa [coeff_evalGhostSeries, hhat_emp] using hchord
    · obtain ⟨hvtx_strict, hbranch⟩ :=
        summand_caseB_point_or_chord hp ha1 ha2 hs hw hi hvA (Finset.notMem_empty k_bullet)
          (Or.inl rfl) (by simpa using hhat_ne) hcaseA
      refine ⟨?_, fun hvtx ↦ ?_⟩
      · rw [hsum_val, ghostNewtonPolygon_eq, PowerSeries.newtonPolygon_def]
        rcases hbranch with ⟨hYn_ne, hYn_lt⟩ | ⟨nm, np, hlt1, hlt2, hYm, hYp, _, hchord⟩
        · dsimp only at hYn_ne hYn_lt
          refine (TauCeti.lowerConvexEnvelope_le hadm n).trans ?_
          rw [coeff_evalGhostSeries, ← hhat_emp n]
          change padicNormAddVal p K (Polynomial.eval₂ ι_K w_star (ghostHatFactor p a s n ∅)) ≤ _
          rw [← WithTop.coe_untop₀_of_ne_top hYn_ne, WithTop.coe_le_coe]
          exact hYn_lt.le
        · refine (lowerConvexEnvelope_le_chord hadm hlt1 hlt2
            (by simpa [coeff_evalGhostSeries, hhat_emp] using hYm)
            (by simpa [coeff_evalGhostSeries, hhat_emp] using hYp)).trans ?_
          rw [WithTop.coe_le_coe]; simpa [coeff_evalGhostSeries, hhat_emp] using hchord
      · obtain ⟨hYn_ne, hYn_lt⟩ := hvtx_strict fun kb _ hmem ↦
          ((ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hw).2.1 n
            ((isGhostPolygonVertex_iff p a s w_star n).mp hvtx).1).mp hvtx ⟨kb, hmem⟩
        dsimp only at hYn_ne hYn_lt
        rw [hsum_val, ← hhat_emp n, ← WithTop.coe_untop₀_of_ne_top hYn_ne, WithTop.coe_lt_coe]
        simpa using hYn_lt

/-- **Hermite–Lagrange summand bound above `\underline{Δ}_{k_0}`**
(`P:each summand of Lagrange lie above NP (2)` and `(4.1.6)`): for `7 ≤ p`, `1 ≤ a ≤ p - 4`,
`s < p - 1`, `i < m_n(k)`, `k₀ ≠ k_bullet` with `m_n(k₀) ≠ 0`, and `vA ≥ Δ_{k, d_k^new / 2 - i} -
Δ'_{k, d_k^new / 2 - m_n(k)}`, setting `ℓ₀ = (n : ℤ) - ((k₀ : ℤ) + 1 - deltaShift p a s)`, we have
`Δ_{k₀, ℓ₀} ≤ vA + (i - m_n(k)) * v_p(w_{k₀} - w_k) + Δ'_{k₀, ℓ₀}`, with strict inequality `<`
whenever `IsGhostDeltaVertex p a s k₀ ℓ₀`. -/
theorem ghostLagrangeSummand_above_deltaHull {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {n k_bullet k₀ i : ℕ}
    (hi : i < ghostExp p a s n k_bullet) (hk₀_ne : k₀ ≠ k_bullet)
    (hexp_k₀ : ghostExp p a s n k₀ ≠ 0) {vA : ℝ}
    (hvA : ghostDelta p a s k_bullet
        (((newClassicalRank p a s k_bullet / 2).toNat - i : ℕ) : ℤ) -
      ghostDeltaPrime p a s k_bullet
        (((newClassicalRank p a s k_bullet / 2).toNat - ghostExp p a s n k_bullet : ℕ) : ℤ) ≤ vA) :
    let ℓ₀ : ℤ := (n : ℤ) - ((k₀ : ℤ) + 1 - deltaShift p a s)
    let v_k₀k : ℝ := (padicNormAddVal p ℚ_[p]
      (((weightPoint p (ghostWeight p a s k₀ : ℤ) : ℤ_[p]) : ℚ_[p]) -
        ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀
    let rhs : ℝ := vA + ((i : ℝ) - (ghostExp p a s n k_bullet : ℝ)) * v_k₀k +
      ghostDeltaPrime p a s k₀ ℓ₀
    ghostDelta p a s k₀ ℓ₀ ≤ rhs ∧
      (IsGhostDeltaVertex p a s k₀ ℓ₀ → ghostDelta p a s k₀ ℓ₀ < rhs) := by
  intro ℓ₀ v_k₀k rhs
  have hp2 : 2 < p := by omega
  have hp2_ne : p ≠ 2 := by omega
  set wk₀_zp := weightPoint p (ghostWeight p a s k₀ : ℤ)
  set wk₀_qp : ℚ_[p] := (wk₀_zp : ℚ_[p])
  set c_k₀ : ℤ := (k₀ : ℤ) + 1 - deltaShift p a s
  set L_max₀ : ℕ := (newClassicalRank p a s k₀ / 2).toNat
  obtain ⟨hn1, _, h2abs₀⟩ := ghostExp_eq_half_new_sub_abs hexp_k₀
  change 2 * |ℓ₀| + 2 ≤ newClassicalRank p a s k₀ at h2abs₀
  have habs₀_nn : 0 ≤ |ℓ₀| := abs_nonneg _
  have hnew₀ : newClassicalRank p a s k₀ = 2 * (L_max₀ : ℤ) := by
    have := newClassicalRank_eq p a s k₀; dsimp [L_max₀]; omega
  have hwk₀_lt1 : ‖wk₀_qp‖ < 1 :=
    (norm_weightPoint_le hp2_ne _).trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have hno_zero : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
      (ghostHatFactor p a s n (insert k_bullet {k₀})) ≠ 0 := by
    have hid : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
        (ghostHatFactor p a s n (insert k_bullet {k₀})) =
        (((ghostHatFactor p a s n (insert k_bullet {k₀})).eval wk₀_zp : ℤ_[p]) : ℚ_[p]) := by
      simpa [wk₀_qp, Polynomial.eval₂_id] using
        (Polynomial.hom_eval₂ (ghostHatFactor p a s n (insert k_bullet {k₀})) (RingHom.id ℤ_[p])
          (algebraMap ℤ_[p] ℚ_[p]) wk₀_zp).symm
    rw [hid]
    exact eval_ghostHatFactor_ne_zero hp2 n (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hwk₀_ne_wk : wk₀_qp ≠ algebraMap ℚ_[p] ℚ_[p]
      ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) := by
    intro heq
    have hw_eq := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp heq)
    rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
    have hmul : ((p - 1 : ℕ) : ℤ) * (k₀ : ℤ) = ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) := by
      push_cast at hw_eq ⊢; linarith
    exact hk₀_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul))
  have hk_not_k₀ : k_bullet ∉ ({k₀} : Finset ℕ) := by simp [hk₀_ne.symm]
  have hY_eq : ∀ m : ℕ,
      (padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
          (ghostHatFactor p a s m {k₀}))).untop₀ =
      ghostDeltaPrime p a s k₀ ((m : ℤ) - c_k₀) +
        ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (((m : ℤ) - c_k₀ : ℤ) : ℝ) := by
    intro m
    have hid : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
        (ghostHatFactor p a s m {k₀}) =
        (((ghostHatFactor p a s m {k₀}).eval wk₀_zp : ℤ_[p]) : ℚ_[p]) := by
      simpa [wk₀_qp, Polynomial.eval₂_id] using
        (Polynomial.hom_eval₂ (ghostHatFactor p a s m {k₀}) (RingHom.id ℤ_[p])
          (algebraMap ℤ_[p] ℚ_[p]) wk₀_zp).symm
    have hidx : ((k₀ : ℤ) + 1 - deltaShift p a s + ((m : ℤ) - c_k₀)).toNat = m := by
      dsimp [c_k₀]; omega
    have hdp : ghostDeltaPrime p a s k₀ ((m : ℤ) - c_k₀) =
        (padicNormAddVal p ℚ_[p]
          (((ghostHatFactor p a s m {k₀}).eval wk₀_zp : ℤ_[p]) : ℚ_[p])).untop₀ -
        ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (((m : ℤ) - c_k₀ : ℤ) : ℝ) := by
      rw [ghostDeltaPrime_eq, hidx, ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
    rw [hid, hdp]; ring
  have hP_eq : vA +
      (i : ℝ) *
        (padicNormAddVal p ℚ_[p]
          (wk₀_qp - algebraMap ℚ_[p] ℚ_[p]
            ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ +
      (padicNormAddVal p ℚ_[p]
        (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
          (ghostHatFactor p a s n (insert k_bullet {k₀})))).untop₀ =
      rhs + ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (ℓ₀ : ℝ) := by
    have hid : Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
        (ghostHatFactor p a s n (insert k_bullet {k₀})) =
        (((ghostHatFactor p a s n {k₀, k_bullet}).eval wk₀_zp : ℤ_[p]) : ℚ_[p]) := by
      rw [Finset.pair_comm k_bullet k₀]
      simpa [wk₀_qp, Polynomial.eval₂_id] using
        (Polynomial.hom_eval₂ (ghostHatFactor p a s n {k₀, k_bullet}) (RingHom.id ℤ_[p])
          (algebraMap ℤ_[p] ℚ_[p]) wk₀_zp).symm
    rw [hid, padicNormAddVal_ghostHatFactor_pair_eval hp2 (by omega) hs n hk₀_ne.symm]
    dsimp [rhs, v_k₀k, ℓ₀, wk₀_qp]; ring
  have hchord_to_rhs : ∀ {nm np : ℕ}, nm < n → n < np →
      unramifiedClassicalRank p a s k₀ ≤ (nm : ℤ) →
      (np : ℤ) ≤ 2 * (k₀ : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k₀ →
      (((n - nm : ℕ) : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
              (ghostHatFactor p a s np {k₀}))).untop₀ +
        ((np - n : ℕ) : ℝ) *
          (padicNormAddVal p ℚ_[p]
            (Polynomial.eval₂ ((algebraMap ℚ_[p] ℚ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])) wk₀_qp
              (ghostHatFactor p a s nm {k₀}))).untop₀) /
        ((np - nm : ℕ) : ℝ) ≤
        rhs + ((ghostWeight p a s k₀ : ℝ) - 2) / 2 * (ℓ₀ : ℝ) →
      ghostDelta p a s k₀ ℓ₀ ≤ rhs := by
    intro nm np hlt1 hlt2 hur_nm hnp_hi hchord
    have hur_eq : unramifiedClassicalRank p a s k₀ = c_k₀ - (L_max₀ : ℤ) := by
      have := newClassicalRank_eq p a s k₀; dsimp [c_k₀]; omega
    set u₀ : ℝ := ((ghostWeight p a s k₀ : ℝ) - 2) / 2
    have hchord' : (((n - nm : ℕ) : ℝ) * ghostDeltaPrime p a s k₀ ((np : ℤ) - c_k₀) +
          ((np - n : ℕ) : ℝ) * ghostDeltaPrime p a s k₀ ((nm : ℤ) - c_k₀)) /
        ((np - nm : ℕ) : ℝ) ≤ rhs := by
      refine chord_le_of_affine_diff hlt1 hlt2 (u := -u₀) (v := u₀ * (c_k₀ : ℝ))
        (P'_val := rhs + u₀ * (ℓ₀ : ℝ))
        (R'_m := ghostDeltaPrime p a s k₀ ((nm : ℤ) - c_k₀) + u₀ * (((nm : ℤ) - c_k₀ : ℤ) : ℝ))
        (R'_p := ghostDeltaPrime p a s k₀ ((np : ℤ) - c_k₀) + u₀ * (((np : ℤ) - c_k₀ : ℤ) : ℝ))
        (by dsimp [ℓ₀, c_k₀, u₀]; push_cast; ring)
        (by dsimp [u₀]; push_cast; ring)
        (by dsimp [u₀]; push_cast; ring) ?_
      rwa [hY_eq nm, hY_eq np] at hchord
    set mm : ℕ := ((L_max₀ : ℤ) + ((nm : ℤ) - c_k₀)).toNat
    set mn : ℕ := ((L_max₀ : ℤ) + ℓ₀).toNat
    set mp : ℕ := ((L_max₀ : ℤ) + ((np : ℤ) - c_k₀)).toNat
    have hmm_lt : mm < mn := by dsimp [mm, mn, ℓ₀, c_k₀] at hur_eq ⊢; omega
    have hmn_lt : mn < mp := by dsimp [mn, mp, ℓ₀, c_k₀] at hur_eq ⊢; omega
    have hmp_le : mp ≤ 2 * L_max₀ := by dsimp [mp, c_k₀] at hur_eq hnp_hi ⊢; omega
    have hseq_m : ghostDeltaPrimeSeq p a s k₀ mm =
        ((ghostDeltaPrime p a s k₀ ((nm : ℤ) - c_k₀) : ℝ) : WithTop ℝ) := by
      rw [ghostDeltaPrimeSeq_apply]; dsimp only
      rw [ite_eq_left (by omega : mm ≤ 2 * L_max₀)]
      congr 2; dsimp [mm]; omega
    have hseq_p : ghostDeltaPrimeSeq p a s k₀ mp =
        ((ghostDeltaPrime p a s k₀ ((np : ℤ) - c_k₀) : ℝ) : WithTop ℝ) := by
      rw [ghostDeltaPrimeSeq_apply]; dsimp only
      rw [ite_eq_left hmp_le]
      congr 2; dsimp [mp]; omega
    have hle_env := lowerConvexEnvelope_le_chord (isAdmissible_ghostDeltaPrimeSeq p a s k₀)
      hmm_lt hmn_lt (by rw [hseq_m]; exact WithTop.coe_ne_top)
      (by rw [hseq_p]; exact WithTop.coe_ne_top)
    have hmn_ne := ghostDeltaSeq_ne_top (p := p) (a := a) (s := s) (k_bullet := k₀)
      (m := mn) (by omega)
    rw [← ghostDeltaSeq_eq, ← WithTop.coe_untop₀_of_ne_top hmn_ne, hseq_m, hseq_p,
      WithTop.untop₀_coe, WithTop.untop₀_coe, WithTop.coe_le_coe] at hle_env
    have hd1 : mn - mm = n - nm := by dsimp [mn, mm, ℓ₀, c_k₀] at hur_eq ⊢; omega
    have hd2 : mp - mn = np - n := by dsimp [mp, mn, ℓ₀, c_k₀] at hur_eq ⊢; omega
    have hd3 : mp - mm = np - nm := by dsimp [mp, mm, c_k₀] at hur_eq ⊢; omega
    rw [hd1, hd2, hd3] at hle_env
    rw [ghostDelta_eq]; exact hle_env.trans hchord'
  -- Vertex of `\underline{Δ}_{k₀}` implies `n` lies outside all `kb ≠ k₀` near-Steinberg intervals.
  have hvtx₀_not_ns : IsGhostDeltaVertex p a s k₀ ℓ₀ →
      ∀ kb : ℕ, kb ∉ ({k₀} : Finset ℕ) → (n : ℝ) ∉ nearSteinbergInterval p a s wk₀_qp kb := by
    intro hvtx₀ kb hkb_not hmem
    have hmega₀ := ltxz_ghost_near_steinberg_vertices p hp ha1 ha2 hs hwk₀_lt1
    have hvtx_abs := (isGhostDeltaVertex_iff_natAbs hp ha1 ha2 hs k₀ (by omega)).mp hvtx₀
    have hkb_ne : kb ≠ k₀ := by simpa using hkb_not
    set L_b := nearSteinbergRadius p a s wk₀_qp kb
    have hLb_pos : 1 ≤ L_b := by
      by_contra h0; rw [nearSteinbergInterval_eq] at hmem
      simp [L_b, show L_b = 0 by omega] at hmem
    have hwk₀_ne_kb : wk₀_qp ≠ ((weightPoint p (ghostWeight p a s kb : ℤ) : ℤ_[p]) : ℚ_[p]) := by
      intro heq
      have hw_eq := weightPoint_injective hp2_ne (PadicInt.coe_inj.mp heq)
      rw [ghostWeight_eq, ghostWeight_eq] at hw_eq
      have hmul : ((p - 1 : ℕ) : ℤ) * (k₀ : ℤ) = ((p - 1 : ℕ) : ℤ) * (kb : ℤ) := by
        push_cast at hw_eq ⊢; linarith
      exact hkb_ne (Int.ofNat.inj (mul_left_cancel₀ (by omega) hmul)).symm
    obtain ⟨_, _, hLb_pred, _⟩ := nearSteinbergRadius_spec_s (w_star := wk₀_qp) hLb_pos
    obtain ⟨hex_center, _, _⟩ :=
      hmega₀.1 kb k₀ hkb_ne.symm hLb_pos (hLb_pred.resolve_left hwk₀_ne_kb)
    have hmem_orig := hmem
    rw [nearSteinbergInterval_eq] at hmem
    simp only [L_b, show L_b ≠ 0 by omega, ↓reduceIte, Set.mem_Ioo] at hmem
    have hn_lo : ((kb : ℤ) + 1 - deltaShift p a s) - (L_b : ℤ) < (n : ℤ) := by
      exact_mod_cast hmem.1
    have hn_hi : (n : ℤ) < ((kb : ℤ) + 1 - deltaShift p a s) + (L_b : ℤ) := by
      exact_mod_cast hmem.2
    set ℓ_a : ℕ := Int.natAbs ℓ₀
    have hℓa_lt : ℓ_a < L_max₀ := by
      have : (ℓ_a : ℤ) = |ℓ₀| := Int.natCast_natAbs _; omega
    rcases lt_trichotomy kb k₀ with hlt_kb | rfl | hgt_kb
    · have hneg : ℓ₀ < 0 := by
        have : (k₀ : ℤ) - (kb : ℤ) > (L_b : ℤ) := by
          rwa [abs_of_nonneg (by omega)] at hex_center
        dsimp [ℓ₀, c_k₀]; omega
      have hn_eq : c_k₀ - (ℓ_a : ℤ) = (n : ℤ) := by
        have : (ℓ_a : ℤ) = -ℓ₀ := by rw [Int.natCast_natAbs, abs_of_neg hneg]
        dsimp [ℓ₀] at this; omega
      have hnv := (hmega₀.2.2.2.1 k₀ ℓ_a hℓa_lt).2.mpr
        ⟨kb, hlt_kb, by rwa [hn_eq, Int.cast_natCast]⟩
      exact hnv hvtx_abs
    · exact hkb_ne rfl
    · have hpos : 0 < ℓ₀ := by
        have : (kb : ℤ) - (k₀ : ℤ) > (L_b : ℤ) := by
          rw [abs_sub_comm, abs_of_nonneg (by omega)] at hex_center; exact hex_center
        dsimp [ℓ₀, c_k₀]; omega
      have hn_eq : c_k₀ + (ℓ_a : ℤ) = (n : ℤ) := by
        have : (ℓ_a : ℤ) = ℓ₀ := by rw [Int.natCast_natAbs, abs_of_nonneg hpos.le]
        dsimp [ℓ₀] at this; omega
      have hnv := (hmega₀.2.2.2.1 k₀ ℓ_a hℓa_lt).1.mpr
        ⟨kb, hgt_kb, by rwa [hn_eq, Int.cast_natCast]⟩
      exact hnv hvtx_abs
  by_cases hcaseA : (n : ℝ) ∈ nearSteinbergInterval p a s wk₀_qp k_bullet
  · obtain ⟨nm, np, hlt1, hlt2, _, _, hhull, hchord⟩ :=
      summand_caseA_chord hp ha1 ha2 hs hwk₀_lt1 hi hvA hk_not_k₀
        (Or.inr ⟨k₀, hk₀_ne, rfl, rfl, hexp_k₀⟩) hno_zero (Or.inr hwk₀_ne_wk) hcaseA
    obtain ⟨hur_nm, hnp_hi⟩ := hhull k₀ (Finset.mem_singleton_self _)
    refine ⟨hchord_to_rhs hlt1 hlt2 hur_nm hnp_hi (hchord.trans_eq hP_eq),
      fun hvtx₀ ↦ False.elim (hvtx₀_not_ns hvtx₀ k_bullet hk_not_k₀ hcaseA)⟩
  · obtain ⟨hvtx_strict, hbranch⟩ :=
      summand_caseB_point_or_chord hp ha1 ha2 hs hwk₀_lt1 hi hvA hk_not_k₀
        (Or.inr ⟨k₀, hk₀_ne, rfl, rfl, hexp_k₀⟩) hno_zero hcaseA
    refine ⟨?_, fun hvtx₀ ↦ ?_⟩
    · rcases hbranch with ⟨_, hYn_lt⟩ | ⟨nm, np, hlt1, hlt2, _, _, hhull, hchord⟩
      · rw [hY_eq n, hP_eq] at hYn_lt
        have hdp_lt : ghostDeltaPrime p a s k₀ ℓ₀ < rhs := by
          change ghostDeltaPrime p a s k₀ ℓ₀ + _ < rhs + _ at hYn_lt
          have : (((n : ℤ) - c_k₀ : ℤ) : ℝ) = (ℓ₀ : ℝ) := rfl
          linarith
        exact (ghostDelta_le_ghostDeltaPrime a s k₀ (by omega)).trans hdp_lt.le
      · obtain ⟨hur_nm, hnp_hi⟩ := hhull k₀ (Finset.mem_singleton_self _)
        exact hchord_to_rhs hlt1 hlt2 hur_nm hnp_hi (hchord.trans_eq hP_eq)
    · obtain ⟨_, hYn_lt⟩ := hvtx_strict (hvtx₀_not_ns hvtx₀)
      rw [hY_eq n, hP_eq] at hYn_lt
      rw [ghostDelta_eq_ghostDeltaPrime_of_vertex hvtx₀]
      change ghostDeltaPrime p a s k₀ ℓ₀ + _ < rhs + _ at hYn_lt
      have : (((n : ℤ) - c_k₀ : ℤ) : ℝ) = (ℓ₀ : ℝ) := rfl
      linarith

end ModularForm.GhostSeries
