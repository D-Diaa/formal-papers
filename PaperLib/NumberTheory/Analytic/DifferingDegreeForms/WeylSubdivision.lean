module

public import PaperLib.NumberTheory.DifferingDegreeForms.Defs
public import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.MultilinearForms

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.ShrinkingLemma
import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.WeylDifferencingStep

/-!
# Torus Box-Covering, Iterated Shrinking, and the Weyl Subdivision Dichotomy

This module completes the analytic-combinatorial engine behind Lemma 6.1 of Browning and
Heath-Brown (*Forms in many variables and differing degrees*, J. Eur. Math. Soc. 19 (2017),
no. 2, 357--394):

1. Torus box-covering with harmonic-sum weights over `Real.expSumCap`, reducing the inner sum
   bound from `WeylDifferencingStep.lean` to a symmetric-matrix torus count.
2. Iterated application of Davenport's symmetric-matrix shrinking lemma
   (`card_symmMatrixTorusFinset_le_shrunk` from `ShrinkingLemma.lean`) across all `d - 1`
   differencing slots via `sliceMatrix`.
3. Final assembly (`exists_pairBoxExpSum_le_or_shrunkTorusFinset_ge`), yielding the dichotomy
   between power-saving decay of `CircleMethod.pairBoxExpSum` and a lower bound on the shrunk
   torus count `shrunkTorusFinset`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Finset

namespace PaperLib.NumberTheory.Analytic.DifferingDegreeForms

/-! ### Public target finset -/

/-- The finite set of `(d - 1)`-tuples `h : Fin (d - 1) → Fin n → ℤ` satisfying `|h i a| < H` for
all `i, a` and `‖((q : ℤ) * Φ_G(h, e_j)) • β‖ < δ` for all `j : Fin n`. -/
noncomputable def shrunkTorusFinset {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (d q : ℕ)
    (β : UnitAddCircle) (H δ : ℝ) : Finset (Fin (d - 1) → Fin n → ℤ) :=
  let M : ℤ := ⌈H⌉
  (Fintype.piFinset fun _ : Fin (d - 1) ↦
      Fintype.piFinset fun _ : Fin n ↦ Icc (-M) M).filter fun h ↦
    (∀ i : Fin (d - 1), ∀ a : Fin n, |(h i a : ℝ)| < H) ∧
    (∀ j : Fin n,
      ‖((q : ℤ) *
        fwdDiffList (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0) • β‖ < δ)

/-- Membership characterization for `shrunkTorusFinset`. -/
@[simp, grind =]
theorem mem_shrunkTorusFinset {n : ℕ} {G : MvPolynomial (Fin n) ℤ} {d q : ℕ}
    {β : UnitAddCircle} {H δ : ℝ} {h : Fin (d - 1) → Fin n → ℤ} :
    h ∈ shrunkTorusFinset G d q β H δ ↔
      (∀ i : Fin (d - 1), ∀ a : Fin n, |(h i a : ℝ)| < H) ∧
      (∀ j : Fin n,
        ‖((q : ℤ) *
          fwdDiffList (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0) • β‖ <
          δ) := by
  simp only [shrunkTorusFinset, mem_filter, Fintype.mem_piFinset, mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨hH, _⟩ i a
  have hlt := hH i a
  rw [abs_lt] at hlt
  have hceil : H ≤ (⌈H⌉ : ℝ) := Int.le_ceil H
  exact ⟨by exact_mod_cast (by linarith : (-(⌈H⌉ : ℤ) : ℝ) ≤ (h i a : ℝ)),
    by exact_mod_cast (by linarith : (h i a : ℝ) ≤ (⌈H⌉ : ℝ))⟩

/-! ### Section 1: Torus box-covering, harmonic sum, and iterated symmetric-matrix shrinking -/

section TorusCoveringAndShrinking

private lemma sum_inv_Icc_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Icc 1 M, ((m : ℝ))⁻¹) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc, sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
        push_cast; field_simp [hm1_pos.ne']; ring
      linarith
    linarith

private lemma sum_prod_expSumCap_le_card_symmMatrixTorusFinset {n : ℕ} {X : ℝ} (hX : 1 ≤ X)
    {H₁ : ℕ} (L : Fin n → Fin n → ℝ) :
    let M : ℕ := ⌈3 * X⌉₊
    ∑ h₀ ∈ Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ)),
      ∏ j : Fin n, Real.expSumCap (3 * X) (∑ a : Fin n, L j a * (h₀ a : ℝ)) ≤
      (40 * X * (1 + Real.log X)) ^ n *
        (#(symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) := by
  intro M
  have h3X_le_M : 3 * X ≤ (M : ℝ) := Nat.le_ceil (3 * X)
  have hM_lt : (M : ℝ) < 3 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hM_le_4X : (M : ℝ) ≤ 4 * X := by linarith
  have hM_ge3 : 3 ≤ M := by
    have : (3 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let idx1 : ℝ → Fin M := fun y ↦
    ⟨⌊Int.fract y * (M : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg y) hM_pos.le)).mpr
      (by nlinarith [Int.fract_lt_one y])⟩
  let idx : (Fin n → ℤ) → (Fin n → Fin M) := fun h₀ j ↦ idx1 (∑ a : Fin n, L j a * (h₀ a : ℝ))
  let kDist : Fin M → ℕ := fun u ↦ min u.val (M - 1 - u.val)
  let w : Fin M → ℝ := fun u ↦ if kDist u = 0 then 3 * X else (M : ℝ) / (kDist u : ℝ)
  have hw_nonneg : ∀ u : Fin M, 0 ≤ w u := fun u ↦ by
    dsimp [w]; split_ifs <;> positivity
  have hexp_le_w : ∀ y : ℝ, Real.expSumCap (3 * X) y ≤ w (idx1 y) := fun y ↦ by
    dsimp [w]
    split_ifs with hk0
    · exact Real.expSumCap_le_left (3 * X) y
    · have hk_pos : (0 : ℝ) < (kDist (idx1 y) : ℝ) := by
        have : 0 < kDist (idx1 y) := Nat.pos_of_ne_zero hk0
        positivity
      have hlo : ((idx1 y).val : ℝ) ≤ Int.fract y * (M : ℝ) :=
        Nat.floor_le (mul_nonneg (Int.fract_nonneg y) hM_pos.le)
      have hhi : Int.fract y * (M : ℝ) < ((idx1 y).val : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk_le_u : (kDist (idx1 y) : ℝ) ≤ ((idx1 y).val : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      have hk_le_comp : (kDist (idx1 y) : ℝ) ≤ ((M - 1 - (idx1 y).val : ℕ) : ℝ) := by
        exact_mod_cast Nat.min_le_right _ _
      have hcast_comp : ((M - 1 - (idx1 y).val : ℕ) : ℝ) =
          (M : ℝ) - 1 - ((idx1 y).val : ℝ) := by
        have hlt := (idx1 y).isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      have hfr_lo : (kDist (idx1 y) : ℝ) / (M : ℝ) ≤ Int.fract y := by
        rw [div_le_iff₀ hM_pos]; linarith
      have hfr_hi : (kDist (idx1 y) : ℝ) / (M : ℝ) ≤ 1 - Int.fract y := by
        rw [div_le_iff₀ hM_pos]
        have : (1 - Int.fract y) * (M : ℝ) = (M : ℝ) - Int.fract y * (M : ℝ) := by ring
        linarith
      have hdist_ge : (kDist (idx1 y) : ℝ) / (M : ℝ) ≤ Real.distInt y := by
        have hfr_dist : Real.distInt y = Real.distInt (Int.fract y) := by
          have hy : y = Int.fract y + (⌊y⌋ : ℤ) := by
            rw [Int.fract]; ring
          conv_lhs => rw [hy]
          exact Real.distInt_add_intCast (Int.fract y) ⌊y⌋
        rw [hfr_dist, Real.distInt_def]
        by_cases hm : round (Int.fract y) ≤ 0
        · have hmR : (round (Int.fract y) : ℝ) ≤ 0 := by exact_mod_cast hm
          have hnn : 0 ≤ Int.fract y - (round (Int.fract y) : ℝ) := by
            linarith [Int.fract_nonneg y]
          rw [abs_of_nonneg hnn]; linarith
        · have hmR : (1 : ℝ) ≤ (round (Int.fract y) : ℝ) := by
            have : 1 ≤ round (Int.fract y) := by omega
            exact_mod_cast this
          have hnp : Int.fract y - (round (Int.fract y) : ℝ) ≤ 0 := by
            linarith [Int.fract_lt_one y]
          rw [abs_of_nonpos hnp]; linarith
      have hdist_pos : 0 < Real.distInt y := (div_pos hk_pos hM_pos).trans_le hdist_ge
      refine (Real.expSumCap_le_inv_distInt hdist_pos).trans ?_
      rw [← inv_div]
      exact inv_anti₀ (div_pos hk_pos hM_pos) hdist_ge
  have hsum_w : (∑ u : Fin M, w u) ≤ 40 * X * (1 + Real.log X) := by
    let S0 : Finset (Fin M) := Finset.univ.filter fun u ↦ kDist u = 0
    let S1 : Finset (Fin M) := Finset.univ.filter fun u ↦ kDist u ≠ 0 ∧ u.val ≤ M - 1 - u.val
    let S2 : Finset (Fin M) := Finset.univ.filter fun u ↦ kDist u ≠ 0 ∧ M - 1 - u.val < u.val
    have hcov : (Finset.univ : Finset (Fin M)) ⊆ S0 ∪ (S1 ∪ S2) := fun u _ ↦ by
      simp only [S0, S1, S2, mem_union, mem_filter, mem_univ, true_and]
      by_cases h0 : kDist u = 0
      · exact Or.inl h0
      · rcases le_or_gt u.val (M - 1 - u.val) with hle | hgt
        · exact Or.inr (Or.inl ⟨h0, hle⟩)
        · exact Or.inr (Or.inr ⟨h0, hgt⟩)
    have hdisj0 : Disjoint S0 (S1 ∪ S2) := disjoint_left.mpr fun u hu0 hu12 ↦ by
      have h0 := (mem_filter.mp hu0).2
      rcases mem_union.mp hu12 with hu1 | hu2
      · exact (mem_filter.mp hu1).2.1 h0
      · exact (mem_filter.mp hu2).2.1 h0
    have hdisj12 : Disjoint S1 S2 := disjoint_left.mpr fun u hu1 hu2 ↦ by
      have h1 := (mem_filter.mp hu1).2.2
      have h2 := (mem_filter.mp hu2).2.2
      omega
    have hle_split : ∑ u : Fin M, w u ≤
        (∑ u ∈ S0, w u) + (∑ u ∈ S1, w u) + (∑ u ∈ S2, w u) := by
      calc ∑ u : Fin M, w u ≤ ∑ u ∈ S0 ∪ (S1 ∪ S2), w u :=
            sum_le_sum_of_subset_of_nonneg hcov fun u _ _ ↦ hw_nonneg u
        _ = (∑ u ∈ S0, w u) + ∑ u ∈ S1 ∪ S2, w u := sum_union hdisj0
        _ = (∑ u ∈ S0, w u) + ((∑ u ∈ S1, w u) + ∑ u ∈ S2, w u) := by rw [sum_union hdisj12]
        _ = (∑ u ∈ S0, w u) + (∑ u ∈ S1, w u) + ∑ u ∈ S2, w u := by ring
    have hS0 : ∑ u ∈ S0, w u ≤ 6 * X := by
      have hsub0 : S0 ⊆ {⟨0, by omega⟩, ⟨M - 1, by omega⟩} := fun u hu ↦ by
        have h0 := (mem_filter.mp hu).2
        simp only [kDist, min_eq_iff] at h0
        simp only [mem_insert, mem_singleton]
        rcases h0 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext (by dsimp; have := u.isLt; omega))
      have hcard0 : #S0 ≤ 2 := (card_le_card hsub0).trans (card_le_two)
      calc ∑ u ∈ S0, w u = ∑ _u ∈ S0, (3 * X) :=
            sum_congr rfl fun u hu ↦ by dsimp [w]; simp [(mem_filter.mp hu).2]
        _ = (#S0 : ℝ) * (3 * X) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * (3 * X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard0) (by linarith)
        _ = 6 * X := by ring
    have hS1 : ∑ u ∈ S1, w u ≤ (M : ℝ) * ∑ m ∈ Icc 1 M, ((m : ℝ))⁻¹ := by
      have hrew : ∑ u ∈ S1, w u = ∑ u ∈ S1, (M : ℝ) * ((u.val : ℝ))⁻¹ :=
        sum_congr rfl fun u hu ↦ by
          have ⟨h0, hle⟩ := (mem_filter.mp hu).2
          have hk : kDist u = u.val := min_eq_left hle
          dsimp only [w]
          split_ifs with hc
          · exact absurd hc h0
          · rw [hk, div_eq_mul_inv]
      rw [hrew, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
      have hinj : Set.InjOn (fun u : Fin M ↦ u.val) (S1 : Set (Fin M)) :=
        fun u₁ _ u₂ _ h ↦ Fin.ext h
      rw [← sum_image (f := fun m : ℕ ↦ ((m : ℝ))⁻¹) (g := fun u : Fin M ↦ u.val)
        (fun a ha b hb h ↦ hinj ha hb h)]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro m hm
      rcases mem_image.mp hm with ⟨u, hu, rfl⟩
      have ⟨h0, hle⟩ := (mem_filter.mp hu).2
      have hk : kDist u = u.val := min_eq_left hle
      rw [mem_Icc]
      exact ⟨by omega, u.isLt.le⟩
    have hS2 : ∑ u ∈ S2, w u ≤ (M : ℝ) * ∑ m ∈ Icc 1 M, ((m : ℝ))⁻¹ := by
      have hrew : ∑ u ∈ S2, w u = ∑ u ∈ S2, (M : ℝ) * (((M - 1 - u.val : ℕ) : ℝ))⁻¹ :=
        sum_congr rfl fun u hu ↦ by
          have ⟨h0, hgt⟩ := (mem_filter.mp hu).2
          have hk : kDist u = M - 1 - u.val := min_eq_right hgt.le
          dsimp only [w]
          split_ifs with hc
          · exact absurd hc h0
          · rw [hk, div_eq_mul_inv]
      rw [hrew, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
      have hinj : Set.InjOn (fun u : Fin M ↦ M - 1 - u.val) (S2 : Set (Fin M)) :=
        fun u₁ _ u₂ _ h ↦ Fin.ext (by dsimp only at h; have := u₁.isLt; have := u₂.isLt; omega)
      rw [← sum_image (f := fun m : ℕ ↦ ((m : ℝ))⁻¹) (g := fun u : Fin M ↦ M - 1 - u.val)
        (fun a ha b hb h ↦ hinj ha hb h)]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro m hm
      rcases mem_image.mp hm with ⟨u, hu, rfl⟩
      have ⟨h0, hgt⟩ := (mem_filter.mp hu).2
      have hk : kDist u = M - 1 - u.val := min_eq_right hgt.le
      rw [mem_Icc]
      exact ⟨by omega, by omega⟩
    have hharm := sum_inv_Icc_le_one_add_log M (by omega)
    have hlogM : Real.log (M : ℝ) ≤ 3 + Real.log X := by
      have h1 : Real.log (M : ℝ) ≤ Real.log (4 * X) :=
        Real.log_le_log hM_pos hM_le_4X
      have h2 : Real.log (4 * X) = Real.log 4 + Real.log X :=
        Real.log_mul (by norm_num) (by linarith)
      have h3 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
        linarith
      linarith
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
    have hharm2 : (M : ℝ) * ∑ m ∈ Icc 1 M, ((m : ℝ))⁻¹ ≤ 16 * X * (1 + Real.log X) := by
      have hsum_le : ∑ m ∈ Icc 1 M, ((m : ℝ))⁻¹ ≤ 4 * (1 + Real.log X) := by linarith
      calc (M : ℝ) * ∑ m ∈ Icc 1 M, ((m : ℝ))⁻¹
          ≤ (4 * X) * (4 * (1 + Real.log X)) :=
            mul_le_mul hM_le_4X hsum_le (sum_nonneg fun _ _ ↦ by positivity) (by linarith)
        _ = 16 * X * (1 + Real.log X) := by ring
    nlinarith
  let B₁Box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ)
  have hfiber : ∀ c : Fin n → Fin M,
      (#(B₁Box.filter fun h₀ ↦ idx h₀ = c) : ℝ) ≤
        (#(symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) := fun c ↦ by
    by_cases hemp : (B₁Box.filter fun h₀ ↦ idx h₀ = c).Nonempty
    · obtain ⟨hstar, hhstar⟩ := hemp
      have hhstar_box := (mem_filter.mp hhstar).1
      have hhstar_idx := (mem_filter.mp hhstar).2
      have hmaps : Set.MapsTo (fun h₀ ↦ h₀ - hstar)
          ((B₁Box.filter fun h₀ ↦ idx h₀ = c) : Set (Fin n → ℤ))
          (symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ)) : Set (Fin n → ℤ)) := by
        intro h₀ hh₀
        have hh₀_box := (mem_filter.mp hh₀).1
        have hh₀_idx := (mem_filter.mp hh₀).2
        rw [mem_coe, mem_symmMatrixTorusFinset]
        constructor
        · intro a
          have ha1 := mem_Ioo.mp (Fintype.mem_piFinset.mp hh₀_box a)
          have ha2 := mem_Ioo.mp (Fintype.mem_piFinset.mp hhstar_box a)
          have h1 : |(h₀ a : ℝ)| < (H₁ : ℝ) := abs_lt.mpr
            ⟨by exact_mod_cast ha1.1, by exact_mod_cast ha1.2⟩
          have h2 : |(hstar a : ℝ)| < (H₁ : ℝ) := abs_lt.mpr
            ⟨by exact_mod_cast ha2.1, by exact_mod_cast ha2.2⟩
          simp only [Pi.sub_apply, Int.cast_sub]
          calc |(h₀ a : ℝ) - (hstar a : ℝ)| ≤ |(h₀ a : ℝ)| + |(hstar a : ℝ)| := abs_sub _ _
            _ < (H₁ : ℝ) + (H₁ : ℝ) := add_lt_add h1 h2
            _ = 2 * (H₁ : ℝ) := by ring
        · intro j
          let y₁ : ℝ := ∑ a : Fin n, L j a * (h₀ a : ℝ)
          let y₂ : ℝ := ∑ a : Fin n, L j a * (hstar a : ℝ)
          have hsum_sub : (∑ a : Fin n, L j a * ((h₀ - hstar) a : ℝ)) = y₁ - y₂ := by
            dsimp [y₁, y₂]
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun a _ ↦ ?_
            rw [Int.cast_sub]; ring
          rw [hsum_sub, ← Real.distInt_eq_norm_unitAddCircle]
          have hidx_eq : idx1 y₁ = idx1 y₂ := congrFun (hh₀_idx.trans hhstar_idx.symm) j
          have hval_eq : ⌊Int.fract y₁ * (M : ℝ)⌋₊ = ⌊Int.fract y₂ * (M : ℝ)⌋₊ :=
            congrArg Fin.val hidx_eq
          have hlo1 : (⌊Int.fract y₁ * (M : ℝ)⌋₊ : ℝ) ≤ Int.fract y₁ * (M : ℝ) :=
            Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hM_pos.le)
          have hhi1 : Int.fract y₁ * (M : ℝ) < (⌊Int.fract y₁ * (M : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hlo2 : (⌊Int.fract y₂ * (M : ℝ)⌋₊ : ℝ) ≤ Int.fract y₂ * (M : ℝ) :=
            Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hM_pos.le)
          have hhi2 : Int.fract y₂ * (M : ℝ) < (⌊Int.fract y₂ * (M : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hdiff_lt : |Int.fract y₁ - Int.fract y₂| < 1 / (M : ℝ) := by
            rw [lt_div_iff₀ hM_pos]
            have hmul_abs : |Int.fract y₁ - Int.fract y₂| * (M : ℝ) =
                |Int.fract y₁ * (M : ℝ) - Int.fract y₂ * (M : ℝ)| := by
              conv_lhs => rw [← abs_of_pos hM_pos]
              rw [← abs_mul, sub_mul]
            rw [hmul_abs, abs_lt, hval_eq] at *
            constructor <;> linarith
          have hdiff_int : y₁ - y₂ =
              (Int.fract y₁ - Int.fract y₂) + ((⌊y₁⌋ - ⌊y₂⌋ : ℤ) : ℝ) := by
            simp only [Int.fract, Int.cast_sub]; ring
          rw [hdiff_int, Real.distInt_add_intCast]
          exact (Real.distInt_le_abs_sub_int _ 0).trans_lt (by simpa using hdiff_lt)
      have hinj : Set.InjOn (fun h₀ : Fin n → ℤ ↦ h₀ - hstar)
          ((B₁Box.filter fun h₀ ↦ idx h₀ = c) : Set (Fin n → ℤ)) :=
        fun a _ b _ h ↦ sub_left_inj.mp h
      exact_mod_cast card_le_card_of_injOn (fun h₀ ↦ h₀ - hstar) hmaps hinj
    · rw [not_nonempty_iff_eq_empty.mp hemp, card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  have hgroup : ∑ h₀ ∈ B₁Box,
        ∏ j : Fin n, Real.expSumCap (3 * X) (∑ a : Fin n, L j a * (h₀ a : ℝ)) ≤
      ∑ c : Fin n → Fin M, (∏ j : Fin n, w (c j)) *
        (#(B₁Box.filter fun h₀ ↦ idx h₀ = c) : ℝ) := by
    have hpart : ∑ h₀ ∈ B₁Box,
          ∏ j : Fin n, Real.expSumCap (3 * X) (∑ a : Fin n, L j a * (h₀ a : ℝ)) =
        ∑ c : Fin n → Fin M, ∑ h₀ ∈ B₁Box.filter (fun h₀ ↦ idx h₀ = c),
          ∏ j : Fin n, Real.expSumCap (3 * X) (∑ a : Fin n, L j a * (h₀ a : ℝ)) := by
      rw [← sum_fiberwise_of_maps_to (g := idx) (fun _ _ ↦ mem_univ _)]
    rw [hpart]
    refine sum_le_sum fun c _ ↦ ?_
    have hinner : ∀ h₀ ∈ B₁Box.filter (fun h₀ ↦ idx h₀ = c),
        ∏ j : Fin n, Real.expSumCap (3 * X) (∑ a : Fin n, L j a * (h₀ a : ℝ)) ≤
          ∏ j : Fin n, w (c j) := fun h₀ hh₀ ↦ by
      have hc := (mem_filter.mp hh₀).2
      refine Finset.prod_le_prod₀ (fun j _ ↦ Real.expSumCap_nonneg (by linarith) _) fun j _ ↦ ?_
      rw [← congrFun hc j]
      exact hexp_le_w _
    exact (sum_le_sum hinner).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
  have hprod_sum : (∑ c : Fin n → Fin M, ∏ j : Fin n, w (c j)) = (∑ u : Fin M, w u) ^ n := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (u : Fin M) ↦ w u), prod_const, card_univ,
      Fintype.card_fin]
  calc
    ∑ h₀ ∈ B₁Box, ∏ j : Fin n, Real.expSumCap (3 * X) (∑ a : Fin n, L j a * (h₀ a : ℝ)) ≤
        ∑ c : Fin n → Fin M, (∏ j : Fin n, w (c j)) *
          (#(B₁Box.filter fun h₀ ↦ idx h₀ = c) : ℝ) := hgroup
    _ ≤ ∑ c : Fin n → Fin M, (∏ j : Fin n, w (c j)) *
          (#(symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hfiber c)
          (prod_nonneg fun j _ ↦ hw_nonneg _)
    _ = (∑ c : Fin n → Fin M, ∏ j : Fin n, w (c j)) *
          (#(symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) := by rw [← sum_mul]
    _ = (∑ u : Fin M, w u) ^ n *
          (#(symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) := by rw [hprod_sum]
    _ ≤ (40 * X * (1 + Real.log X)) ^ n *
          (#(symmMatrixTorusFinset L (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sum_nonneg fun u _ ↦ hw_nonneg u) hsum_w n) (Nat.cast_nonneg _)

/-- Tuple torus finset with per-slot coordinate bounds `B : Fin (d - 1) → ℝ`. -/
private noncomputable def tupleTorusFinset {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (d q : ℕ)
    (β : UnitAddCircle) (B : Fin (d - 1) → ℝ) (δ : ℝ) :
    Finset (Fin (d - 1) → Fin n → ℤ) :=
  (Fintype.piFinset fun i : Fin (d - 1) ↦
      Fintype.piFinset fun _ : Fin n ↦ Icc (-⌈B i⌉) ⌈B i⌉).filter fun h ↦
    (∀ i : Fin (d - 1), ∀ a : Fin n, |(h i a : ℝ)| < B i) ∧
    (∀ j : Fin n,
      ‖((q : ℤ) *
        fwdDiffList (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0) • β‖ < δ)

private lemma mem_tupleTorusFinset {n : ℕ} {G : MvPolynomial (Fin n) ℤ} {d q : ℕ}
    {β : UnitAddCircle} {B : Fin (d - 1) → ℝ} {δ : ℝ} {h : Fin (d - 1) → Fin n → ℤ} :
    h ∈ tupleTorusFinset G d q β B δ ↔
      (∀ i : Fin (d - 1), ∀ a : Fin n, |(h i a : ℝ)| < B i) ∧
      (∀ j : Fin n,
        ‖((q : ℤ) *
          fwdDiffList (List.ofFn h ++ [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0) • β‖ <
          δ) := by
  simp only [tupleTorusFinset, mem_filter, Fintype.mem_piFinset, mem_Icc,
    and_iff_right_iff_imp]
  rintro ⟨hB, _⟩ i a
  have hlt := hB i a
  rw [abs_lt] at hlt
  have hceil : B i ≤ (⌈B i⌉ : ℝ) := Int.le_ceil (B i)
  exact ⟨by exact_mod_cast (by linarith : (-(⌈B i⌉ : ℤ) : ℝ) ≤ (h i a : ℝ)),
    by exact_mod_cast (by linarith : (h i a : ℝ) ≤ (⌈B i⌉ : ℝ))⟩

private lemma tupleTorusFinset_const {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (d q : ℕ)
    (β : UnitAddCircle) (H δ : ℝ) :
    tupleTorusFinset G d q β (fun _ ↦ H) δ = shrunkTorusFinset G d q β H δ := by
  ext h; simp [mem_tupleTorusFinset, mem_shrunkTorusFinset]

private lemma tupleTorusFinset_mono_delta {n : ℕ} {G : MvPolynomial (Fin n) ℤ} {d q : ℕ}
    {β : UnitAddCircle} {B : Fin (d - 1) → ℝ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    tupleTorusFinset G d q β B δ₁ ⊆ tupleTorusFinset G d q β B δ₂ := fun h hh ↦ by
  rw [mem_tupleTorusFinset] at hh ⊢
  exact ⟨hh.1, fun j ↦ (hh.2 j).trans_le hδ⟩

private noncomputable def sliceMatrix {n : ℕ} (G : MvPolynomial (Fin n) ℤ) (d q : ℕ) (γ : ℝ)
    (r : Fin (d - 1)) (h : Fin (d - 1) → Fin n → ℤ) : Fin n → Fin n → ℝ :=
  fun j a ↦ (q : ℝ) *
    (fwdDiffList (List.ofFn (Function.update h r (Pi.single a 1)) ++ [Pi.single j 1])
      (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ

private lemma sliceMatrix_symm {n : ℕ} {G : MvPolynomial (Fin n) ℤ} {d : ℕ} (hd : 2 ≤ d)
    (q : ℕ) (γ : ℝ) (r : Fin (d - 1)) (h : Fin (d - 1) → Fin n → ℤ) (j a : Fin n) :
    sliceMatrix G d q γ r h j a = sliceMatrix G d q γ r h a j := by
  dsimp [sliceMatrix]
  congr 2
  have hphi : ∀ v w : Fin n → ℤ,
      fwdDiffList (List.ofFn (Function.update h r v) ++ [w]) (fun y ↦ MvPolynomial.eval y G) 0 =
        polyMultilinearForm G
          (Fin.snoc (Function.update h r v) w ∘ finCongr (show d = (d - 1) + 1 by omega)) :=
    fun v w ↦ by
      rw [polyMultilinearForm_def, list_ofFn_snoc_finCongr (by omega : 1 ≤ d)]
      rfl
  rw [hphi, hphi]
  let idx_r : Fin d := (finCongr (show d = (d - 1) + 1 by omega)).symm (Fin.castSucc r)
  let idx_last : Fin d := (finCongr (show d = (d - 1) + 1 by omega)).symm (Fin.last (d - 1))
  let σ : Equiv.Perm (Fin d) := Equiv.swap idx_r idx_last
  have hcomp : (Fin.snoc (Function.update h r (Pi.single j 1)) (Pi.single a 1) ∘
        finCongr (show d = (d - 1) + 1 by omega)) =
      (Fin.snoc (Function.update h r (Pi.single a 1)) (Pi.single j 1) ∘
        finCongr (show d = (d - 1) + 1 by omega)) ∘ σ := by
    ext k b
    simp only [Function.comp_apply, σ]
    by_cases hk1 : k = idx_r
    · subst hk1
      simp only [Equiv.swap_apply_left, idx_r, idx_last, Equiv.apply_symm_apply,
        Fin.snoc_castSucc, Fin.snoc_last, Function.update_self]
    · by_cases hk2 : k = idx_last
      · subst hk2
        simp only [Equiv.swap_apply_right, idx_r, idx_last, Equiv.apply_symm_apply,
          Fin.snoc_castSucc, Fin.snoc_last, Function.update_self]
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
        have hne_last : finCongr (show d = (d - 1) + 1 by omega) k ≠ Fin.last (d - 1) :=
          fun hc ↦ hk2 ((Equiv.symm_apply_eq _).mpr hc.symm).symm
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hne_last
        have hir : i ≠ r := fun hc ↦ by
          subst hc
          exact hk1 ((Equiv.symm_apply_eq _).mpr hi).symm
        rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.update_of_ne hir,
          Function.update_of_ne hir]
  rw [hcomp, polyMultilinearForm_perm]

private lemma sliceMatrix_mulVec {n : ℕ} {G : MvPolynomial (Fin n) ℤ} {d : ℕ} (hd : 2 ≤ d)
    (hG : G.IsHomogeneous d) (q : ℕ) (γ : ℝ) (r : Fin (d - 1))
    (h : Fin (d - 1) → Fin n → ℤ) (u : Fin n → ℤ) (j : Fin n) :
    (∑ a : Fin n, sliceMatrix G d q γ r h j a * (u a : ℝ)) =
      (q : ℝ) *
        (fwdDiffList (List.ofFn (Function.update h r u) ++ [Pi.single j 1])
          (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ := by
  have hphi : ∀ v : Fin n → ℤ,
      fwdDiffList (List.ofFn (Function.update h r v) ++ [Pi.single j 1])
        (fun y ↦ MvPolynomial.eval y G) 0 =
        polyMultilinearForm G
          (Function.update
            (Fin.snoc h (Pi.single j 1) ∘ finCongr (show d = (d - 1) + 1 by omega))
            ((finCongr (show d = (d - 1) + 1 by omega)).symm (Fin.castSucc r)) v) := fun v ↦ by
    rw [polyMultilinearForm_def (G := G), ← list_ofFn_snoc_finCongr (by omega : 1 ≤ d)]
    congr 2
    ext k b
    simp only [Function.comp_apply]
    by_cases hk : k = (finCongr (show d = (d - 1) + 1 by omega)).symm (Fin.castSucc r)
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      simp only [Function.comp_apply]
      by_cases hlast : finCongr (show d = (d - 1) + 1 by omega) k = Fin.last (d - 1)
      · rw [hlast, Fin.snoc_last, Fin.snoc_last]
      · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hlast
        have hir : i ≠ r := fun hc ↦ by
          subst hc; exact hk ((Equiv.symm_apply_eq _).mpr hi).symm
        rw [← hi, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.update_of_ne hir]
  have hlin : ∀ (s : Finset (Fin n)),
      fwdDiffList (List.ofFn (Function.update h r (∑ a ∈ s, u a • Pi.single a (1 : ℤ))) ++
          [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0 =
        ∑ a ∈ s, u a *
          fwdDiffList (List.ofFn (Function.update h r (Pi.single a 1)) ++ [Pi.single j 1])
            (fun y ↦ MvPolynomial.eval y G) 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, sum_empty, hphi]
      have h0 : (0 : Fin n → ℤ) = (0 : ℤ) • (0 : Fin n → ℤ) := by simp
      conv_lhs => rw [h0]
      rw [polyMultilinearForm_update_smul hG, zero_mul]
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, hphi, polyMultilinearForm_update_add hG, ← hphi, ← hphi,
        ih, hphi, polyMultilinearForm_update_smul hG, ← hphi]
  have hu_eq : u = ∑ a : Fin n, u a • (Pi.single a (1 : ℤ) : Fin n → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hint := hlin Finset.univ
  rw [← hu_eq] at hint
  rw [hint, Int.cast_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  dsimp [sliceMatrix]
  push_cast; ring

private lemma card_tupleTorusFinset_le_shrink_slot {n d : ℕ} (hd : 2 ≤ d)
    {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous d) :
    ∃ C > 0, ∀ (q : ℕ) (β : UnitAddCircle) (B : Fin (d - 1) → ℝ) (r : Fin (d - 1))
      {δ τ : ℝ}, 0 < B r → 0 < δ → δ ≤ 1 / 2 → B r * δ ≤ 2 → 0 < τ → τ ≤ 1 →
      (#(tupleTorusFinset G d q β B δ) : ℝ) ≤
        C * τ ^ (-(n : ℝ)) *
          (#(tupleTorusFinset G d q β (Function.update B r (τ * B r)) (τ * δ)) : ℝ) := by
  obtain ⟨C, hC, hshrink⟩ := card_symmMatrixTorusFinset_le_shrunk n
  refine ⟨C, hC, fun q β B r {δ τ} hBr hδ0 hδ1 hBδ hτ0 hτ1 ↦ ?_⟩
  obtain ⟨γ, hγ, _⟩ := exists_real_lift_unitAddCircle β
  let Other := {i : Fin (d - 1) // i ≠ r}
  let OtherBox : Finset (Other → Fin n → ℤ) :=
    Fintype.piFinset fun i : Other ↦
      (Fintype.piFinset fun _ : Fin n ↦ Icc (-⌈B i.1⌉) ⌈B i.1⌉).filter fun v ↦
        ∀ a : Fin n, |(v a : ℝ)| < B i.1
  let merge : (Other → Fin n → ℤ) → (Fin n → ℤ) → (Fin (d - 1) → Fin n → ℤ) :=
    fun o u i ↦ if hi : i = r then u else o ⟨i, hi⟩
  let restrict : (Fin (d - 1) → Fin n → ℤ) → (Other → Fin n → ℤ) :=
    fun h i ↦ h i.1
  have hmerge_upd : ∀ (o : Other → Fin n → ℤ) (u : Fin n → ℤ),
      Function.update (merge o 0) r u = merge o u := fun o u ↦ by
    ext i a
    by_cases hi : i = r
    · subst hi; simp [merge]
    · simp [merge, hi]
  have hslice_eq : ∀ (B_r' δ' : ℝ),
      (#(tupleTorusFinset G d q β (Function.update B r B_r') δ') : ℝ) =
        ∑ o ∈ OtherBox,
          (#(symmMatrixTorusFinset (sliceMatrix G d q γ r (merge o 0)) B_r' δ') : ℝ) :=
    fun B_r' δ' ↦ by
      rw [← Nat.cast_sum]
      congr 1
      have hcard_fib : #(tupleTorusFinset G d q β (Function.update B r B_r') δ') =
          ∑ o ∈ OtherBox,
            #((tupleTorusFinset G d q β (Function.update B r B_r') δ').filter
              fun h ↦ restrict h = o) := by
        rw [← card_biUnion]
        · congr 1
          ext h
          simp only [mem_biUnion, mem_filter]
          constructor
          · intro hh
            refine ⟨restrict h, ?_, hh, rfl⟩
            rw [Fintype.mem_piFinset]
            intro i
            have hhB := (mem_tupleTorusFinset.mp hh).1 i.1
            rw [Function.update_of_ne i.2] at hhB
            rw [mem_filter, Fintype.mem_piFinset]
            refine ⟨fun a ↦ ?_, hhB⟩
            have hlt := hhB a
            rw [abs_lt] at hlt
            have hceil : B i.1 ≤ (⌈B i.1⌉ : ℝ) := Int.le_ceil _
            rw [mem_Icc]
            exact ⟨by exact_mod_cast (by linarith : (-(⌈B i.1⌉ : ℤ) : ℝ) ≤ (h i.1 a : ℝ)),
              by exact_mod_cast (by linarith : (h i.1 a : ℝ) ≤ (⌈B i.1⌉ : ℝ))⟩
          · rintro ⟨_, _, hh, _⟩; exact hh
        · intro o₁ _ o₂ _ hne
          exact disjoint_left.mpr fun h h1 h2 ↦
            hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hcard_fib]
      refine sum_congr rfl fun o ho ↦ ?_
      refine card_bij (fun h _ ↦ h r) (fun h hh ↦ ?_) (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
        (fun u hu ↦ ?_)
      · have hh_mem := (mem_filter.mp hh).1
        have hh_res := (mem_filter.mp hh).2
        have hh_eq : h = merge o (h r) := by
          ext i a
          by_cases hi : i = r
          · subst hi; simp [merge]
          · simp only [merge, hi, ↓reduceDIte]
            exact congrFun (congrFun hh_res ⟨i, hi⟩) a
        rw [mem_symmMatrixTorusFinset]
        have ⟨hB, htor⟩ := mem_tupleTorusFinset.mp hh_mem
        refine ⟨by simpa using hB r, fun j ↦ ?_⟩
        rw [sliceMatrix_mulVec hd hG q γ r (merge o 0) (h r) j, hmerge_upd, ← hh_eq]
        have hcoe : (((q : ℝ) * (fwdDiffList (List.ofFn h ++ [Pi.single j 1])
            (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ : ℝ) : UnitAddCircle) =
            ((q : ℤ) * fwdDiffList (List.ofFn h ++ [Pi.single j 1])
              (fun y ↦ MvPolynomial.eval y G) 0) • β := by
          rw [← hγ, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
          congr 1; push_cast; ring
        rw [hcoe]
        exact htor j
      · have hr1 := (mem_filter.mp hh₁).2
        have hr2 := (mem_filter.mp hh₂).2
        ext i a
        by_cases hi : i = r
        · subst hi; exact congrFun heq a
        · exact congrFun (congrFun (hr1.trans hr2.symm) ⟨i, hi⟩) a
      · refine ⟨merge o u, ?_, by simp [merge]⟩
        rw [mem_filter]
        refine ⟨?_, by ext i a; simp [restrict, merge, i.2]⟩
        rw [mem_tupleTorusFinset]
        have ⟨huB, hutor⟩ := mem_symmMatrixTorusFinset.mp hu
        constructor
        · intro i a
          by_cases hi : i = r
          · subst hi; simpa [merge] using huB a
          · simp only [merge, hi, ↓reduceDIte, Function.update_of_ne hi]
            exact (mem_filter.mp (Fintype.mem_piFinset.mp ho ⟨i, hi⟩)).2 a
        · intro j
          have htor := hutor j
          rw [sliceMatrix_mulVec hd hG q γ r (merge o 0) u j, hmerge_upd] at htor
          have hcoe : (((q : ℝ) * (fwdDiffList (List.ofFn (merge o u) ++ [Pi.single j 1])
              (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ : ℝ) : UnitAddCircle) =
              ((q : ℤ) * fwdDiffList (List.ofFn (merge o u) ++ [Pi.single j 1])
                (fun y ↦ MvPolynomial.eval y G) 0) • β := by
            rw [← hγ, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
            congr 1; push_cast; ring
          rwa [hcoe] at htor
  have hlhs := hslice_eq (B r) δ
  rw [Function.update_eq_self] at hlhs
  rw [hlhs, hslice_eq (τ * B r) (τ * δ), mul_sum]
  refine sum_le_sum fun o _ ↦ ?_
  exact hshrink (sliceMatrix G d q γ r (merge o 0))
    (sliceMatrix_symm hd q γ r (merge o 0)) hBr hδ0 hδ1 hBδ hτ0 hτ1

end TorusCoveringAndShrinking

/-! ### Section 2: Final assembly of the Weyl subdivision dichotomy -/

section Assembly

private lemma exists_one_add_log_pow_le_rpow (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {X : ℝ}, 1 ≤ X → (1 + Real.log X) ^ n ≤ C * X ^ δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun {X} hX ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hX hδ.le
  · let a : ℝ := δ / (n : ℝ)
    have ha : 0 < a := by positivity
    refine ⟨(1 + a⁻¹) ^ n, by positivity, fun {X} hX ↦ ?_⟩
    have hXpos : 0 < X := by linarith
    have hXa_pos : 0 < X ^ a := Real.rpow_pos_of_pos hXpos a
    have hXa_ge1 : 1 ≤ X ^ a := Real.one_le_rpow hX ha.le
    have hlog := Real.log_le_sub_one_of_pos hXa_pos
    rw [Real.log_rpow hXpos] at hlog
    have hlog_le : Real.log X ≤ a⁻¹ * X ^ a := by
      have : a * Real.log X ≤ X ^ a := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr ha.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at hmul
    have hbase : 1 + Real.log X ≤ (1 + a⁻¹) * X ^ a := by nlinarith
    have hpow := pow_le_pow_left₀ (by linarith [Real.log_nonneg hX]) hbase n
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (X ^ a) n, ← Real.rpow_mul hXpos.le]
    congr 2
    dsimp [a]
    field_simp [(Nat.cast_pos.mpr hn).ne']

private lemma sum_weylDiffBox_prod_expSumCap_le {n d : ℕ} (hd : 2 ≤ d)
    {G : MvPolynomial (Fin n) ℤ} (hG : G.IsHomogeneous d) {X : ℝ} (hX : 1 ≤ X)
    {H₁ : ℕ} (q : ℕ) (β : UnitAddCircle) (γ : ℝ) (hγ : (γ : UnitAddCircle) = β) :
    let H₂ : ℕ := 2 * ⌊X⌋₊ + 1
    let M : ℕ := ⌈3 * X⌉₊
    let B₀ : Fin (d - 1) → ℝ := fun i ↦ if i.val = 0 then 2 * (H₁ : ℝ) else (H₂ : ℝ)
    ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (d - 2),
      ∏ j : Fin n, Real.expSumCap (3 * X)
        ((q : ℝ) *
          (fwdDiffList (List.ofFn (h ∘ finCongr (show d - 1 = (d - 2) + 1 by omega)) ++
            [Pi.single j 1]) (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) ≤
      (40 * X * (1 + Real.log X)) ^ n *
        (#(tupleTorusFinset G d q β B₀ (1 / (M : ℝ))) : ℝ) := by
  intro H₂ M B₀
  let e_fin : Fin (d - 1) ≃ Fin ((d - 2) + 1) := finCongr (show d - 1 = (d - 2) + 1 by omega)
  let i0 : Fin (d - 1) := ⟨0, by omega⟩
  let Other := {i : Fin (d - 1) // i ≠ i0}
  let OtherBox : Finset (Other → Fin n → ℤ) :=
    Fintype.piFinset fun _ : Other ↦
      Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ)
  let B₁Box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ)
  let merge : (Other → Fin n → ℤ) → (Fin n → ℤ) → (Fin (d - 1) → Fin n → ℤ) :=
    fun o u i ↦ if hi : i = i0 then u else o ⟨i, hi⟩
  let e_split : ((Other → Fin n → ℤ) × (Fin n → ℤ)) ≃ (Fin ((d - 2) + 1) → Fin n → ℤ) :=
    { toFun := fun p k ↦ merge p.1 p.2 (e_fin.symm k)
      invFun := fun h ↦ (fun i ↦ h (e_fin i.1), h (e_fin i0))
      left_inv := fun ⟨o, u⟩ ↦ by
        ext
        · rename_i i a; simp [merge, i.2]
        · rename_i a; simp [merge]
      right_inv := fun h ↦ by
        ext k a
        by_cases hk : e_fin.symm k = i0
        · have hk' : e_fin i0 = k := by rw [← hk]; exact e_fin.apply_symm_apply k
          simp [merge, hk, hk']
        · simp [merge, hk] }
  have hbox_eq : weylDiffBox (n := n) H₁ H₂ (d - 2) =
      (OtherBox ×ˢ B₁Box).map e_split.toEmbedding := by
    ext h
    simp only [mem_weylDiffBox, OtherBox, B₁Box, Fintype.mem_piFinset, mem_map, mem_product,
      Equiv.toEmbedding_apply]
    constructor
    · intro hh
      refine ⟨(fun i ↦ h (e_fin i.1), h (e_fin i0)), ⟨fun i a ↦ ?_, fun a ↦ ?_⟩,
        e_split.right_inv h⟩
      · have hhi := hh (e_fin i.1) a
        have hne : (e_fin i.1).val ≠ 0 := fun hc ↦ i.2 (Fin.ext (by simpa [e_fin, i0] using hc))
        simpa [hne] using hhi
      · have hh0 := hh (e_fin i0) a
        have h0 : (e_fin i0).val = 0 := by simp [e_fin, i0]
        simpa [h0] using hh0
    · rintro ⟨⟨o, u⟩, ⟨ho, hu⟩, rfl⟩ k a
      by_cases hk : k.val = 0
      · have hks : e_fin.symm k = i0 := Fin.ext (by simpa [e_fin, i0] using hk)
        simpa [e_split, merge, hks, hk] using hu a
      · have hks : e_fin.symm k ≠ i0 := fun hc ↦
          hk (by simpa [e_fin, i0] using congrArg Fin.val hc)
        simpa [e_split, merge, hks, hk] using ho ⟨e_fin.symm k, hks⟩ a
  rw [hbox_eq, sum_map, sum_product]
  have hslice_le : ∀ o ∈ OtherBox,
      ∑ h₀ ∈ B₁Box,
        ∏ j : Fin n, Real.expSumCap (3 * X)
          ((q : ℝ) *
            (fwdDiffList (List.ofFn (merge o h₀) ++ [Pi.single j 1])
              (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) ≤
        (40 * X * (1 + Real.log X)) ^ n *
          (#(symmMatrixTorusFinset (sliceMatrix G d q γ i0 (merge o 0))
            (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) := fun o _ ↦ by
    have hmerge_upd : ∀ u : Fin n → ℤ, Function.update (merge o 0) i0 u = merge o u := fun u ↦ by
      ext i a
      by_cases hi : i = i0
      · subst hi; simp [merge]
      · simp [merge, hi]
    have hrew : ∀ h₀ : Fin n → ℤ,
        (∏ j : Fin n, Real.expSumCap (3 * X)
          ((q : ℝ) *
            (fwdDiffList (List.ofFn (merge o h₀) ++ [Pi.single j 1])
              (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ)) =
        ∏ j : Fin n, Real.expSumCap (3 * X)
          (∑ a : Fin n, sliceMatrix G d q γ i0 (merge o 0) j a * (h₀ a : ℝ)) := fun h₀ ↦ by
      refine prod_congr rfl fun j _ ↦ ?_
      rw [sliceMatrix_mulVec hd hG q γ i0 (merge o 0) h₀ j, hmerge_upd]
    simp_rw [hrew]
    exact sum_prod_expSumCap_le_card_symmMatrixTorusFinset hX _
  have hrew_outer : (∑ o ∈ OtherBox, ∑ h₀ ∈ B₁Box,
      ∏ j : Fin n, Real.expSumCap (3 * X)
        ((q : ℝ) *
          (fwdDiffList (List.ofFn (e_split.toEmbedding (o, h₀) ∘
              finCongr (show d - 1 = (d - 2) + 1 by omega)) ++ [Pi.single j 1])
            (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ)) =
      ∑ o ∈ OtherBox, ∑ h₀ ∈ B₁Box,
        ∏ j : Fin n, Real.expSumCap (3 * X)
          ((q : ℝ) *
            (fwdDiffList (List.ofFn (merge o h₀) ++ [Pi.single j 1])
              (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) := by
    refine sum_congr rfl fun o _ ↦ sum_congr rfl fun h₀ _ ↦ ?_
    have hcomp : e_split.toEmbedding (o, h₀) ∘ finCongr (show d - 1 = (d - 2) + 1 by omega) =
        merge o h₀ := by
      ext i a; simp [e_split, e_fin]
    rw [hcomp]
  rw [hrew_outer]
  have hsum_step : (∑ o ∈ OtherBox, ∑ h₀ ∈ B₁Box,
      ∏ j : Fin n, Real.expSumCap (3 * X)
        ((q : ℝ) *
          (fwdDiffList (List.ofFn (merge o h₀) ++ [Pi.single j 1])
            (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ)) ≤
      (40 * X * (1 + Real.log X)) ^ n *
        ∑ o ∈ OtherBox, (#(symmMatrixTorusFinset (sliceMatrix G d q γ i0 (merge o 0))
          (2 * (H₁ : ℝ)) (1 / (M : ℝ))) : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum hslice_le
  refine hsum_step.trans (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (mul_nonneg (by linarith) (by linarith [Real.log_nonneg hX])) n))
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ?_
  let fib : (Other → Fin n → ℤ) → Finset (Fin (d - 1) → Fin n → ℤ) :=
    fun o ↦ (symmMatrixTorusFinset (sliceMatrix G d q γ i0 (merge o 0))
      (2 * (H₁ : ℝ)) (1 / (M : ℝ))).image (merge o)
  have hcard_fib : ∀ o ∈ OtherBox,
      #(symmMatrixTorusFinset (sliceMatrix G d q γ i0 (merge o 0))
        (2 * (H₁ : ℝ)) (1 / (M : ℝ))) = #(fib o) := fun o _ ↦ by
    symm
    refine card_image_of_injective _ fun u₁ u₂ h ↦ ?_
    ext a
    have := congrFun (congrFun h i0) a
    simpa [merge] using this
  have hdisj : Set.PairwiseDisjoint (OtherBox : Set (Other → Fin n → ℤ)) fib := by
    intro o₁ _ o₂ _ hne
    change Disjoint (fib o₁) (fib o₂)
    rw [Finset.disjoint_left]
    intro h h1 h2
    rcases mem_image.mp h1 with ⟨u₁, _, rfl⟩
    rcases mem_image.mp h2 with ⟨u₂, _, heq⟩
    apply hne
    ext i a
    have := congrFun (congrFun heq i.1) a
    simpa [merge, i.2] using this.symm
  have hsub : OtherBox.biUnion fib ⊆ tupleTorusFinset G d q β B₀ (1 / (M : ℝ)) := by
    intro h hh
    rcases mem_biUnion.mp hh with ⟨o, ho, hfib⟩
    rcases mem_image.mp hfib with ⟨u, hu, rfl⟩
    rw [mem_symmMatrixTorusFinset] at hu
    rw [mem_tupleTorusFinset]
    constructor
    · intro i a
      by_cases hi : i = i0
      · subst hi
        simpa [merge, B₀, i0] using hu.1 a
      · have hne0 : i.val ≠ 0 := fun hc ↦ hi (Fin.ext hc)
        have hoi := mem_Ioo.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp ho ⟨i, hi⟩) a)
        simp only [merge, hi, ↓reduceDIte, B₀, hne0, ↓reduceIte]
        exact abs_lt.mpr ⟨by exact_mod_cast hoi.1, by exact_mod_cast hoi.2⟩
    · intro j
      have htor := hu.2 j
      have hmerge_upd : Function.update (merge o 0) i0 u = merge o u := by
        ext i a
        by_cases hi : i = i0
        · subst hi; simp [merge]
        · simp [merge, hi]
      rw [sliceMatrix_mulVec hd hG q γ i0 (merge o 0) u j, hmerge_upd] at htor
      have hcoe : (((q : ℝ) * (fwdDiffList (List.ofFn (merge o u) ++ [Pi.single j 1])
          (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ : ℝ) : UnitAddCircle) =
          ((q : ℤ) * fwdDiffList (List.ofFn (merge o u) ++ [Pi.single j 1])
            (fun y ↦ MvPolynomial.eval y G) 0) • β := by
        rw [← hγ, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
        congr 1; push_cast; ring
      rwa [hcoe] at htor
  calc
    ∑ o ∈ OtherBox, #(symmMatrixTorusFinset (sliceMatrix G d q γ i0 (merge o 0))
        (2 * (H₁ : ℝ)) (1 / (M : ℝ))) = ∑ o ∈ OtherBox, #(fib o) := sum_congr rfl hcard_fib
    _ = #(OtherBox.biUnion fib) := (card_biUnion hdisj).symm
    _ ≤ #(tupleTorusFinset G d q β B₀ (1 / (M : ℝ))) := card_le_card hsub

/-- Iterated `d - 1`-slot shrinking from the initial Weyl box `B₀` down to the uniform box of
radius `H_tgt = c₀ * X ^ η` and tolerance `δ_tgt = X ^ (-d + (d - 1) * η + θ)`. -/
private lemma card_tupleTorusFinset_B0_le
    {n d : ℕ} (hd : 2 ≤ d) {G : MvPolynomial (Fin n) ℤ}
    {C_sh : ℝ} (hC_sh_pos : 0 < C_sh)
    (hshrink : ∀ (q : ℕ) (β : UnitAddCircle) (B : Fin (d - 1) → ℝ) (r : Fin (d - 1)) {δ τ : ℝ},
      0 < B r → 0 < δ → δ ≤ 1 / 2 → B r * δ ≤ 2 → 0 < τ → τ ≤ 1 →
      (#(tupleTorusFinset G d q β B δ) : ℝ) ≤
        C_sh * τ ^ (-(n : ℝ)) *
          (#(tupleTorusFinset G d q β (Function.update B r (τ * B r)) (τ * δ)) : ℝ))
    {X θ η c₀ M_pos : ℝ} (hX : 1 ≤ X) (hθ0 : 0 < θ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 - θ) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hM_pos : 0 < M_pos)
    {q H₁ H₂ M : ℕ} (hH₁_ge1 : 1 ≤ H₁) (h2H₁_ge : X ^ (1 - θ) ≤ 2 * (H₁ : ℝ))
    (hH₁_le : (H₁ : ℝ) ≤ X ^ (1 - θ))
    (hH₂_ge : X ≤ (H₂ : ℝ)) (hH₂_le : (H₂ : ℝ) ≤ 3 * X) (hM_ge : 3 * X ≤ (M : ℝ))
    (β : UnitAddCircle)
    (hshrunk_le : (#(shrunkTorusFinset G d q β (c₀ * X ^ η)
      (X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ))) : ℝ) ≤
      M_pos * (c₀ * X ^ η) ^ (n * (d - 2))) :
    (#(tupleTorusFinset G d q β (fun i ↦ if i.val = 0 then 2 * (H₁ : ℝ) else (H₂ : ℝ))
      (1 / (M : ℝ))) : ℝ) ≤
      C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (3 * X) ^ (n * (d - 2)) *
        (c₀ * X ^ η) ^ (-(n : ℝ)) * M_pos := by
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hM_pos' : 0 < (M : ℝ) := by linarith
  have hH₂_pos : 0 < (H₂ : ℝ) := lt_of_lt_of_le hXpos hH₂_ge
  let B₀ : Fin (d - 1) → ℝ := fun i ↦ if i.val = 0 then 2 * (H₁ : ℝ) else (H₂ : ℝ)
  let H_tgt : ℝ := c₀ * X ^ η
  let δ_tgt : ℝ := X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)
  have hH_tgt_pos : 0 < H_tgt := by positivity
  let τ₀ : ℝ := H_tgt / (2 * (H₁ : ℝ))
  let τ₂ : ℝ := H_tgt / (H₂ : ℝ)
  have hτ₀_pos : 0 < τ₀ := by positivity
  have hτ₀_le1 : τ₀ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : H_tgt ≤ (1 / 4) * X ^ (1 - θ) := by
      have hpow : X ^ η ≤ X ^ (1 - θ) := Real.rpow_le_rpow_of_exponent_le hX hη1
      dsimp [H_tgt]; nlinarith
    linarith
  have hτ₂_pos : 0 < τ₂ := by positivity
  have hτ₂_le1 : τ₂ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : H_tgt ≤ (1 / 4) * X := by
      have hpow : X ^ η ≤ X := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hX (by linarith : η ≤ 1)
      dsimp [H_tgt]; nlinarith
    linarith
  have hτ₂_le_rpow : τ₂ ≤ c₀ * X ^ (η - 1) := by
    dsimp [τ₂, H_tgt]
    calc c₀ * X ^ η / (H₂ : ℝ) ≤ c₀ * X ^ η / X :=
          div_le_div_of_nonneg_left (by positivity) hXpos hH₂_ge
      _ = c₀ * X ^ (η - 1) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hXpos.ne']
  let i0 : Fin (d - 1) := ⟨0, by omega⟩
  have hB₀_0 : B₀ i0 = 2 * (H₁ : ℝ) := by simp [B₀, i0]
  have hδ₀_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hδ₀_le : (1 : ℝ) / (M : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div hM_pos' (by norm_num)]; linarith
  have hB₀δ₀ : B₀ i0 * (1 / (M : ℝ)) ≤ 2 := by
    rw [hB₀_0, mul_one_div, div_le_iff₀ hM_pos']
    have hX1θ_le : X ^ (1 - θ) ≤ X := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hX (by linarith : 1 - θ ≤ 1)
    linarith
  have hsh0 :=
    hshrink q β B₀ i0 (hB₀_0 ▸ by positivity) hδ₀_pos hδ₀_le hB₀δ₀ hτ₀_pos hτ₀_le1
  let B_step : ℕ → Fin (d - 1) → ℝ := fun m i ↦ if i.val ≤ m then H_tgt else (H₂ : ℝ)
  let δ_step : ℕ → ℝ := fun m ↦ (τ₀ * (1 / (M : ℝ))) * τ₂ ^ m
  have hB_upd0 : Function.update B₀ i0 (τ₀ * B₀ i0) = B_step 0 := by
    ext i
    by_cases hi0 : i = i0
    · subst hi0
      simp only [Function.update_self, B₀, B_step, i0, le_refl, ↓reduceIte, τ₀]
      field_simp [(by positivity : (2 * (H₁ : ℝ)) ≠ 0)]
    · have hne : i.val ≠ 0 := fun hc ↦ hi0 (Fin.ext hc)
      have hnotle : ¬ i.val ≤ 0 := by omega
      simp only [Function.update_of_ne hi0, B₀, B_step, hne, hnotle, ↓reduceIte]
  rw [hB_upd0] at hsh0
  have hδ_bound : ∀ m : ℕ, δ_step m ≤
      (c₀ ^ (m + 1) / 3) * X ^ (-((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ) := by
    intro m
    induction m with
    | zero =>
      dsimp [δ_step, τ₀, H_tgt]
      rw [pow_zero, mul_one, pow_one, mul_one_div, div_div]
      have hden : 3 * X ^ ((2 : ℝ) - θ) ≤ 2 * (H₁ : ℝ) * (M : ℝ) := by
        calc 3 * X ^ ((2 : ℝ) - θ) = X ^ (1 - θ) * (3 * X) := by
              have : X ^ (1 - θ) * X = X ^ ((2 : ℝ) - θ) := by
                conv_lhs => arg 2; rw [← Real.rpow_one X]
                rw [← Real.rpow_add hXpos]; congr 1; ring
              linarith
          _ ≤ 2 * (H₁ : ℝ) * (M : ℝ) :=
              mul_le_mul h2H₁_ge hM_ge (by linarith) (by positivity)
      calc c₀ * X ^ η / (2 * (H₁ : ℝ) * (M : ℝ)) ≤
            c₀ * X ^ η / (3 * X ^ ((2 : ℝ) - θ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (c₀ / 3) * X ^ (-((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * η + θ) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hXpos.le]
            have hexp : X ^ η * X ^ (-((2 : ℝ) - θ)) =
                X ^ (-((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * η + θ) := by
              rw [← Real.rpow_add hXpos]; congr 1; norm_num; ring
            calc c₀ * X ^ η * (3⁻¹ * X ^ (-((2 : ℝ) - θ)))
                = (c₀ / 3) * (X ^ η * X ^ (-((2 : ℝ) - θ))) := by ring
              _ = (c₀ / 3) * X ^ (-((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * η + θ) := by rw [hexp]
    | succ m ih =>
      have hstep_eq : δ_step (m + 1) = δ_step m * τ₂ := by
        dsimp [δ_step]; rw [pow_succ]; ring
      rw [hstep_eq]
      calc δ_step m * τ₂ ≤ ((c₀ ^ (m + 1) / 3) *
            X ^ (-((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ)) * (c₀ * X ^ (η - 1)) :=
          mul_le_mul ih hτ₂_le_rpow hτ₂_pos.le (by positivity)
        _ = (c₀ ^ (m + 2) / 3) *
              X ^ (-((m + 3 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) * η + θ) := by
          have hexp :
              X ^ (-((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ) * X ^ (η - 1) =
              X ^ (-((m + 3 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) * η + θ) := by
            rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
          rw [pow_succ]
          calc (c₀ ^ (m + 1) / 3) *
                X ^ (-((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ) *
                (c₀ * X ^ (η - 1))
              = (c₀ ^ (m + 1) * c₀ / 3) *
                  (X ^ (-((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ) *
                    X ^ (η - 1)) := by ring
            _ = (c₀ ^ (m + 1) * c₀ / 3) *
                  X ^ (-((m + 3 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) * η + θ) := by rw [hexp]
  have hsh_iter : ∀ m : ℕ, m ≤ d - 2 →
      (#(tupleTorusFinset G d q β (B_step 0) (δ_step 0)) : ℝ) ≤
        (C_sh * τ₂ ^ (-(n : ℝ))) ^ m *
          (#(tupleTorusFinset G d q β (B_step m) (δ_step m)) : ℝ) := by
    intro m
    induction m with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      let r : Fin (d - 1) := ⟨m + 1, by omega⟩
      have hBr : B_step m r = (H₂ : ℝ) := by
        simp only [B_step, r, show ¬ m + 1 ≤ m by omega, ↓reduceIte]
      have hδm_pos : 0 < δ_step m := by dsimp [δ_step]; positivity
      have hexp_le : -((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ ≤ -1 := by
        have h1 : ((m + 1 : ℕ) : ℝ) * η ≤ ((m + 1 : ℕ) : ℝ) * (1 - θ) :=
          mul_le_mul_of_nonneg_left hη1 (Nat.cast_nonneg _)
        have h2 : (0 : ℝ) ≤ (m : ℝ) * θ := mul_nonneg (Nat.cast_nonneg m) hθ0.le
        push_cast at h1 ⊢
        linarith
      have hc₀_pow : c₀ ^ (m + 1) ≤ c₀ := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hc₀_pos.le (pow_le_one₀ hc₀_pos.le (by linarith))
      have hδm_le_X : δ_step m ≤ (c₀ / 3) * X ^ (-(1 : ℝ)) := by
        refine (hδ_bound m).trans ?_
        have h1 : X ^ (-((m + 2 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) * η + θ) ≤
            X ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX hexp_le
        exact mul_le_mul (div_le_div_of_nonneg_right hc₀_pow (by norm_num)) h1
          (by positivity) (by positivity)
      have hXinv_le1 : X ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hX
      have hδm_le_half : δ_step m ≤ 1 / 2 := by
        have hc3 : (c₀ / 3) * X ^ (-(1 : ℝ)) ≤ c₀ / 3 :=
          mul_le_of_le_one_right (by linarith) hXinv_le1
        linarith
      have hBδm : B_step m r * δ_step m ≤ 2 := by
        rw [hBr]
        calc (H₂ : ℝ) * δ_step m ≤ (3 * X) * ((c₀ / 3) * X ^ (-(1 : ℝ))) :=
              mul_le_mul hH₂_le hδm_le_X hδm_pos.le (by linarith)
          _ = c₀ * (X * X⁻¹) := by rw [Real.rpow_neg_one]; ring
          _ = c₀ := by rw [mul_inv_cancel₀ hXpos.ne', mul_one]
          _ ≤ 2 := by linarith
      have hstep := hshrink q β (B_step m) r (hBr ▸ by positivity) hδm_pos hδm_le_half
        hBδm hτ₂_pos hτ₂_le1
      have hB_next : Function.update (B_step m) r (τ₂ * B_step m r) = B_step (m + 1) := by
        ext i
        by_cases hir : i = r
        · subst hir
          simp only [Function.update_self, B_step, r, le_refl, ↓reduceIte, τ₂]
          have hnot : ¬ m + 1 ≤ m := by omega
          simp only [hnot, ↓reduceIte]
          field_simp [(by positivity : (H₂ : ℝ) ≠ 0)]
        · have hne : i.val ≠ m + 1 := fun hc ↦ hir (Fin.ext hc)
          have hiff : i.val ≤ m ↔ i.val ≤ m + 1 := by omega
          simp only [Function.update_of_ne hir, B_step, hiff]
      have hδ_next : τ₂ * δ_step m = δ_step (m + 1) := by
        dsimp [δ_step]; rw [pow_succ]; ring
      rw [hB_next, hδ_next] at hstep
      calc (#(tupleTorusFinset G d q β (B_step 0) (δ_step 0)) : ℝ)
          ≤ (C_sh * τ₂ ^ (-(n : ℝ))) ^ m *
              (#(tupleTorusFinset G d q β (B_step m) (δ_step m)) : ℝ) := ihm
        _ ≤ (C_sh * τ₂ ^ (-(n : ℝ))) ^ m *
              ((C_sh * τ₂ ^ (-(n : ℝ))) *
                (#(tupleTorusFinset G d q β (B_step (m + 1)) (δ_step (m + 1))) : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (C_sh * τ₂ ^ (-(n : ℝ))) ^ (m + 1) *
              (#(tupleTorusFinset G d q β (B_step (m + 1)) (δ_step (m + 1))) : ℝ) := by
            rw [pow_succ]; ring
  have hsh_all := hsh_iter (d - 2) le_rfl
  have hB_end : B_step (d - 2) = fun _ ↦ H_tgt := by
    ext i; simp only [B_step, show i.val ≤ d - 2 by omega, ↓reduceIte]
  have hδ_end : δ_step (d - 2) ≤ δ_tgt := by
    refine (hδ_bound (d - 2)).trans ?_
    have hd2_2 : (d - 2) + 2 = d := by omega
    have hd2_1 : (d - 2) + 1 = d - 1 := by omega
    rw [hd2_2, hd2_1]
    have hc1 : c₀ ^ (d - 1) / 3 ≤ 1 := by
      have : c₀ ^ (d - 1) ≤ 1 := pow_le_one₀ hc₀_pos.le (by linarith)
      linarith
    exact mul_le_of_le_one_left (by positivity) hc1
  have hcard_end : (#(tupleTorusFinset G d q β (B_step (d - 2)) (δ_step (d - 2))) : ℝ) ≤
      (#(shrunkTorusFinset G d q β H_tgt δ_tgt) : ℝ) := by
    rw [hB_end, ← tupleTorusFinset_const]
    exact Nat.cast_le.mpr (card_le_card (tupleTorusFinset_mono_delta hδ_end))
  have hτ₀_inv : τ₀ ^ (-(n : ℝ)) = (2 * (H₁ : ℝ)) ^ n * H_tgt ^ (-(n : ℝ)) := by
    dsimp [τ₀]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, div_eq_mul_inv,
      ← Real.rpow_natCast H_tgt n, ← Real.rpow_neg hH_tgt_pos.le]
  have hτ₂_inv : (τ₂ ^ (-(n : ℝ))) ^ (d - 2) =
      (H₂ : ℝ) ^ (n * (d - 2)) * H_tgt ^ (-((n * (d - 2) : ℕ) : ℝ)) := by
    dsimp [τ₂]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, div_pow, ← pow_mul,
      ← pow_mul, div_eq_mul_inv, ← Real.rpow_natCast H_tgt (n * (d - 2)),
      ← Real.rpow_neg hH_tgt_pos.le]
  have hstep1 : (#(tupleTorusFinset G d q β B₀ (1 / (M : ℝ))) : ℝ) ≤
      (C_sh * τ₀ ^ (-(n : ℝ))) * (C_sh * τ₂ ^ (-(n : ℝ))) ^ (d - 2) *
        (M_pos * H_tgt ^ (n * (d - 2))) := by
    have h0 : δ_step 0 = τ₀ * (1 / (M : ℝ)) := by simp [δ_step]
    calc (#(tupleTorusFinset G d q β B₀ (1 / (M : ℝ))) : ℝ)
        ≤ (C_sh * τ₀ ^ (-(n : ℝ))) *
            (#(tupleTorusFinset G d q β (B_step 0) (δ_step 0)) : ℝ) := by
          simpa only [h0] using hsh0
      _ ≤ (C_sh * τ₀ ^ (-(n : ℝ))) *
            ((C_sh * τ₂ ^ (-(n : ℝ))) ^ (d - 2) *
              (#(tupleTorusFinset G d q β (B_step (d - 2)) (δ_step (d - 2))) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsh_all (by positivity)
      _ ≤ (C_sh * τ₀ ^ (-(n : ℝ))) *
            ((C_sh * τ₂ ^ (-(n : ℝ))) ^ (d - 2) *
              (#(shrunkTorusFinset G d q β H_tgt δ_tgt) : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcard_end (by positivity)) (by positivity)
      _ ≤ (C_sh * τ₀ ^ (-(n : ℝ))) *
            ((C_sh * τ₂ ^ (-(n : ℝ))) ^ (d - 2) * (M_pos * H_tgt ^ (n * (d - 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hshrunk_le (by positivity)) (by positivity)
      _ = (C_sh * τ₀ ^ (-(n : ℝ))) * (C_sh * τ₂ ^ (-(n : ℝ))) ^ (d - 2) *
            (M_pos * H_tgt ^ (n * (d - 2))) := by ring
  refine hstep1.trans ?_
  rw [mul_pow, hτ₀_inv, hτ₂_inv, mul_pow (2 : ℝ) (H₁ : ℝ) n]
  have hCsh_pow : C_sh * C_sh ^ (d - 2) = C_sh ^ (d - 1) := by
    rw [← pow_succ', show (d - 2) + 1 = d - 1 by omega]
  have hH_can : H_tgt ^ (-((n * (d - 2) : ℕ) : ℝ)) * H_tgt ^ (n * (d - 2)) = 1 := by
    rw [← Real.rpow_natCast H_tgt (n * (d - 2)), ← Real.rpow_add hH_tgt_pos,
      neg_add_cancel, Real.rpow_zero]
  have hH₂_pow : (H₂ : ℝ) ^ (n * (d - 2)) ≤ (3 * X) ^ (n * (d - 2)) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hH₂_le _
  calc C_sh * ((2 : ℝ) ^ n * (H₁ : ℝ) ^ n * H_tgt ^ (-(n : ℝ))) *
        (C_sh ^ (d - 2) * ((H₂ : ℝ) ^ (n * (d - 2)) *
          H_tgt ^ (-((n * (d - 2) : ℕ) : ℝ)))) *
        (M_pos * H_tgt ^ (n * (d - 2)))
      = (C_sh * C_sh ^ (d - 2)) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (H₂ : ℝ) ^ (n * (d - 2)) *
          H_tgt ^ (-(n : ℝ)) * M_pos *
          (H_tgt ^ (-((n * (d - 2) : ℕ) : ℝ)) * H_tgt ^ (n * (d - 2))) := by ring
    _ = C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (H₂ : ℝ) ^ (n * (d - 2)) *
          H_tgt ^ (-(n : ℝ)) * M_pos := by rw [hCsh_pow, hH_can, mul_one]
    _ ≤ C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (3 * X) ^ (n * (d - 2)) *
          H_tgt ^ (-(n : ℝ)) * M_pos :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hH₂_pow (by positivity)) (by positivity))
          hM_pos.le

/-- **Main Weyl-differencing and torus-shrinking dichotomy**:
for `1 ≤ n`, `2 ≤ d < k`, homogeneous forms `F` of degree `k` and `G` of degree `d`,
`κ, ε > 0`, `0 < c₀ ≤ 1 / 4`, `(2 : ℝ)^(d - 1) * κ < n`, and any threshold `M_sing : ℝ`,
there exists `C > 0` such that on every admissible minor-arc input, either
`‖pairBoxExpSum F G A B α‖ ≤ C * X ^ (n - κ * η + ε)` OR `1 ≤ c₀ * X ^ η` and the shrunk torus
count exceeds `M_sing * (c₀ * X ^ η) ^ (n * (d - 2))`. -/
theorem exists_pairBoxExpSum_le_or_shrunkTorusFinset_ge
    {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k) (hG : G.IsHomogeneous d)
    {κ ε c₀ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 4)
    (hn_gt : (2 : ℝ) ^ (d - 1) * κ < (n : ℝ)) (M_sing : ℝ) :
    ∃ C > 0, ∀ {X θ η : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 → 0 < η → η ≤ 1 - θ →
      ∀ (A B : Fin n → ℤ), (∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) →
      ∀ {a : ℤ} {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ θ →
      ∀ (α : UnitAddCircle × UnitAddCircle),
        ‖α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤
          (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) →
        ‖CircleMethod.pairBoxExpSum F G A B α‖ ≤ C * X ^ ((n : ℝ) - κ * η + ε) ∨
          (1 ≤ c₀ * X ^ η ∧
            M_sing * (c₀ * X ^ η) ^ (n * (d - 2)) <
              (#(shrunkTorusFinset G d q α.2 (c₀ * X ^ η)
                (X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ))) : ℝ)) := by
  let K : ℕ := 2 ^ (d - 1)
  have hK_pos : 0 < K := pow_pos (by norm_num) (d - 1)
  obtain ⟨C_weyl, hC_weyl_pos, hweyl_iter⟩ := norm_sum_intBox_pow_weyl_iter (n := n) (d - 2)
  obtain ⟨C_abel, hC_abel_pos, habel⟩ := norm_innerSum_le_prod_expSumCap hn hd hdk hF hG
  obtain ⟨C_sh, hC_sh_pos, hshrink⟩ := card_tupleTorusFinset_le_shrink_slot hd hG
  obtain ⟨C_log, hC_log_pos, hlog⟩ :=
    exists_one_add_log_pow_le_rpow n (show 0 < (K : ℝ) * ε by positivity)
  let C_triv : ℝ := (3 : ℝ) ^ n * c₀ ^ (-κ)
  let M_pos : ℝ := max 1 M_sing
  have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_pow : ℝ :=
    C_weyl * C_abel * (40 : ℝ) ^ n * C_log *
      (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * c₀ ^ (-(n : ℝ)) * M_pos)
  have hC_pow_pos : 0 < C_pow := by positivity
  let C_main : ℝ := C_pow ^ (((K : ℝ))⁻¹)
  let C_final : ℝ := max C_triv C_main
  refine ⟨C_final, lt_of_lt_of_le (by positivity : 0 < C_triv) (le_max_left _ _), ?_⟩
  intro X θ η hX hθ0 hθ1 hη0 hη1 A B hAB a q hq hqX α hα1
  have hXpos : 0 < X := by linarith
  by_cases hH_small : c₀ * X ^ η < 1
  · left
    have hXη_lt : X ^ η < c₀⁻¹ := by
      have := mul_lt_mul_of_pos_left hH_small (inv_pos.mpr hc₀_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul, mul_one] at this
    have hXκη_le : X ^ (κ * η) ≤ c₀ ^ (-κ) := by
      rw [mul_comm κ η, Real.rpow_mul hXpos.le, Real.rpow_neg hc₀_pos.le,
        ← Real.inv_rpow hc₀_pos.le]
      exact Real.rpow_le_rpow (by positivity) hXη_lt.le hκ.le
    have hcard : ‖CircleMethod.pairBoxExpSum F G A B α‖ ≤ (3 * X) ^ n := by
      refine (CircleMethod.norm_pairBoxExpSum_le_card F G A B α).trans ?_
      have hc := CircleMethod.card_intBoxFinset_le (by linarith) hAB
      refine (Nat.cast_le.mpr hc).trans ?_
      rw [Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
      have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
      push_cast; linarith
    have hXε : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
    calc
      ‖CircleMethod.pairBoxExpSum F G A B α‖ ≤ (3 * X) ^ n := hcard
      _ = (3 : ℝ) ^ n * X ^ (κ * η) * X ^ ((n : ℝ) - κ * η) := by
          rw [mul_pow, ← Real.rpow_natCast X n, mul_assoc, ← Real.rpow_add hXpos]
          congr 2; ring
      _ ≤ (3 : ℝ) ^ n * c₀ ^ (-κ) * X ^ ((n : ℝ) - κ * η) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hXκη_le (by positivity)) (by positivity)
      _ = C_triv * X ^ ((n : ℝ) - κ * η) := by dsimp [C_triv]
      _ ≤ C_triv * (X ^ ((n : ℝ) - κ * η) * X ^ ε) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hXε) (by positivity)
      _ = C_triv * X ^ ((n : ℝ) - κ * η + ε) := by
          rw [← Real.rpow_add hXpos]
      _ ≤ C_final * X ^ ((n : ℝ) - κ * η + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hH_ge1 : 1 ≤ c₀ * X ^ η := not_lt.mp hH_small
    let H_tgt : ℝ := c₀ * X ^ η
    let δ_tgt : ℝ := X ^ (-(d : ℝ) + ((d - 1 : ℕ) : ℝ) * η + θ)
    by_cases hbig : M_sing * H_tgt ^ (n * (d - 2)) <
        (#(shrunkTorusFinset G d q α.2 H_tgt δ_tgt) : ℝ)
    · exact Or.inr ⟨hH_ge1, hbig⟩
    · left
      have hshrunk_le : (#(shrunkTorusFinset G d q α.2 H_tgt δ_tgt) : ℝ) ≤
          M_pos * H_tgt ^ (n * (d - 2)) := by
        have hle := not_lt.mp hbig
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      let H₁ : ℕ := ⌊X ^ (1 - θ)⌋₊
      let H₂ : ℕ := 2 * ⌊X⌋₊ + 1
      let M : ℕ := ⌈3 * X⌉₊
      have hX1θ_ge1 : 1 ≤ X ^ (1 - θ) := Real.one_le_rpow hX (by linarith)
      have hH₁_ge1 : 1 ≤ H₁ := Nat.le_floor (by simpa using hX1θ_ge1)
      have hH₁_le : (H₁ : ℝ) ≤ X ^ (1 - θ) := Nat.floor_le (by positivity)
      have h2H₁_ge : X ^ (1 - θ) ≤ 2 * (H₁ : ℝ) := by
        have hlt := Nat.lt_floor_add_one (X ^ (1 - θ))
        have h1 : (1 : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hH₁_ge1
        dsimp [H₁]; linarith
      have hqH₁_le : (q : ℝ) * (H₁ : ℝ) ≤ X := by
        calc (q : ℝ) * (H₁ : ℝ) ≤ X ^ θ * X ^ (1 - θ) :=
              mul_le_mul hqX hH₁_le (Nat.cast_nonneg _) (by positivity)
          _ = X := by rw [← Real.rpow_add hXpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
      have hH₂_ge : X ≤ (H₂ : ℝ) := by
        have hlt := Nat.lt_floor_add_one X
        dsimp [H₂]; push_cast; linarith
      have hH₂_le : (H₂ : ℝ) ≤ 3 * X := by
        have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
        dsimp [H₂]; push_cast; linarith
      have hM_ge : 3 * X ≤ (M : ℝ) := Nat.le_ceil (3 * X)
      have hM_pos' : (0 : ℝ) < (M : ℝ) := by linarith
      have hH_tgt_pos : 0 < H_tgt := by positivity
      obtain ⟨γ, hγ, _⟩ := exists_real_lift_unitAddCircle α.2
      -- Step 1: Asymmetric Weyl differencing.
      let φ : (Fin n → ℤ) → UnitAddCircle :=
        fun y ↦ MvPolynomial.eval y F • α.1 + MvPolynomial.eval y G • α.2
      have hweyl_pow := hweyl_iter hX hAB hH₁_ge1 hqH₁_le φ
      have hd2_1 : (d - 2) + 1 = d - 1 := by omega
      have hpow_eq : 2 ^ ((d - 2) + 1) = K := by dsimp [K]; rw [hd2_1]
      have hexp_eq : n * (2 ^ ((d - 2) + 1) - ((d - 2) + 1)) = n * (K - (d - 1)) := by
        rw [hpow_eq, hd2_1]
      rw [hexp_eq, hpow_eq] at hweyl_pow
      -- Step 2: Phase removal on each inner sum.
      let e_fin : Fin (d - 1) ≃ Fin ((d - 2) + 1) := finCongr (show d - 1 = (d - 2) + 1 by omega)
      have hinner_le : ∀ h ∈ weylDiffBox (n := n) H₁ H₂ (d - 2),
          ‖∑ x ∈ CircleMethod.intBoxFinset n
              (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
            UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ ≤
          C_abel * ∏ j : Fin n, Real.expSumCap (3 * X)
            ((q : ℝ) *
              (fwdDiffList (List.ofFn (h ∘ e_fin) ++ [Pi.single j 1])
                (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) := fun h hh ↦ by
        have hperm1 := weylScaledList_perm q h
        have hlist_eq : (List.ofFn fun i : Fin ((d - 2) + 1) ↦
            if i.val = 0 then (q : ℤ) • h i else h i) = List.ofFn (scaledTuple q (h ∘ e_fin)) := by
          refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
          simp only [List.getElem_ofFn, scaledTuple_apply, Function.comp_apply, e_fin,
            finCongr_apply, Fin.cast_mk]
        have hrew : ∀ x : Fin n → ℤ,
            fwdDiffList (weylScaledList q h) φ x =
              fwdDiffList (List.ofFn (scaledTuple q (h ∘ e_fin))) φ x := fun x ↦ by
          rw [fwdDiffList_perm hperm1, hlist_eq]
        simp_rw [hrew]
        refine habel hX hθ0 hθ1 (iterBox_bounds hAB _) hq hqX α γ hγ hα1 (h ∘ e_fin) ?_
        intro i b
        have hhi := (mem_weylDiffBox.mp hh) (e_fin i) b
        by_cases hi0 : i.val = 0
        · have he0 : (e_fin i).val = 0 := by simpa [e_fin] using hi0
          simp only [he0, ↓reduceIte, mem_Ioo] at hhi
          simp only [hi0, ↓reduceIte, Function.comp_apply]
          have habs : |(h (e_fin i) b : ℝ)| < (H₁ : ℝ) :=
            abs_lt.mpr ⟨by exact_mod_cast hhi.1, by exact_mod_cast hhi.2⟩
          exact habs.le.trans hH₁_le
        · have he0 : (e_fin i).val ≠ 0 := by simpa [e_fin] using hi0
          simp only [he0, ↓reduceIte, mem_Ioo] at hhi
          simp only [hi0, ↓reduceIte, Function.comp_apply]
          have habs : |(h (e_fin i) b : ℝ)| < (H₂ : ℝ) :=
            abs_lt.mpr ⟨by exact_mod_cast hhi.1, by exact_mod_cast hhi.2⟩
          exact habs.le.trans hH₂_le
      -- Step 3: Torus box-covering in slot 0.
      let B₀ : Fin (d - 1) → ℝ := fun i ↦ if i.val = 0 then 2 * (H₁ : ℝ) else (H₂ : ℝ)
      have hcov := sum_weylDiffBox_prod_expSumCap_le hd hG hX (H₁ := H₁) q α.2 γ hγ
      -- Step 4: Iterated symmetric-matrix shrinking over all `d - 1` slots.
      have hshrink_total : (#(tupleTorusFinset G d q α.2 B₀ (1 / (M : ℝ))) : ℝ) ≤
          C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (3 * X) ^ (n * (d - 2)) *
            H_tgt ^ (-(n : ℝ)) * M_pos :=
        card_tupleTorusFinset_B0_le hd hC_sh_pos hshrink hX hθ0 hη0 hη1 hc₀_pos hc₀_le hM_pos
          hH₁_ge1 h2H₁_ge hH₁_le hH₂_ge hH₂_le hM_ge α.2 hshrunk_le
      have hH_tgt_neg : H_tgt ^ (-(n : ℝ)) ≤ c₀ ^ (-(n : ℝ)) * X ^ (-((K : ℝ) * κ * η)) := by
        dsimp [H_tgt]
        rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul hXpos.le]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Real.rpow_le_rpow_of_exponent_le hX ?_
        have : (K : ℝ) * κ < (n : ℝ) := by simpa [K] using hn_gt
        nlinarith
      have hlog_bd := hlog hX
      have hweyl_sum_le :
          ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (d - 2),
            ‖∑ x ∈ CircleMethod.intBoxFinset n
                (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
              UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ ≤
          C_abel * ((40 * X * (1 + Real.log X)) ^ n *
            (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (3 * X) ^ (n * (d - 2)) *
              H_tgt ^ (-(n : ℝ)) * M_pos)) := by
        calc
          ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (d - 2),
              ‖∑ x ∈ CircleMethod.intBoxFinset n
                  (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
                UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ ≤
              ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (d - 2),
                C_abel * ∏ j : Fin n, Real.expSumCap (3 * X)
                  ((q : ℝ) *
                    (fwdDiffList (List.ofFn (h ∘ e_fin) ++ [Pi.single j 1])
                      (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) := sum_le_sum hinner_le
          _ = C_abel * ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (d - 2),
                ∏ j : Fin n, Real.expSumCap (3 * X)
                  ((q : ℝ) *
                    (fwdDiffList (List.ofFn (h ∘ e_fin) ++ [Pi.single j 1])
                      (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) := by rw [← mul_sum]
          _ ≤ C_abel * ((40 * X * (1 + Real.log X)) ^ n *
                (#(tupleTorusFinset G d q α.2 B₀ (1 / (M : ℝ))) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcov hC_abel_pos.le
          _ ≤ C_abel * ((40 * X * (1 + Real.log X)) ^ n *
                (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (3 * X) ^ (n * (d - 2)) *
                  H_tgt ^ (-(n : ℝ)) * M_pos)) :=
              have h1log : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hshrink_total (by positivity)) hC_abel_pos.le
      have hH₁n_pos : 0 < (H₁ : ℝ) ^ n := by positivity
      have hX_total_pow :
          X ^ (n * (K - (d - 1))) * X ^ n * X ^ (n * (d - 2)) = X ^ ((K : ℝ) * (n : ℝ)) := by
        rw [← pow_add, ← pow_add, ← Real.rpow_natCast]
        congr 1
        have hKge : d - 1 ≤ K := by
          have := Nat.lt_two_pow_self (n := d - 1); omega
        have heq : n * (K - (d - 1)) + n + n * (d - 2) = K * n := by
          zify [hKge, show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
        rw [heq, Nat.cast_mul]
      have hnorm_pow_le : ‖CircleMethod.pairBoxExpSum F G A B α‖ ^ K ≤
          C_pow * X ^ ((K : ℝ) * ((n : ℝ) - κ * η + ε)) := by
        rw [CircleMethod.pairBoxExpSum_def]
        refine hweyl_pow.trans ?_
        have h1 := mul_le_mul_of_nonneg_left hweyl_sum_le
          (show 0 ≤ C_weyl * X ^ (n * (K - (d - 1))) * ((H₁ : ℝ) ^ n)⁻¹ by positivity)
        refine h1.trans ?_
        have h2 : C_weyl * X ^ (n * (K - (d - 1))) * ((H₁ : ℝ) ^ n)⁻¹ *
              (C_abel * ((40 * X * (1 + Real.log X)) ^ n *
                (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n * (3 * X) ^ (n * (d - 2)) *
                  H_tgt ^ (-(n : ℝ)) * M_pos))) =
            C_weyl * C_abel * (40 : ℝ) ^ n * (1 + Real.log X) ^ n *
              (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) *
              H_tgt ^ (-(n : ℝ)) * X ^ ((K : ℝ) * (n : ℝ)) := by
          rw [mul_pow (40 * X), mul_pow (40 : ℝ) X, mul_pow (3 : ℝ) X, ← hX_total_pow]
          have hcan : ((H₁ : ℝ) ^ n)⁻¹ * (H₁ : ℝ) ^ n = 1 := inv_mul_cancel₀ hH₁n_pos.ne'
          calc C_weyl * X ^ (n * (K - (d - 1))) * ((H₁ : ℝ) ^ n)⁻¹ *
                (C_abel * ((40 : ℝ) ^ n * X ^ n * (1 + Real.log X) ^ n *
                  (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (H₁ : ℝ) ^ n *
                    ((3 : ℝ) ^ (n * (d - 2)) * X ^ (n * (d - 2))) *
                    H_tgt ^ (-(n : ℝ)) * M_pos)))
              = C_weyl * C_abel * (40 : ℝ) ^ n * (1 + Real.log X) ^ n *
                  (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) *
                  H_tgt ^ (-(n : ℝ)) *
                  (X ^ (n * (K - (d - 1))) * X ^ n * X ^ (n * (d - 2))) *
                  (((H₁ : ℝ) ^ n)⁻¹ * (H₁ : ℝ) ^ n) := by ring
            _ = _ := by rw [hcan, mul_one]
        rw [h2]
        have h3 : C_weyl * C_abel * (40 : ℝ) ^ n * (1 + Real.log X) ^ n *
              (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) *
              H_tgt ^ (-(n : ℝ)) * X ^ ((K : ℝ) * (n : ℝ)) ≤
            C_weyl * C_abel * (40 : ℝ) ^ n * (C_log * X ^ ((K : ℝ) * ε)) *
              (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) *
              (c₀ ^ (-(n : ℝ)) * X ^ (-((K : ℝ) * κ * η))) * X ^ ((K : ℝ) * (n : ℝ)) := by
          have ha : C_weyl * C_abel * (40 : ℝ) ^ n * (1 + Real.log X) ^ n ≤
              C_weyl * C_abel * (40 : ℝ) ^ n * (C_log * X ^ ((K : ℝ) * ε)) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
          have hb : C_weyl * C_abel * (40 : ℝ) ^ n * (1 + Real.log X) ^ n *
                (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) ≤
              C_weyl * C_abel * (40 : ℝ) ^ n * (C_log * X ^ ((K : ℝ) * ε)) *
                (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) :=
            mul_le_mul_of_nonneg_right ha (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hb hH_tgt_neg (by positivity) (by positivity)) (by positivity)
        refine h3.trans_eq ?_
        have hX_comb :
            X ^ ((K : ℝ) * ε) * X ^ (-((K : ℝ) * κ * η)) * X ^ ((K : ℝ) * (n : ℝ)) =
            X ^ ((K : ℝ) * ((n : ℝ) - κ * η + ε)) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
        dsimp [C_pow]
        calc C_weyl * C_abel * (40 : ℝ) ^ n * (C_log * X ^ ((K : ℝ) * ε)) *
              (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * M_pos) *
              (c₀ ^ (-(n : ℝ)) * X ^ (-((K : ℝ) * κ * η))) * X ^ ((K : ℝ) * (n : ℝ))
            = C_weyl * C_abel * (40 : ℝ) ^ n * C_log *
                (C_sh ^ (d - 1) * (2 : ℝ) ^ n * (3 : ℝ) ^ (n * (d - 2)) * c₀ ^ (-(n : ℝ)) *
                  M_pos) *
                (X ^ ((K : ℝ) * ε) * X ^ (-((K : ℝ) * κ * η)) * X ^ ((K : ℝ) * (n : ℝ))) := by
              ring
          _ = _ := by rw [hX_comb]
      have hfinal : ‖CircleMethod.pairBoxExpSum F G A B α‖ ≤
          C_main * X ^ ((n : ℝ) - κ * η + ε) := by
        have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        have hrhs_pow : (C_main * X ^ ((n : ℝ) - κ * η + ε)) ^ K =
            C_pow * X ^ ((K : ℝ) * ((n : ℝ) - κ * η + ε)) := by
          rw [mul_pow, ← Real.rpow_natCast C_main K, ← Real.rpow_natCast (X ^ _) K,
            ← Real.rpow_mul hC_pow_pos.le, inv_mul_cancel₀ hK_ne, Real.rpow_one,
            ← Real.rpow_mul hXpos.le, mul_comm ((n : ℝ) - κ * η + ε) (K : ℝ)]
        rw [← hrhs_pow] at hnorm_pow_le
        exact le_of_pow_le_pow_left₀ hK_pos.ne' (by positivity) hnorm_pow_le
      exact hfinal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Assembly

end PaperLib.NumberTheory.Analytic.DifferingDegreeForms
