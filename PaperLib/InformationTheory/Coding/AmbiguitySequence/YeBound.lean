module

public import PaperLib.InformationTheory.Coding.AmbiguitySequence.Basic

/-!
# Ye–Zhou–Liu–Fan–Lei–Tang Lower Bounds for Periodic and Aperiodic LAZ Sets

Welch trace inequality for finite complex vector families and its application to the periodic and
aperiodic Ye–Zhou–Liu–Fan–Lei–Tang lower bounds on low-ambiguity-zone (LAZ) sequence sets,
optimality-factor lower bounds, zero-ambiguity threshold characterizations, strict dimensional-gap
comparisons, and tightness and separation witnesses, formalized under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.mercedesSeq`, `PaperLib.InformationTheory.mercedesFinset`:
  three-element Mercedes-Benz sequence family in `ℂ²` achieving exact Welch tightness.

## Main results

* `PaperLib.InformationTheory.sum_sq_norm_inner_ge`,
  `PaperLib.InformationTheory.card_sq_mul_sq_le_card_mul_sum_sq_norm_inner`: Welch trace
  inequality for finite complex vector families and its equal-norm specialization.
* `PaperLib.InformationTheory.periodicYeBound_eq_zero_of_le`,
  `PaperLib.InformationTheory.periodicYeBound_eq_zero_iff`,
  `PaperLib.InformationTheory.aperiodicYeBound_eq_zero_of_le`,
  `PaperLib.InformationTheory.aperiodicYeBound_eq_zero_iff`,
  `PaperLib.InformationTheory.aperiodicYeBound_lt_periodicYeBound`: exact zero-ambiguity thresholds
  and strict dimensional-gap comparison between the periodic and aperiodic Ye bounds.
* `PaperLib.InformationTheory.periodicYeBound_le_periodicMaxAF`,
  `PaperLib.InformationTheory.periodicYeBound_le_of_isPeriodicLAZ`,
  `PaperLib.InformationTheory.one_le_periodicOptimalityFactor_of_isPeriodicLAZ`: periodic
  Ye–Zhou–Liu–Fan–Lei–Tang bound and optimality factor `≥ 1`.
* `PaperLib.InformationTheory.aperiodicYeBound_le_aperiodicMaxAF`,
  `PaperLib.InformationTheory.aperiodicYeBound_le_of_isAperiodicLAZ`,
  `PaperLib.InformationTheory.one_le_aperiodicOptimalityFactor_of_isAperiodicLAZ`: aperiodic
  Ye–Zhou–Liu–Fan–Lei–Tang bound and optimality factor `≥ 1`.
* `PaperLib.InformationTheory.isPeriodicLAZ_mercedesFinset`,
  `PaperLib.InformationTheory.isAperiodicLAZ_mercedesFinset`,
  `PaperLib.InformationTheory.periodicOptimalityFactor_mercedesFinset`,
  `PaperLib.InformationTheory.aperiodicOptimalityFactor_mercedesFinset`,
  `PaperLib.InformationTheory.not_isPeriodicLAZ_two_two_one_one`,
  `PaperLib.InformationTheory.aperiodicOptimalityFactor_two_two_two_one`,
  `PaperLib.InformationTheory.periodicYeBound_two_three_two_one`,
  `PaperLib.InformationTheory.aperiodicYeBound_two_three_two_one`,
  `PaperLib.InformationTheory.exists_isPeriodicLAZ_one_two_two_one_zero`: unconditional tightness
  and separation witnesses.

## References

* L. R. Welch, *Lower bounds on the maximum cross correlation of signals (Corresp.)*, IEEE
  Transactions on Information Theory (1974), doi:10.1109/tit.1974.1055219.
* Z. Ye, Z. Zhou, P. Fan, Z. Liu, X. Lei, and X. Tang, *Low Ambiguity Zone: Theoretical Bounds and
  Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems*, IEEE Journal
  on Selected Areas in Communications (2022), doi:10.1109/jsac.2022.3155510.
-/

public section

open scoped ComplexConjugate

namespace PaperLib.InformationTheory

/-! ### Welch Trace Inequality -/

section WelchTrace

/-- **Welch trace inequality** for a finite family of complex vectors `w : ι → Fin D → ℂ`:
`(∑ i, ∑ r, ‖w i r‖ ^ 2) ^ 2 ≤ D * ∑ i, ∑ j, ‖∑ r, w i r * star (w j r)‖ ^ 2`. -/
theorem sum_sq_norm_inner_ge {ι : Type*} [Fintype ι] {D : ℕ} (w : ι → Fin D → ℂ) :
    (∑ i : ι, ∑ r : Fin D, ‖w i r‖ ^ 2) ^ 2 ≤
      (D : ℝ) * ∑ i : ι, ∑ j : ι, ‖∑ r : Fin D, w i r * star (w j r)‖ ^ 2 := by
  let H : Fin D → Fin D → ℂ := fun r s ↦ ∑ i : ι, w i r * star (w i s)
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z := fun z ↦ by
    rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htrace_eq :
      ∑ i : ι, ∑ j : ι, ‖∑ r : Fin D, w i r * star (w j r)‖ ^ 2 =
        ∑ r : Fin D, ∑ s : Fin D, ‖H r s‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    push_cast
    simp_rw [hnorm_sq]
    have hlhs :
        ∑ i : ι, ∑ j : ι,
            (∑ r : Fin D, w i r * star (w j r)) * star (∑ s : Fin D, w i s * star (w j s)) =
          ∑ r : Fin D, ∑ s : Fin D, ∑ i : ι, ∑ j : ι,
            (w i r * star (w i s)) * (w j s * star (w j r)) := by
      calc
        ∑ i : ι, ∑ j : ι,
            (∑ r : Fin D, w i r * star (w j r)) * star (∑ s : Fin D, w i s * star (w j s))
        = ∑ i : ι, ∑ j : ι, ∑ r : Fin D, ∑ s : Fin D,
            (w i r * star (w i s)) * (w j s * star (w j r)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [star_mul, star_star]; ring
        _ = ∑ i : ι, ∑ r : Fin D, ∑ j : ι, ∑ s : Fin D,
              (w i r * star (w i s)) * (w j s * star (w j r)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : Fin D, ∑ i : ι, ∑ j : ι, ∑ s : Fin D,
              (w i r * star (w i s)) * (w j s * star (w j r)) := Finset.sum_comm
        _ = ∑ r : Fin D, ∑ s : Fin D, ∑ i : ι, ∑ j : ι,
              (w i r * star (w i s)) * (w j s * star (w j r)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            trans ∑ i : ι, ∑ s : Fin D, ∑ j : ι, (w i r * star (w i s)) * (w j s * star (w j r))
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
    have hrhs :
        ∑ r : Fin D, ∑ s : Fin D, H r s * star (H r s) =
          ∑ r : Fin D, ∑ s : Fin D, ∑ i : ι, ∑ j : ι,
            (w i r * star (w i s)) * (w j s * star (w j r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [H, star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_mul, star_star]
    exact hlhs.trans hrhs.symm
  have hdiag : ∀ r : Fin D, ‖H r r‖ ^ 2 = (∑ i : ι, ‖w i r‖ ^ 2) ^ 2 := fun r ↦ by
    have hHrr : H r r = ((∑ i : ι, ‖w i r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [H, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ ↦ (hnorm_sq (w i r)).symm
    rw [hHrr, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hdiag_le :
      ∑ r : Fin D, (∑ i : ι, ‖w i r‖ ^ 2) ^ 2 ≤
        ∑ i : ι, ∑ j : ι, ‖∑ r : Fin D, w i r * star (w j r)‖ ^ 2 := by
    rw [htrace_eq]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [← hdiag r]
    exact Finset.single_le_sum (f := fun s ↦ ‖H r s‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ r)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin D ↦ (1 : ℝ))
    (fun r ↦ ∑ i : ι, ‖w i r‖ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [Finset.sum_comm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg D))

/-- Equal-norm specialization of `sum_sq_norm_inner_ge` when each vector has squared Euclidean
norm `c`. -/
theorem card_sq_mul_sq_le_card_mul_sum_sq_norm_inner {ι : Type*} [Fintype ι] {D : ℕ} {c : ℝ}
    (w : ι → Fin D → ℂ) (hw : ∀ i, ∑ r : Fin D, ‖w i r‖ ^ 2 = c) :
    (Fintype.card ι : ℝ) ^ 2 * c ^ 2 ≤
      (D : ℝ) * ∑ i : ι, ∑ j : ι, ‖∑ r : Fin D, w i r * star (w j r)‖ ^ 2 := by
  have h := sum_sq_norm_inner_ge w
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow] at h
  exact h

end WelchTrace

/-! ### Zero-Ambiguity Thresholds and Strict Comparison -/

section YeThresholds

/-- The periodic Ye bound vanishes whenever `0 < N`, `1 ≤ M * Zx`, and `M * Zx * Zy ≤ N`. -/
theorem periodicYeBound_eq_zero_of_le {M N Zx Zy : ℕ} (hN : 0 < N) (hMZ : 1 ≤ M * Zx)
    (hle : M * Zx * Zy ≤ N) : periodicYeBound M N Zx Zy = 0 := by
  rw [periodicYeBound_def]
  rcases eq_or_lt_of_le hMZ with heq | hlt
  · have hMZ0 : (M : ℝ) * Zx - 1 = 0 := by
      have : ((M * Zx : ℕ) : ℝ) = 1 := by exact_mod_cast heq.symm
      push_cast at this; linarith
    simp [hMZ0]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hnum : (M : ℝ) * Zx * Zy / N - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hN_pos]; exact_mod_cast hle
    have hden : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hlt
    rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), mul_zero]

/-- For `0 < N` and `1 < M * Zx`, `periodicYeBound M N Zx Zy = 0` holds if and only if
`M * Zx * Zy ≤ N`. -/
theorem periodicYeBound_eq_zero_iff {M N Zx Zy : ℕ} (hN : 0 < N) (hMZ : 1 < M * Zx) :
    periodicYeBound M N Zx Zy = 0 ↔ M * Zx * Zy ≤ N := by
  refine ⟨fun h0 ↦ ?_, periodicYeBound_eq_zero_of_le hN hMZ.le⟩
  by_contra hgt
  exact (periodicYeBound_pos hN hMZ (Nat.lt_of_not_ge hgt)).ne' h0

/-- The aperiodic Ye bound vanishes whenever `0 < N`, `0 < Zx`, `1 ≤ M * Zx`, and
`M * Zx * Zy ≤ N + Zx - 1`. -/
theorem aperiodicYeBound_eq_zero_of_le {M N Zx Zy : ℕ} (hN : 0 < N) (hZx : 0 < Zx)
    (hMZ : 1 ≤ M * Zx) (hle : M * Zx * Zy ≤ N + Zx - 1) :
    aperiodicYeBound M N Zx Zy = 0 := by
  rw [aperiodicYeBound_def]
  rcases eq_or_lt_of_le hMZ with heq | hlt
  · have hMZ0 : (M : ℝ) * Zx - 1 = 0 := by
      have : ((M * Zx : ℕ) : ℝ) = 1 := by exact_mod_cast heq.symm
      push_cast at this; linarith
    simp [hMZ0]
  · have hD_pos : (0 : ℝ) < (N : ℝ) + Zx - 1 := by
      have h1 : (1 : ℝ) ≤ (N + Zx - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N + Zx - 1)
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1; linarith
    have hnum : (M : ℝ) * Zx * Zy - N - Zx + 1 ≤ 0 := by
      have hle' : (M : ℝ) * Zx * Zy ≤ ((N + Zx - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hle'; linarith
    have hden : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hlt
    rw [Real.sqrt_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hD_pos hden).le), mul_zero]

/-- For `0 < N`, `0 < Zx`, and `1 < M * Zx`, `aperiodicYeBound M N Zx Zy = 0` holds if and only
if `M * Zx * Zy ≤ N + Zx - 1`. -/
theorem aperiodicYeBound_eq_zero_iff {M N Zx Zy : ℕ} (hN : 0 < N) (hZx : 0 < Zx)
    (hMZ : 1 < M * Zx) : aperiodicYeBound M N Zx Zy = 0 ↔ M * Zx * Zy ≤ N + Zx - 1 := by
  refine ⟨fun h0 ↦ ?_, aperiodicYeBound_eq_zero_of_le hN hZx hMZ.le⟩
  by_contra hgt
  exact (aperiodicYeBound_pos hN hZx hMZ (Nat.lt_of_not_ge hgt)).ne' h0

/-- Strict dimensional-gap comparison: when `0 < N`, `1 < Zx`, `1 < M * Zx`, and
`N < M * Zx * Zy`, the aperiodic Ye bound is strictly smaller than the periodic Ye bound. -/
theorem aperiodicYeBound_lt_periodicYeBound {M N Zx Zy : ℕ} (hN : 0 < N) (hZx : 1 < Zx)
    (hMZ : 1 < M * Zx) (hgt : N < M * Zx * Zy) :
    aperiodicYeBound M N Zx Zy < periodicYeBound M N Zx Zy := by
  have hper_pos : 0 < periodicYeBound M N Zx Zy := periodicYeBound_pos hN hMZ hgt
  rcases le_or_gt (M * Zx * Zy) (N + Zx - 1) with hle | hgt_aper
  · rwa [aperiodicYeBound_eq_zero_of_le hN (lt_trans Nat.zero_lt_one hZx) hMZ.le hle]
  · have hZy : 0 < Zy := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgt; omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hZy_pos : (0 : ℝ) < Zy := Nat.cast_pos.mpr hZy
    have hN_lt_D : (N : ℝ) < (N : ℝ) + Zx - 1 := by
      have hZx1 : (1 : ℝ) < Zx := by exact_mod_cast hZx
      linarith
    have hD_pos : (0 : ℝ) < (N : ℝ) + Zx - 1 := hN_pos.trans hN_lt_D
    have hMZ_pos : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hMZ
    have hMZZ_pos : (0 : ℝ) < (M : ℝ) * Zx * Zy := by exact_mod_cast (lt_trans hN hgt)
    have hrad_lt :
        ((M : ℝ) * Zx * Zy - N - Zx + 1) / (((N : ℝ) + Zx - 1) * ((M : ℝ) * Zx - 1)) <
          ((M : ℝ) * Zx * Zy / N - 1) / ((M : ℝ) * Zx - 1) := by
      have hrw :
          ((M : ℝ) * Zx * Zy - N - Zx + 1) / (((N : ℝ) + Zx - 1) * ((M : ℝ) * Zx - 1)) =
            ((M : ℝ) * Zx * Zy / ((N : ℝ) + Zx - 1) - 1) / ((M : ℝ) * Zx - 1) := by
        field_simp [hD_pos.ne', hMZ_pos.ne']; ring
      rw [hrw]
      refine div_lt_div_of_pos_right ?_ hMZ_pos
      rw [sub_lt_sub_iff_right]
      exact div_lt_div_of_pos_left hMZZ_pos hN_pos hN_lt_D
    rw [aperiodicYeBound_def, periodicYeBound_def]
    refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ hrad_lt)
      (div_pos hN_pos (Real.sqrt_pos.mpr hZy_pos))
    have hgt' : ((N + Zx - 1 : ℕ) : ℝ) < (M : ℝ) * Zx * Zy := by exact_mod_cast hgt_aper
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hgt'
    exact div_nonneg (by linarith) (mul_pos hD_pos hMZ_pos).le

end YeThresholds

/-! ### Private Reduction Helpers for Periodic and Aperiodic Ye Bounds -/

section YeHelpers

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x : ℂ) = (ZMod.stdAddChar (-x) : ℂ) := by
  rw [Complex.star_def, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]

private lemma stdAddChar_phase_diff {N : ℕ} [NeZero N] (v v' t : ℤ) :
    (ZMod.stdAddChar ((v * t : ℤ) : ZMod N) : ℂ) *
        star (ZMod.stdAddChar ((v' * t : ℤ) : ZMod N) : ℂ) =
      (ZMod.stdAddChar (((v - v') * t : ℤ) : ZMod N) : ℂ) := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul]; congr 1; push_cast; ring

private lemma norm_stdAddChar_eq_one {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma sum_sq_norm_bound_prod {α : Type*} [Fintype α] {K Zy N : ℕ}
    (hcard : Fintype.card α = K) (hK : 1 < K) (θ : ℝ) (f : α × Fin Zy → α × Fin Zy → ℝ)
    (hdiag : ∀ i, f i i ≤ (N : ℝ) ^ 2)
    (hsame : ∀ i j, i ≠ j → i.1 = j.1 → f i j ≤ 0)
    (hdiff : ∀ i j, i.1 ≠ j.1 → f i j ≤ θ ^ 2) :
    ∑ i : α × Fin Zy, ∑ j : α × Fin Zy, f i j ≤
      (K * Zy : ℝ) * (N : ℝ) ^ 2 + (K : ℝ) * ((K : ℝ) - 1) * (Zy : ℝ) ^ 2 * θ ^ 2 := by
  classical
  have hpt : ∀ i j : α × Fin Zy,
      f i j ≤ (if i = j then (N : ℝ) ^ 2 else 0) + (if i.1 ≠ j.1 then θ ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero]; exact hdiag i
    · by_cases hfst : i.1 = j.1
      · simp only [hij, ↓reduceIte, hfst, ne_eq, not_true_eq_false, add_zero]
        exact hsame i j hij hfst
      · simp only [hij, ↓reduceIte, ne_eq, hfst, not_false_eq_true, zero_add]
        exact hdiff i j hfst
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j).trans ?_
  simp_rw [Finset.sum_add_distrib]
  have hcard_prod : (Fintype.card (α × Fin Zy) : ℝ) = K * Zy := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard, Nat.cast_mul]
  have hsum_diag :
      ∑ i : α × Fin Zy, ∑ j : α × Fin Zy, (if i = j then (N : ℝ) ^ 2 else 0) =
        (K * Zy : ℝ) * (N : ℝ) ^ 2 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [hcard_prod]
  have hsum_off :
      ∑ i : α × Fin Zy, ∑ j : α × Fin Zy, (if i.1 ≠ j.1 then θ ^ 2 else 0) =
        (K : ℝ) * ((K : ℝ) - 1) * (Zy : ℝ) ^ 2 * θ ^ 2 := by
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ p : α, (∑ q : α, (if p ≠ q then (1 : ℝ) else 0)) = (K : ℝ) - 1 := fun p ↦ by
      have hsub : (Finset.univ.filter fun q : α ↦ p ≠ q) = Finset.univ.erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ne_comm
      rw [← Finset.sum_filter, hsub, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hcard,
        Nat.cast_sub (Nat.one_le_of_lt hK), Nat.cast_one]
    calc
      ∑ p : α, ∑ _v : Fin Zy, ∑ q : α, ∑ _v' : Fin Zy, (if p ≠ q then θ ^ 2 else 0)
        = ∑ p : α, ∑ _v : Fin Zy, ∑ q : α, (Zy : ℝ) * (if p ≠ q then θ ^ 2 else 0) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ p : α, (Zy : ℝ) * ((Zy : ℝ) * θ ^ 2 * ∑ q : α, (if p ≠ q then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, mul_assoc (Zy : ℝ) (θ ^ 2)]
          congr 1; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs <;> ring
      _ = ∑ _p : α, (Zy : ℝ) ^ 2 * ((K : ℝ) - 1) * θ ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hinner p]; ring
      _ = (K : ℝ) * ((K : ℝ) - 1) * (Zy : ℝ) ^ 2 * θ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring
  rw [hsum_diag, hsum_off]

private lemma yeBound_af_sum_le {N M Zx Zy : ℕ} {S : Finset (Fin N → ℂ)}
    (hcard : S.card = M) (hunim : ∀ a ∈ S, IsUnimodularSeq a) (hyN : Zy ≤ N) (hMZ : 1 < M * Zx)
    (af : (Fin N → ℂ) → (Fin N → ℂ) → ℤ → ℤ → ℂ) (d : Fin Zx → Fin Zx → ℤ)
    (hd_self : ∀ τ, d τ τ = 0) (hd_ne : ∀ τ τ', τ ≠ τ' → d τ τ' ≠ 0)
    (hd_mem : ∀ τ τ' : Fin Zx, ∀ v v' : Fin Zy,
      (d τ τ', (v.1 : ℤ) - (v'.1 : ℤ)) ∈ lazRegion Zx Zy)
    (haf_zero : ∀ a, IsUnimodularSeq a → af a a 0 0 = N)
    (haf_v : ∀ a, IsUnimodularSeq a → ∀ v : ℤ, v ≠ 0 → |v| < N → af a a 0 v = 0) {θ : ℝ}
    (hauto : ∀ a ∈ S, ∀ p ∈ lazRegion Zx Zy, p ≠ (0, 0) → ‖af a a p.1 p.2‖ ≤ θ)
    (hcross : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p ∈ lazRegion Zx Zy, ‖af a b p.1 p.2‖ ≤ θ) :
    ∑ i : (↥S × Fin Zx) × Fin Zy, ∑ j : (↥S × Fin Zx) × Fin Zy,
        ‖af i.1.1.1 j.1.1.1 (d i.1.2 j.1.2) ((i.2.1 : ℤ) - (j.2.1 : ℤ))‖ ^ 2 ≤
      (M * Zx * Zy : ℝ) * (N : ℝ) ^ 2 +
        (M * Zx : ℝ) * ((M * Zx : ℝ) - 1) * (Zy : ℝ) ^ 2 * θ ^ 2 := by
  have hcard_α : Fintype.card (↥S × Fin Zx) = M * Zx := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcard]
  have hbound := sum_sq_norm_bound_prod hcard_α hMZ θ
    (fun i j : (↥S × Fin Zx) × Fin Zy ↦
      ‖af i.1.1.1 j.1.1.1 (d i.1.2 j.1.2) ((i.2.1 : ℤ) - (j.2.1 : ℤ))‖ ^ 2)
    (fun ⟨⟨a, τ⟩, v⟩ ↦ by
      rw [hd_self, sub_self, haf_zero a.1 (hunim a.1 a.2), Complex.norm_natCast])
    (fun ⟨⟨a, τ⟩, v⟩ ⟨⟨b, τ'⟩, v'⟩ hij hfst ↦ by
      have hab : a = b := Subtype.ext (congrArg (fun p : ↥S × Fin Zx ↦ p.1.1) hfst)
      have hτ : τ = τ' := congrArg Prod.snd hfst
      subst hab; subst hτ
      have hvne : v ≠ v' := fun hvv' ↦ hij (by rw [hvv'])
      have hvdiff0 : (v.1 : ℤ) - (v'.1 : ℤ) ≠ 0 := fun h0 ↦ hvne (Fin.ext (by omega))
      have hvdiffN : |(v.1 : ℤ) - (v'.1 : ℤ)| < N := by
        have hv1 : (v.1 : ℤ) < N := by exact_mod_cast lt_of_lt_of_le v.isLt hyN
        have hv2 : (v'.1 : ℤ) < N := by exact_mod_cast lt_of_lt_of_le v'.isLt hyN
        rw [abs_lt]; constructor <;> omega
      rw [hd_self, haf_v a.1 (hunim a.1 a.2) _ hvdiff0 hvdiffN, norm_zero]
      norm_num)
    (fun ⟨⟨a, τ⟩, v⟩ ⟨⟨b, τ'⟩, v'⟩ hfst ↦ by
      have hmem := hd_mem τ τ' v v'
      have hle : ‖af a.1 b.1 (d τ τ') ((v.1 : ℤ) - (v'.1 : ℤ))‖ ≤ θ := by
        by_cases hab : a.1 = b.1
        · have hτne : τ ≠ τ' := fun hτ ↦ hfst (Prod.ext (Subtype.ext hab) hτ)
          have hp0 : (d τ τ', (v.1 : ℤ) - (v'.1 : ℤ)) ≠ (0, 0) := fun h0 ↦
            hd_ne τ τ' hτne (congrArg Prod.fst h0)
          rw [hab]; exact hauto b.1 b.2 _ hmem hp0
        · exact hcross a.1 a.2 b.1 b.2 hab _ hmem
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2)
  simpa [Nat.cast_mul, mul_assoc] using hbound

private lemma yeBound_algebra_step {D M N Zx Zy : ℕ} {θ : ℝ} (hD : 0 < D) (hN : 0 < N)
    (hMZ : 1 < M * Zx) (hgt : D < M * Zx * Zy) (hθ : 0 ≤ θ)
    (hineq : (M * Zx * Zy : ℝ) ^ 2 * (N : ℝ) ^ 2 ≤
      (D : ℝ) * ((M * Zx * Zy : ℝ) * (N : ℝ) ^ 2 +
        (M * Zx : ℝ) * ((M * Zx : ℝ) - 1) * (Zy : ℝ) ^ 2 * θ ^ 2)) :
    (N : ℝ) / Real.sqrt Zy *
        Real.sqrt (((M : ℝ) * Zx * Zy - D) / ((D : ℝ) * ((M : ℝ) * Zx - 1))) ≤ θ := by
  have hZy : 0 < Zy := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgt; omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hZy_pos : (0 : ℝ) < Zy := Nat.cast_pos.mpr hZy
  have hK_pos : (0 : ℝ) < (M : ℝ) * Zx := by exact_mod_cast lt_trans Nat.zero_lt_one hMZ
  have hK1_pos : (0 : ℝ) < (M : ℝ) * Zx - 1 := by rw [sub_pos]; exact_mod_cast hMZ
  have hKY_pos : (0 : ℝ) < (M : ℝ) * Zx * Zy := mul_pos hK_pos hZy_pos
  have hmul :
      (M : ℝ) * Zx * Zy * (((M : ℝ) * Zx * Zy - D) * (N : ℝ) ^ 2) ≤
        (M : ℝ) * Zx * Zy * ((D : ℝ) * ((M : ℝ) * Zx - 1) * Zy * θ ^ 2) := by
    have _hineq' :
        ((M : ℝ) * Zx * Zy) ^ 2 * (N : ℝ) ^ 2 ≤
          (D : ℝ) * ((M : ℝ) * Zx * Zy * (N : ℝ) ^ 2 +
            (M : ℝ) * Zx * ((M : ℝ) * Zx - 1) * (Zy : ℝ) ^ 2 * θ ^ 2) := by
      simpa [Nat.cast_mul, mul_assoc] using hineq
    linarith
  have hcancel : ((M : ℝ) * Zx * Zy - D) * (N : ℝ) ^ 2 ≤
      (D : ℝ) * ((M : ℝ) * Zx - 1) * Zy * θ ^ 2 := le_of_mul_le_mul_left hmul hKY_pos
  have hsq_le :
      ((N : ℝ) ^ 2 / Zy) * (((M : ℝ) * Zx * Zy - D) / ((D : ℝ) * ((M : ℝ) * Zx - 1))) ≤
        θ ^ 2 := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hZy_pos (mul_pos hD_pos hK1_pos))]
    linarith
  have hsqrt_le := (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hθ)
  rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) hZy_pos.le),
    Real.sqrt_div (sq_nonneg _) Zy, Real.sqrt_sq hN_pos.le] at hsqrt_le
  exact hsqrt_le

end YeHelpers

/-! ### Periodic Ye–Zhou–Liu–Fan–Lei–Tang Bound -/

section PeriodicYeBound

private lemma inner_periodic_shift {N : ℕ} [NeZero N] (a b : Fin N → ℂ) (τ τ' v v' : ℤ) :
    ‖∑ t : Fin N,
        (a (cyclicShiftFin t τ) * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)) *
          star (b (cyclicShiftFin t τ') *
            (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ))‖ =
      ‖periodicAF a b (τ' - τ) (v - v')‖ := by
  have hsum :
      (∑ t : Fin N,
          (a (cyclicShiftFin t τ) * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)) *
            star (b (cyclicShiftFin t τ') *
              (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ))) =
        (ZMod.stdAddChar ((-((v - v') * τ) : ℤ) : ZMod N) : ℂ) *
          periodicAF a b (τ' - τ) (v - v') := by
    rw [periodicAF_def, Finset.mul_sum]
    refine Fintype.sum_equiv (cyclicShiftFinEquiv τ) _ _ fun t ↦ ?_
    simp only [cyclicShiftFinEquiv_apply, cyclicShiftFin_add, star_mul]
    rw [show τ + (τ' - τ) = τ' by ring]
    have hchar :
        (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
            star (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) =
          (ZMod.stdAddChar ((-((v - v') * τ) : ℤ) : ZMod N) : ℂ) *
            (ZMod.stdAddChar (((v - v') * ((cyclicShiftFin t τ).1 : ℤ) : ℤ) : ZMod N) : ℂ) := by
      rw [stdAddChar_phase_diff, ← AddChar.map_add_eq_mul]
      congr 1; simp only [Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast,
        natCast_cyclicShiftFin]; ring
    calc
      (a (cyclicShiftFin t τ) * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)) *
          (star (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
            star (b (cyclicShiftFin t τ')))
        = (a (cyclicShiftFin t τ) * star (b (cyclicShiftFin t τ'))) *
            ((ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
              star (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)) := by ring
      _ = (ZMod.stdAddChar ((-((v - v') * τ) : ℤ) : ZMod N) : ℂ) *
            (a (cyclicShiftFin t τ) * star (b (cyclicShiftFin t τ')) *
              (ZMod.stdAddChar (((v - v') * ((cyclicShiftFin t τ).1 : ℤ) : ℤ) : ZMod N) : ℂ)) := by
          rw [hchar]; ring
  rw [hsum, norm_mul, norm_stdAddChar_eq_one, one_mul]

/-- **Periodic Ye–Zhou–Liu–Fan–Lei–Tang lower bound**: for any `M`-element set `S` of
unimodular length-`N` sequences and rectangular region `(-Zx, Zx) × (-Zy, Zy)` with
`Zy ≤ N` and `1 < M * Zx`, `periodicYeBound M N Zx Zy ≤ periodicMaxAF S Zx Zy`. -/
theorem periodicYeBound_le_periodicMaxAF {N M Zx Zy : ℕ} [NeZero N] {S : Finset (Fin N → ℂ)}
    (hcard : S.card = M) (hunim : ∀ a ∈ S, IsUnimodularSeq a) (hyN : Zy ≤ N) (hMZ : 1 < M * Zx) :
    periodicYeBound M N Zx Zy ≤ periodicMaxAF S Zx Zy := by
  have hN : 0 < N := NeZero.pos N
  rcases le_or_gt (M * Zx * Zy) N with hle | hgt
  · rw [periodicYeBound_eq_zero_of_le hN hMZ.le hle]
    exact periodicMaxAF_nonneg S Zx Zy
  · let ι := (↥S × Fin Zx) × Fin Zy
    let w : ι → Fin N → ℂ := fun ⟨⟨a, τ⟩, v⟩ t ↦
      a.1 (cyclicShiftFin t (τ.1 : ℤ)) *
        (ZMod.stdAddChar (((v.1 : ℤ) * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
    have hnorm_w : ∀ i : ι, ∑ t : Fin N, ‖w i t‖ ^ 2 = (N : ℝ) := fun ⟨⟨a, τ⟩, v⟩ ↦ by
      have hterm : ∀ t : Fin N, ‖w ⟨⟨a, τ⟩, v⟩ t‖ ^ 2 = 1 := fun t ↦ by
        simp only [w, norm_mul, norm_stdAddChar_eq_one, mul_one]
        exact (hunim a.1 a.2).norm_sq_apply _
      simp [hterm]
    have hwelch := card_sq_mul_sq_le_card_mul_sum_sq_norm_inner w hnorm_w
    have hcard_ι : (Fintype.card ι : ℝ) = (M * Zx * Zy : ℕ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin, hcard, Nat.cast_mul, Nat.cast_mul]
    rw [hcard_ι, Nat.cast_mul, Nat.cast_mul] at hwelch
    have hsum_eq :
        ∑ i : ι, ∑ j : ι, ‖∑ t : Fin N, w i t * star (w j t)‖ ^ 2 =
          ∑ i : ι, ∑ j : ι,
            ‖periodicAF i.1.1.1 j.1.1.1 ((j.1.2.1 : ℤ) - (i.1.2.1 : ℤ))
              ((i.2.1 : ℤ) - (j.2.1 : ℤ))‖ ^ 2 :=
      Finset.sum_congr rfl fun ⟨⟨a, τ⟩, v⟩ _ ↦ Finset.sum_congr rfl fun ⟨⟨b, τ'⟩, v'⟩ _ ↦ by
        rw [inner_periodic_shift a.1 b.1 (τ.1 : ℤ) (τ'.1 : ℤ) (v.1 : ℤ) (v'.1 : ℤ)]
    let θ := periodicMaxAF S Zx Zy
    have hθ : 0 ≤ θ := periodicMaxAF_nonneg S Zx Zy
    have hmax := periodicMaxAF_le_iff.mp (le_rfl : θ ≤ θ)
    have hsum_bound := yeBound_af_sum_le hcard hunim hyN hMZ periodicAF
      (fun τ τ' : Fin Zx ↦ (τ'.1 : ℤ) - (τ.1 : ℤ))
      (fun _ ↦ sub_self _) (fun τ τ' hne h0 ↦ hne (Fin.ext (by omega)))
      (fun τ τ' v v' ↦ by
        rw [mem_lazRegion_iff]; have := τ.isLt; have := τ'.isLt; have := v.isLt; have := v'.isLt
        omega)
      (fun _ ha ↦ periodicAF_self_zero ha)
      (fun _ ha _ hv0 hvN ↦ periodicAF_self_zero_fst_of_abs_lt ha hv0 hvN)
      hmax.2.1 hmax.2.2
    rw [← hsum_eq] at hsum_bound
    have halg := yeBound_algebra_step hN hN hMZ hgt hθ
      (hwelch.trans (mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg N)))
    have hrw :
        ((M : ℝ) * Zx * Zy - N) / ((N : ℝ) * ((M : ℝ) * Zx - 1)) =
          ((M : ℝ) * Zx * Zy / N - 1) / ((M : ℝ) * Zx - 1) := by
      have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      have hMZ0 : (M : ℝ) * Zx - 1 ≠ 0 := by
        have h1 : (1 : ℝ) < (M : ℝ) * Zx := by exact_mod_cast hMZ
        linarith
      field_simp [hN0, hMZ0]
    rw [periodicYeBound_def, ← hrw]
    exact halg

/-- Any periodic `(M, N, (-Zx, Zx) × (-Zy, Zy), θ)`-LAZ sequence set with `1 < M * Zx` satisfies
`periodicYeBound M N Zx Zy ≤ θ`. -/
theorem periodicYeBound_le_of_isPeriodicLAZ {N M Zx Zy : ℕ} [NeZero N]
    {S : Finset (Fin N → ℂ)} {θ : ℝ} (hLAZ : IsPeriodicLAZ S M Zx Zy θ) (hMZ : 1 < M * Zx) :
    periodicYeBound M N Zx Zy ≤ θ := by
  rcases isPeriodicLAZ_iff.mp hLAZ with ⟨hcard, hunim, _, _, _, hyN, hmax⟩
  exact (periodicYeBound_le_periodicMaxAF hcard hunim hyN hMZ).trans hmax

/-- Whenever `1 < M * Zx` and `N < M * Zx * Zy`, every periodic
`(M, N, (-Zx, Zx) × (-Zy, Zy), θ)`-LAZ sequence set has periodic optimality factor at least `1`. -/
theorem one_le_periodicOptimalityFactor_of_isPeriodicLAZ {N M Zx Zy : ℕ} [NeZero N]
    {S : Finset (Fin N → ℂ)} {θ : ℝ} (hLAZ : IsPeriodicLAZ S M Zx Zy θ) (hMZ : 1 < M * Zx)
    (hgt : N < M * Zx * Zy) : 1 ≤ periodicOptimalityFactor M N Zx Zy θ :=
  (one_le_periodicOptimalityFactor_iff (periodicYeBound_pos (NeZero.pos N) hMZ hgt)).mpr
    (periodicYeBound_le_of_isPeriodicLAZ hLAZ hMZ)

end PeriodicYeBound

/-! ### Aperiodic Ye–Zhou–Liu–Fan–Lei–Tang Bound -/

section AperiodicYeBound

private lemma norm_sq_zeroPadded_shift {N Zx : ℕ} [NeZero N]
    (a : Fin N → ℂ) (ha : IsUnimodularSeq a) (τ : Fin Zx) (v : ℤ) :
    ∑ t : Fin (N + Zx - 1),
        ‖if h : τ.1 ≤ t.1 ∧ t.1 - τ.1 < N then
            a ⟨t.1 - τ.1, h.2⟩ * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
          else 0‖ ^ 2 = (N : ℝ) := by
  have hterm :
      ∑ t : Fin (N + Zx - 1),
          ‖if h : τ.1 ≤ t.1 ∧ t.1 - τ.1 < N then
              a ⟨t.1 - τ.1, h.2⟩ * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
            else 0‖ ^ 2 =
        ∑ _t ∈ Finset.univ.filter (fun t : Fin (N + Zx - 1) ↦ τ.1 ≤ t.1 ∧ t.1 - τ.1 < N),
          (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h
    · rw [norm_mul, mul_pow, norm_stdAddChar_eq_one, one_pow, mul_one, ha.norm_sq_apply]
    · simp
  rw [hterm]
  have hbij :
      ∑ _t ∈ Finset.univ.filter (fun t : Fin (N + Zx - 1) ↦ τ.1 ≤ t.1 ∧ t.1 - τ.1 < N), (1 : ℝ) =
        ∑ _u : Fin N, (1 : ℝ) := by
    refine Finset.sum_nbij' (fun t ↦ Fin.ofNat N (t.1 - τ.1))
      (fun u ↦ ⟨τ.1 + u.1, by have := τ.isLt; have := u.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; have := u.isLt; exact ⟨Nat.le_add_right _ _, by omega⟩⟩)
      (fun t ht ↦ by
        have hmem := (Finset.mem_filter.mp ht).2
        ext; simp [Nat.mod_eq_of_lt hmem.2, Nat.add_sub_of_le hmem.1])
      (fun u _ ↦ by ext; simp)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma inner_zeroPadded_shift {N Zx : ℕ} [NeZero N]
    (a b : Fin N → ℂ) (τ τ' : Fin Zx) (v v' : ℤ) :
    ‖∑ t : Fin (N + Zx - 1),
        (if h : τ.1 ≤ t.1 ∧ t.1 - τ.1 < N then
            a ⟨t.1 - τ.1, h.2⟩ * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
          else 0) *
          star (if h' : τ'.1 ≤ t.1 ∧ t.1 - τ'.1 < N then
            b ⟨t.1 - τ'.1, h'.2⟩ * (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
          else 0)‖ =
      ‖aperiodicAF a b ((τ.1 : ℤ) - (τ'.1 : ℤ)) (v - v')‖ := by
  let pD : Fin (N + Zx - 1) → Prop :=
    fun t ↦ (τ.1 ≤ t.1 ∧ t.1 - τ.1 < N) ∧ (τ'.1 ≤ t.1 ∧ t.1 - τ'.1 < N)
  let pN : Fin N → Prop :=
    fun u ↦ 0 ≤ (u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ)) ∧
      (u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ)) < N
  have hlhs_filter :
      (∑ t : Fin (N + Zx - 1),
          (if h : τ.1 ≤ t.1 ∧ t.1 - τ.1 < N then
              a ⟨t.1 - τ.1, h.2⟩ * (ZMod.stdAddChar ((v * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
            else 0) *
            star (if h' : τ'.1 ≤ t.1 ∧ t.1 - τ'.1 < N then
              b ⟨t.1 - τ'.1, h'.2⟩ * (ZMod.stdAddChar ((v' * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
            else 0)) =
        ∑ t ∈ Finset.univ.filter pD,
          a (Fin.ofNat N (t.1 - τ.1)) * star (b (Fin.ofNat N (t.1 - τ'.1))) *
            (ZMod.stdAddChar (((v - v') * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with h1 h2
    · have ha_idx : (⟨t.1 - τ.1, h1.2⟩ : Fin N) = Fin.ofNat N (t.1 - τ.1) := by
        ext; simp [Nat.mod_eq_of_lt h1.2]
      have hb_idx : (⟨t.1 - τ'.1, h2.2⟩ : Fin N) = Fin.ofNat N (t.1 - τ'.1) := by
        ext; simp [Nat.mod_eq_of_lt h2.2]
      rw [ha_idx, hb_idx, star_mul, mul_assoc (a _), ← mul_assoc (ZMod.stdAddChar _),
        stdAddChar_phase_diff, mul_comm (ZMod.stdAddChar _), ← mul_assoc]
    all_goals first | (exfalso; simp_all; done) | simp
  have hrhs_filter :
      (ZMod.stdAddChar (((v - v') * (τ.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
          aperiodicAF a b ((τ.1 : ℤ) - (τ'.1 : ℤ)) (v - v') =
        ∑ u ∈ Finset.univ.filter pN,
          a u * star (b (Fin.ofNat N (Int.natAbs ((u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ)))))) *
            (ZMod.stdAddChar (((v - v') * ((τ.1 : ℤ) + (u.1 : ℤ)) : ℤ) : ZMod N) : ℂ) := by
    rw [aperiodicAF_def, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with h1
    · have hu_lt : Int.natAbs ((u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ))) < N := by omega
      have hb_idx :
          (⟨Int.natAbs ((u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ))), by omega⟩ : Fin N) =
            Fin.ofNat N (Int.natAbs ((u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ)))) := by
        ext; simp [Nat.mod_eq_of_lt hu_lt]
      have hchar :
          (ZMod.stdAddChar (((v - v') * (τ.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
              (ZMod.stdAddChar (((v - v') * (u.1 : ℤ) : ℤ) : ZMod N) : ℂ) =
            (ZMod.stdAddChar (((v - v') * ((τ.1 : ℤ) + (u.1 : ℤ)) : ℤ) : ZMod N) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
      rw [hb_idx]
      calc
        (ZMod.stdAddChar (((v - v') * (τ.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
            (a u * star (b _) * (ZMod.stdAddChar (((v - v') * (u.1 : ℤ) : ℤ) : ZMod N) : ℂ))
          = a u * star (b _) *
              ((ZMod.stdAddChar (((v - v') * (τ.1 : ℤ) : ℤ) : ZMod N) : ℂ) *
                (ZMod.stdAddChar (((v - v') * (u.1 : ℤ) : ℤ) : ZMod N) : ℂ)) := by ring
        _ = _ := by rw [hchar]
    · rw [mul_zero]
  have heq :
      (∑ t ∈ Finset.univ.filter pD,
          a (Fin.ofNat N (t.1 - τ.1)) * star (b (Fin.ofNat N (t.1 - τ'.1))) *
            (ZMod.stdAddChar (((v - v') * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)) =
        ∑ u ∈ Finset.univ.filter pN,
          a u * star (b (Fin.ofNat N (Int.natAbs ((u.1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ)))))) *
            (ZMod.stdAddChar (((v - v') * ((τ.1 : ℤ) + (u.1 : ℤ)) : ℤ) : ZMod N) : ℂ) := by
    refine Finset.sum_nbij' (fun t ↦ Fin.ofNat N (t.1 - τ.1))
      (fun u ↦ ⟨τ.1 + u.1, by have := τ.isLt; have := u.isLt; omega⟩)
      (fun t ht ↦ by
        have hdt := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [pN]; rw [Fin.val_ofNat, Nat.mod_eq_of_lt hdt.1.2]; omega)
      (fun u hu ↦ by
        have hnu := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [pD]; have := u.isLt; omega)
      (fun t ht ↦ by
        have hdt := (Finset.mem_filter.mp ht).2
        ext; simp [Nat.mod_eq_of_lt hdt.1.2, Nat.add_sub_of_le hdt.1.1])
      (fun u _ ↦ by ext; simp)
      (fun t ht ↦ by
        have hdt := (Finset.mem_filter.mp ht).2
        have hval : (Fin.ofNat N (t.1 - τ.1)).1 = t.1 - τ.1 := by
          simp [Nat.mod_eq_of_lt hdt.1.2]
        have hnat : Int.natAbs (((Fin.ofNat N (t.1 - τ.1)).1 : ℤ) + ((τ.1 : ℤ) - (τ'.1 : ℤ))) =
            t.1 - τ'.1 := by
          rw [hval]; omega
        rw [hnat]
        congr 3
        congr 1
        rw [hval]
        omega)
  rw [hlhs_filter, heq, ← hrhs_filter, norm_mul, norm_stdAddChar_eq_one, one_mul]

/-- **Aperiodic Ye–Zhou–Liu–Fan–Lei–Tang lower bound**: for any `M`-element set `S` of
unimodular length-`N` sequences and rectangular region `(-Zx, Zx) × (-Zy, Zy)` with
`Zy ≤ N` and `1 < M * Zx`, `aperiodicYeBound M N Zx Zy ≤ aperiodicMaxAF S Zx Zy`. -/
theorem aperiodicYeBound_le_aperiodicMaxAF {N M Zx Zy : ℕ} [NeZero N] {S : Finset (Fin N → ℂ)}
    (hcard : S.card = M) (hunim : ∀ a ∈ S, IsUnimodularSeq a) (hyN : Zy ≤ N) (hMZ : 1 < M * Zx) :
    aperiodicYeBound M N Zx Zy ≤ aperiodicMaxAF S Zx Zy := by
  have hN : 0 < N := NeZero.pos N
  have hx0 : 0 < Zx := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hMZ
  rcases le_or_gt (M * Zx * Zy) (N + Zx - 1) with hle | hgt
  · rw [aperiodicYeBound_eq_zero_of_le hN hx0 hMZ.le hle]
    exact aperiodicMaxAF_nonneg S Zx Zy
  · let D := N + Zx - 1
    have hD : 0 < D := by omega
    let ι := (↥S × Fin Zx) × Fin Zy
    let w : ι → Fin D → ℂ := fun ⟨⟨a, τ⟩, v⟩ t ↦
      if h : τ.1 ≤ t.1 ∧ t.1 - τ.1 < N then
        a.1 ⟨t.1 - τ.1, h.2⟩ * (ZMod.stdAddChar (((v.1 : ℤ) * (t.1 : ℤ) : ℤ) : ZMod N) : ℂ)
      else 0
    have hnorm_w : ∀ i : ι, ∑ t : Fin D, ‖w i t‖ ^ 2 = (N : ℝ) := fun ⟨⟨a, τ⟩, v⟩ ↦
      norm_sq_zeroPadded_shift a.1 (hunim a.1 a.2) τ (v.1 : ℤ)
    have hwelch := card_sq_mul_sq_le_card_mul_sum_sq_norm_inner w hnorm_w
    have hcard_ι : (Fintype.card ι : ℝ) = (M * Zx * Zy : ℕ) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
        Fintype.card_fin, hcard, Nat.cast_mul, Nat.cast_mul]
    rw [hcard_ι, Nat.cast_mul, Nat.cast_mul] at hwelch
    have hsum_eq :
        ∑ i : ι, ∑ j : ι, ‖∑ t : Fin D, w i t * star (w j t)‖ ^ 2 =
          ∑ i : ι, ∑ j : ι,
            ‖aperiodicAF i.1.1.1 j.1.1.1 ((i.1.2.1 : ℤ) - (j.1.2.1 : ℤ))
              ((i.2.1 : ℤ) - (j.2.1 : ℤ))‖ ^ 2 :=
      Finset.sum_congr rfl fun ⟨⟨a, τ⟩, v⟩ _ ↦ Finset.sum_congr rfl fun ⟨⟨b, τ'⟩, v'⟩ _ ↦ by
        rw [inner_zeroPadded_shift a.1 b.1 τ τ' (v.1 : ℤ) (v'.1 : ℤ)]
    let θ := aperiodicMaxAF S Zx Zy
    have hθ : 0 ≤ θ := aperiodicMaxAF_nonneg S Zx Zy
    have hmax := aperiodicMaxAF_le_iff.mp (le_rfl : θ ≤ θ)
    have hsum_bound := yeBound_af_sum_le hcard hunim hyN hMZ aperiodicAF
      (fun τ τ' : Fin Zx ↦ (τ.1 : ℤ) - (τ'.1 : ℤ))
      (fun _ ↦ sub_self _) (fun τ τ' hne h0 ↦ hne (Fin.ext (by omega)))
      (fun τ τ' v v' ↦ by
        rw [mem_lazRegion_iff]; have := τ.isLt; have := τ'.isLt; have := v.isLt; have := v'.isLt
        omega)
      (fun _ ha ↦ aperiodicAF_self_zero ha)
      (fun _ ha _ hv0 hvN ↦ aperiodicAF_self_zero_fst_of_abs_lt ha hv0 hvN)
      hmax.2.1 hmax.2.2
    rw [← hsum_eq] at hsum_bound
    have halg := yeBound_algebra_step hD hN hMZ hgt hθ
      (hwelch.trans (mul_le_mul_of_nonneg_left hsum_bound (Nat.cast_nonneg D)))
    have hD_cast : (D : ℝ) = (N : ℝ) + Zx - 1 := by
      rw [show D = N + Zx - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hnum : (M : ℝ) * Zx * Zy - N - Zx + 1 = (M : ℝ) * Zx * Zy - D := by
      rw [hD_cast]; ring
    rw [aperiodicYeBound_def, hnum, ← hD_cast]
    exact halg

/-- Any aperiodic `(M, N, (-Zx, Zx) × (-Zy, Zy), θ)`-LAZ sequence set with `1 < M * Zx` satisfies
`aperiodicYeBound M N Zx Zy ≤ θ`. -/
theorem aperiodicYeBound_le_of_isAperiodicLAZ {N M Zx Zy : ℕ} [NeZero N]
    {S : Finset (Fin N → ℂ)} {θ : ℝ} (hLAZ : IsAperiodicLAZ S M Zx Zy θ) (hMZ : 1 < M * Zx) :
    aperiodicYeBound M N Zx Zy ≤ θ := by
  rcases isAperiodicLAZ_iff.mp hLAZ with ⟨hcard, hunim, _, _, _, hyN, hmax⟩
  exact (aperiodicYeBound_le_aperiodicMaxAF hcard hunim hyN hMZ).trans hmax

/-- Whenever `1 < M * Zx` and `N + Zx - 1 < M * Zx * Zy`, every aperiodic
`(M, N, (-Zx, Zx) × (-Zy, Zy), θ)`-LAZ sequence set has aperiodic optimality factor at least
`1`. -/
theorem one_le_aperiodicOptimalityFactor_of_isAperiodicLAZ {N M Zx Zy : ℕ} [NeZero N]
    {S : Finset (Fin N → ℂ)} {θ : ℝ} (hLAZ : IsAperiodicLAZ S M Zx Zy θ) (hMZ : 1 < M * Zx)
    (hgt : N + Zx - 1 < M * Zx * Zy) : 1 ≤ aperiodicOptimalityFactor M N Zx Zy θ :=
  (one_le_aperiodicOptimalityFactor_iff
    (aperiodicYeBound_pos (NeZero.pos N) (isAperiodicLAZ_iff.mp hLAZ).2.2.1 hMZ hgt)).mpr
    (aperiodicYeBound_le_of_isAperiodicLAZ hLAZ hMZ)

end AperiodicYeBound

/-! ### Tightness and Separation Witnesses -/

section YeWitnesses

private noncomputable def mercedesOmega : ℂ :=
  ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma mercedesOmega_norm : ‖mercedesOmega‖ = 1 := by
  have hsq : ‖mercedesOmega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, mercedesOmega]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero]
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; linarith
  nlinarith [norm_nonneg mercedesOmega]

private lemma mercedesOmega_sq :
    mercedesOmega ^ 2 = ((-1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [mercedesOmega, sq]
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, mul_zero, mul_one, sub_zero,
      zero_add, add_zero]
    ring_nf; linarith
  · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, mul_zero, mul_one, sub_zero,
      zero_add, add_zero]
    ring

private lemma mercedesOmega_star : star mercedesOmega = mercedesOmega ^ 2 := by
  rw [mercedesOmega_sq, mercedesOmega]; apply Complex.ext <;> simp

private lemma mercedesOmega_sq_star : star (mercedesOmega ^ 2) = mercedesOmega := by
  rw [← mercedesOmega_star, star_star]

private lemma mercedesOmega_sum : 1 + mercedesOmega + mercedesOmega ^ 2 = 0 := by
  rw [mercedesOmega_sq, mercedesOmega]
  apply Complex.ext
  · simp; norm_num
  · simp

private lemma mercedesOmega_ne_one : mercedesOmega ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; simp [mercedesOmega] at hre; norm_num at hre

private lemma mercedesOmega_sq_ne_one : mercedesOmega ^ 2 ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; simp [mercedesOmega_sq] at hre; norm_num at hre

private lemma mercedesOmega_ne_sq : mercedesOmega ≠ mercedesOmega ^ 2 := by
  intro h
  have him := congrArg Complex.im h
  have him1 : mercedesOmega.im = Real.sqrt 3 / 2 := by rw [mercedesOmega]; simp
  have him2 : (mercedesOmega ^ 2).im = -(Real.sqrt 3 / 2) := by rw [mercedesOmega_sq]; simp
  rw [him1, him2] at him
  have hsqrt : Real.sqrt 3 = 0 := by linarith
  exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne' hsqrt

/-- Three-element Mercedes-Benz family in `ℂ²` achieving exact Welch tightness (`ρ = 1`) on
`(-1, 1) × (-1, 1)`. -/
noncomputable def mercedesSeq : Fin 3 → Fin 2 → ℂ := fun (i : Fin 3) (t : Fin 2) ↦
  if t.1 = 0 then 1
  else if i = 0 then 1
  else if i = 1 then ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2

/-- Definitional expansion of `PaperLib.InformationTheory.mercedesSeq`. -/
theorem mercedesSeq_def :
    mercedesSeq = fun (i : Fin 3) (t : Fin 2) ↦
      if t.1 = 0 then 1
      else if i = 0 then 1
      else if i = 1 then ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
      else (((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by rfl

private lemma mercedesSeq_one_one : mercedesSeq 1 1 = mercedesOmega := by
  simp [mercedesSeq, mercedesOmega]

private lemma mercedesSeq_two_one : mercedesSeq 2 1 = mercedesOmega ^ 2 := by
  simp [mercedesSeq, mercedesOmega]

private lemma mercedesSeq_zero_one : mercedesSeq 0 1 = 1 := by simp [mercedesSeq]

/-- Injectivity of `PaperLib.InformationTheory.mercedesSeq`. -/
theorem mercedesSeq_injective : Function.Injective mercedesSeq := by
  intro i j hij
  have h1 := congrFun hij 1
  fin_cases i <;> fin_cases j <;> dsimp only at h1
  · rfl
  · exfalso; change mercedesSeq 0 1 = mercedesSeq 1 1 at h1
    rw [mercedesSeq_zero_one, mercedesSeq_one_one] at h1; exact mercedesOmega_ne_one.symm h1
  · exfalso; change mercedesSeq 0 1 = mercedesSeq 2 1 at h1
    rw [mercedesSeq_zero_one, mercedesSeq_two_one] at h1; exact mercedesOmega_sq_ne_one.symm h1
  · exfalso; change mercedesSeq 1 1 = mercedesSeq 0 1 at h1
    rw [mercedesSeq_one_one, mercedesSeq_zero_one] at h1; exact mercedesOmega_ne_one h1
  · rfl
  · exfalso; change mercedesSeq 1 1 = mercedesSeq 2 1 at h1
    rw [mercedesSeq_one_one, mercedesSeq_two_one] at h1; exact mercedesOmega_ne_sq h1
  · exfalso; change mercedesSeq 2 1 = mercedesSeq 0 1 at h1
    rw [mercedesSeq_two_one, mercedesSeq_zero_one] at h1; exact mercedesOmega_sq_ne_one h1
  · exfalso; change mercedesSeq 2 1 = mercedesSeq 1 1 at h1
    rw [mercedesSeq_two_one, mercedesSeq_one_one] at h1; exact mercedesOmega_ne_sq.symm h1
  · rfl

private lemma mercedesSeq_unimodular (i : Fin 3) : IsUnimodularSeq (mercedesSeq i) :=
  isUnimodularSeq_iff.mpr fun t ↦ by
    fin_cases i <;> fin_cases t
    · simp [mercedesSeq]
    · simp [mercedesSeq]
    · simp [mercedesSeq]
    · change ‖mercedesSeq 1 1‖ = 1; rw [mercedesSeq_one_one, mercedesOmega_norm]
    · simp [mercedesSeq]
    · change ‖mercedesSeq 2 1‖ = 1; rw [mercedesSeq_two_one, norm_pow, mercedesOmega_norm, one_pow]

/-- The three-element Mercedes-Benz sequence set in `ℂ²`. -/
noncomputable def mercedesFinset : Finset (Fin 2 → ℂ) :=
  Finset.univ.map ⟨mercedesSeq, mercedesSeq_injective⟩

/-- Definitional expansion of `PaperLib.InformationTheory.mercedesFinset`. -/
theorem mercedesFinset_def :
    mercedesFinset = Finset.univ.map ⟨mercedesSeq, mercedesSeq_injective⟩ := by rfl

private lemma norm_periodicAF_mercedesSeq {i j : Fin 3} (hij : i ≠ j) :
    ‖periodicAF (mercedesSeq i) (mercedesSeq j) 0 0‖ = 1 := by
  have ht0 : mercedesSeq 0 0 = 1 := by simp [mercedesSeq]
  have ht1 : mercedesSeq 1 0 = 1 := by simp [mercedesSeq]
  have ht2 : mercedesSeq 2 0 = 1 := by simp [mercedesSeq]
  have h01 : ‖periodicAF (mercedesSeq 0) (mercedesSeq 1) 0 0‖ = 1 := by
    rw [periodicAF_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, cyclicShiftFin_zero, zero_mul, Int.cast_zero,
      AddChar.map_zero_eq_one, mul_one]
    rw [ht0, ht1, mercedesSeq_zero_one, mercedesSeq_one_one, star_one, one_mul, one_mul,
      mercedesOmega_star]
    rw [show (1 : ℂ) + mercedesOmega ^ 2 = -mercedesOmega by linear_combination mercedesOmega_sum,
      norm_neg, mercedesOmega_norm]
  have h02 : ‖periodicAF (mercedesSeq 0) (mercedesSeq 2) 0 0‖ = 1 := by
    rw [periodicAF_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, cyclicShiftFin_zero, zero_mul, Int.cast_zero,
      AddChar.map_zero_eq_one, mul_one]
    rw [ht0, ht2, mercedesSeq_zero_one, mercedesSeq_two_one, star_one, one_mul, one_mul,
      mercedesOmega_sq_star]
    rw [show (1 : ℂ) + mercedesOmega = -(mercedesOmega ^ 2) by linear_combination mercedesOmega_sum,
      norm_neg, norm_pow, mercedesOmega_norm, one_pow]
  have h12 : ‖periodicAF (mercedesSeq 1) (mercedesSeq 2) 0 0‖ = 1 := by
    rw [periodicAF_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, cyclicShiftFin_zero, zero_mul, Int.cast_zero,
      AddChar.map_zero_eq_one, mul_one]
    rw [ht1, ht2, mercedesSeq_one_one, mercedesSeq_two_one, star_one, one_mul,
      mercedesOmega_sq_star]
    rw [show (1 : ℂ) + mercedesOmega * mercedesOmega = -mercedesOmega by
      rw [← sq]; linear_combination mercedesOmega_sum, norm_neg, mercedesOmega_norm]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · rw [← norm_periodicAF_neg, neg_zero]; exact h01
  · exact absurd rfl hij
  · exact h12
  · rw [← norm_periodicAF_neg, neg_zero]; exact h02
  · rw [← norm_periodicAF_neg, neg_zero]; exact h12
  · exact absurd rfl hij

/-- `mercedesFinset` is a periodic `(3, 2, (-1, 1) × (-1, 1), 1)`-LAZ sequence set. -/
theorem isPeriodicLAZ_mercedesFinset : IsPeriodicLAZ mercedesFinset 3 1 1 1 := by
  rw [mercedesFinset_def]
  refine isPeriodicLAZ_of_injective mercedesSeq_injective mercedesSeq_unimodular
    (by decide) (by decide) (by decide) (by decide) zero_le_one ?_ ?_
  · intro i p hp hp0
    rw [mem_lazRegion_iff] at hp; exact absurd (Prod.ext (by omega) (by omega)) hp0
  · intro i j hij p hp
    rw [mem_lazRegion_iff] at hp
    rw [show p = (0, 0) from Prod.ext (by omega) (by omega), norm_periodicAF_mercedesSeq hij]

/-- `mercedesFinset` is an aperiodic `(3, 2, (-1, 1) × (-1, 1), 1)`-LAZ sequence set. -/
theorem isAperiodicLAZ_mercedesFinset : IsAperiodicLAZ mercedesFinset 3 1 1 1 := by
  rw [mercedesFinset_def]
  refine isAperiodicLAZ_of_injective mercedesSeq_injective mercedesSeq_unimodular
    (by decide) (by decide) (by decide) (by decide) zero_le_one ?_ ?_
  · intro i p hp hp0
    rw [mem_lazRegion_iff] at hp; exact absurd (Prod.ext (by omega) (by omega)) hp0
  · intro i j hij p hp
    rw [mem_lazRegion_iff] at hp
    rw [show p = (0, 0) from Prod.ext (by omega) (by omega), aperiodicAF_zero_fst_eq_periodicAF,
      norm_periodicAF_mercedesSeq hij]

/-- Exact value `periodicYeBound 3 2 1 1 = 1`. -/
theorem periodicYeBound_three_two_one_one : periodicYeBound 3 2 1 1 = 1 := by
  rw [periodicYeBound_def]; norm_num
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- Exact value `aperiodicYeBound 3 2 1 1 = 1`. -/
theorem aperiodicYeBound_three_two_one_one : aperiodicYeBound 3 2 1 1 = 1 := by
  rw [aperiodicYeBound_def]; norm_num
  rw [show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- Exact tightness witness: `mercedesFinset` achieves periodic optimality factor `1`. -/
theorem periodicOptimalityFactor_mercedesFinset : periodicOptimalityFactor 3 2 1 1 1 = 1 := by
  rw [periodicOptimalityFactor_def, periodicYeBound_three_two_one_one, div_one]

/-- Exact tightness witness: `mercedesFinset` achieves aperiodic optimality factor `1`. -/
theorem aperiodicOptimalityFactor_mercedesFinset : aperiodicOptimalityFactor 3 2 1 1 1 = 1 := by
  rw [aperiodicOptimalityFactor_def, aperiodicYeBound_three_two_one_one, div_one]

/-- Universal impossibility witness from the periodic Ye bound: no set of `2` length-`2`
sequences can be periodic `(2, 2, (-2, 2) × (-1, 1), 1)`-LAZ, in contrast with
`isAperiodicLAZ_twoSeqPairFinset_two`. -/
theorem not_isPeriodicLAZ_two_two_one_one (S : Finset (Fin 2 → ℂ)) :
    ¬ IsPeriodicLAZ S 2 2 1 1 := by
  intro hLAZ
  linarith [periodicYeBound_le_of_isPeriodicLAZ hLAZ (by decide),
    one_lt_periodicYeBound_two_two_two_one]

/-- Exact aperiodic optimality factor `3 / 2` for `twoSeqPairFinset` on `(-2, 2) × (-1, 1)`. -/
theorem aperiodicOptimalityFactor_two_two_two_one :
    aperiodicOptimalityFactor 2 2 2 1 1 = 3 / 2 := by
  rw [aperiodicOptimalityFactor_def, aperiodicYeBound_two_two_two_one]; norm_num

/-- At `(M, N, Zx, Zy) = (2, 3, 2, 1)`, `M * Zx * Zy = 4 = N + Zx - 1 > N`, so the periodic
Ye bound equals `1`. -/
theorem periodicYeBound_two_three_two_one : periodicYeBound 2 3 2 1 = 1 := by
  rw [periodicYeBound_def]; norm_num
  rw [show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- At `(M, N, Zx, Zy) = (2, 3, 2, 1)`, `M * Zx * Zy = 4 = N + Zx - 1`, so the aperiodic Ye
bound vanishes. -/
theorem aperiodicYeBound_two_three_two_one : aperiodicYeBound 2 3 2 1 = 0 :=
  aperiodicYeBound_eq_zero_of_le (by decide) (by decide) (by decide) (by decide)

/-- Zero-ambiguity witness with `1 < M * Zx` and `M * Zx * Zy = N`: the length-`2` quadrature
sequence `(1, i)` is periodic `(1, 2, (-2, 2) × (-1, 1), 0)`-LAZ, achieving
`periodicYeBound 1 2 2 1 = 0`. -/
theorem exists_isPeriodicLAZ_one_two_two_one_zero :
    (∃ S : Finset (Fin 2 → ℂ), IsPeriodicLAZ S 1 2 1 0) ∧ periodicYeBound 1 2 2 1 = 0 := by
  refine ⟨⟨{fun t : Fin 2 ↦ if t.1 = 0 then 1 else Complex.I}, ?_⟩,
    periodicYeBound_eq_zero_of_le (by decide) (by decide) (by decide)⟩
  let a : Fin 2 → ℂ := fun t ↦ if t.1 = 0 then 1 else Complex.I
  have ha_unim : IsUnimodularSeq a := isUnimodularSeq_iff.mpr fun t ↦ by fin_cases t <;> simp [a]
  have ha_one : periodicAF a a 1 0 = 0 := by
    rw [periodicAF_def, Fin.sum_univ_two]
    have hcs0 : cyclicShiftFin (0 : Fin 2) 1 = 1 := by decide
    have hcs1 : cyclicShiftFin (1 : Fin 2) 1 = 0 := by decide
    simp only [a, Fin.val_zero, Fin.val_one, hcs0, hcs1, zero_mul, Int.cast_zero,
      AddChar.map_zero_eq_one, mul_one, ↓reduceIte, one_ne_zero]
    simp
  rw [isPeriodicLAZ_iff, periodicMaxAF_le_iff]
  refine ⟨by simp, fun x hx ↦ ?_, by decide, by decide, by decide, by decide, le_rfl, ?_, ?_⟩
  · simp only [Finset.mem_singleton] at hx; rwa [hx]
  · intro x hx p hp hp0
    simp only [Finset.mem_singleton] at hx; rw [hx]
    rw [mem_lazRegion_iff] at hp
    have hp2 : p.2 = 0 := by omega
    have hp1_ne : p.1 ≠ 0 := fun h0 ↦ hp0 (Prod.ext h0 hp2)
    rcases (by omega : p.1 = 1 ∨ p.1 = -1) with hp1 | hp1
    · rw [hp1, hp2, ha_one, norm_zero]
    · rw [hp1, hp2, norm_periodicAF_neg_fst, neg_zero, ha_one, norm_zero]
  · intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy

end YeWitnesses

end PaperLib.InformationTheory
