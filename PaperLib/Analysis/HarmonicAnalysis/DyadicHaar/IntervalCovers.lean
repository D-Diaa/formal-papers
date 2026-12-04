module

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher

/-!
# Optimal Dyadic Interval Inscribing and Covering on `[0, 1)`

Reusable measure-theoretic and geometric covering lemmas for the canonical half-open dyadic
intervals `MeasureTheory.dyadicIco m k = [k / 2^m, (k + 1) / 2^m)` of order `m` and index `k`
from `PaperLib.Analysis.HarmonicAnalysis.WalshRademacher`:

1. **Basic properties**: membership endpoints, nonemptiness, `ENNReal` and real-valued Lebesgue
   measures, `[0, 1)` containment criterion `k ≤ 2^m - 1`, and union of two consecutive
   intervals `dyadicIco m k ∪ dyadicIco m (k + 1)`.
2. **Inscribed dyadic subintervals**: optimality (`(1 / 4) * (b - a) ≤ 1 / 2^m`) for maximal
   (minimal-depth) inscribed dyadic intervals inside `[a, b) ⊆ [0, 1)`, and unconditional
   existence for every `0 ≤ a < b ≤ 1`.
3. **Consecutive dyadic covers**: optimality (`1 / 2^m ≤ 2 * (b - a)`) for minimal (maximal-depth)
   consecutive dyadic pairs covering `[a, b) ⊆ [0, 1)`, and unconditional existence for every
   `0 ≤ a < b ≤ 1`.

## Main declarations

- **Interval primitives**: `PaperLib.MeasureTheory.mem_dyadicIco_bounds`,
  `PaperLib.MeasureTheory.dyadicIco_nonempty`, `PaperLib.MeasureTheory.volume_dyadicIco`,
  `PaperLib.MeasureTheory.toReal_volume_dyadicIco`,
  `PaperLib.MeasureTheory.dyadicIco_subset_Ico_iff`,
  `PaperLib.MeasureTheory.dyadicIco_subset_Ico`, `PaperLib.MeasureTheory.dyadicIco_union_succ`.
- **Inscribing and covering optimality**:
  `PaperLib.MeasureTheory.quarter_sub_le_of_maximal_dyadicIco`,
  `PaperLib.MeasureTheory.exists_dyadicIco_subset_Ico`,
  `PaperLib.MeasureTheory.one_div_pow_le_two_mul_of_minimal_dyadicCover`,
  `PaperLib.MeasureTheory.exists_consecutive_dyadicIco_cover_Ico`.
-/

public section

open MeasureTheory Set

namespace PaperLib.MeasureTheory

/-- Explicit endpoint bounds characterizing membership in `dyadicIco m k`. -/
theorem mem_dyadicIco_bounds {x : ℝ} {m k : ℕ} :
    x ∈ dyadicIco m k ↔ (k : ℝ) / 2 ^ m ≤ x ∧ x < ((k + 1 : ℕ) : ℝ) / 2 ^ m := by
  rw [dyadicIco_def, mem_Ico]
  norm_cast

/-- Every dyadic interval `dyadicIco m k` is nonempty. -/
theorem dyadicIco_nonempty (m k : ℕ) : (dyadicIco m k).Nonempty := by
  rw [dyadicIco_def]
  refine nonempty_Ico.mpr ?_
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  exact div_lt_div_of_pos_right (by linarith) hpow

/-- Exact `ENNReal` Lebesgue measure of `dyadicIco m k`. -/
theorem volume_dyadicIco (m k : ℕ) :
    volume (dyadicIco m k) = ENNReal.ofReal (1 / 2 ^ m) := by
  rw [dyadicIco_def, Real.volume_Ico]
  congr 1
  ring

/-- Exact real-valued Lebesgue measure of `dyadicIco m k`. -/
theorem toReal_volume_dyadicIco (m k : ℕ) :
    (volume (dyadicIco m k)).toReal = 1 / 2 ^ m := by
  rw [volume_dyadicIco, ENNReal.toReal_ofReal (by positivity)]

/-- Unit-interval containment criterion for `dyadicIco m k`. -/
theorem dyadicIco_subset_Ico_iff (m k : ℕ) :
    dyadicIco m k ⊆ Set.Ico (0 : ℝ) 1 ↔ k ≤ 2 ^ m - 1 := by
  rw [dyadicIco_def, Ico_subset_Ico_iff (by
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    exact div_lt_div_of_pos_right (by linarith) hpow)]
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (0 : ℝ) ≤ (k : ℝ) / 2 ^ m := by positivity
  have h2 : (((k + 1 : ℕ) : ℝ) / 2 ^ m) ≤ 1 ↔ k ≤ 2 ^ m - 1 := by
    rw [div_le_one hpow]
    have hpow_nat : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    norm_cast
    omega
  refine ⟨fun h ↦ h2.mp (by push_cast; exact h.2), fun h ↦ ⟨h1, by
    have := h2.mpr h
    push_cast at this
    exact this⟩⟩

/-- Unit-interval containment `dyadicIco m k ⊆ [0, 1)` for `k ≤ 2 ^ m - 1`. -/
theorem dyadicIco_subset_Ico {m k : ℕ} (hk : k ≤ 2 ^ m - 1) :
    dyadicIco m k ⊆ Set.Ico (0 : ℝ) 1 :=
  (dyadicIco_subset_Ico_iff m k).mpr hk

/-- Union of two consecutive dyadic intervals of the same level `m`. -/
theorem dyadicIco_union_succ (m k : ℕ) :
    dyadicIco m k ∪ dyadicIco m (k + 1) =
      Set.Ico ((k : ℝ) / 2 ^ m) (((k + 2 : ℕ) : ℝ) / 2 ^ m) := by
  rw [dyadicIco_def, dyadicIco_def]
  push_cast
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (k : ℝ) / 2 ^ m ≤ ((k : ℝ) + 1) / 2 ^ m :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  have h2 : ((k : ℝ) + 1) / 2 ^ m ≤ ((k : ℝ) + 2) / 2 ^ m :=
    div_le_div_of_nonneg_right (by linarith) hpow.le
  simpa [add_assoc, one_add_one_eq_two] using Ico_union_Ico_eq_Ico h1 h2

/-- Any maximal-length dyadic interval `dyadicIco m k ⊆ Set.Ico a b` (with `0 ≤ a`, `b ≤ 1`)
has length at least `(1 / 4) * (b - a)`. -/
theorem quarter_sub_le_of_maximal_dyadicIco {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {m k : ℕ} (hsub : dyadicIco m k ⊆ Set.Ico a b)
    (hmax : ∀ m' k' : ℕ, dyadicIco m' k' ⊆ Set.Ico a b → m ≤ m') :
    (1 / 4 : ℝ) * (b - a) ≤ 1 / 2 ^ m := by
  rcases m with _ | m
  · simp only [pow_zero, div_one]
    linarith
  · have hnot_sub : ∀ r : ℕ, ¬ (dyadicIco m r ⊆ Set.Ico a b) := fun r hr ↦ by
      have := hmax m r hr
      omega
    have hpowm : (0 : ℝ) < 2 ^ m := by positivity
    have hpowm1 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    rw [dyadicIco_def] at hsub
    have hsub' := (Ico_subset_Ico_iff
      (div_lt_div_of_pos_right (by linarith) hpowm1)).mp hsub
    have ha_le_k : a ≤ (k : ℝ) / 2 ^ (m + 1) := hsub'.1
    have hk1_le_b : (((k + 1 : ℕ) : ℝ) / 2 ^ (m + 1)) ≤ b := by
      push_cast; exact hsub'.2
    rcases Nat.even_or_odd' k with ⟨r', rfl | rfl⟩
    · have hleft_eq : ((2 * r' : ℕ) : ℝ) / 2 ^ (m + 1) = (r' : ℝ) / 2 ^ m := by
        push_cast; rw [pow_succ]; ring
      have ha_le_r : a ≤ (r' : ℝ) / 2 ^ m := ha_le_k.trans_eq hleft_eq
      have hb_lt_r1 : b < ((r' + 1 : ℕ) : ℝ) / 2 ^ m := by
        by_contra hge
        push Not at hge
        apply hnot_sub r'
        rw [dyadicIco_def]
        exact Ico_subset_Ico ha_le_r (by push_cast at hge; exact hge)
      have hdiff : b - a < 2 / 2 ^ m := by
        rcases r' with _ | r''
        · have hb_lt : b < 1 / 2 ^ m := by simpa using hb_lt_r1
          have h12 : (1 : ℝ) / 2 ^ m < 2 / 2 ^ m :=
            div_lt_div_of_pos_right (by norm_num) hpowm
          linarith
        · have hr_lt_b : ((r'' + 1 : ℕ) : ℝ) / 2 ^ m ≤ b := by
            have hlt_mid :
                ((r'' + 1 : ℕ) : ℝ) / 2 ^ m < ((2 * (r'' + 1) + 1 : ℕ) : ℝ) / 2 ^ (m + 1) := by
              have heq :
                  ((r'' + 1 : ℕ) : ℝ) / 2 ^ m = ((2 * (r'' + 1) : ℕ) : ℝ) / 2 ^ (m + 1) := by
                push_cast; rw [pow_succ]; ring
              rw [heq]
              exact div_lt_div_of_pos_right (by push_cast; linarith) hpowm1
            exact hlt_mid.le.trans hk1_le_b
          have hr_lt_a : (r'' : ℝ) / 2 ^ m < a := by
            by_contra hge
            push Not at hge
            apply hnot_sub r''
            rw [dyadicIco_def]
            exact Ico_subset_Ico hge (by push_cast at hr_lt_b; exact hr_lt_b)
          calc b - a < ((r'' + 1 + 1 : ℕ) : ℝ) / 2 ^ m - (r'' : ℝ) / 2 ^ m :=
                sub_lt_sub hb_lt_r1 hr_lt_a
            _ = 2 / 2 ^ m := by push_cast; ring
      calc (1 / 4 : ℝ) * (b - a)
          ≤ (1 / 4 : ℝ) * (2 / 2 ^ m) :=
            mul_le_mul_of_nonneg_left hdiff.le (by norm_num)
        _ = 1 / 2 ^ (m + 1) := by rw [pow_succ]; ring
    · have hright_eq :
          ((2 * r' + 1 + 1 : ℕ) : ℝ) / 2 ^ (m + 1) = ((r' + 1 : ℕ) : ℝ) / 2 ^ m := by
        push_cast; rw [pow_succ]; ring
      have hr1_le_b : ((r' + 1 : ℕ) : ℝ) / 2 ^ m ≤ b := hright_eq.symm.trans_le hk1_le_b
      have hr_lt_a : (r' : ℝ) / 2 ^ m < a := by
        by_contra hge
        push Not at hge
        apply hnot_sub r'
        rw [dyadicIco_def]
        exact Ico_subset_Ico hge (by push_cast at hr1_le_b; exact hr1_le_b)
      have ha_lt_r1 : a < ((r' + 1 : ℕ) : ℝ) / 2 ^ m := by
        have hlt_mid :
            ((2 * r' + 1 : ℕ) : ℝ) / 2 ^ (m + 1) < ((r' + 1 : ℕ) : ℝ) / 2 ^ m := by
          rw [← hright_eq]
          exact div_lt_div_of_pos_right (by push_cast; linarith) hpowm1
        exact ha_le_k.trans_lt (by push_cast at hlt_mid ⊢; exact hlt_mid)
      have hb_lt_r2 : b < ((r' + 2 : ℕ) : ℝ) / 2 ^ m := by
        by_contra hge
        push Not at hge
        apply hnot_sub (r' + 1)
        rw [dyadicIco_def]
        exact Ico_subset_Ico (by push_cast at ha_lt_r1 ⊢; exact ha_lt_r1.le)
          (by push_cast at hge ⊢; ring_nf at hge ⊢; exact hge)
      have hdiff : b - a < 2 / 2 ^ m := by
        calc b - a < ((r' + 2 : ℕ) : ℝ) / 2 ^ m - (r' : ℝ) / 2 ^ m :=
              sub_lt_sub hb_lt_r2 hr_lt_a
          _ = 2 / 2 ^ m := by push_cast; ring
      calc (1 / 4 : ℝ) * (b - a)
          ≤ (1 / 4 : ℝ) * (2 / 2 ^ m) :=
            mul_le_mul_of_nonneg_left hdiff.le (by norm_num)
        _ = 1 / 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- Existence of a dyadic interval `dyadicIco m k ⊆ Set.Ico a b` (for `0 ≤ a < b ≤ 1`) with
`k ≤ 2 ^ m - 1` and `(1 / 4) * (b - a) ≤ 1 / 2 ^ m`. -/
theorem exists_dyadicIco_subset_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m k : ℕ, k ≤ 2 ^ m - 1 ∧ dyadicIco m k ⊆ Set.Ico a b ∧
      (1 / 4 : ℝ) * (b - a) ≤ 1 / 2 ^ m := by
  classical
  have hex : ∃ m : ℕ, ∃ k : ℕ, dyadicIco m k ⊆ Set.Ico a b := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < (b - a) / 2)
    let m : ℕ := n + 1
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    have h2pow : (2 : ℝ) / 2 ^ m < b - a := by
      have hm_le : (n : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      calc (2 : ℝ) / 2 ^ m = 2 * (1 / 2 ^ m) := by ring
        _ ≤ 2 * (1 / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hm_le) (by norm_num)
        _ < 2 * ((b - a) / 2) := mul_lt_mul_of_pos_left hn (by norm_num)
        _ = b - a := by ring
    let k : ℕ := Nat.ceil (a * 2 ^ m)
    have ha_mul : 0 ≤ a * 2 ^ m := mul_nonneg ha hpow.le
    have hk1 : a ≤ (k : ℝ) / 2 ^ m := (le_div_iff₀ hpow).mpr (Nat.le_ceil _)
    have hk2 : ((k : ℝ) + 1) / 2 ^ m < b := by
      rw [div_lt_iff₀ hpow]
      have hceil : (k : ℝ) < a * 2 ^ m + 1 := Nat.ceil_lt_add_one ha_mul
      have hlt2 : 2 < (b - a) * 2 ^ m := (div_lt_iff₀ hpow).mp h2pow
      linarith
    exact ⟨m, k, by rw [dyadicIco_def]; exact Ico_subset_Ico hk1 hk2.le⟩
  let m : ℕ := Nat.find hex
  obtain ⟨k, hk_sub⟩ := Nat.find_spec hex
  have hk_bound : k ≤ 2 ^ m - 1 :=
    (dyadicIco_subset_Ico_iff m k).mp (hk_sub.trans (Ico_subset_Ico ha hb))
  have hmax : ∀ m' k' : ℕ, dyadicIco m' k' ⊆ Set.Ico a b → m ≤ m' :=
    fun m' k' hm' ↦ Nat.find_min' hex ⟨k', hm'⟩
  exact ⟨m, k, hk_bound, hk_sub, quarter_sub_le_of_maximal_dyadicIco ha hb hk_sub hmax⟩

/-- Any minimal-length consecutive dyadic pair `dyadicIco m k ∪ dyadicIco m (k + 1)`
(`1 ≤ m`, `k ≤ 2 ^ m - 2`) covering `Set.Ico a b` (with `a < b`) satisfies
`1 / 2 ^ m ≤ 2 * (b - a)`. -/
theorem one_div_pow_le_two_mul_of_minimal_dyadicCover {a b : ℝ} (hab : a < b)
    {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 2 ^ m - 2)
    (hcov : Set.Ico a b ⊆ dyadicIco m k ∪ dyadicIco m (k + 1))
    (hmin : ∀ m' k' : ℕ, 1 ≤ m' → k' ≤ 2 ^ m' - 2 →
      Set.Ico a b ⊆ dyadicIco m' k' ∪ dyadicIco m' (k' + 1) → m' ≤ m) :
    (1 : ℝ) / 2 ^ m ≤ 2 * (b - a) := by
  by_contra hlt
  push Not at hlt
  have hpowm : (0 : ℝ) < 2 ^ m := by positivity
  have hpowm1 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hdiff_lt : b - a < 1 / 2 ^ (m + 1) := by
    have hpow_eq : (1 : ℝ) / 2 ^ (m + 1) = (1 / 2 ^ m) / 2 := by rw [pow_succ]; ring
    linarith
  rw [dyadicIco_union_succ] at hcov
  have hcov' := (Ico_subset_Ico_iff hab).mp hcov
  have hk_le_a : ((2 * k : ℕ) : ℝ) / 2 ^ (m + 1) ≤ a := by
    have heq : ((2 * k : ℕ) : ℝ) / 2 ^ (m + 1) = (k : ℝ) / 2 ^ m := by
      push_cast; rw [pow_succ]; ring
    exact heq.trans_le hcov'.1
  have hb_le_k4 : b ≤ ((2 * k + 4 : ℕ) : ℝ) / 2 ^ (m + 1) := by
    have heq : ((2 * k + 4 : ℕ) : ℝ) / 2 ^ (m + 1) = ((k + 2 : ℕ) : ℝ) / 2 ^ m := by
      push_cast; rw [pow_succ]; ring
    exact hcov'.2.trans_eq heq.symm
  have hpow_le : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hk2_bound : 2 * k + 2 ≤ 2 ^ (m + 1) - 2 := by
    rw [pow_succ]
    omega
  have hcontra : ∀ k' : ℕ, k' ≤ 2 ^ (m + 1) - 2 →
      Set.Ico a b ⊆ dyadicIco (m + 1) k' ∪ dyadicIco (m + 1) (k' + 1) → False :=
    fun k' hk' hcov'' ↦ by
      have := hmin (m + 1) k' (by omega) hk' hcov''
      omega
  rcases lt_or_ge a (((2 * k + 1 : ℕ) : ℝ) / 2 ^ (m + 1)) with ha1 | ha1
  · have hb_lt : b < ((2 * k + 2 : ℕ) : ℝ) / 2 ^ (m + 1) := by
      have hstep : ((2 * k + 1 : ℕ) : ℝ) / 2 ^ (m + 1) + 1 / 2 ^ (m + 1) =
          ((2 * k + 2 : ℕ) : ℝ) / 2 ^ (m + 1) := by push_cast; ring
      linarith
    apply hcontra (2 * k) (by omega)
    rw [dyadicIco_union_succ]
    exact Ico_subset_Ico hk_le_a hb_lt.le
  · rcases lt_or_ge a (((2 * k + 2 : ℕ) : ℝ) / 2 ^ (m + 1)) with ha2 | ha2
    · have hb_lt : b < ((2 * k + 3 : ℕ) : ℝ) / 2 ^ (m + 1) := by
        have hstep : ((2 * k + 2 : ℕ) : ℝ) / 2 ^ (m + 1) + 1 / 2 ^ (m + 1) =
            ((2 * k + 3 : ℕ) : ℝ) / 2 ^ (m + 1) := by push_cast; ring
        linarith
      apply hcontra (2 * k + 1) (by omega)
      rw [dyadicIco_union_succ]
      exact Ico_subset_Ico ha1 hb_lt.le
    · apply hcontra (2 * k + 2) hk2_bound
      rw [dyadicIco_union_succ]
      exact Ico_subset_Ico ha2 hb_le_k4

/-- Existence of a consecutive dyadic pair `dyadicIco m k ∪ dyadicIco m (k + 1)` (`1 ≤ m`,
`k ≤ 2 ^ m - 2`) covering `Set.Ico a b` (for `0 ≤ a < b ≤ 1`) with
`(1 : ℝ) / 2 ^ m ≤ 2 * (b - a)`. -/
theorem exists_consecutive_dyadicIco_cover_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ m k : ℕ, 1 ≤ m ∧ k ≤ 2 ^ m - 2 ∧
      Set.Ico a b ⊆ dyadicIco m k ∪ dyadicIco m (k + 1) ∧
      (1 : ℝ) / 2 ^ m ≤ 2 * (b - a) := by
  classical
  let P : ℕ → Prop := fun m ↦
    1 ≤ m ∧ ∃ k : ℕ, k ≤ 2 ^ m - 2 ∧ Set.Ico a b ⊆ dyadicIco m k ∪ dyadicIco m (k + 1)
  have hP1 : P 1 := by
    refine ⟨le_rfl, 0, by norm_num, ?_⟩
    rw [dyadicIco_union_succ]
    refine (Ico_subset_Ico ha hb).trans (Ico_subset_Ico (by norm_num) (by norm_num))
  let M : ℕ := Nat.ceil (2 / (b - a))
  have hM_bound : ∀ m : ℕ, P m → m ≤ M := fun m ⟨_, k, _, hcov⟩ ↦ by
    rw [dyadicIco_union_succ] at hcov
    have hcov' := (Ico_subset_Ico_iff hab).mp hcov
    have hpow : (0 : ℝ) < 2 ^ m := by positivity
    have hlen : b - a ≤ 2 / 2 ^ m := by
      calc b - a ≤ ((k + 2 : ℕ) : ℝ) / 2 ^ m - (k : ℝ) / 2 ^ m :=
            sub_le_sub hcov'.2 hcov'.1
        _ = 2 / 2 ^ m := by push_cast; ring
    have h2pow : (2 : ℝ) ^ m ≤ 2 / (b - a) := by
      rw [le_div_iff₀ (sub_pos.mpr hab), mul_comm]
      exact (le_div_iff₀ hpow).mp hlen
    have hm_le : (m : ℝ) ≤ 2 / (b - a) :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (m : ℝ) ≤ 2 ^ m).trans h2pow
    exact Nat.cast_le.mp (hm_le.trans (Nat.le_ceil _))
  let S : Finset ℕ := (Finset.range (M + 1)).filter P
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hM_bound 1 hP1)), hP1⟩
  let m : ℕ := S.max' ⟨1, h1_mem⟩
  have hm_mem : m ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  obtain ⟨hm1, k, hk, hcov⟩ := (Finset.mem_filter.mp hm_mem).2
  have hmin : ∀ m' k' : ℕ, 1 ≤ m' → k' ≤ 2 ^ m' - 2 →
      Set.Ico a b ⊆ dyadicIco m' k' ∪ dyadicIco m' (k' + 1) → m' ≤ m :=
    fun m' k' hm' hk' hcov' ↦ Finset.le_max' S m'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hM_bound m' ⟨hm', k', hk', hcov'⟩)), ⟨hm', k', hk', hcov'⟩⟩)
  exact ⟨m, k, hm1, hk, hcov,
    one_div_pow_le_two_mul_of_minimal_dyadicCover hab hm1 hk hcov hmin⟩

/-- Concrete witness verifying measure and covering properties of `dyadicIco`. -/
example :
    (volume (dyadicIco 2 1)).toReal = 1 / 4 ∧
      Set.Ico (1 / 3 : ℝ) (2 / 3) ⊆ dyadicIco 2 1 ∪ dyadicIco 2 2 := by
  refine ⟨toReal_volume_dyadicIco 2 1 |>.trans (by norm_num), ?_⟩
  rw [dyadicIco_union_succ]
  exact Ico_subset_Ico (by norm_num) (by norm_num)

end PaperLib.MeasureTheory
