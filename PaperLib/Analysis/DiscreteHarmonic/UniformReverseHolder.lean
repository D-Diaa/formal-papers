module

public import PaperLib.Analysis.DiscreteHarmonic.ReverseHolder

/-!
# Uniform Quantitative Discrete Reverse Hölder and `Aₚ(ℤ)` Open-Endedness

Uniform quantitative versions of the discrete Gehring self-improvement theorem and the
open-endedness of discrete Muckenhoupt weight classes `Aₚ(ℤ)` (`1 < p < ∞`), showing that both the
Reverse Hölder exponent `r > 1`, the `RH_r(ℤ)` bound `R ≥ 1`, the exponent improvement `ε > 0`,
and the `A_{p - ε}(ℤ)` bound `K₀ ≥ 1` depend solely on `(p, K)` whenever `[ω]_{Aₚ(ℤ)} ≤ K`. All
results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.exists_isDiscreteRH_of_discreteApChar_le`: uniform discrete Gehring theorem — for
  every `p > 1` and `K ≥ 1`, there exist `r > 1` and `R ≥ 1` depending only on `p` and `K` such
  that every strictly positive weight `ω : ℤ → ℝ` with `discreteApChar p ω ≤ ENNReal.ofReal K`
  satisfies `IsDiscreteRH r ω` and `discreteRHChar r ω ≤ ENNReal.ofReal R`.
* `MeasureTheory.discreteRHNorm_le_of_discreteApChar_le`: real `discreteRHNorm r ω ≤ R` corollary
  of `exists_isDiscreteRH_of_discreteApChar_le`.
* `MeasureTheory.exists_isDiscreteAp_lt_of_discreteApChar_le`: uniform open-endedness of `Aₚ(ℤ)` —
  for every `p > 1` and `K ≥ 1`, there exist `ε > 0` with `1 < p - ε` and `K₀ ≥ 1` depending
  only on `p` and `K` such that every strictly positive weight `ω : ℤ → ℝ` with
  `discreteApChar p ω ≤ ENNReal.ofReal K` satisfies `IsDiscreteAp (p - ε) ω` and
  `discreteApChar (p - ε) ω ≤ ENNReal.ofReal K₀`.
* `MeasureTheory.discreteApNorm_sub_le_of_discreteApChar_le`: real `discreteApNorm (p - ε) ω ≤ K₀`
  corollary of `exists_isDiscreteAp_lt_of_discreteApChar_le`.
* `MeasureTheory.exists_isDiscreteRH_and_isDiscreteAp_lt_const_one`,
  `MeasureTheory.not_exists_isDiscreteAp_lt_at_one`: non-vacuity witness on the constant-`1`
  weight and endpoint sharpness at `p = 1` (`1 < p` is essential for open-endedness).
-/

public section

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Uniform Quantitative Discrete Gehring Self-Improvement -/

private lemma discreteWeightSum_subset_le_of_card_le_half_unif {p : ℝ} (hp : 1 < p) {ω : ℤ → ℝ}
    (hω : IsDiscreteAp p ω) {I E : Finset ℤ} (hI : IsDiscreteInterval I) (hEI : E ⊆ I)
    (hcardE : (E.card : ℝ) ≤ (1 / 2 : ℝ) * (I.card : ℝ)) :
    discreteWeightSum ω E ≤
      (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω) * discreteWeightSum ω I := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcardI : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hWI : 0 < discreteWeightSum ω I := hω.isDiscreteWeight.discreteWeightSum_pos hI.nonempty
  have hK : 1 ≤ discreteApNorm p ω := one_le_discreteApNorm hω
  have hK0 : 0 < discreteApNorm p ω := zero_lt_one.trans_le hK
  let F : Finset ℤ := I \ E
  have hWF_add : discreteWeightSum ω E + discreteWeightSum ω F = discreteWeightSum ω I := by
    rw [discreteWeightSum_def, discreteWeightSum_def, discreteWeightSum_def, add_comm]
    exact Finset.sum_sdiff hEI
  have hcardF_add : (E.card : ℝ) + (F.card : ℝ) = (I.card : ℝ) := by
    have hnat : F.card + E.card = I.card := Finset.card_sdiff_add_card_eq_card hEI
    have hcast : (F.card : ℝ) + (E.card : ℝ) = (I.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hcardF_ge : (1 / 2 : ℝ) ≤ (F.card : ℝ) / (I.card : ℝ) := by
    rw [le_div_iff₀ hcardI]; linarith
  let x : ℤ → ℝ := fun k ↦ if k ∈ F then 1 else 0
  have havg := avg_abs_le_apNorm_rpow_mul_weighted_avg hp hω hI x
  have hsum1 : ∑ k ∈ I, |x k| = (F.card : ℝ) := by
    have h1 : ∑ k ∈ I, |x k| = ∑ k ∈ I, if k ∈ F then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [x]; split_ifs <;> simp
    rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset]
    simp [F]
  have hsum2 : ∑ k ∈ I, |x k| ^ p * ω k = discreteWeightSum ω F := by
    have h2 : ∑ k ∈ I, |x k| ^ p * ω k = ∑ k ∈ I, if k ∈ F then ω k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [x]; split_ifs <;> simp [Real.zero_rpow hp0.ne']
    rw [h2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.sdiff_subset,
      discreteWeightSum_def]
  rw [hsum1, hsum2] at havg
  have hdiv_nonneg : 0 ≤ discreteWeightSum ω F / discreteWeightSum ω I :=
    div_nonneg (hω.isDiscreteWeight.discreteWeightSum_nonneg F) hWI.le
  have hpow := Real.rpow_le_rpow (by positivity) havg hp0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hK0.le _) (Real.rpow_nonneg hdiv_nonneg _),
    ← Real.rpow_mul hK0.le, ← Real.rpow_mul hdiv_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hhalf : (1 / 2 : ℝ) ^ p ≤
      discreteApNorm p ω * (discreteWeightSum ω F / discreteWeightSum ω I) :=
    (Real.rpow_le_rpow (by norm_num) hcardF_ge hp0.le).trans hpow
  have hF_ge : (1 / 2 : ℝ) ^ p / discreteApNorm p ω * discreteWeightSum ω I ≤
      discreteWeightSum ω F := by
    have h1 : (1 / 2 : ℝ) ^ p / discreteApNorm p ω ≤
        discreteWeightSum ω F / discreteWeightSum ω I :=
      (div_le_iff₀' hK0).mpr hhalf
    exact (le_div_iff₀ hWI).mp h1
  linarith

private lemma exists_czDecomp_of_avg_le_unif {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) {t : ℝ}
    (ht : 0 < t) {I : Finset ℤ} (hI : IsDiscreteInterval I)
    (havg : discreteWeightSum ω I / (I.card : ℝ) ≤ t) :
    ∃ 𝒞 : Finset (Finset ℤ),
      (∀ Q ∈ 𝒞, IsDiscreteInterval Q ∧ Q ⊆ I) ∧
      (𝒞 : Set (Finset ℤ)).PairwiseDisjoint id ∧
      (∀ Q ∈ 𝒞, t < discreteWeightSum ω Q / (Q.card : ℝ) ∧
        discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * t) ∧
      (∀ k ∈ I, k ∉ 𝒞.biUnion id → ω k ≤ t) := by
  suffices hmain : ∀ n : ℕ, ∀ I : Finset ℤ, I.card = n → IsDiscreteInterval I →
      discreteWeightSum ω I / (I.card : ℝ) ≤ t →
      ∃ 𝒞 : Finset (Finset ℤ),
        (∀ Q ∈ 𝒞, IsDiscreteInterval Q ∧ Q ⊆ I) ∧
        (𝒞 : Set (Finset ℤ)).PairwiseDisjoint id ∧
        (∀ Q ∈ 𝒞, t < discreteWeightSum ω Q / (Q.card : ℝ) ∧
          discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * t) ∧
        (∀ k ∈ I, k ∉ 𝒞.biUnion id → ω k ≤ t) from hmain I.card I rfl hI havg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro I hcard hI havg
    rcases hI with ⟨a, b, hab, rfl⟩
    by_cases hlen : a = b
    · subst hlen
      refine ⟨∅, by simp, by simp, by simp, fun k hk _ ↦ ?_⟩
      simp only [Finset.Icc_self, Finset.mem_singleton] at hk
      subst hk
      simpa [Finset.Icc_self, discreteWeightSum_singleton] using havg
    · have hab' : a < b := lt_of_le_of_ne hab hlen
      let m : ℤ := (a + b) / 2
      have ham : a ≤ m := by dsimp only [m]; omega
      have hmb : m + 1 ≤ b := by dsimp only [m]; omega
      let L : Finset ℤ := Finset.Icc a m
      let R : Finset ℤ := Finset.Icc (m + 1) b
      have hL : IsDiscreteInterval L := isDiscreteInterval_Icc ham
      have hR : IsDiscreteInterval R := isDiscreteInterval_Icc hmb
      have hLsub : L ⊆ Finset.Icc a b := Finset.Icc_subset_Icc_right (by omega)
      have hRsub : R ⊆ Finset.Icc a b := Finset.Icc_subset_Icc_left (by omega)
      have hdisjLR : Disjoint L R := Finset.disjoint_left.mpr fun k hkL hkR ↦ by
        rw [Finset.mem_Icc] at hkL hkR; omega
      have hunionLR : L ∪ R = Finset.Icc a b := by
        ext k; simp only [L, R, Finset.mem_union, Finset.mem_Icc]; omega
      have hcardI_eq : (Finset.Icc a b).card = (b + 1 - a).toNat := Int.card_Icc a b
      have hcardL_eq : L.card = (m + 1 - a).toNat := Int.card_Icc a m
      have hcardR_eq : R.card = (b + 1 - (m + 1)).toNat := Int.card_Icc (m + 1) b
      have hLlt : L.card < n := by rw [← hcard, hcardI_eq, hcardL_eq]; dsimp only [m]; omega
      have hRlt : R.card < n := by rw [← hcard, hcardI_eq, hcardR_eq]; dsimp only [m]; omega
      have hI_le_3L : ((Finset.Icc a b).card : ℝ) ≤ 3 * (L.card : ℝ) := by
        have hnat : (Finset.Icc a b).card ≤ 3 * L.card := by
          rw [hcardI_eq, hcardL_eq]; dsimp only [m]; omega
        exact_mod_cast hnat
      have hI_le_3R : ((Finset.Icc a b).card : ℝ) ≤ 3 * (R.card : ℝ) := by
        have hnat : (Finset.Icc a b).card ≤ 3 * R.card := by
          rw [hcardI_eq, hcardR_eq]; dsimp only [m]; omega
        exact_mod_cast hnat
      have hchild : ∀ (C : Finset ℤ), IsDiscreteInterval C → C ⊆ Finset.Icc a b →
          C.card < n → ((Finset.Icc a b).card : ℝ) ≤ 3 * (C.card : ℝ) →
          ∃ 𝒞C : Finset (Finset ℤ),
            (∀ Q ∈ 𝒞C, IsDiscreteInterval Q ∧ Q ⊆ C) ∧
            (𝒞C : Set (Finset ℤ)).PairwiseDisjoint id ∧
            (∀ Q ∈ 𝒞C, t < discreteWeightSum ω Q / (Q.card : ℝ) ∧
              discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * t) ∧
            (∀ k ∈ C, k ∉ 𝒞C.biUnion id → ω k ≤ t) := by
        intro C hC hCsub hClt h3C
        by_cases hCavg : discreteWeightSum ω C / (C.card : ℝ) ≤ t
        · exact ih C.card hClt C rfl hC hCavg
        · replace hCavg := not_le.mp hCavg
          refine ⟨{C}, ?_, ?_, ?_, ?_⟩
          · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact ⟨hC, Finset.Subset.rfl⟩
          · simp
          · intro Q hQ; rw [Finset.mem_singleton] at hQ; rw [hQ]
            refine ⟨hCavg, ?_⟩
            have hcardC : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hC.card_pos
            have hcardI_pos : (0 : ℝ) < ((Finset.Icc a b).card : ℝ) :=
              Nat.cast_pos.mpr (isDiscreteInterval_Icc hab).card_pos
            have hWle : discreteWeightSum ω C ≤ discreteWeightSum ω (Finset.Icc a b) :=
              discreteWeightSum_mono (fun k _ ↦ hω.nonneg k) hCsub
            have hWI_le : discreteWeightSum ω (Finset.Icc a b) ≤
                t * ((Finset.Icc a b).card : ℝ) := by
              rwa [div_le_iff₀ hcardI_pos] at havg
            rw [div_le_iff₀ hcardC]
            calc discreteWeightSum ω C ≤ t * ((Finset.Icc a b).card : ℝ) := hWle.trans hWI_le
              _ ≤ t * (3 * (C.card : ℝ)) := mul_le_mul_of_nonneg_left h3C ht.le
              _ = 3 * t * (C.card : ℝ) := by ring
          · intro k hk hnot
            rw [Finset.singleton_biUnion, id_eq] at hnot; exact absurd hk hnot
      obtain ⟨𝒞L, hL1, hL2, hL3, hL4⟩ := hchild L hL hLsub hLlt hI_le_3L
      obtain ⟨𝒞R, hR1, hR2, hR3, hR4⟩ := hchild R hR hRsub hRlt hI_le_3R
      refine ⟨𝒞L ∪ 𝒞R, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_union.mp hQ with hQL | hQR
        · exact ⟨(hL1 Q hQL).1, (hL1 Q hQL).2.trans hLsub⟩
        · exact ⟨(hR1 Q hQR).1, (hR1 Q hQR).2.trans hRsub⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        simp only [Finset.mem_coe, Finset.mem_union] at hQ₁ hQ₂
        rcases hQ₁ with h1L | h1R <;> rcases hQ₂ with h2L | h2R
        · exact hL2 h1L h2L hne
        · exact hdisjLR.mono (hL1 Q₁ h1L).2 (hR1 Q₂ h2R).2
        · exact hdisjLR.symm.mono (hR1 Q₁ h1R).2 (hL1 Q₂ h2L).2
        · exact hR2 h1R h2R hne
      · intro Q hQ
        rcases Finset.mem_union.mp hQ with hQL | hQR
        · exact hL3 Q hQL
        · exact hR3 Q hQR
      · intro k hk hnot
        rw [← hunionLR, Finset.mem_union] at hk
        rw [Finset.union_biUnion, Finset.mem_union, not_or] at hnot
        rcases hk with hkL | hkR
        · exact hL4 k hkL hnot.1
        · exact hR4 k hkR hnot.2

private lemma sum_eq_sum_range_sdiff_add_unif {f : ℤ → ℝ} {U : ℕ → Finset ℤ}
    (hsub : ∀ m, U (m + 1) ⊆ U m) (M : ℕ) :
    ∑ k ∈ U 0, f k =
      (∑ m ∈ Finset.range M, ∑ k ∈ U m \ U (m + 1), f k) + ∑ k ∈ U M, f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_assoc, Finset.sum_sdiff (hsub M), ih]

private lemma lt_six_pow_unif (m : ℕ) : m < 6 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : 1 ≤ 6 ^ m := Nat.one_le_pow m 6 (by norm_num)
    rw [pow_succ]; omega

private lemma exists_r_gt_one_mul_lt_one_unif {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ r : ℝ, 1 < r ∧ (6 : ℝ) ^ (r - 1) * η < 1 := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlogη : Real.log η < 0 := Real.log_neg hη0 hη1
  let r : ℝ := 1 + (-Real.log η) / (2 * Real.log 6)
  have hr1 : 1 < r := by
    have : 0 < (-Real.log η) / (2 * Real.log 6) := div_pos (neg_pos.mpr hlogη) (by positivity)
    linarith
  have hrm1 : r - 1 = (-Real.log η) / (2 * Real.log 6) := by dsimp only [r]; ring
  refine ⟨r, hr1, ?_⟩
  have hpos : 0 < (6 : ℝ) ^ (r - 1) * η := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hη0
  have hsq : ((6 : ℝ) ^ (r - 1) * η) ^ 2 = η := by
    rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (r - 1)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), Nat.cast_ofNat,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6), hrm1,
      show Real.log 6 * (-Real.log η / (2 * Real.log 6) * 2) = -Real.log η by
        have : Real.log 6 ≠ 0 := hlog6.ne'; field_simp,
      Real.exp_neg, Real.exp_log hη0, sq]
    field_simp [hη0.ne']
  nlinarith [sq_nonneg ((6 : ℝ) ^ (r - 1) * η - 1)]

private lemma rpow_sum_le_of_isDiscreteAp_unif {p r : ℝ} (hp : 1 < p) (hr : 1 < r) {ω : ℤ → ℝ}
    (hω : IsDiscreteAp p ω)
    (hq : (6 : ℝ) ^ (r - 1) * (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω) < 1)
    {J : Finset ℤ} (hJ : IsDiscreteInterval J) :
    ∑ k ∈ J, (ω k) ^ r ≤
      ((6 : ℝ) ^ (r - 1) / (1 - (6 : ℝ) ^ (r - 1) *
        (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω))) *
        (discreteWeightSum ω J / (J.card : ℝ)) ^ (r - 1) * discreteWeightSum ω J := by
  have hK : 1 ≤ discreteApNorm p ω := one_le_discreteApNorm hω
  have hK0 : 0 < discreteApNorm p ω := zero_lt_one.trans_le hK
  have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hWJ : 0 < discreteWeightSum ω J := hω.isDiscreteWeight.discreteWeightSum_pos hJ.nonempty
  set η : ℝ := 1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω
  have hη_nonneg : 0 ≤ η := by
    have h1 : (1 / 2 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have h2 : (1 / 2 : ℝ) ^ p / discreteApNorm p ω ≤ 1 := (div_le_one hK0).mpr (h1.trans hK)
    linarith
  set t₀ : ℝ := discreteWeightSum ω J / (J.card : ℝ)
  have ht₀ : 0 < t₀ := div_pos hWJ hcardJ
  classical
  let child : ℕ → Finset ℤ → Finset (Finset ℤ) := fun m I ↦
    if h : IsDiscreteInterval I ∧
        discreteWeightSum ω I / (I.card : ℝ) ≤ (6 : ℝ) ^ (m + 1) * t₀
    then Classical.choose
      (exists_czDecomp_of_avg_le_unif hω.isDiscreteWeight (by positivity) h.1 h.2)
    else ∅
  let 𝒞 : ℕ → Finset (Finset ℤ) := Nat.rec {J} (fun m s ↦ s.biUnion (child m))
  have hchild_of : ∀ (m : ℕ) {I : Finset ℤ}, IsDiscreteInterval I →
      discreteWeightSum ω I / (I.card : ℝ) ≤ 3 * ((6 : ℝ) ^ m * t₀) →
      (∀ Q ∈ child m I, IsDiscreteInterval Q ∧ Q ⊆ I) ∧
      (↑(child m I) : Set (Finset ℤ)).PairwiseDisjoint id ∧
      (∀ Q ∈ child m I, (6 : ℝ) ^ (m + 1) * t₀ < discreteWeightSum ω Q / (Q.card : ℝ) ∧
        discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * ((6 : ℝ) ^ (m + 1) * t₀)) ∧
      (∀ k ∈ I, k ∉ (child m I).biUnion id → ω k ≤ (6 : ℝ) ^ (m + 1) * t₀) := by
    intro m I hI hIavg
    have hcond : IsDiscreteInterval I ∧
        discreteWeightSum ω I / (I.card : ℝ) ≤ (6 : ℝ) ^ (m + 1) * t₀ := by
      refine ⟨hI, hIavg.trans ?_⟩
      rw [pow_succ']; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 6) m]
    dsimp only [child]
    simp only [hcond]
    exact Classical.choose_spec
      (exists_czDecomp_of_avg_le_unif hω.isDiscreteWeight (by positivity) hcond.1 hcond.2)
  have h𝒞_prop : ∀ m : ℕ,
      (∀ Q ∈ 𝒞 m, IsDiscreteInterval Q ∧ Q ⊆ J) ∧
      (SetLike.coe (𝒞 m)).PairwiseDisjoint id ∧
      (∀ Q ∈ 𝒞 m, discreteWeightSum ω Q / (Q.card : ℝ) ≤ 3 * ((6 : ℝ) ^ m * t₀)) := by
    intro m
    induction m with
    | zero =>
      have h𝒞0 : 𝒞 0 = {J} := rfl
      refine ⟨fun Q hQ ↦ ?_, by rw [h𝒞0]; simp, fun Q hQ ↦ ?_⟩
      · rw [h𝒞0, Finset.mem_singleton] at hQ; subst hQ; exact ⟨hJ, Finset.Subset.rfl⟩
      · rw [h𝒞0, Finset.mem_singleton] at hQ; subst hQ
        rw [pow_zero, one_mul]; dsimp only [t₀]; linarith
    | succ m ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨fun Q hQ ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
      · obtain ⟨I, hI, hQI⟩ := Finset.mem_biUnion.mp hQ
        have hs := (hchild_of m (ih1 I hI).1 (ih3 I hI)).1 Q hQI
        exact ⟨hs.1, hs.2.trans (ih1 I hI).2⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        simp only [Finset.mem_coe] at hQ₁ hQ₂
        obtain ⟨I₁, hI₁, hQ₁I⟩ := Finset.mem_biUnion.mp hQ₁
        obtain ⟨I₂, hI₂, hQ₂I⟩ := Finset.mem_biUnion.mp hQ₂
        by_cases hIeq : I₁ = I₂
        · subst hIeq; exact (hchild_of m (ih1 I₁ hI₁).1 (ih3 I₁ hI₁)).2.1 hQ₁I hQ₂I hne
        · exact (ih2 hI₁ hI₂ hIeq).mono
            ((hchild_of m (ih1 I₁ hI₁).1 (ih3 I₁ hI₁)).1 Q₁ hQ₁I).2
            ((hchild_of m (ih1 I₂ hI₂).1 (ih3 I₂ hI₂)).1 Q₂ hQ₂I).2
      · obtain ⟨I, hI, hQI⟩ := Finset.mem_biUnion.mp hQ
        exact ((hchild_of m (ih1 I hI).1 (ih3 I hI)).2.2.1 Q hQI).2
  let U : ℕ → Finset ℤ := fun m ↦ (𝒞 m).biUnion id
  have hU0 : U 0 = J := by simp [U, 𝒞]
  have hstep_all : ∀ m : ℕ,
      (∀ Q ∈ 𝒞 (m + 1), (6 : ℝ) ^ (m + 1) * t₀ < discreteWeightSum ω Q / (Q.card : ℝ)) ∧
      U (m + 1) ⊆ U m ∧
      (∀ k ∈ U m, k ∉ U (m + 1) → ω k ≤ (6 : ℝ) ^ (m + 1) * t₀) ∧
      discreteWeightSum ω (U (m + 1)) ≤ η * discreteWeightSum ω (U m) := by
    intro m
    obtain ⟨h1, h2, h3⟩ := h𝒞_prop m
    have h𝒞_succ : 𝒞 (m + 1) = (𝒞 m).biUnion (child m) := rfl
    have hU_succ : U (m + 1) = (𝒞 m).biUnion (fun I ↦ (child m I).biUnion id) := by
      ext k
      simp only [U, h𝒞_succ, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨Q, ⟨I, hI, hQ⟩, hkQ⟩ ↦ ⟨I, hI, Q, hQ, hkQ⟩,
        fun ⟨I, hI, Q, hQ, hkQ⟩ ↦ ⟨Q, ⟨I, hI, hQ⟩, hkQ⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨I, hI, hQI⟩ := Finset.mem_biUnion.mp (h𝒞_succ ▸ hQ)
      exact ((hchild_of m (h1 I hI).1 (h3 I hI)).2.2.1 Q hQI).1
    · intro k hk
      obtain ⟨I, hI, hkI⟩ := Finset.mem_biUnion.mp (hU_succ ▸ hk)
      obtain ⟨Q, hQ, hkQ⟩ := Finset.mem_biUnion.mp hkI
      exact Finset.mem_biUnion.mpr ⟨I, hI, ((hchild_of m (h1 I hI).1 (h3 I hI)).1 Q hQ).2 hkQ⟩
    · intro k hk hnot
      obtain ⟨I, hI, hkI⟩ := Finset.mem_biUnion.mp hk
      apply (hchild_of m (h1 I hI).1 (h3 I hI)).2.2.2 k hkI
      intro hmem
      exact hnot (hU_succ ▸ Finset.mem_biUnion.mpr ⟨I, hI, hmem⟩)
    · have hpw_child :
          (SetLike.coe (𝒞 m)).PairwiseDisjoint (fun I ↦ (child m I).biUnion id) := by
        intro I₁ hI₁ I₂ hI₂ hne
        have hsub₁ : (child m I₁).biUnion id ⊆ I₁ :=
          Finset.biUnion_subset.mpr fun Q hQ ↦ ((hchild_of m (h1 I₁ hI₁).1 (h3 I₁ hI₁)).1 Q hQ).2
        have hsub₂ : (child m I₂).biUnion id ⊆ I₂ :=
          Finset.biUnion_subset.mpr fun Q hQ ↦ ((hchild_of m (h1 I₂ hI₂).1 (h3 I₂ hI₂)).1 Q hQ).2
        exact (h2 hI₁ hI₂ hne).mono hsub₁ hsub₂
      rw [hU_succ, discreteWeightSum_def, Finset.sum_biUnion hpw_child,
        discreteWeightSum_def, Finset.sum_biUnion h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun I hI ↦ ?_
      change discreteWeightSum ω ((child m I).biUnion id) ≤ η * discreteWeightSum ω I
      have hcs := hchild_of m (h1 I hI).1 (h3 I hI)
      have hsubI : (child m I).biUnion id ⊆ I :=
        Finset.biUnion_subset.mpr fun Q hQ ↦ (hcs.1 Q hQ).2
      have hcard_half : (((child m I).biUnion id).card : ℝ) ≤ (1 / 2 : ℝ) * (I.card : ℝ) := by
        have ht_pos : 0 < (6 : ℝ) ^ (m + 1) * t₀ := by positivity
        have hsum_card : (((child m I).biUnion id).card : ℝ) =
            ∑ Q ∈ child m I, (Q.card : ℝ) := by
          rw [Finset.card_biUnion hcs.2.1]; push_cast; rfl
        have hmul_le : (6 : ℝ) ^ (m + 1) * t₀ * (((child m I).biUnion id).card : ℝ) ≤
            (6 : ℝ) ^ (m + 1) * t₀ * ((1 / 2 : ℝ) * (I.card : ℝ)) := by
          calc (6 : ℝ) ^ (m + 1) * t₀ * (((child m I).biUnion id).card : ℝ)
              = ∑ Q ∈ child m I, (6 : ℝ) ^ (m + 1) * t₀ * (Q.card : ℝ) := by
                  rw [hsum_card, Finset.mul_sum]
            _ ≤ ∑ Q ∈ child m I, discreteWeightSum ω Q := by
                  refine Finset.sum_le_sum fun Q hQ ↦ ?_
                  have hQcard : (0 : ℝ) < (Q.card : ℝ) :=
                    Nat.cast_pos.mpr (hcs.1 Q hQ).1.card_pos
                  exact ((lt_div_iff₀ hQcard).mp (hcs.2.2.1 Q hQ).1).le
            _ = discreteWeightSum ω ((child m I).biUnion id) := by
                  rw [discreteWeightSum_def, Finset.sum_biUnion hcs.2.1]; rfl
            _ ≤ discreteWeightSum ω I :=
                  discreteWeightSum_mono (fun k _ ↦ hω.isDiscreteWeight.nonneg k) hsubI
            _ ≤ 3 * ((6 : ℝ) ^ m * t₀) * (I.card : ℝ) := by
                  have hIcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (h1 I hI).1.card_pos
                  exact (div_le_iff₀ hIcard).mp (h3 I hI)
            _ = (6 : ℝ) ^ (m + 1) * t₀ * ((1 / 2 : ℝ) * (I.card : ℝ)) := by
                  rw [pow_succ']; ring
        exact le_of_mul_le_mul_left hmul_le ht_pos
      exact discreteWeightSum_subset_le_of_card_le_half_unif hp hω (h1 I hI).1 hsubI hcard_half
  have hU_decay : ∀ m : ℕ, discreteWeightSum ω (U m) ≤ η ^ m * discreteWeightSum ω J := by
    intro m
    induction m with
    | zero => rw [hU0, pow_zero, one_mul]
    | succ m ih =>
      calc discreteWeightSum ω (U (m + 1))
          ≤ η * discreteWeightSum ω (U m) := (hstep_all m).2.2.2
        _ ≤ η * (η ^ m * discreteWeightSum ω J) := mul_le_mul_of_nonneg_left ih hη_nonneg
        _ = η ^ (m + 1) * discreteWeightSum ω J := by rw [pow_succ']; ring
  let Mval : ℝ := J.sup' hJ.nonempty ω
  let M : ℕ := ⌈Mval / t₀⌉₊ + 1
  have hUM_empty : U M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨Q, hQ, -⟩ := Finset.mem_biUnion.mp hk
    have hQsub : Q ⊆ J := ((h𝒞_prop M).1 Q hQ).2
    have hQcard : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr ((h𝒞_prop M).1 Q hQ).1.card_pos
    have havg_gt : (6 : ℝ) ^ M * t₀ < discreteWeightSum ω Q / (Q.card : ℝ) :=
      (hstep_all ⌈Mval / t₀⌉₊).1 Q hQ
    have havg_le : discreteWeightSum ω Q / (Q.card : ℝ) ≤ Mval := by
      rw [div_le_iff₀ hQcard, discreteWeightSum_def, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ Finset.le_sup' ω (hQsub hj)
    have hM_gt : Mval / t₀ < (6 : ℝ) ^ M := by
      have h1 : Mval / t₀ < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith [Nat.le_ceil (Mval / t₀)]
      have h2 : (M : ℝ) < (6 : ℝ) ^ M := by exact_mod_cast lt_six_pow_unif M
      linarith
    have hMval_lt : Mval < (6 : ℝ) ^ M * t₀ := (div_lt_iff₀ ht₀).mp hM_gt
    linarith
  have hdecomp : ∑ k ∈ J, (ω k) ^ r =
      ∑ m ∈ Finset.range M, ∑ k ∈ U m \ U (m + 1), (ω k) ^ r := by
    have h := sum_eq_sum_range_sdiff_add_unif (f := fun k ↦ (ω k) ^ r)
      (fun m ↦ (hstep_all m).2.1) M
    rw [hU0, hUM_empty, Finset.sum_empty, add_zero] at h
    exact h
  have hrm1 : 0 < r - 1 := sub_pos.mpr hr
  set q : ℝ := (6 : ℝ) ^ (r - 1) * η
  have hq_nonneg : 0 ≤ q := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hη_nonneg
  have hterm_le : ∀ m : ℕ, ∑ k ∈ U m \ U (m + 1), (ω k) ^ r ≤
      (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * q ^ m := by
    intro m
    have hpt : ∑ k ∈ U m \ U (m + 1), (ω k) ^ r ≤
        ((6 : ℝ) ^ (m + 1) * t₀) ^ (r - 1) * discreteWeightSum ω (U m \ U (m + 1)) := by
      rw [discreteWeightSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_sdiff] at hk
      have hwk_le : ω k ≤ (6 : ℝ) ^ (m + 1) * t₀ := (hstep_all m).2.2.1 k hk.1 hk.2
      have hrw : (ω k) ^ r = (ω k) ^ (r - 1) * ω k := by
        conv_lhs => rw [show r = (r - 1) + 1 by ring]
        rw [Real.rpow_add (hω.isDiscreteWeight.pos k), Real.rpow_one]
      rw [hrw]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hω.isDiscreteWeight.nonneg k) hwk_le hrm1.le)
        (hω.isDiscreteWeight.nonneg k)
    have hsub_w : discreteWeightSum ω (U m \ U (m + 1)) ≤ discreteWeightSum ω (U m) :=
      discreteWeightSum_mono (fun k _ ↦ hω.isDiscreteWeight.nonneg k) Finset.sdiff_subset
    have hbd_w : discreteWeightSum ω (U m \ U (m + 1)) ≤ η ^ m * discreteWeightSum ω J :=
      hsub_w.trans (hU_decay m)
    refine hpt.trans ((mul_le_mul_of_nonneg_left hbd_w (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by positivity) ht₀.le, ← Real.rpow_natCast (6 : ℝ) (m + 1),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), mul_comm ((m + 1 : ℕ) : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), Real.rpow_natCast, pow_succ', mul_pow]
    ring
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq
    rw [show (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) by
      have h1 : 1 - q ≠ 0 := h1q.ne'
      have h2 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nonneg M]) h1q.le
  calc ∑ k ∈ J, (ω k) ^ r
      = ∑ m ∈ Finset.range M, ∑ k ∈ U m \ U (m + 1), (ω k) ^ r := hdecomp
    _ ≤ ∑ m ∈ Finset.range M, (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * q ^ m :=
        Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * ∑ m ∈ Finset.range M, q ^ m := by
        rw [← Finset.mul_sum]
    _ ≤ (6 : ℝ) ^ (r - 1) * t₀ ^ (r - 1) * discreteWeightSum ω J * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((6 : ℝ) ^ (r - 1) / (1 - q)) * t₀ ^ (r - 1) * discreteWeightSum ω J := by ring

private lemma discreteRHChar_le_of_rpow_sum_le_unif {r C : ℝ} (hr : 1 < r) (hC : 0 < C)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (hsum : ∀ {J : Finset ℤ}, IsDiscreteInterval J →
      ∑ k ∈ J, (ω k) ^ r ≤ C * (discreteWeightSum ω J / (J.card : ℝ)) ^ (r - 1) *
        discreteWeightSum ω J) :
    discreteRHChar r ω ≤ ENNReal.ofReal (C ^ (1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [discreteRHChar_le_iff]
  intro J hJ
  have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
  have hWJ : 0 < discreteWeightSum ω J := hω.discreteWeightSum_pos hJ.nonempty
  have hS : 0 ≤ ∑ k ∈ J, (ω k) ^ r :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) r
  have hbd := hsum hJ
  have hrhs_eq :
      C * (discreteWeightSum ω J / (J.card : ℝ)) ^ (r - 1) * discreteWeightSum ω J =
        C * (discreteWeightSum ω J ^ r / (J.card : ℝ) ^ (r - 1)) := by
    rw [Real.div_rpow hWJ.le hcardJ.le]
    have hwpow : discreteWeightSum ω J ^ (r - 1) * discreteWeightSum ω J =
        discreteWeightSum ω J ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by ring]
      rw [Real.rpow_add hWJ, Real.rpow_one]
    have hne : (J.card : ℝ) ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hcardJ _).ne'
    field_simp; exact hwpow
  rw [hrhs_eq] at hbd
  have hpow := Real.rpow_le_rpow hS hbd (one_div_nonneg.mpr hr0.le)
  rw [Real.mul_rpow hC.le (by positivity),
    Real.div_rpow (Real.rpow_nonneg hWJ.le r) (Real.rpow_nonneg hcardJ.le _),
    ← Real.rpow_mul hWJ.le, mul_one_div_cancel hr0.ne', Real.rpow_one,
    ← Real.rpow_mul hcardJ.le, show (r - 1) * (1 / r) = 1 - 1 / r by field_simp] at hpow
  rw [discreteRHTerm_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hWJ]
  have hJpow_pos : 0 < (J.card : ℝ) ^ (1 - 1 / r) := Real.rpow_pos_of_pos hcardJ _
  have hmul := mul_le_mul_of_nonneg_left hpow hJpow_pos.le
  refine hmul.trans_eq ?_
  field_simp [hJpow_pos.ne']

/-- **Uniform discrete Gehring self-improvement theorem**: for fixed `1 < p` and `K ≥ 1`, there
exist `r > 1` and `R ≥ 1` depending only on `p` and `K` such that every strictly positive discrete
weight `ω : ℤ → ℝ` with `discreteApChar p ω ≤ ENNReal.ofReal K` belongs to `RH_r(ℤ)` with
`discreteRHChar r ω ≤ ENNReal.ofReal R`. -/
theorem exists_isDiscreteRH_of_discreteApChar_le {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) :
    ∃ r R : ℝ, 1 < r ∧ 1 ≤ R ∧
      ∀ ω : ℤ → ℝ, IsDiscreteWeight ω → discreteApChar p ω ≤ ENNReal.ofReal K →
        IsDiscreteRH r ω ∧ discreteRHChar r ω ≤ ENNReal.ofReal R := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set η₀ : ℝ := 1 - (1 / 2 : ℝ) ^ p / K
  have hhalf_pos : 0 < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hhalf_lt : (1 / 2 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp0
  have hη₀0 : 0 < η₀ := by
    have : (1 / 2 : ℝ) ^ p / K < 1 := (div_lt_one hK0).mpr (hhalf_lt.trans_le hK)
    linarith
  have hη₀1 : η₀ < 1 := by
    have : 0 < (1 / 2 : ℝ) ^ p / K := div_pos hhalf_pos hK0
    linarith
  obtain ⟨r, hr, hq₀⟩ := exists_r_gt_one_mul_lt_one_unif hη₀0 hη₀1
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hrm1 : 0 < r - 1 := sub_pos.mpr hr
  set C₀ : ℝ := (6 : ℝ) ^ (r - 1) / (1 - (6 : ℝ) ^ (r - 1) * η₀)
  have hden₀_pos : 0 < 1 - (6 : ℝ) ^ (r - 1) * η₀ := sub_pos.mpr hq₀
  have hC₀_ge : 1 ≤ C₀ := by
    rw [le_div_iff₀ hden₀_pos, one_mul]
    have h6_ge : (1 : ℝ) ≤ (6 : ℝ) ^ (r - 1) := Real.one_le_rpow (by norm_num) hrm1.le
    have hprod_nn : 0 ≤ (6 : ℝ) ^ (r - 1) * η₀ :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) hη₀0.le
    linarith
  set R : ℝ := C₀ ^ (1 / r)
  have hR_ge : 1 ≤ R := Real.one_le_rpow hC₀_ge (one_div_nonneg.mpr hr0.le)
  refine ⟨r, R, hr, hR_ge, fun ω hω hωK ↦ ?_⟩
  have hAp : IsDiscreteAp p ω := ⟨hω, hp.le, hωK.trans_lt ENNReal.ofReal_lt_top⟩
  have hKω1 : 1 ≤ discreteApNorm p ω := one_le_discreteApNorm hAp
  have hKω0 : 0 < discreteApNorm p ω := zero_lt_one.trans_le hKω1
  have hKω_le : discreteApNorm p ω ≤ K := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hωK
    rwa [ENNReal.toReal_ofReal hK0.le, ← discreteApNorm_def] at h
  have hη_le : 1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω ≤ η₀ := by
    have hdiv := div_le_div_of_nonneg_left hhalf_pos.le hKω0 hKω_le
    linarith
  have hq : (6 : ℝ) ^ (r - 1) * (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω) < 1 :=
    (mul_le_mul_of_nonneg_left hη_le (Real.rpow_nonneg (by norm_num) _)).trans_lt hq₀
  set Cω : ℝ := (6 : ℝ) ^ (r - 1) /
    (1 - (6 : ℝ) ^ (r - 1) * (1 - (1 / 2 : ℝ) ^ p / discreteApNorm p ω))
  have hCω0 : 0 < Cω := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (sub_pos.mpr hq)
  have hCω_le : Cω ≤ C₀ := by
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg (by norm_num) _) hden₀_pos ?_
    have hm := mul_le_mul_of_nonneg_left hη_le
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (r - 1))
    linarith
  have hR_mono : Cω ^ (1 / r) ≤ R :=
    Real.rpow_le_rpow hCω0.le hCω_le (one_div_nonneg.mpr hr0.le)
  have hchar : discreteRHChar r ω ≤ ENNReal.ofReal R :=
    (discreteRHChar_le_of_rpow_sum_le_unif hr hCω0 hω fun {J} hJ ↦
      rpow_sum_le_of_isDiscreteAp_unif hp hr hAp hq hJ).trans (ENNReal.ofReal_le_ofReal hR_mono)
  exact ⟨⟨hω, hr, hchar.trans_lt ENNReal.ofReal_lt_top⟩, hchar⟩

/-- Real-norm corollary of `exists_isDiscreteRH_of_discreteApChar_le`. -/
theorem discreteRHNorm_le_of_discreteApChar_le {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) :
    ∃ r R : ℝ, 1 < r ∧ 1 ≤ R ∧
      ∀ ω : ℤ → ℝ, IsDiscreteWeight ω → discreteApChar p ω ≤ ENNReal.ofReal K →
        IsDiscreteRH r ω ∧ discreteRHNorm r ω ≤ R := by
  obtain ⟨r, R, hr, hR, hgen⟩ := exists_isDiscreteRH_of_discreteApChar_le hp hK
  refine ⟨r, R, hr, hR, fun ω hω hωK ↦ ?_⟩
  obtain ⟨hRH, hchar⟩ := hgen ω hω hωK
  refine ⟨hRH, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hR), ← discreteRHNorm_def] at h

/-! ### 2. Uniform Quantitative Open-Endedness of Discrete `Aₚ(ℤ)` -/

/-- **Uniform quantitative open-endedness of discrete Muckenhoupt classes `Aₚ(ℤ)`**: for fixed
`1 < p` and `K ≥ 1`, there exist `ε > 0` with `1 < p - ε` and `K₀ ≥ 1` depending only on `p` and
`K` such that every strictly positive discrete weight `ω : ℤ → ℝ` with
`discreteApChar p ω ≤ ENNReal.ofReal K` belongs to `A_{p - ε}(ℤ)` with
`discreteApChar (p - ε) ω ≤ ENNReal.ofReal K₀`. -/
theorem exists_isDiscreteAp_lt_of_discreteApChar_le {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) :
    ∃ ε K₀ : ℝ, 0 < ε ∧ 1 < p - ε ∧ 1 ≤ K₀ ∧
      ∀ ω : ℤ → ℝ, IsDiscreteWeight ω → discreteApChar p ω ≤ ENNReal.ofReal K →
        IsDiscreteAp (p - ε) ω ∧ discreteApChar (p - ε) ω ≤ ENNReal.ofReal K₀ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hKq_ge : 1 ≤ K ^ (q - 1) := Real.one_le_rpow hK hq1.le
  obtain ⟨r, R, hr, hR, hRH⟩ := exists_isDiscreteRH_of_discreteApChar_le hq hKq_ge
  have hr0 : 0 < r := zero_lt_one.trans hr
  set p₀ : ℝ := 1 + (p - 1) / r
  have hp₀_gt : 1 < p₀ := by dsimp only [p₀]; linarith [div_pos hp1 hr0]
  have hp₀_lt : p₀ < p := by
    have : (p - 1) / r < p - 1 := (div_lt_iff₀ hr0).mpr (by nlinarith)
    dsimp only [p₀]; linarith
  have hp₀_sub : p₀ - 1 = (p - 1) / r := by dsimp only [p₀]; ring
  set K₀ : ℝ := R ^ (p - 1) * K
  have hK₀_ge : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR hp1.le) hK
  refine ⟨p - p₀, K₀, sub_pos.mpr hp₀_lt, by rwa [sub_sub_cancel], hK₀_ge, fun ω hω hωK ↦ ?_⟩
  rw [sub_sub_cancel]
  have hAp : IsDiscreteAp p ω := ⟨hω, hp.le, hωK.trans_lt ENNReal.ofReal_lt_top⟩
  let σ : ℤ → ℝ := fun k ↦ (ω k) ^ (-(1 / (p - 1)))
  have hσ : IsDiscreteWeight σ := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) _
  have hσ_bd : discreteApChar q σ ≤ ENNReal.ofReal (K ^ (q - 1)) := by
    rw [show q = p / (p - 1) from rfl, discreteApChar_dual hp hω,
      ← ENNReal.ofReal_rpow_of_nonneg hK0.le hq1.le]
    exact ENNReal.rpow_le_rpow hωK hq1.le
  obtain ⟨hσRH, hσR_bd⟩ := hRH σ hσ hσ_bd
  have hRσ_le : discreteRHNorm r σ ≤ R := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hσR_bd
    rwa [ENNReal.toReal_ofReal (zero_le_one.trans hR), ← discreteRHNorm_def] at h
  have hKω_le : discreteApNorm p ω ≤ K := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hωK
    rwa [ENNReal.toReal_ofReal hK0.le, ← discreteApNorm_def] at h
  have hchar : discreteApChar p₀ ω ≤ ENNReal.ofReal K₀ := by
    rw [discreteApChar_le_iff hp₀_gt]
    intro J hJ
    have hcardJ : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    have hWJ : 0 ≤ discreteWeightSum ω J := hω.discreteWeightSum_nonneg J
    have hsum_eq : ∑ k ∈ J, (ω k) ^ (-(1 / (p₀ - 1))) = ∑ k ∈ J, (σ k) ^ r :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [σ]
        rw [← Real.rpow_mul (hω.nonneg k), hp₀_sub]
        congr 1; field_simp [hp1.ne', hr0.ne']
    have hSr : 0 ≤ ∑ k ∈ J, (σ k) ^ r :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hσ.nonneg k) r
    have hrh_avg := hσRH.rpow_avg_le hJ
    have hrh_pow := Real.rpow_le_rpow (by positivity) hrh_avg hp1.le
    rw [← Real.rpow_mul (by positivity),
      Real.mul_rpow (zero_le_one.trans (one_le_discreteRHNorm hσRH))
        (div_nonneg (hσ.discreteWeightSum_nonneg J) hcardJ.le),
      show 1 / r * (p - 1) = p₀ - 1 by rw [hp₀_sub]; ring] at hrh_pow
    rw [discreteApTerm_def, hsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpair := hAp.pairing_le_norm hp hJ
    change (discreteWeightSum ω J / (J.card : ℝ)) *
        (discreteWeightSum σ J / (J.card : ℝ)) ^ (p - 1) ≤ discreteApNorm p ω at hpair
    have hpow_R : discreteRHNorm r σ ^ (p - 1) ≤ R ^ (p - 1) :=
      Real.rpow_le_rpow (zero_le_one.trans (one_le_discreteRHNorm hσRH)) hRσ_le hp1.le
    calc (discreteWeightSum ω J / (J.card : ℝ)) *
          ((∑ k ∈ J, (σ k) ^ r) / (J.card : ℝ)) ^ (p₀ - 1)
        ≤ (discreteWeightSum ω J / (J.card : ℝ)) *
          (discreteRHNorm r σ ^ (p - 1) * (discreteWeightSum σ J / (J.card : ℝ)) ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left hrh_pow (div_nonneg hWJ hcardJ.le)
      _ = discreteRHNorm r σ ^ (p - 1) *
          ((discreteWeightSum ω J / (J.card : ℝ)) *
            (discreteWeightSum σ J / (J.card : ℝ)) ^ (p - 1)) := by ring
      _ ≤ R ^ (p - 1) * K :=
            mul_le_mul hpow_R (hpair.trans hKω_le)
              (mul_nonneg (div_nonneg hWJ hcardJ.le)
                (Real.rpow_nonneg (div_nonneg (hσ.discreteWeightSum_nonneg J) hcardJ.le) _))
              (Real.rpow_nonneg (zero_le_one.trans hR) _)
  exact ⟨⟨hω, hp₀_gt.le, hchar.trans_lt ENNReal.ofReal_lt_top⟩, hchar⟩

/-- Real-norm corollary of `exists_isDiscreteAp_lt_of_discreteApChar_le`. -/
theorem discreteApNorm_sub_le_of_discreteApChar_le {p K : ℝ} (hp : 1 < p) (hK : 1 ≤ K) :
    ∃ ε K₀ : ℝ, 0 < ε ∧ 1 < p - ε ∧ 1 ≤ K₀ ∧
      ∀ ω : ℤ → ℝ, IsDiscreteWeight ω → discreteApChar p ω ≤ ENNReal.ofReal K →
        IsDiscreteAp (p - ε) ω ∧ discreteApNorm (p - ε) ω ≤ K₀ := by
  obtain ⟨ε, K₀, hε, hlt, hK₀, hgen⟩ := exists_isDiscreteAp_lt_of_discreteApChar_le hp hK
  refine ⟨ε, K₀, hε, hlt, hK₀, fun ω hω hωK ↦ ?_⟩
  obtain ⟨hAp, hchar⟩ := hgen ω hω hωK
  refine ⟨hAp, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hchar
  rwa [ENNReal.toReal_ofReal (zero_le_one.trans hK₀), ← discreteApNorm_def] at h

/-! ### 3. Non-Vacuity and Endpoint Sharpness Witnesses -/

/-- Non-vacuity witness: on `p = 2` and `K = 1`, the uniform constants `(r, R)` and `(ε, K₀)` apply
to the constant-`1` weight `ω ≡ 1`. -/
theorem exists_isDiscreteRH_and_isDiscreteAp_lt_const_one :
    ∃ (r R ε K₀ : ℝ), 1 < r ∧ 1 ≤ R ∧ 0 < ε ∧ 1 < 2 - ε ∧ 1 ≤ K₀ ∧
      IsDiscreteRH r (fun _ : ℤ ↦ (1 : ℝ)) ∧
      discreteRHChar r (fun _ : ℤ ↦ (1 : ℝ)) ≤ ENNReal.ofReal R ∧
      IsDiscreteAp (2 - ε) (fun _ : ℤ ↦ (1 : ℝ)) ∧
      discreteApChar (2 - ε) (fun _ : ℤ ↦ (1 : ℝ)) ≤ ENNReal.ofReal K₀ := by
  have h1 : IsDiscreteWeight (fun _ : ℤ ↦ (1 : ℝ)) := fun _ ↦ zero_lt_one
  have hAp2 : discreteApChar 2 (fun _ : ℤ ↦ (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [discreteApChar_const (by norm_num) zero_lt_one, ENNReal.ofReal_one]
  obtain ⟨r, R, hr, hR, hRH⟩ :=
    exists_isDiscreteRH_of_discreteApChar_le (p := 2) (K := 1) (by norm_num) le_rfl
  obtain ⟨ε, K₀, hε, hlt, hK₀, hopen⟩ :=
    exists_isDiscreteAp_lt_of_discreteApChar_le (p := 2) (K := 1) (by norm_num) le_rfl
  exact ⟨r, R, ε, K₀, hr, hR, hε, hlt, hK₀,
    (hRH _ h1 hAp2).1, (hRH _ h1 hAp2).2, (hopen _ h1 hAp2).1, (hopen _ h1 hAp2).2⟩

/-- Endpoint sharpness at `p = 1`: open-endedness fails at `p = 1` because `IsDiscreteAp q ω`
requires `1 ≤ q`, so no `ε > 0` satisfies `IsDiscreteAp (1 - ε) ω`. -/
theorem not_exists_isDiscreteAp_lt_at_one (ω : ℤ → ℝ) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ IsDiscreteAp (1 - ε) ω := by
  rintro ⟨ε, hε, _, hq, _⟩
  linarith

end MeasureTheory
