module

public import PaperLib.NumberTheory.Farey.CylinderDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Continued-Fraction Tail Bounds, Orbit Cutoffs, and Equidistribution on Farey Sequences

This module builds on `PaperLib.NumberTheory.Farey.CylinderDiscrepancy` to establish:

1. **Deterministic Gauss-orbit and digit cutoffs** (`Rat.gaussMap_iterate_eq_zero_of_den_le`,
   `Rat.cfDigit_eq_zero_of_den_le`, `Rat.gaussMap_iterate_eq_zero_of_mem_openCylinder`);
2. **Single-step and all-tail large-digit bounds on cylinders**, truncated partial-quotient
   sum bounds, logarithmic denominator concentration (`log q / log Q → 1`), and total Gauss-orbit
   length bounds (`Rat.card_farey_openCylinder_filter_cfDigit_ge_le`,
   `Rat.card_farey_openCylinder_filter_exists_cfDigit_ge_le`,
   `Rat.sum_farey_openCylinder_min_cfDigit_le`,
   `Rat.tendsto_card_fareyFinset_filter_den_le_rpow_div`,
   `Rat.tendsto_card_fareyFinset_filter_abs_log_den_div_sub_ge`,
   `Rat.sum_fareyFinset_gaussMap_orbit_le`);
3. **Farey–Gauss equidistribution and characteristic-function bridge**
   (`Rat.tendsto_sum_fareyFinset_div_integral_of_piecewiseContinuous`,
   `Rat.tendsto_sum_fareyFinset_div_integral_of_continuousOn`,
   `Rat.tendsto_sum_fareyFinset_div_integral_of_continuousOn_Ioc`,
   `Rat.tendsto_sum_fareyFinset_prefixDigits_tail_div_integral`,
   `Rat.tendsto_sum_fareyFinset_prefixDigits_div_integral`,
   `Rat.tendsto_charFun_fareyFinset_prefixDigits_tail`).
-/

@[expose] public section

open scoped Finset

namespace Rat

/-! ### Deterministic Orbit Cutoffs and Tail Partial-Quotient Bounds -/

section TailBounds

private lemma rat_cast_abs_div {r : ℚ} (hr0 : 0 ≤ r) :
    (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
  have hpe : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0)
  rw [show (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) by exact_mod_cast (Rat.num_div_den r).symm, ← hpe]
  rfl

private lemma gaussMap_rat_one_step {r : ℚ} (hr0 : 0 < r) (_hr1 : r < 1) :
    let p : ℕ := r.num.natAbs; let q : ℕ := r.den
    let r₁ : ℚ := ((q % p : ℕ) : ℚ) / (p : ℚ)
    GenContFract.cfDigit (r : ℝ) 1 = q / p ∧ GenContFract.gaussMap (r : ℝ) = (r₁ : ℝ) ∧
      0 ≤ r₁ ∧ r₁ < 1 ∧ (r₁ ≠ 0 → r₁.den = p) ∧ r₁.den ≤ p ∧ r₁.num.natAbs ≤ q % p := by
  intro p q r₁
  have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr0.ne')
  have hr_eq : (r : ℝ) = (p : ℝ) / (q : ℝ) := rat_cast_abs_div hr0.le
  have hq_div : (q : ℝ) / (p : ℝ) = ((q / p : ℕ) : ℝ) + ((q % p : ℕ) : ℝ) / (p : ℝ) := by
    have hR : (q : ℝ) = (p : ℝ) * ((q / p : ℕ) : ℝ) + ((q % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod q p).symm
    rw [hR]; field_simp [(Nat.cast_pos (α := ℝ).mpr hp_pos).ne']
  have hmod_lt : q % p < p := Nat.mod_lt q hp_pos
  have hr₁_eq : (r₁ : ℝ) = ((q % p : ℕ) : ℝ) / (p : ℝ) := by push_cast [r₁]; rfl
  have hf0 : 0 ≤ (r₁ : ℝ) := by rw [hr₁_eq]; positivity
  have hf1 : (r₁ : ℝ) < 1 := by
    rw [hr₁_eq]; exact (div_lt_one (Nat.cast_pos.mpr hp_pos)).mpr (by exact_mod_cast hmod_lt)
  have hfl : ⌊(r : ℝ)⁻¹⌋ = ((q / p : ℕ) : ℤ) := by
    rw [hr_eq, inv_div, hq_div, Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨by linarith [show 0 ≤ ((q % p : ℕ) : ℝ) / (p : ℝ) by positivity],
      by linarith [show ((q % p : ℕ) : ℝ) / (p : ℝ) < 1 from
        (div_lt_one (Nat.cast_pos.mpr hp_pos)).mpr (by exact_mod_cast hmod_lt)]⟩
  have hdig : GenContFract.cfDigit (r : ℝ) 1 = q / p := by
    rw [GenContFract.cfDigit_succ, Function.iterate_zero_apply,
      GenContFract.gaussDigit_eq_floor_inv, hfl, Int.toNat_natCast]
  have hgm : GenContFract.gaussMap (r : ℝ) = (r₁ : ℝ) := by
    rw [GenContFract.gaussMap_eq_fract_inv, Int.fract_eq_iff]
    refine ⟨hf0, hf1, (q / p : ℕ), ?_⟩
    rw [hr₁_eq, hr_eq, inv_div, hq_div, Int.cast_natCast]; ring
  have hcop : Nat.Coprime (q % p) p := by
    have hc : Nat.Coprime p q := by simpa [p, q] using r.reduced
    rw [Nat.Coprime, Nat.gcd_rec p q] at hc; exact hc
  have hnd := nat_div_rat_num_den hp_pos hcop
  have hr₁_num : r₁.num = ((q % p : ℕ) : ℤ) := by simpa [r₁] using hnd.1
  have hr₁_den : r₁.den = p := by simpa [r₁] using hnd.2
  exact ⟨hdig, hgm, by positivity, (div_lt_one (Nat.cast_pos.mpr hp_pos)).mpr
      (by exact_mod_cast hmod_lt),
    fun _ ↦ hr₁_den, hr₁_den.le, by rw [hr₁_num, Int.natAbs_natCast]⟩

private lemma gaussMap_iterate_zero_add {n : ℕ} : GenContFract.gaussMap^[n] (0 : ℝ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, GenContFract.gaussMap_zero]

private lemma gaussMap_rat_iterate {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∃ s : ℚ, GenContFract.gaussMap^[m] (r : ℝ) = (s : ℝ) ∧ 0 ≤ s ∧ s < 1 ∧
      s.den ≤ r.den ∧ (0 < m → s ≠ 0 → s.den < r.den) := by
  induction m generalizing r with
  | zero => exact ⟨r, rfl, hr0, hr1, le_rfl, fun h ↦ by omega⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hr0 with rfl | hpos
    · refine ⟨0, by simp [gaussMap_iterate_zero_add], le_rfl, zero_lt_one,
        by simp, fun _ h ↦ absurd rfl h⟩
    · rcases gaussMap_rat_one_step hpos hr1 with ⟨_, hgm, hnn, hlt, hden, hden_le, _⟩
      set r₁ : ℚ := ((r.den % r.num.natAbs : ℕ) : ℚ) / (r.num.natAbs : ℚ)
      obtain ⟨s, hs_eq, hs0, hs1, hs_le, hs_lt⟩ := ih hnn hlt
      rw [Function.iterate_succ_apply, hgm]
      have hp_lt : r.num.natAbs < r.den := by
        have h1 : (r.num.natAbs : ℝ) / (r.den : ℝ) < 1 := by
          rw [← rat_cast_abs_div hpos.le]; exact_mod_cast hr1
        exact_mod_cast (div_lt_one (Nat.cast_pos (α := ℝ).mpr r.den_pos)).mp h1
      refine ⟨s, hs_eq, hs0, hs1, hs_le.trans (hden_le.trans hp_lt.le), fun _ hs_ne ↦ ?_⟩
      have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by
        rw [h0, Rat.cast_zero] at hs_eq
        have h0R : (s : ℝ) = (0 : ℝ) := hs_eq.symm.trans gaussMap_iterate_zero_add
        exact hs_ne (by exact_mod_cast h0R)
      have hr₁_den : r₁.den = r.num.natAbs := hden hr₁_ne
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hs_eqR : (s : ℝ) = (r₁ : ℝ) := by simpa using hs_eq.symm
        have hs_r₁ : s = r₁ := by exact_mod_cast hs_eqR
        rw [hs_r₁, hr₁_den]; exact hp_lt
      · exact (hs_lt hm_pos hs_ne).trans (hr₁_den ▸ hp_lt)

private lemma gaussMap_two_mul_iterate_rat {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    GenContFract.gaussMap^[2 * m] (r : ℝ) = 0 ∨
      ∃ s : ℚ, GenContFract.gaussMap^[2 * m] (r : ℝ) = (s : ℝ) ∧
        0 < s ∧ s < 1 ∧ 2 ^ m * s.den ≤ r.den := by
  induction m with
  | zero =>
    rcases eq_or_lt_of_le hr0 with rfl | hpos
    · exact Or.inl (by simp)
    · exact Or.inr ⟨r, rfl, hpos, hr1, by simp⟩
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply]
    rcases ih with h0 | ⟨s, hseq, hs0, hs1, hsden⟩
    · exact Or.inl (by rw [h0, Function.iterate_succ_apply', Function.iterate_one,
        GenContFract.gaussMap_zero, GenContFract.gaussMap_zero])
    · rw [hseq]; rcases gaussMap_rat_one_step hs0 hs1 with ⟨_, hgm1, hr₁0, hr₁1, _, _, _⟩
      set s₁ : ℚ := ((s.den % s.num.natAbs : ℕ) : ℚ) / (s.num.natAbs : ℚ)
      rw [Function.iterate_succ_apply', Function.iterate_one, hgm1]
      rcases eq_or_lt_of_le hr₁0 with hs1_0 | hs1_pos
      · exact Or.inl (by rw [← hs1_0, Rat.cast_zero, GenContFract.gaussMap_zero])
      · rcases gaussMap_rat_one_step hs1_pos hr₁1 with ⟨_, hgm2, hr₂0, hr₂1, hden2, _, _⟩
        set s₂ : ℚ := ((s₁.den % s₁.num.natAbs : ℕ) : ℚ) / (s₁.num.natAbs : ℚ)
        rw [hgm2]
        rcases eq_or_lt_of_le hr₂0 with hs2_0 | hs2_pos
        · exact Or.inl (by rw [← hs2_0, Rat.cast_zero])
        · have hp_pos : 0 < s.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hs0.ne')
          have hp_lt : s.num.natAbs < s.den := by
            have h1 : (s.num.natAbs : ℝ) / (s.den : ℝ) < 1 := by
              rw [← rat_cast_abs_div hs0.le]; exact_mod_cast hs1
            exact_mod_cast (div_lt_one (Nat.cast_pos (α := ℝ).mpr s.den_pos)).mp h1
          have h12 : 2 * s₂.den ≤ s.den := by
            have hd2 : s₂.den = s₁.num.natAbs := hden2 hs2_pos.ne'
            have hs1_num : s₁.num.natAbs ≤ s.den % s.num.natAbs :=
              (gaussMap_rat_one_step hs0 hs1).2.2.2.2.2.2
            have hmod : s.den % s.num.natAbs < s.num.natAbs := Nat.mod_lt s.den hp_pos
            have hdiv : 1 ≤ s.den / s.num.natAbs := Nat.div_pos hp_lt.le hp_pos
            have heq : s.den = s.num.natAbs * (s.den / s.num.natAbs) + s.den % s.num.natAbs :=
              (Nat.div_add_mod s.den s.num.natAbs).symm
            nlinarith
          exact Or.inr ⟨s₂, rfl, hs2_pos, hr₂1, by
            calc 2 ^ (m + 1) * s₂.den = 2 ^ m * (2 * s₂.den) := by ring
              _ ≤ 2 ^ m * s.den := Nat.mul_le_mul_left _ h12
              _ ≤ r.den := hsden⟩

/-- **Deterministic Gauss-orbit cutoff**: any rational `r ∈ [0, 1)` reaches `0` under
`gaussMap^[L]` once `L ≥ 2 * log (r.den + 2) / log 2 + 2`. -/
theorem gaussMap_iterate_eq_zero_of_den_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) {L : ℕ}
    (hL : 2 * Real.log ((r.den : ℝ) + 2) / Real.log 2 + 2 ≤ (L : ℝ)) :
    GenContFract.gaussMap^[L] (r : ℝ) = 0 := by
  set m : ℕ := L / 2
  have hm2 : 2 * m ≤ L := Nat.mul_div_le L 2
  have h1 : L ≤ 2 * m + 1 := by have := Nat.lt_div_mul_add (by omega : 0 < 2) (a := L); omega
  have hm_ge : (L : ℝ) - 1 ≤ 2 * (m : ℝ) := by
    linarith [show (L : ℝ) ≤ 2 * (m : ℝ) + 1 by exact_mod_cast h1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL' : 2 * (Real.log ((r.den : ℝ) + 2) / Real.log 2) + 2 ≤ (L : ℝ) := by
    simpa [mul_div_assoc] using hL
  have hm_log : Real.log ((r.den : ℝ) + 2) / Real.log 2 < (m : ℝ) := by linarith
  have hpow_gt : (r.den : ℝ) + 2 < (2 : ℝ) ^ m := by
    have hexp := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hm_log)
    rw [Real.exp_log (by positivity), show Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]] at hexp
    exact hexp
  have hpow_nat : r.den < 2 ^ m := by
    exact_mod_cast (by push_cast; linarith : (r.den : ℝ) < ((2 ^ m : ℕ) : ℝ))
  have hzero : GenContFract.gaussMap^[2 * m] (r : ℝ) = 0 := by
    rcases gaussMap_two_mul_iterate_rat hr0 hr1 m with h0 | ⟨s, _, _, _, hden⟩
    · exact h0
    · exfalso; have := Nat.mul_le_mul_left (2 ^ m) s.den_pos; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm2
  rw [hd, add_comm, Function.iterate_add_apply, hzero]; exact gaussMap_iterate_zero_add

/-- **Deterministic continued-fraction digit cutoff**: for `r ∈ [0, 1) ∩ ℚ`,
`cfDigit (r : ℝ) n = 0` for all `n ≥ 2 * log (r.den + 2) / log 2 + 3`. -/
theorem cfDigit_eq_zero_of_den_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n : ℕ}
    (hn : 2 * Real.log ((r.den : ℝ) + 2) / Real.log 2 + 3 ≤ (n : ℝ)) :
    GenContFract.cfDigit (r : ℝ) n = 0 := by
  have hlog_nn : 0 ≤ Real.log ((r.den : ℝ) + 2) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r.den]))
      (Real.log_pos (by norm_num)).le
  have hn' : 2 * (Real.log ((r.den : ℝ) + 2) / Real.log 2) + 3 ≤ (n : ℝ) := by
    simpa [mul_div_assoc] using hn
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [GenContFract.cfDigit_succ, gaussMap_iterate_eq_zero_of_den_le hr0 hr1
    (by push_cast at hn; linarith), GenContFract.gaussDigit_zero]; rfl

/-- **Deterministic cylinder orbit cutoff**: if `r ∈ fareyFinset Q` and
`(r : ℝ) ∈ openCylinder a k`, then `gaussMap^[k + L] (r : ℝ) = 0` whenever
`L ≥ 2 * log (Q / cfDenSeq a k + 2) / log 2 + 2`. -/
theorem gaussMap_iterate_eq_zero_of_mem_openCylinder {Q : ℕ} {a : ℕ → ℕ} {k L : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) {r : ℚ} (hrF : r ∈ fareyFinset Q)
    (hrCyl : (r : ℝ) ∈ GenContFract.openCylinder a k)
    (hL : 2 * Real.log ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) + 2) / Real.log 2 + 2 ≤
      (L : ℝ)) :
    GenContFract.gaussMap^[k + L] (r : ℝ) = 0 := by
  obtain ⟨⟨p', q'⟩, ⟨hmem, rfl⟩, -⟩ := (mem_fareyFinset_inter_openCylinder_iff ha).mp ⟨hrF, hrCyl⟩
  have hqk_pos : 1 ≤ GenContFract.cfDenSeq a k := GenContFract.one_le_cfDenSeq ha
  rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at hmem; rcases hmem with ⟨⟨hp', hpq', hsum⟩, hcop⟩
  have hq' : 0 < q' := hp'.trans hpq'
  have hrat_den : ((p' : ℚ) / (q' : ℚ)).den = q' := (nat_div_rat_num_den hq' hcop).2
  have hq'_le : (q' : ℝ) ≤ (Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hqk_pos)]
    exact_mod_cast (by dsimp only at hsum; omega : q' * GenContFract.cfDenSeq a k ≤ Q)
  have hL' : 2 * Real.log ((((p' : ℚ) / (q' : ℚ)).den : ℝ) + 2) / Real.log 2 + 2 ≤ (L : ℝ) := by
    rw [hrat_den]
    have hlog_le : Real.log ((q' : ℝ) + 2) ≤
        Real.log ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) + 2) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) q']) (by linarith)
    have hdiv := div_le_div_of_nonneg_right hlog_le
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have hL1 : 2 * (Real.log ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) + 2) / Real.log 2) + 2 ≤
        (L : ℝ) := by simpa [mul_div_assoc] using hL
    have hL2 : 2 * (Real.log ((q' : ℝ) + 2) / Real.log 2) + 2 ≤ (L : ℝ) := by linarith
    simpa [mul_div_assoc] using hL2
  rw [add_comm k L, Function.iterate_add_apply, gaussMap_iterate_cylinderMobiusRat ha hp' hpq']
  simpa using gaussMap_iterate_eq_zero_of_den_le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((div_lt_one (Nat.cast_pos.mpr hq')).mpr (by exact_mod_cast hpq')) hL'

/-- **Single-step large-digit bound on cylinders**:
`#{r ∈ F_Q ∩ I(a, k) : T ≤ cfDigit r (k + 1)} ≤ (Q / cfDenSeq a k)² / T`. -/
theorem card_farey_openCylinder_filter_cfDigit_ge_le {Q : ℕ} {a : ℕ → ℕ} {k T : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hT : 1 ≤ T) :
    (((by classical exact ((fareyFinset Q).filter fun r : ℚ ↦
        (r : ℝ) ∈ GenContFract.openCylinder a k ∧
          T ≤ GenContFract.cfDigit (r : ℝ) (k + 1)).card) : ℕ) : ℝ) ≤
      ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ)) ^ 2 / (T : ℝ) := by
  classical
  set qk : ℕ := GenContFract.cfDenSeq a k
  have hqk_pos : 1 ≤ qk := GenContFract.one_le_cfDenSeq ha
  set M : ℕ := Q / qk
  set S : Finset (ℕ × ℕ) := Finset.Icc 1 (M / T) ×ˢ Finset.Icc 1 M
  set Fcyl := (fareyFinset Q).filter fun r : ℚ ↦
    (r : ℝ) ∈ GenContFract.openCylinder a k ∧ T ≤ GenContFract.cfDigit (r : ℝ) (k + 1)
  have hkey : ∀ r, r ∈ Fcyl → ∃! pq : ℕ × ℕ,
      pq ∈ coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q ∧
        r = cylinderMobiusRat a k pq.1 pq.2 := fun r hr ↦
    (mem_fareyFinset_inter_openCylinder_iff ha).mp
      ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
  let g : ℚ → ℕ × ℕ := fun r ↦ if hr : r ∈ Fcyl then Classical.choose (hkey r hr) else (0, 0)
  have hcard_le : Fcyl.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro r hr; have hr_mem : r ∈ Fcyl := Finset.mem_coe.mp hr
      have hr' := Finset.mem_filter.mp hr_mem
      have hg_eq : g r = Classical.choose (hkey r hr_mem) := by simp only [g, hr_mem, ↓reduceDIte]
      have hspec := Classical.choose_spec (hkey r hr_mem)
      set pq := Classical.choose (hkey r hr_mem)
      have hmem := hspec.1.1; rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at hmem
      rcases hmem with ⟨⟨hp', hpq', hsum⟩, hcop⟩
      have hq' : 0 < pq.2 := hp'.trans hpq'
      have hdig : GenContFract.cfDigit (r : ℝ) (k + 1) = pq.2 / pq.1 := by
        rw [hspec.1.2, cfDigit_add_cylinderMobiusRat ha hp' hpq' le_rfl]
        have h := (gaussMap_rat_one_step
          (div_pos (Nat.cast_pos.mpr hp') (Nat.cast_pos.mpr hq'))
          ((div_lt_one (Nat.cast_pos.mpr hq')).mpr (by exact_mod_cast hpq'))).1
        have hnd := nat_div_rat_num_den hq' hcop
        have h1 : ((pq.1 : ℚ) / (pq.2 : ℚ)).num.natAbs = pq.1 := by
          simpa using congrArg Int.natAbs hnd.1
        simpa [h1, hnd.2] using h
      have hq'_le : pq.2 ≤ M := (Nat.le_div_iff_mul_le hqk_pos).mpr (by omega)
      have hp'_le : pq.1 ≤ M / T := by
        have hTp : T * pq.1 ≤ pq.2 := by
          rw [hdig] at hr'
          exact (Nat.mul_le_mul_right pq.1 hr'.2.2).trans (Nat.div_mul_le_self pq.2 pq.1)
        exact (Nat.le_div_iff_mul_le hT).mpr (by rw [mul_comm]; exact hTp.trans hq'_le)
      rw [hg_eq]
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp', hp'_le⟩, Finset.mem_Icc.mpr ⟨hq', hq'_le⟩⟩)
    · intro r₁ hr₁ r₂ hr₂ heq
      have hm₁ : r₁ ∈ Fcyl := Finset.mem_coe.mp hr₁
      have hm₂ : r₂ ∈ Fcyl := Finset.mem_coe.mp hr₂
      have heq1 : g r₁ = Classical.choose (hkey r₁ hm₁) := by simp only [g, hm₁, ↓reduceDIte]
      have heq2 : g r₂ = Classical.choose (hkey r₂ hm₂) := by simp only [g, hm₂, ↓reduceDIte]
      have h1 := (Classical.choose_spec (hkey r₁ hm₁)).1.2
      have h2 := (Classical.choose_spec (hkey r₂ hm₂)).1.2
      rw [h1, h2, ← heq1, ← heq2, heq]
  have hS_card : (S.card : ℝ) = ((M / T : ℕ) : ℝ) * (M : ℝ) := by
    simp only [S, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
  have hM_le : (M : ℝ) ≤ (Q : ℝ) / (qk : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hqk_pos)]; exact_mod_cast Nat.div_mul_le_self Q qk
  have hMT_le : ((M / T : ℕ) : ℝ) ≤ (M : ℝ) / (T : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hT)]; exact_mod_cast Nat.div_mul_le_self M T
  calc (Fcyl.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hcard_le
    _ = ((M / T : ℕ) : ℝ) * (M : ℝ) := hS_card
    _ ≤ ((M : ℝ) / (T : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_right hMT_le (Nat.cast_nonneg _)
    _ = (M : ℝ) ^ 2 / (T : ℝ) := by ring
    _ ≤ ((Q : ℝ) / (qk : ℝ)) ^ 2 / (T : ℝ) :=
        div_le_div_of_nonneg_right (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) M]) hM_le)
          (Nat.cast_nonneg _)

private lemma cfNumSeqInt_zero_lt_cfDenSeq {b : ℕ → ℕ} {m : ℕ}
    (hb : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ b j) (hm : m ≠ 1) :
    GenContFract.cfNumSeqInt 0 b m < (GenContFract.cfDenSeq b m : ℤ) := by
  match m with
  | 0 => simp
  | 1 => exact absurd rfl hm
  | 2 =>
    have hb1 : 1 ≤ b 1 := hb 1 le_rfl (by omega)
    have hb2 : 1 ≤ b 2 := hb 2 (by omega) le_rfl
    have hnum : GenContFract.cfNumSeqInt 0 b 2 = (b 2 : ℤ) := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, GenContFract.cfNumSeqInt_add_two]; simp
    have hden : GenContFract.cfDenSeq b 2 = b 2 * b 1 + 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, GenContFract.cfDenSeq_add_two]; simp
    rw [hnum, hden]; push_cast; nlinarith
  | k + 3 =>
    have hb1 : ∀ j, 1 ≤ j → j ≤ k + 2 → 1 ≤ b j := fun j h1 h2 ↦ hb j h1 (by omega)
    have hlt2 := cfNumSeqInt_zero_lt_cfDenSeq hb1 (by omega)
    have hle1 : GenContFract.cfNumSeqInt 0 b (k + 1) ≤ (GenContFract.cfDenSeq b (k + 1) : ℤ) := by
      rcases eq_or_ne (k + 1) 1 with h1 | hne
      · rw [h1, GenContFract.cfNumSeqInt_one, GenContFract.cfDenSeq_one, zero_mul, zero_add]
        exact_mod_cast hb 1 le_rfl (by omega)
      · exact (cfNumSeqInt_zero_lt_cfDenSeq (fun j h1 h2 ↦ hb j h1 (by omega)) hne).le
    have hbk3 : (1 : ℤ) ≤ (b (k + 3) : ℤ) := by exact_mod_cast hb (k + 3) (by omega) le_rfl
    rw [GenContFract.cfNumSeqInt_add_two, GenContFract.cfDenSeq_add_two]; push_cast; nlinarith

private lemma cfNumSeqInt_zero_nonneg {b : ℕ → ℕ} (m : ℕ) :
    0 ≤ GenContFract.cfNumSeqInt 0 b m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [GenContFract.cfNumSeqInt_add_two]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hb : (0 : ℤ) ≤ (b (k + 2) : ℤ) := Int.natCast_nonneg _
      nlinarith

private lemma cassini_num_uniq {qm qm1 : ℕ} {s : ℤ} {p₁ p₁' p₂ p₂' : ℤ}
    (hqm : 1 ≤ qm) (hcop : Nat.Coprime qm qm1)
    (hp₁0 : 0 ≤ p₁) (hp₁ : p₁ < qm) (hp₂0 : 0 ≤ p₂) (hp₂ : p₂ < qm)
    (h1 : p₁' * (qm : ℤ) - p₁ * (qm1 : ℤ) = s)
    (h2 : p₂' * (qm : ℤ) - p₂ * (qm1 : ℤ) = s) :
    p₁ = p₂ ∧ p₁' = p₂' := by
  have heqZ : (p₂' - p₁') * (qm : ℤ) = (p₂ - p₁) * (qm1 : ℤ) := by linarith
  have hdvd_mul : (qm : ℤ) ∣ (p₂ - p₁) * (qm1 : ℤ) := ⟨p₂' - p₁', by linarith⟩
  have hcopZ : IsCoprime (qm : ℤ) (qm1 : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact hcop
  have hdvd : (qm : ℤ) ∣ (p₂ - p₁) := hcopZ.dvd_of_dvd_mul_right hdvd_mul
  have habs : |p₂ - p₁| < (qm : ℤ) := by rw [abs_lt]; constructor <;> omega
  have hzero : p₂ - p₁ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  have hq0 : (p₂' - p₁') * (qm : ℤ) = 0 := by rw [heqZ, hzero, zero_mul]
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hq0 with h | h
  · exact ⟨by omega, by omega⟩
  · exfalso; exact absurd h (by omega)

private lemma coprime_cfDenSeq_prev {b : ℕ → ℕ} (m : ℕ) :
    Nat.Coprime (GenContFract.cfDenSeq b m) (GenContFract.cfDenPrev b m) := by
  have hcas := GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub b m
  have hci : IsCoprime (GenContFract.cfDenSeq b m : ℤ) (GenContFract.cfDenPrev b m : ℤ) := by
    refine ⟨(-1 : ℤ) ^ m * GenContFract.cfNumZeroPrev b m,
      -((-1 : ℤ) ^ m * GenContFract.cfNumSeqInt 0 b m), ?_⟩
    have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by rw [← mul_pow]; simp
    calc ((-1 : ℤ) ^ m * GenContFract.cfNumZeroPrev b m) * (GenContFract.cfDenSeq b m : ℤ) +
          -((-1 : ℤ) ^ m * GenContFract.cfNumSeqInt 0 b m) * (GenContFract.cfDenPrev b m : ℤ)
        = (-1 : ℤ) ^ m * (GenContFract.cfNumZeroPrev b m * (GenContFract.cfDenSeq b m : ℤ) -
            GenContFract.cfNumSeqInt 0 b m * (GenContFract.cfDenPrev b m : ℤ)) := by ring
      _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ m := by rw [hcas]
      _ = 1 := hpow
  rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at hci

private lemma cfNumSeqInt_zero_cfDigit_eq {x : ℝ} (m : ℕ) :
    GenContFract.cfNumSeqInt 0 (GenContFract.cfDigit x) m =
      (GenContFract.cfNumSeq (GenContFract.cfDigit x) m : ℤ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [GenContFract.cfDigit_zero]
    | 1 => simp [GenContFract.cfDigit_zero]
    | k + 2 =>
      rw [GenContFract.cfNumSeqInt_add_two, GenContFract.cfNumSeq_add_two]
      push_cast [ih (k + 1) (by omega), ih k (by omega)]; rfl

private lemma one_le_cfDigit_of_gaussMap_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {m : ℕ}
    (hm : 0 < GenContFract.gaussMap^[m] x) :
    ∀ i, 1 ≤ i → i ≤ m → 1 ≤ GenContFract.cfDigit x i := by
  intro i hi1 him
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hgm_ne : GenContFract.gaussMap^[k] x ≠ 0 := fun h0 ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ m)
    have : GenContFract.gaussMap^[m] x = 0 := by
      rw [hd, add_comm, Function.iterate_add_apply, h0, gaussMap_iterate_zero_add]
    linarith
  have hgm_mem := GenContFract.iterate_gaussMap_mem_Ico (⟨hx0, hx1⟩ : x ∈ Set.Ico 0 1) k
  have hgm_pos : 0 < GenContFract.gaussMap^[k] x := lt_of_le_of_ne hgm_mem.1 hgm_ne.symm
  rw [GenContFract.cfDigit_succ, GenContFract.gaussDigit_eq_floor_inv]
  have hfl : (1 : ℤ) ≤ ⌊(GenContFract.gaussMap^[k] x)⁻¹⌋ :=
    Int.le_floor.mpr (by rw [Int.cast_one, one_le_inv₀ hgm_pos]; exact hgm_mem.2.le)
  omega

private lemma rat_div_coprime_inj {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hc₁ : Nat.Coprime p₁ q₁) (hc₂ : Nat.Coprime p₂ q₂)
    (heq : (p₁ : ℝ) / (q₁ : ℝ) = (p₂ : ℝ) / (q₂ : ℝ)) : (p₁, q₁) = (p₂, q₂) := by
  have hrat : (p₁ : ℚ) / (q₁ : ℚ) = (p₂ : ℚ) / (q₂ : ℚ) := by
    apply Rat.cast_injective (α := ℝ); push_cast; exact heq
  have h1 := nat_div_rat_num_den hq₁ hc₁
  have h2 := nat_div_rat_num_den hq₂ hc₂
  exact Prod.ext (Int.ofNat.inj (by have h := congrArg Rat.num hrat; rwa [h1.1, h2.1] at h))
    (by have h := congrArg Rat.den hrat; rwa [h1.2, h2.2] at h)

private lemma card_coprime_triple_digit_ge_le (M T : ℕ) (hM : 1 ≤ M) (hT : 1 ≤ T)
    (P : Finset (ℕ × ℕ × ℕ))
    (hP : ∀ x ∈ P, 0 < x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ M ∧ Nat.Coprime x.1 x.2.1 ∧
      1 ≤ x.2.2 ∧ T ≤ GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ)) x.2.2) :
    (P.card : ℝ) ≤ 4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ) := by
  classical
  let tagSet : ℕ → Finset (Option (ℕ × ℕ × Bool)) := fun v ↦
    {none} ∪ ((Finset.Icc 1 (M / v)).biUnion fun qm ↦
      (Finset.Icc 1 qm).biUnion fun qm1 ↦ {some (qm, qm1, false), some (qm, qm1, true)})
  let B : Finset (ℕ × ℕ × Option (ℕ × ℕ × Bool)) :=
    (Finset.Icc 1 M).biUnion fun v ↦
      (Finset.Icc 1 (v / T)).biUnion fun u ↦ (tagSet v).image fun tag ↦ (v, u, tag)
  have hspec_it : ∀ x ∈ P, ∃ s : ℚ,
      GenContFract.gaussMap^[x.2.2 - 1] ((x.1 : ℝ) / (x.2.1 : ℝ)) = (s : ℝ) ∧
        0 < s ∧ s < 1 ∧ s.den ≤ x.2.1 ∧
        (0 < x.2.2 - 1 → s.den < x.2.1) ∧
        GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ)) x.2.2 = s.den / s.num.natAbs := by
    intro x hx
    rcases hP x hx with ⟨hx1, hxlt, _, hxcop, hj1, hdigT⟩
    have hr0 : (0 : ℚ) ≤ (x.1 : ℚ) / (x.2.1 : ℚ) := by positivity
    have hr1 : (x.1 : ℚ) / (x.2.1 : ℚ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr (hx1.trans hxlt))).mpr (by exact_mod_cast hxlt)
    have hr_den : ((x.1 : ℚ) / (x.2.1 : ℚ)).den = x.2.1 :=
      (nat_div_rat_num_den (hx1.trans hxlt) hxcop).2
    obtain ⟨s, hseq, hs0, hs1, hsle, hslt⟩ := gaussMap_rat_iterate hr0 hr1 (x.2.2 - 1)
    have hseq' : GenContFract.gaussMap^[x.2.2 - 1] ((x.1 : ℝ) / (x.2.1 : ℝ)) = (s : ℝ) := by
      simpa using hseq
    have hs_pos : 0 < s := by
      refine lt_of_le_of_ne hs0 (fun h0 ↦ ?_)
      have hdig0 : GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ)) x.2.2 = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj1
        rw [hm, Nat.add_sub_cancel] at hseq'
        rw [hm, GenContFract.cfDigit_succ, hseq', ← h0, Rat.cast_zero,
          GenContFract.gaussDigit_zero]; rfl
      omega
    have hstep1 := (gaussMap_rat_one_step hs_pos hs1).1
    have hdig_s : GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ)) x.2.2 = s.den / s.num.natAbs := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj1
      rw [hm, Nat.add_sub_cancel] at hseq'
      rw [hm, GenContFract.cfDigit_succ, hseq']
      simpa [GenContFract.cfDigit_succ] using hstep1
    exact ⟨s, hseq', hs_pos, hs1, hr_den ▸ hsle, fun hm ↦ hr_den ▸ hslt hm hs_pos.ne', hdig_s⟩
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × Option (ℕ × ℕ × Bool) := fun x ↦
    if hx : x ∈ P then
      let s := Classical.choose (hspec_it x hx)
      let m := x.2.2 - 1
      let rR : ℝ := (x.1 : ℝ) / (x.2.1 : ℝ)
      (s.den, s.num.natAbs, if m = 0 then none else
        some (GenContFract.cfDenSeq (GenContFract.cfDigit rR) m,
          GenContFract.cfDenPrev (GenContFract.cfDigit rR) m, decide (m % 2 = 1)))
    else (0, 0, none)
  have hcard_le : P.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      have hx_mem : x ∈ P := Finset.mem_coe.mp hx
      have hf_eq : f x = (Classical.choose (hspec_it x hx_mem) |>.den,
          (Classical.choose (hspec_it x hx_mem)).num.natAbs,
          if x.2.2 - 1 = 0 then none else some
            (GenContFract.cfDenSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) (x.2.2 - 1),
              GenContFract.cfDenPrev (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) (x.2.2 - 1),
              decide ((x.2.2 - 1) % 2 = 1))) := by simp only [f, hx_mem, ↓reduceDIte]
      set s := Classical.choose (hspec_it x hx_mem)
      obtain ⟨hseq, hs0, hs1, hsle, _, hdig_s⟩ := Classical.choose_spec (hspec_it x hx_mem)
      rcases hP x hx_mem with ⟨hx1, hxlt, hxM, hxcop, hj1, hdigT⟩
      have hsd_pos : 0 < s.den := s.den_pos
      have hsn_pos : 0 < s.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hs0.ne')
      have hsn_le : s.num.natAbs ≤ s.den / T := by
        have h1 : T ≤ s.den / s.num.natAbs := hdig_s ▸ hdigT
        have h2 : T * s.num.natAbs ≤ s.den :=
          (Nat.mul_le_mul_right s.num.natAbs h1).trans (Nat.div_mul_le_self s.den s.num.natAbs)
        exact (Nat.le_div_iff_mul_le hT).mpr (by rw [mul_comm]; exact h2)
      rw [hf_eq]
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨s.den,
        Finset.mem_Icc.mpr ⟨hsd_pos, hsle.trans hxM⟩,
        Finset.mem_biUnion.mpr ⟨s.num.natAbs, Finset.mem_Icc.mpr ⟨hsn_pos, hsn_le⟩,
          Finset.mem_image.mpr ⟨_, ?_, rfl⟩⟩⟩)
      by_cases hm0 : x.2.2 - 1 = 0
      · simp [hm0, tagSet]
      · simp only [hm0, ↓reduceIte, tagSet, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_Icc]
        right
        have hm1 : 1 ≤ x.2.2 - 1 := Nat.one_le_iff_ne_zero.mpr hm0
        have hr0 : (0 : ℝ) ≤ (x.1 : ℝ) / (x.2.1 : ℝ) := by positivity
        have hr1 : (x.1 : ℝ) / (x.2.1 : ℝ) < 1 :=
          (div_lt_one (Nat.cast_pos.mpr (hx1.trans hxlt))).mpr (by exact_mod_cast hxlt)
        have hd_pos : ∀ k, 1 ≤ k → k ≤ x.2.2 - 1 →
            1 ≤ GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ)) k :=
          one_le_cfDigit_of_gaussMap_pos hr0 hr1 (by rw [hseq]; exact_mod_cast hs0)
        set m := x.2.2 - 1
        set qm := GenContFract.cfDenSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m
        set qm1 := GenContFract.cfDenPrev (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m
        have hmob := GenContFract.eq_mobius_gaussMap (Set.mem_Ico.mpr ⟨hr0, hr1⟩) hm1 hd_pos
        rw [hseq, rat_cast_abs_div hs0.le] at hmob
        have hqm_pos : 1 ≤ qm := GenContFract.one_le_cfDenSeq hd_pos
        have hqm1_pos : 1 ≤ qm1 := by
          rcases eq_or_ne m 1 with h1 | hne
          · rw [show qm1 = GenContFract.cfDenPrev _ m from rfl, h1, GenContFract.cfDenPrev_one]
          · rw [show qm1 = GenContFract.cfDenSeq _ (m - 1) from
              GenContFract.cfDenPrev_eq_sub_one _ hm1]
            exact GenContFract.one_le_cfDenSeq fun j h1 h2 ↦ hd_pos j h1 (by omega)
        have hqm1_le : qm1 ≤ qm := GenContFract.cfDenPrev_le_cfDenSeq hd_pos
        have hrec_den : x.2.1 = s.den * qm + s.num.natAbs * qm1 := by
          have hcas := GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub
            (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m
          set pm : ℤ :=
            GenContFract.cfNumSeqInt 0 (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m
          set pm1 : ℤ :=
            GenContFract.cfNumZeroPrev (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m
          have hpm_eq : pm =
              (GenContFract.cfNumSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m : ℤ) :=
            cfNumSeqInt_zero_cfDigit_eq m
          have hpm1_eq : pm1 =
              (GenContFract.cfNumSeq
                (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) (m - 1) : ℤ) := by
            rw [show pm1 = GenContFract.cfNumZeroPrev _ m from rfl,
              GenContFract.cfNumZeroPrev_eq_sub_one _ hm1, cfNumSeqInt_zero_cfDigit_eq]
          have hqm1_eq : (qm1 : ℝ) =
              (GenContFract.cfDenSeq
                (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) (m - 1) : ℝ) := by
            exact_mod_cast GenContFract.cfDenPrev_eq_sub_one _ hm1
          have hP_eq : ((x.1 : ℝ) / (x.2.1 : ℝ)) =
              ((s.den : ℝ) * (pm : ℝ) + (s.num.natAbs : ℝ) * (pm1 : ℝ)) /
                ((s.den : ℝ) * (qm : ℝ) + (s.num.natAbs : ℝ) * (qm1 : ℝ)) := by
            rw [hmob, ← hqm1_eq, hpm_eq, hpm1_eq]
            set p1 :=
              (GenContFract.cfNumSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m : ℝ)
            set p0 :=
              (GenContFract.cfNumSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) (m - 1) : ℝ)
            change (p1 + (s.num.natAbs : ℝ) / (s.den : ℝ) * p0) /
                ((qm : ℝ) + (s.num.natAbs : ℝ) / (s.den : ℝ) * (qm1 : ℝ)) =
              ((s.den : ℝ) * p1 + (s.num.natAbs : ℝ) * p0) /
                ((s.den : ℝ) * (qm : ℝ) + (s.num.natAbs : ℝ) * (qm1 : ℝ))
            field_simp [(Nat.cast_pos (α := ℝ).mpr hsd_pos).ne']
          set N := s.den *
              GenContFract.cfNumSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) m +
            s.num.natAbs *
              GenContFract.cfNumSeq (GenContFract.cfDigit ((x.1 : ℝ) / (x.2.1 : ℝ))) (m - 1)
          set D := s.den * qm + s.num.natAbs * qm1
          have hcopND : Nat.Coprime N D := by
            have hcasN : pm1 * (qm : ℤ) - pm * (qm1 : ℤ) = (-1 : ℤ) ^ m := hcas
            have hN_cast : (N : ℤ) = (s.den : ℤ) * pm + (s.num.natAbs : ℤ) * pm1 := by
              push_cast [N, hpm_eq, hpm1_eq]; rfl
            have hD_cast : (D : ℤ) = (s.den : ℤ) * (qm : ℤ) + (s.num.natAbs : ℤ) * (qm1 : ℤ) := by
              push_cast [D]; rfl
            have hsc : IsCoprime (s.num.natAbs : ℤ) (s.den : ℤ) := by
              rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]; exact s.reduced
            obtain ⟨u, v, huv⟩ := hsc
            have h1 : (-1 : ℤ) ^ m * ((qm : ℤ) * (N : ℤ) - pm * (D : ℤ)) = (s.num.natAbs : ℤ) := by
              rw [show (qm : ℤ) * (N : ℤ) - pm * (D : ℤ) =
                  (s.num.natAbs : ℤ) * (pm1 * (qm : ℤ) - pm * (qm1 : ℤ)) by
                rw [hN_cast, hD_cast]; ring, hcasN, mul_comm (s.num.natAbs : ℤ), ← mul_assoc,
                ← mul_pow]; simp
            have h2 : (-1 : ℤ) ^ m * (pm1 * (D : ℤ) - (qm1 : ℤ) * (N : ℤ)) = (s.den : ℤ) := by
              rw [show pm1 * (D : ℤ) - (qm1 : ℤ) * (N : ℤ) =
                  (s.den : ℤ) * (pm1 * (qm : ℤ) - pm * (qm1 : ℤ)) by
                rw [hN_cast, hD_cast]; ring, hcasN, mul_comm (s.den : ℤ), ← mul_assoc,
                ← mul_pow]; simp
            have hcopZ : IsCoprime (N : ℤ) (D : ℤ) :=
              ⟨u * ((-1 : ℤ) ^ m * (qm : ℤ)) + v * (-((-1 : ℤ) ^ m * (qm1 : ℤ))),
                u * (-((-1 : ℤ) ^ m * pm)) + v * ((-1 : ℤ) ^ m * pm1),
                by linear_combination u * h1 + v * h2 + huv⟩
            rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at hcopZ
          have hND_eq := rat_div_coprime_inj (hx1.trans hxlt)
            (Nat.add_pos_left (Nat.mul_pos hsd_pos hqm_pos) _) hxcop hcopND
            (by push_cast [N, D, hpm_eq, hpm1_eq] at hP_eq ⊢; exact hP_eq)
          exact (Prod.mk.inj hND_eq).2
        have hqm_le : qm ≤ M / s.den :=
          (Nat.le_div_iff_mul_le hsd_pos).mpr (by
            have h1 : s.den * qm ≤ x.2.1 := by omega
            have h2 : qm * s.den ≤ x.2.1 := by rw [mul_comm]; exact h1
            exact h2.trans hxM)
        refine ⟨qm, ⟨hqm_pos, hqm_le⟩, qm1, ⟨hqm1_pos, hqm1_le⟩, ?_⟩
        by_cases hpar : m % 2 = 1 <;> simp [hpar]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hm₁ : x₁ ∈ P := Finset.mem_coe.mp hx₁
      have hm₂ : x₂ ∈ P := Finset.mem_coe.mp hx₂
      have hf₁ : f x₁ = ((Classical.choose (hspec_it x₁ hm₁)).den,
          (Classical.choose (hspec_it x₁ hm₁)).num.natAbs,
          if x₁.2.2 - 1 = 0 then none else some
            (GenContFract.cfDenSeq (GenContFract.cfDigit ((x₁.1 : ℝ) / (x₁.2.1 : ℝ))) (x₁.2.2 - 1),
              GenContFract.cfDenPrev
                (GenContFract.cfDigit ((x₁.1 : ℝ) / (x₁.2.1 : ℝ))) (x₁.2.2 - 1),
              decide ((x₁.2.2 - 1) % 2 = 1))) := by simp only [f, hm₁, ↓reduceDIte]
      have hf₂ : f x₂ = ((Classical.choose (hspec_it x₂ hm₂)).den,
          (Classical.choose (hspec_it x₂ hm₂)).num.natAbs,
          if x₂.2.2 - 1 = 0 then none else some
            (GenContFract.cfDenSeq (GenContFract.cfDigit ((x₂.1 : ℝ) / (x₂.2.1 : ℝ))) (x₂.2.2 - 1),
              GenContFract.cfDenPrev
                (GenContFract.cfDigit ((x₂.1 : ℝ) / (x₂.2.1 : ℝ))) (x₂.2.2 - 1),
              decide ((x₂.2.2 - 1) % 2 = 1))) := by simp only [f, hm₂, ↓reduceDIte]
      rw [hf₁, hf₂] at heq
      set s₁ := Classical.choose (hspec_it x₁ hm₁); set s₂ := Classical.choose (hspec_it x₂ hm₂)
      obtain ⟨hseq₁, hs₁0, hs₁1, _, _, _⟩ := Classical.choose_spec (hspec_it x₁ hm₁)
      obtain ⟨hseq₂, hs₂0, hs₂1, _, _, _⟩ := Classical.choose_spec (hspec_it x₂ hm₂)
      have heq_sd : s₁.den = s₂.den := (Prod.mk.inj heq).1
      have heq_sn : s₁.num.natAbs = s₂.num.natAbs := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have heq_tag := (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hs_eq : s₁ = s₂ := Rat.ext (by
        have h1 : (s₁.num.natAbs : ℤ) = s₁.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hs₁0.le)
        have h2 : (s₂.num.natAbs : ℤ) = s₂.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hs₂0.le)
        omega) heq_sd
      rcases hP x₁ hm₁ with ⟨hx1₁, hxlt₁, _, hxcop₁, hj1₁, _⟩
      rcases hP x₂ hm₂ with ⟨hx1₂, hxlt₂, _, hxcop₂, hj1₂, _⟩
      have hpq_eq : (x₁.1, x₁.2.1) = (x₂.1, x₂.2.1) := by
        by_cases hm0₁ : x₁.2.2 - 1 = 0 <;> by_cases hm0₂ : x₂.2.2 - 1 = 0
        · have h1 : GenContFract.gaussMap^[0] ((x₁.1 : ℝ) / (x₁.2.1 : ℝ)) = (s₁ : ℝ) := hm0₁ ▸ hseq₁
          have h2 : GenContFract.gaussMap^[0] ((x₂.1 : ℝ) / (x₂.2.1 : ℝ)) = (s₂ : ℝ) := hm0₂ ▸ hseq₂
          simp only [Function.iterate_zero_apply] at h1 h2
          exact rat_div_coprime_inj (hx1₁.trans hxlt₁) (hx1₂.trans hxlt₂) hxcop₁ hxcop₂
            (by rw [h1, h2, hs_eq])
        · simp [hm0₁, hm0₂] at heq_tag
        · simp [hm0₁, hm0₂] at heq_tag
        · simp only [hm0₁, hm0₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq_tag
          rcases heq_tag with ⟨hqm_eq, hqm1_eq, hpar_eq⟩
          set m₁ := x₁.2.2 - 1; set m₂ := x₂.2.2 - 1
          have hm1₁ : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hm0₁
          have hm1₂ : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr hm0₂
          set b₁ := GenContFract.cfDigit ((x₁.1 : ℝ) / (x₁.2.1 : ℝ))
          set b₂ := GenContFract.cfDigit ((x₂.1 : ℝ) / (x₂.2.1 : ℝ))
          have hr0₁ : (0 : ℝ) ≤ (x₁.1 : ℝ) / (x₁.2.1 : ℝ) := by positivity
          have hr1₁ : (x₁.1 : ℝ) / (x₁.2.1 : ℝ) < 1 :=
            (div_lt_one (Nat.cast_pos.mpr (hx1₁.trans hxlt₁))).mpr (by exact_mod_cast hxlt₁)
          have hr0₂ : (0 : ℝ) ≤ (x₂.1 : ℝ) / (x₂.2.1 : ℝ) := by positivity
          have hr1₂ : (x₂.1 : ℝ) / (x₂.2.1 : ℝ) < 1 :=
            (div_lt_one (Nat.cast_pos.mpr (hx1₂.trans hxlt₂))).mpr (by exact_mod_cast hxlt₂)
          have hb1₁ := one_le_cfDigit_of_gaussMap_pos hr0₁ hr1₁ (by rw [hseq₁]; exact_mod_cast hs₁0)
          have hb1₂ := one_le_cfDigit_of_gaussMap_pos hr0₂ hr1₂ (by rw [hseq₂]; exact_mod_cast hs₂0)
          have hcas₁ := GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub b₁ m₁
          have hcas₂ := GenContFract.cfNumZeroPrev_mul_cfDenSeq_sub b₂ m₂
          have hpow_eq : (-1 : ℤ) ^ m₁ = (-1 : ℤ) ^ m₂ := by
            have hdec : decide (m₁ % 2 = 1) = decide (m₂ % 2 = 1) := hpar_eq
            rcases Nat.mod_two_eq_zero_or_one m₁ with hm₁e | hm₁o <;>
              rcases Nat.mod_two_eq_zero_or_one m₂ with hm₂e | hm₂o
            · rw [Even.neg_one_pow (Nat.even_iff.mpr hm₁e),
                Even.neg_one_pow (Nat.even_iff.mpr hm₂e)]
            · simp [hm₁e, hm₂o] at hdec
            · simp [hm₁o, hm₂e] at hdec
            · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hm₁o),
                Odd.neg_one_pow (Nat.odd_iff.mpr hm₂o)]
          set qm := GenContFract.cfDenSeq b₁ m₁
          have hqm_pos : 1 ≤ qm := GenContFract.one_le_cfDenSeq hb1₁
          have hpm_eq : GenContFract.cfNumSeqInt 0 b₁ m₁ = GenContFract.cfNumSeqInt 0 b₂ m₂ ∧
              GenContFract.cfNumZeroPrev b₁ m₁ = GenContFract.cfNumZeroPrev b₂ m₂ := by
            rcases Nat.lt_or_ge qm 2 with hq1 | hq2
            · have hm₁_1 : m₁ = 1 := by
                have h := GenContFract.le_cfDenSeq hb1₁
                change m₁ ≤ qm at h; omega
              have hm₂_1 : m₂ = 1 := by
                have h := GenContFract.le_cfDenSeq hb1₂
                change m₂ ≤ GenContFract.cfDenSeq b₂ m₂ at h; omega
              rw [hm₁_1, hm₂_1]
              simp only [GenContFract.cfNumSeqInt_one, zero_mul, zero_add,
                GenContFract.cfNumZeroPrev_one, and_self]
            · have hp₁_lt : GenContFract.cfNumSeqInt 0 b₁ m₁ < (qm : ℤ) := by
                rcases eq_or_ne m₁ 1 with h1 | hne
                · rw [h1, GenContFract.cfNumSeqInt_one, zero_mul, zero_add]
                  exact_mod_cast (by omega : 1 < qm)
                · exact cfNumSeqInt_zero_lt_cfDenSeq hb1₁ hne
              have hp₂_lt : GenContFract.cfNumSeqInt 0 b₂ m₂ < (qm : ℤ) := by
                rcases eq_or_ne m₂ 1 with h2 | hne
                · rw [h2, GenContFract.cfNumSeqInt_one, zero_mul, zero_add]
                  exact_mod_cast (by omega : 1 < qm)
                · rw [hqm_eq]; exact cfNumSeqInt_zero_lt_cfDenSeq hb1₂ hne
              rw [← hqm_eq, ← hqm1_eq, ← hpow_eq] at hcas₂
              exact cassini_num_uniq hqm_pos (coprime_cfDenSeq_prev m₁)
                (cfNumSeqInt_zero_nonneg m₁) hp₁_lt (cfNumSeqInt_zero_nonneg m₂) hp₂_lt hcas₁ hcas₂
          have hmob₁ := GenContFract.eq_mobius_gaussMap (Set.mem_Ico.mpr ⟨hr0₁, hr1₁⟩) hm1₁ hb1₁
          have hmob₂ := GenContFract.eq_mobius_gaussMap (Set.mem_Ico.mpr ⟨hr0₂, hr1₂⟩) hm1₂ hb1₂
          have hseq₂' : GenContFract.gaussMap^[m₂] ((x₂.1 : ℝ) / (x₂.2.1 : ℝ)) = (s₁ : ℝ) :=
            hseq₂.trans (congrArg (Rat.cast : ℚ → ℝ) hs_eq.symm)
          rw [hseq₁] at hmob₁; rw [hseq₂'] at hmob₂
          have hpm1_r : (GenContFract.cfNumSeq b₁ m₁ : ℝ) =
              (GenContFract.cfNumSeqInt 0 b₁ m₁ : ℝ) := by
            exact_mod_cast (cfNumSeqInt_zero_cfDigit_eq m₁).symm
          have hpm2_r : (GenContFract.cfNumSeq b₂ m₂ : ℝ) =
              (GenContFract.cfNumSeqInt 0 b₂ m₂ : ℝ) := by
            exact_mod_cast (cfNumSeqInt_zero_cfDigit_eq m₂).symm
          have hpp1_r : (GenContFract.cfNumSeq b₁ (m₁ - 1) : ℝ) =
              (GenContFract.cfNumZeroPrev b₁ m₁ : ℝ) := by
            rw [GenContFract.cfNumZeroPrev_eq_sub_one _ hm1₁]
            exact_mod_cast (cfNumSeqInt_zero_cfDigit_eq (m₁ - 1)).symm
          have hpp2_r : (GenContFract.cfNumSeq b₂ (m₂ - 1) : ℝ) =
              (GenContFract.cfNumZeroPrev b₂ m₂ : ℝ) := by
            rw [GenContFract.cfNumZeroPrev_eq_sub_one _ hm1₂]
            exact_mod_cast (cfNumSeqInt_zero_cfDigit_eq (m₂ - 1)).symm
          have hqp1_r : (GenContFract.cfDenSeq b₁ (m₁ - 1) : ℝ) =
              (GenContFract.cfDenPrev b₁ m₁ : ℝ) := by
            exact_mod_cast (GenContFract.cfDenPrev_eq_sub_one _ hm1₁).symm
          have hqp2_r : (GenContFract.cfDenSeq b₂ (m₂ - 1) : ℝ) =
              (GenContFract.cfDenPrev b₂ m₂ : ℝ) := by
            exact_mod_cast (GenContFract.cfDenPrev_eq_sub_one _ hm1₂).symm
          have hreal_eq : (x₁.1 : ℝ) / (x₁.2.1 : ℝ) = (x₂.1 : ℝ) / (x₂.2.1 : ℝ) := by
            rw [hmob₁, hmob₂, hpm1_r, hpm2_r, hpp1_r, hpp2_r, hqp1_r, hqp2_r,
              show GenContFract.cfDenSeq (GenContFract.cfDigit ((x₁.1 : ℝ) / (x₁.2.1 : ℝ))) m₁ = qm
                from rfl,
              show GenContFract.cfDenSeq (GenContFract.cfDigit ((x₂.1 : ℝ) / (x₂.2.1 : ℝ))) m₂ = qm
                from hqm_eq.symm,
              hqm1_eq, hpm_eq.1, hpm_eq.2,
              show ((Classical.choose (hspec_it x₁ hm₁) : ℚ) : ℝ) = (s₁ : ℝ) from rfl, hs_eq]
          exact rat_div_coprime_inj (hx1₁.trans hxlt₁) (hx1₂.trans hxlt₂)
            hxcop₁ hxcop₂ hreal_eq
      have hratR : (x₁.1 : ℝ) / (x₁.2.1 : ℝ) = (x₂.1 : ℝ) / (x₂.2.1 : ℝ) := by
        rw [(Prod.mk.inj hpq_eq).1, (Prod.mk.inj hpq_eq).2]
      have hj_eq : x₁.2.2 = x₂.2.2 := by
        have h1 : GenContFract.gaussMap^[x₁.2.2 - 1] ((x₁.1 : ℝ) / (x₁.2.1 : ℝ)) = (s₁ : ℝ) := hseq₁
        have h2 : GenContFract.gaussMap^[x₂.2.2 - 1] ((x₁.1 : ℝ) / (x₁.2.1 : ℝ)) = (s₁ : ℝ) := by
          rw [hratR]; exact hseq₂.trans (congrArg (Rat.cast : ℚ → ℝ) hs_eq.symm)
        have hlt_absurd : ∀ {a b : ℕ} {s : ℚ}, 0 < s → s < 1 →
            GenContFract.gaussMap^[a] ((x₁.1 : ℝ) / (x₁.2.1 : ℝ)) = (s : ℝ) →
            GenContFract.gaussMap^[b] ((x₁.1 : ℝ) / (x₁.2.1 : ℝ)) = (s : ℝ) →
            a < b → False := fun {a b s} hs0 hs1 ha hb hab ↦ by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ b - a)
          have hba : b = (d + 1) + a := by omega
          rw [hba, Function.iterate_add_apply, ha] at hb
          obtain ⟨s', hs'_eq, _, _, _, hs'_lt⟩ := gaussMap_rat_iterate hs0.le hs1 (d + 1)
          have hs'_R : (s' : ℝ) = (s : ℝ) := hs'_eq.symm.trans hb
          have hs'_s : s' = s := by exact_mod_cast hs'_R
          have hlt := hs'_lt (by omega) (by rw [hs'_s]; exact hs0.ne')
          rw [hs'_s] at hlt; exact lt_irrefl _ hlt
        rcases lt_trichotomy (x₁.2.2 - 1) (x₂.2.2 - 1) with hlt | heq_m | hgt
        · exact absurd hlt (fun h ↦ hlt_absurd hs₁0 hs₁1 h1 h2 h)
        · omega
        · exact absurd hgt (fun h ↦ hlt_absurd hs₁0 hs₁1 h2 h1 h)
      exact Prod.ext (Prod.mk.inj hpq_eq).1 (Prod.ext (Prod.mk.inj hpq_eq).2 hj_eq)
  have hB_card : (B.card : ℝ) ≤ 4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ) := by
    have htag_card : ∀ v ∈ Finset.Icc 1 M, (tagSet v).card ≤ 3 * (M / v) ^ 2 := by
      intro v hv
      have hK : 1 ≤ M / v := Nat.div_pos (Finset.mem_Icc.mp hv).2 (Finset.mem_Icc.mp hv).1
      have hbi : ((Finset.Icc 1 (M / v)).biUnion fun qm ↦
          (Finset.Icc 1 qm).biUnion fun qm1 ↦ {some (qm, qm1, false), some (qm, qm1, true)}).card ≤
          2 * ∑ qm ∈ Finset.Icc 1 (M / v), qm := by
        rw [Finset.mul_sum]
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun qm _ ↦ ?_)
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ qm1 ∈ Finset.Icc 1 qm,
              ({some (qm, qm1, false), some (qm, qm1, true)} : Finset _).card
            ≤ ∑ _qm1 ∈ Finset.Icc 1 qm, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
          _ = 2 * qm := by simp [Nat.card_Icc, mul_comm]
      have hsum_id : 2 * ∑ qm ∈ Finset.Icc 1 (M / v), qm = (M / v) * (M / v + 1) := by
        have hIcc : ∑ qm ∈ Finset.Icc 1 (M / v), qm = ∑ qm ∈ Finset.range (M / v + 1), qm := by
          rw [Nat.range_succ_eq_Icc_zero,
            ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le (M / v)),
            Finset.sum_insert (by simp)]
          simp
        rw [hIcc, mul_comm 2 _, Finset.sum_range_id_mul_two]; simp [mul_comm]
      calc (tagSet v).card ≤ ({none} : Finset _).card + _ := Finset.card_union_le _ _
        _ ≤ 1 + (M / v) * (M / v + 1) := by rw [Finset.card_singleton]; omega
        _ ≤ 3 * (M / v) ^ 2 := by nlinarith
    have hB_le : (B.card : ℝ) ≤
        ∑ v ∈ Finset.Icc 1 M, ((v / T : ℕ) : ℝ) * (3 * ((M / v : ℕ) : ℝ) ^ 2) := by
      have hnat : B.card ≤ ∑ v ∈ Finset.Icc 1 M, (v / T) * (3 * (M / v) ^ 2) := by
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun v hv ↦ ?_)
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ u ∈ Finset.Icc 1 (v / T), ((tagSet v).image fun tag ↦ (v, u, tag)).card
            ≤ ∑ _u ∈ Finset.Icc 1 (v / T), (tagSet v).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ ≤ ∑ _u ∈ Finset.Icc 1 (v / T), 3 * (M / v) ^ 2 :=
              Finset.sum_le_sum fun _ _ ↦ htag_card v hv
          _ = (v / T) * (3 * (M / v) ^ 2) := by simp [Nat.card_Icc]
      exact_mod_cast hnat
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hH : (harmonic M : ℝ) ≤ Real.log ((M : ℝ) + 2) + 1 := by
      linarith [harmonic_le_one_add_log M,
        Real.log_le_log (Nat.cast_pos.mpr hM) (by linarith : (M : ℝ) ≤ (M : ℝ) + 2)]
    have hH_eq : (harmonic M : ℝ) = ∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    calc (B.card : ℝ) ≤
          ∑ v ∈ Finset.Icc 1 M, ((v / T : ℕ) : ℝ) * (3 * ((M / v : ℕ) : ℝ) ^ 2) := hB_le
      _ ≤ ∑ v ∈ Finset.Icc 1 M, ((v : ℝ) / (T : ℝ)) * (3 * ((M : ℝ) / (v : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hv).1
          have hvT : ((v / T : ℕ) : ℝ) ≤ (v : ℝ) / (T : ℝ) := by
            rw [le_div_iff₀ hTpos]; exact_mod_cast Nat.div_mul_le_self v T
          have hMv : ((M / v : ℕ) : ℝ) ≤ (M : ℝ) / (v : ℝ) := by
            rw [le_div_iff₀ hvpos]; exact_mod_cast Nat.div_mul_le_self M v
          gcongr
      _ = (3 * (M : ℝ) ^ 2 / (T : ℝ)) * ∑ v ∈ Finset.Icc 1 M, 1 / (v : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hv).1
          field_simp [hTpos.ne', hvpos.ne']
      _ = (3 * (M : ℝ) ^ 2 / (T : ℝ)) * (harmonic M : ℝ) := by rw [hH_eq]
      _ ≤ (3 * (M : ℝ) ^ 2 / (T : ℝ)) * (Real.log ((M : ℝ) + 2) + 1) := by gcongr
      _ ≤ 4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ) := by
          rw [show 3 * (M : ℝ) ^ 2 / (T : ℝ) * (Real.log ((M : ℝ) + 2) + 1) =
              3 * ((M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ)) by ring,
            show 4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ) =
              4 * ((M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ)) by ring]
          linarith [show 0 ≤ (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (T : ℝ) by
            have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] :
              (1 : ℝ) ≤ (M : ℝ) + 2)
            positivity]
  exact (Nat.cast_le.mpr hcard_le).trans hB_card

/-- **All-tail large-digit bound on cylinders**:
`#{r ∈ F_Q ∩ I(a, k) : ∃ j ≥ k + 1, T ≤ cfDigit r j} ≤
  4 * (Q / q_k)² * (log (Q / q_k + 2) + 1) / T`. -/
theorem card_farey_openCylinder_filter_exists_cfDigit_ge_le {Q : ℕ} {a : ℕ → ℕ} {k T : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hT : 1 ≤ T) :
    (((by classical exact ((fareyFinset Q).filter fun r : ℚ ↦
        (r : ℝ) ∈ GenContFract.openCylinder a k ∧
          ∃ j, k + 1 ≤ j ∧ T ≤ GenContFract.cfDigit (r : ℝ) j).card) : ℕ) : ℝ) ≤
      4 * ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ)) ^ 2 *
        (Real.log ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) + 2) + 1) / (T : ℝ) := by
  classical
  set qk : ℕ := GenContFract.cfDenSeq a k
  have hqk_pos : 1 ≤ qk := GenContFract.one_le_cfDenSeq ha
  set M : ℕ := Q / qk
  set Fcyl := (fareyFinset Q).filter fun r : ℚ ↦
    (r : ℝ) ∈ GenContFract.openCylinder a k ∧
      ∃ j, k + 1 ≤ j ∧ T ≤ GenContFract.cfDigit (r : ℝ) j
  rcases eq_or_ne M 0 with hM0 | hMne
  · have hempty : Fcyl = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
      obtain ⟨⟨p', q'⟩, ⟨hmem, _⟩, -⟩ := (mem_fareyFinset_inter_openCylinder_iff ha).mp
        ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
      rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at hmem
      have : q' ≤ M := (Nat.le_div_iff_mul_le hqk_pos).mpr (by dsimp only at hmem; omega)
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1 := by
      linarith [Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) / (qk : ℝ) by positivity] :
        (1 : ℝ) ≤ (Q : ℝ) / (qk : ℝ) + 2)]
    positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hMne
  have hkey : ∀ r, r ∈ Fcyl → ∃! pq : ℕ × ℕ,
      pq ∈ coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q ∧
        r = cylinderMobiusRat a k pq.1 pq.2 := fun r hr ↦
    (mem_fareyFinset_inter_openCylinder_iff ha).mp
      ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
  let g : ℚ → ℕ × ℕ × ℕ := fun r ↦ if hr : r ∈ Fcyl then
    let pq := Classical.choose (hkey r hr)
    let j₀ := Nat.find (Finset.mem_filter.mp hr).2.2
    (pq.1, pq.2, j₀ - k) else (0, 0, 0)
  let P : Finset (ℕ × ℕ × ℕ) := Fcyl.image g
  have hcard_eq : Fcyl.card = P.card := by
    symm; refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq ↦ ?_
    have hm₁ : r₁ ∈ Fcyl := Finset.mem_coe.mp hr₁
    have hm₂ : r₂ ∈ Fcyl := Finset.mem_coe.mp hr₂
    have heq1 : g r₁ = ((Classical.choose (hkey r₁ hm₁)).1, (Classical.choose (hkey r₁ hm₁)).2,
        Nat.find (Finset.mem_filter.mp hm₁).2.2 - k) := by simp only [g, hm₁, ↓reduceDIte]
    have heq2 : g r₂ = ((Classical.choose (hkey r₂ hm₂)).1, (Classical.choose (hkey r₂ hm₂)).2,
        Nat.find (Finset.mem_filter.mp hm₂).2.2 - k) := by simp only [g, hm₂, ↓reduceDIte]
    rw [heq1, heq2] at heq
    have h1 := (Classical.choose_spec (hkey r₁ hm₁)).1.2
    have h2 := (Classical.choose_spec (hkey r₂ hm₂)).1.2
    rw [h1, h2, (Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).1]
  have hP_bnd := card_coprime_triple_digit_ge_le M T hM1 hT P (fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hg : g r = ((Classical.choose (hkey r hr)).1, (Classical.choose (hkey r hr)).2,
        Nat.find (Finset.mem_filter.mp hr).2.2 - k) := by simp only [g, hr, ↓reduceDIte]
    rw [hg]
    have hspec := Classical.choose_spec (hkey r hr)
    set pq := Classical.choose (hkey r hr)
    have hmem := hspec.1.1; rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at hmem
    rcases hmem with ⟨⟨hp', hpq', hsum⟩, hcop⟩
    have hj₀_spec := Nat.find_spec (Finset.mem_filter.mp hr).2.2
    set j₀ := Nat.find (Finset.mem_filter.mp hr).2.2
    have hj₀_ge : 1 ≤ j₀ - k := by omega
    have hdig : GenContFract.cfDigit ((pq.1 : ℝ) / (pq.2 : ℝ)) (j₀ - k) =
        GenContFract.cfDigit (r : ℝ) j₀ := by
      rw [hspec.1.2, ← cfDigit_add_cylinderMobiusRat ha hp' hpq' hj₀_ge,
        Nat.add_sub_cancel' (by omega : k ≤ j₀)]
    exact ⟨hp', hpq', (Nat.le_div_iff_mul_le hqk_pos).mpr
      (by change pq.2 * qk ≤ Q; omega), hcop, hj₀_ge, hdig ▸ hj₀_spec.2⟩)
  have hM_le : (M : ℝ) ≤ (Q : ℝ) / (qk : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hqk_pos)]; exact_mod_cast Nat.div_mul_le_self Q qk
  have hlog_le : Real.log ((M : ℝ) + 2) + 1 ≤ Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1 := by
    gcongr
  rw [hcard_eq]
  refine hP_bnd.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) M]) hM_le) (by norm_num))
    hlog_le (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] :
      (1 : ℝ) ≤ (M : ℝ) + 2)]) (by positivity)

/-- **Truncated tail partial-quotient sum bound on cylinders**: for `T ≥ 1`,
`∑_{r ∈ F_Q ∩ I(a, k)} ∑_{j = k + 1}^N min (cfDigit r j) T ≤
  4 * (Q / q_k)² * (log (Q / q_k + 2) + 1) * (log T + 1)`. -/
theorem sum_farey_openCylinder_min_cfDigit_le {Q N : ℕ} {a : ℕ → ℕ} {k T : ℕ}
    [DecidablePred fun r : ℚ ↦ (r : ℝ) ∈ GenContFract.openCylinder a k]
    (ha : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a j) (hT : 1 ≤ T) :
    ∑ r ∈ ((fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) ∈ GenContFract.openCylinder a k),
      ∑ j ∈ Finset.Icc (k + 1) N, (min (GenContFract.cfDigit (r : ℝ) j) T : ℝ) ≤
      4 * ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ)) ^ 2 *
        (Real.log ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) + 2) + 1) *
        (Real.log (T : ℝ) + 1) := by
  classical
  convert_to ∑ r ∈ ((fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) ∈ GenContFract.openCylinder a k),
      ∑ j ∈ Finset.Icc (k + 1) N, (min (GenContFract.cfDigit (r : ℝ) j) T : ℝ) ≤
      4 * ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ)) ^ 2 *
        (Real.log ((Q : ℝ) / (GenContFract.cfDenSeq a k : ℝ) + 2) + 1) *
        (Real.log (T : ℝ) + 1) using 3
  set qk : ℕ := GenContFract.cfDenSeq a k
  have hqk_pos : 1 ≤ qk := GenContFract.one_le_cfDenSeq ha
  set M : ℕ := Q / qk
  set Fcyl := (fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) ∈ GenContFract.openCylinder a k
  have hmin_eq : ∀ d : ℕ, (min d T : ℝ) = ∑ t ∈ Finset.Icc 1 T, if t ≤ d then (1 : ℝ) else 0 := by
    intro d
    have hfilt : (Finset.Icc 1 T).filter (fun t ↦ t ≤ d) = Finset.Icc 1 (min d T) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_boole, hfilt, Nat.card_Icc]
    exact_mod_cast (by omega : min d T + 1 - 1 = min d T)
  rcases eq_or_ne M 0 with hM0 | hMne
  · have hempty : Fcyl = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro r hr
      obtain ⟨⟨p', q'⟩, ⟨hmem, _⟩, -⟩ := (mem_fareyFinset_inter_openCylinder_iff ha).mp
        ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
      rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at hmem
      have : q' ≤ M := (Nat.le_div_iff_mul_le hqk_pos).mpr (by dsimp only at hmem; omega)
      omega
    rw [hempty, Finset.sum_empty]
    have hlog1 : 0 ≤ Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1 := by
      linarith [Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) / (qk : ℝ) by positivity] :
        (1 : ℝ) ≤ (Q : ℝ) / (qk : ℝ) + 2)]
    have hlog2 : 0 ≤ Real.log (T : ℝ) + 1 := by
      linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hT)]
    positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hMne
  have hkey : ∀ r, r ∈ Fcyl → ∃! pq : ℕ × ℕ,
      pq ∈ coprimeTriangle (GenContFract.cfDenSeq a k) (GenContFract.cfDenPrev a k) Q ∧
        r = cylinderMobiusRat a k pq.1 pq.2 := fun r hr ↦
    (mem_fareyFinset_inter_openCylinder_iff ha).mp
      ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩
  have hswap : ∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc (k + 1) N,
        (min (GenContFract.cfDigit (r : ℝ) j) T : ℝ) =
      ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc (k + 1) N,
        if t ≤ GenContFract.cfDigit (r : ℝ) j then (1 : ℝ) else 0 := by
    simp_rw [hmin_eq, Finset.sum_comm (s := Finset.Icc (k + 1) N), Finset.sum_comm (s := Fcyl)]
  rw [hswap]
  have hper_t : ∀ t ∈ Finset.Icc 1 T,
      (∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc (k + 1) N,
        if t ≤ GenContFract.cfDigit (r : ℝ) j then (1 : ℝ) else 0) ≤
      4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (t : ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    let g : ℚ × ℕ → ℕ × ℕ × ℕ := fun p ↦ if hp : p.1 ∈ Fcyl then
      let pq := Classical.choose (hkey p.1 hp)
      (pq.1, pq.2, p.2 - k) else (0, 0, 0)
    let S_t := (Fcyl ×ˢ Finset.Icc (k + 1) N).filter fun p ↦ t ≤ GenContFract.cfDigit (p.1 : ℝ) p.2
    let P_t := S_t.image g
    have hcard_eq : S_t.card = P_t.card := by
      symm; refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      have hm₁ : p₁.1 ∈ Fcyl :=
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).1
      have hm₂ : p₂.1 ∈ Fcyl :=
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).1
      have hj₁ : k + 1 ≤ p₁.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1).2).1
      have hj₂ : k + 1 ≤ p₂.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1).2).1
      have hg1 : g p₁ = ((Classical.choose (hkey p₁.1 hm₁)).1,
          (Classical.choose (hkey p₁.1 hm₁)).2, p₁.2 - k) := by simp only [g, hm₁, ↓reduceDIte]
      have hg2 : g p₂ = ((Classical.choose (hkey p₂.1 hm₂)).1,
          (Classical.choose (hkey p₂.1 hm₂)).2, p₂.2 - k) := by simp only [g, hm₂, ↓reduceDIte]
      rw [hg1, hg2] at heq
      have h1 := (Classical.choose_spec (hkey p₁.1 hm₁)).1.2
      have h2 := (Classical.choose_spec (hkey p₂.1 hm₂)).1.2
      exact Prod.ext
        (by rw [h1, h2, (Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).1])
        (by have := (Prod.mk.inj (Prod.mk.inj heq).2).2; omega)
    have hsum_eq : (∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc (k + 1) N,
        if t ≤ GenContFract.cfDigit (r : ℝ) j then (1 : ℝ) else 0) = (S_t.card : ℝ) := by
      rw [← Finset.sum_product']
      simp [S_t, Finset.sum_boole]
    have hP_bnd := card_coprime_triple_digit_ge_le M t hM1 ht1 P_t (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨⟨r, j⟩, hmem, rfl⟩
      have hrj := Finset.mem_filter.mp hmem
      have hr := (Finset.mem_product.mp hrj.1).1
      have hj := (Finset.mem_Icc.mp (Finset.mem_product.mp hrj.1).2).1
      have hg : g (r, j) = ((Classical.choose (hkey r hr)).1,
          (Classical.choose (hkey r hr)).2, j - k) := by simp only [g, hr, ↓reduceDIte]
      rw [hg]
      have hspec := Classical.choose_spec (hkey r hr)
      set pq := Classical.choose (hkey r hr)
      have htri := hspec.1.1; rw [mem_coprimeTriangle_iff_of_pos hqk_pos] at htri
      rcases htri with ⟨⟨hp', hpq', hsum⟩, hcop⟩
      have hj_ge : 1 ≤ j - k := by omega
      have hdig : GenContFract.cfDigit ((pq.1 : ℝ) / (pq.2 : ℝ)) (j - k) =
          GenContFract.cfDigit (r : ℝ) j := by
        rw [hspec.1.2, ← cfDigit_add_cylinderMobiusRat ha hp' hpq' hj_ge,
          Nat.add_sub_cancel' (by omega : k ≤ j)]
      exact ⟨hp', hpq', (Nat.le_div_iff_mul_le hqk_pos).mpr
        (by change pq.2 * qk ≤ Q; omega), hcop, hj_ge, hdig ▸ hrj.2⟩)
    rwa [hsum_eq, hcard_eq]
  have hharm : (harmonic T : ℝ) ≤ Real.log (T : ℝ) + 1 := by linarith [harmonic_le_one_add_log T]
  have hH_eq : (harmonic T : ℝ) = ∑ t ∈ Finset.Icc 1 T, 1 / (t : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hM_le : (M : ℝ) ≤ (Q : ℝ) / (qk : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hqk_pos)]; exact_mod_cast Nat.div_mul_le_self Q qk
  have hlog_le : Real.log ((M : ℝ) + 2) + 1 ≤ Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1 := by
    gcongr
  calc ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc (k + 1) N,
        (if t ≤ GenContFract.cfDigit (r : ℝ) j then (1 : ℝ) else 0)
      ≤ ∑ t ∈ Finset.Icc 1 T, 4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) / (t : ℝ) :=
        Finset.sum_le_sum hper_t
    _ = 4 * (M : ℝ) ^ 2 * (Real.log ((M : ℝ) + 2) + 1) * (harmonic T : ℝ) := by
        rw [hH_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ 4 * ((Q : ℝ) / (qk : ℝ)) ^ 2 * (Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1) *
        (Real.log (T : ℝ) + 1) := by
        have hlog1 : 0 ≤ Real.log ((M : ℝ) + 2) + 1 := by
          linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M] :
            (1 : ℝ) ≤ (M : ℝ) + 2)]
        have hlog2 : 0 ≤ Real.log ((Q : ℝ) / (qk : ℝ) + 2) + 1 := by
          linarith [Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (Q : ℝ) / (qk : ℝ) by positivity] :
            (1 : ℝ) ≤ (Q : ℝ) / (qk : ℝ) + 2)]
        have hlogT : 0 ≤ Real.log (T : ℝ) + 1 := by
          linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hT)]
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) M]) hM_le) (by norm_num))
          hlog_le hlog1 (by positivity)) hharm
          (by rw [hH_eq]; exact Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- **Logarithmic denominator concentration (power bound)**: for every `δ > 0`,
`#{r ∈ F_Q : r.den ≤ Q^{1 - δ}} / #(F_Q) → 0` as `Q → ∞`. -/
theorem tendsto_card_fareyFinset_filter_den_le_rpow_div {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun Q : ℕ ↦
      (((fareyFinset Q).filter fun r : ℚ ↦ (r.den : ℝ) ≤ (Q : ℝ) ^ (1 - δ)).card : ℝ) /
        ((fareyFinset Q).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun Q : ℕ ↦
      8 * (Q : ℝ) ^ (-(2 * δ)) + 4 * (Q : ℝ) ^ (-2 : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * δ)).comp tendsto_natCast_atTop_atTop
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  set M : ℕ := ⌊(Q : ℝ) ^ (1 - δ)⌋₊
  have hsub : ((fareyFinset Q).filter fun r : ℚ ↦ (r.den : ℝ) ≤ (Q : ℝ) ^ (1 - δ)) ⊆
      fareyFinset M := by
    intro r hr; rw [Finset.mem_filter, mem_fareyFinset] at hr
    rw [mem_fareyFinset]
    exact ⟨hr.1.1, Nat.le_floor hr.2⟩
  have hcard_M : ((fareyFinset M).card : ℝ) ≤ 2 * (M : ℝ) ^ 2 + 1 := by
    rcases eq_or_ne M 0 with hM0 | hMne
    · have hempty : fareyFinset M = ∅ := by
        ext r; simp only [mem_fareyFinset, Finset.notMem_empty, iff_false, not_and]
        intro _ _; have := r.den_pos; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · have := card_fareyFinset_le_two_sq (Nat.one_le_iff_ne_zero.mpr hMne); linarith
  have hM_le : (M : ℝ) ≤ (Q : ℝ) ^ (1 - δ) := Nat.floor_le (by positivity)
  have hF_lb : (Q : ℝ) ^ 2 / 4 ≤ ((fareyFinset Q).card : ℝ) := quarter_sq_le_card_fareyFinset hQ
  have hpow : ((Q : ℝ) ^ (1 - δ)) ^ 2 = (Q : ℝ) ^ (2 - 2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]; congr 1; ring
  have heq1 : (Q : ℝ) ^ (2 - 2 * δ) / (Q : ℝ) ^ 2 = (Q : ℝ) ^ (-(2 * δ)) := by
    rw [← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_sub hQpos]; congr 1; ring
  have heq2 : 1 / (Q : ℝ) ^ 2 = (Q : ℝ) ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_natCast (Q : ℝ) 2, ← Real.rpow_neg hQpos.le]; norm_num
  calc ((((fareyFinset Q).filter fun r : ℚ ↦ (r.den : ℝ) ≤ (Q : ℝ) ^ (1 - δ)).card : ℝ) /
        ((fareyFinset Q).card : ℝ))
      ≤ ((fareyFinset M).card : ℝ) / ((Q : ℝ) ^ 2 / 4) :=
        div_le_div₀ (by positivity) (Nat.cast_le.mpr (Finset.card_le_card hsub))
          (by positivity) hF_lb
    _ ≤ (2 * (M : ℝ) ^ 2 + 1) / ((Q : ℝ) ^ 2 / 4) :=
        div_le_div_of_nonneg_right hcard_M (by positivity)
    _ ≤ (2 * ((Q : ℝ) ^ (1 - δ)) ^ 2 + 1) / ((Q : ℝ) ^ 2 / 4) := by gcongr
    _ = 8 * (Q : ℝ) ^ (-(2 * δ)) + 4 * (Q : ℝ) ^ (-2 : ℝ) := by
        rw [hpow, show (2 * (Q : ℝ) ^ (2 - 2 * δ) + 1) / ((Q : ℝ) ^ 2 / 4) =
            8 * ((Q : ℝ) ^ (2 - 2 * δ) / (Q : ℝ) ^ 2) + 4 * (1 / (Q : ℝ) ^ 2) by ring,
          heq1, heq2]

/-- **Logarithmic denominator concentration**: for every `ε > 0`,
`#{r ∈ F_Q : ε ≤ |log r.den / log Q - 1|} / #(F_Q) → 0` as `Q → ∞`. -/
theorem tendsto_card_fareyFinset_filter_abs_log_den_div_sub_ge {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun Q : ℕ ↦
      (((fareyFinset Q).filter fun r : ℚ ↦
          ε ≤ |Real.log (r.den : ℝ) / Real.log (Q : ℝ) - 1|).card : ℝ) /
        ((fareyFinset Q).card : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_card_fareyFinset_filter_den_le_rpow_div hε)
  filter_upwards [Filter.eventually_ge_atTop 2] with Q hQ
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun r hr ↦ ?_))
    (Nat.cast_nonneg _)
  rw [Finset.mem_filter] at hr ⊢
  refine ⟨hr.1, ?_⟩
  have hQ1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
  have hlogQ : 0 < Real.log (Q : ℝ) := Real.log_pos hQ1
  have hr_den_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hr_den_le : (r.den : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (mem_fareyFinset.mp hr.1).2
  have hratio_le : Real.log (r.den : ℝ) / Real.log (Q : ℝ) ≤ 1 :=
    (div_le_one hlogQ).mpr (Real.log_le_log hr_den_pos hr_den_le)
  have hr_abs := hr.2
  rw [abs_of_nonpos (sub_nonpos.mpr hratio_le)] at hr_abs
  have hlog_le : Real.log (r.den : ℝ) ≤ (1 - ε) * Real.log (Q : ℝ) := by
    have : Real.log (r.den : ℝ) / Real.log (Q : ℝ) ≤ 1 - ε := by linarith
    exact (div_le_iff₀ hlogQ).mp this
  rw [← Real.exp_log hr_den_pos, Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Total Gauss-orbit length bound across `F_Q`**:
`∑ r ∈ F_Q, ∑ j ∈ range N, (if gaussMap^[j] r = 0 then 0 else 1) ≤ 12 * Q² * (log (Q + 2) + 1)`. -/
theorem sum_fareyFinset_gaussMap_orbit_le (Q N : ℕ) :
    ∑ r ∈ fareyFinset Q, ∑ j ∈ Finset.range N,
      (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else 1) ≤
      12 * (Q : ℝ) ^ 2 * (Real.log ((Q : ℝ) + 2) + 1) := by
  classical
  have hlog_ge : 1 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q] : (1 : ℝ) ≤ (Q : ℝ) + 2)]
  rcases eq_or_ne Q 0 with rfl | hQne
  · have hempty : fareyFinset 0 = ∅ := by
      ext r; simp only [mem_fareyFinset, Finset.notMem_empty, iff_false, not_and]
      intro _ h; exact absurd h r.den_pos.not_ge
    rw [hempty, Finset.sum_empty]; norm_num
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQne
  let a0 : ℕ → ℕ := fun _ ↦ 1
  have ha0 : ∀ j, 1 ≤ j → j ≤ 0 → 1 ≤ a0 j := fun _ h1 h2 ↦ by omega
  have hcyl0 := sum_farey_openCylinder_min_cfDigit_le (Q := Q) (N := N) (k := 0) (T := 1) ha0 le_rfl
  simp only [GenContFract.cfDenSeq_zero, Nat.cast_one, div_one, Real.log_one, zero_add,
    mul_one] at hcyl0
  set Fcyl := (fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) ∈ GenContFract.openCylinder a0 0
  have hterm : ∀ r ∈ fareyFinset Q,
      (∑ j ∈ Finset.range N, if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else 1) ≤
      1 + if r ∈ Fcyl then
        ∑ j ∈ Finset.Icc 1 N, (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) else 0 := by
    intro r hr
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    have hsplit : ∑ j ∈ Finset.range N,
          (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else (1 : ℝ)) =
        (if GenContFract.gaussMap^[0] (r : ℝ) = 0 then (0 : ℝ) else 1) +
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else 1) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)), add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    have h0 : (if GenContFract.gaussMap^[0] (r : ℝ) = 0 then (0 : ℝ) else (1 : ℝ)) ≤ 1 := by
      split_ifs <;> norm_num
    have htail : ∑ j ∈ Finset.Icc 1 (N - 1),
          (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else (1 : ℝ)) ≤
        if r ∈ Fcyl then
          ∑ j ∈ Finset.Icc 1 N, (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) else 0 := by
      have hmemF := (mem_fareyFinset.mp hr).1
      rcases eq_or_lt_of_le hmemF.1 with hr0 | hr_pos
      · have hrR : (r : ℝ) = 0 := by exact_mod_cast hr0.symm
        have hsum0 : ∑ j ∈ Finset.Icc 1 (N - 1),
            (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else (1 : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hrR, gaussMap_iterate_zero_add]; simp
        rw [hsum0]; split_ifs <;> positivity
      · rcases eq_or_lt_of_le hmemF.2 with hr1 | hr_lt1
        · have hrR : (r : ℝ) = 1 := by exact_mod_cast hr1
          have hsum0 : ∑ j ∈ Finset.Icc 1 (N - 1),
              (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else (1 : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
            rw [Function.iterate_succ_apply, hrR, GenContFract.gaussMap_one,
              gaussMap_iterate_zero_add]
            simp
          rw [hsum0]; split_ifs <;> positivity
        · have hrCyl : r ∈ Fcyl := by
            rw [Finset.mem_filter]
            refine ⟨hr, ?_⟩
            rw [GenContFract.openCylinder_zero]
            exact ⟨by exact_mod_cast hr_pos, by exact_mod_cast hr_lt1⟩
          simp only [hrCyl, ↓reduceIte]
          have hsub : Finset.Icc 1 (N - 1) ⊆ Finset.Icc 1 N :=
            Finset.Icc_subset_Icc_right (by omega)
          refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
          split_ifs with hgm0
          · positivity
          · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hd := one_le_cfDigit_of_gaussMap_pos (by exact_mod_cast hr_pos.le)
              (by exact_mod_cast hr_lt1)
              (lt_of_le_of_ne (GenContFract.iterate_gaussMap_mem_Ico
                ⟨by exact_mod_cast hr_pos.le, by exact_mod_cast hr_lt1⟩ j).1 (Ne.symm hgm0))
              j hj1 le_rfl
            have hmin1 : (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) = 1 := by
              exact_mod_cast min_eq_right hd
            exact hmin1.ge
    calc ∑ j ∈ Finset.range N, (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else 1)
        = _ + _ := hsplit
      _ ≤ 1 + if r ∈ Fcyl then
          ∑ j ∈ Finset.Icc 1 N, (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) else 0 :=
          add_le_add h0 htail
  calc ∑ r ∈ fareyFinset Q, ∑ j ∈ Finset.range N,
        (if GenContFract.gaussMap^[j] (r : ℝ) = 0 then (0 : ℝ) else (1 : ℝ))
      ≤ ∑ r ∈ fareyFinset Q, (1 + if r ∈ Fcyl then
          ∑ j ∈ Finset.Icc 1 N, (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = ((fareyFinset Q).card : ℝ) +
          ∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc 1 N, (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_filter]
        congr 1
        refine Finset.sum_congr (by ext r; simp [Fcyl]) fun _ _ ↦ rfl
    _ ≤ 2 * (Q : ℝ) ^ 2 + 4 * (Q : ℝ) ^ 2 * (Real.log ((Q : ℝ) + 2) + 1) := by
        have hF := card_fareyFinset_le_two_sq hQ1
        have hcyl0' : ∑ r ∈ Fcyl, ∑ j ∈ Finset.Icc 1 N,
              (min (GenContFract.cfDigit (r : ℝ) j) 1 : ℝ) ≤
            4 * (Q : ℝ) ^ 2 * (Real.log ((Q : ℝ) + 2) + 1) := by
          simpa [Fcyl, GenContFract.openCylinder_zero] using hcyl0
        linarith
    _ ≤ 12 * (Q : ℝ) ^ 2 * (Real.log ((Q : ℝ) + 2) + 1) := by
        have hQsq : 0 ≤ (Q : ℝ) ^ 2 := sq_nonneg (Q : ℝ)
        nlinarith [hQsq, hlog_ge]

end TailBounds

end Rat
