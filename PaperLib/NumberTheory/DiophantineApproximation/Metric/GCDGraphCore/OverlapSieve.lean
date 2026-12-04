module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.DivisorSieve
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.SingleResonantLower

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# Pollington–Vaughan Pairwise Overlap Upper Bound

This module establishes the uniform Pollington–Vaughan pairwise overlap upper bound
`exists_pollingtonVaughan_overlap_le` for distinct denominators $v \ne w$ on $[0, 1)$,
combining the global CRT residue-pair count `card_crt_global_le` with the coprime
GCD divisor-sum sieve bound `exists_sifted_coprime_gcd_sum_le`.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with pairwise overlap sieve bounds.

## Main results

- `GCDGraphCore.exists_pollingtonVaughan_overlap_le`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

private lemma prod_primeFactors_gt_one_sub_inv_le (v w : ℕ) (D : ℝ) :
    (∏ p ∈ ((v / Nat.gcd v w) * (w / Nat.gcd v w)).primeFactors.filter
        (fun p : ℕ ↦ D < (p : ℝ)), (1 - (1 : ℝ) / (p : ℝ))⁻¹) ≤
      Real.exp (∑' p : ℕ, EulerProduct.primeLogDefect p) * overlapFactor v w D := by
  let F := ((v / Nat.gcd v w) * (w / Nat.gcd v w)).primeFactors.filter
    (fun p : ℕ ↦ D < (p : ℝ))
  have hprod_eq :
      (∏ p ∈ F, (1 - (1 : ℝ) / (p : ℝ))⁻¹) =
        Real.exp (∑ p ∈ F, -Real.log (1 - (1 : ℝ) / (p : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
      linarith
    rw [Real.exp_neg, Real.exp_log hpos]
  have hsum_log :
      ∑ p ∈ F, -Real.log (1 - (1 : ℝ) / (p : ℝ)) =
        overlapPrimeSum v w D + ∑ p ∈ F, EulerProduct.primeLogDefect p := by
    rw [overlapPrimeSum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [EulerProduct.primeLogDefect_apply_of_prime hp_pr]
    ring
  have hdef_le :
      ∑ p ∈ F, EulerProduct.primeLogDefect p ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
    EulerProduct.summable_primeLogDefect.sum_le_tsum F
      (fun p _ ↦ EulerProduct.primeLogDefect_nonneg p)
  rw [hprod_eq, hsum_log, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdef_le) (overlapFactor_pos v w D).le

/-- Pollington–Vaughan pairwise overlap upper bound for distinct denominators `v ≠ w` on
`[0, 1)`. -/
theorem exists_pollingtonVaughan_overlap_le :
    ∃ C_PV : ℝ, 0 < C_PV ∧
      ∀ (ψ : ℕ → ℝ) {v w : ℕ}, 1 ≤ v → 1 ≤ w → v ≠ w → 0 ≤ ψ v → 0 ≤ ψ w →
        volume (TauCeti.coprimeResonantSet ψ v ∩
            TauCeti.coprimeResonantSet ψ w ∩ Set.Ico 0 1) ≤
          ENNReal.ofReal (C_PV * duffinWeight ψ v * duffinWeight ψ w *
            overlapFactor v w (overlapCutoff ψ v w)) := by
  classical
  obtain ⟨C_S, hC_S_pos, hS_sum⟩ := exists_sifted_coprime_gcd_sum_le
  let C_def : ℝ := Real.exp (∑' p : ℕ, EulerProduct.primeLogDefect p)
  let C_PV : ℝ := 16 * C_S * C_def
  have hC_PV_pos : 0 < C_PV := by positivity
  refine ⟨C_PV, hC_PV_pos, fun ψ v w hv hw hvw hψv hψw ↦ ?_⟩
  let g := Nat.gcd v w
  let v' := v / g
  let w' := w / g
  let dstar := v' * w'
  let D := overlapCutoff ψ v w
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w hv
  have hv'_pos : 0 < v' := Nat.div_pos (Nat.gcd_le_left w hv) hg_pos
  have hw'_pos : 0 < w' := Nat.div_pos (Nat.gcd_le_right v hw) hg_pos
  have hdstar_pos : 0 < dstar := Nat.mul_pos hv'_pos hw'_pos
  have hgv' : g * v' = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)
  have hgw' : g * w' = w := Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)
  have hcop_v'w' : Nat.Coprime v' w' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  let A := TauCeti.coprimeResonantSet ψ v ∩ TauCeti.coprimeResonantSet ψ w ∩ Set.Ico (0 : ℝ) 1
  rcases lt_or_ge (2 * D) 1 with hD_small | hD_large
  · have hA_empty : A = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx_v, hx_w⟩, _⟩
      obtain ⟨_, a, ha_cop, ha_le⟩ := TauCeti.mem_coprimeResonantSet.mp hx_v
      obtain ⟨_, b, hb_cop, hb_le⟩ := TauCeti.mem_coprimeResonantSet.mp hx_w
      let m : ℤ := a * (w' : ℤ) - b * (v' : ℤ)
      have hm_abs : |(m : ℝ)| ≤ 2 * D := by
        have hm_eq : (m : ℝ) = ((w : ℝ) * (a - (v : ℝ) * x) + (v : ℝ) * ((w : ℝ) * x - b)) /
            (g : ℝ) := by
          have hgvR : (g : ℝ) * (v' : ℝ) = (v : ℝ) := by exact_mod_cast hgv'
          have hgwR : (g : ℝ) * (w' : ℝ) = (w : ℝ) := by exact_mod_cast hgw'
          simp only [m]; push_cast
          rw [← hgvR, ← hgwR]; field_simp [hgR.ne']; ring
        rw [hm_eq, abs_div, abs_of_pos hgR]
        have htri : |(w : ℝ) * (a - (v : ℝ) * x) + (v : ℝ) * ((w : ℝ) * x - b)| ≤
            (w : ℝ) * ψ v + (v : ℝ) * ψ w := by
          calc _ ≤ |(w : ℝ) * (a - (v : ℝ) * x)| + |(v : ℝ) * ((w : ℝ) * x - b)| := abs_add_le _ _
            _ = (w : ℝ) * |(v : ℝ) * x - a| + (v : ℝ) * |(w : ℝ) * x - b| := by
                rw [abs_mul, abs_mul, abs_of_pos hwR, abs_of_pos hvR, abs_sub_comm (a : ℝ)]
            _ ≤ (w : ℝ) * ψ v + (v : ℝ) * ψ w :=
                add_le_add (mul_le_mul_of_nonneg_left ha_le hwR.le)
                  (mul_le_mul_of_nonneg_left hb_le hvR.le)
        calc _ ≤ ((w : ℝ) * ψ v + (v : ℝ) * ψ w) / (g : ℝ) :=
              div_le_div_of_nonneg_right htri hgR.le
          _ ≤ (2 * max ((v : ℝ) * ψ w) ((w : ℝ) * ψ v)) / (g : ℝ) := by
              gcongr; linarith [le_max_left ((v : ℝ) * ψ w) ((w : ℝ) * ψ v),
                le_max_right ((v : ℝ) * ψ w) ((w : ℝ) * ψ v)]
          _ = 2 * D := by dsimp only [D]; rw [overlapCutoff_eq]; ring
      have hm0 : m = 0 := by
        have hlt1 : |(m : ℝ)| < 1 := hm_abs.trans_lt hD_small
        have : m.natAbs < 1 := by
          have : (m.natAbs : ℝ) < 1 := by
            have hc' : (m.natAbs : ℝ) = |(m : ℝ)| := by
              rw [← Int.cast_abs, ← Int.cast_natCast (R := ℝ)]
              exact congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs m).symm
            linarith only [hlt1, hc']
          exact_mod_cast this
        omega
      have hab_eq : a * (w' : ℤ) = b * (v' : ℤ) := sub_eq_zero.mp hm0
      have ha_v' : IsCoprime a (v' : ℤ) := by
        have hgvZ : (v : ℤ) = (g : ℤ) * (v' : ℤ) := by exact_mod_cast hgv'.symm
        rw [hgvZ] at ha_cop
        exact (IsCoprime.mul_right_iff.mp ha_cop).2
      have hb_w' : IsCoprime b (w' : ℤ) := by
        have hgwZ : (w : ℤ) = (g : ℤ) * (w' : ℤ) := by exact_mod_cast hgw'.symm
        rw [hgwZ] at hb_cop
        exact (IsCoprime.mul_right_iff.mp hb_cop).2
      have hv'1 : v' = 1 := by
        have hv'_dvd_a : (v' : ℤ) ∣ a :=
          (Nat.isCoprime_iff_coprime.mpr hcop_v'w').dvd_of_dvd_mul_right
            (hab_eq.symm ▸ dvd_mul_left _ _)
        have hunit : IsUnit (v' : ℤ) := ha_v'.isUnit_of_dvd' hv'_dvd_a dvd_rfl
        have : Int.natAbs (v' : ℤ) = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
        simpa using this
      have hw'1 : w' = 1 := by
        have hw'_dvd_b : (w' : ℤ) ∣ b :=
          (Nat.isCoprime_iff_coprime.mpr hcop_v'w').symm.dvd_of_dvd_mul_right
            (hab_eq ▸ dvd_mul_left _ _)
        have hunit : IsUnit (w' : ℤ) := hb_w'.isUnit_of_dvd' hw'_dvd_b dvd_rfl
        have : Int.natAbs (w' : ℤ) = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
        simpa using this
      have : v = w := by rw [← hgv', ← hgw', hv'1, hw'1]
      exact hvw this
    change volume A ≤ _
    rw [hA_empty, measure_empty]
    exact bot_le
  · let N : ℕ := Nat.floor (2 * D)
    have hN_pos : 1 ≤ N := Nat.floor_pos.mpr hD_large
    have hND_lo : (N : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
    have hND_hi : 2 * D < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * D)
    let L : ℕ := v * w'
    have hL_pos : 0 < L := Nat.mul_pos hv hw'_pos
    have hL_eq : L = w * v' := by
      have : g * L = g * (w * v') := by
        calc g * (v * w') = v * (g * w') := by ring
          _ = v * w := by rw [hgw']
          _ = (g * v') * w := by rw [hgv']
          _ = g * (w * v') := by ring
      exact Nat.mul_left_cancel hg_pos this
    let B₁ : ℕ → Set ℝ := fun r₁ ↦ Metric.closedBall ((r₁ : ℝ) / (v : ℝ)) (ψ v / (v : ℝ))
    let B₂ : ℕ → Set ℝ := fun r₂ ↦ Metric.closedBall ((r₂ : ℝ) / (w : ℝ)) (ψ w / (w : ℝ))
    let E : ℕ → ℕ → ℤ → Set ℝ := fun r₁ r₂ dk ↦
      Set.Ico (0 : ℝ) 1 ∩ ⋃ k₁ : ℤ, (fun x : ℝ ↦ x - (k₁ : ℝ)) ⁻¹'
        (B₁ r₁ ∩ ((fun y : ℝ ↦ y + (dk : ℝ)) ⁻¹' B₂ r₂))
    let signs : Finset ℤ := {1, -1}
    let modShifts : ℤ → Finset ℤ := fun sm ↦ {sm % (L : ℤ), sm % (L : ℤ) - (L : ℤ)}
    have hA_sub :
        A ⊆ ⋃ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar),
          ⋃ s ∈ signs, ⋃ m' ∈ modShifts (s * (m : ℤ)),
            ⋃ ab ∈ (Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
              Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
                (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m'),
              E ab.1 ab.2 ((s * (m : ℤ) - m') / (L : ℤ)) := by
      rintro x ⟨⟨hx_v, hx_w⟩, hx_ico⟩
      obtain ⟨_, a, ha_cop, ha_le⟩ := TauCeti.mem_coprimeResonantSet.mp hx_v
      obtain ⟨_, b, hb_cop, hb_le⟩ := TauCeti.mem_coprimeResonantSet.mp hx_w
      let mZ : ℤ := a * (w' : ℤ) - b * (v' : ℤ)
      have hmZ_abs : |(mZ : ℝ)| ≤ 2 * D := by
        have hm_eq : (mZ : ℝ) = ((w : ℝ) * (a - (v : ℝ) * x) + (v : ℝ) * ((w : ℝ) * x - b)) /
            (g : ℝ) := by
          have hgvR : (g : ℝ) * (v' : ℝ) = (v : ℝ) := by exact_mod_cast hgv'
          have hgwR : (g : ℝ) * (w' : ℝ) = (w : ℝ) := by exact_mod_cast hgw'
          simp only [mZ]; push_cast
          rw [← hgvR, ← hgwR]; field_simp [hgR.ne']; ring
        rw [hm_eq, abs_div, abs_of_pos hgR]
        have htri : |(w : ℝ) * (a - (v : ℝ) * x) + (v : ℝ) * ((w : ℝ) * x - b)| ≤
            (w : ℝ) * ψ v + (v : ℝ) * ψ w := by
          calc _ ≤ |(w : ℝ) * (a - (v : ℝ) * x)| + |(v : ℝ) * ((w : ℝ) * x - b)| := abs_add_le _ _
            _ = (w : ℝ) * |(v : ℝ) * x - a| + (v : ℝ) * |(w : ℝ) * x - b| := by
                rw [abs_mul, abs_mul, abs_of_pos hwR, abs_of_pos hvR, abs_sub_comm (a : ℝ)]
            _ ≤ (w : ℝ) * ψ v + (v : ℝ) * ψ w :=
                add_le_add (mul_le_mul_of_nonneg_left ha_le hwR.le)
                  (mul_le_mul_of_nonneg_left hb_le hvR.le)
        calc _ ≤ ((w : ℝ) * ψ v + (v : ℝ) * ψ w) / (g : ℝ) :=
              div_le_div_of_nonneg_right htri hgR.le
          _ ≤ (2 * max ((v : ℝ) * ψ w) ((w : ℝ) * ψ v)) / (g : ℝ) := by
              gcongr; linarith [le_max_left ((v : ℝ) * ψ w) ((w : ℝ) * ψ v),
                le_max_right ((v : ℝ) * ψ w) ((w : ℝ) * ψ v)]
          _ = 2 * D := by dsimp only [D]; rw [overlapCutoff_eq]; ring
      have hmZ_ne : mZ ≠ 0 := by
        intro hm0
        have hab_eq : a * (w' : ℤ) = b * (v' : ℤ) := sub_eq_zero.mp hm0
        have ha_v' : IsCoprime a (v' : ℤ) := by
          have hgvZ : (v : ℤ) = (g : ℤ) * (v' : ℤ) := by exact_mod_cast hgv'.symm
          rw [hgvZ] at ha_cop
          exact (IsCoprime.mul_right_iff.mp ha_cop).2
        have hb_w' : IsCoprime b (w' : ℤ) := by
          have hgwZ : (w : ℤ) = (g : ℤ) * (w' : ℤ) := by exact_mod_cast hgw'.symm
          rw [hgwZ] at hb_cop
          exact (IsCoprime.mul_right_iff.mp hb_cop).2
        have hv'1 : v' = 1 := by
          have hv'_dvd_a : (v' : ℤ) ∣ a :=
            (Nat.isCoprime_iff_coprime.mpr hcop_v'w').dvd_of_dvd_mul_right
              (hab_eq.symm ▸ dvd_mul_left _ _)
          have hunit : IsUnit (v' : ℤ) := ha_v'.isUnit_of_dvd' hv'_dvd_a dvd_rfl
          simpa using Int.isUnit_iff_natAbs_eq.mp hunit
        have hw'1 : w' = 1 := by
          have hw'_dvd_b : (w' : ℤ) ∣ b :=
            (Nat.isCoprime_iff_coprime.mpr hcop_v'w').symm.dvd_of_dvd_mul_right
              (hab_eq ▸ dvd_mul_left _ _)
          have hunit : IsUnit (w' : ℤ) := hb_w'.isUnit_of_dvd' hw'_dvd_b dvd_rfl
          simpa using Int.isUnit_iff_natAbs_eq.mp hunit
        exact hvw (by rw [← hgv', ← hgw', hv'1, hw'1])
      have hmZ_cop : IsCoprime mZ (dstar : ℤ) := by
        have h1 : IsCoprime mZ (v' : ℤ) := by
          have ha_v' : IsCoprime a (v' : ℤ) := by
            have hgvZ : (v : ℤ) = (g : ℤ) * (v' : ℤ) := by exact_mod_cast hgv'.symm
            rw [hgvZ] at ha_cop
            exact (IsCoprime.mul_right_iff.mp ha_cop).2
          have hcop_aw' : IsCoprime (a * (w' : ℤ)) (v' : ℤ) :=
            ha_v'.mul_left (Nat.isCoprime_iff_coprime.mpr hcop_v'w').symm
          have hmZ_rw : mZ = a * (w' : ℤ) + (-b) * (v' : ℤ) := by simp only [mZ]; ring
          rw [hmZ_rw]
          exact IsCoprime.add_mul_right_left_iff.mpr hcop_aw'
        have h2 : IsCoprime mZ (w' : ℤ) := by
          have hb_w' : IsCoprime b (w' : ℤ) := by
            have hgwZ : (w : ℤ) = (g : ℤ) * (w' : ℤ) := by exact_mod_cast hgw'.symm
            rw [hgwZ] at hb_cop
            exact (IsCoprime.mul_right_iff.mp hb_cop).2
          have hcop_bv' : IsCoprime (-b * (v' : ℤ)) (w' : ℤ) :=
            hb_w'.neg_left.mul_left (Nat.isCoprime_iff_coprime.mpr hcop_v'w')
          have hmZ' : mZ = -b * (v' : ℤ) + (w' : ℤ) * a := by simp only [mZ]; ring
          rw [hmZ']
          exact IsCoprime.add_mul_left_left_iff.mpr hcop_bv'
        exact_mod_cast h1.mul_right h2
      let m := mZ.natAbs
      have hm1 : 1 ≤ m := Int.natAbs_pos.mpr hmZ_ne
      have hmN : m ≤ N := by
        refine Nat.le_floor ?_
        have hc' : (m : ℝ) = |(mZ : ℝ)| := by
          rw [← Int.cast_abs, ← Int.cast_natCast (R := ℝ)]
          exact congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs mZ).symm
        linarith only [hmZ_abs, hc']
      have hm_cop : Nat.Coprime m dstar := by
        rw [← Nat.isCoprime_iff_coprime]
        rcases le_or_gt 0 mZ with hnn | hneg
        · have hmeq : (m : ℤ) = mZ := Int.natAbs_of_nonneg hnn
          rwa [hmeq]
        · have hmeq : (m : ℤ) = -mZ := by omega
          rw [hmeq]; exact hmZ_cop.neg_left
      let s : ℤ := if 0 ≤ mZ then 1 else -1
      have hs_mem : s ∈ signs := by dsimp only [s]; split_ifs <;> simp [signs]
      have hsm : s * (m : ℤ) = mZ := by
        dsimp only [s, m]
        split_ifs with hnn
        · simp [Int.natAbs_of_nonneg hnn]
        · omega
      let k₁ : ℤ := a / (v : ℤ)
      let r₁ : ℕ := (a % (v : ℤ)).toNat
      have hr₁_cast : (r₁ : ℤ) = a % (v : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (v : ℤ) ≠ 0))
      have hr₁_lt : r₁ < v := by
        have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < v)
        omega
      have ha_eq : a = (r₁ : ℤ) + k₁ * (v : ℤ) := by
        rw [hr₁_cast, add_comm, mul_comm k₁]; exact (Int.mul_ediv_add_emod a v).symm
      have hr₁_cop : Nat.Coprime r₁ v := by
        rw [← Nat.isCoprime_iff_coprime]
        exact IsCoprime.add_mul_right_left_iff.mp (ha_eq ▸ ha_cop)
      let k₂ : ℤ := b / (w : ℤ)
      let r₂ : ℕ := (b % (w : ℤ)).toNat
      have hr₂_cast : (r₂ : ℤ) = b % (w : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by omega : (w : ℤ) ≠ 0))
      have hr₂_lt : r₂ < w := by
        have := Int.emod_lt_of_pos b (by omega : (0 : ℤ) < w)
        omega
      have hb_eq : b = (r₂ : ℤ) + k₂ * (w : ℤ) := by
        rw [hr₂_cast, add_comm, mul_comm k₂]; exact (Int.mul_ediv_add_emod b w).symm
      have hr₂_cop : Nat.Coprime r₂ w := by
        rw [← Nat.isCoprime_iff_coprime]
        exact IsCoprime.add_mul_right_left_iff.mp (hb_eq ▸ hb_cop)
      let m' : ℤ := (r₁ : ℤ) * (w' : ℤ) - (r₂ : ℤ) * (v' : ℤ)
      have hmZ_decomp : mZ = m' + (k₁ - k₂) * (L : ℤ) := by
        have hLw : (L : ℤ) = (v : ℤ) * (w' : ℤ) := by exact_mod_cast rfl
        have hLv : (L : ℤ) = (w : ℤ) * (v' : ℤ) := by exact_mod_cast hL_eq
        calc mZ = ((r₁ : ℤ) + k₁ * (v : ℤ)) * (w' : ℤ) - ((r₂ : ℤ) + k₂ * (w : ℤ)) * (v' : ℤ) := by
                simp only [mZ, ha_eq, hb_eq]
          _ = m' + (k₁ - k₂) * (L : ℤ) := by
                simp only [m']
                rw [add_mul, add_mul, mul_assoc k₁, mul_assoc k₂, ← hLw, ← hLv]
                ring
      have hm'_bnd : -(L : ℤ) < m' ∧ m' < (L : ℤ) := by
        have h1 : (r₁ : ℤ) * (w' : ℤ) < (v : ℤ) * (w' : ℤ) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hr₁_lt) (by exact_mod_cast hw'_pos)
        have h2 : (r₂ : ℤ) * (v' : ℤ) < (w : ℤ) * (v' : ℤ) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hr₂_lt) (by exact_mod_cast hv'_pos)
        have hnn1 : 0 ≤ (r₁ : ℤ) * (w' : ℤ) := by positivity
        have hnn2 : 0 ≤ (r₂ : ℤ) * (v' : ℤ) := by positivity
        omega
      have hm'_mem : m' ∈ modShifts (s * (m : ℤ)) := by
        rw [hsm]
        have hLZ : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
        have hmod_eq : m' % (L : ℤ) = mZ % (L : ℤ) := by
          rw [hmZ_decomp]; simp
        have hrem0 : 0 ≤ mZ % (L : ℤ) := Int.emod_nonneg mZ hLZ.ne'
        have hremL : mZ % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos mZ hLZ
        have hq_div : (L : ℤ) ∣ m' - mZ % (L : ℤ) := by
          have h1 := Int.emod_add_mul_ediv m' (L : ℤ)
          rw [hmod_eq] at h1
          exact ⟨m' / (L : ℤ), by linarith only [h1]⟩
        rcases hq_div with ⟨c, hc⟩
        have hc_cases : c = 0 ∨ c = -1 := by
          by_contra hnot
          have h1 : c ≤ -2 ∨ 1 ≤ c := by omega
          rcases h1 with hle | hge
          · nlinarith only [hm'_bnd.1, hm'_bnd.2, hrem0, hremL, hc, hle]
          · nlinarith only [hm'_bnd.1, hm'_bnd.2, hrem0, hremL, hc, hge]
        rcases hc_cases with rfl | rfl
        · have : m' = mZ % (L : ℤ) := by linarith only [hc]
          simp [modShifts, this]
        · have : m' = mZ % (L : ℤ) - (L : ℤ) := by linarith only [hc]
          simp [modShifts, this]
      have hdk_eq : (s * (m : ℤ) - m') / (L : ℤ) = k₁ - k₂ := by
        rw [hsm, hmZ_decomp]
        have : m' + (k₁ - k₂) * (L : ℤ) - m' = (k₁ - k₂) * (L : ℤ) := by ring
        rw [this, Int.mul_ediv_cancel _ (by exact_mod_cast hL_pos.ne')]
      have hx_in_E : x ∈ E r₁ r₂ ((s * (m : ℤ) - m') / (L : ℤ)) := by
        refine ⟨hx_ico, mem_iUnion.mpr ⟨k₁, ?_⟩⟩
        rw [mem_preimage, mem_inter_iff, mem_preimage, hdk_eq]
        constructor
        · rw [Metric.mem_closedBall, Real.dist_eq]
          have heq : (x - (k₁ : ℝ)) - (r₁ : ℝ) / (v : ℝ) = ((v : ℝ) * x - a) / (v : ℝ) := by
            have haR : (a : ℝ) = (r₁ : ℝ) + (k₁ : ℝ) * (v : ℝ) := by exact_mod_cast ha_eq
            rw [haR]; field_simp [hvR.ne']; ring
          rw [heq, abs_div, abs_of_pos hvR]
          exact div_le_div_of_nonneg_right ha_le hvR.le
        · rw [Metric.mem_closedBall, Real.dist_eq]
          have heq : (x - (k₁ : ℝ) + ((k₁ - k₂ : ℤ) : ℝ)) - (r₂ : ℝ) / (w : ℝ) =
              ((w : ℝ) * x - b) / (w : ℝ) := by
            have hbR : (b : ℝ) = (r₂ : ℝ) + (k₂ : ℝ) * (w : ℝ) := by exact_mod_cast hb_eq
            rw [hbR]; push_cast; field_simp [hwR.ne']; ring
          rw [heq, abs_div, abs_of_pos hwR]
          exact div_le_div_of_nonneg_right hb_le hwR.le
      refine mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hm_cop⟩,
        mem_iUnion₂.mpr ⟨s, hs_mem, mem_iUnion₂.mpr ⟨m', hm'_mem,
          mem_iUnion₂.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hr₁_lt, Finset.mem_range.mpr hr₂_lt⟩,
            hr₁_cop, hr₂_cop, rfl⟩, hx_in_E⟩⟩⟩⟩
    have hE_vol : ∀ r₁ r₂ : ℕ, ∀ dk : ℤ,
        volume (E r₁ r₂ dk) ≤
          ENNReal.ofReal (2 * min ((w : ℝ) * ψ v) ((v : ℝ) * ψ w) / ((v : ℝ) * (w : ℝ))) :=
      fun r₁ r₂ dk ↦ by
      let S_set := B₁ r₁ ∩ ((fun y : ℝ ↦ y + (dk : ℝ)) ⁻¹' B₂ r₂)
      let I : ℤ → Set ℝ := fun k ↦ Set.Ico (-(k : ℝ)) (1 - (k : ℝ))
      have hE_eq : E r₁ r₂ dk = ⋃ k₁ : ℤ, (fun x : ℝ ↦ x - (k₁ : ℝ)) ⁻¹' (S_set ∩ I k₁) := by
        ext x
        simp only [E, S_set, I, mem_inter_iff, mem_iUnion, mem_preimage, mem_Ico]
        constructor
        · rintro ⟨⟨hx0, hx1⟩, k₁, hk₁⟩
          exact ⟨k₁, hk₁, by linarith only [hx0], by linarith only [hx1]⟩
        · rintro ⟨k₁, hk₁, h0, h1⟩
          exact ⟨⟨by linarith only [h0], by linarith only [h1]⟩, k₁, hk₁⟩
      have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (S_set ∩ I k₁) (S_set ∩ I k₂)) := by
        intro k₁ k₂ hne; rw [Set.disjoint_iff]; rintro y ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
        rw [Set.mem_Ico] at hy1 hy2
        rcases lt_or_gt_of_ne hne with h | h
        · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
          linarith only [hy1.1, hy2.2, hle]
        · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
          linarith only [hy1.2, hy2.1, hle]
      have hmeas : ∀ k₁ : ℤ, MeasurableSet (S_set ∩ I k₁) := fun _ ↦
        (measurableSet_closedBall.inter
          (measurableSet_closedBall.preimage (measurable_id.add_const _))).inter measurableSet_Ico
      have hvol1 : volume S_set ≤ volume (B₁ r₁) := measure_mono Set.inter_subset_left
      have hvol2 : volume S_set ≤ volume (B₂ r₂) := by
        calc volume S_set
            ≤ volume ((fun y : ℝ ↦ y + (dk : ℝ)) ⁻¹' B₂ r₂) :=
              measure_mono Set.inter_subset_right
          _ = volume (B₂ r₂) := measure_preimage_add_right volume (dk : ℝ) (B₂ r₂)
      have hvol_S : volume S_set ≤
          ENNReal.ofReal (2 * min ((w : ℝ) * ψ v) ((v : ℝ) * ψ w) / ((v : ℝ) * (w : ℝ))) := by
        have hb1 : volume (B₁ r₁) = ENNReal.ofReal (2 * (ψ v / (v : ℝ))) :=
          Real.volume_closedBall _ _
        have hb2 : volume (B₂ r₂) = ENNReal.ofReal (2 * (ψ w / (w : ℝ))) :=
          Real.volume_closedBall _ _
        rcases le_total ((w : ℝ) * ψ v) ((v : ℝ) * ψ w) with hle | hle
        · refine hvol1.trans_eq ?_
          rw [hb1, min_eq_left hle]
          congr 1; field_simp [hvR.ne', hwR.ne']
        · refine hvol2.trans_eq ?_
          rw [hb2, min_eq_right hle]
          congr 1; field_simp [hvR.ne', hwR.ne']
      calc volume (E r₁ r₂ dk)
          ≤ ∑' k₁ : ℤ, volume ((fun x : ℝ ↦ x - (k₁ : ℝ)) ⁻¹' (S_set ∩ I k₁)) := by
            rw [hE_eq]; exact measure_iUnion_le _
        _ = ∑' k₁ : ℤ, volume (S_set ∩ I k₁) := by
            congr 1; funext k₁
            simpa [sub_eq_add_neg] using
              measure_preimage_add_right volume (-(k₁ : ℝ)) (S_set ∩ I k₁)
        _ = volume (⋃ k₁ : ℤ, S_set ∩ I k₁) := (measure_iUnion hdisj hmeas).symm
        _ ≤ volume S_set := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
        _ ≤ _ := hvol_S
    let M_set := (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m dstar)
    let unitVol : ℝ := 2 * min ((w : ℝ) * ψ v) ((v : ℝ) * ψ w) / ((v : ℝ) * (w : ℝ))
    have hunitVol_nn : 0 ≤ unitVol := by
      have : 0 ≤ min ((w : ℝ) * ψ v) ((v : ℝ) * ψ w) :=
        le_min (mul_nonneg hwR.le hψv) (mul_nonneg hvR.le hψw)
      positivity
    have hvol_sum :
        volume A ≤ ENNReal.ofReal (
          ∑ m ∈ M_set, ∑ s ∈ signs, ∑ m' ∈ modShifts (s * (m : ℤ)),
            (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
              Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
                (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m')).card : ℝ) * unitVol) := by
      have hsub_le := measure_mono (μ := volume) hA_sub
      have hbi :
          volume (⋃ m ∈ M_set, ⋃ s ∈ signs, ⋃ m' ∈ modShifts (s * (m : ℤ)),
            ⋃ ab ∈ (Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
              Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
                (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m'),
              E ab.1 ab.2 ((s * (m : ℤ) - m') / (L : ℤ))) ≤
            ∑ m ∈ M_set, ∑ s ∈ signs, ∑ m' ∈ modShifts (s * (m : ℤ)),
              ∑ _ab ∈ (Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
                Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
                  (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m'),
                ENNReal.ofReal unitVol := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m' _ ↦ ?_)
        exact (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun ab _ ↦ hE_vol ab.1 ab.2 _)
      refine hsub_le.trans (hbi.trans_eq ?_)
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hunitVol_nn),
        ← ENNReal.ofReal_sum_of_nonneg
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hunitVol_nn),
        ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hunitVol_nn)]
    have hreal_bound :
        (∑ m ∈ M_set, ∑ s ∈ signs, ∑ m' ∈ modShifts (s * (m : ℤ)),
          (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
            Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
              (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m')).card : ℝ) * unitVol) ≤
          C_PV * duffinWeight ψ v * duffinWeight ψ w * overlapFactor v w D := by
      have hterm_crt : ∀ m ∈ M_set, ∀ s ∈ signs, ∀ m' ∈ modShifts (s * (m : ℤ)),
          (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
            Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
              (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m')).card : ℝ) ≤
            ((v.totient : ℝ) / (v : ℝ)) * ((w.totient : ℝ) / (w : ℝ)) * (g : ℝ) *
              (∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
              (∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                (p : ℝ) / ((p : ℝ) - 1)) := fun m hm s hs m' hm' ↦ by
        have hcrt := card_crt_global_le hv hw m'
        dsimp only at hcrt
        have hcop_m_d : Nat.Coprime m dstar := (Finset.mem_filter.mp hm).2
        have hcop_m'_d : IsCoprime m' (dstar : ℤ) := by
          have hmZ_cop' : IsCoprime (s * (m : ℤ)) (dstar : ℤ) := by
            simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · simpa using Nat.isCoprime_iff_coprime.mpr hcop_m_d
            · simpa using (Nat.isCoprime_iff_coprime.mpr hcop_m_d).neg_left
          have hd_dvd_L : dstar ∣ L := by
            have hd1 : dstar = v' * w' := rfl
            have hL1 : L = g * (v' * w') := by rw [← mul_assoc, hgv']
            rw [hd1, hL1]; exact dvd_mul_left _ _
          have hm'_L : (L : ℤ) ∣ m' - s * (m : ℤ) := by
            simp only [modShifts, Finset.mem_insert, Finset.mem_singleton] at hm'
            rcases hm' with rfl | rfl
            · have h1 := Int.emod_add_mul_ediv (s * (m : ℤ)) (L : ℤ)
              exact ⟨-(s * (m : ℤ) / (L : ℤ)), by linarith only [h1]⟩
            · have h1 := Int.emod_add_mul_ediv (s * (m : ℤ)) (L : ℤ)
              exact ⟨-(s * (m : ℤ) / (L : ℤ)) - 1, by linarith only [h1]⟩
          rcases (Int.natCast_dvd_natCast.mpr hd_dvd_L).trans hm'_L with ⟨t, ht⟩
          have hm'_eq : m' = s * (m : ℤ) + t * (dstar : ℤ) := by linarith only [ht]
          rw [hm'_eq]
          exact IsCoprime.add_mul_right_left_iff.mpr hmZ_cop'
        simp only [show IsCoprime m' (↑(v / v.gcd w * (w / v.gcd w)) : ℤ) from hcop_m'_d,
          ite_true] at hcrt
        refine hcrt.trans_eq ?_
        have hfilt_eq :
            (g.primeFactors \ dstar.primeFactors).filter (fun p : ℕ ↦ (p : ℤ) ∣ m') =
              (Nat.gcd m g).primeFactors \ dstar.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primeFactors, ne_eq]
          constructor
          · rintro ⟨⟨⟨hp_pr, hpg, _⟩, hp_nd⟩, hpm'⟩
            have hpm : p ∣ m := by
              have hpg_L : (p : ℤ) ∣ (L : ℤ) :=
                Int.natCast_dvd_natCast.mpr
                  (hpg.trans ((Nat.gcd_dvd_left v w).trans (dvd_mul_right _ _)))
              have hps : (p : ℤ) ∣ s * (m : ℤ) := by
                simp only [modShifts, Finset.mem_insert, Finset.mem_singleton] at hm'
                rcases hm' with rfl | rfl
                · have h1 := Int.emod_add_mul_ediv (s * (m : ℤ)) (L : ℤ)
                  have : s * (m : ℤ) =
                      (s * (m : ℤ)) % (L : ℤ) + (L : ℤ) * (s * (m : ℤ) / (L : ℤ)) :=
                    h1.symm
                  rw [this]; exact dvd_add hpm' (dvd_mul_of_dvd_left hpg_L _)
                · have h1 := Int.emod_add_mul_ediv (s * (m : ℤ)) (L : ℤ)
                  have : s * (m : ℤ) = ((s * (m : ℤ)) % (L : ℤ) - (L : ℤ)) +
                      (L : ℤ) * (s * (m : ℤ) / (L : ℤ) + 1) := by linarith only [h1]
                  rw [this]; exact dvd_add hpm' (dvd_mul_of_dvd_left hpg_L _)
              have hpmZ : (p : ℤ) ∣ (m : ℤ) := by
                simp only [signs, Finset.mem_insert, Finset.mem_singleton] at hs
                rcases hs with rfl | rfl
                · simpa using hps
                · simpa using dvd_neg.mp (by simpa using hps)
              exact Int.natCast_dvd_natCast.mp hpmZ
            exact ⟨⟨hp_pr, Nat.dvd_gcd hpm hpg, Nat.gcd_ne_zero_right hg_pos.ne'⟩, hp_nd⟩
          · rintro ⟨⟨hp_pr, hpmg, _⟩, hp_nd⟩
            have hpm : p ∣ m := hpmg.trans (Nat.gcd_dvd_left m g)
            have hpg : p ∣ g := hpmg.trans (Nat.gcd_dvd_right m g)
            have hpg_L : (p : ℤ) ∣ (L : ℤ) :=
              Int.natCast_dvd_natCast.mpr
                (hpg.trans ((Nat.gcd_dvd_left v w).trans (dvd_mul_right _ _)))
            have hps : (p : ℤ) ∣ s * (m : ℤ) :=
              dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm) s
            have hpm' : (p : ℤ) ∣ m' := by
              simp only [modShifts, Finset.mem_insert, Finset.mem_singleton] at hm'
              rcases hm' with rfl | rfl
              · have h1 := Int.emod_add_mul_ediv (s * (m : ℤ)) (L : ℤ)
                have : (s * (m : ℤ)) % (L : ℤ) = s * (m : ℤ) - (L : ℤ) * (s * (m : ℤ) / (L : ℤ)) :=
                  by linarith only [h1]
                rw [this]; exact dvd_sub hps (dvd_mul_of_dvd_left hpg_L _)
              · have h1 := Int.emod_add_mul_ediv (s * (m : ℤ)) (L : ℤ)
                have : (s * (m : ℤ)) % (L : ℤ) - (L : ℤ) =
                    s * (m : ℤ) - (L : ℤ) * (s * (m : ℤ) / (L : ℤ) + 1) := by linarith only [h1]
                rw [this]; exact dvd_sub hps (dvd_mul_of_dvd_left hpg_L _)
            exact ⟨⟨⟨hp_pr, hpg, hg_pos.ne'⟩, hp_nd⟩, hpm'⟩
        rw [hfilt_eq]
      let base : ℝ :=
        ((v.totient : ℝ) / (v : ℝ)) * ((w.totient : ℝ) / (w : ℝ)) * (g : ℝ) *
          (∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹)
      have hbase_nn : 0 ≤ base := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgR.le)
          (Finset.prod_nonneg fun p hp ↦ ?_)
        have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
          by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
          linarith
        positivity
      have hsum_4 :
          (∑ m ∈ M_set, ∑ s ∈ signs, ∑ m' ∈ modShifts (s * (m : ℤ)),
            (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
              Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
                (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m')).card : ℝ) * unitVol) ≤
            4 * base * unitVol *
              ∑ m ∈ M_set, ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                (p : ℝ) / ((p : ℝ) - 1) := by
        have hinner : ∀ m ∈ M_set,
            (∑ s ∈ signs, ∑ m' ∈ modShifts (s * (m : ℤ)),
              (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
                Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
                  (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = m')).card : ℝ) * unitVol) ≤
              4 * (base * unitVol *
                ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                  (p : ℝ) / ((p : ℝ) - 1)) := fun m hm ↦ by
          have hs_card : (signs.card : ℝ) ≤ 2 := by
            have := Finset.card_insert_le (1 : ℤ) {-1}
            have h1 : ({(-1 : ℤ)} : Finset ℤ).card = 1 := Finset.card_singleton _
            exact_mod_cast (by dsimp only [signs]; omega : signs.card ≤ 2)
          have hm'_card : ∀ s : ℤ, ((modShifts (s * (m : ℤ))).card : ℝ) ≤ 2 := fun s ↦ by
            have := Finset.card_insert_le ((s * (m : ℤ)) % (L : ℤ))
              {(s * (m : ℤ)) % (L : ℤ) - (L : ℤ)}
            have h1 : ({(s * (m : ℤ)) % (L : ℤ) - (L : ℤ)} : Finset ℤ).card = 1 :=
              Finset.card_singleton _
            exact_mod_cast (by dsimp only [modShifts]; omega : (modShifts (s * (m : ℤ))).card ≤ 2)
          have hterm_nn : 0 ≤ base * unitVol *
              ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
            refine mul_nonneg (mul_nonneg hbase_nn hunitVol_nn) (Finset.prod_nonneg fun p hp ↦ ?_)
            have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
              by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity
          calc _ ≤ ∑ s ∈ signs, ∑ _m' ∈ modShifts (s * (m : ℤ)),
                  (base * unitVol * ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                    (p : ℝ) / ((p : ℝ) - 1)) := by
                refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun m' hm' ↦ ?_
                have := mul_le_mul_of_nonneg_right (hterm_crt m hm s hs m' hm') hunitVol_nn
                linarith only [this,
                  show base * (∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                      (p : ℝ) / ((p : ℝ) - 1)) * unitVol =
                    base * unitVol * (∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                      (p : ℝ) / ((p : ℝ) - 1)) from by ring]
            _ ≤ ∑ s ∈ signs, 2 * (base * unitVol *
                  ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                    (p : ℝ) / ((p : ℝ) - 1)) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (hm'_card s) hterm_nn
            _ ≤ 2 * (2 * (base * unitVol *
                  ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                    (p : ℝ) / ((p : ℝ) - 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hs_card (by positivity)
            _ = 4 * (base * unitVol *
                  ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                    (p : ℝ) / ((p : ℝ) - 1)) := by ring
        calc _ ≤ ∑ m ∈ M_set, 4 * (base * unitVol *
                  ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                    (p : ℝ) / ((p : ℝ) - 1)) := Finset.sum_le_sum hinner
          _ = ∑ m ∈ M_set, (4 * base * unitVol) *
                ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                  (p : ℝ) / ((p : ℝ) - 1) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 4 * base * unitVol * ∑ m ∈ M_set,
                ∏ p ∈ (Nat.gcd m g).primeFactors \ dstar.primeFactors,
                  (p : ℝ) / ((p : ℝ) - 1) := (Finset.mul_sum _ _ _).symm
      have hsieve := hS_sum g dstar N hg_pos hdstar_pos hN_pos D hND_lo hND_hi
      have hprod_split :
          (∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
            (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))) =
            ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ D < (p : ℝ)),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        have hsub : dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D) ⊆ dstar.primeFactors :=
          Finset.filter_subset _ _
        have hsdiff_eq :
            dstar.primeFactors \ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D) =
              dstar.primeFactors.filter (fun p : ℕ ↦ D < (p : ℝ)) := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
          exact ⟨fun h ↦ ⟨h.1, h.2 h.1⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩
        have hpos_le :
            0 < ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ)) := by
          refine Finset.prod_pos fun p hp ↦ ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
            by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
          linarith
        have h1 : (∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) =
            (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ D < (p : ℝ)),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
            (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) := by
          rw [← hsdiff_eq]; exact (Finset.prod_sdiff hsub).symm
        have hcancel :
            (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
            (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
              (1 - (1 : ℝ) / (p : ℝ))) = 1 := by
          rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hpos_le.ne']
        rw [h1, mul_assoc, hcancel, mul_one]
      have hgt_bound := prod_primeFactors_gt_one_sub_inv_le v w D
      have hmul_max_min :
          unitVol * (g : ℝ) * (N : ℝ) ≤ 4 * ψ v * ψ w := by
        calc unitVol * (g : ℝ) * (N : ℝ)
            ≤ unitVol * (g : ℝ) * (2 * D) := by
              gcongr
          _ = 4 * (min ((w : ℝ) * ψ v) ((v : ℝ) * ψ w) *
                max ((v : ℝ) * ψ w) ((w : ℝ) * ψ v)) / ((v : ℝ) * (w : ℝ)) := by
              dsimp only [unitVol, D]
              rw [overlapCutoff_eq]
              field_simp [hvR.ne', hwR.ne', hgR.ne']
              ring
          _ = 4 * (((v : ℝ) * ψ w) * ((w : ℝ) * ψ v)) / ((v : ℝ) * (w : ℝ)) := by
              rw [min_comm ((w : ℝ) * ψ v), min_mul_max]
          _ = 4 * ψ v * ψ w := by
              field_simp [hvR.ne', hwR.ne']
      calc _ ≤ 4 * base * unitVol *
              (C_S * (N : ℝ) * ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                (1 - (1 : ℝ) / (p : ℝ))) :=
            hsum_4.trans (mul_le_mul_of_nonneg_left hsieve (by positivity))
        _ = 4 * C_S * ((v.totient : ℝ) / (v : ℝ)) * ((w.totient : ℝ) / (w : ℝ)) *
              (unitVol * (g : ℝ) * (N : ℝ)) *
              ((∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
                (∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ D),
                  (1 - (1 : ℝ) / (p : ℝ)))) := by
            simp only [base]; ring
        _ ≤ 4 * C_S * ((v.totient : ℝ) / (v : ℝ)) * ((w.totient : ℝ) / (w : ℝ)) *
              (4 * ψ v * ψ w) *
              (C_def * overlapFactor v w D) := by
            rw [hprod_split]
            have hprod_le_pos : 0 ≤ ∏ p ∈ dstar.primeFactors.filter (fun p : ℕ ↦ D < (p : ℝ)),
                (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
              refine Finset.prod_nonneg fun p hp ↦ ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
                by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
              have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp2
              have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
              positivity
            refine mul_le_mul ?_ hgt_bound hprod_le_pos (by positivity)
            exact mul_le_mul_of_nonneg_left hmul_max_min (by positivity)
        _ = C_PV * duffinWeight ψ v * duffinWeight ψ w * overlapFactor v w D := by
            dsimp only [C_PV]; rw [duffinWeight_eq, duffinWeight_eq]; ring
    exact hvol_sum.trans (ENNReal.ofReal_le_ofReal hreal_bound)

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
