module

public import PaperLib.Dynamics.NilfactorGowers.CompleteGaussDecay

import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Polynomial Weyl Minor-Arc and Major-Arc Estimates

Multi-coefficient Weyl minor-arc bounds (`exists_polyExpSum_minorArc_bound`) and explicit
major-arc asymptotics (`norm_polyExpSum_sub_majorArc_le`) for unweighted polynomial exponential
sums `polyExpSum d N ξ`, valid for every degree `d ≥ 1`.
-/

@[expose] public section

open Finset BigOperators
open scoped Polynomial

namespace MeasureTheory.WeylPrimeArcs

/-! ### 1. Dirichlet Approximation and Linear / Higher-Degree Inner Minor-Arc Helpers -/

/-- One-dimensional Dirichlet approximation: for any real `α` and `H ≥ 1`, there exist
`1 ≤ q ≤ ⌊H⌋₊` and `a : ℤ` coprime to `q` with `|α - a / q| ≤ 1 / (q * H)`. -/
theorem dirichlet_approx_coprime (α : ℝ) {H : ℝ} (hH : 1 ≤ H) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧ Nat.Coprime a.natAbs q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * H) := by
  have hQ : 0 < ⌊H⌋₊ := Nat.floor_pos.mpr hH
  obtain ⟨a₀, k₀, hk0_pos, hk0_le, happrox⟩ :=
    Real.exists_int_int_abs_mul_sub_le α hQ
  set q₀ : ℕ := k₀.toNat
  have hq0_eq : (q₀ : ℤ) = k₀ := Int.toNat_of_nonneg hk0_pos.le
  have hq0_pos : 1 ≤ q₀ := by omega
  have hq0_le : q₀ ≤ ⌊H⌋₊ := by omega
  set g : ℕ := Nat.gcd a₀.natAbs q₀
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hq0_pos
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set q : ℕ := q₀ / g
  set a : ℤ := a₀ / (g : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq0_pos hg_dvd_q) hg_pos
  have hq_le_q0 : q ≤ q₀ := Nat.div_le_self q₀ g
  have hq_le_H : (q : ℝ) ≤ H :=
    (Nat.cast_le.mpr (hq_le_q0.trans hq0_le)).trans (Nat.floor_le (by positivity))
  have hrat : (a₀ : ℝ) / (q₀ : ℝ) = (a : ℝ) / (q : ℝ) := by
    have h1 : (a₀ : ℝ) = (g : ℝ) * (a : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_a).symm
    have h2 : (q₀ : ℝ) = (g : ℝ) * (q : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_q).symm
    have hgp : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqp : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h1, h2]; field_simp [hgp, hqp]
  have hcop : Nat.Coprime a.natAbs q := by
    have ha_nat : a.natAbs = a₀.natAbs / g := by
      have h1 : g * a.natAbs = a₀.natAbs := by
        have := congrArg Int.natAbs (Int.mul_ediv_cancel' hg_dvd_a)
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_div_of_mul_eq_right (by omega) h1
    rw [ha_nat]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨a, q, hq_pos, hq_le_H, hcop, ?_⟩
  rw [← hrat]
  have hH_le : H < ((⌊H⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one H
  have hq0p : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq0_pos
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hprod_le : (q : ℝ) * H ≤ (q₀ : ℝ) * ((⌊H⌋₊ : ℝ) + 1) :=
    mul_le_mul (Nat.cast_le.mpr hq_le_q0) hH_le.le (by positivity) hq0p.le
  have hdiv_ap : |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) * ((⌊H⌋₊ : ℝ) + 1)) := by
    have h1 : (q₀ : ℝ) * |α - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * α - (a₀ : ℝ)| := by
      calc (q₀ : ℝ) * |α - (a₀ : ℝ) / (q₀ : ℝ)|
          = |(q₀ : ℝ)| * |α - (a₀ : ℝ) / (q₀ : ℝ)| := by rw [abs_of_pos hq0p]
        _ = |(q₀ : ℝ) * (α - (a₀ : ℝ) / (q₀ : ℝ))| := (abs_mul _ _).symm
        _ = |(q₀ : ℝ) * α - (a₀ : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hq0p.ne']
    have hk0R : (k₀ : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq0_eq.symm
    rw [hk0R] at happrox
    have h2 : (q₀ : ℝ) * |α - (a₀ : ℝ) / (q₀ : ℝ)| ≤ 1 / ((⌊H⌋₊ : ℝ) + 1) := by
      rwa [h1]
    rw [le_div_iff₀ (by positivity)]
    calc |α - (a₀ : ℝ) / (q₀ : ℝ)| * ((q₀ : ℝ) * ((⌊H⌋₊ : ℝ) + 1))
        = ((q₀ : ℝ) * |α - (a₀ : ℝ) / (q₀ : ℝ)|) * ((⌊H⌋₊ : ℝ) + 1) := by ring
      _ ≤ (1 / ((⌊H⌋₊ : ℝ) + 1)) * ((⌊H⌋₊ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity)
  exact hdiv_ap.trans (one_div_le_one_div_of_le (by positivity) hprod_le)

/-- Distance to the nearest integer for a reduced fraction `a / q` (`q ≥ 2`) is at least `1 / q`. -/
private lemma inv_le_distInt_rat {a : ℤ} {q : ℕ} (hq : 2 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) :
    1 / (q : ℝ) ≤ Real.distInt ((a : ℝ) / (q : ℝ)) := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((a : ℝ) / (q : ℝ))
  rw [hm]
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hne : a - m * (q : ℤ) ≠ 0 := by
    intro h0
    have hq_dvd_a : (q : ℤ) ∣ a := ⟨m, by linarith⟩
    have hq_dvd_nat : q ∣ a.natAbs := Int.natCast_dvd.mp hq_dvd_a
    have hq_dvd_1 : q ∣ 1 := by
      have := Nat.dvd_gcd hq_dvd_nat dvd_rfl; rwa [hcop.gcd_eq_one] at this
    exact (by omega : q ≠ 1) (Nat.dvd_one.mp hq_dvd_1)
  have habs_ge : (1 : ℝ) ≤ |(a : ℝ) - (m : ℝ) * (q : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |a - m * (q : ℤ)| := Int.one_le_abs hne
    exact_mod_cast h1
  have heq : |(a : ℝ) / (q : ℝ) - (m : ℝ)| = |(a : ℝ) - (m : ℝ) * (q : ℝ)| / (q : ℝ) := by
    rw [show (a : ℝ) / (q : ℝ) - (m : ℝ) = ((a : ℝ) - (m : ℝ) * (q : ℝ)) / (q : ℝ) by
      field_simp [hqp.ne'], abs_div, abs_of_pos hqp]
  rw [heq]
  exact div_le_div_of_nonneg_right habs_ge hqp.le

/-- Standard polynomial phase shift `∑_{n=1}^Y e(n * α) = ∑_{k ∈ Ioc 0 Y} e(k * α)`. -/
private lemma norm_sum_Icc_linear_stdExp_le {Y : ℕ} (α : ℝ) :
    ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      Real.expSumCap (Y : ℝ) α := by
  have heq : ∑ n ∈ Icc 1 Y, CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ k ∈ Finset.Ioc (0 : ℤ) (Y : ℤ), CircleMethod.stdExp ((k : ℝ) * α) := by
    refine Finset.sum_nbij (fun n : ℕ ↦ (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn; rw [mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
    · intro n₁ _ n₂ _ h; exact Int.ofNat.inj h
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ioc] at hk
      refine ⟨k.toNat, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro n _; simp
  rw [heq]
  simpa using CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := 0) (B := (Y : ℤ)) (by omega) α

/-- Linear (`j₀ = 0`) inner partial-sum bound for `exists_polyExpSum_minorArc_bound`. -/
private lemma poly_minor_inner_linear {d N Y q_hi h : ℕ} {ξ : Fin d → ℝ} {Q c₀ : ℝ}
    (hd : 1 ≤ d) (hN : 2 ≤ N) (hqhi : 1 ≤ q_hi)
    (hQ1 : 1 ≤ Q) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 2)
    (hH2 : 2 ≤ (N : ℝ) / Q ^ (2 * c₀))
    (hqhi_le : (q_hi : ℝ) ≤ Q ^ (1 / 2 - c₀))
    (happrox_hi : ∀ j : Fin d, 0 < j.1 → ∃ a_j : ℤ,
      |ξ j - (a_j : ℝ) / (q_hi : ℝ)| ≤ Q / (N : ℝ) ^ (j.1 + 1))
    (hminor : ∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ Q →
      ∃ j : Fin d, Q / (N : ℝ) ^ (j.1 + 1) < |ξ j - (a j : ℝ) / q|) :
    ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp
      ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + (n : ℝ) * ξ ⟨0, hd⟩)‖ ≤
      2 * (N : ℝ) * Q ^ (-c₀) := by
  have hQ_pos : 0 < Q := by linarith
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (h : ℝ) / (q_hi : ℝ) + ξ ⟨0, hd⟩
  have hphase : ∀ n : ℕ, (h : ℝ) * (n : ℝ) / (q_hi : ℝ) + (n : ℝ) * ξ ⟨0, hd⟩ =
      (n : ℝ) * α := fun n ↦ by dsimp [α]; ring
  simp_rw [hphase]
  set H : ℝ := (N : ℝ) / Q ^ (2 * c₀)
  obtain ⟨a_h, q_h, hqh_pos, hqh_le, hcop, hα_ap⟩ :=
    dirichlet_approx_coprime α (H := H) (by linarith)
  have hqh_big : Q ^ c₀ < (q_h : ℝ) := by
    by_contra! hle
    set q_tot : ℕ := q_h * q_hi
    have hqtot_pos : 1 ≤ q_tot := Nat.mul_pos hqh_pos hqhi
    have hqtot_le : (q_tot : ℝ) ≤ Q := by
      calc (q_tot : ℝ) = (q_h : ℝ) * (q_hi : ℝ) := by dsimp [q_tot]; push_cast; rfl
        _ ≤ Q ^ c₀ * Q ^ (1 / 2 - c₀) :=
            mul_le_mul hle hqhi_le (Nat.cast_nonneg _) (by positivity)
        _ = Q ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hQ_pos]; congr 1; ring
        _ ≤ Q := (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one Q)
    choose a_hi ha_hi using happrox_hi
    let a_vec : Fin d → ℤ := fun j ↦
      if hj : j.1 = 0 then a_h * (q_hi : ℤ) - (h : ℤ) * (q_h : ℤ)
      else (q_h : ℤ) * a_hi j (Nat.pos_of_ne_zero hj)
    obtain ⟨j, hj⟩ := hminor q_tot a_vec hqtot_pos hqtot_le
    by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, hd⟩ := Fin.ext hj0
      rw [hjeq] at hj
      have ha0 : (a_vec ⟨0, hd⟩ : ℝ) / (q_tot : ℝ) =
          (a_h : ℝ) / (q_h : ℝ) - (h : ℝ) / (q_hi : ℝ) := by
        have hqh0 : (q_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqhi0 : (q_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [a_vec, q_tot]; push_cast; field_simp [hqh0, hqhi0]
      rw [ha0] at hj
      have hdiff : ξ ⟨0, hd⟩ - ((a_h : ℝ) / (q_h : ℝ) - (h : ℝ) / (q_hi : ℝ)) =
          α - (a_h : ℝ) / (q_h : ℝ) := by dsimp [α]; ring
      rw [hdiff] at hj
      have hle_bd : 1 / ((q_h : ℝ) * H) ≤ Q / (N : ℝ) := by
        have hq1 : (1 : ℝ) ≤ (q_h : ℝ) := by exact_mod_cast hqh_pos
        have h2c_le1 : 2 * c₀ ≤ 1 := by linarith
        have hQ2c : Q ^ (2 * c₀) ≤ Q :=
          (Real.rpow_le_rpow_of_exponent_le hQ1 h2c_le1).trans_eq (Real.rpow_one Q)
        calc 1 / ((q_h : ℝ) * H) ≤ 1 / (1 * H) := one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right hq1 (by positivity))
          _ = Q ^ (2 * c₀) / (N : ℝ) := by dsimp [H]; field_simp [hNp.ne']
          _ ≤ Q / (N : ℝ) := div_le_div_of_nonneg_right hQ2c hNp.le
      simp only [zero_add, pow_one] at hj
      linarith
    · have ha_j : (a_vec j : ℝ) / (q_tot : ℝ) =
          (a_hi j (Nat.pos_of_ne_zero hj0) : ℝ) / (q_hi : ℝ) := by
        have hqh0 : (q_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqhi0 : (q_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [a_vec, q_tot]; rw [dite_eq_right (fun h ↦ absurd h hj0)]
        push_cast; field_simp [hqh0, hqhi0]
      rw [ha_j] at hj
      linarith [ha_hi j (Nat.pos_of_ne_zero hj0)]
  have hqh_ge2 : 2 ≤ q_h := by
    have h1 : (1 : ℝ) ≤ Q ^ c₀ := Real.one_le_rpow hQ1 hc₀_pos.le
    have h2 : (1 : ℝ) < (q_h : ℝ) := h1.trans_lt hqh_big
    exact_mod_cast (show (1 : ℕ) < q_h by exact_mod_cast h2)
  have hdist_rat : 1 / (q_h : ℝ) ≤ Real.distInt ((a_h : ℝ) / (q_h : ℝ)) :=
    inv_le_distInt_rat hqh_ge2 hcop
  have hα_err : |α - (a_h : ℝ) / (q_h : ℝ)| ≤ 1 / (2 * (q_h : ℝ)) :=
    hα_ap.trans (one_div_le_one_div_of_le (by positivity)
      (by nlinarith [show (0 : ℝ) < q_h by positivity]))
  have hdist_α : 1 / (2 * (q_h : ℝ)) ≤ Real.distInt α := by
    have htri := Real.distInt_add_le α ((a_h : ℝ) / (q_h : ℝ) - α)
    rw [add_sub_cancel] at htri
    have hsub : Real.distInt ((a_h : ℝ) / (q_h : ℝ) - α) ≤ |α - (a_h : ℝ) / (q_h : ℝ)| := by
      have h1 := Real.distInt_le_abs_sub_int ((a_h : ℝ) / (q_h : ℝ) - α) 0
      simpa [abs_sub_comm] using h1
    have hhalf : 1 / (q_h : ℝ) - 1 / (2 * (q_h : ℝ)) = 1 / (2 * (q_h : ℝ)) := by
      have hqh0 : (q_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hqh0]; ring
    linarith
  have hdist_pos : 0 < Real.distInt α := lt_of_lt_of_le (by positivity) hdist_α
  have hcap := (norm_sum_Icc_linear_stdExp_le (Y := Y) α).trans
    (Real.expSumCap_le_inv_distInt hdist_pos)
  have hinv_le : (Real.distInt α)⁻¹ ≤ 2 * (q_h : ℝ) := by
    rw [inv_le_comm₀ hdist_pos (by positivity)]
    simpa [one_div] using hdist_α
  calc ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp ((n : ℝ) * α)‖
      ≤ 2 * (q_h : ℝ) := hcap.trans hinv_le
    _ ≤ 2 * H := mul_le_mul_of_nonneg_left hqh_le zero_le_two
    _ = 2 * (N : ℝ) * Q ^ (-2 * c₀) := by
        dsimp [H]; rw [show -2 * c₀ = -(2 * c₀) by ring, Real.rpow_neg hQ_pos.le]; ring
    _ ≤ 2 * (N : ℝ) * Q ^ (-c₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)

/-- Higher-degree (`d₀ = j₀.1 + 1 ≥ 2`) inner partial-sum bound for
`exists_polyExpSum_minorArc_bound`. -/
private lemma poly_minor_inner_deg {d N Y q_hi h q_j₀ : ℕ} {a_j₀ : ℤ} {ξ : Fin d → ℝ}
    {j₀ : Fin d} {Q c_j₀ C_w K_w C_max K_max : ℝ}
    (hN : 2 ≤ N) (hY : Y ∈ Icc 1 N) (hqj₀ : 1 ≤ q_j₀) (hj₀_pos : 1 ≤ j₀.1)
    (hQ1 : 1 ≤ Q) (hQ_le : Q ≤ (N : ℝ) ^ (1 / (4 : ℝ) ^ d))
    (hc_pos : 0 < c_j₀) (hc_le : c_j₀ ≤ 1 / 2)
    (hqj₀_lo : Q ^ c_j₀ < (q_j₀ : ℝ))
    (hqj₀_hi : (q_j₀ : ℝ) ≤ (N : ℝ) ^ (j₀.1 + 1) / Q ^ (2 * c_j₀))
    (hcop : Nat.Coprime a_j₀.natAbs q_j₀)
    (hap_j₀ : |ξ j₀ - (a_j₀ : ℝ) / (q_j₀ : ℝ)| ≤ 1 / (q_j₀ : ℝ) ^ 2)
    (hCw_pos : 0 < C_w) (hCw_le : C_w ≤ C_max) (hKw_pos : 0 < K_w) (hKw_le : K_w ≤ K_max)
    (hCmax_ge1 : 1 ≤ C_max) (hKmax_pos : 0 < K_max)
    (hWeyl : ∀ (P : ℝ[X]), P.natDegree ≤ j₀.1 + 1 → ∀ (M : ℕ), 1 ≤ M →
      ∀ (p : ℤ) (q' : ℕ), 1 ≤ q' → Nat.Coprime p.natAbs q' →
        |P.coeff (j₀.1 + 1) - (p : ℝ) / q'| ≤ 1 / (q' : ℝ) ^ 2 →
        ‖∑ n ∈ Icc 1 M, CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
          C_w * (M : ℝ) * (1 + Real.log (M : ℝ)) ^ K_w *
            (1 / (q' : ℝ) + 1 / (M : ℝ) + (q' : ℝ) / (M : ℝ) ^ (j₀.1 + 1)) ^
              (1 / (2 : ℝ) ^ (j₀.1 + 1))) :
    let S_lo : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j ≤ j₀)
    ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp
      ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ ≤
      3 * C_max * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
        Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ (j₀.1 + 1))) := by
  intro S_lo
  set d₀ : ℕ := j₀.1 + 1
  have hQ_pos : 0 < Q := by linarith
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hY1 : 1 ≤ Y := (mem_Icc.mp hY).1
  have hYN : Y ≤ N := (mem_Icc.mp hY).2
  have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have h1log_ge1 : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ K_max :=
    Real.one_le_rpow (by linarith) hKmax_pos.le
  by_cases hY_small : (Y : ℝ) ≤ (N : ℝ) * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀))
  · have htriv : ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp
        ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ ≤ (Y : ℝ) := by
      calc _ ≤ ∑ n ∈ Icc 1 Y, ‖CircleMethod.stdExp
                ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ :=
              norm_sum_le _ _
        _ = (Y : ℝ) := by simp [CircleMethod.norm_stdExp]
    have hcoeff_ge1 : (1 : ℝ) ≤ 3 * C_max * (1 + Real.log (N : ℝ)) ^ K_max := by nlinarith
    calc _ ≤ (N : ℝ) * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) := htriv.trans hY_small
      _ ≤ (3 * C_max * (1 + Real.log (N : ℝ)) ^ K_max) *
            ((N : ℝ) * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀))) :=
          le_mul_of_one_le_left (by positivity) hcoeff_ge1
      _ = 3 * C_max * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
            Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) := by ring
  push Not at hY_small
  let P_h : ℝ[X] := Polynomial.C ((h : ℝ) / (q_hi : ℝ)) * Polynomial.X +
    ∑ j ∈ S_lo, Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)
  have hPh_eval : ∀ n : ℕ, P_h.eval (n : ℝ) =
      (h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j := fun n ↦ by
    dsimp [P_h]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hsum_ev : Polynomial.eval (n : ℝ)
          (∑ j ∈ S_lo, Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)) =
        ∑ j ∈ S_lo, Polynomial.eval (n : ℝ)
          (Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)) :=
      map_sum (Polynomial.evalRingHom (n : ℝ)) _ S_lo
    rw [hsum_ev]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hPh_deg : P_h.natDegree ≤ d₀ := by
    dsimp [P_h]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      rw [mem_filter] at hj; have hle : j.1 ≤ j₀.1 := hj.2
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPh_coeff : P_h.coeff d₀ = ξ j₀ := by
    dsimp [P_h]
    have hsum_c : (∑ j ∈ S_lo, Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)).coeff d₀ =
        ∑ j ∈ S_lo, (Polynomial.C (ξ j) * Polynomial.X ^ (j.1 + 1)).coeff d₀ :=
      map_sum (Polynomial.lcoeff ℝ d₀) _ S_lo
    rw [Polynomial.coeff_C_mul_X, ite_eq_right (by omega : d₀ ≠ 1),
      zero_add, hsum_c, Finset.sum_eq_single j₀]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [d₀]
    · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro heq; apply hne; exact Fin.ext (by omega)
    · intro hnot; simp [S_lo] at hnot
  have hap : |P_h.coeff d₀ - (a_j₀ : ℝ) / (q_j₀ : ℝ)| ≤ 1 / (q_j₀ : ℝ) ^ 2 := by
    rw [hPh_coeff]; exact hap_j₀
  simp_rw [← hPh_eval]
  have hW := hWeyl P_h hPh_deg Y hY1 a_j₀ q_j₀ hqj₀ hcop hap
  have hQ4_le_N : Q ^ (4 : ℝ) ≤ (N : ℝ) := by
    have h4d : (4 : ℝ) ≤ (4 : ℝ) ^ d := by
      have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hexp : (1 : ℝ) / (4 : ℝ) ^ d ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4d
    have hQ_le4 : Q ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      hQ_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp)
    calc Q ^ (4 : ℝ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
          Real.rpow_le_rpow hQ_pos.le hQ_le4 (by norm_num)
      _ = (N : ℝ) := by rw [← Real.rpow_mul hNp.le]; norm_num
  have hbr : 1 / (q_j₀ : ℝ) + 1 / (Y : ℝ) + (q_j₀ : ℝ) / (Y : ℝ) ^ d₀ ≤ 3 * Q ^ (-c_j₀) := by
    have h1 : 1 / (q_j₀ : ℝ) ≤ Q ^ (-c_j₀) := by
      rw [Real.rpow_neg hQ_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hqj₀_lo.le
    have h2 : 1 / (Y : ℝ) ≤ Q ^ (-c_j₀) := by
      have hQc_Y : Q ^ c_j₀ ≤ (Y : ℝ) := by
        have hstep : Q ^ (c_j₀ + c_j₀ / (2 * (2 : ℝ) ^ d₀)) ≤ (N : ℝ) := by
          have hexp : c_j₀ + c_j₀ / (2 * (2 : ℝ) ^ d₀) ≤ 4 := by
            have h2d : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ d₀ := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ d₀ := one_le_pow₀ one_le_two; linarith
            have : c_j₀ / (2 * (2 : ℝ) ^ d₀) ≤ c_j₀ := div_le_self hc_pos.le h2d
            linarith
          exact (Real.rpow_le_rpow_of_exponent_le hQ1 hexp).trans hQ4_le_N
        have hmul : Q ^ c_j₀ ≤ (N : ℝ) * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) := by
          have h1' : Q ^ c_j₀ * Q ^ (c_j₀ / (2 * (2 : ℝ) ^ d₀)) ≤ (N : ℝ) := by
            rwa [← Real.rpow_add hQ_pos]
          rw [neg_div, Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact h1'
        exact hmul.trans hY_small.le
      rw [Real.rpow_neg hQ_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hQc_Y
    have h3 : (q_j₀ : ℝ) / (Y : ℝ) ^ d₀ ≤ Q ^ (-c_j₀) := by
      have hYd0_ge : (N : ℝ) ^ d₀ * Q ^ (-(d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀)) ≤ (Y : ℝ) ^ d₀ := by
        calc (N : ℝ) ^ d₀ * Q ^ (-(d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀))
            = (N : ℝ) ^ d₀ * (Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀))) ^ d₀ := by
              rw [← Real.rpow_natCast (Q ^ _), ← Real.rpow_mul hQ_pos.le]; congr 2; ring
          _ = ((N : ℝ) * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀))) ^ d₀ := (mul_pow _ _ _).symm
          _ ≤ (Y : ℝ) ^ d₀ := pow_le_pow_left₀ (by positivity) hY_small.le d₀
      have hd0_le_2d : (d₀ : ℝ) ≤ (2 : ℝ) ^ d₀ := by exact_mod_cast Nat.lt_two_pow_self.le
      have hexp3 : -(2 * c_j₀) + (d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀) ≤ -c_j₀ := by
        have hfrac : (d₀ : ℝ) / (2 * (2 : ℝ) ^ d₀) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hmul_le : (d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀) ≤ (1 / 2 : ℝ) * c_j₀ := by
          rw [show (d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀) =
            ((d₀ : ℝ) / (2 * (2 : ℝ) ^ d₀)) * c_j₀ by ring]
          exact mul_le_mul_of_nonneg_right hfrac hc_pos.le
        linarith
      calc (q_j₀ : ℝ) / (Y : ℝ) ^ d₀
          ≤ ((N : ℝ) ^ d₀ / Q ^ (2 * c_j₀)) /
              ((N : ℝ) ^ d₀ * Q ^ (-(d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀))) :=
            div_le_div₀ (by positivity) hqj₀_hi (by positivity) hYd0_ge
        _ = Q ^ (-(2 * c_j₀) + (d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀)) := by
            rw [Real.rpow_add hQ_pos, Real.rpow_neg hQ_pos.le,
              show -(d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀) =
                -((d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀)) by ring,
              Real.rpow_neg hQ_pos.le]
            have hNd0 : (N : ℝ) ^ d₀ ≠ 0 := by positivity
            have hQ1' : Q ^ (2 * c_j₀) ≠ 0 := by positivity
            have hQ2' : Q ^ ((d₀ : ℝ) * c_j₀ / (2 * (2 : ℝ) ^ d₀)) ≠ 0 := by positivity
            field_simp [hNd0, hQ1', hQ2']
        _ ≤ Q ^ (-c_j₀) := Real.rpow_le_rpow_of_exponent_le hQ1 hexp3
    linarith
  have hbr_pow : (1 / (q_j₀ : ℝ) + 1 / (Y : ℝ) + (q_j₀ : ℝ) / (Y : ℝ) ^ d₀) ^
        (1 / (2 : ℝ) ^ d₀) ≤ 3 * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) := by
    have h3p : (3 : ℝ) ^ (1 / (2 : ℝ) ^ d₀) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))).trans_eq (Real.rpow_one _)
    have hpow_mono : Q ^ (-c_j₀ / (2 : ℝ) ^ d₀) ≤ Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) := by
      refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
      have hpos : 0 < c_j₀ / (2 : ℝ) ^ d₀ := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      rw [show c_j₀ / (2 * (2 : ℝ) ^ d₀) = (1 / 2 : ℝ) * (c_j₀ / (2 : ℝ) ^ d₀) by ring]
      linarith
    calc _ ≤ (3 * Q ^ (-c_j₀)) ^ (1 / (2 : ℝ) ^ d₀) :=
          Real.rpow_le_rpow (by positivity) hbr (by positivity)
      _ = (3 : ℝ) ^ (1 / (2 : ℝ) ^ d₀) * Q ^ (-c_j₀ / (2 : ℝ) ^ d₀) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hQ_pos.le, mul_one_div]
      _ ≤ 3 * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) :=
          mul_le_mul h3p hpow_mono (by positivity) (by norm_num)
  have hlogY_le : (1 + Real.log (Y : ℝ)) ^ K_w ≤ (1 + Real.log (N : ℝ)) ^ K_max := by
    have h1 : 1 + Real.log (Y : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      linarith [Real.log_le_log hYp (Nat.cast_le.mpr hYN)]
    calc (1 + Real.log (Y : ℝ)) ^ K_w
        ≤ (1 + Real.log (N : ℝ)) ^ K_w :=
          Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg Y]) h1 hKw_pos.le
      _ ≤ (1 + Real.log (N : ℝ)) ^ K_max :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hKw_le
  have hYN_R : (Y : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hYN
  have hCmax_nn : 0 ≤ C_max := by linarith
  have hlogY_nn : 0 ≤ (1 + Real.log (Y : ℝ)) ^ K_w :=
    Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg Y]) _
  calc ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp (P_h.eval (n : ℝ))‖
      ≤ C_w * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ K_w *
          (1 / (q_j₀ : ℝ) + 1 / (Y : ℝ) + (q_j₀ : ℝ) / (Y : ℝ) ^ d₀) ^
            (1 / (2 : ℝ) ^ d₀) := hW
    _ ≤ C_max * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
          (3 * Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀))) := by gcongr
    _ = 3 * C_max * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
          Q ^ (-c_j₀ / (2 * (2 : ℝ) ^ d₀)) := by ring

/-! ### 2. Multi-Coefficient Weyl Minor-Arc Bound (`polyExpSum`) -/

/-- **Multi-coefficient Weyl minor-arc bound**: for every degree `d ≥ 1`, there exist constants
`C, K, δ > 0` such that whenever `N ≥ 2`, `1 ≤ Q ≤ N^(1 / 4^d)`, and `ξ : Fin d → ℝ` does not
admit a simultaneous rational approximation with denominator `1 ≤ q ≤ Q` and error
`≤ Q / N^(j+1)` in every coordinate, we have
`‖polyExpSum d N ξ‖ ≤ C * N * (1 + log N)^K * Q^(-δ)`. -/
theorem exists_polyExpSum_minorArc_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C K δ : ℝ), 0 < C ∧ 0 < K ∧ 0 < δ ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (ξ : Fin d → ℝ) (Q : ℝ),
        1 ≤ Q → Q ≤ (N : ℝ) ^ (1 / (4 : ℝ) ^ d) →
        (∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q → (q : ℝ) ≤ Q →
          ∃ j : Fin d, Q / (N : ℝ) ^ (j.1 + 1) < |ξ j - (a j : ℝ) / q|) →
        ‖polyExpSum d N ξ‖ ≤ C * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K * Q ^ (-δ) := by
  classical
  have hW_all : ∀ k ∈ Icc 2 d, ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      ∀ (P : ℝ[X]), P.natDegree ≤ k → ∀ (M : ℕ), 1 ≤ M →
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
          |P.coeff k - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
          ‖∑ n ∈ Icc 1 M, CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
            C * (M : ℝ) * (1 + Real.log (M : ℝ)) ^ K *
              (1 / (q : ℝ) + 1 / (M : ℝ) + (q : ℝ) / (M : ℝ) ^ k) ^ (1 / (2 : ℝ) ^ k) :=
    fun k hk ↦ exists_log_weyl_Icc_bound k (mem_Icc.mp hk).1
  choose Cw Kw hCw_pos hKw_pos hWeyl using hW_all
  set C_max : ℝ := 1 + ∑ k ∈ (Icc 2 d).attach, Cw k.1 k.2
  set K_max : ℝ := 1 + ∑ k ∈ (Icc 2 d).attach, Kw k.1 k.2
  have hCmax_ge1 : 1 ≤ C_max := by
    have hnn : 0 ≤ ∑ k ∈ (Icc 2 d).attach, Cw k.1 k.2 :=
      Finset.sum_nonneg fun k _ ↦ (hCw_pos k.1 k.2).le
    dsimp [C_max]; linarith
  have hKmax_pos : 0 < K_max := by
    have hnn : 0 ≤ ∑ k ∈ (Icc 2 d).attach, Kw k.1 k.2 :=
      Finset.sum_nonneg fun k _ ↦ (hKw_pos k.1 k.2).le
    dsimp [K_max]; linarith
  -- Super-geometric weights so 3 * ∑_{j > j₀} c j < c j₀ / (4 * 2^d)
  set M_base : ℝ := 12 * (2 : ℝ) ^ d + 1
  have hMb_gt1 : 1 < M_base := by
    dsimp [M_base]; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ d from one_le_pow₀ one_le_two]
  let w : Fin d → ℝ := fun j ↦ M_base ^ (d - 1 - j.1)
  set W_tot : ℝ := ∑ j : Fin d, w j
  have hW_pos : 0 < W_tot := Finset.sum_pos (fun j _ ↦ by dsimp [w]; positivity)
    ⟨⟨0, hd⟩, mem_univ _⟩
  let c : Fin d → ℝ := fun j ↦ w j / (2 * W_tot)
  have hc_pos : ∀ j : Fin d, 0 < c j := fun j ↦ by dsimp [c, w]; positivity
  have hc_sum : ∑ j : Fin d, c j = 1 / 2 := by
    dsimp [c]; rw [← Finset.sum_div, show ∑ j : Fin d, w j = W_tot from rfl]
    field_simp [hW_pos.ne']
  have hc_dom : ∀ j₀ : Fin d,
      ∑ j ∈ univ.filter (fun j : Fin d ↦ j₀ < j), c j < c j₀ / (12 * (2 : ℝ) ^ d) := fun j₀ ↦ by
    have hgeom : ∀ m : ℕ,
        (12 * (2 : ℝ) ^ d) * ∑ r ∈ range m, M_base ^ r = M_base ^ m - 1 := fun m ↦ by
      have hsub : M_base - 1 = 12 * (2 : ℝ) ^ d := by dsimp [M_base]; ring
      rw [← hsub, mul_comm, geom_sum_mul]
    have hsum_w : ∑ j ∈ univ.filter (fun j : Fin d ↦ j₀ < j), w j =
        ∑ r ∈ range (d - 1 - j₀.1), M_base ^ r := by
      refine Finset.sum_nbij (fun j ↦ d - 1 - j.1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_filter] at hj; rw [mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, mem_filter] at hj₁ hj₂; dsimp only at heq
        exact Fin.ext (by omega)
      · intro r hr; simp only [Finset.mem_coe, mem_range] at hr
        refine ⟨⟨d - 1 - r, by omega⟩, Finset.mem_coe.mpr ?_, by dsimp; omega⟩
        rw [mem_filter]; exact ⟨mem_univ _, by change j₀.1 < d - 1 - r; omega⟩
      · intro j _; rfl
    dsimp [c]
    rw [← Finset.sum_div, hsum_w, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := hgeom (d - 1 - j₀.1)
    dsimp [w]; nlinarith
  set c_min : ℝ := 1 / (2 * W_tot)
  have hcmin_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hcmin_le : ∀ j : Fin d, c_min ≤ c j := fun j ↦ by
    dsimp [c_min, c, w]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hMb_gt1.le) (by positivity)
  set δ : ℝ := c_min / (4 * (2 : ℝ) ^ d)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set C_big : ℝ := max (3 * C_max * (1 + 2 * Real.pi * (d : ℝ))) (4 ^ δ)
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_big, K_max, δ, hCbig_pos, hKmax_pos, hδ_pos, fun N hN ξ Q hQ1 hQ_le hminor ↦ ?_⟩
  have hQ_pos : 0 < Q := by linarith
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have htriv : ‖polyExpSum d N ξ‖ ≤ (N : ℝ) := by
    rw [polyExpSum_def]
    calc _ ≤ ∑ n ∈ Icc 1 N, ‖CircleMethod.stdExp (polyPhase d ξ (n : ℝ))‖ := norm_sum_le _ _
      _ = (N : ℝ) := by simp [CircleMethod.norm_stdExp]
  have h1log_ge1 : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ K_max :=
    Real.one_le_rpow (by linarith [Real.log_natCast_nonneg N]) hKmax_pos.le
  -- Handle tiny N < 4 trivially since Q ≤ N^(1/4) < 4
  by_cases hN4 : N < 4
  · have hQ_lt4 : Q ≤ 4 := by
      have h1 : Q ≤ (N : ℝ) := hQ_le.trans ((Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ N))
        (div_le_one_of_le₀ (by have : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num); linarith)
          (by positivity))).trans_eq (Real.rpow_one _))
      have h2 : (N : ℝ) ≤ 4 := by exact_mod_cast hN4.le
      linarith
    have hQd_le : Q ^ δ ≤ C_big :=
      (Real.rpow_le_rpow hQ_pos.le hQ_lt4 hδ_pos.le).trans (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ C_big * Q ^ (-δ) := by
      rw [Real.rpow_neg hQ_pos.le, ← div_eq_mul_inv, one_le_div (by positivity)]; exact hQd_le
    calc ‖polyExpSum d N ξ‖ ≤ (N : ℝ) * 1 := by linarith
      _ ≤ (N : ℝ) * ((1 + Real.log (N : ℝ)) ^ K_max * (C_big * Q ^ (-δ))) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hNp.le
      _ = C_big * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max * Q ^ (-δ) := by ring
  push Not at hN4
  have hQ4_le_N : Q ^ (4 : ℝ) ≤ (N : ℝ) := by
    have h4d : (4 : ℝ) ≤ (4 : ℝ) ^ d := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hd)
    have hQ_le4 : Q ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hQ_le.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
        (one_div_le_one_div_of_le (by norm_num) h4d))
    calc Q ^ (4 : ℝ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
          Real.rpow_le_rpow hQ_pos.le hQ_le4 (by norm_num)
      _ = (N : ℝ) := by rw [← Real.rpow_mul hNp.le]; norm_num
  -- Apply Dirichlet approximation to every coordinate ξ j with H_j := N^(j+1) / Q^(2 c j)
  have hcj_le_half : ∀ j : Fin d, c j ≤ 1 / 2 := fun j ↦ by
    have h1 := Finset.single_le_sum (fun i _ ↦ (hc_pos i).le) (mem_univ j); linarith
  have hH_ge2 : ∀ j : Fin d, 2 ≤ (N : ℝ) ^ (j.1 + 1) / Q ^ (2 * c j) := fun j ↦ by
    have hQ2c_le : Q ^ (2 * c j) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Q ^ (2 * c j) ≤ Q :=
        (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [hcj_le_half j])).trans_eq
          (Real.rpow_one Q)
      have h2 : Q ^ (4 : ℝ) ≤ (N : ℝ) := hQ4_le_N
      have h3 : Q ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc Q = (Q ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hQ_pos.le]; norm_num
          _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
      exact h1.trans h3
    have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ (j.1 + 1) := by
      simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)
        (by omega : 1 ≤ j.1 + 1)
    have hN34 : 2 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      have h1 : (2 : ℝ) ≤ (4 : ℝ) ^ (3 / 4 : ℝ) := by
        have hsq : (2 : ℝ) ^ (4 : ℝ) ≤ ((4 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity)
          (by simpa [Real.rpow_natCast] using hsq)
      exact h1.trans (Real.rpow_le_rpow (by norm_num) h4 (by norm_num))
    rw [le_div_iff₀ (by positivity)]
    calc 2 * Q ^ (2 * c j) ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul hN34 hQ2c_le (by positivity) (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
      _ ≤ (N : ℝ) ^ (j.1 + 1) := hN_pow
  have hdir_all : ∀ j : Fin d, ∃ (a_j : ℤ) (q_j : ℕ), 1 ≤ q_j ∧
      (q_j : ℝ) ≤ (N : ℝ) ^ (j.1 + 1) / Q ^ (2 * c j) ∧ Nat.Coprime a_j.natAbs q_j ∧
      |ξ j - (a_j : ℝ) / (q_j : ℝ)| ≤ Q ^ (2 * c j) / ((q_j : ℝ) * (N : ℝ) ^ (j.1 + 1)) :=
    fun j ↦ by
      obtain ⟨a_j, q_j, h1, h2, h3, h4⟩ :=
        dirichlet_approx_coprime (ξ j) (H := (N : ℝ) ^ (j.1 + 1) / Q ^ (2 * c j))
          (by linarith [hH_ge2 j])
      refine ⟨a_j, q_j, h1, h2, h3, ?_⟩
      have h4' : 1 / ((q_j : ℝ) * ((N : ℝ) ^ (j.1 + 1) / Q ^ (2 * c j))) =
          Q ^ (2 * c j) / ((q_j : ℝ) * (N : ℝ) ^ (j.1 + 1)) := by
        have hqjp : (q_j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hQ2p : Q ^ (2 * c j) ≠ 0 := by positivity
        field_simp [hqjp, hQ2p]
      rwa [← h4']
  choose a_fn q_fn hqj_pos hqj_hi hcop_fn hdir_err using hdir_all
  -- By the minor-arc hypothesis, some index j satisfies Q^(c j) < q_j
  have hex_big : ∃ j : Fin d, Q ^ (c j) < (q_fn j : ℝ) := by
    by_contra! hall
    set q_tot : ℕ := ∏ j : Fin d, q_fn j
    have hqtot_pos : 1 ≤ q_tot :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by have := hqj_pos j; omega)
    have hqtot_le : (q_tot : ℝ) ≤ Q := by
      calc (q_tot : ℝ) = ∏ j : Fin d, (q_fn j : ℝ) := by dsimp [q_tot]; push_cast; rfl
        _ ≤ ∏ j : Fin d, Q ^ (c j) := by gcongr with j; exact hall j
        _ = Q ^ (∑ j : Fin d, c j) := (Real.rpow_sum_of_pos hQ_pos c univ).symm
        _ = Q ^ (1 / 2 : ℝ) := by rw [hc_sum]
        _ ≤ Q := (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one Q)
    let a_vec : Fin d → ℤ := fun j ↦ a_fn j * ((q_tot / q_fn j : ℕ) : ℤ)
    obtain ⟨j, hj⟩ := hminor q_tot a_vec hqtot_pos hqtot_le
    have hqj_dvd : q_fn j ∣ q_tot := Finset.dvd_prod_of_mem q_fn (mem_univ j)
    have hrat_eq : (a_vec j : ℝ) / (q_tot : ℝ) = (a_fn j : ℝ) / (q_fn j : ℝ) := by
      set q_div : ℕ := q_tot / q_fn j
      have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
      have hqt_fac : (q_tot : ℝ) = (q_fn j : ℝ) * (q_div : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hqj_dvd).symm
      have ha_eq : (a_vec j : ℝ) = (a_fn j : ℝ) * (q_div : ℝ) := by
        dsimp [a_vec, q_div]; push_cast; rfl
      have hdiv0 : (q_div : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hqtot_pos hqj_dvd) (hqj_pos j)).ne'
      rw [ha_eq, hqt_fac]; field_simp [hqjp, hdiv0]
    rw [hrat_eq] at hj
    have herr_le : Q ^ (2 * c j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1)) ≤
        Q / (N : ℝ) ^ (j.1 + 1) := by
      have hq1 : (1 : ℝ) ≤ (q_fn j : ℝ) := by exact_mod_cast hqj_pos j
      have hQ2c : Q ^ (2 * c j) ≤ Q :=
        (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [hcj_le_half j])).trans_eq
          (Real.rpow_one Q)
      calc Q ^ (2 * c j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1))
          ≤ Q / (1 * (N : ℝ) ^ (j.1 + 1)) :=
            div_le_div₀ hQ_pos.le hQ2c (by positivity)
              (mul_le_mul_of_nonneg_right hq1 (by positivity))
        _ = Q / (N : ℝ) ^ (j.1 + 1) := by rw [one_mul]
    linarith [hdir_err j]
  -- Choose largest index j₀ with Q^(c j₀) < q_{j₀}
  set S_big : Finset (Fin d) := univ.filter (fun j : Fin d ↦ Q ^ (c j) < (q_fn j : ℝ))
  have hSbig_ne : S_big.Nonempty := by
    obtain ⟨j, hj⟩ := hex_big; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  set j₀ : Fin d := S_big.max' hSbig_ne
  have hj₀_big : Q ^ (c j₀) < (q_fn j₀ : ℝ) := (mem_filter.mp (Finset.max'_mem S_big hSbig_ne)).2
  set S_hi : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j₀ < j)
  set S_lo : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j ≤ j₀)
  have hhi_le : ∀ j ∈ S_hi, (q_fn j : ℝ) ≤ Q ^ (c j) := fun j hj ↦ by
    by_contra! hgt
    have hle := Finset.le_max' S_big j (mem_filter.mpr ⟨mem_univ j, hgt⟩)
    rw [mem_filter] at hj; exact not_lt_of_ge hle hj.2
  -- Define q_hi := ∏_{j ∈ S_hi} q_fn j and split high-degree phase into periodic + smooth parts
  set q_hi : ℕ := ∏ j ∈ S_hi, q_fn j
  have hqhi_pos : 1 ≤ q_hi :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by have := hqj_pos j; omega)
  have hqhi_le : (q_hi : ℝ) ≤ Q ^ (∑ j ∈ S_hi, c j) := by
    calc (q_hi : ℝ) = ∏ j ∈ S_hi, (q_fn j : ℝ) := by dsimp [q_hi]; push_cast; rfl
      _ ≤ ∏ j ∈ S_hi, Q ^ (c j) := by gcongr with j hj; exact hhi_le j hj
      _ = Q ^ (∑ j ∈ S_hi, c j) := (Real.rpow_sum_of_pos hQ_pos c S_hi).symm
  let β : Fin d → ℝ := fun j ↦ ξ j - (a_fn j : ℝ) / (q_fn j : ℝ)
  let g_hi : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)))
  have hg_per : ∀ n : ℕ, g_hi n = g_hi (n % q_hi) := fun n ↦ by
    dsimp [g_hi]
    have hdiff_each : ∀ j ∈ S_hi, ∃ m : ℤ,
        (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) -
          ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) = (m : ℝ) :=
      fun j hj ↦ by
        have hqj_dvd : q_fn j ∣ q_hi := Finset.dvd_prod_of_mem q_fn hj
        have h1 : (q_fn j : ℤ) ∣ ((n : ℤ) - ((n % q_hi : ℕ) : ℤ)) := by
          have hqhi_dvd : (q_hi : ℤ) ∣ ((n : ℤ) - ((n % q_hi : ℕ) : ℤ)) := by
            refine ⟨(n / q_hi : ℕ), ?_⟩; have := Nat.div_add_mod n q_hi; omega
          exact (Int.natCast_dvd_natCast.mpr hqj_dvd).trans hqhi_dvd
        obtain ⟨t, ht⟩ := h1.trans (sub_dvd_pow_sub_pow _ _ (j.1 + 1))
        refine ⟨t * a_fn j, ?_⟩
        have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
        have htR : (n : ℝ) ^ (j.1 + 1) - ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) =
            (q_fn j : ℝ) * (t : ℝ) := by exact_mod_cast ht
        push_cast; rw [← sub_mul, htR]; field_simp [hqjp]
    choose m_fn hm_fn using hdiff_each
    have hsum_int : ∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) =
        (∑ j ∈ S_hi, ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ))) +
          ((∑ j ∈ S_hi.attach, m_fn j.1 j.2 : ℤ) : ℝ) := by
      have hsub : ∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) -
          ∑ j ∈ S_hi, ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a_fn j : ℝ) / (q_fn j : ℝ)) =
          ((∑ j ∈ S_hi.attach, m_fn j.1 j.2 : ℤ) : ℝ) := by
        rw [← Finset.sum_sub_distrib, Int.cast_sum, ← Finset.sum_attach S_hi]
        exact Finset.sum_congr rfl fun j _ ↦ hm_fn j.1 j.2
      linarith
    rw [hsum_int, CircleMethod.stdExp_add_intCast]
  obtain ⟨c_hat, hchat_le, hg_exp⟩ := discrete_fourier_periodic_decomp
    hqhi_pos g_hi hg_per (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
  -- Express polyExpSum via Fourier expansion of g_hi and smooth phase ψ_hi
  let ψ_hi : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * β j)
  have hpoly_split : polyExpSum d N ξ = ∑ h ∈ range q_hi, c_hat h *
      ∑ n ∈ Icc 1 N, ψ_hi n * CircleMethod.stdExp
        ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j) := by
    rw [polyExpSum_def]
    have hterm : ∀ n : ℕ, CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) =
        ∑ h ∈ range q_hi, c_hat h * (ψ_hi n * CircleMethod.stdExp
          ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)) := fun n ↦ by
      have hphase : CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) =
          g_hi n * (ψ_hi n * CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)) := by
        dsimp [g_hi, ψ_hi]; rw [← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
        have hunion : S_hi ∪ S_lo = univ := by
          ext j; simp only [S_hi, S_lo, mem_union, mem_filter, mem_univ, true_and]
          exact iff_true_intro (lt_or_ge j₀ j)
        have hdisj : Disjoint S_hi S_lo := by
          rw [Finset.disjoint_left]; intro j h1 h2; rw [mem_filter] at h1 h2
          exact not_lt_of_ge h2.2 h1.2
        congr 1; rw [← hunion, Finset.sum_union hdisj, ← add_assoc]
        congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [β]; ring
      rw [hphase, hg_exp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [show c_hat h * CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ)) *
          (ψ_hi n * CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)) =
          c_hat h * (ψ_hi n * (CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q_hi : ℝ)) *
            CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j))) by ring,
        ← CircleMethod.stdExp_add]
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ by rw [← Finset.mul_sum]
  -- Abel total variation factor for ψ_hi
  have habel_var : 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ_hi (n + 1) - ψ_hi n‖ ≤
      (1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j) := by
    have h1 := sum_norm_diff_stdExp_poly_le (by omega : 1 ≤ N) S_hi β
    have hsum_β : ∑ j ∈ S_hi, (N : ℝ) ^ (j.1 + 1) * |β j| ≤
        (d : ℝ) * Q ^ (2 * ∑ j ∈ S_hi, c j) := by
      have hterm_β : ∀ j ∈ S_hi, (N : ℝ) ^ (j.1 + 1) * |β j| ≤ Q ^ (2 * ∑ i ∈ S_hi, c i) :=
        fun j hj ↦ by
          have herr := hdir_err j
          have hq1 : (1 : ℝ) ≤ (q_fn j : ℝ) := by exact_mod_cast hqj_pos j
          have hcj_le_sum : c j ≤ ∑ i ∈ S_hi, c i :=
            Finset.single_le_sum (fun i _ ↦ (hc_pos i).le) hj
          calc (N : ℝ) ^ (j.1 + 1) * |β j|
              ≤ (N : ℝ) ^ (j.1 + 1) * (Q ^ (2 * c j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1))) :=
                mul_le_mul_of_nonneg_left herr (by positivity)
            _ = Q ^ (2 * c j) / (q_fn j : ℝ) := by
                have hNd : (N : ℝ) ^ (j.1 + 1) ≠ 0 := by positivity
                field_simp [hNd]
            _ ≤ Q ^ (2 * c j) := div_le_self (by positivity) hq1
            _ ≤ Q ^ (2 * ∑ i ∈ S_hi, c i) :=
                Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      calc ∑ j ∈ S_hi, (N : ℝ) ^ (j.1 + 1) * |β j|
          ≤ ∑ _j ∈ S_hi, Q ^ (2 * ∑ i ∈ S_hi, c i) := Finset.sum_le_sum hterm_β
        _ = (#S_hi : ℝ) * Q ^ (2 * ∑ i ∈ S_hi, c i) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * Q ^ (2 * ∑ i ∈ S_hi, c i) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : #S_hi ≤ d := (Finset.card_le_univ S_hi).trans (by simp)
            exact_mod_cast hcard
    have hQ2_ge1 : (1 : ℝ) ≤ Q ^ (2 * ∑ j ∈ S_hi, c j) :=
      Real.one_le_rpow hQ1 (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ (hc_pos j).le))
    calc 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ_hi (n + 1) - ψ_hi n‖
        ≤ 1 + 2 * Real.pi * ((d : ℝ) * Q ^ (2 * ∑ j ∈ S_hi, c j)) := by
          linarith [h1.trans (mul_le_mul_of_nonneg_left hsum_β (by positivity))]
      _ ≤ Q ^ (2 * ∑ j ∈ S_hi, c j) + 2 * Real.pi * ((d : ℝ) * Q ^ (2 * ∑ j ∈ S_hi, c j)) := by
          linarith
      _ = (1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j) := by ring
  -- Uniform partial-sum bound M_in for all h ∈ range q_hi and Y ∈ Icc 1 N
  set d₀ : ℕ := j₀.1 + 1
  set M_in : ℝ := 3 * C_max * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
    Q ^ (-c j₀ / (2 * (2 : ℝ) ^ d₀))
  have hinner_unif : ∀ h ∈ range q_hi, ∀ Y ∈ Icc 1 N,
      ‖∑ n ∈ Icc 1 Y, CircleMethod.stdExp
        ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ ≤ M_in := by
    intro h _ Y hY
    by_cases hj₀_zero : j₀.1 = 0
    · have hSlo_eq : S_lo = {⟨0, hd⟩} := by
        ext j; simp only [S_lo, mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hle ↦ Fin.ext (by change j.1 ≤ j₀.1 at hle; change j.1 = 0; omega),
          fun h ↦ by subst h; change (0 : ℕ) ≤ j₀.1; exact Nat.zero_le _⟩
      have hjeq : j₀ = ⟨0, hd⟩ := Fin.ext hj₀_zero
      simp_rw [hSlo_eq, Finset.sum_singleton, zero_add, pow_one]
      have hqhi_le_half : (q_hi : ℝ) ≤ Q ^ (1 / 2 - c j₀) := by
        refine hqhi_le.trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_)
        have hdisj : Disjoint S_hi {j₀} := by
          rw [Finset.disjoint_singleton_right, mem_filter]; intro h1; exact lt_irrefl _ h1.2
        have hsub : S_hi ∪ {j₀} ⊆ univ := Finset.subset_univ _
        have hsum_le : ∑ j ∈ S_hi, c j + c j₀ ≤ ∑ j : Fin d, c j := by
          rw [← Finset.sum_singleton c j₀, ← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hc_pos j).le
        linarith
      have happrox_hi : ∀ j : Fin d, 0 < j.1 → ∃ a_j : ℤ,
          |ξ j - (a_j : ℝ) / (q_hi : ℝ)| ≤ Q / (N : ℝ) ^ (j.1 + 1) := fun j hjpos ↦ by
        have hj_hi : j ∈ S_hi := mem_filter.mpr ⟨mem_univ j, by change j₀.1 < j.1; omega⟩
        have hqj_dvd : q_fn j ∣ q_hi := Finset.dvd_prod_of_mem q_fn hj_hi
        set q_div : ℕ := q_hi / q_fn j
        refine ⟨a_fn j * (q_div : ℤ), ?_⟩
        have hrat : ((a_fn j * (q_div : ℤ) : ℤ) : ℝ) / (q_hi : ℝ) =
            (a_fn j : ℝ) / (q_fn j : ℝ) := by
          have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
          have hqhi_fac : (q_hi : ℝ) = (q_fn j : ℝ) * (q_div : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hqj_dvd).symm
          have hdiv0 : (q_div : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hqhi_pos hqj_dvd) (hqj_pos j)).ne'
          push_cast; rw [hqhi_fac]; field_simp [hqjp, hdiv0]
        rw [hrat]
        have hq1 : (1 : ℝ) ≤ (q_fn j : ℝ) := by exact_mod_cast hqj_pos j
        have hQ2c : Q ^ (2 * c j) ≤ Q :=
          (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [hcj_le_half j])).trans_eq
            (Real.rpow_one Q)
        have htrans : Q ^ (2 * c j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1)) ≤
            Q / (N : ℝ) ^ (j.1 + 1) := by
          calc Q ^ (2 * c j) / ((q_fn j : ℝ) * (N : ℝ) ^ (j.1 + 1))
              ≤ Q / (1 * (N : ℝ) ^ (j.1 + 1)) :=
                div_le_div₀ hQ_pos.le hQ2c (by positivity)
                  (mul_le_mul_of_nonneg_right hq1 (by positivity))
            _ = Q / (N : ℝ) ^ (j.1 + 1) := by rw [one_mul]
        exact (hdir_err j).trans htrans
      have hH2_0 : 2 ≤ (N : ℝ) / Q ^ (2 * c j₀) := by
        simpa [hjeq] using hH_ge2 ⟨0, hd⟩
      have hlin := poly_minor_inner_linear (Y := Y) (h := h) hd hN hqhi_pos hQ1 (hc_pos j₀)
        (hcj_le_half j₀) hH2_0 hqhi_le_half happrox_hi hminor
      have hpow_le : Q ^ (-c j₀) ≤ Q ^ (-c j₀ / (2 * (2 : ℝ) ^ d₀)) := by
        refine Real.rpow_le_rpow_of_exponent_le hQ1 ?_
        have h2ge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ d₀ := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ d₀ := one_le_pow₀ one_le_two; linarith
        rw [neg_div, neg_le_neg_iff]; exact div_le_self (hc_pos j₀).le h2ge1
      calc _ ≤ 2 * (N : ℝ) * Q ^ (-c j₀) := hlin
        _ ≤ 3 * C_max * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
              Q ^ (-c j₀ / (2 * (2 : ℝ) ^ d₀)) := by
            have h1 : 2 ≤ 3 * C_max * (1 + Real.log (N : ℝ)) ^ K_max := by nlinarith
            have h2 : (N : ℝ) * Q ^ (-c j₀) ≤ (N : ℝ) * Q ^ (-c j₀ / (2 * (2 : ℝ) ^ d₀)) :=
              mul_le_mul_of_nonneg_left hpow_le hNp.le
            nlinarith [show 0 ≤ (N : ℝ) * Q ^ (-c j₀) by positivity]
    · have hd₀_mem : d₀ ∈ Icc 2 d := mem_Icc.mpr ⟨by omega, j₀.2⟩
      have hCw_le : Cw d₀ hd₀_mem ≤ C_max := by
        have h1 := Finset.single_le_sum (fun k _ ↦ (hCw_pos k.1 k.2).le)
          (mem_attach (Icc 2 d) ⟨d₀, hd₀_mem⟩)
        dsimp [C_max]; linarith
      have hKw_le : Kw d₀ hd₀_mem ≤ K_max := by
        have h1 := Finset.single_le_sum (fun k _ ↦ (hKw_pos k.1 k.2).le)
          (mem_attach (Icc 2 d) ⟨d₀, hd₀_mem⟩)
        dsimp [K_max]; linarith
      have hap_j₀ : |ξ j₀ - (a_fn j₀ : ℝ) / (q_fn j₀ : ℝ)| ≤ 1 / (q_fn j₀ : ℝ) ^ 2 := by
        refine (hdir_err j₀).trans ?_
        have h1 : (q_fn j₀ : ℝ) * Q ^ (2 * c j₀) ≤ (N : ℝ) ^ d₀ :=
          (le_div_iff₀ (by positivity)).mp (hqj_hi j₀)
        have hqjp : (0 : ℝ) < q_fn j₀ := Nat.cast_pos.mpr (hqj_pos j₀)
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hqjp)]
        nlinarith
      exact poly_minor_inner_deg hN hY (hqj_pos j₀) (by omega) hQ1 hQ_le (hc_pos j₀)
        (hcj_le_half j₀) hj₀_big (hqj_hi j₀) (hcop_fn j₀) hap_j₀ (hCw_pos d₀ hd₀_mem) hCw_le
        (hKw_pos d₀ hd₀_mem) hKw_le hCmax_ge1 hKmax_pos (hWeyl d₀ hd₀_mem)
  -- Combine Fourier sum over h ∈ range q_hi with Abel summation bound
  have hsum_bd : ‖polyExpSum d N ξ‖ ≤
      (q_hi : ℝ) * ((1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j)) * M_in := by
    rw [hpoly_split]
    calc _ ≤ ∑ h ∈ range q_hi, ‖c_hat h‖ *
              ‖∑ n ∈ Icc 1 N, ψ_hi n * CircleMethod.stdExp
                ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_); rw [norm_mul]
      _ ≤ ∑ _h ∈ range q_hi,
            (1 * (((1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j)) * M_in)) := by
            refine Finset.sum_le_sum fun h hh ↦
              mul_le_mul (hchat_le h hh) ?_ (norm_nonneg _) zero_le_one
            have habel := abel_smooth_phase_le (by omega : 1 ≤ N) ψ_hi
              (fun n ↦ CircleMethod.stdExp
                ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) + ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ξ j))
              (CircleMethod.norm_stdExp _).le (hinner_unif h hh)
            exact habel.trans (mul_le_mul_of_nonneg_right habel_var (by dsimp [M_in]; positivity))
      _ = (q_hi : ℝ) * ((1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j)) * M_in := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]; ring
  -- Combine exponents of Q: 3 * ∑_{j ∈ S_hi} c j - c j₀ / (2 * 2^d₀) ≤ -δ
  have hexp_net :
      (∑ j ∈ S_hi, c j) + 2 * (∑ j ∈ S_hi, c j) + (-c j₀ / (2 * (2 : ℝ) ^ d₀)) ≤ -δ := by
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos two_pos d
    have h2d0_pos : (0 : ℝ) < (2 : ℝ) ^ d₀ := pow_pos two_pos d₀
    have h1 := hc_dom j₀
    have h2 : (2 : ℝ) ^ d₀ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two j₀.2
    have h3 : c j₀ / (2 * (2 : ℝ) ^ d) ≤ c j₀ / (2 * (2 : ℝ) ^ d₀) :=
      div_le_div_of_nonneg_left (hc_pos j₀).le (by positivity) (by linarith)
    have h4 : c_min / (4 * (2 : ℝ) ^ d) ≤ c j₀ / (4 * (2 : ℝ) ^ d) :=
      div_le_div_of_nonneg_right (hcmin_le j₀) (by positivity)
    have h5 : (0 : ℝ) ≤ c j₀ / (2 : ℝ) ^ d := div_nonneg (hc_pos j₀).le h2d_pos.le
    have ha : c j₀ / (12 * (2 : ℝ) ^ d) = (1 / 12 : ℝ) * (c j₀ / (2 : ℝ) ^ d) := by ring
    have hb : c j₀ / (4 * (2 : ℝ) ^ d) = (1 / 4 : ℝ) * (c j₀ / (2 : ℝ) ^ d) := by ring
    have hc' : c j₀ / (2 * (2 : ℝ) ^ d) = (1 / 2 : ℝ) * (c j₀ / (2 : ℝ) ^ d) := by ring
    rw [neg_div]; dsimp [δ]; linarith
  calc ‖polyExpSum d N ξ‖
      ≤ Q ^ (∑ j ∈ S_hi, c j) *
          ((1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j)) * M_in := by
        refine hsum_bd.trans ?_
        have hMnn : 0 ≤ M_in := by dsimp [M_in]; positivity
        have hAnn : 0 ≤ (1 + 2 * Real.pi * (d : ℝ)) * Q ^ (2 * ∑ j ∈ S_hi, c j) := by positivity
        gcongr
    _ = (3 * C_max * (1 + 2 * Real.pi * (d : ℝ))) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
          (Q ^ (∑ j ∈ S_hi, c j) * Q ^ (2 * ∑ j ∈ S_hi, c j) *
            Q ^ (-c j₀ / (2 * (2 : ℝ) ^ d₀))) := by dsimp [M_in]; ring
    _ = (3 * C_max * (1 + 2 * Real.pi * (d : ℝ))) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max *
          Q ^ ((∑ j ∈ S_hi, c j) + 2 * (∑ j ∈ S_hi, c j) + (-c j₀ / (2 * (2 : ℝ) ^ d₀))) := by
        rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
    _ ≤ C_big * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_max * Q ^ (-δ) := by
        have hC_le : 3 * C_max * (1 + 2 * Real.pi * (d : ℝ)) ≤ C_big := le_max_left _ _
        have hQ_pow : Q ^ ((∑ j ∈ S_hi, c j) + 2 * (∑ j ∈ S_hi, c j) +
            (-c j₀ / (2 * (2 : ℝ) ^ d₀))) ≤ Q ^ (-δ) :=
          Real.rpow_le_rpow_of_exponent_le hQ1 hexp_net
        have hlog_nn : 0 ≤ (1 + Real.log (N : ℝ)) ^ K_max := by linarith
        gcongr


/-! ### 3. Major-Arc Asymptotic for `polyExpSum` -/

/-- Comparison of a smooth Riemann sum `∑_{n=1}^N e(polyPhase d β n)` with the continuous
oscillatory integral `N * polyOscInt d N β`. -/
theorem norm_sum_stdExp_polyPhase_sub_oscInt_le {d N : ℕ} (hN : 1 ≤ N) (β : Fin d → ℝ) :
    ‖(∑ n ∈ Icc 1 N, CircleMethod.stdExp (polyPhase d β (n : ℝ))) -
        (N : ℂ) * polyOscInt d (N : ℝ) β‖ ≤
      1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := by
  set f : ℝ → ℂ := fun t ↦ CircleMethod.stdExp (polyPhase d β t)
  have hf_cont : Continuous f := by
    refine CircleMethod.continuous_stdExp.comp ?_
    change Continuous fun t : ℝ ↦ ∑ j : Fin d, t ^ (j.1 + 1) * β j
    fun_prop
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Change of variables: N * ∫_0^1 f(N u) du = ∫_0^N f(t) dt
  have hint_eq : (N : ℂ) * polyOscInt d (N : ℝ) β = ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    rw [polyOscInt_def]
    have hcomp := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1) hNp.ne'
    simp only [mul_zero, mul_one] at hcomp
    have hinv : ((N : ℝ)⁻¹ : ℝ) • (∫ t in (0 : ℝ)..(N : ℝ), f t) =
        ∫ u in (0 : ℝ)..1, f ((N : ℝ) * u) := hcomp.symm
    have hmul : (N : ℂ) * (((N : ℝ)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..(N : ℝ), f t) =
        ∫ t in (0 : ℝ)..(N : ℝ), f t := by
      rw [Complex.real_smul, ← mul_assoc]
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hNC]
    rw [← hinv, hmul]
  -- Split ∫_0^N f(t) dt = ∑_{n=1}^N ∫_{n-1}^n f(t) dt
  have hint_split : ∀ M : ℕ, ∫ t in (0 : ℝ)..(M : ℝ), f t =
      ∑ n ∈ Icc 1 M, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
          ext n; simp only [mem_Icc, mem_insert]; omega
        have hsubR : (((M + 1) - 1 : ℕ) : ℝ) = (M : ℝ) := by
          exact_mod_cast Nat.add_sub_cancel M 1
        rw [hIcc, Finset.sum_insert (by simp), ← ih, hsubR]
        rw [add_comm (∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), f t)]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (0 : ℝ) (M : ℝ))
          (hf_cont.intervalIntegrable (M : ℝ) ((M + 1 : ℕ) : ℝ))).symm
  rw [hint_eq, hint_split N, ← Finset.sum_sub_distrib]
  -- On each unit interval [n-1, n], bound |f(n) - ∫_{n-1}^n f(t) dt|
  have hunit : ∀ n ∈ Icc 1 N,
      ‖f (n : ℝ) - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t‖ ≤
        2 * Real.pi * ∑ j : Fin d,
          ((n : ℝ) ^ (j.1 + 1) - ((n - 1 : ℕ) : ℝ) ^ (j.1 + 1)) * |β j| := fun n hn ↦ by
    rw [mem_Icc] at hn
    have hconst : f (n : ℝ) = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f (n : ℝ) := by
      rw [intervalIntegral.integral_const]
      have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn.1
        have hR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
        linarith
      rw [hlen, one_smul]
    rw [hconst, ← intervalIntegral.integral_sub (intervalIntegrable_const)
      (hf_cont.intervalIntegrable _ _)]
    have hle_ab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    have hpt : ∀ t ∈ Set.Ioc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        ‖f (n : ℝ) - f t‖ ≤ 2 * Real.pi * ∑ j : Fin d,
          ((n : ℝ) ^ (j.1 + 1) - ((n - 1 : ℕ) : ℝ) ^ (j.1 + 1)) * |β j| := fun t ht ↦ by
      refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [polyPhase_def, polyPhase_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← sub_mul, abs_mul]
      have ht_nn : 0 ≤ t := (Nat.cast_nonneg (n - 1)).trans ht.1.le
      have hpow_le : t ^ (j.1 + 1) ≤ (n : ℝ) ^ (j.1 + 1) :=
        pow_le_pow_left₀ ht_nn ht.2 _
      have hpow_ge : ((n - 1 : ℕ) : ℝ) ^ (j.1 + 1) ≤ t ^ (j.1 + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) ht.1.le _
      rw [abs_of_nonneg (sub_nonneg.mpr hpow_le)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := ((n - 1 : ℕ) : ℝ))
      (b := (n : ℝ)) (C := 2 * Real.pi * ∑ j : Fin d,
        ((n : ℝ) ^ (j.1 + 1) - ((n - 1 : ℕ) : ℝ) ^ (j.1 + 1)) * |β j|)
      fun t ht ↦ hpt t (by simpa [Set.uIoc_of_le hle_ab] using ht)
    have hlen : |(n : ℝ) - ((n - 1 : ℕ) : ℝ)| = 1 := by
      have : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel hn.1
      have hR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      rw [show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, abs_one]
    simpa [hlen] using hbd
  -- Telescope ∑_{n=1}^N (n^(j+1) - (n-1)^(j+1)) = N^(j+1)
  have htel : ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ,
      ∑ n ∈ Icc 1 M, ((n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k) = (M : ℝ) ^ k := fun k hk M ↦ by
    induction M with
    | zero => simp [zero_pow (by omega : k ≠ 0)]
    | succ M ih =>
        have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
          ext n; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, show M + 1 - 1 = M by omega]
        ring
  calc ‖∑ n ∈ Icc 1 N, (f (n : ℝ) - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t)‖
      ≤ ∑ n ∈ Icc 1 N, ‖f (n : ℝ) - ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 N, 2 * Real.pi * ∑ j : Fin d,
          ((n : ℝ) ^ (j.1 + 1) - ((n - 1 : ℕ) : ℝ) ^ (j.1 + 1)) * |β j| :=
        Finset.sum_le_sum hunit
    _ = 2 * Real.pi * ∑ j : Fin d,
          (∑ n ∈ Icc 1 N, ((n : ℝ) ^ (j.1 + 1) - ((n - 1 : ℕ) : ℝ) ^ (j.1 + 1))) * |β j| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ = 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [htel (j.1 + 1) (by omega) N]
    _ ≤ 1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := by linarith

/-- **Major-arc asymptotic for `polyExpSum`**: for all `N ≥ 1`, `q ≥ 1`, `a : Fin d → ℤ`, and
`β : Fin d → ℝ`,
`‖polyExpSum d N (a/q + β) - N * completePolySum d q a * polyOscInt d N β‖ ≤
  (2 * q + 1) * (1 + 2 * π * ∑ j, N^(j+1) * |β j|)`. -/
theorem norm_polyExpSum_sub_majorArc_le {d N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    (a : Fin d → ℤ) (β : Fin d → ℝ) :
    ‖polyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) -
        (N : ℂ) * completePolySum d q a * polyOscInt d (N : ℝ) β‖ ≤
      (2 * (q : ℝ) + 1) *
        (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by
  let g : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ))
  let ψ : ℕ → ℂ := fun n ↦ CircleMethod.stdExp (polyPhase d β (n : ℝ))
  set S : ℂ := completePolySum d q a
  -- Periodicity of g modulo q
  have hg_per : ∀ n : ℕ, g n = g (n % q) := fun n ↦ by
    have hdiff : ∀ j : Fin d, ∃ m : ℤ,
        (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) -
          ((n % q : ℕ) : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) = (m : ℝ) := fun j ↦ by
      have h1 : (q : ℤ) ∣ ((n : ℤ) - ((n % q : ℕ) : ℤ)) := by
        refine ⟨(n / q : ℕ), ?_⟩; have := Nat.div_add_mod n q; omega
      obtain ⟨t, ht⟩ := h1.trans (sub_dvd_pow_sub_pow _ _ (j.1 + 1))
      refine ⟨t * a j, ?_⟩
      have hqp : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htR : (n : ℝ) ^ (j.1 + 1) - ((n % q : ℕ) : ℝ) ^ (j.1 + 1) = (q : ℝ) * (t : ℝ) := by
        exact_mod_cast ht
      push_cast; rw [← sub_mul, htR]; field_simp [hqp]
    choose m_fn hm_fn using hdiff
    have hsum : polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ) =
        polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((n % q : ℕ) : ℝ) +
          ((∑ j : Fin d, m_fn j : ℤ) : ℝ) := by
      have hsub : polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ) -
          polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((n % q : ℕ) : ℝ) =
          ((∑ j : Fin d, m_fn j : ℤ) : ℝ) := by
        rw [polyPhase_def, polyPhase_def, ← Finset.sum_sub_distrib, Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hm_fn j
      linarith
    change CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ)) =
      CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((n % q : ℕ) : ℝ))
    rw [hsum, CircleMethod.stdExp_add_intCast]
  have hS_le1 : ‖S‖ ≤ 1 := by
    have h1 : ‖∑ r ∈ range q, g r‖ ≤ (q : ℝ) :=
      (norm_sum_le _ _).trans (by simp [g, CircleMethod.norm_stdExp])
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    change ‖completePolySum d q a‖ ≤ 1
    rw [completePolySum_def, norm_mul, norm_inv, Complex.norm_natCast]
    calc (q : ℝ)⁻¹ * ‖∑ r ∈ range q, g r‖ ≤ (q : ℝ)⁻¹ * (q : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ hqp.ne'
  -- Uniform partial-sum bound: ‖∑_{k=1}^Y (g k - S)‖ ≤ 2 q
  have hpart : ∀ Y ∈ Icc 1 N, ‖∑ k ∈ Icc 1 Y, (g k - S)‖ ≤ 2 * (q : ℝ) := fun Y _ ↦ by
    set m : ℕ := Y / q
    set rem : ℕ := Y % q
    have hY_eq : Y = m * q + rem := by rw [mul_comm]; exact (Nat.div_add_mod Y q).symm
    have hblock : ∀ b : ℕ, ∑ r ∈ range q, g (b * q + r + 1) = (q : ℂ) * S := fun b ↦ by
      have hshift : ∑ r ∈ range q, g (b * q + r + 1) = ∑ r ∈ range q, g r := by
        have hbi : ∑ r ∈ range q, g (b * q + r + 1) = ∑ r ∈ range q, g ((r + 1) % q) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [hg_per (b * q + r + 1), show b * q + r + 1 = (r + 1) + q * b by ring,
              Nat.add_mul_mod_self_left]
        rw [hbi]
        refine Finset.sum_nbij (fun r ↦ (r + 1) % q) ?_ ?_ ?_ ?_
        · intro r _; exact mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe, mem_range] at hr₁ hr₂
          dsimp only at heq
          by_cases h1 : r₁ + 1 < q <;> by_cases h2 : r₂ + 1 < q
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · have hr2 : r₂ + 1 = q := by omega
            rw [Nat.mod_eq_of_lt h1, hr2, Nat.mod_self] at heq; omega
          · have hr1 : r₁ + 1 = q := by omega
            rw [hr1, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
          · omega
        · intro s hs; simp only [Finset.mem_coe, mem_range] at hs
          by_cases hs0 : s = 0
          · refine ⟨q - 1, Finset.mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
            dsimp only; rw [Nat.sub_add_cancel hq, Nat.mod_self, hs0]
          · refine ⟨s - 1, Finset.mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩
            dsimp only; rw [Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mod_eq_of_lt hs]
        · intro r _; rfl
      rw [hshift]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change ∑ r ∈ range q, g r = (q : ℂ) * completePolySum d q a
      rw [completePolySum_def]; dsimp [g]; field_simp [hqC]
    have hsplit : ∑ k ∈ Icc 1 Y, (g k - S) = ∑ r ∈ range rem, (g (m * q + r + 1) - S) := by
      have hfull : ∀ M : ℕ, ∑ k ∈ Icc 1 (M * q), (g k - S) = 0 := fun M ↦ by
        induction M with
        | zero => simp
        | succ M ih =>
            have hMq : (M + 1) * q = M * q + q := by ring
            have hpart_Icc : Icc 1 ((M + 1) * q) =
                Icc 1 (M * q) ∪ Icc (M * q + 1) ((M + 1) * q) := by
              ext k; simp only [mem_Icc, mem_union]; omega
            have hdisj : Disjoint (Icc 1 (M * q)) (Icc (M * q + 1) ((M + 1) * q)) := by
              rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_Icc] at h1 h2; omega
            rw [hpart_Icc, Finset.sum_union hdisj, ih, zero_add]
            have hbi : ∑ k ∈ Icc (M * q + 1) ((M + 1) * q), (g k - S) =
                ∑ r ∈ range q, (g (M * q + r + 1) - S) := by
              refine Finset.sum_nbij (fun k ↦ k - (M * q + 1)) ?_ ?_ ?_ ?_
              · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq
                simp only [Finset.mem_coe, mem_Icc] at hk₁ hk₂; dsimp only at heq; omega
              · intro r hr; simp only [Finset.mem_coe, mem_range] at hr
                refine ⟨M * q + r + 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
                  by dsimp only; omega⟩
              · intro k hk; rw [mem_Icc] at hk; congr 2; omega
            rw [hbi, Finset.sum_sub_distrib, hblock M, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, sub_self]
      have hpart_rem : Icc 1 Y = Icc 1 (m * q) ∪ Icc (m * q + 1) Y := by
        ext k; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (m * q)) (Icc (m * q + 1) Y) := by
        rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_Icc] at h1 h2; omega
      rw [hpart_rem, Finset.sum_union hdisj, hfull m, zero_add]
      refine Finset.sum_nbij (fun k ↦ k - (m * q + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, mem_Icc] at hk₁ hk₂; dsimp only at heq; omega
      · intro r hr; simp only [Finset.mem_coe, mem_range] at hr
        refine ⟨m * q + r + 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro k hk; rw [mem_Icc] at hk; congr 2; omega
    rw [hsplit]
    calc ‖∑ r ∈ range rem, (g (m * q + r + 1) - S)‖
        ≤ ∑ r ∈ range rem, ‖g (m * q + r + 1) - S‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ range rem, (2 : ℝ) := Finset.sum_le_sum fun r _ ↦
          (norm_sub_le _ _).trans (by rw [CircleMethod.norm_stdExp]; linarith)
      _ = 2 * (rem : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 2 * (q : ℝ) := by
          have hrem : (rem : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.mod_lt Y (by omega)).le
          linarith
  -- Split polyExpSum - N * S * polyOscInt = ∑_{n=1}^N ψ(n)(g(n) - S) + S * (∑ ψ(n) - N * osc)
  have hdecomp : polyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) -
      (N : ℂ) * S * polyOscInt d (N : ℝ) β =
      (∑ n ∈ Icc 1 N, ψ n * (g n - S)) +
        S * ((∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β) := by
    have hmul_sum : polyExpSum d N (fun j ↦ (a j : ℝ) / q + β j) =
        ∑ n ∈ Icc 1 N, ψ n * g n := by
      rw [polyExpSum_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [ψ, g]; rw [← CircleMethod.stdExp_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_sum, mul_sub, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
    have hsum_eq : ∑ n ∈ Icc 1 N, (ψ n * (g n - S) + S * ψ n) = ∑ n ∈ Icc 1 N, ψ n * g n :=
      Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum_eq]; ring
  rw [hdecomp]
  have habel := abel_smooth_phase_le hN ψ (fun k ↦ g k - S) (CircleMethod.norm_stdExp _).le hpart
  have hvar := sum_norm_diff_stdExp_poly_le hN (univ : Finset (Fin d)) β
  have hterm1 : ‖∑ n ∈ Icc 1 N, ψ n * (g n - S)‖ ≤
      (2 * (q : ℝ)) * (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by
    have h1 : 1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖ ≤
        1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := by
      dsimp [ψ]; linarith
    calc _ ≤ (1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖) * (2 * (q : ℝ)) := habel
      _ ≤ (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) * (2 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 * (q : ℝ)) * (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by ring
  have hterm2 : ‖S * ((∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β)‖ ≤
      1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := by
    rw [norm_mul]
    calc ‖S‖ * ‖(∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β‖
        ≤ 1 * (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) :=
          mul_le_mul hS_le1 (norm_sum_stdExp_polyPhase_sub_oscInt_le hN β)
            (norm_nonneg _) zero_le_one
      _ = 1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j| := one_mul _
  calc _ ≤ ‖∑ n ∈ Icc 1 N, ψ n * (g n - S)‖ +
            ‖S * ((∑ n ∈ Icc 1 N, ψ n) - (N : ℂ) * polyOscInt d (N : ℝ) β)‖ := norm_add_le _ _
    _ ≤ (2 * (q : ℝ)) * (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) +
          (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := add_le_add hterm1 hterm2
    _ = (2 * (q : ℝ) + 1) * (1 + 2 * Real.pi * ∑ j : Fin d, (N : ℝ) ^ (j.1 + 1) * |β j|) := by ring

end MeasureTheory.WeylPrimeArcs

end
