module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Analysis.Asymptotics.GrowthCatalogue.LogPolyExp
import PaperLib.Dynamics.Ergodic.NilfactorGowers.HyperbolicBilinear
import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import PaperLib.NumberTheory.Analytic.DyadicSummation
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.Analytic.MonotoneAbelSum
import PaperLib.NumberTheory.Analytic.VaughanIdentity
import PaperLib.NumberTheory.DiophantineApproximation.CoprimeDirichlet
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Prime Polynomial Exponential Sums on Minor Arcs

Establishes the zero-$N^\varepsilon$-loss minor-arc estimate for higher-degree polynomial
exponential sums weighted by the von Mangoldt function (`exists_vonMangoldt_poly_rat_bound`):
for every $d \ge 2$ and $B > 0$, there exist $C, M > 0$ depending only on $d, B$ such that
whenever $N \ge 2$, $\deg P \le d$, and the leading coefficient satisfies a coprime rational
approximation $|P_d - p/q| \le 1 / (q \cdot N^d / (\log N)^M)$ with
$(\log N)^M < q \le N^d / (\log N)^M$,
$$\Bigl\|\sum_{n=1}^N \Lambda(n)\, e(P(n))\Bigr\| \le C N (\log N)^{-B}.$$
-/

public section

open scoped Polynomial
open Finset BigOperators

namespace PaperLib.Dynamics.NilfactorGowers

section SmallMInner

/-- Denominator lower bound `L^M₁ < q_m` for the Dirichlet approximation to `m^d * P.coeff d`
in the small-`m` Vaughan Type I inner sum. -/
private lemma small_m_dirichlet_denom_gt {d N m Y q q_m : ℕ} {p p_m : ℤ} (hd : 2 ≤ d)
    (hN : 2 ≤ N) {B B₁ M₁ M E_big : ℝ} (hB : 0 < B) (hB₁ : 0 < B₁) (hM₁ : 0 < M₁)
    (hL4 : 4 ≤ Real.log (N : ℝ))
    (hM_sm : 2 * (d : ℝ) * B₁ + 2 * M₁ + (d : ℝ) * (B + 6) + 6 ≤ M)
    (hE_big : 20 * M + 20 * (d : ℝ) * B₁ + 20 * M₁ + 20 * B + 20 ≤ E_big)
    (hdom : (1 + Real.log (N : ℝ)) ^ E_big ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    {α : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hq_lo : (Real.log (N : ℝ)) ^ M < (q : ℝ))
    (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)
    (hap_strong : |α - (p : ℝ) / q| ≤
      1 / ((q : ℝ) * ((N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)))
    (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ (Real.log (N : ℝ)) ^ B₁)
    (hY1 : 1 ≤ Y) (hY_big : (N : ℝ) / ((m : ℝ) * (Real.log (N : ℝ)) ^ (B + 4)) < (Y : ℝ))
    (hqm_pos : 1 ≤ q_m)
    (hqm_ap : |(m : ℝ) ^ d * α - (p_m : ℝ) / q_m| ≤
      1 / ((q_m : ℝ) * ((Y : ℝ) ^ d / (Real.log (N : ℝ)) ^ M₁))) :
    (Real.log (N : ℝ)) ^ M₁ < (q_m : ℝ) := by
  set L : ℝ := Real.log (N : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_pos : 0 < L := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
  have hM0 : 0 ≤ M := by
    have : 0 ≤ (d : ℝ) * B₁ := by positivity
    have : 0 ≤ (d : ℝ) * (B + 6) := by positivity
    linarith
  have hLpow_le_N20 : ∀ e : ℝ, 0 ≤ e → e ≤ E_big → L ^ e ≤ (N : ℝ) ^ (1 / 20 : ℝ) := fun e he0 he ↦
    (Real.rpow_le_rpow hL_pos.le (by linarith) he0).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans hdom)
  by_contra! hqm_small
  set q_star : ℕ := m ^ d * q_m
  have hqstar_pos : (0 : ℝ) < q_star := by
    exact_mod_cast Nat.mul_pos (pow_pos hm1 d) hqm_pos
  have hqstar_le : (q_star : ℝ) ≤ L ^ ((d : ℝ) * B₁ + M₁) := by
    dsimp [q_star]; push_cast
    calc (m : ℝ) ^ d * (q_m : ℝ)
        ≤ (L ^ B₁) ^ d * L ^ M₁ := mul_le_mul (pow_le_pow_left₀ hm_pos.le hm_le d)
          hqm_small (Nat.cast_nonneg _) (by positivity)
      _ = L ^ ((d : ℝ) * B₁ + M₁) := by
          rw [← Real.rpow_natCast (L ^ B₁), ← Real.rpow_mul hL_pos.le,
            ← Real.rpow_add hL_pos]; congr 1; ring
  have hne_rat : (p : ℝ) / q ≠ (p_m : ℝ) / q_star := by
    intro heq
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hcross : p * (q_star : ℤ) = p_m * (q : ℤ) := by
      have : ((p * (q_star : ℤ) : ℤ) : ℝ) = ((p_m * (q : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp at heq; linarith
      exact_mod_cast this
    have hq_dvd : q ∣ p.natAbs * q_star := by
      have h1 : (q : ℤ) ∣ p * (q_star : ℤ) := ⟨p_m, by linarith⟩
      have h2 := Int.natCast_dvd.mp h1
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h2
    have hq_le_qs : (q : ℝ) ≤ (q_star : ℝ) := Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.mul_pos (pow_pos hm1 d) hqm_pos) (hcop.symm.dvd_of_dvd_mul_left hq_dvd))
    have hqs_lt : (q_star : ℝ) < L ^ M :=
      hqstar_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by
        have : 0 < (d : ℝ) * B₁ + M₁ + (d : ℝ) * (B + 6) + 6 := by positivity
        linarith))
    linarith
  have hsep : 1 / ((q : ℝ) * (q_star : ℝ)) ≤ |(p : ℝ) / q - (p_m : ℝ) / q_star| := by
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hnum_ne : p * (q_star : ℤ) - p_m * (q : ℤ) ≠ 0 := by
      intro h0; apply hne_rat
      have h1 : (p : ℝ) * (q_star : ℝ) = (p_m : ℝ) * (q : ℝ) := by
        have : ((p * (q_star : ℤ) - p_m * (q : ℤ) : ℤ) : ℝ) = 0 := by exact_mod_cast h0
        push_cast at this; linarith
      field_simp; linarith
    have hge1 : (1 : ℝ) ≤ |(p : ℝ) * (q_star : ℝ) - (p_m : ℝ) * (q : ℝ)| := by
      have : (1 : ℤ) ≤ |p * (q_star : ℤ) - p_m * (q : ℤ)| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have heq : |(p : ℝ) / q - (p_m : ℝ) / q_star| =
        |(p : ℝ) * (q_star : ℝ) - (p_m : ℝ) * (q : ℝ)| / ((q : ℝ) * (q_star : ℝ)) := by
      rw [← abs_of_pos (mul_pos hqp hqstar_pos), ← abs_div]; congr 1; field_simp
    rw [heq]; exact div_le_div_of_nonneg_right hge1 (by positivity)
  have hap_qs : |α - (p_m : ℝ) / q_star| ≤ L ^ (M₁ + (d : ℝ) * (B + 4)) / (N : ℝ) ^ d := by
    have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have hqm_cast_pos : (0 : ℝ) < q_m := Nat.cast_pos.mpr hqm_pos
    have heq : α - (p_m : ℝ) / q_star = ((m : ℝ) ^ d * α - (p_m : ℝ) / q_m) / (m : ℝ) ^ d := by
      dsimp [q_star]; push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hm_pow_pos, div_le_iff₀ hm_pow_pos]
    have h1 : |(m : ℝ) ^ d * α - (p_m : ℝ) / q_m| ≤ L ^ M₁ / (Y : ℝ) ^ d := by
      refine hqm_ap.trans ?_
      have hqm1 : (1 : ℝ) ≤ q_m := by exact_mod_cast hqm_pos
      have hle : (Y : ℝ) ^ d / L ^ M₁ ≤ (q_m : ℝ) * ((Y : ℝ) ^ d / L ^ M₁) :=
        le_mul_of_one_le_left (by positivity) hqm1
      calc 1 / ((q_m : ℝ) * ((Y : ℝ) ^ d / L ^ M₁)) ≤ 1 / ((Y : ℝ) ^ d / L ^ M₁) :=
            one_div_le_one_div_of_le (by positivity) hle
        _ = L ^ M₁ / (Y : ℝ) ^ d := by field_simp
    have hmY : (N : ℝ) ^ d / L ^ ((d : ℝ) * (B + 4)) ≤ (m : ℝ) ^ d * (Y : ℝ) ^ d := by
      have h2 : (N : ℝ) / L ^ (B + 4) ≤ (m : ℝ) * (Y : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity)).mp hY_big; linarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 d
      rw [div_pow, mul_pow, ← Real.rpow_natCast (L ^ (B + 4)),
        ← Real.rpow_mul hL_pos.le, mul_comm (B + 4)] at h3
      exact h3
    calc |(m : ℝ) ^ d * α - (p_m : ℝ) / q_m|
        ≤ L ^ M₁ / (Y : ℝ) ^ d := h1
      _ ≤ L ^ (M₁ + (d : ℝ) * (B + 4)) / (N : ℝ) ^ d * (m : ℝ) ^ d := by
          rw [Real.rpow_add hL_pos, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h4 : L ^ M₁ * (N : ℝ) ^ d ≤
              L ^ M₁ * L ^ ((d : ℝ) * (B + 4)) * ((m : ℝ) ^ d * (Y : ℝ) ^ d) := by
            have h4' := mul_le_mul_of_nonneg_left hmY
              (by positivity : (0 : ℝ) ≤ L ^ M₁ * L ^ ((d : ℝ) * (B + 4)))
            have heq2 : L ^ M₁ * L ^ ((d : ℝ) * (B + 4)) *
                ((N : ℝ) ^ d / L ^ ((d : ℝ) * (B + 4))) = L ^ M₁ * (N : ℝ) ^ d := by field_simp
            linarith
          calc L ^ M₁ / (Y : ℝ) ^ d * (N : ℝ) ^ d
              = L ^ M₁ * (N : ℝ) ^ d / (Y : ℝ) ^ d := by ring
            _ ≤ L ^ M₁ * L ^ ((d : ℝ) * (B + 4)) * ((m : ℝ) ^ d * (Y : ℝ) ^ d) /
                  (Y : ℝ) ^ d := by gcongr
            _ = L ^ M₁ * L ^ ((d : ℝ) * (B + 4)) * (m : ℝ) ^ d := by field_simp
  have htri_r : |(p : ℝ) / q - (p_m : ℝ) / q_star| ≤
      |α - (p : ℝ) / q| + |α - (p_m : ℝ) / q_star| := by
    have := abs_sub_le ((p : ℝ) / q) α ((p_m : ℝ) / q_star)
    rw [abs_sub_comm ((p : ℝ) / q) α] at this; exact this
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1le := hsep.trans (htri_r.trans (add_le_add hap_strong hap_qs))
  rw [div_le_iff₀ (mul_pos hqp hqstar_pos)] at h1le
  have h4_le_L2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have hpart1 : 1 / ((q : ℝ) * ((N : ℝ) ^ d / L ^ M)) * ((q : ℝ) * (q_star : ℝ)) ≤ 1 / 4 := by
    have heq : 1 / ((q : ℝ) * ((N : ℝ) ^ d / L ^ M)) * ((q : ℝ) * (q_star : ℝ)) =
        (q_star : ℝ) * L ^ M / (N : ℝ) ^ d := by field_simp
    rw [heq, div_le_iff₀ (by positivity)]
    have hN20_le_Nd : (N : ℝ) ^ (1 / 20 : ℝ) ≤ (N : ℝ) ^ d := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
    have hE_ok : (d : ℝ) * B₁ + M₁ + M + 2 ≤ E_big := by
      have : 0 ≤ (d : ℝ) * B₁ := by positivity
      linarith
    calc (q_star : ℝ) * L ^ M
        ≤ L ^ ((d : ℝ) * B₁ + M₁) * L ^ M := by gcongr
      _ = L ^ ((d : ℝ) * B₁ + M₁ + M) := (Real.rpow_add hL_pos _ _).symm
      _ ≤ (1 / 4 : ℝ) * L ^ ((d : ℝ) * B₁ + M₁ + M + 2) := by
          rw [Real.rpow_add hL_pos ((d : ℝ) * B₁ + M₁ + M) 2]
          nlinarith [show 0 < L ^ ((d : ℝ) * B₁ + M₁ + M) by positivity]
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (hLpow_le_N20 _ (by positivity) hE_ok) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (N : ℝ) ^ d := mul_le_mul_of_nonneg_left hN20_le_Nd (by norm_num)
  have hpart2 : L ^ (M₁ + (d : ℝ) * (B + 4)) / (N : ℝ) ^ d * ((q : ℝ) * (q_star : ℝ)) ≤
      1 / 4 := by
    have hexp_neg : M₁ + (d : ℝ) * (B + 4) + ((d : ℝ) * B₁ + M₁) + 2 ≤ M := by
      have : 0 ≤ (d : ℝ) * B₁ := by positivity
      have : 0 ≤ (d : ℝ) * 2 := by positivity
      linarith
    have hL_le : L ^ (M₁ + (d : ℝ) * (B + 4)) * L ^ ((d : ℝ) * B₁ + M₁) * 4 ≤ L ^ M := by
      calc L ^ (M₁ + (d : ℝ) * (B + 4)) * L ^ ((d : ℝ) * B₁ + M₁) * 4
          ≤ L ^ (M₁ + (d : ℝ) * (B + 4)) * L ^ ((d : ℝ) * B₁ + M₁) * L ^ (2 : ℝ) := by gcongr
        _ = L ^ (M₁ + (d : ℝ) * (B + 4) + ((d : ℝ) * B₁ + M₁) + 2) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
        _ ≤ L ^ M := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_neg
    calc L ^ (M₁ + (d : ℝ) * (B + 4)) / (N : ℝ) ^ d * ((q : ℝ) * (q_star : ℝ))
        ≤ L ^ (M₁ + (d : ℝ) * (B + 4)) / (N : ℝ) ^ d *
            (((N : ℝ) ^ d / L ^ M) * L ^ ((d : ℝ) * B₁ + M₁)) := by gcongr
      _ = (L ^ (M₁ + (d : ℝ) * (B + 4)) * L ^ ((d : ℝ) * B₁ + M₁)) / L ^ M := by field_simp
      _ ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [add_mul] at h1le; linarith

/-- Inner 1D Weyl bound for small `m ≤ ⌊L^B₁⌋₊` and `1 ≤ Y ≤ N / m` in the Vaughan Type I sums. -/
private lemma prime_small_m_weyl_inner {d N m Y q : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {B B₁ M₁ M E_big C_1d K_1d : ℝ} (hB : 0 < B) (hB₁ : 0 < B₁) (hM₁ : 0 < M₁)
    (hC_1d : 0 < C_1d) (hK_1d : 0 < K_1d)
    (hL4 : 4 ≤ Real.log (N : ℝ))
    (hM_sm : 2 * (d : ℝ) * B₁ + 2 * M₁ + (d : ℝ) * (B + 6) + 6 ≤ M)
    (hM₁_ge : (2 : ℝ) ^ d * (B + K_1d + 8) + 2 ≤ M₁)
    (hE_big : 20 * M + 20 * (d : ℝ) * B₁ + 20 * M₁ + 20 * B + 20 ≤ E_big)
    (hdom : (1 + Real.log (N : ℝ)) ^ E_big ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    (hweyl_1d : ∀ (P : ℝ[X]), P.natDegree ≤ d → ∀ (N : ℕ), 1 ≤ N →
      ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
        |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖∑ n ∈ Icc 1 N, CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
          C_1d * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_1d *
            (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ d))
    {P : ℝ[X]} (hP : P.natDegree ≤ d) {p : ℤ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hq_lo : (Real.log (N : ℝ)) ^ M < (q : ℝ))
    (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)
    (hap_strong : |P.coeff d - (p : ℝ) / q| ≤
      1 / ((q : ℝ) * ((N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)))
    (hm1 : 1 ≤ m) (hm_le : (m : ℝ) ≤ (Real.log (N : ℝ)) ^ B₁)
    (hY1 : 1 ≤ Y) (hY2 : Y ≤ N / m) :
    ‖∑ k ∈ Icc 1 Y, CircleMethod.stdExp (P.eval (((m * k : ℕ) : ℝ)))‖ ≤
      (1 + (2 : ℝ) ^ K_1d * 3 * C_1d) * ((N : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ (-(B + 4)) := by
  set L : ℝ := Real.log (N : ℝ)
  set C_sm : ℝ := 1 + (2 : ℝ) ^ K_1d * 3 * C_1d
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_pos : 0 < L := by linarith
  have hM0 : 0 ≤ M := by
    have : 0 ≤ (d : ℝ) * B₁ := by positivity
    have : 0 ≤ (d : ℝ) * (B + 6) := by positivity
    linarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hLpow_le_N20 : ∀ e : ℝ, 0 ≤ e → e ≤ E_big → L ^ e ≤ (N : ℝ) ^ (1 / 20 : ℝ) := fun e he0 he ↦
    (Real.rpow_le_rpow hL_pos.le (by linarith) he0).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans hdom)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hY_le_Nm : (Y : ℝ) ≤ (N : ℝ) / (m : ℝ) := (Nat.cast_le.mpr hY2).trans Nat.cast_div_le
  by_cases hY_tiny : (Y : ℝ) ≤ (N : ℝ) / ((m : ℝ) * L ^ (B + 4))
  · calc ‖∑ k ∈ Icc 1 Y, CircleMethod.stdExp (P.eval (((m * k : ℕ) : ℝ)))‖
        ≤ ∑ k ∈ Icc 1 Y, ‖CircleMethod.stdExp (P.eval (((m * k : ℕ) : ℝ)))‖ := norm_sum_le _ _
      _ = (Y : ℝ) := by
          simp only [CircleMethod.norm_stdExp, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      _ ≤ (N : ℝ) / ((m : ℝ) * L ^ (B + 4)) := hY_tiny
      _ = 1 * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4)) := by
          rw [Real.rpow_neg hL_pos.le]; field_simp
      _ ≤ C_sm * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4)) := by
          have hnn : 0 ≤ (N : ℝ) / (m : ℝ) * L ^ (-(B + 4)) := by positivity
          have : (1 : ℝ) ≤ C_sm := by
            dsimp [C_sm]; linarith [show 0 < (2 : ℝ) ^ K_1d * 3 * C_1d by positivity]
          nlinarith
  · push Not at hY_tiny
    have hYp : (0 : ℝ) < Y := Nat.cast_pos.mpr hY1
    have hY_ge_N : (N : ℝ) / L ^ (B₁ + B + 4) ≤ (Y : ℝ) := by
      have hden : (m : ℝ) * L ^ (B + 4) ≤ L ^ (B₁ + B + 4) := by
        rw [show B₁ + B + 4 = B₁ + (B + 4) by ring, Real.rpow_add hL_pos B₁ (B + 4)]
        exact mul_le_mul_of_nonneg_right hm_le (by positivity)
      exact (div_le_div_of_nonneg_left hNp.le (by positivity) hden).trans hY_tiny.le
    have hYd_ge : L ^ (M₁ + 2) ≤ (Y : ℝ) ^ d := by
      have hN_big : L ^ (d * (B₁ + B + 4) + M₁ + 2) ≤ (N : ℝ) ^ d := by
        have hE1 : B₁ + B + 4 + M₁ + 2 ≤ E_big := by
          have : B₁ ≤ (d : ℝ) * B₁ := by nlinarith
          linarith
        have h1 : L ^ (B₁ + B + 4 + M₁ + 2) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
          hLpow_le_N20 _ (by positivity) hE1
        have h2 : L ^ (d * (B₁ + B + 4) + M₁ + 2) ≤ (L ^ (B₁ + B + 4 + M₁ + 2)) ^ d := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          nlinarith
        have h3 : ((N : ℝ) ^ (1 / 20 : ℝ)) ^ d ≤ (N : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity)
            ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)) d
        exact h2.trans ((pow_le_pow_left₀ (by positivity) h1 d).trans h3)
      have hYpow := pow_le_pow_left₀ (by positivity) hY_ge_N d
      rw [div_pow, ← Real.rpow_natCast (L ^ (B₁ + B + 4)), ← Real.rpow_mul hL_pos.le] at hYpow
      calc L ^ (M₁ + 2)
          = L ^ (d * (B₁ + B + 4) + M₁ + 2) / L ^ ((B₁ + B + 4) * d) := by
            rw [← Real.rpow_sub hL_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ d / L ^ ((B₁ + B + 4) * d) := by gcongr
        _ ≤ (Y : ℝ) ^ d := hYpow
    set Q_m : ℝ := (Y : ℝ) ^ d / L ^ M₁
    have hQm_ge1 : 1 ≤ Q_m := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hYd_ge
    obtain ⟨p_m, q_m, hqm_pos, hqm_le, hqm_cop, hqm_ap⟩ :=
      PaperLib.NumberTheory.DiophantineApproximation.exists_coprime_rat_abs_sub_le
        hQm_ge1 ((m : ℝ) ^ d * P.coeff d)
    have hqm_gt : L ^ M₁ < (q_m : ℝ) :=
      small_m_dirichlet_denom_gt hd hN hB hB₁ hM₁ hL4 hM_sm hE_big hdom hq hcop hq_lo hq_hi
        hap_strong hm1 hm_le hY1 hY_tiny hqm_pos hqm_ap
    set Q : ℝ[X] := P.comp (Polynomial.C (m : ℝ) * Polynomial.X)
    have hQ_deg : Q.natDegree ≤ d := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have h1 : (Polynomial.C (m : ℝ) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      calc P.natDegree * (Polynomial.C (m : ℝ) * Polynomial.X).natDegree
          ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h1
        _ = P.natDegree := mul_one _
        _ ≤ d := hP
    have hQ_coeff : Q.coeff d = (m : ℝ) ^ d * P.coeff d := by
      have hsum : Q = ∑ j ∈ range (d + 1),
          Polynomial.C (P.coeff j * (m : ℝ) ^ j) * Polynomial.X ^ j := by
        let φ : ℝ[X] →+* ℝ[X] :=
          Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (m : ℝ) * Polynomial.X)
        have h1 : Q = φ P := rfl
        conv_lhs => rw [h1, Polynomial.as_sum_range' P (d + 1) (Nat.lt_succ_of_le hP)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change Polynomial.eval₂ Polynomial.C (Polynomial.C (m : ℝ) * Polynomial.X)
          (Polynomial.monomial j (P.coeff j)) = _
        rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
      have hcoeff_sum : (∑ j ∈ range (d + 1),
          Polynomial.C (P.coeff j * (m : ℝ) ^ j) * Polynomial.X ^ j).coeff d =
          ∑ j ∈ range (d + 1),
            (Polynomial.C (P.coeff j * (m : ℝ) ^ j) * Polynomial.X ^ j).coeff d :=
        map_sum (Polynomial.lcoeff ℝ d)
          (fun j ↦ Polynomial.C (P.coeff j * (m : ℝ) ^ j) * Polynomial.X ^ j) (range (d + 1))
      rw [hsum, hcoeff_sum, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul_X_pow]; simp [mul_comm]
      · intro j _ hjd; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hjd.symm]
      · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) hnot
    have hqm_sq : |Q.coeff d - (p_m : ℝ) / q_m| ≤ 1 / (q_m : ℝ) ^ 2 := by
      rw [hQ_coeff]
      have hqm_p : (0 : ℝ) < q_m := Nat.cast_pos.mpr hqm_pos
      refine hqm_ap.trans (one_div_le_one_div_of_le (sq_pos_of_pos hqm_p) ?_)
      rw [sq]; exact mul_le_mul_of_nonneg_left hqm_le hqm_p.le
    have hsum_eq : ∑ k ∈ Icc 1 Y, CircleMethod.stdExp (P.eval (((m * k : ℕ) : ℝ))) =
        ∑ k ∈ Icc 1 Y, CircleMethod.stdExp (Q.eval (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [Q]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Nat.cast_mul]
    rw [hsum_eq]
    have hW := hweyl_1d Q hQ_deg Y hY1 p_m q_m hqm_pos hqm_cop hqm_sq
    have h1 : 1 / (q_m : ℝ) ≤ L ^ (-M₁) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hqm_gt.le
    have h2 : 1 / (Y : ℝ) ≤ L ^ (-M₁) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hE2 : M₁ + B₁ + B + 4 ≤ E_big := by
        have : B₁ ≤ (d : ℝ) * B₁ := by nlinarith
        linarith
      have hN_big : L ^ (M₁ + B₁ + B + 4) ≤ (N : ℝ) :=
        (hLpow_le_N20 _ (by positivity) hE2).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
      have h3 : L ^ M₁ ≤ (N : ℝ) / L ^ (B₁ + B + 4) := by
        rw [le_div_iff₀ (by positivity), ← Real.rpow_add hL_pos]
        exact hN_big.trans_eq' (by congr 1; ring)
      exact h3.trans hY_ge_N
    have h3 : (q_m : ℝ) / (Y : ℝ) ^ d ≤ L ^ (-M₁) := by
      rw [Real.rpow_neg hL_pos.le, ← one_div, div_le_iff₀ (by positivity)]
      calc (q_m : ℝ) ≤ Q_m := hqm_le
        _ = 1 / L ^ M₁ * (Y : ℝ) ^ d := by dsimp [Q_m]; ring
    have hbracket : (1 / (q_m : ℝ) + 1 / (Y : ℝ) + (q_m : ℝ) / (Y : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ d) ≤
        3 * L ^ (-M₁ / (2 : ℝ) ^ d) := by
      have hsum3 : 1 / (q_m : ℝ) + 1 / (Y : ℝ) + (q_m : ℝ) / (Y : ℝ) ^ d ≤ 3 * L ^ (-M₁) := by
        linarith
      have h3pow : (3 : ℝ) ^ (1 / (2 : ℝ) ^ d) ≤ 3 := by
        have hexp : (1 / (2 : ℝ) ^ d) ≤ 1 :=
          div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_one _)
      calc (1 / (q_m : ℝ) + 1 / (Y : ℝ) + (q_m : ℝ) / (Y : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ d)
          ≤ (3 * L ^ (-M₁)) ^ (1 / (2 : ℝ) ^ d) :=
            Real.rpow_le_rpow (by positivity) hsum3 (by positivity)
        _ = (3 : ℝ) ^ (1 / (2 : ℝ) ^ d) * (L ^ (-M₁)) ^ (1 / (2 : ℝ) ^ d) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (3 : ℝ) ^ (1 / (2 : ℝ) ^ d) * L ^ (-M₁ / (2 : ℝ) ^ d) := by
            rw [← Real.rpow_mul hL_pos.le, mul_one_div]
        _ ≤ 3 * L ^ (-M₁ / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_right h3pow (by positivity)
    have hlogY : (1 + Real.log (Y : ℝ)) ^ K_1d ≤ (2 : ℝ) ^ K_1d * L ^ K_1d := by
      have hY_le_N : (Y : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hY2.trans (Nat.div_le_self N m))
      have h1 : 1 + Real.log (Y : ℝ) ≤ 2 * L := by
        have := Real.log_le_log hYp hY_le_N; linarith
      calc (1 + Real.log (Y : ℝ)) ^ K_1d
          ≤ (2 * L) ^ K_1d := Real.rpow_le_rpow
            (by linarith [Real.log_natCast_nonneg Y]) h1 hK_1d.le
        _ = (2 : ℝ) ^ K_1d * L ^ K_1d := Real.mul_rpow (by norm_num) hL_pos.le
    have hexp_win : K_1d + (-M₁ / (2 : ℝ) ^ d) ≤ -(B + 4) := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hdiv : -(M₁ / (2 : ℝ) ^ d) ≤ -(B + K_1d + 8) := by
        rw [neg_le_neg_iff, le_div_iff₀ h2p]; linarith
      rw [neg_div]; linarith
    calc ‖∑ k ∈ Icc 1 Y, CircleMethod.stdExp (Q.eval (k : ℝ))‖
        ≤ C_1d * (Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ K_1d *
            (1 / (q_m : ℝ) + 1 / (Y : ℝ) + (q_m : ℝ) / (Y : ℝ) ^ d) ^ (1 / (2 : ℝ) ^ d) := hW
      _ ≤ C_1d * ((N : ℝ) / (m : ℝ)) * ((2 : ℝ) ^ K_1d * L ^ K_1d) *
            (3 * L ^ (-M₁ / (2 : ℝ) ^ d)) := by
          have hnn1 : 0 ≤ (1 + Real.log (Y : ℝ)) ^ K_1d :=
            Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg Y]) _
          gcongr
      _ = ((2 : ℝ) ^ K_1d * 3 * C_1d) * ((N : ℝ) / (m : ℝ)) *
            (L ^ K_1d * L ^ (-M₁ / (2 : ℝ) ^ d)) := by ring
      _ = ((2 : ℝ) ^ K_1d * 3 * C_1d) * ((N : ℝ) / (m : ℝ)) * L ^ (K_1d + -M₁ / (2 : ℝ) ^ d) := by
          rw [← Real.rpow_add hL_pos]
      _ ≤ ((2 : ℝ) ^ K_1d * 3 * C_1d) * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_win) (by positivity)
      _ ≤ C_sm * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4)) := by
          have : (2 : ℝ) ^ K_1d * 3 * C_1d ≤ C_sm := by dsimp [C_sm]; linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)

end SmallMInner

section HypRange

/-- Uniform saving factor entering the dyadic hyperbolic bilinear bound. -/
private noncomputable def hypUniformFactor (d N M S_sub q : ℕ) : ℝ :=
  4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ) + 2 * (S_sub : ℝ) / (M : ℝ) +
    6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
    6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
    (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
      ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2)

private lemma hypUniformFactor_nonneg (d N M S_sub q : ℕ) :
    0 ≤ hypUniformFactor d N M S_sub q := by
  unfold hypUniformFactor
  positivity

/-- Bounding `hypUniformFactor` by `8 * 16^d * L^(-E₀)` under the minor-arc assumptions. -/
private lemma prime_hypUniformFactor_le {d N M_k S_sub q : ℕ} (hd : 2 ≤ d) (hN : 1024 ≤ N)
    {B_chop B₁ M E₀ : ℝ} (hBchop_pos : 0 < B_chop) (hE₀_pos : 0 < E₀)
    (hL4 : 4 ≤ Real.log (N : ℝ))
    (hB₁_ge : 2 * E₀ + 3 * B_chop + 4 ≤ B₁)
    (hM_ge : 2 * E₀ + (2 * (d : ℝ) + 2) * B_chop + 4 ≤ M)
    (hU_ge_L : (Real.log (N : ℝ)) ^ (B_chop + E₀) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    (hS_le : (S_sub : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ B_chop)
    (hMk_ge : (Real.log (N : ℝ)) ^ B₁ / 2 ≤ (M_k : ℝ))
    (hMk_le : (M_k : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ))
    (hq_lo : (Real.log (N : ℝ)) ^ M < (q : ℝ))
    (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M) :
    hypUniformFactor d N M_k S_sub q ≤ 8 * (16 : ℝ) ^ d * (Real.log (N : ℝ)) ^ (-E₀) := by
  set L : ℝ := Real.log (N : ℝ)
  set U : ℝ := (N : ℝ) ^ (1 / 5 : ℝ)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := by linarith
  unfold hypUniformFactor
  have hb1 : 4 * (S_sub : ℝ) * (M_k : ℝ) / (N : ℝ) ≤ 8 * L ^ (-E₀) := by
    calc 4 * (S_sub : ℝ) * (M_k : ℝ) / (N : ℝ)
        ≤ 4 * (2 * L ^ B_chop) * ((N : ℝ) / U) / (N : ℝ) := by gcongr
      _ = 8 * (L ^ B_chop / U) := by field_simp; ring
      _ ≤ 8 * (L ^ B_chop / L ^ (B_chop + E₀)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hU_ge_L) (by norm_num)
      _ = 8 * L ^ (-E₀) := by rw [← Real.rpow_sub hL_pos]; congr 2; ring
  have hb2 : 2 * (S_sub : ℝ) / (M_k : ℝ) ≤ 8 * L ^ (-E₀) := by
    have hexp : B_chop - B₁ ≤ -E₀ := by linarith
    calc 2 * (S_sub : ℝ) / (M_k : ℝ)
        ≤ 2 * (2 * L ^ B_chop) / (L ^ B₁ / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by norm_num))
            (by positivity) hMk_ge
      _ = 8 * (L ^ B_chop / L ^ B₁) := by ring
      _ = 8 * L ^ (B_chop - B₁) := by rw [← Real.rpow_sub hL_pos]
      _ ≤ 8 * L ^ (-E₀) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by norm_num)
  have hb3 : 6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) ≤ 12 * L ^ (-E₀) := by
    have hq_half : L ^ (M / 2) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hq_lo.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_mul hL_pos.le, show M * (1 / 2 : ℝ) = M / 2 by ring] at h1
    have hexp : B_chop - M / 2 ≤ -E₀ := by
      have : 0 ≤ (d : ℝ) * B_chop := by positivity
      linarith
    calc 6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)
        ≤ 6 * (2 * L ^ B_chop) / L ^ (M / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by norm_num))
            (by positivity) hq_half
      _ = 12 * (L ^ B_chop / L ^ (M / 2)) := by ring
      _ = 12 * L ^ (B_chop - M / 2) := by rw [← Real.rpow_sub hL_pos]
      _ ≤ 12 * L ^ (-E₀) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by norm_num)
  have hb4 : 6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M_k : ℝ)) ^ (1 / 2 : ℝ) ≤
      36 * L ^ (-E₀) := by
    have hinner : 2 * (S_sub : ℝ) / (M_k : ℝ) ≤ 8 * L ^ (B_chop - B₁) := by
      calc 2 * (S_sub : ℝ) / (M_k : ℝ)
          ≤ 2 * (2 * L ^ B_chop) / (L ^ B₁ / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by norm_num))
              (by positivity) hMk_ge
        _ = 8 * L ^ (B_chop - B₁) := by rw [Real.rpow_sub hL_pos]; ring
    have h8half : (8 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
      have h2 := Real.rpow_le_rpow (by norm_num)
        (show (8 : ℝ) ≤ (3 : ℝ) ^ (2 : ℕ) by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (3 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have hexp : B_chop + (B_chop - B₁) * (1 / 2 : ℝ) ≤ -E₀ := by linarith
    calc 6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M_k : ℝ)) ^ (1 / 2 : ℝ)
        ≤ 6 * (2 * L ^ B_chop) * (8 * L ^ (B_chop - B₁)) ^ (1 / 2 : ℝ) := by gcongr
      _ = 12 * L ^ B_chop *
            ((8 : ℝ) ^ (1 / 2 : ℝ) * L ^ ((B_chop - B₁) * (1 / 2 : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hL_pos.le]; ring
      _ ≤ 12 * L ^ B_chop * (3 * L ^ ((B_chop - B₁) * (1 / 2 : ℝ))) := by gcongr
      _ = 36 * L ^ (B_chop + (B_chop - B₁) * (1 / 2 : ℝ)) := by
          rw [Real.rpow_add hL_pos]; ring
      _ ≤ 36 * L ^ (-E₀) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by norm_num)
  have hb5 : (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
        ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2) ≤
      4 * (16 : ℝ) ^ d * L ^ (-E₀) := by
    have hq_rpow : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ ((d : ℝ) / 2) * L ^ (-M / 2) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg q) hq_hi (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.div_rpow (by positivity) (by positivity)] at h1
      have hNd_eq : ((N : ℝ) ^ d) ^ (1 / 2 : ℝ) = (N : ℝ) ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_mul hNp.le]; congr 1; ring
      have hLM_eq : (L ^ M) ^ (1 / 2 : ℝ) = L ^ (M / 2) := by
        rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
      rw [hNd_eq, hLM_eq] at h1
      exact h1.trans_eq (by rw [div_eq_mul_inv, ← Real.rpow_neg hL_pos.le, neg_div])
    have hden_eq : ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2) =
        (N : ℝ) ^ ((d : ℝ) / 2) / ((8 : ℝ) ^ ((d : ℝ) / 2) * (S_sub : ℝ) ^ d) := by
      rw [Real.div_rpow hNp.le (by positivity),
        Real.mul_rpow (by norm_num) (by positivity)]
      have hS2 : ((S_sub : ℝ) ^ (2 : ℕ)) ^ ((d : ℝ) / 2) = (S_sub : ℝ) ^ d := by
        rw [← Real.rpow_natCast (S_sub : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
          show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hS2]
    have h6half : (6 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 4 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (6 : ℝ) * 2 = 12 by norm_num]
      have h2 := Real.rpow_le_rpow (by norm_num)
        (show (12 : ℝ) ≤ (4 : ℝ) ^ (2 : ℕ) by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at h2
      norm_num at h2; exact h2
    have h8d : (8 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ d ≤ (16 : ℝ) ^ d := by
      have h8le : (8 : ℝ) ^ ((d : ℝ) / 2) ≤ (8 : ℝ) ^ d := by
        rw [← Real.rpow_natCast (8 : ℝ) d]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith [show (0 : ℝ) ≤ d by positivity])
      calc (8 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ d
          ≤ (8 : ℝ) ^ d * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right h8le (by positivity)
        _ = (8 * 2 : ℝ) ^ d := (mul_pow _ _ _).symm
        _ = (16 : ℝ) ^ d := by norm_num
    have hexp : B_chop / 2 + (d : ℝ) * B_chop + (-M / 2) ≤ -E₀ := by linarith
    rw [hden_eq]
    have hN_cancel : (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) *
          ((N : ℝ) ^ ((d : ℝ) / 2) * L ^ (-M / 2)) /
        ((N : ℝ) ^ ((d : ℝ) / 2) / ((8 : ℝ) ^ ((d : ℝ) / 2) * (S_sub : ℝ) ^ d)) =
        (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) * (S_sub : ℝ) ^ d *
          L ^ (-M / 2) := by
      have hNd_ne : (N : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      field_simp
    have hpow_fac : (6 * (2 * L ^ B_chop)) ^ (1 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) *
          (2 * L ^ B_chop) ^ d * L ^ (-M / 2) =
        ((6 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) *
          ((8 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ d) *
          L ^ (B_chop / 2 + (d : ℝ) * B_chop + (-M / 2)) := by
      have h1 : (6 * (2 * L ^ B_chop)) ^ (1 / 2 : ℝ) =
          (6 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * L ^ (B_chop / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hL_pos.le,
          show B_chop * (1 / 2 : ℝ) = B_chop / 2 by ring, mul_assoc]
      have h2 : (2 * L ^ B_chop) ^ d = (2 : ℝ) ^ d * L ^ ((d : ℝ) * B_chop) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ B_chop) d, ← Real.rpow_mul hL_pos.le,
          mul_comm B_chop (d : ℝ)]
      rw [h1, h2, Real.rpow_add hL_pos, Real.rpow_add hL_pos]; ring
    calc (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
            ((N : ℝ) ^ ((d : ℝ) / 2) / ((8 : ℝ) ^ ((d : ℝ) / 2) * (S_sub : ℝ) ^ d))
        ≤ (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ ((d : ℝ) / 2) * L ^ (-M / 2)) /
            ((N : ℝ) ^ ((d : ℝ) / 2) / ((8 : ℝ) ^ ((d : ℝ) / 2) * (S_sub : ℝ) ^ d)) := by
          gcongr
      _ = (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) * (S_sub : ℝ) ^ d *
            L ^ (-M / 2) := hN_cancel
      _ ≤ (6 * (2 * L ^ B_chop)) ^ (1 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) *
            (2 * L ^ B_chop) ^ d * L ^ (-M / 2) := by gcongr
      _ = ((6 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) *
            ((8 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ d) *
            L ^ (B_chop / 2 + (d : ℝ) * B_chop + (-M / 2)) := hpow_fac
      _ ≤ 4 * (16 : ℝ) ^ d * L ^ (B_chop / 2 + (d : ℝ) * B_chop + (-M / 2)) := by gcongr
      _ ≤ 4 * (16 : ℝ) ^ d * L ^ (-E₀) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) (by positivity)
  have h16d : (64 : ℝ) ≤ 4 * (16 : ℝ) ^ d := by
    have h1 : (16 : ℝ) ^ 2 ≤ (16 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at h1; linarith
  have hE_nn : 0 ≤ L ^ (-E₀) := by positivity
  nlinarith

/-- Bounding the third (bilinear-saving) term inside `prime_hyp_range_bound`. -/
private lemma prime_hyp_term3_le {d N M_k S_sub q : ℕ} (hd : 2 ≤ d) (hN : 1024 ≤ N)
    {B M E_bi_base C_bi K_bi : ℝ} (hC_bi : 0 < C_bi) (hK_bi : 0 < K_bi)
    (hM_pos : 0 < M) (hL4 : 4 ≤ Real.log (N : ℝ)) (hEbi : E_bi_base = B + K_bi + 8)
    (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)
    (hB_unif_le : hypUniformFactor d N M_k S_sub q ≤
      8 * (16 : ℝ) ^ d * (Real.log (N : ℝ)) ^ (-(E_bi_base / (1 / (2 : ℝ) ^ (2 * d - 2))))) :
    let δ : ℝ := 1 / (2 : ℝ) ^ (2 * d - 2)
    16 * C_bi * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 *
        (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
        (hypUniformFactor d N M_k S_sub q) ^ δ ≤
      256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-(B + 1)) := by
  intro δ
  set L : ℝ := Real.log (N : ℝ)
  set L1 : ℝ := 1 + L
  set E₀ : ℝ := E_bi_base / δ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_pos : 0 < L := by linarith
  have hL1_le : L1 ≤ 2 * L := by dsimp [L1]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hlog2N : 1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ) ≤ 2 * ((d : ℝ) + 1) * L := by
    have hq_le_Nd : (q : ℝ) ≤ (N : ℝ) ^ d :=
      hq_hi.trans (div_le_self (by positivity) (Real.one_le_rpow (by linarith) hM_pos.le))
    have h2Nq : ((2 * N + q + 4 : ℕ) : ℝ) ≤ (N : ℝ) ^ (d + 1) := by
      push_cast
      have hN_le : (N : ℝ) ≤ (N : ℝ) ^ d := by
        have := pow_le_pow_right₀ hN1 (by omega : 1 ≤ d); simpa using this
      have h4_le : (4 : ℝ) ≤ (N : ℝ) ^ d :=
        (show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 4 ≤ N)).trans hN_le
      have h4Nd : 4 * (N : ℝ) ^ d ≤ (N : ℝ) ^ (d + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : 4 ≤ N)) (by positivity)
      linarith
    have hlog_le := Real.log_le_log (by positivity) h2Nq
    rw [Real.log_pow] at hlog_le; push_cast at hlog_le ⊢
    have hd1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * L := by
      have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      nlinarith
    linarith
  have hlogK : (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi ≤
      (2 * ((d : ℝ) + 1)) ^ K_bi * L ^ K_bi := by
    calc (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi
        ≤ (2 * ((d : ℝ) + 1) * L) ^ K_bi :=
          Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg (2 * N + q + 4)])
            hlog2N hK_bi.le
      _ = (2 * ((d : ℝ) + 1)) ^ K_bi * L ^ K_bi := Real.mul_rpow (by positivity) hL_pos.le
  have hB_pow : (hypUniformFactor d N M_k S_sub q) ^ δ ≤
      (8 * (16 : ℝ) ^ d) ^ δ * L ^ (-E_bi_base) := by
    have hnn : 0 ≤ hypUniformFactor d N M_k S_sub q := hypUniformFactor_nonneg d N M_k S_sub q
    calc (hypUniformFactor d N M_k S_sub q) ^ δ
        ≤ (8 * (16 : ℝ) ^ d * L ^ (-E₀)) ^ δ := Real.rpow_le_rpow hnn hB_unif_le hδ_pos.le
      _ = (8 * (16 : ℝ) ^ d) ^ δ * (L ^ (-E₀)) ^ δ :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (8 * (16 : ℝ) ^ d) ^ δ * L ^ (-E_bi_base) := by
          rw [← Real.rpow_mul hL_pos.le]; congr 2; dsimp [E₀]; field_simp
  have hL14 : L1 ^ 4 ≤ 16 * L ^ 4 := by
    calc L1 ^ 4 ≤ (2 * L) ^ 4 := pow_le_pow_left₀ (by linarith) hL1_le 4
      _ = 16 * L ^ 4 := by ring
  have hexp_final : (4 : ℝ) + K_bi + (-E_bi_base) ≤ -(B + 1) := by linarith
  calc 16 * C_bi * (N : ℝ) * L1 ^ 4 *
          (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
          (hypUniformFactor d N M_k S_sub q) ^ δ
      ≤ 16 * C_bi * (N : ℝ) * (16 * L ^ 4) *
          ((2 * ((d : ℝ) + 1)) ^ K_bi * L ^ K_bi) *
          ((8 * (16 : ℝ) ^ d) ^ δ * L ^ (-E_bi_base)) := by
        have hnn_log : 0 ≤ (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi :=
          Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg (2 * N + q + 4)]) _
        have hnn_B : 0 ≤ (hypUniformFactor d N M_k S_sub q) ^ δ :=
          Real.rpow_nonneg (hypUniformFactor_nonneg d N M_k S_sub q) _
        gcongr
    _ = 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ *
          (N : ℝ) * (L ^ (4 : ℝ) * L ^ K_bi * L ^ (-E_bi_base)) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ = 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ *
          (N : ℝ) * L ^ ((4 : ℝ) + K_bi + (-E_bi_base)) := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    _ ≤ 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ *
          (N : ℝ) * L ^ (-(B + 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_final) (by positivity)

/-- `ℓ²` bound for the divisor-weighted sequence `a_w` on a dyadic block `[M_k, M'_k)`. -/
private lemma prime_hyp_a_l2_le {N M_k M'_k : ℕ} (hMk_pos : 1 ≤ M_k) (hM'2 : M'_k ≤ 2 * M_k)
    (h2Mk_N : 2 * M_k ≤ N) {a_w : ℕ → ℂ}
    (ha_w : ∀ m ∈ Icc 1 N, ‖a_w m‖ ≤ (#m.divisors : ℝ) * (1 + Real.log (N : ℝ))) :
    (∑ m ∈ Ico M_k M'_k, ‖a_w m‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  set L1 : ℝ := 1 + Real.log (N : ℝ)
  have h2Mk_pos : 1 ≤ 2 * M_k := by omega
  have hL1_ge1 : 1 ≤ L1 := by
    dsimp [L1]; linarith [Real.log_natCast_nonneg N]
  have hsub : Ico M_k M'_k ⊆ Icc 1 (2 * M_k) := fun m hm ↦ by
    obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm
    exact mem_Icc.mpr ⟨hMk_pos.trans hm1, (Nat.lt_of_lt_of_le hm2 hM'2).le⟩
  have hsum_le : ∑ m ∈ Ico M_k M'_k, ‖a_w m‖ ^ 2 ≤
      ∑ m ∈ Icc 1 (2 * M_k), (#m.divisors : ℝ) ^ 2 * L1 ^ 2 := by
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
    have hmN : m ∈ Icc 1 N := by
      have := mem_Icc.mp (hsub hm)
      exact mem_Icc.mpr ⟨this.1, this.2.trans h2Mk_N⟩
    have h1 := ha_w m hmN
    have h2 : ‖a_w m‖ ^ 2 ≤ ((#m.divisors : ℝ) * L1) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a_w m)]) h1
    exact h2.trans_eq (by ring)
  have hdiv_sq := ArithmeticFunction.sum_Icc_card_divisors_sq_le
    (show (1 : ℝ) ≤ ((2 * M_k : ℕ) : ℝ) by exact_mod_cast h2Mk_pos)
  rw [Nat.floor_natCast] at hdiv_sq
  have hlog_le : 1 + Real.log ((2 * M_k : ℕ) : ℝ) ≤ L1 := by
    dsimp [L1]
    have := Real.log_le_log (Nat.cast_pos.mpr h2Mk_pos) (Nat.cast_le.mpr h2Mk_N)
    linarith
  have hlog3 : (1 + Real.log ((2 * M_k : ℕ) : ℝ)) ^ 3 ≤ L1 ^ 3 :=
    pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg (2 * M_k)]) hlog_le 3
  have hL56 : L1 ^ 5 ≤ L1 ^ 6 := by
    calc L1 ^ 5 = L1 ^ 5 * 1 := (mul_one _).symm
      _ ≤ L1 ^ 5 * L1 := mul_le_mul_of_nonneg_left hL1_ge1 (by positivity)
      _ = L1 ^ 6 := by ring
  have hsq_bound : ∑ m ∈ Ico M_k M'_k, ‖a_w m‖ ^ 2 ≤
      (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) ^ 2 := by
    have hMk_sq : ((M_k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (M_k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hrhs : (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) ^ 2 = 16 * (M_k : ℝ) * L1 ^ 6 := by
      calc (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) ^ 2
          = 16 * ((M_k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * L1 ^ 6 := by ring
        _ = 16 * (M_k : ℝ) * L1 ^ 6 := by rw [hMk_sq]
    rw [hrhs]
    have hdiv_step : ((2 * M_k : ℕ) : ℝ) * (1 + Real.log ((2 * M_k : ℕ) : ℝ)) ^ 3 ≤
        2 * (M_k : ℝ) * L1 ^ 3 := by
      calc ((2 * M_k : ℕ) : ℝ) * (1 + Real.log ((2 * M_k : ℕ) : ℝ)) ^ 3
          ≤ ((2 * M_k : ℕ) : ℝ) * L1 ^ 3 :=
            mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
        _ = 2 * (M_k : ℝ) * L1 ^ 3 := by push_cast; rfl
    calc ∑ m ∈ Ico M_k M'_k, ‖a_w m‖ ^ 2
        ≤ ∑ m ∈ Icc 1 (2 * M_k), (#m.divisors : ℝ) ^ 2 * L1 ^ 2 := hsum_le
      _ = (∑ m ∈ Icc 1 (2 * M_k), (#m.divisors : ℝ) ^ 2) * L1 ^ 2 := by
          rw [Finset.sum_mul]
      _ ≤ (((2 * M_k : ℕ) : ℝ) * (1 + Real.log ((2 * M_k : ℕ) : ℝ)) ^ 3) * L1 ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv_sq (by positivity)
      _ ≤ (2 * (M_k : ℝ) * L1 ^ 3) * L1 ^ 2 :=
          mul_le_mul_of_nonneg_right hdiv_step (by positivity)
      _ = 2 * (M_k : ℝ) * L1 ^ 5 := by ring
      _ ≤ 16 * (M_k : ℝ) * L1 ^ 6 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
            hL56 (by positivity) (by positivity)
  have hrhs_nn : 0 ≤ 4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3 := by positivity
  have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hsq_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrhs_nn,
    show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow

/-- Algebraic expansion and majorization for the dyadic hyperbolic bilinear RHS. -/
private lemma prime_hyp_rhs_expand {N M_k S_sub : ℕ} (hMk_pos : 1 ≤ M_k)
    {L1 C_bi log_fac B_pow : ℝ} (hL1 : 1 ≤ L1) (hC_bi : 0 ≤ C_bi)
    (hlog : 0 ≤ log_fac) (hB : 0 ≤ B_pow) :
    (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) * L1 *
        ((5 * (N : ℝ) / ((M_k : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) + (M_k : ℝ) ^ (1 / 2 : ℝ)) +
          C_bi * ((N : ℝ) / (M_k : ℝ) ^ (1 / 2 : ℝ)) * log_fac * B_pow) ≤
      128 * (N : ℝ) * L1 ^ 5 / (S_sub : ℝ) ^ (1 / 2 : ℝ) + 16 * (M_k : ℝ) * L1 ^ 5 +
        16 * C_bi * (N : ℝ) * L1 ^ 4 * log_fac * B_pow := by
  have hMk_posR : (0 : ℝ) < M_k := Nat.cast_pos.mpr hMk_pos
  have hMk_half_ne : (M_k : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hMk_half_sq : ((M_k : ℝ) ^ (1 / 2 : ℝ)) * ((M_k : ℝ) ^ (1 / 2 : ℝ)) = (M_k : ℝ) := by
    rw [← Real.rpow_add hMk_posR]; norm_num
  have hMS_rpow : ((M_k : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) =
      (M_k : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ) :=
    Real.mul_rpow hMk_posR.le (Nat.cast_nonneg _)
  have hL45 : L1 ^ 4 ≤ L1 ^ 5 := by
    calc L1 ^ 4 = L1 ^ 4 * 1 := (mul_one _).symm
      _ ≤ L1 ^ 4 * L1 := mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = L1 ^ 5 := by ring
  have hexpand : (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) * L1 *
        ((5 * (N : ℝ) / ((M_k : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) + (M_k : ℝ) ^ (1 / 2 : ℝ)) +
          C_bi * ((N : ℝ) / (M_k : ℝ) ^ (1 / 2 : ℝ)) * log_fac * B_pow) =
      20 * (N : ℝ) * L1 ^ 4 / (S_sub : ℝ) ^ (1 / 2 : ℝ) + 4 * (M_k : ℝ) * L1 ^ 4 +
        4 * C_bi * (N : ℝ) * L1 ^ 4 * log_fac * B_pow := by
    rw [hMS_rpow]
    calc (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) * L1 *
          ((5 * (N : ℝ) / ((M_k : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ)) +
              (M_k : ℝ) ^ (1 / 2 : ℝ)) +
            C_bi * ((N : ℝ) / (M_k : ℝ) ^ (1 / 2 : ℝ)) * log_fac * B_pow)
        = 20 * (N : ℝ) * L1 ^ 4 * ((M_k : ℝ) ^ (1 / 2 : ℝ) /
              ((M_k : ℝ) ^ (1 / 2 : ℝ) * (S_sub : ℝ) ^ (1 / 2 : ℝ))) +
            4 * (((M_k : ℝ) ^ (1 / 2 : ℝ)) * ((M_k : ℝ) ^ (1 / 2 : ℝ))) * L1 ^ 4 +
            4 * C_bi * (N : ℝ) * L1 ^ 4 * ((M_k : ℝ) ^ (1 / 2 : ℝ) / (M_k : ℝ) ^ (1 / 2 : ℝ)) *
              log_fac * B_pow := by ring
      _ = 20 * (N : ℝ) * L1 ^ 4 / (S_sub : ℝ) ^ (1 / 2 : ℝ) + 4 * (M_k : ℝ) * L1 ^ 4 +
            4 * C_bi * (N : ℝ) * L1 ^ 4 * log_fac * B_pow := by
          rw [hMk_half_sq, div_self hMk_half_ne, mul_one, div_mul_eq_div_div,
            div_self hMk_half_ne]; ring
  have hc20 : (20 : ℝ) ≤ 128 := by norm_num
  have hc4 : (4 : ℝ) ≤ 16 := by norm_num
  rw [hexpand]
  gcongr

/-- Dyadic hyperbolic bilinear range bound for Vaughan's Type I (large `m`) and Type II sums. -/
private lemma prime_hyp_range_bound {d N A_lo B_hi R_lo S_sub M_cut q : ℕ} (hd : 2 ≤ d)
    (hN : 1024 ≤ N) {B B_chop B₁ M E_bi_base E_big C_bi K_bi : ℝ}
    (hB : 0 < B) (hBchop : B_chop = 2 * B + 14)
    (hEbi : E_bi_base = B + K_bi + 8)
    (hB₁_ge : 2 * (E_bi_base / (1 / (2 : ℝ) ^ (2 * d - 2))) + 3 * B_chop + 4 ≤ B₁)
    (hM_ge : 2 * (E_bi_base / (1 / (2 : ℝ) ^ (2 * d - 2))) + (2 * (d : ℝ) + 2) * B_chop + 4 ≤ M)
    (hC_bi : 0 < C_bi) (hK_bi : 0 < K_bi)
    (hL4 : 4 ≤ Real.log (N : ℝ))
    (hE_big : max (20 * B + 20)
      (20 * (K_bi + E_bi_base / (1 / (2 : ℝ) ^ (2 * d - 2)) + B_chop + 10)) ≤ E_big)
    (hdom : (1 + Real.log (N : ℝ)) ^ E_big ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    (hS_pos : 1 ≤ S_sub) (hS_ge : (Real.log (N : ℝ)) ^ B_chop ≤ (S_sub : ℝ))
    (hS_le : (S_sub : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ B_chop)
    (hMcut_ge : (Real.log (N : ℝ)) ^ B₁ / 2 ≤ (M_cut : ℝ))
    (h2S_Mcut : 2 * S_sub ≤ M_cut + 1)
    (hAlo : M_cut ≤ A_lo) (hBhi : (B_hi : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ))
    (hd_hyp : ∀ {N M M' R_lo S_sub q : ℕ},
      2 * S_sub ≤ M → M ≤ M' → M' ≤ 2 * M → 1 ≤ S_sub → 4 * M ≤ N →
      ∀ (a b : ℕ → ℂ) {B_b : ℝ}, 0 ≤ B_b →
        (∀ r ∈ Ioc R_lo (N / M), ‖b r‖ ≤ B_b) →
        ∀ (P : ℝ[X]), P.natDegree ≤ d →
          ∀ (p : ℤ), 1 ≤ q → Nat.Coprime p.natAbs q →
            |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
            ‖∑ m ∈ Ico M M', a m * ∑ r ∈ Ioc R_lo (N / m), b r *
                CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ)))‖ ≤
              (∑ m ∈ Ico M M', ‖a m‖ ^ 2) ^ (1 / 2 : ℝ) * B_b *
                ((5 * (N : ℝ) / ((M : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
                    (M : ℝ) ^ (1 / 2 : ℝ)) +
                  C_bi * ((N : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ)) *
                    (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
                    (4 * (S_sub : ℝ) * (M : ℝ) / (N : ℝ) +
                      2 * (S_sub : ℝ) / (M : ℝ) +
                      6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
                      6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M : ℝ)) ^ (1 / 2 : ℝ) +
                      (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                        ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2)) ^
                      (1 / (2 : ℝ) ^ (2 * d - 2))))
    {P : ℝ[X]} (hP : P.natDegree ≤ d) {p : ℤ} (hq : 1 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (hq_lo : (Real.log (N : ℝ)) ^ M < (q : ℝ))
    (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)
    (hap_sq : |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {a_w b_w : ℕ → ℂ}
    (ha_w : ∀ m ∈ Icc 1 N, ‖a_w m‖ ≤ (#m.divisors : ℝ) * (1 + Real.log (N : ℝ)))
    (hb_w : ∀ r ∈ Icc 1 N, ‖b_w r‖ ≤ 1 + Real.log (N : ℝ)) :
    let δ : ℝ := 1 / (2 : ℝ) ^ (2 * d - 2)
    ‖∑ m ∈ Ioc A_lo B_hi, a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
        CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))‖ ≤
      4 * (144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
        (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
  intro δ
  set L : ℝ := Real.log (N : ℝ)
  set L1 : ℝ := 1 + L
  set U : ℝ := (N : ℝ) ^ (1 / 5 : ℝ)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_pos : 0 < L := by linarith
  have hL1_le : L1 ≤ 2 * L := by dsimp [L1]; linarith
  have hL1_le54 : L1 ≤ (5 / 4 : ℝ) * L := by dsimp [L1]; linarith
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hL1_geL : L ≤ L1 := by dsimp [L1]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
  have hN20_le_U : (N : ℝ) ^ (1 / 20 : ℝ) ≤ U :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hpow_le_U : ∀ e : ℝ, 0 ≤ e → e ≤ E_big → L1 ^ e ≤ U :=
    fun e _ he ↦ ((Real.rpow_le_rpow_of_exponent_le hL1_ge1 he).trans hdom).trans hN20_le_U
  have hLpow_le_U : ∀ e : ℝ, 0 ≤ e → e ≤ E_big → L ^ e ≤ U :=
    fun e he0 he ↦ (Real.rpow_le_rpow hL_pos.le hL1_geL he0).trans (hpow_le_U e he0 he)
  by_cases hBhi0 : B_hi = 0
  · subst hBhi0
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  rw [PaperLib.NumberTheory.Analytic.sum_Ioc_dyadic_decomp]
  have hBhi_pos : 1 ≤ B_hi := Nat.pos_of_ne_zero hBhi0
  have hBhi_le_N : B_hi ≤ N := by
    have : (B_hi : ℝ) ≤ (N : ℝ) := hBhi.trans (div_le_self hNp.le hU1)
    exact_mod_cast this
  have h4Bhi_le_N : 4 * B_hi ≤ N := by
    have h4_le_U : (4 : ℝ) ≤ U := by
      have h1 : (4 : ℝ) ^ (5 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast (4 : ℝ) 5, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2; exact h2
    have : (4 * B_hi : ℝ) ≤ (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hBhi (by norm_num : (0 : ℝ) ≤ 4)
      have h2 : 4 * ((N : ℝ) / U) ≤ (N : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast this
  set E₀ : ℝ := E_bi_base / δ
  have hE₀_pos : 0 < E₀ := div_pos (by linarith) hδ_pos
  have hBchop_pos : 0 < B_chop := by linarith
  have hM_pos : 0 < M := by
    have : 0 ≤ (2 * (d : ℝ) + 2) * B_chop := by positivity
    linarith
  have hU_ge_L : L ^ (B_chop + E₀) ≤ U :=
    hLpow_le_U (B_chop + E₀) (by positivity)
      (le_trans (by dsimp [E₀]; linarith) ((le_max_right _ _).trans hE_big))
  have hblock_le : ∀ k ∈ range (Nat.log 2 B_hi + 1),
      ‖∑ m ∈ Ico (max (A_lo + 1) (2 ^ k)) (min (B_hi + 1) (2 ^ (k + 1))),
          a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
            CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))‖ ≤
        (144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
          (N : ℝ) * L ^ (-(B + 1)) := by
    intro k _
    set M_k : ℕ := max (A_lo + 1) (2 ^ k)
    set M'_k : ℕ := min (B_hi + 1) (2 ^ (k + 1))
    by_cases hMk_lt : M_k < M'_k
    · have h2S_Mk : 2 * S_sub ≤ M_k := h2S_Mcut.trans (le_trans (by omega) (le_max_left _ _))
      have hM'2 : M'_k ≤ 2 * M_k := by
        have h1 : M'_k ≤ 2 ^ (k + 1) := min_le_right _ _
        have h2 : 2 ^ k ≤ M_k := le_max_right _ _
        rw [pow_succ'] at h1; omega
      have h4Mk_N : 4 * M_k ≤ N := by
        have h1 : M_k ≤ B_hi := by have := min_le_left (B_hi + 1) (2 ^ (k + 1)); omega
        omega
      have hMk_geR : L ^ B₁ / 2 ≤ (M_k : ℝ) :=
        hMcut_ge.trans (by
          exact_mod_cast (le_trans (by omega : M_cut ≤ A_lo + 1) (le_max_left _ _)))
      have hMk_leR : (M_k : ℝ) ≤ (N : ℝ) / U :=
        (Nat.cast_le.mpr (by have := min_le_left (B_hi + 1) (2 ^ (k + 1)); omega)).trans hBhi
      have hL15 : L1 ^ 5 ≤ 4 * L ^ 5 := by
        calc L1 ^ 5 ≤ ((5 / 4 : ℝ) * L) ^ 5 := pow_le_pow_left₀ (by linarith) hL1_le54 5
          _ = (3125 / 1024 : ℝ) * L ^ 5 := by ring
          _ ≤ 4 * L ^ 5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have ht1 : 128 * (N : ℝ) * L1 ^ 5 / (S_sub : ℝ) ^ (1 / 2 : ℝ) ≤
          128 * (N : ℝ) * L ^ (-(B + 1)) := by
        have hShalf : L ^ (B + 7) ≤ (S_sub : ℝ) ^ (1 / 2 : ℝ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hS_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hL_pos.le] at h1
          rwa [show B_chop * (1 / 2 : ℝ) = B + 7 by linarith] at h1
        have hLsub : L ^ (5 : ℝ) / L ^ (B + 7) = L ^ (-(B + 1)) / L := by
          rw [← Real.rpow_sub hL_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hL_pos]
          congr 1; ring
        calc 128 * (N : ℝ) * L1 ^ 5 / (S_sub : ℝ) ^ (1 / 2 : ℝ)
            ≤ 128 * (N : ℝ) * (4 * L ^ 5) / L ^ (B + 7) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hL15 (by positivity)) (by positivity) hShalf
          _ = 512 * (N : ℝ) * (L ^ (5 : ℝ) / L ^ (B + 7)) := by
              rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          _ = (512 / L) * (N : ℝ) * L ^ (-(B + 1)) := by rw [hLsub]; ring
          _ ≤ 128 * (N : ℝ) * L ^ (-(B + 1)) := by
              have h512 : 512 / L ≤ 128 := by rw [div_le_iff₀ hL_pos]; linarith
              gcongr
      have ht2 : 16 * (M_k : ℝ) * L1 ^ 5 ≤ 16 * (N : ℝ) * L ^ (-(B + 1)) := by
        have hLB6 : L1 ^ (B + 6) ≤ U :=
          hpow_le_U (B + 6) (by linarith)
            (le_trans (by linarith) ((le_max_left _ _).trans hE_big))
        have hL15_div : L1 ^ 5 / U ≤ L ^ (-(B + 1)) := by
          calc L1 ^ 5 / U ≤ L1 ^ 5 / L1 ^ (B + 6) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hLB6
            _ = L1 ^ (5 : ℝ) / L1 ^ (B + 6) := by
                rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            _ = L1 ^ (-(B + 1)) := by rw [← Real.rpow_sub (by linarith)]; congr 1; ring
            _ ≤ L ^ (-(B + 1)) := Real.rpow_le_rpow_of_nonpos hL_pos hL1_geL (by linarith)
        calc 16 * (M_k : ℝ) * L1 ^ 5
            ≤ 16 * ((N : ℝ) / U) * L1 ^ 5 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMk_leR (by norm_num)) (by positivity)
          _ = 16 * (N : ℝ) * (L1 ^ 5 / U) := by ring
          _ ≤ 16 * (N : ℝ) * L ^ (-(B + 1)) :=
              mul_le_mul_of_nonneg_left hL15_div (by positivity)
      have hB_unif_le : hypUniformFactor d N M_k S_sub q ≤ 8 * (16 : ℝ) ^ d * L ^ (-E₀) :=
        prime_hypUniformFactor_le hd hN hBchop_pos hE₀_pos hL4 hB₁_ge hM_ge hU_ge_L hS_le hMk_geR
          hMk_leR hq_lo hq_hi
      have ht3 := prime_hyp_term3_le hd hN hC_bi hK_bi hM_pos hL4 hEbi hq_hi hB_unif_le
      have hdyad' : ‖∑ m ∈ Ico M_k M'_k, a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
            CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))‖ ≤
          128 * (N : ℝ) * L1 ^ 5 / (S_sub : ℝ) ^ (1 / 2 : ℝ) + 16 * (M_k : ℝ) * L1 ^ 5 +
          16 * C_bi * (N : ℝ) * L1 ^ 4 * (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
            (hypUniformFactor d N M_k S_sub q) ^ δ := by
        have hMk_pos : 1 ≤ M_k := by omega
        have h2Mk_N : 2 * M_k ≤ N := by omega
        have ha_l2 := prime_hyp_a_l2_le hMk_pos hM'2 h2Mk_N ha_w
        have hb_sub : ∀ r ∈ Ioc R_lo (N / M_k), ‖b_w r‖ ≤ L1 := fun r hr ↦ by
          obtain ⟨_, hr2⟩ := mem_Ioc.mp hr
          exact hb_w r (mem_Icc.mpr ⟨by omega, hr2.trans (Nat.div_le_self N M_k)⟩)
        have hdyad_raw := hd_hyp h2S_Mk hMk_lt.le hM'2 hS_pos h4Mk_N a_w b_w
          (B_b := L1) (by positivity) hb_sub P hP p hq hcop hap_sq
        have hsum_cast :
            (∑ m ∈ Ico M_k M'_k, a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
              CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))) =
            ∑ m ∈ Ico M_k M'_k, a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
              CircleMethod.stdExp (P.eval ((m : ℝ) * (r : ℝ))) := by
          refine Finset.sum_congr rfl fun m _ ↦ congrArg (a_w m * ·) ?_
          refine Finset.sum_congr rfl fun r _ ↦ congrArg (b_w r * ·) ?_
          rw [Nat.cast_mul]
        have huf_eq :
            4 * (S_sub : ℝ) * (M_k : ℝ) / (N : ℝ) + 2 * (S_sub : ℝ) / (M_k : ℝ) +
              6 * (S_sub : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) +
              6 * (S_sub : ℝ) * (2 * (S_sub : ℝ) / (M_k : ℝ)) ^ (1 / 2 : ℝ) +
              (6 * (S_sub : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) /
                ((N : ℝ) / (8 * (S_sub : ℝ) ^ 2)) ^ ((d : ℝ) / 2) =
            hypUniformFactor d N M_k S_sub q := rfl
        have hδ_eq : (1 / (2 : ℝ) ^ (2 * d - 2)) = δ := rfl
        rw [← hsum_cast, huf_eq, hδ_eq] at hdyad_raw
        have hB_nn : 0 ≤ hypUniformFactor d N M_k S_sub q :=
          hypUniformFactor_nonneg d N M_k S_sub q
        have hlog_nn : 0 ≤ 1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ) := by
          linarith [Real.log_natCast_nonneg (2 * N + q + 4)]
        have h1 : 0 ≤ (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi :=
          Real.rpow_nonneg hlog_nn _
        have h2 : 0 ≤ (hypUniformFactor d N M_k S_sub q) ^ δ := Real.rpow_nonneg hB_nn _
        have hfac_nn : 0 ≤ L1 *
            ((5 * (N : ℝ) / ((M_k : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
                (M_k : ℝ) ^ (1 / 2 : ℝ)) +
              C_bi * ((N : ℝ) / (M_k : ℝ) ^ (1 / 2 : ℝ)) *
                (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
                (hypUniformFactor d N M_k S_sub q) ^ δ) := by positivity
        have hdyad : ‖∑ m ∈ Ico M_k M'_k, a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
              CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))‖ ≤
            (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3) * L1 *
              ((5 * (N : ℝ) / ((M_k : ℝ) * (S_sub : ℝ)) ^ (1 / 2 : ℝ) +
                  (M_k : ℝ) ^ (1 / 2 : ℝ)) +
                C_bi * ((N : ℝ) / (M_k : ℝ) ^ (1 / 2 : ℝ)) *
                  (1 + Real.log ((2 * N + q + 4 : ℕ) : ℝ)) ^ K_bi *
                  (hypUniformFactor d N M_k S_sub q) ^ δ) := by
          refine hdyad_raw.trans ?_
          rw [mul_assoc, mul_assoc (4 * (M_k : ℝ) ^ (1 / 2 : ℝ) * L1 ^ 3)]
          exact mul_le_mul_of_nonneg_right ha_l2 hfac_nn
        exact hdyad.trans (prime_hyp_rhs_expand hMk_pos hL1_ge1 hC_bi.le h1 h2)
      exact hdyad'.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
      positivity
  have hcnt : ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) ≤ 4 * L := by
    push_cast
    have h1 := PaperLib.NumberTheory.Analytic.nat_log_two_add_one_le hBhi_pos
    have h2 : Real.log (B_hi : ℝ) ≤ L :=
      Real.log_le_log (Nat.cast_pos.mpr hBhi_pos) (by exact_mod_cast hBhi_le_N)
    linarith
  have hLmul : 4 * L * L ^ (-(B + 1)) = 4 * L ^ (-B) := by
    have : L * L ^ (-(B + 1)) = L ^ (-B) := by
      calc L * L ^ (-(B + 1)) = L ^ (1 : ℝ) * L ^ (-(B + 1)) := by rw [Real.rpow_one]
        _ = L ^ (1 + -(B + 1)) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ (-B) := by congr 1; ring
    linarith
  calc ‖∑ k ∈ range (Nat.log 2 B_hi + 1),
          ∑ m ∈ Ico (max (A_lo + 1) (2 ^ k)) (min (B_hi + 1) (2 ^ (k + 1))),
            a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
              CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))‖
      ≤ ∑ k ∈ range (Nat.log 2 B_hi + 1),
          ‖∑ m ∈ Ico (max (A_lo + 1) (2 ^ k)) (min (B_hi + 1) (2 ^ (k + 1))),
            a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r *
              CircleMethod.stdExp (P.eval (((m * r : ℕ) : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (Nat.log 2 B_hi + 1),
          (144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
            (N : ℝ) * L ^ (-(B + 1)) := Finset.sum_le_sum hblock_le
    _ = ((Nat.log 2 B_hi + 1 : ℕ) : ℝ) *
          ((144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
            (N : ℝ) * L ^ (-(B + 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (4 * L) *
          ((144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
            (N : ℝ) * L ^ (-(B + 1))) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = (144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
          (N : ℝ) * (4 * L * L ^ (-(B + 1))) := by ring
    _ = 4 * (144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi * (8 * (16 : ℝ) ^ d) ^ δ) *
          (N : ℝ) * L ^ (-B) := by rw [hLmul]; ring

end HypRange

section PrimePolyRatBound

/-- Assembles Vaughan's four sums (`S_0`, `S_{I,1}`, `S_{I,2}`, `S_{II}`) from the small-`m`
inner Weyl estimate and the dyadic hyperbolic bilinear range estimate. -/
private lemma prime_vaughan_assemble {N M_cut : ℕ} (hN : 1024 ≤ N) {B B₁ C_sm C_hyp : ℝ}
    (hB₁ : 4 ≤ B₁) (hC_sm : 0 < C_sm)
    (hL4 : 4 ≤ Real.log (N : ℝ))
    (hLB_le : (Real.log (N : ℝ)) ^ (B + 1) ≤ (N : ℝ) ^ (1 / 20 : ℝ))
    (hMcut_ge : (Real.log (N : ℝ)) ^ B₁ / 2 ≤ (M_cut : ℝ))
    (hMcut_le_U : (M_cut : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ))
    (f : ℕ → ℂ) (hf1 : ∀ n, ‖f n‖ = 1)
    (hsmall_inner : ∀ m ∈ Icc 1 M_cut, ∀ Y ∈ Icc 1 (N / m),
      ‖∑ k ∈ Icc 1 Y, f (m * k)‖ ≤
        C_sm * ((N : ℝ) / (m : ℝ)) * (Real.log (N : ℝ)) ^ (-(B + 4)))
    (hhyp_range : ∀ (A_lo B_hi R_lo : ℕ) (a_w b_w : ℕ → ℂ),
      M_cut ≤ A_lo → (B_hi : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) →
      (∀ m ∈ Icc 1 N, ‖a_w m‖ ≤ (#m.divisors : ℝ) * (1 + Real.log (N : ℝ))) →
      (∀ r ∈ Icc 1 N, ‖b_w r‖ ≤ 1 + Real.log (N : ℝ)) →
      ‖∑ m ∈ Ioc A_lo B_hi, a_w m * ∑ r ∈ Ioc R_lo (N / m), b_w r * f (m * r)‖ ≤
        C_hyp * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B)) :
    ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤
      (1 + 6 * C_sm + 3 * C_hyp) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
  set L : ℝ := Real.log (N : ℝ)
  set L1 : ℝ := 1 + L
  set U : ℝ := (N : ℝ) ^ (1 / 5 : ℝ)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL_pos : 0 < L := by linarith
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hL1_geL : L ≤ L1 := by dsimp [L1]; linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hN1 (by norm_num)
  have hfl_div : ∀ m : ℕ, ⌊(N : ℝ) / (m : ℝ)⌋₊ = N / m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.floor_eq_iff (by positivity)).mpr ⟨Nat.cast_div_le, by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
        have hlt : N < (N / m + 1) * m := by
          have := Nat.lt_div_mul_add (a := N) hm; linarith
        exact_mod_cast hlt⟩
  have hN45_eq : (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) / U := by
    dsimp [U]
    calc (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) ^ ((1 : ℝ) - (1 / 5 : ℝ)) := by congr 1; norm_num
      _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_sub hNp 1 (1 / 5)
      _ = (N : ℝ) / (N : ℝ) ^ (1 / 5 : ℝ) := by rw [Real.rpow_one]
  have hv := ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan hU1 hU1 hN1 f
  rw [Nat.floor_natCast] at hv
  -- Piece 1: Vaughan S_0
  have hS0 : ‖ArithmeticFunction.vaughanSumZero U (N : ℝ) f‖ ≤ (N : ℝ) * L ^ (-B) := by
    rw [ArithmeticFunction.vaughanSumZero_eq_sum_mul]
    have hmin : min (N : ℝ) U = U := min_eq_right
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    rw [hmin]
    have h1 : ‖∑ n ∈ Icc 1 ⌊U⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤ U * L := by
      calc ‖∑ n ∈ Icc 1 ⌊U⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖
          ≤ ∑ n ∈ Icc 1 ⌊U⌋₊, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ := norm_sum_le _ _
        _ = ∑ n ∈ Icc 1 ⌊U⌋₊, ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hf1 n, mul_one]
        _ ≤ U * Real.log U := ArithmeticFunction.sum_Icc_vonMangoldt_le hU1
        _ ≤ U * L := mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (hmin ▸ min_le_left _ _)) (by positivity)
    have hUL : U * L ^ (B + 1) ≤ (N : ℝ) := by
      calc U * L ^ (B + 1) ≤ (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) :=
            mul_le_mul_of_nonneg_left hLB_le (by positivity)
        _ = (N : ℝ) ^ ((1 / 5 : ℝ) + (1 / 20 : ℝ)) := (Real.rpow_add hNp _ _).symm
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    have h2 : U * L ≤ (N : ℝ) * L ^ (-B) := by
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc U * L * L ^ B = U * (L ^ (1 : ℝ) * L ^ B) := by rw [Real.rpow_one]; ring
        _ = U * L ^ (B + 1) := by rw [← Real.rpow_add hL_pos]; ring_nf
        _ ≤ (N : ℝ) := hUL
    exact h1.trans h2
  have hharm : ∑ m ∈ Icc 1 M_cut, (1 : ℝ) / (m : ℝ) ≤ 2 * L := by
    have hMcut_pos : 1 ≤ M_cut := by
      have h1 : (4 : ℝ) ≤ L ^ B₁ := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L)
          (by linarith : (1 : ℝ) ≤ B₁)
        rw [Real.rpow_one] at this; linarith
      have : (1 : ℝ) ≤ (M_cut : ℝ) := (by linarith : (1 : ℝ) ≤ L ^ B₁ / 2).trans hMcut_ge
      exact_mod_cast this
    have h1 := Nat.sum_Icc_inv_le_log_add_one hMcut_pos
    have hMcut_le_N : (M_cut : ℝ) ≤ (N : ℝ) := hMcut_le_U.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hlog_le : Real.log (M_cut : ℝ) ≤ L :=
      Real.log_le_log (Nat.cast_pos.mpr hMcut_pos) hMcut_le_N
    have hsum_eq : ∑ m ∈ Icc 1 M_cut, (1 : ℝ) / (m : ℝ) = ∑ m ∈ Icc 1 M_cut, (m : ℝ)⁻¹ := by
      simp [one_div]
    rw [hsum_eq]; linarith
  have hL_comb : L * L ^ (-(B + 4)) = L ^ (-(B + 3)) := by
    calc L * L ^ (-(B + 4)) = L ^ (1 : ℝ) * L ^ (-(B + 4)) := by rw [Real.rpow_one]
      _ = L ^ (1 + -(B + 4)) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ (-(B + 3)) := by congr 1; ring
  have hL_win : L ^ (-(B + 3)) * (2 * L) ≤ 2 * L ^ (-B) := by
    calc L ^ (-(B + 3)) * (2 * L) = 2 * (L ^ (-(B + 3)) * L ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 2 * L ^ (-(B + 3) + 1) := by rw [← Real.rpow_add hL_pos]
      _ ≤ 2 * L ^ (-B) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
  -- Piece 2: Vaughan S_{I,1}
  have hSI1 : ‖ArithmeticFunction.vaughanSumTypeIOne U U (N : ℝ) f‖ ≤
      (2 * C_sm + C_hyp) * (N : ℝ) * L ^ (-B) := by
    rw [ArithmeticFunction.vaughanSumTypeIOne_eq_sum_mul]
    have hMcut_le_UU : M_cut ≤ ⌊U * U⌋₊ := Nat.le_floor (hMcut_le_U.trans (by nlinarith))
    have hsplit : Icc 1 ⌊U * U⌋₊ = Icc 1 M_cut ∪ Ioc M_cut ⌊U * U⌋₊ := by
      ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 M_cut) (Ioc M_cut ⌊U * U⌋₊) := by
      rw [Finset.disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart_sm : ‖∑ m ∈ Icc 1 M_cut, (ArithmeticFunction.vaughanWeightA U U m : ℂ) *
        ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, f (m * k)‖ ≤ 2 * C_sm * (N : ℝ) * L ^ (-B) := by
      have h1 : ‖∑ m ∈ Icc 1 M_cut, (ArithmeticFunction.vaughanWeightA U U m : ℂ) *
            ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, f (m * k)‖ ≤
          (C_sm * (N : ℝ) * L ^ (-(B + 3))) * ∑ m ∈ Icc 1 M_cut, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hmN : (m : ℝ) ≤ (N : ℝ) := ((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hMcut_le_U).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
        have ha_le : |ArithmeticFunction.vaughanWeightA U U m| ≤ L :=
          (ArithmeticFunction.abs_vaughanWeightA_le_log U U hm1).trans
            (Real.log_le_log (Nat.cast_pos.mpr hm1) hmN)
        rw [hfl_div m]
        have hNm_pos : 1 ≤ N / m := Nat.div_pos (by exact_mod_cast hmN) hm1
        have hin := hsmall_inner m hm (N / m) (mem_Icc.mpr ⟨hNm_pos, le_rfl⟩)
        calc |ArithmeticFunction.vaughanWeightA U U m| * ‖∑ k ∈ Icc 1 (N / m), f (m * k)‖
            ≤ L * (C_sm * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4))) :=
              mul_le_mul ha_le hin (norm_nonneg _) hL_pos.le
          _ = C_sm * (N : ℝ) * (L * L ^ (-(B + 4))) * (1 / (m : ℝ)) := by ring
          _ = C_sm * (N : ℝ) * L ^ (-(B + 3)) * (1 / (m : ℝ)) := by rw [hL_comb]
      calc ‖∑ m ∈ Icc 1 M_cut, (ArithmeticFunction.vaughanWeightA U U m : ℂ) *
              ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, f (m * k)‖
          ≤ (C_sm * (N : ℝ) * L ^ (-(B + 3))) * ∑ m ∈ Icc 1 M_cut, (1 : ℝ) / (m : ℝ) := h1
        _ ≤ (C_sm * (N : ℝ) * L ^ (-(B + 3))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = C_sm * (N : ℝ) * (L ^ (-(B + 3)) * (2 * L)) := by ring
        _ ≤ C_sm * (N : ℝ) * (2 * L ^ (-B)) :=
            mul_le_mul_of_nonneg_left hL_win (by positivity)
        _ = 2 * C_sm * (N : ℝ) * L ^ (-B) := by ring
    have hpart_lg : ‖∑ m ∈ Ioc M_cut ⌊U * U⌋₊, (ArithmeticFunction.vaughanWeightA U U m : ℂ) *
        ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, f (m * k)‖ ≤ C_hyp * (N : ℝ) * L ^ (-B) := by
      have heq : (∑ m ∈ Ioc M_cut ⌊U * U⌋₊, (ArithmeticFunction.vaughanWeightA U U m : ℂ) *
          ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, f (m * k)) =
          ∑ m ∈ Ioc M_cut ⌊U * U⌋₊, (ArithmeticFunction.vaughanWeightA U U m : ℂ) *
            ∑ r ∈ Ioc 0 (N / m), (1 : ℂ) * f (m * r) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; rw [hfl_div m]
        have hI : Icc 1 (N / m) = Ioc 0 (N / m) := by ext r; simp only [mem_Icc, mem_Ioc]; omega
        rw [hI]; simp
      rw [heq]
      have hUU_le : ((⌊U * U⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / U := by
        calc ((⌊U * U⌋₊ : ℕ) : ℝ) ≤ U * U := Nat.floor_le (by positivity)
          _ = (N : ℝ) ^ (2 / 5 : ℝ) := by
              dsimp [U]; rw [← Real.rpow_add hNp]; congr 1; norm_num
          _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) / U := hN45_eq
      refine hhyp_range M_cut ⌊U * U⌋₊ 0 (fun m ↦ (ArithmeticFunction.vaughanWeightA U U m : ℂ))
        (fun _ ↦ 1) le_rfl hUU_le (fun m hm ↦ ?_) (fun _ _ ↦ by simpa using hL1_ge1)
      rw [mem_Icc] at hm; rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 : |ArithmeticFunction.vaughanWeightA U U m| ≤ L1 :=
        ((ArithmeticFunction.abs_vaughanWeightA_le_log U U hm.1).trans
          (Real.log_le_log (Nat.cast_pos.mpr hm.1) (by exact_mod_cast hm.2))).trans hL1_geL
      have htau1 : (1 : ℝ) ≤ (#m.divisors : ℝ) := by
        have : 1 ≤ #m.divisors := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        exact_mod_cast this
      nlinarith
    exact (norm_add_le _ _).trans ((add_le_add hpart_sm hpart_lg).trans_eq (by ring))
  -- Piece 3: Vaughan S_{I,2}
  have hSI2 : ‖ArithmeticFunction.vaughanSumTypeITwo U (N : ℝ) f‖ ≤
      (4 * C_sm + C_hyp) * (N : ℝ) * L ^ (-B) := by
    rw [ArithmeticFunction.vaughanSumTypeITwo_eq_sum_mul]
    have hMcut_le_Ufl : M_cut ≤ ⌊U⌋₊ := Nat.le_floor hMcut_le_U
    have hsplit : Icc 1 ⌊U⌋₊ = Icc 1 M_cut ∪ Ioc M_cut ⌊U⌋₊ := by
      ext m; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 M_cut) (Ioc M_cut ⌊U⌋₊) := by
      rw [Finset.disjoint_left]; intro m h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart_sm : ‖∑ m ∈ Icc 1 M_cut, (ArithmeticFunction.moebius m : ℂ) *
        ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, (Real.log (k : ℝ) : ℂ) * f (m * k)‖ ≤
        4 * C_sm * (N : ℝ) * L ^ (-B) := by
      have h1 : ‖∑ m ∈ Icc 1 M_cut, (ArithmeticFunction.moebius m : ℂ) *
            ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, (Real.log (k : ℝ) : ℂ) * f (m * k)‖ ≤
          (2 * C_sm * (N : ℝ) * L ^ (-(B + 3))) * ∑ m ∈ Icc 1 M_cut, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        rw [norm_mul]
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hmN : (m : ℝ) ≤ (N : ℝ) := ((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hMcut_le_U).trans
          ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
        have hmu : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        rw [hfl_div m]
        have hNm_pos : 1 ≤ N / m := Nat.div_pos (by exact_mod_cast hmN) hm1
        have habel := PaperLib.NumberTheory.Analytic.norm_sum_Icc_log_mul_le
          hNm_pos (fun k ↦ f (m * k)) (hsmall_inner m hm)
        have hlogNm : Real.log ((N / m : ℕ) : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr hNm_pos) (by exact_mod_cast Nat.div_le_self N m)
        calc ‖(ArithmeticFunction.moebius m : ℂ)‖ *
              ‖∑ k ∈ Icc 1 (N / m), (Real.log (k : ℝ) : ℂ) * f (m * k)‖
            ≤ 1 * (2 * Real.log ((N / m : ℕ) : ℝ) *
                (C_sm * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4)))) :=
              mul_le_mul hmu habel (norm_nonneg _) zero_le_one
          _ ≤ 2 * L * (C_sm * ((N : ℝ) / (m : ℝ)) * L ^ (-(B + 4))) := by
              rw [one_mul]; gcongr
          _ = 2 * C_sm * (N : ℝ) * (L * L ^ (-(B + 4))) * (1 / (m : ℝ)) := by ring
          _ = 2 * C_sm * (N : ℝ) * L ^ (-(B + 3)) * (1 / (m : ℝ)) := by rw [hL_comb]
      calc ‖∑ m ∈ Icc 1 M_cut, (ArithmeticFunction.moebius m : ℂ) *
              ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, (Real.log (k : ℝ) : ℂ) * f (m * k)‖
          ≤ (2 * C_sm * (N : ℝ) * L ^ (-(B + 3))) * ∑ m ∈ Icc 1 M_cut, (1 : ℝ) / (m : ℝ) := h1
        _ ≤ (2 * C_sm * (N : ℝ) * L ^ (-(B + 3))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = 2 * C_sm * (N : ℝ) * (L ^ (-(B + 3)) * (2 * L)) := by ring
        _ ≤ 2 * C_sm * (N : ℝ) * (2 * L ^ (-B)) :=
            mul_le_mul_of_nonneg_left hL_win (by positivity)
        _ = 4 * C_sm * (N : ℝ) * L ^ (-B) := by ring
    have hpart_lg : ‖∑ m ∈ Ioc M_cut ⌊U⌋₊, (ArithmeticFunction.moebius m : ℂ) *
        ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, (Real.log (k : ℝ) : ℂ) * f (m * k)‖ ≤
        C_hyp * (N : ℝ) * L ^ (-B) := by
      have heq : (∑ m ∈ Ioc M_cut ⌊U⌋₊, (ArithmeticFunction.moebius m : ℂ) *
          ∑ k ∈ Icc 1 ⌊(N : ℝ) / m⌋₊, (Real.log (k : ℝ) : ℂ) * f (m * k)) =
          ∑ m ∈ Ioc M_cut ⌊U⌋₊, (ArithmeticFunction.moebius m : ℂ) *
            ∑ r ∈ Ioc 0 (N / m), (Real.log (r : ℝ) : ℂ) * f (m * r) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; rw [hfl_div m]
        have hI : Icc 1 (N / m) = Ioc 0 (N / m) := by ext r; simp only [mem_Icc, mem_Ioc]; omega
        rw [hI]
      rw [heq]
      have hU_le_NU : ((⌊U⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / U := by
        calc ((⌊U⌋₊ : ℕ) : ℝ) ≤ U := Nat.floor_le (by positivity)
          _ = (N : ℝ) ^ (1 / 5 : ℝ) := rfl
          _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) / U := hN45_eq
      refine hhyp_range M_cut ⌊U⌋₊ 0 (fun m ↦ (ArithmeticFunction.moebius m : ℂ))
        (fun r ↦ (Real.log (r : ℝ) : ℂ)) le_rfl hU_le_NU (fun m hm ↦ ?_) (fun r hr ↦ ?_)
      · rw [mem_Icc] at hm
        have hmu : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        have htau1 : (1 : ℝ) ≤ (#m.divisors : ℝ) := by
          have : 1 ≤ #m.divisors := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          exact_mod_cast this
        nlinarith
      · rw [mem_Icc] at hr
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg r)]
        exact (Real.log_le_log (Nat.cast_pos.mpr hr.1) (by exact_mod_cast hr.2)).trans hL1_geL
    exact (norm_add_le _ _).trans ((add_le_add hpart_sm hpart_lg).trans_eq (by ring))
  -- Piece 4: Vaughan S_{II}
  have hSII : ‖ArithmeticFunction.vaughanSumTypeII U U (N : ℝ) f‖ ≤ C_hyp * (N : ℝ) * L ^ (-B) := by
    rw [ArithmeticFunction.vaughanSumTypeII_eq_sum_mul]
    have heq : (∑ m ∈ Ioc ⌊U⌋₊ ⌊(N : ℝ) / U⌋₊, (ArithmeticFunction.vaughanWeightB U m : ℂ) *
        ∑ r ∈ Ioc ⌊U⌋₊ ⌊(N : ℝ) / m⌋₊, (ArithmeticFunction.vonMangoldt r : ℂ) * f (m * r)) =
        ∑ m ∈ Ioc ⌊U⌋₊ ⌊(N : ℝ) / U⌋₊, (ArithmeticFunction.vaughanWeightB U m : ℂ) *
          ∑ r ∈ Ioc ⌊U⌋₊ (N / m), (ArithmeticFunction.vonMangoldt r : ℂ) * f (m * r) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; rw [hfl_div m]
    rw [heq]
    refine hhyp_range ⌊U⌋₊ ⌊(N : ℝ) / U⌋₊ ⌊U⌋₊
      (fun m ↦ (ArithmeticFunction.vaughanWeightB U m : ℂ))
      (fun r ↦ (ArithmeticFunction.vonMangoldt r : ℂ))
      (Nat.le_floor hMcut_le_U) (Nat.floor_le (by positivity))
      (fun m _ ↦ ?_) (fun r hr ↦ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      calc |ArithmeticFunction.vaughanWeightB U m|
          ≤ (#m.divisors : ℝ) := ArithmeticFunction.abs_vaughanWeightB_le_card_divisors U m
        _ ≤ (#m.divisors : ℝ) * L1 := le_mul_of_one_le_right (Nat.cast_nonneg _) hL1_ge1
    · rw [mem_Icc] at hr
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ((ArithmeticFunction.vonMangoldt_le_log).trans
        (Real.log_le_log (Nat.cast_pos.mpr hr.1) (by exact_mod_cast hr.2))).trans hL1_geL
  rw [hv]
  set z₀ := ArithmeticFunction.vaughanSumZero U (N : ℝ) f
  set z₁ := ArithmeticFunction.vaughanSumTypeIOne U U (N : ℝ) f
  set z₂ := ArithmeticFunction.vaughanSumTypeITwo U (N : ℝ) f
  set z₃ := ArithmeticFunction.vaughanSumTypeII U U (N : ℝ) f
  have htri : ‖z₀ - z₁ + z₂ + z₃‖ ≤ ‖z₀‖ + ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
    linarith [norm_add_le (z₀ - z₁ + z₂) z₃, norm_add_le (z₀ - z₁) z₂, norm_sub_le z₀ z₁]
  linarith

/-- **Zero-$N^\varepsilon$-loss prime polynomial minor-arc bound for degree `d ≥ 2`**:
for every `d ≥ 2` and `B > 0`, there exist `C, M > 0` depending only on `d` and `B` such that
for any `N ≥ 2`, any polynomial `P : ℝ[X]` of degree `≤ d`, and any coprime rational
approximation `|P.coeff d - p / q| ≤ 1 / (q * (N^d / (log N)^M))` with
`(log N)^M < q ≤ N^d / (log N)^M`,
`‖∑ n ∈ Icc 1 N, Λ(n) * e(P(n))‖ ≤ C * N * (log N)^(-B)`. -/
theorem exists_vonMangoldt_poly_rat_bound (d : ℕ) (hd : 2 ≤ d) (B : ℝ) (hB : 0 < B) :
    ∃ (C M : ℝ), 0 < C ∧ 0 < M ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (P : ℝ[X]), P.natDegree ≤ d →
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
          (Real.log (N : ℝ)) ^ M < (q : ℝ) →
          (q : ℝ) ≤ (N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M →
          |P.coeff d - (p : ℝ) / q| ≤
            1 / ((q : ℝ) * ((N : ℝ) ^ d / (Real.log (N : ℝ)) ^ M)) →
          ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
              CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
            C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
  obtain ⟨C_1d, K_1d, hC_1d, hK_1d, hweyl_1d⟩ :=
    MeasureTheory.WeylPrimeArcs.exists_log_weyl_Icc_bound d hd
  obtain ⟨C_bi, K_bi, hC_bi, hK_bi, hbi⟩ :=
    PaperLib.Dynamics.NilfactorGowers.exists_dyadic_hyperbolic_bilinear_bound d hd
  set δ : ℝ := 1 / (2 : ℝ) ^ (2 * d - 2)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set B_chop : ℝ := 2 * B + 14
  set E_bi_base : ℝ := B + K_bi + 8
  set B₁ : ℝ := 2 * (E_bi_base / δ) + 3 * B_chop + 4
  set M₁ : ℝ := (2 : ℝ) ^ d * (B + K_1d + 8) + 2
  set M_bi : ℝ := 2 * (E_bi_base / δ) + (2 * (d : ℝ) + 2) * B_chop + 4
  set M_sm : ℝ := 2 * (d : ℝ) * B₁ + 2 * M₁ + (d : ℝ) * (B + 6) + 6
  set M : ℝ := max M_bi M_sm
  have hBchop_pos : 0 < B_chop := by dsimp [B_chop]; linarith
  have hB₁_pos : 0 < B₁ := by dsimp [B₁, E_bi_base]; positivity
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  have hM_pos : 0 < M := lt_of_lt_of_le (by dsimp [M_bi, E_bi_base]; positivity) (le_max_left _ _)
  set E_big : ℝ := max (20 * M + 20 * (d : ℝ) * B₁ + 20 * M₁ + 20 * B_chop + 20 * B + 20)
    (20 * (K_bi + K_1d + E_bi_base / δ + B_chop + 10))
  have hE_left : 20 * M + 20 * (d : ℝ) * B₁ + 20 * M₁ + 20 * B_chop + 20 * B + 20 ≤ E_big :=
    le_max_left _ _
  have hE_right : 20 * (K_bi + K_1d + E_bi_base / δ + B_chop + 10) ≤ E_big := le_max_right _ _
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨N₀_raw, hN₀_raw, hlog_dom⟩ :=
    PaperLib.Asymptotics.GrowthCat.exists_nat_one_add_log_rpow_le
      (E := E_big) (η := (1 / 20 : ℝ)) (by dsimp [E_big]; positivity) (by norm_num)
  set N₀ : ℕ := max N₀_raw (max 1024 (Nat.ceil (Real.exp 4) + 1))
  set C_hyp : ℝ := 4 * (144 + 256 * C_bi * (2 * ((d : ℝ) + 1)) ^ K_bi *
    (8 * (16 : ℝ) ^ d) ^ δ)
  set C_sm : ℝ := 1 + (2 : ℝ) ^ K_1d * 3 * C_1d
  set C_big : ℝ := 1 + 6 * C_sm + 3 * C_hyp
  set C : ℝ := max C_big ((1 + Real.log (N₀ : ℝ)) ^ (B + 1))
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by dsimp [C_big, C_sm, C_hyp]; positivity) (le_max_left _ _)
  refine ⟨C, M, hC_pos, hM_pos, fun N hN P hP p q hq hcop hq_lo hq_hi hap_strong ↦ ?_⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hN_small : N < N₀
  · have htriv : ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤ (N : ℝ) * Real.log (N : ℝ) := by
      calc ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
              CircleMethod.stdExp (P.eval (n : ℝ))‖
          ≤ ∑ n ∈ Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
              CircleMethod.stdExp (P.eval (n : ℝ))‖ := norm_sum_le _ _
        _ = ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ (N : ℝ) * Real.log (N : ℝ) := by
            simpa [Nat.floor_natCast] using ArithmeticFunction.sum_Icc_vonMangoldt_le hN1
    have hlog_le : Real.log (N : ℝ) ≤ 1 + Real.log (N₀ : ℝ) := by
      linarith [Real.log_le_log hNp (by exact_mod_cast hN_small.le : (N : ℝ) ≤ N₀)]
    have h1 : (Real.log (N : ℝ)) ^ (B + 1) ≤ C :=
      (Real.rpow_le_rpow hlogN_pos.le hlog_le (by linarith)).trans (le_max_right _ _)
    have h2 : Real.log (N : ℝ) ≤ C * (Real.log (N : ℝ)) ^ (-B) := by
      rw [Real.rpow_neg hlogN_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ B
          = (Real.log (N : ℝ)) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ B := by rw [Real.rpow_one]
        _ = (Real.log (N : ℝ)) ^ (B + 1) := by rw [← Real.rpow_add hlogN_pos]; ring_nf
        _ ≤ C := h1
    calc ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
            CircleMethod.stdExp (P.eval (n : ℝ))‖
        ≤ (N : ℝ) * Real.log (N : ℝ) := htriv
      _ ≤ (N : ℝ) * (C * (Real.log (N : ℝ)) ^ (-B)) := mul_le_mul_of_nonneg_left h2 hNp.le
      _ = C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by ring
  push Not at hN_small
  have hN_ge_raw : N₀_raw ≤ N := (le_max_left _ _).trans hN_small
  have hN_ge1024 : 1024 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN_small
  have hlogN_ge4 : 4 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 4 ≤ (N : ℝ) := by
      have h2 : ⌈Real.exp 4⌉₊ ≤ N := by
        have := ((le_max_right 1024 _).trans (le_max_right N₀_raw _)).trans hN_small; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have h2 := Real.log_le_log (Real.exp_pos 4) h1
    rwa [Real.log_exp] at h2
  set L : ℝ := Real.log (N : ℝ)
  set L1 : ℝ := 1 + L
  have hL_pos : 0 < L := by linarith
  have hL1_ge1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hL1_geL : L ≤ L1 := by dsimp [L1]; linarith
  have hdom_all : L1 ^ E_big ≤ (N : ℝ) ^ (1 / 20 : ℝ) := hlog_dom N hN_ge_raw
  have hLpow_le_N20 : ∀ e : ℝ, 0 ≤ e → e ≤ E_big → L ^ e ≤ (N : ℝ) ^ (1 / 20 : ℝ) := fun e he0 he ↦
    (Real.rpow_le_rpow hL_pos.le hL1_geL he0).trans
      ((Real.rpow_le_rpow_of_exponent_le hL1_ge1 he).trans hdom_all)
  have hap_sq : |P.coeff d - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    refine hap_strong.trans (one_div_le_one_div_of_le (sq_pos_of_pos hqp) ?_)
    rw [sq]; exact mul_le_mul_of_nonneg_left hq_hi hqp.le
  set S_sub : ℕ := ⌈L ^ B_chop⌉₊
  have hS_ge : L ^ B_chop ≤ (S_sub : ℝ) := Nat.le_ceil _
  have hS_pos : 1 ≤ S_sub := Nat.ceil_pos.mpr (by positivity)
  have hS_le : (S_sub : ℝ) ≤ 2 * L ^ B_chop := by
    have h1 : 1 ≤ L ^ B_chop := Real.one_le_rpow (by linarith) hBchop_pos.le
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ B_chop)]
  set M_cut : ℕ := ⌊L ^ B₁⌋₊
  have hEbi_pos : 0 < E_bi_base / δ := div_pos (by dsimp [E_bi_base]; positivity) hδ_pos
  have hB₁_ge4 : 4 ≤ B₁ := by dsimp [B₁]; linarith
  have hMcut_ge : L ^ B₁ / 2 ≤ (M_cut : ℝ) := by
    have h1 : 2 ≤ L ^ B₁ := by
      have : L ^ (1 : ℝ) ≤ L ^ B₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_one] at this; linarith
    linarith [Nat.lt_floor_add_one (L ^ B₁)]
  have hMcut_le : (M_cut : ℝ) ≤ L ^ B₁ := Nat.floor_le (by positivity)
  have h2S_le_Mcut : 2 * S_sub ≤ M_cut + 1 := by
    have h1 : (2 * S_sub : ℝ) ≤ 4 * L ^ B_chop := by linarith
    have h2 : 4 * L ^ B_chop ≤ L ^ B₁ / 2 := by
      have h3 : L ^ (B_chop + 2) ≤ L ^ B₁ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B₁]; linarith)
      rw [Real.rpow_add hL_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
      have h4 : 8 ≤ L ^ 2 := by nlinarith
      nlinarith
    have h4 : 2 * S_sub ≤ M_cut := by exact_mod_cast (h1.trans (h2.trans hMcut_ge))
    omega
  have hN20_le_U : (N : ℝ) ^ (1 / 20 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hMcut_le_U : (M_cut : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    hMcut_le.trans ((hLpow_le_N20 B₁ hB₁_pos.le (by nlinarith)).trans hN20_le_U)
  have hE_20B : 20 * B + 20 ≤ E_big := by
    have h1 : 0 ≤ 20 * (d : ℝ) * B₁ := by positivity
    linarith
  have hE_hyp : max (20 * B + 20) (20 * (K_bi + E_bi_base / δ + B_chop + 10)) ≤ E_big :=
    max_le hE_20B (by linarith)
  have hLB_le : L ^ (B + 1) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
    hLpow_le_N20 (B + 1) (by linarith) (by linarith)
  have hCsm_pos : 0 < C_sm := by dsimp [C_sm]; positivity
  have hasm := prime_vaughan_assemble hN_ge1024 hB₁_ge4 hCsm_pos hlogN_ge4 hLB_le
    hMcut_ge hMcut_le_U (fun n ↦ CircleMethod.stdExp (P.eval (n : ℝ)))
    (fun _ ↦ CircleMethod.norm_stdExp _)
    (fun m hm Y hY ↦ prime_small_m_weyl_inner hd hN hB hB₁_pos hM₁_pos hC_1d hK_1d hlogN_ge4
      (le_max_right _ _) le_rfl (by linarith) hdom_all hweyl_1d hP hq hcop hq_lo hq_hi hap_strong
      (mem_Icc.mp hm).1 ((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hMcut_le)
      (mem_Icc.mp hY).1 (mem_Icc.mp hY).2)
    (fun A_lo B_hi R_lo a_w b_w hAlo hBhi ha_w hb_w ↦
      prime_hyp_range_bound hd hN_ge1024 hB rfl rfl le_rfl (le_max_left _ _) hC_bi hK_bi
        hlogN_ge4 hE_hyp hdom_all hS_pos hS_ge hS_le hMcut_ge h2S_le_Mcut hAlo hBhi hbi hP hq
        hcop hq_lo hq_hi hap_sq ha_w hb_w)
  calc ‖∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp (P.eval (n : ℝ))‖
      ≤ C_big * (N : ℝ) * L ^ (-B) := hasm
    _ ≤ C * (N : ℝ) * L ^ (-B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hNp.le)
          (by positivity)

end PrimePolyRatBound

end PaperLib.Dynamics.NilfactorGowers
