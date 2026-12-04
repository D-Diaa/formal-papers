module

public import PaperLib.NumberTheory.FlatExponentialSum.FlatChirpBound
public import PaperLib.NumberTheory.FlatExponentialSum.FlatRIP
public import PaperLib.NumberTheory.FlatExponentialSum.GridPowerIneq
public import PaperLib.NumberTheory.Additive.ModularDigitCube
public import Mathlib.NumberTheory.Bertrand

import PaperLib.Combinatorics.Additive.SchoenBSG

/-!
# Explicit Sub-Coherence Quadratic-Chirp Restricted Isometry Matrices

This module completes the explicit construction of deterministic Restricted Isometry Property (RIP)
matrices breaking the $\sqrt{n}$ coherence barrier via quadratic-chirp dictionaries over prime
fields:

1. **Quadratic-Scale Base-$2M$ Digit Cubes ($\beta = \frac{1}{16 m^2}$)**: `paperDigitBeta`,
   `paperDigitM`, `paperDigitR`, and `paperDigitSet`, proving exact cardinality, difference-set
   expansion $|B - B| \ge p^{\beta / 5} |B|$ (`card_sub_paperDigitSet_ge`), and
   subcubic additive energy $E(S, S) \le p^{-\beta / 50} |S|^3$ above $p^{1/3}$
   (`hasSubcubicEnergy_paperDigitSet` and `exists_prime_threshold_paperDigitSet`).
2. **Explicit Bertrand-Padded Chirp Matrices**: `largestPrimeLe`, `bourgainM`, `bourgainEps`,
   `bourgainColParam`, and `bourgainRIPMatrix`, giving a closed-form $n \times N$ complex matrix
   selecting the first $N$ columns of the prime-$p$ quadratic-chirp dictionary and padding $n - p$
   zero rows.
3. **Main RIP Theorem and Sub-$k^2$ Row-Count Bound**: `exists_n0_bourgainRIPMatrix` and
   `exists_bourgain_rip_matrix` (both complex RIP and realified `Matrix.IsRestrictedIsometry`),
   together with `exists_subquadratic_rows_rip_matrix` constructing explicit $n \times N$ RIP
   matrices of order $k \in [N^{1/2 - \varepsilon_0'}, N^{1/2 + \varepsilon_0'}]$ with
   $n \le k^{2 - \varepsilon_0'}$ and distortion $\delta < \sqrt{2} - 1$.

## Main declarations

- `FlatExponentialSum.paperDigitBeta`, `FlatExponentialSum.paperDigitM`,
  `FlatExponentialSum.paperDigitR`, `FlatExponentialSum.paperDigitSet`,
  `FlatExponentialSum.card_paperDigitSet`, `FlatExponentialSum.card_paperDigitSet_bounds`,
  `FlatExponentialSum.card_sub_paperDigitSet_ge`,
  `FlatExponentialSum.hasSubcubicEnergy_paperDigitSet`,
  `FlatExponentialSum.exists_prime_threshold_paperDigitSet`: quadratic-scale digit-cube estimates.
- `FlatExponentialSum.largestPrimeLe`, `FlatExponentialSum.bourgainM`,
  `FlatExponentialSum.bourgainEps`, `FlatExponentialSum.bourgainColParam`,
  `FlatExponentialSum.bourgainRIPMatrix`: explicit chirp RIP matrix construction.
- `FlatExponentialSum.bourgainEps_pos`,
  `FlatExponentialSum.exists_n0_bourgainRIPMatrix`,
  `FlatExponentialSum.exists_bourgain_rip_matrix`,
  `FlatExponentialSum.exists_subquadratic_rows_rip_matrix`,
  `FlatExponentialSum.chirpConstruction_witness`: main RIP theorems and witness.
-/

@[expose] public section

open scoped Pointwise

namespace FlatExponentialSum

section PaperDigitCube

/-- Digit-cube density parameter `β = 1 / (16 * m^2) = α / 2`. -/
noncomputable def paperDigitBeta (m : ℕ) : ℝ :=
  1 / (16 * (m : ℝ) ^ 2)

/-- Definitional expansion of `paperDigitBeta`. -/
lemma paperDigitBeta_def (m : ℕ) : paperDigitBeta m = 1 / (16 * (m : ℝ) ^ 2) :=
  rfl

/-- Digit-cube base parameter `M = 2^(16 * m^2 - 1)`. -/
def paperDigitM (m : ℕ) : ℕ :=
  2 ^ (16 * m ^ 2 - 1)

/-- Definitional expansion of `paperDigitM`. -/
lemma paperDigitM_def (m : ℕ) : paperDigitM m = 2 ^ (16 * m ^ 2 - 1) :=
  rfl

/-- Digit-cube dimension `r = ⌊β * log p / log 2⌋₊`. -/
noncomputable def paperDigitR (p m : ℕ) : ℕ :=
  ⌊paperDigitBeta m * Real.log (p : ℝ) / Real.log 2⌋₊

/-- Definitional expansion of `paperDigitR`. -/
lemma paperDigitR_def (p m : ℕ) :
    paperDigitR p m = ⌊paperDigitBeta m * Real.log (p : ℝ) / Real.log 2⌋₊ :=
  rfl

/-- At `p = 1`, the digit-cube dimension `paperDigitR 1 m` vanishes. -/
@[simp] theorem paperDigitR_one (m : ℕ) : paperDigitR 1 m = 0 := by
  simp [paperDigitR]

/-- Explicit base-`2 * M` digit cube `ℬ ⊆ ZMod p` with `β = 1 / (16 * m^2)`. -/
noncomputable def paperDigitSet (p m : ℕ) : Finset (ZMod p) :=
  PaperLib.digitCube p (paperDigitM m) (paperDigitR p m)

/-- Definitional expansion of `paperDigitSet`. -/
lemma paperDigitSet_def (p m : ℕ) :
    paperDigitSet p m = PaperLib.digitCube p (paperDigitM m) (paperDigitR p m) :=
  rfl

private lemma two_mul_paperDigitM_pow_le {p m : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (2 * paperDigitM m) ^ paperDigitR p m ≤ p := by
  have hm16 : 16 ≤ 16 * m ^ 2 := by nlinarith
  have hk_eq : 2 * paperDigitM m = 2 ^ (16 * m ^ 2) := by
    rw [paperDigitM, ← pow_succ']
    congr 1; omega
  rw [hk_eq, ← pow_mul]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < paperDigitBeta m := by rw [paperDigitBeta]; positivity
  have hr_le : (paperDigitR p m : ℝ) ≤ paperDigitBeta m * Real.log (p : ℝ) / Real.log 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hβ_pos.le hlogp_nn) hlog2_pos.le)
  have hprod_le : (((16 * m ^ 2) * paperDigitR p m : ℕ) : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have h1 := (le_div_iff₀ hlog2_pos).mp hr_le
    rw [paperDigitBeta] at h1
    have hpos_k : (0 : ℝ) < 16 * (m : ℝ) ^ 2 := by positivity
    calc 16 * (m : ℝ) ^ 2 * (paperDigitR p m : ℝ) * Real.log 2
        = (16 * (m : ℝ) ^ 2) * ((paperDigitR p m : ℝ) * Real.log 2) := by ring
      _ ≤ (16 * (m : ℝ) ^ 2) * (1 / (16 * (m : ℝ) ^ 2) * Real.log (p : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hpos_k.le
      _ = Real.log (p : ℝ) := by field_simp [hpos_k.ne']
  have hexp := Real.exp_le_exp.mpr hprod_le
  rw [Real.exp_log hp_pos, mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast] at hexp
  exact_mod_cast hexp

/-- Exact cardinality `#(paperDigitSet p m) = (paperDigitM m) ^ (paperDigitR p m)` for `1 ≤ m`
and `1 ≤ p`. -/
theorem card_paperDigitSet {p m : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (paperDigitSet p m).card = paperDigitM m ^ paperDigitR p m := by
  have hm16 : 16 ≤ 16 * m ^ 2 := by nlinarith
  rw [paperDigitSet_def]
  have hM2 : 2 ≤ paperDigitM m := by
    rw [paperDigitM]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (16 * m ^ 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact PaperLib.card_digitCube hM2 (two_mul_paperDigitM_pow_le hm hp)

/-- Two-sided cardinality bounds `p^(1 - β) / (2 * M) ≤ #(paperDigitSet p m) ≤ p^(1 - β)`
for `1 ≤ m` and `2 ≤ p`. -/
theorem card_paperDigitSet_bounds {p m : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p) :
    (p : ℝ) ^ (1 - paperDigitBeta m) / (2 * (paperDigitM m : ℝ)) ≤
        ((paperDigitSet p m).card : ℝ) ∧
      ((paperDigitSet p m).card : ℝ) ≤ (p : ℝ) ^ (1 - paperDigitBeta m) := by
  rw [card_paperDigitSet hm (by omega)]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set k : ℝ := 16 * (m : ℝ) ^ 2
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk1_nat : ((16 * m ^ 2 - 1 : ℕ) : ℝ) = k - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hk1_pos : 0 < k - 1 := by dsimp [k]; nlinarith
  have hβ_eq : paperDigitBeta m = 1 / k := paperDigitBeta_def m
  set x : ℝ := paperDigitBeta m * Real.log (p : ℝ) / Real.log 2
  have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg (by rw [hβ_eq]; positivity) hlogp_nn) hlog2_pos.le
  have hr_le : (paperDigitR p m : ℝ) ≤ x := Nat.floor_le hx_nn
  have hr_gt : x - 1 < (paperDigitR p m : ℝ) := Nat.sub_one_lt_floor x
  have hMr_exp : ((paperDigitM m ^ paperDigitR p m : ℕ) : ℝ) =
      Real.exp ((paperDigitR p m : ℝ) * (k - 1) * Real.log 2) := by
    rw [paperDigitM, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.rpow_def_of_pos two_pos, Nat.cast_mul, hk1_nat]
    ring_nf
  have hx_exp : x * (k - 1) * Real.log 2 = (1 - paperDigitBeta m) * Real.log (p : ℝ) := by
    dsimp [x]; rw [hβ_eq]; field_simp [hk_pos.ne', hlog2_pos.ne']
  have hp_rpow : (p : ℝ) ^ (1 - paperDigitBeta m) =
      Real.exp ((1 - paperDigitBeta m) * Real.log (p : ℝ)) := by
    rw [Real.rpow_def_of_pos hp_pos, mul_comm]
  have hub : ((paperDigitM m ^ paperDigitR p m : ℕ) : ℝ) ≤ (p : ℝ) ^ (1 - paperDigitBeta m) := by
    rw [hMr_exp, hp_rpow, Real.exp_le_exp, ← hx_exp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le hk1_pos.le) hlog2_pos.le
  have hM_exp : (paperDigitM m : ℝ) = Real.exp ((k - 1) * Real.log 2) := by
    rw [paperDigitM, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Real.rpow_def_of_pos two_pos, hk1_nat, mul_comm]
  have hM_pos : (0 : ℝ) < (paperDigitM m : ℝ) := by rw [hM_exp]; exact Real.exp_pos _
  have hlb_M : (p : ℝ) ^ (1 - paperDigitBeta m) / (paperDigitM m : ℝ) ≤
      ((paperDigitM m ^ paperDigitR p m : ℕ) : ℝ) := by
    rw [hp_rpow, hM_exp, ← Real.exp_sub, hMr_exp, Real.exp_le_exp, ← hx_exp]
    have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hr_gt hk1_pos) hlog2_pos
    linarith
  exact ⟨(div_le_div_of_nonneg_left (by positivity) hM_pos (by linarith)).trans hlb_M, hub⟩

/-- **Difference-Set Expansion in Base-$2M$ Digit Cubes**: for `1 ≤ m` and any
`B ⊆ paperDigitSet p m` with `p^(1 / 4) < #B`, `#(B - B) ≥ p^(β / 5) * #B`. -/
theorem card_sub_paperDigitSet_ge {m p : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {B : Finset (ZMod p)} (hB_sub : B ⊆ paperDigitSet p m)
    (hB_card : (p : ℝ) ^ (1 / 4 : ℝ) < (B.card : ℝ)) :
    (p : ℝ) ^ (paperDigitBeta m / 5) * (B.card : ℝ) ≤ ((B - B).card : ℝ) := by
  have hm16 : 16 ≤ 16 * m ^ 2 := by nlinarith
  have hp_prime : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hM15 : 2 ^ 15 ≤ paperDigitM m := by
    rw [paperDigitM]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hM2 : 2 ≤ paperDigitM m := by omega
  have hsub_ge := PaperLib.card_sub_digitCube_ge hM2
    (two_mul_paperDigitM_pow_le hm hp_prime.pos) (paperDigitSet_def p m ▸ hB_sub)
  set tau : ℝ := gridSumsetExp (paperDigitM m)
  have htau_gt : 1 / 2 < tau := (gridSumsetExp_mem_Ioo hM2).1
  have h2tau1_pos : 0 < 2 * tau - 1 := by linarith
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_trans (Real.rpow_pos_of_pos (by positivity) _) hB_card
  have hB_split : (B.card : ℝ) ^ (2 * tau) = (B.card : ℝ) ^ (2 * tau - 1) * (B.card : ℝ) := by
    conv_lhs => rw [show 2 * tau = (2 * tau - 1) + 1 by ring]
    rw [Real.rpow_add hB_pos, Real.rpow_one]
  have hB_pow_ge : (p : ℝ) ^ ((2 * tau - 1) / 4) ≤ (B.card : ℝ) ^ (2 * tau - 1) := by
    have := Real.rpow_le_rpow (by positivity) hB_card.le h2tau1_pos.le
    rwa [← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * (2 * tau - 1) = (2 * tau - 1) / 4 by ring] at this
  have hexp_ge : paperDigitBeta m / 5 ≤ (2 * tau - 1) / 4 := by
    have htau_lb := two_mul_gridSumsetExp_sub_one_ge hM15
    have h2M_eq : (2 : ℝ) * (paperDigitM m : ℝ) = (2 : ℝ) ^ (16 * m ^ 2) := by
      have : 2 * paperDigitM m = 2 ^ (16 * m ^ 2) := by
        rw [paperDigitM, ← pow_succ']; congr 1; omega
      exact_mod_cast this
    have hlog_ratio : Real.log (2 * (paperDigitM m : ℝ)) / Real.log 2 = 16 * (m : ℝ) ^ 2 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [h2M_eq, Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
      push_cast; ring
    rw [hlog_ratio] at htau_lb
    have hk_pos : (0 : ℝ) < 16 * (m : ℝ) ^ 2 := by positivity
    have h1 : 4 / (5 : ℝ) / (16 * (m : ℝ) ^ 2) ≤ 2 * tau - 1 := (div_le_iff₀ hk_pos).mpr htau_lb
    have h2 : paperDigitBeta m / 5 = 4 / (5 : ℝ) / (16 * (m : ℝ) ^ 2) / 4 := by
      rw [paperDigitBeta]; ring
    linarith
  have hp_pow_le : (p : ℝ) ^ (paperDigitBeta m / 5) ≤ (p : ℝ) ^ ((2 * tau - 1) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_ge
  calc (p : ℝ) ^ (paperDigitBeta m / 5) * (B.card : ℝ)
      ≤ (B.card : ℝ) ^ (2 * tau - 1) * (B.card : ℝ) :=
        mul_le_mul_of_nonneg_right (hp_pow_le.trans hB_pow_ge) hB_pos.le
    _ = (B.card : ℝ) ^ (2 * tau) := hB_split.symm
    _ ≤ ((B - B).card : ℝ) := hsub_ge

/-- **Subcubic Additive Energy on Base-$2M$ Digit Cubes**:
if `1 ≤ m` and `10^7 ≤ p^(β / 50)`, then `paperDigitSet p m` satisfies
`HasSubcubicEnergyAboveCubeRoot (paperDigitSet p m) (paperDigitBeta m / 50)`. -/
theorem hasSubcubicEnergy_paperDigitSet {m p : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hp : (10 ^ 7 : ℝ) ≤ (p : ℝ) ^ (paperDigitBeta m / 50)) :
    HasSubcubicEnergyAboveCubeRoot (paperDigitSet p m) (paperDigitBeta m / 50) := by
  rw [hasSubcubicEnergyAboveCubeRoot_def]
  intro S hS_sub hS_card
  by_contra! hgt
  have hp_prime : p.Prime := Fact.out
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hβ_le : paperDigitBeta m ≤ 1 / 16 := by
    rw [paperDigitBeta]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  set K : ℝ := (p : ℝ) ^ (paperDigitBeta m / 50)
  have hK_ge1 : 1 ≤ K := le_trans (by norm_num) hp
  have hK_pos : 0 < K := by positivity
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hp_pos _) hS_card
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  have hE_ge : (S.card : ℝ) ^ 3 / K ≤ (Finset.addEnergy S S : ℝ) := by
    have hrew : (S.card : ℝ) ^ 3 / K = (p : ℝ) ^ (-(paperDigitBeta m / 50)) * (S.card : ℝ) ^ 3 := by
      dsimp [K]; rw [Real.rpow_neg hp_pos.le, div_eq_inv_mul]
    exact hrew ▸ hgt.le
  obtain ⟨B, hBS, hB_lb, hB_sub_ub⟩ :=
    Finset.schoen_balog_szemeredi_gowers_sub hK_ge1 hS_ne hE_ge
  have hB_gt : (p : ℝ) ^ (1 / 4 : ℝ) < (B.card : ℝ) := by
    have h4K_lt : 4 * K < (p : ℝ) ^ (1 / 12 : ℝ) := by
      have hK2 : K * K = (p : ℝ) ^ (2 * (paperDigitBeta m / 50)) := by
        dsimp [K]; rw [← Real.rpow_add hp_pos, two_mul]
      calc 4 * K < (10 ^ 7 : ℝ) * K := by nlinarith
        _ ≤ K * K := mul_le_mul_of_nonneg_right hp hK_pos.le
        _ = (p : ℝ) ^ (2 * (paperDigitBeta m / 50)) := hK2
        _ ≤ (p : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hmul : 4 * K * (p : ℝ) ^ (1 / 4 : ℝ) < (S.card : ℝ) := by
      calc 4 * K * (p : ℝ) ^ (1 / 4 : ℝ)
          < (p : ℝ) ^ (1 / 12 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) :=
            mul_lt_mul_of_pos_right h4K_lt (Real.rpow_pos_of_pos hp_pos _)
        _ = (p : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
        _ ≤ (S.card : ℝ) := hS_card
    exact lt_of_lt_of_le ((lt_div_iff₀ (by positivity : 0 < 4 * K)).mpr (by linarith)) hB_lb
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_trans (Real.rpow_pos_of_pos hp_pos _) hB_gt
  have hB_sub_lb := card_sub_paperDigitSet_ge hm (hBS.trans hS_sub) hB_gt
  have hcontra1 : (p : ℝ) ^ (paperDigitBeta m / 5) ≤ 4096 * K ^ 4 :=
    le_of_mul_le_mul_right (hB_sub_lb.trans hB_sub_ub) hB_pos
  have hcontra2 : 4096 * K ^ 4 < (p : ℝ) ^ (paperDigitBeta m / 5) := by
    have hK5 : K ^ 5 = (p : ℝ) ^ (paperDigitBeta m / 10) := by
      dsimp [K]; rw [← Real.rpow_natCast K 5, ← Real.rpow_mul hp_pos.le]; congr 1; ring
    have hK4_pos : 0 < K ^ 4 := by positivity
    calc 4096 * K ^ 4 < (10 ^ 7 : ℝ) * K ^ 4 := by nlinarith
      _ ≤ K * K ^ 4 := mul_le_mul_of_nonneg_right hp hK4_pos.le
      _ = K ^ 5 := by ring
      _ = (p : ℝ) ^ (paperDigitBeta m / 10) := hK5
      _ ≤ (p : ℝ) ^ (paperDigitBeta m / 5) := by
          have : 0 ≤ paperDigitBeta m := by rw [paperDigitBeta]; positivity
          exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  linarith

/-- Uniform prime threshold `p₀(m)` for subcubic additive energy on `paperDigitSet p m`. -/
theorem exists_prime_threshold_paperDigitSet (m : ℕ) (hm : 1 ≤ m) :
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      HasSubcubicEnergyAboveCubeRoot (paperDigitSet p m) (paperDigitBeta m / 50) := by
  let D : ℕ := 50 * (16 * m ^ 2)
  refine ⟨10 ^ (7 * D), fun p _ hp ↦ hasSubcubicEnergy_paperDigitSet hm ?_⟩
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hp_real : ((10 ^ 7 : ℝ) ^ D) ≤ (p : ℝ) := by rw [← pow_mul]; exact_mod_cast hp
  have hβ50_eq : paperDigitBeta m / 50 = 1 / (D : ℝ) := by
    dsimp [D]; rw [paperDigitBeta]; push_cast; ring
  rw [hβ50_eq]
  have hrpow := Real.rpow_le_rpow (by positivity) hp_real (by positivity : 0 ≤ 1 / (D : ℝ))
  rwa [← Real.rpow_natCast (10 ^ 7 : ℝ) D, ← Real.rpow_mul (by norm_num),
    mul_one_div_cancel hD_ne, Real.rpow_one] at hrpow

end PaperDigitCube

section ExplicitChirpRIPMatrix

/-- Largest prime `p ≤ n` (defaulting to `2` when `n < 2`). -/
def largestPrimeLe (n : ℕ) : ℕ :=
  if h : ((Finset.Icc 2 n).filter Nat.Prime).Nonempty then
    ((Finset.Icc 2 n).filter Nat.Prime).max' h
  else 2

/-- Definitional expansion of `largestPrimeLe`. -/
lemma largestPrimeLe_def (n : ℕ) :
    largestPrimeLe n =
      if h : ((Finset.Icc 2 n).filter Nat.Prime).Nonempty then
        ((Finset.Icc 2 n).filter Nat.Prime).max' h
      else 2 :=
  rfl

/-- `largestPrimeLe n` is always at least `2`, hence nonzero. -/
instance instNeZeroLargestPrimeLe (n : ℕ) : NeZero (largestPrimeLe n) := by
  refine ⟨?_⟩
  rw [largestPrimeLe_def]
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    have h2 : 2 ≤ ((Finset.Icc 2 n).filter Nat.Prime).max' h :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
    omega
  · omega

/-- At `n = 2`, `largestPrimeLe 2 = 2`. -/
@[simp] theorem largestPrimeLe_two : largestPrimeLe 2 = 2 := by
  decide

/-- For `n ≥ 4`, `p = largestPrimeLe n` is an odd prime satisfying `n / 2 < p ≤ n`. -/
theorem largestPrimeLe_spec {n : ℕ} (hn : 4 ≤ n) :
    Nat.Prime (largestPrimeLe n) ∧ n / 2 < largestPrimeLe n ∧
      largestPrimeLe n ≤ n ∧ largestPrimeLe n ≠ 2 := by
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hq_mem : q ∈ (Finset.Icc 2 n).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.two_le, by omega⟩, hq_prime⟩
  have hne : ((Finset.Icc 2 n).filter Nat.Prime).Nonempty := ⟨q, hq_mem⟩
  have heq : largestPrimeLe n = ((Finset.Icc 2 n).filter Nat.Prime).max' hne := by
    simp only [largestPrimeLe_def, hne, ↓reduceDIte]
  have hmax_mem := Finset.max'_mem ((Finset.Icc 2 n).filter Nat.Prime) hne
  rw [← heq] at hmax_mem
  have hq_le_max : q ≤ largestPrimeLe n := by
    rw [heq]; exact Finset.le_max' _ q hq_mem
  refine ⟨(Finset.mem_filter.mp hmax_mem).2, lt_of_lt_of_le hq_gt hq_le_max,
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax_mem).1).2, ?_⟩
  omega

/-- Explicit even moment parameter `m₀ = 600000` (`> 86000 / c₀` for `c₀ = 1 / 6`). -/
def bourgainM : ℕ := 600000

/-- Definitional expansion of `bourgainM`. -/
lemma bourgainM_def : bourgainM = 600000 := rfl

/-- Explicit positive RIP exponent `ε₀ = ε₁ / 5` achieved by the quadratic-chirp construction. -/
noncomputable def bourgainEps : ℝ :=
  flatChirpExp (chirpPolyAlpha bourgainM) (paperDigitBeta bourgainM / 50) bourgainM / 5

/-- Definitional expansion of `bourgainEps`. -/
lemma bourgainEps_def :
    bourgainEps =
      flatChirpExp (chirpPolyAlpha bourgainM) (paperDigitBeta bourgainM / 50) bourgainM / 5 :=
  rfl

/-- Strict positivity and upper bound `0 < bourgainEps ∧ bourgainEps < 1 / 1000`. -/
theorem bourgainEps_pos : 0 < bourgainEps ∧ bourgainEps < 1 / 1000 := by
  rw [bourgainEps_def, flatChirpExp_def, bourgainExp_def, chirpPolyAlpha_def,
    paperDigitBeta_def, bourgainM_def]
  norm_num

/-- Explicit column-parameter enumeration `(a_j, b_j) ∈ ZMod p × ZMod p` for column index `j : ℕ`,
decoding `j % L + 1` into `chirpPolySet p m` and the base-`M` digits of `j / L` into
`paperDigitSet p m`. -/
noncomputable def bourgainColParam (p m j : ℕ) : ZMod p × ZMod p :=
  let L := chirpPolyLen p m
  let M := paperDigitM m
  let r := paperDigitR p m
  let q := j / L
  (chirpPolyMap p m (j % L + 1),
    ∑ s : Fin r, (((q / M ^ (s : ℕ)) % M : ℕ) : ZMod p) * (2 * M : ZMod p) ^ (s : ℕ))

/-- Definitional expansion of `bourgainColParam`. -/
lemma bourgainColParam_def (p m j : ℕ) :
    bourgainColParam p m j =
      (chirpPolyMap p m (j % chirpPolyLen p m + 1),
        ∑ s : Fin (paperDigitR p m),
          ((((j / chirpPolyLen p m) / paperDigitM m ^ (s : ℕ)) % paperDigitM m : ℕ) : ZMod p) *
            (2 * paperDigitM m : ZMod p) ^ (s : ℕ)) :=
  rfl

/-- Explicit deterministic $n \times N$ complex RIP matrix taking the largest prime `p ≤ n`,
evaluating the first `N` columns of the prime-`p` quadratic-chirp dictionary along
`bourgainColParam p bourgainM`, and padding `n - p` zero rows. -/
noncomputable def bourgainRIPMatrix (n N : ℕ) : Matrix (Fin n) (Fin N) ℂ :=
  Matrix.of fun (i : Fin n) (j : Fin N) ↦
    if (i : ℕ) < largestPrimeLe n then
      chirpCol (largestPrimeLe n)
        (bourgainColParam (largestPrimeLe n) bourgainM (j : ℕ))
        ((i : ℕ) : ZMod (largestPrimeLe n))
    else 0

/-- Definitional expansion of `bourgainRIPMatrix`. -/
lemma bourgainRIPMatrix_def (n N : ℕ) :
    bourgainRIPMatrix n N =
      Matrix.of fun (i : Fin n) (j : Fin N) ↦
        if (i : ℕ) < largestPrimeLe n then
          chirpCol (largestPrimeLe n)
            (bourgainColParam (largestPrimeLe n) bourgainM (j : ℕ))
            ((i : ℕ) : ZMod (largestPrimeLe n))
        else 0 :=
  rfl

private lemma nat_base_digits_sum_eq {M : ℕ} (hM : 1 ≤ M) :
    ∀ (r q : ℕ), (∑ s : Fin r, ((q / M ^ (s : ℕ)) % M) * M ^ (s : ℕ)) = q % M ^ r
  | 0, q => by simp [Nat.mod_one]
  | r + 1, q => by
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin r,
        ((q / M ^ ((Fin.castSucc i : Fin (r + 1)) : ℕ)) % M) *
          M ^ ((Fin.castSucc i : Fin (r + 1)) : ℕ)) = q % M ^ r := by
      simpa using nat_base_digits_sum_eq hM r q
    rw [hprev]
    simp only [Fin.val_last]
    have hdiv_mod : ((q / M ^ r) % M) * M ^ r + q % M ^ r = q % (M ^ r * M) := by
      have h1 := Nat.mod_mul_right_div_self q (M ^ r) M
      have h2 := Nat.div_add_mod (q % (M ^ r * M)) (M ^ r)
      have hmod_mod : (q % (M ^ r * M)) % M ^ r = q % M ^ r :=
        Nat.mod_mul_right_mod q (M ^ r) M
      rw [h1, hmod_mod, mul_comm (M ^ r)] at h2
      exact h2
    rw [pow_succ, ← hdiv_mod]
    ring

private lemma bourgainColParam_mem_and_injOn {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hp : (2 * m) ^ (8 * m ^ 2) ≤ p) :
    (∀ j < chirpPolyLen p m * paperDigitM m ^ paperDigitR p m,
      bourgainColParam p m j ∈ chirpPolySet p m ×ˢ paperDigitSet p m) ∧
      Set.InjOn (bourgainColParam p m)
        {j : ℕ | j < chirpPolyLen p m * paperDigitM m ^ paperDigitR p m} := by
  have hm16 : 16 ≤ 16 * m ^ 2 := by nlinarith
  have hp_prime : p.Prime := Fact.out
  obtain ⟨hL_ge, _⟩ := chirpPolyLen_bounds hm hp
  set L := chirpPolyLen p m
  set M := paperDigitM m
  set r := paperDigitR p m
  have hL_pos : 0 < L := by omega
  have hM2 : 2 ≤ M := by
    dsimp [M]; rw [paperDigitM]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (16 * m ^ 2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp_M : (2 * M) ^ r ≤ p := two_mul_paperDigitM_pow_le hm hp_prime.pos
  let digitVec : ℕ → (Fin r → ℤ) := fun q s ↦ (((q / M ^ (s : ℕ)) % M : ℕ) : ℤ)
  have hdigitVec_mem : ∀ q : ℕ, digitVec q ∈ gridBox M r := fun q ↦ by
    rw [gridBox_def, Fintype.mem_piFinset]
    intro s; rw [Finset.mem_Ico]; dsimp [digitVec]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt _ (by omega)⟩
  have hsecond_eq : ∀ j : ℕ,
      (bourgainColParam p m j).2 =
        ∑ s : Fin r, (digitVec (j / L) s : ZMod p) * (2 * M : ZMod p) ^ (s : ℕ) := fun j ↦ by
    rw [bourgainColParam_def]
    dsimp only [digitVec, L, M, r]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Int.cast_natCast]
  refine ⟨fun j _ ↦ Finset.mem_product.mpr ⟨?_, ?_⟩, fun j₁ hj₁ j₂ hj₂ heq ↦ ?_⟩
  · rw [bourgainColParam_def, chirpPolySet_def]
    refine Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, ?_⟩)
    have hlt : j % L < L := Nat.mod_lt j hL_pos
    change j % L + 1 ≤ L; omega
  · rw [hsecond_eq, paperDigitSet_def]
    exact PaperLib.mem_digitCube.mpr ⟨_, hdigitVec_mem (j / L), rfl⟩
  · have heq1 : chirpPolyMap p m (j₁ % L + 1) = chirpPolyMap p m (j₂ % L + 1) :=
      congr_arg Prod.fst heq
    have hinj_poly : Set.InjOn (chirpPolyMap p m) (Finset.Icc 1 L : Set ℕ) := by
      have hcard_eq : ((Finset.Icc 1 L).image (chirpPolyMap p m)).card = (Finset.Icc 1 L).card := by
        rw [← chirpPolySet_def, (card_chirpPolySet hm hp).1, Nat.card_Icc]
        change L = L + 1 - 1; omega
      exact Finset.injOn_of_card_image_eq hcard_eq
    have hmod_eq : j₁ % L = j₂ % L := by
      have h1 : j₁ % L + 1 ∈ (Finset.Icc 1 L : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt j₁ hL_pos; omega⟩)
      have h2 : j₂ % L + 1 ∈ (Finset.Icc 1 L : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt j₂ hL_pos; omega⟩)
      have := hinj_poly h1 h2 heq1
      omega
    have heq2 := congr_arg Prod.snd heq
    rw [hsecond_eq, hsecond_eq] at heq2
    have hF := (PaperLib.isAddFreimanIso_digitCube hM2 hp_M).bijOn.injOn
    have hvec_eq : digitVec (j₁ / L) = digitVec (j₂ / L) :=
      hF (Finset.mem_coe.mpr (hdigitVec_mem _)) (Finset.mem_coe.mpr (hdigitVec_mem _)) heq2
    have hdiv_eq : j₁ / L = j₂ / L := by
      have hq₁_lt : j₁ / L < M ^ r := Nat.div_lt_of_lt_mul (by simpa [L, M, r, mul_comm] using hj₁)
      have hq₂_lt : j₂ / L < M ^ r := Nat.div_lt_of_lt_mul (by simpa [L, M, r, mul_comm] using hj₂)
      have hdig : ∀ s : Fin r, ((j₁ / L) / M ^ (s : ℕ)) % M = ((j₂ / L) / M ^ (s : ℕ)) % M := by
        intro s
        have := congr_fun hvec_eq s
        dsimp [digitVec] at this
        exact_mod_cast this
      have hsum1 := nat_base_digits_sum_eq (by omega : 1 ≤ M) r (j₁ / L)
      have hsum2 := nat_base_digits_sum_eq (by omega : 1 ≤ M) r (j₂ / L)
      rw [Nat.mod_eq_of_lt hq₁_lt] at hsum1
      rw [Nat.mod_eq_of_lt hq₂_lt] at hsum2
      rw [← hsum1, ← hsum2]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hdig s]
    rw [← Nat.div_add_mod j₁ L, ← Nat.div_add_mod j₂ L, hdiv_eq, hmod_eq]

private lemma sum_fin_pad_eq_zmod {p n : ℕ} [NeZero p] (hpn : p ≤ n) (f : ZMod p → ℝ) :
    (∑ i : Fin n, if (i : ℕ) < p then f ((i : ℕ) : ZMod p) else 0) = ∑ x : ZMod p, f x := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ ((i : ℕ) : ZMod p))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun x _ ↦ ?_)
    (fun _ _ ↦ rfl)
  · have h1 : (i₁ : ℕ) < p := (Finset.mem_filter.mp hi₁).2
    have h2 : (i₂ : ℕ) < p := (Finset.mem_filter.mp hi₂).2
    have hval := congr_arg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact Fin.ext hval
  · refine ⟨⟨x.val, lt_of_lt_of_le (ZMod.val_lt x) hpn⟩, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ZMod.val_lt x⟩

private lemma sum_fin_pad_complex_eq_zmod {p n : ℕ} [NeZero p] (hpn : p ≤ n) (f : ZMod p → ℂ) :
    (∑ i : Fin n, if (i : ℕ) < p then f ((i : ℕ) : ZMod p) else 0) = ∑ x : ZMod p, f x := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ ((i : ℕ) : ZMod p))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun x _ ↦ ?_)
    (fun _ _ ↦ rfl)
  · have h1 : (i₁ : ℕ) < p := (Finset.mem_filter.mp hi₁).2
    have h2 : (i₂ : ℕ) < p := (Finset.mem_filter.mp hi₂).2
    have hval := congr_arg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact Fin.ext hval
  · refine ⟨⟨x.val, lt_of_lt_of_le (ZMod.val_lt x) hpn⟩, ?_, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ZMod.val_lt x⟩

private noncomputable def padChirpMatrix (n m N : ℕ) : Matrix (Fin n) (Fin N) ℂ :=
  Matrix.of fun (i : Fin n) (j : Fin N) ↦
    if (i : ℕ) < largestPrimeLe n then
      chirpCol (largestPrimeLe n)
        (bourgainColParam (largestPrimeLe n) m (j : ℕ))
        ((i : ℕ) : ZMod (largestPrimeLe n))
    else 0

private lemma padChirpMatrix_inner_and_norm {n m N : ℕ} (hn : 4 ≤ n) :
    (padChirpMatrix n m N).IsUnitNormCols ∧
      (∀ j₁ j₂ : Fin N,
        Matrix.cvecInner (fun i ↦ padChirpMatrix n m N i j₁)
          (fun i ↦ padChirpMatrix n m N i j₂) =
          Matrix.cvecInner
            (chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₁ : ℕ)))
            (chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₂ : ℕ)))) ∧
      (∀ J₁ J₂ : Finset (Fin N),
        Matrix.cvecInner (∑ j ∈ J₁, fun i ↦ padChirpMatrix n m N i j)
          (∑ j ∈ J₂, fun i ↦ padChirpMatrix n m N i j) =
          ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂,
            Matrix.cvecInner
              (chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₁ : ℕ)))
              (chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₂ : ℕ)))) := by
  obtain ⟨_, _, hpn, _⟩ := largestPrimeLe_spec hn
  have hinner : ∀ j₁ j₂ : Fin N,
      Matrix.cvecInner (fun i ↦ padChirpMatrix n m N i j₁)
        (fun i ↦ padChirpMatrix n m N i j₂) =
        Matrix.cvecInner
          (chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₁ : ℕ)))
          (chirpCol (largestPrimeLe n)
            (bourgainColParam (largestPrimeLe n) m (j₂ : ℕ))) := fun j₁ j₂ ↦ by
    rw [Matrix.cvecInner_def, Matrix.cvecInner_def]
    have hite : ∀ i : Fin n,
        padChirpMatrix n m N i j₁ * starRingEnd ℂ (padChirpMatrix n m N i j₂) =
          if (i : ℕ) < largestPrimeLe n then
            chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₁ : ℕ))
                ((i : ℕ) : ZMod (largestPrimeLe n)) *
              starRingEnd ℂ (chirpCol (largestPrimeLe n)
                (bourgainColParam (largestPrimeLe n) m (j₂ : ℕ))
                ((i : ℕ) : ZMod (largestPrimeLe n)))
          else 0 := fun i ↦ by
      dsimp only [padChirpMatrix]
      rw [Matrix.of_apply, Matrix.of_apply]
      by_cases hi : (i : ℕ) < largestPrimeLe n <;> simp [hi]
    simp_rw [hite]
    exact sum_fin_pad_complex_eq_zmod hpn fun z ↦
      chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₁ : ℕ)) z *
        starRingEnd ℂ
          (chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j₂ : ℕ)) z)
  refine ⟨fun j ↦ ?_, hinner, fun J₁ J₂ ↦ ?_⟩
  · rw [Matrix.cvecL2Norm_def, Matrix.cvecL2NormSq_def]
    have hite : ∀ i : Fin n,
        ‖padChirpMatrix n m N i j‖ ^ 2 =
          if (i : ℕ) < largestPrimeLe n then
            ‖chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j : ℕ))
              ((i : ℕ) : ZMod (largestPrimeLe n))‖ ^ 2
          else 0 := fun i ↦ by
      dsimp only [padChirpMatrix]
      rw [Matrix.of_apply]
      by_cases hi : (i : ℕ) < largestPrimeLe n <;> simp [hi]
    simp_rw [hite]
    have hsum_eq := sum_fin_pad_eq_zmod hpn fun z ↦
      ‖chirpCol (largestPrimeLe n) (bourgainColParam (largestPrimeLe n) m (j : ℕ)) z‖ ^ 2
    rw [hsum_eq, ← Matrix.cvecL2NormSq_def, ← Matrix.cvecL2Norm_def, cvecL2Norm_chirpCol]
  · rw [Matrix.cvecInner_sum_left]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Matrix.cvecInner_sum_right]
    exact Finset.sum_congr rfl fun j₂ _ ↦ hinner j₁ j₂

private lemma log_le_inv_mul_rpow {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have h2 : η * Real.log x ≤ x ^ η := by linarith
  exact (le_div_iff₀ hη).mpr (by linarith) |>.trans_eq (by ring)

private lemma rpow_threshold_le {C e x : ℝ} (hC : 0 ≤ C) (he : 0 < e)
    (hx : C ^ (1 / e) ≤ x) : C ≤ x ^ e := by
  have h1 := Real.rpow_le_rpow (z := e) (by positivity) hx he.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel he.ne', Real.rpow_one] at h1

private lemma symbolic_order_and_distortion_bounds {n p : ℕ} {ε₀ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 1000) (hp_prime : p.Prime)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_lt_2p : (n : ℝ) ≤ 2 * (p : ℝ))
    (hp_20 : (2 ^ 20 : ℝ) ≤ (p : ℝ))
    (h4_le_pε4 : (4 : ℝ) ≤ (p : ℝ) ^ (ε₀ / 4))
    (h1408_le : 1408 / ε₀ ≤ (p : ℝ) ^ (ε₀ / 8)) :
    let k : ℕ := ⌊Real.sqrt (p : ℝ)⌋₊
    let s : ℕ := ⌊(p : ℝ) ^ (5 * ε₀ / 4)⌋₊
    let δ_flat : ℝ := 2 * (p : ℝ) ^ (-(5 * ε₀))
    2 ^ 10 ≤ k ∧ 1 ≤ s ∧ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ∧
      ⌊(n : ℝ) ^ (1 / 2 + ε₀)⌋₊ ≤ 2 * s * k ∧
      44 * (s : ℝ) * Real.sqrt δ_flat * Real.log (k : ℝ) ≤ (n : ℝ) ^ (-ε₀) := by
  intro k s δ_flat
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hsqrt_ge : (2 ^ 10 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ 10)]
    exact Real.sqrt_le_sqrt (by norm_num at hp_20 ⊢; exact hp_20)
  have hk_10 : 2 ^ 10 ≤ k := Nat.le_floor (by exact_mod_cast hsqrt_ge)
  have hk_pos_nat : 0 < k := by dsimp [k] at hk_10 ⊢; omega
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt (p : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hk_lb : (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
    have hgt : Real.sqrt (p : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    rw [← Real.sqrt_eq_rpow]; linarith
  have hp_ε1_4 : (4 : ℝ) ≤ (p : ℝ) ^ (5 * ε₀ / 4) :=
    h4_le_pε4.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith))
  have hs_1 : 1 ≤ s := Nat.le_floor (by linarith)
  have hs_lb : (1 / 2 : ℝ) * (p : ℝ) ^ (5 * ε₀ / 4) ≤ (s : ℝ) := by
    have hgt : (p : ℝ) ^ (5 * ε₀ / 4) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hs_ub : (s : ℝ) ≤ (p : ℝ) ^ (5 * ε₀ / 4) := Nat.floor_le (by positivity)
  have horder : ⌊(n : ℝ) ^ (1 / 2 + ε₀)⌋₊ ≤ 2 * s * k := by
    have h2_pow : (2 : ℝ) ^ (1 / 2 + ε₀) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hn_pow : (n : ℝ) ^ (1 / 2 + ε₀) ≤ 2 * (p : ℝ) ^ (1 / 2 + ε₀) := by
      calc (n : ℝ) ^ (1 / 2 + ε₀) ≤ (2 * (p : ℝ)) ^ (1 / 2 + ε₀) :=
            Real.rpow_le_rpow hn_pos.le hn_lt_2p (by linarith)
        _ = (2 : ℝ) ^ (1 / 2 + ε₀) * (p : ℝ) ^ (1 / 2 + ε₀) :=
            Real.mul_rpow (by norm_num) hp_pos.le
        _ ≤ 2 * (p : ℝ) ^ (1 / 2 + ε₀) := mul_le_mul_of_nonneg_right h2_pow (by positivity)
    have h2sk_lb : 2 * (p : ℝ) ^ (1 / 2 + ε₀) ≤ ((2 * s * k : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      calc 2 * (p : ℝ) ^ (1 / 2 + ε₀)
          = (1 / 2 : ℝ) * (4 * (p : ℝ) ^ (1 / 2 + ε₀)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ (ε₀ / 4) * (p : ℝ) ^ (1 / 2 + ε₀)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h4_le_pε4 (by positivity)) (by norm_num)
        _ = 2 * ((1 / 2 : ℝ) * (p : ℝ) ^ (5 * ε₀ / 4)) *
              ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hp_pos,
              show ε₀ / 4 + (1 / 2 + ε₀) = 5 * ε₀ / 4 + 1 / 2 by ring,
              Real.rpow_add hp_pos]; ring
        _ ≤ 2 * (s : ℝ) * (k : ℝ) := by
            have hsk := mul_le_mul hs_lb hk_lb (by positivity) (Nat.cast_nonneg _)
            linarith
    exact Nat.floor_le_of_le (hn_pow.trans h2sk_lb)
  have hdist : 44 * (s : ℝ) * Real.sqrt δ_flat * Real.log (k : ℝ) ≤ (n : ℝ) ^ (-ε₀) := by
    have hsqrt_δ : Real.sqrt δ_flat ≤ 2 * (p : ℝ) ^ (-5 * ε₀ / 2) := by
      dsimp [δ_flat]
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((p : ℝ) ^ (-(5 * ε₀))),
        ← Real.rpow_mul hp_pos.le, show -(5 * ε₀) * (1 / 2 : ℝ) = -5 * ε₀ / 2 by ring]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
    have hk_le_p : (k : ℝ) ≤ (p : ℝ) := by
      refine hk_le_sqrt.trans ?_
      conv_rhs => rw [← Real.sqrt_sq hp_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hlog_k : Real.log (k : ℝ) ≤ (8 / ε₀) * (p : ℝ) ^ (ε₀ / 8) :=
      (Real.log_le_log (by exact_mod_cast hk_pos_nat) hk_le_p).trans
        ((log_le_inv_mul_rpow hp_pos (by positivity : 0 < ε₀ / 8)).trans_eq (by ring))
    have hlog_k_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hk_pos_nat))
    have hlhs : 44 * (s : ℝ) * Real.sqrt δ_flat * Real.log (k : ℝ) ≤
        (704 / ε₀) * (p : ℝ) ^ (-9 * ε₀ / 8) := by
      have h1 : 44 * (s : ℝ) * Real.sqrt δ_flat ≤
          88 * (p : ℝ) ^ (5 * ε₀ / 4) * (p : ℝ) ^ (-5 * ε₀ / 2) := by
        have hm := mul_le_mul hs_ub hsqrt_δ (Real.sqrt_nonneg _) (by positivity)
        linarith
      calc 44 * (s : ℝ) * Real.sqrt δ_flat * Real.log (k : ℝ)
          ≤ (88 * (p : ℝ) ^ (5 * ε₀ / 4) * (p : ℝ) ^ (-5 * ε₀ / 2)) *
              ((8 / ε₀) * (p : ℝ) ^ (ε₀ / 8)) :=
            mul_le_mul h1 hlog_k hlog_k_nn (by positivity)
        _ = (704 / ε₀) * ((p : ℝ) ^ (5 * ε₀ / 4) *
              (p : ℝ) ^ (-5 * ε₀ / 2) * (p : ℝ) ^ (ε₀ / 8)) := by ring
        _ = (704 / ε₀) * (p : ℝ) ^ (-9 * ε₀ / 8) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 2; ring
    have hrhs_lb : (1 / 2 : ℝ) * (p : ℝ) ^ (-ε₀) ≤ (n : ℝ) ^ (-ε₀) := by
      have h1 : (2 * (p : ℝ)) ^ (-ε₀) ≤ (n : ℝ) ^ (-ε₀) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
          (Real.rpow_le_rpow hn_pos.le hn_lt_2p hε₀_pos.le)
      have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-ε₀) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (1 / 2 : ℝ) * (p : ℝ) ^ (-ε₀)
          ≤ (2 : ℝ) ^ (-ε₀) * (p : ℝ) ^ (-ε₀) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2 * (p : ℝ)) ^ (-ε₀) := (Real.mul_rpow (by norm_num) hp_pos.le).symm
        _ ≤ (n : ℝ) ^ (-ε₀) := h1
    have hmid : (704 / ε₀) * (p : ℝ) ^ (-9 * ε₀ / 8) ≤
        (1 / 2 : ℝ) * (p : ℝ) ^ (-ε₀) := by
      calc (704 / ε₀) * (p : ℝ) ^ (-9 * ε₀ / 8)
          = (1 / 2 : ℝ) * ((1408 / ε₀) * (p : ℝ) ^ (-9 * ε₀ / 8)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ (ε₀ / 8) * (p : ℝ) ^ (-9 * ε₀ / 8)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1408_le (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * (p : ℝ) ^ (-ε₀) := by
            rw [← Real.rpow_add hp_pos]; congr 2; ring
    exact hlhs.trans (hmid.trans hrhs_lb)
  exact ⟨hk_10, hs_1, hk_lb, horder, hdist⟩

private lemma column_count_le_prod_symbolic {n p m N : ℕ} {ε₀ : ℝ}
    (hm_pos : 1 ≤ m) (hp_prime : p.Prime) (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 1000)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_lt_2p : (n : ℝ) ≤ 2 * (p : ℝ))
    (h2_le_pα : (2 : ℝ) ≤ (p : ℝ) ^ chirpPolyAlpha m)
    (h16M_le : 16 * (paperDigitM m : ℝ) ≤ (p : ℝ) ^ (paperDigitBeta m - ε₀))
    (hN_ub : (N : ℝ) ≤ (n : ℝ) ^ (1 + ε₀)) :
    N ≤ chirpPolyLen p m * paperDigitM m ^ paperDigitR p m := by
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hL_lb : (p : ℝ) ^ chirpPolyAlpha m / 2 ≤ (chirpPolyLen p m : ℝ) := by
    have hgt : (p : ℝ) ^ chirpPolyAlpha m - 1 < (chirpPolyLen p m : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hB_lb : (p : ℝ) ^ (1 - paperDigitBeta m) / (2 * (paperDigitM m : ℝ)) ≤
      ((paperDigitM m ^ paperDigitR p m : ℕ) : ℝ) := by
    have hb := (card_paperDigitSet_bounds hm_pos hp_prime.two_le).1
    rwa [card_paperDigitSet hm_pos hp_prime.pos] at hb
  have hprod_lb : (p : ℝ) ^ (1 + paperDigitBeta m) / (4 * (paperDigitM m : ℝ)) ≤
      ((chirpPolyLen p m * paperDigitM m ^ paperDigitR p m : ℕ) : ℝ) := by
    have hα_sub : chirpPolyAlpha m + (1 - paperDigitBeta m) = 1 + paperDigitBeta m := by
      rw [chirpPolyAlpha_def, paperDigitBeta_def]; ring
    rw [Nat.cast_mul]
    calc (p : ℝ) ^ (1 + paperDigitBeta m) / (4 * (paperDigitM m : ℝ))
        = ((p : ℝ) ^ chirpPolyAlpha m / 2) *
            ((p : ℝ) ^ (1 - paperDigitBeta m) / (2 * (paperDigitM m : ℝ))) := by
            rw [← hα_sub, Real.rpow_add hp_pos]; ring
      _ ≤ _ := mul_le_mul hL_lb hB_lb (by positivity) (Nat.cast_nonneg _)
  have h2_pow_le : (2 : ℝ) ^ (1 + ε₀) ≤ 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hn_pow_le : (n : ℝ) ^ (1 + ε₀) ≤ 4 * (p : ℝ) ^ (1 + ε₀) := by
    calc (n : ℝ) ^ (1 + ε₀) ≤ (2 * (p : ℝ)) ^ (1 + ε₀) :=
          Real.rpow_le_rpow hn_pos.le hn_lt_2p (by linarith)
      _ = (2 : ℝ) ^ (1 + ε₀) * (p : ℝ) ^ (1 + ε₀) := Real.mul_rpow (by norm_num) hp_pos.le
      _ ≤ 4 * (p : ℝ) ^ (1 + ε₀) := mul_le_mul_of_nonneg_right h2_pow_le (by positivity)
  have h4p_le : 4 * (p : ℝ) ^ (1 + ε₀) ≤
      (p : ℝ) ^ (1 + paperDigitBeta m) / (4 * (paperDigitM m : ℝ)) := by
    have hM_pos : (0 : ℝ) < 4 * (paperDigitM m : ℝ) := by
      have : 1 ≤ paperDigitM m := Nat.one_le_pow _ _ (by decide)
      positivity
    rw [le_div_iff₀ hM_pos]
    calc 4 * (p : ℝ) ^ (1 + ε₀) * (4 * (paperDigitM m : ℝ))
        = (16 * (paperDigitM m : ℝ)) * (p : ℝ) ^ (1 + ε₀) := by ring
      _ ≤ (p : ℝ) ^ (paperDigitBeta m - ε₀) * (p : ℝ) ^ (1 + ε₀) :=
          mul_le_mul_of_nonneg_right h16M_le (by positivity)
      _ = (p : ℝ) ^ (1 + paperDigitBeta m) := by rw [← Real.rpow_add hp_pos]; congr 1; ring
  exact_mod_cast hN_ub.trans (hn_pow_le.trans (h4p_le.trans hprod_lb))

private lemma exists_n0_padChirpMatrix_symbolic {m : ℕ} (hm_pos : 1 ≤ m) (hm_even : Even m)
    {ε₀ : ℝ} (hε₀_eq : ε₀ = flatChirpExp (chirpPolyAlpha m) (paperDigitBeta m / 50) m / 5)
    (hε₀_pos : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 1000)
    (hα_lt : chirpPolyAlpha m < 1 / 100)
    (hγ_le_α : paperDigitBeta m / 50 ≤ chirpPolyAlpha m)
    (hγ_le_m : paperDigitBeta m / 50 ≤ 1 / (3 * (m : ℝ)))
    (hβ_sub_ε_pos : 0 < paperDigitBeta m - ε₀) :
    ∃ n₀ : ℕ, ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N → (N : ℝ) ≤ (n : ℝ) ^ (1 + ε₀) →
      (padChirpMatrix n m N).IsComplexRestrictedIsometry
          ⌊(n : ℝ) ^ (1 / 2 + ε₀)⌋₊ ((n : ℝ) ^ (-ε₀)) ∧
        ((padChirpMatrix n m N).realifyRIP).IsRestrictedIsometry
          ⌊(n : ℝ) ^ (1 / 2 + ε₀)⌋₊ ((n : ℝ) ^ (-ε₀)) := by
  have hα_pos : 0 < chirpPolyAlpha m := by rw [chirpPolyAlpha_def]; positivity
  have hγ_pos : 0 < paperDigitBeta m / 50 := by rw [paperDigitBeta_def]; positivity
  have hε₁_eq : flatChirpExp (chirpPolyAlpha m) (paperDigitBeta m / 50) m = 5 * ε₀ := by
    rw [hε₀_eq]; ring
  obtain ⟨p_flat, hp_flat⟩ := exists_flat_chirp_sum_bound hm_pos hm_even
    hα_pos hα_lt hγ_pos hγ_le_α hγ_le_m
  let P₁ : ℕ := max 4 (max p_flat ((2 * m) ^ (8 * m ^ 2)))
  let P₂ : ℕ := max (2 ^ 20) ⌈(2 : ℝ) ^ (1 / chirpPolyAlpha m)⌉₊
  let P₃ : ℕ := max ⌈(10 ^ 7 : ℝ) ^ (1 / (paperDigitBeta m / 50))⌉₊
    ⌈(16 * (paperDigitM m : ℝ)) ^ (1 / (paperDigitBeta m - ε₀))⌉₊
  let P₄ : ℕ := max ⌈(4 : ℝ) ^ (1 / (ε₀ / 4))⌉₊ ⌈(1408 / ε₀) ^ (1 / (ε₀ / 8))⌉₊
  generalize hPall : max (max P₁ P₂) (max P₃ P₄) = P_all
  refine ⟨2 * P_all + 4, fun {n N} hn _ hN_ub ↦ ?_⟩
  have hn4 : 4 ≤ n := by omega
  obtain ⟨hp_prime, hp_gt_half, _, hp_ne2⟩ := largestPrimeLe_spec hn4
  let p := largestPrimeLe n
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hp_ge_all : P_all ≤ p := by dsimp [p]; omega
  rw [← hPall] at hp_ge_all
  have hp_ge1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hp_ge_all
  have hp_ge2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hp_ge_all
  have hp_ge3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge_all
  have hp_ge4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge_all
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_lt_2p : (n : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast (show n ≤ 2 * largestPrimeLe n by omega)
  have hp_poly : (2 * m) ^ (8 * m ^ 2) ≤ p :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hp_ge1
  have h2_le_pα : (2 : ℝ) ≤ (p : ℝ) ^ chirpPolyAlpha m :=
    rpow_threshold_le (by norm_num) hα_pos
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp_ge2))
  have h10_le_pγ : (10 ^ 7 : ℝ) ≤ (p : ℝ) ^ (paperDigitBeta m / 50) :=
    rpow_threshold_le (by positivity) hγ_pos
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hp_ge3))
  have h16M_le : 16 * (paperDigitM m : ℝ) ≤ (p : ℝ) ^ (paperDigitBeta m - ε₀) :=
    rpow_threshold_le (by positivity) hβ_sub_ε_pos
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp_ge3))
  have h4_le_pε4 : (4 : ℝ) ≤ (p : ℝ) ^ (ε₀ / 4) :=
    rpow_threshold_le (by norm_num) (by positivity)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hp_ge4))
  have h1408_le : 1408 / ε₀ ≤ (p : ℝ) ^ (ε₀ / 8) :=
    rpow_threshold_le (by positivity) (by positivity)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp_ge4))
  have hN_le_prod := column_count_le_prod_symbolic hm_pos hp_prime hε₀_pos hε₀_lt
    hn_pos hn_lt_2p h2_le_pα h16M_le hN_ub
  obtain ⟨he_mem_all, he_inj_all⟩ := bourgainColParam_mem_and_injOn (p := p) hm_pos hp_poly
  let e : Fin N → ZMod p × ZMod p := fun j ↦ bourgainColParam p m (j : ℕ)
  have he_mem : ∀ j : Fin N, e j ∈ chirpPolySet p m ×ˢ paperDigitSet p m :=
    fun j ↦ he_mem_all j.1 (lt_of_lt_of_le j.2 hN_le_prod)
  have he_inj : Function.Injective e := fun j₁ j₂ h ↦
    Fin.ext (he_inj_all (lt_of_lt_of_le j₁.2 hN_le_prod) (lt_of_lt_of_le j₂.2 hN_le_prod) h)
  obtain ⟨hunit, hinner_pair, hinner_sum⟩ := padChirpMatrix_inner_and_norm (m := m) (N := N) hn4
  have hp_20 : (2 ^ 20 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_left _ _).trans hp_ge2
  obtain ⟨hk_10, hs_1, hk_lb, horder, hdist⟩ :=
    symbolic_order_and_distortion_bounds hε₀_pos hε₀_lt hp_prime hn_pos hn_lt_2p
      hp_20 h4_le_pε4 h1408_le
  have hk_le_sqrt : ((⌊Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hcoh : (padChirpMatrix n m N).IsCoherenceBounded (1 / Real.sqrt (p : ℝ)) :=
    ⟨by positivity, fun j₁ j₂ hj ↦ by
      rw [hinner_pair]; exact (isCoherenceBounded_chirpMatrix hp_ne2 he_inj).2 j₁ j₂ hj⟩
  have hμ_le : 1 / Real.sqrt (p : ℝ) ≤ 1 / ((⌊Real.sqrt (p : ℝ)⌋₊ : ℕ) : ℝ) :=
    one_div_le_one_div_of_le
      (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2 ^ 10) hk_10) hk_le_sqrt
  have hflat : (padChirpMatrix n m N).IsUniformDisjointFlatBounded
      ⌊Real.sqrt (p : ℝ)⌋₊ (2 * (p : ℝ) ^ (-(5 * ε₀))) := by
    refine ⟨by positivity, fun J₁ J₂ hdisj hJ₁ hJ₂ ↦ ?_⟩
    rw [hinner_sum]
    have hsum_img : (∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, Matrix.cvecInner (chirpCol p (e j₁))
          (chirpCol p (e j₂))) =
        ∑ p₁ ∈ J₁.image e, ∑ p₂ ∈ J₂.image e, Matrix.cvecInner (chirpCol p p₁) (chirpCol p p₂) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_image (fun a _ b _ hab ↦ he_inj hab)]
    rw [hsum_img]
    have hdisj_Ω : Disjoint (J₁.image e) (J₂.image e) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, heq⟩
      exact Finset.disjoint_left.mp hdisj hj₁ (he_inj heq ▸ hj₂)
    have hbound := hp_flat p (((le_max_left _ _).trans (le_max_right _ _)).trans hp_ge1)
      (chirpPolySet p m) (paperDigitSet p m) (J₁.image e) (J₂.image e)
      (by rw [(card_chirpPolySet hm_pos hp_poly).1]; exact Nat.floor_le (by positivity))
      (isReciprocalDissociative_chirpPolySet hm_pos hp_poly)
      (hasSubcubicEnergy_paperDigitSet hm_pos h10_le_pγ)
      (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩; exact he_mem j)
      (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩; exact he_mem j)
      hdisj_Ω
      ((Nat.cast_le.mpr (Finset.card_image_le.trans hJ₁)).trans hk_le_sqrt)
      ((Nat.cast_le.mpr (Finset.card_image_le.trans hJ₂)).trans hk_le_sqrt)
    rw [hε₁_eq] at hbound
    refine hbound.trans ?_
    calc (p : ℝ) ^ (1 / 2 - 5 * ε₀)
        = (2 * (p : ℝ) ^ (-(5 * ε₀))) * ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [show 1 / 2 - 5 * ε₀ = -(5 * ε₀) + 1 / 2 by ring, Real.rpow_add hp_pos]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk_lb (by positivity)
  have hcrip := (Matrix.isComplexRestrictedIsometry_of_coherence_and_flat
    hk_10 hs_1 hunit hcoh hμ_le hflat).mono horder hdist
  exact ⟨hcrip, hcrip.isRestrictedIsometry_realifyRIP⟩

/-- **Explicit Quadratic-Chirp Restricted Isometry Theorem**: there exists an explicit threshold
`n₀ : ℕ` such that for all `n ≥ n₀` and `n ≤ N ≤ n^(1 + bourgainEps)`, `bourgainRIPMatrix n N`
satisfies Complex RIP of order `⌊n^(1 / 2 + bourgainEps)⌋₊` with constant `n^(-bourgainEps)`, and
its $2n \times 2N$ realification satisfies real `Matrix.IsRestrictedIsometry` with the same order
and constant. -/
theorem exists_n0_bourgainRIPMatrix :
    ∃ n₀ : ℕ, ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N → (N : ℝ) ≤ (n : ℝ) ^ (1 + bourgainEps) →
      (bourgainRIPMatrix n N).IsComplexRestrictedIsometry
          ⌊(n : ℝ) ^ (1 / 2 + bourgainEps)⌋₊ ((n : ℝ) ^ (-bourgainEps)) ∧
        ((bourgainRIPMatrix n N).realifyRIP).IsRestrictedIsometry
          ⌊(n : ℝ) ^ (1 / 2 + bourgainEps)⌋₊ ((n : ℝ) ^ (-bourgainEps)) := by
  obtain ⟨hε₀_pos, hε₀_lt⟩ := bourgainEps_pos
  exact exists_n0_padChirpMatrix_symbolic
    (m := bourgainM)
    (by rw [bourgainM_def]; norm_num)
    ⟨300000, by rw [bourgainM_def]⟩
    bourgainEps_def
    hε₀_pos hε₀_lt
    (by rw [chirpPolyAlpha_def, bourgainM_def]; norm_num)
    (by rw [paperDigitBeta_def, chirpPolyAlpha_def, bourgainM_def]; norm_num)
    (by rw [paperDigitBeta_def, bourgainM_def]; norm_num)
    (by rw [bourgainEps_def, flatChirpExp_def, bourgainExp_def, chirpPolyAlpha_def,
      paperDigitBeta_def, bourgainM_def]; norm_num)

/-- **Sub-Coherence Quadratic-Chirp Restricted Isometry Theorem**: there exist an effective
constant `ε₀ > 0` and an explicit integer `n₀` such that for all `n ≥ n₀` and `n ≤ N ≤ n^(1 + ε₀)`,
the explicit $n \times N$ matrix `bourgainRIPMatrix n N` satisfies the Restricted Isometry Property
of order `⌊n^(1 / 2 + ε₀)⌋₊` with constant `n^(-ε₀)` (and its $2n \times 2N$ realification
satisfies real `Matrix.IsRestrictedIsometry` with the same order and constant). -/
theorem exists_bourgain_rip_matrix :
    ∃ (ε₀ : ℝ) (n₀ : ℕ), 0 < ε₀ ∧
      ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N → (N : ℝ) ≤ (n : ℝ) ^ (1 + ε₀) →
        (bourgainRIPMatrix n N).IsComplexRestrictedIsometry
            ⌊(n : ℝ) ^ (1 / 2 + ε₀)⌋₊ ((n : ℝ) ^ (-ε₀)) ∧
          ((bourgainRIPMatrix n N).realifyRIP).IsRestrictedIsometry
            ⌊(n : ℝ) ^ (1 / 2 + ε₀)⌋₊ ((n : ℝ) ^ (-ε₀)) := by
  obtain ⟨n₀, hn₀⟩ := exists_n0_bourgainRIPMatrix
  exact ⟨bourgainEps, n₀, bourgainEps_pos.1, hn₀⟩

private lemma subquadratic_exponent_gaps :
    let ε₀ := bourgainEps
    let ε₀' := ε₀ / 4
    0 < 2 - ε₀' - 1 / ((1 / 2 - ε₀') * (1 + ε₀)) ∧
      0 < 2 - ε₀' - 1 / (1 / 2 + ε₀) ∧
      0 < 1 - (1 / 2 + ε₀') / (1 / 2 + ε₀) := by
  obtain ⟨hε₀_pos, hε₀_lt⟩ := bourgainEps_pos
  refine ⟨?_, ?_, ?_⟩
  · have hden : 0 < (1 / 2 - bourgainEps / 4) * (1 + bourgainEps) := by nlinarith
    have hpoly : 0 < 3 / 8 - 9 / 16 * bourgainEps + bourgainEps ^ 2 / 16 := by nlinarith
    have hmul := mul_pos hε₀_pos hpoly
    have hprod : 1 < (2 - bourgainEps / 4) *
        ((1 / 2 - bourgainEps / 4) * (1 + bourgainEps)) := by
      have hid : (2 - bourgainEps / 4) * ((1 / 2 - bourgainEps / 4) * (1 + bourgainEps)) =
          1 + bourgainEps * (3 / 8 - 9 / 16 * bourgainEps + bourgainEps ^ 2 / 16) := by ring
      linarith
    have := (div_lt_iff₀ hden).mpr hprod
    linarith
  · have hden : 0 < 1 / 2 + bourgainEps := by linarith
    have hprod : 1 < (2 - bourgainEps / 4) * (1 / 2 + bourgainEps) := by nlinarith
    have := (div_lt_iff₀ hden).mpr hprod
    linarith
  · have hden : 0 < 1 / 2 + bourgainEps := by linarith
    have hlt : (1 / 2 + bourgainEps / 4) / (1 / 2 + bourgainEps) < 1 :=
      (div_lt_one hden).mpr (by linarith)
    linarith

private lemma ceil_succ_rpow_le_sixteen_mul {k : ℕ} (hk_ge1 : (1 : ℝ) ≤ (k : ℝ)) :
    ((⌈((k + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 + bourgainEps))⌉₊ : ℕ) : ℝ) ≤
      16 * (k : ℝ) ^ (1 / (1 / 2 + bourgainEps)) := by
  obtain ⟨hε₀_pos, _⟩ := bourgainEps_pos
  have hhalf_pos : 0 < 1 / 2 + bourgainEps := by linarith
  let e₂ : ℝ := 1 / (1 / 2 + bourgainEps)
  have he₂_pos : 0 < e₂ := by dsimp only [e₂]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlt : ((⌈((k + 1 : ℕ) : ℝ) ^ e₂⌉₊ : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) ^ e₂ + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ e₂ :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k + 1 by omega)) he₂_pos.le
  have hkp1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
  have hpow2 : (2 : ℝ) ^ e₂ ≤ 8 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_iff₀ hhalf_pos).mpr (by linarith))
  have h1 : ((k + 1 : ℕ) : ℝ) ^ e₂ ≤ 8 * (k : ℝ) ^ e₂ := by
    calc ((k + 1 : ℕ) : ℝ) ^ e₂ ≤ (2 * (k : ℝ)) ^ e₂ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hkp1_le he₂_pos.le
      _ = (2 : ℝ) ^ e₂ * (k : ℝ) ^ e₂ := Real.mul_rpow (by norm_num) hk_pos.le
      _ ≤ 8 * (k : ℝ) ^ e₂ := mul_le_mul_of_nonneg_right hpow2 (by positivity)
  linarith

/-- **Sub-$k^2$ Row-Count RIP Construction for Sparse Recovery**: there exist `ε₀' > 0` and `N₀ : ℕ`
such that for all `N ≥ N₀` and `N^(1 / 2 - ε₀') ≤ k ≤ N^(1 / 2 + ε₀')`, there exists an explicit
row count `n ≤ N` with `n ≤ k^(2 - ε₀')` and `δ = n^(-bourgainEps) < √2 - 1` for which
`bourgainRIPMatrix n N` satisfies Complex RIP of order `k` with constant `δ` (and its $2n \times 2N$
realification satisfies `Matrix.IsRestrictedIsometry k δ`). -/
theorem exists_subquadratic_rows_rip_matrix :
    ∃ (ε₀' : ℝ) (N₀ : ℕ), 0 < ε₀' ∧
      ∀ {N k : ℕ}, N₀ ≤ N →
        (N : ℝ) ^ (1 / 2 - ε₀') ≤ (k : ℝ) → (k : ℝ) ≤ (N : ℝ) ^ (1 / 2 + ε₀') →
        ∃ (n : ℕ) (δ : ℝ), 1 ≤ n ∧ n ≤ N ∧ (n : ℝ) ≤ (k : ℝ) ^ (2 - ε₀') ∧
          δ < Real.sqrt 2 - 1 ∧
          (bourgainRIPMatrix n N).IsComplexRestrictedIsometry k δ ∧
          ((bourgainRIPMatrix n N).realifyRIP).IsRestrictedIsometry k δ := by
  obtain ⟨n₀, hn₀⟩ := exists_n0_bourgainRIPMatrix
  obtain ⟨hε₀_pos, hε₀_lt⟩ := bourgainEps_pos
  obtain ⟨he₁_lt, he₂_lt, he₃_lt⟩ := subquadratic_exponent_gaps
  let ε₀' : ℝ := bourgainEps / 4
  let e₁ : ℝ := 1 / ((1 / 2 - ε₀') * (1 + bourgainEps))
  let e₂ : ℝ := 1 / (1 / 2 + bourgainEps)
  let e₃ : ℝ := (1 / 2 + ε₀') / (1 / 2 + bourgainEps)
  have h1_pos : 0 < 1 + bourgainEps := by linarith
  have hhalf_pos : 0 < 1 / 2 + bourgainEps := by linarith
  have hhalf_sub_pos : 0 < 1 / 2 - ε₀' := by dsimp [ε₀']; linarith
  let K_thr : ℝ := max ((2 : ℝ) ^ (1 / (2 - ε₀' - e₁))) ((16 : ℝ) ^ (1 / (2 - ε₀' - e₂)))
  let N₁ : ℕ := max 4 ⌈(max (max (n₀ : ℝ) 4) ((3 : ℝ) ^ (1 / bourgainEps))) ^ (1 + bourgainEps)⌉₊
  let N₂ : ℕ := max ⌈K_thr ^ (1 / (1 / 2 - ε₀'))⌉₊
    (max ⌈(2 : ℝ) ^ (1 / (1 - 1 / (1 + bourgainEps)))⌉₊ ⌈(16 : ℝ) ^ (1 / (1 - e₃))⌉₊)
  refine ⟨ε₀', max N₁ N₂, by dsimp [ε₀']; positivity, fun {N k} hN hk_lb hk_ub ↦ ?_⟩
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN₁
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hk_lb
  let n₁ : ℕ := ⌈(N : ℝ) ^ (1 / (1 + bourgainEps))⌉₊
  let n₂ : ℕ := ⌈((k + 1 : ℕ) : ℝ) ^ e₂⌉₊
  let n : ℕ := max n₁ n₂
  have hM_base : max (max (n₀ : ℝ) 4) ((3 : ℝ) ^ (1 / bourgainEps)) ≤
      (N : ℝ) ^ (1 / (1 + bourgainEps)) := by
    have hceil : (max (max (n₀ : ℝ) 4) ((3 : ℝ) ^ (1 / bourgainEps))) ^ (1 + bourgainEps) ≤
        (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN₁)
    have h1 := Real.rpow_le_rpow (z := 1 / (1 + bourgainEps)) (by positivity) hceil (by positivity)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel h1_pos.ne', Real.rpow_one] at h1
  have hn_ge_n0 : n₀ ≤ n := by
    have : (n₀ : ℝ) ≤ (n₁ : ℝ) :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hM_base.trans (Nat.le_ceil _))
    exact le_trans (by exact_mod_cast this) (le_max_left n₁ n₂)
  have hn_ge4 : 4 ≤ n := by
    have : (4 : ℝ) ≤ (n₁ : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hM_base.trans (Nat.le_ceil _))
    exact le_trans (by exact_mod_cast this) (le_max_left n₁ n₂)
  have h3_le_nε : (3 : ℝ) ≤ (n : ℝ) ^ bourgainEps :=
    rpow_threshold_le (by norm_num) hε₀_pos
      (((le_max_right _ _).trans (hM_base.trans (Nat.le_ceil _))).trans
        (by exact_mod_cast le_max_left n₁ n₂))
  have hN_le_npow : (N : ℝ) ≤ (n : ℝ) ^ (1 + bourgainEps) :=
    rpow_threshold_le hN_pos.le h1_pos
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_left n₁ n₂))
  have hk_le_floor : k ≤ ⌊(n : ℝ) ^ (1 / 2 + bourgainEps)⌋₊ :=
    (by omega : k ≤ k + 1).trans (Nat.le_floor (rpow_threshold_le (Nat.cast_nonneg _) hhalf_pos
      ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right n₁ n₂))))
  have hk_ge_Kthr : K_thr ≤ (k : ℝ) :=
    (rpow_threshold_le (by dsimp [K_thr]; positivity) hhalf_sub_pos
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN₂))).trans hk_lb
  have hn1_ub_k : (n₁ : ℝ) ≤ (k : ℝ) ^ (2 - ε₀') := by
    have hceil_ub : (n₁ : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (1 + bourgainEps)) := by
      have hlt : (n₁ : ℝ) < (N : ℝ) ^ (1 / (1 + bourgainEps)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (1 + bourgainEps)) :=
        Real.one_le_rpow hN_ge1 (by positivity)
      linarith
    have hN_k : (N : ℝ) ^ (1 / (1 + bourgainEps)) ≤ (k : ℝ) ^ e₁ := by
      have h1 : (N : ℝ) ≤ (k : ℝ) ^ (1 / (1 / 2 - ε₀')) := by
        have := Real.rpow_le_rpow (z := 1 / (1 / 2 - ε₀')) (by positivity) hk_lb (by positivity)
        rwa [← Real.rpow_mul hN_pos.le, mul_one_div_cancel hhalf_sub_pos.ne', Real.rpow_one] at this
      have h2 := Real.rpow_le_rpow hN_pos.le h1 (by positivity : 0 ≤ 1 / (1 + bourgainEps))
      rwa [← Real.rpow_mul hk_pos.le, one_div_mul_one_div] at h2
    have h2_k : (2 : ℝ) ≤ (k : ℝ) ^ (2 - ε₀' - e₁) :=
      rpow_threshold_le (by norm_num) he₁_lt ((le_max_left _ _).trans hk_ge_Kthr)
    calc (n₁ : ℝ) ≤ 2 * (k : ℝ) ^ e₁ :=
          hceil_ub.trans (mul_le_mul_of_nonneg_left hN_k (by norm_num))
      _ ≤ (k : ℝ) ^ (2 - ε₀' - e₁) * (k : ℝ) ^ e₁ :=
          mul_le_mul_of_nonneg_right h2_k (by positivity)
      _ = (k : ℝ) ^ (2 - ε₀') := by rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hn2_raw : (n₂ : ℝ) ≤ 16 * (k : ℝ) ^ e₂ :=
    ceil_succ_rpow_le_sixteen_mul ((Real.one_le_rpow hN_ge1 hhalf_sub_pos.le).trans hk_lb)
  have hn2_ub_k : (n₂ : ℝ) ≤ (k : ℝ) ^ (2 - ε₀') := by
    have h16_k : (16 : ℝ) ≤ (k : ℝ) ^ (2 - ε₀' - e₂) :=
      rpow_threshold_le (by norm_num) he₂_lt ((le_max_right _ _).trans hk_ge_Kthr)
    calc (n₂ : ℝ) ≤ 16 * (k : ℝ) ^ e₂ := hn2_raw
      _ ≤ (k : ℝ) ^ (2 - ε₀' - e₂) * (k : ℝ) ^ e₂ :=
          mul_le_mul_of_nonneg_right h16_k (by positivity)
      _ = (k : ℝ) ^ (2 - ε₀') := by rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hn_ub_k : (n : ℝ) ≤ (k : ℝ) ^ (2 - ε₀') := by
    dsimp [n]; rw [Nat.cast_max]; exact max_le hn1_ub_k hn2_ub_k
  have hn_le_N : n ≤ N := by
    have hn1_N : (n₁ : ℝ) ≤ (N : ℝ) := by
      have hlt : (n₁ : ℝ) < (N : ℝ) ^ (1 / (1 + bourgainEps)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (1 + bourgainEps)) :=
        Real.one_le_rpow hN_ge1 (by positivity)
      have hexp_pos : 0 < 1 - 1 / (1 + bourgainEps) := by
        have h1 : 1 / (1 + bourgainEps) < 1 := (div_lt_one h1_pos).mpr (by linarith)
        linarith
      have h2_N : (2 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (1 + bourgainEps)) :=
        rpow_threshold_le (by norm_num) hexp_pos ((Nat.le_ceil _).trans
          (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN₂))
      calc (n₁ : ℝ) ≤ 2 * (N : ℝ) ^ (1 / (1 + bourgainEps)) := by linarith
        _ ≤ (N : ℝ) ^ (1 - 1 / (1 + bourgainEps)) * (N : ℝ) ^ (1 / (1 + bourgainEps)) :=
            mul_le_mul_of_nonneg_right h2_N (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hn2_N : (n₂ : ℝ) ≤ (N : ℝ) := by
      have hk_e2 : (k : ℝ) ^ e₂ ≤ (N : ℝ) ^ e₃ := by
        have := Real.rpow_le_rpow hk_pos.le hk_ub (div_nonneg zero_le_one hhalf_pos.le)
        rwa [← Real.rpow_mul hN_pos.le, show (1 / 2 + ε₀') * e₂ = e₃ by ring] at this
      have h16_N : (16 : ℝ) ≤ (N : ℝ) ^ (1 - e₃) :=
        rpow_threshold_le (by norm_num) he₃_lt ((Nat.le_ceil _).trans
          (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hN₂))
      calc (n₂ : ℝ) ≤ 16 * (N : ℝ) ^ e₃ :=
            hn2_raw.trans (mul_le_mul_of_nonneg_left hk_e2 (by norm_num))
        _ ≤ (N : ℝ) ^ (1 - e₃) * (N : ℝ) ^ e₃ :=
            mul_le_mul_of_nonneg_right h16_N (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    exact max_le (by exact_mod_cast hn1_N) (by exact_mod_cast hn2_N)
  have hδ_lt : (n : ℝ) ^ (-bourgainEps) < Real.sqrt 2 - 1 := by
    have hinv : (n : ℝ) ^ (-bourgainEps) ≤ 1 / 3 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
      exact inv_anti₀ (by norm_num) h3_le_nε
    have hsqrt2 : (1 / 3 : ℝ) < Real.sqrt 2 - 1 := by
      have : (4 / 3 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact lt_of_le_of_lt hinv hsqrt2
  obtain ⟨hcrip, hrrip⟩ := hn₀ hn_ge_n0 hn_le_N hN_le_npow
  exact ⟨n, (n : ℝ) ^ (-bourgainEps), by omega, hn_le_N, hn_ub_k, hδ_lt,
    hcrip.mono hk_le_floor le_rfl, hrrip.mono hk_le_floor le_rfl⟩

/-- Concrete non-vacuity witness verifying `[Nontrivial (Matrix (Fin 5) (Fin 5) ℂ)]`,
`largestPrimeLe 5 = 5`, `0 < bourgainEps`, and unit-norm columns of `bourgainRIPMatrix 5 2`. -/
theorem chirpConstruction_witness :
    Nontrivial (Matrix (Fin 5) (Fin 5) ℂ) ∧
      largestPrimeLe 5 = 5 ∧
      0 < bourgainEps ∧
      (bourgainRIPMatrix 5 2).IsUnitNormCols := by
  have hp5 : largestPrimeLe 5 = 5 := by decide
  obtain ⟨hunit, _, _⟩ :=
    padChirpMatrix_inner_and_norm (n := 5) (m := bourgainM) (N := 2) (by omega)
  exact ⟨inferInstance, hp5, bourgainEps_pos.1, hunit⟩

end ExplicitChirpRIPMatrix

end FlatExponentialSum
