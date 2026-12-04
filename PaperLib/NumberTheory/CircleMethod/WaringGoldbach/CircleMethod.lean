module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic
public import PaperLib.NumberTheory.Analytic.WeylSum.SingularSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.NumberTheory.Analytic.WeylSum.CompleteModSum
import PaperLib.NumberTheory.Analytic.WeylSum.Differencing
import PaperLib.NumberTheory.Analytic.WeylSum.MajorArc
import PaperLib.NumberTheory.Analytic.WeylSum.SingularIntegral
import PaperLib.NumberTheory.Analytic.WeylSum.WaringSingularSeries
import PaperLib.NumberTheory.CircleMethod.WaringGoldbach.HuaLemma

/-!
# Hardy–Littlewood Circle Method: Waring's Asymptotic Formula and Positivity

This module proves the Hardy–Littlewood circle-method asymptotic formula for Waring's problem with
$s \ge 2^k + 1$ summands (`PaperLib.CircleMethod.exists_waring_asymptotic`) and deduces its
positivity corollary `PaperLib.CircleMethod.exists_waring_large_pos` under standard Lean axioms.

## Main declarations

- `PaperLib.CircleMethod.exists_waring_asymptotic`: Hardy–Littlewood asymptotic formula
  $\bigl|R_{s,k}(N) - \frac{\Gamma(1 + 1/k)^s}{\Gamma(s/k)} \mathrm{Re}(\mathfrak{S}_{s,k}(N))
  N^{s/k - 1}\bigr| \le C N^{s/k - 1 - \delta}$ for all $k \ge 2$, $s \ge 2^k + 1$, and $N \ge 1$.
- `PaperLib.CircleMethod.exists_waring_large_pos`: every sufficiently large $N$ has
  $R_{s,k}(N) > 0$ for $k \ge 2$ and $s \ge 2^k + 1$.
- `PaperLib.CircleMethod.waringRepCount_five_two_five_pos`,
  `PaperLib.CircleMethod.waringRepCount_five_two_four_eq_zero`:
  non-vacuity and sharpness witnesses for $s = 5$, $k = 2$.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Truncated representation count and algebraic helpers -/

private lemma waringRepCount_eq_trunc_of_floor {s k N : ℕ} (hk : 1 ≤ k) :
    waringRepCount s k N = waringRepCountTrunc s k N ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ := by
  set P : ℕ := ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlt_real : (N : ℝ) ^ (1 / (k : ℝ)) < ((P + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hlt_rpow : (N : ℝ) < (((P + 1 : ℕ) : ℝ) ^ k) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _) hlt_real hk_pos
    rw [← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  have hNP1 : N < (P + 1) ^ k := by exact_mod_cast hlt_rpow
  have hset : {x : Fin s → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ k = N} =
      ↑((Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 P).filter fun x ↦ ∑ i, x i ^ k = N) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_Icc]
    refine ⟨fun ⟨hx1, hsum⟩ ↦ ⟨fun i ↦ ⟨hx1 i, ?_⟩, hsum⟩,
      fun ⟨hx, hsum⟩ ↦ ⟨fun i ↦ (hx i).1, hsum⟩⟩
    have hle_N : x i ^ k ≤ N := by
      have hsingle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x j ^ k)) (Finset.mem_univ i)
      omega
    have hlt_pow : x i ^ k < (P + 1) ^ k := hle_N.trans_lt hNP1
    have hlt_nat : x i < P + 1 := by
      by_contra! hge
      exact absurd (Nat.pow_le_pow_left hge k) (not_le.mpr hlt_pow)
    omega
  rw [waringRepCount_def, waringRepCountTrunc_def, hset, Set.ncard_coe_finset]

private lemma nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

private lemma two_mul_add_one_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k + 1 ≤ 2 ^ k + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 1 with rfl | hk1
    · norm_num
    · have ih' := ih (by omega)
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega

private lemma norm_pow_sub_pow_le {z w : ℂ} {M : ℝ} (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M)
    (s : ℕ) : ‖z ^ s - w ^ s‖ ≤ (s : ℝ) * M ^ (s - 1) * ‖z - w‖ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · have hid : z ^ (s + 1) - w ^ (s + 1) = z ^ s * (z - w) + (z ^ s - w ^ s) * w := by ring
      rw [hid]
      have hz_pow : ‖z ^ s‖ ≤ M ^ s :=
        (norm_pow_le z s).trans (pow_le_pow_left₀ (norm_nonneg _) hz s)
      have h1 : ‖z ^ s * (z - w)‖ ≤ M ^ s * ‖z - w‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hz_pow (norm_nonneg _)
      have h2 : ‖(z ^ s - w ^ s) * w‖ ≤ (s : ℝ) * M ^ s * ‖z - w‖ := by
        rw [norm_mul]
        calc ‖z ^ s - w ^ s‖ * ‖w‖
            ≤ ((s : ℝ) * M ^ (s - 1) * ‖z - w‖) * M :=
              mul_le_mul ih hw (norm_nonneg _) (by positivity)
          _ = (s : ℝ) * (M ^ (s - 1) * M) * ‖z - w‖ := by ring
          _ = (s : ℝ) * M ^ s * ‖z - w‖ := by
              rw [← pow_succ, show s - 1 + 1 = s by omega]
      calc ‖z ^ s * (z - w) + (z ^ s - w ^ s) * w‖
          ≤ ‖z ^ s * (z - w)‖ + ‖(z ^ s - w ^ s) * w‖ := norm_add_le _ _
        _ ≤ M ^ s * ‖z - w‖ + (s : ℝ) * M ^ s * ‖z - w‖ := add_le_add h1 h2
        _ = ((s + 1 : ℕ) : ℝ) * M ^ s * ‖z - w‖ := by push_cast; ring

/-! ### Minor-arc and major-arc estimates for Waring's problem -/

private lemma waring_param_bounds {k P : ℕ} (hk : 2 ≤ k) (hP32 : 32 ≤ P) :
    let Q : ℕ := ⌊(P : ℝ) ^ (1 / 5 : ℝ)⌋₊
    let K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 5)
    1 ≤ Q ∧ (P : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ (P : ℝ) ^ (1 / 5 : ℝ) ∧
      2 * (Q : ℝ) < K ∧ 2 < K := by
  intro Q K
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP32_r : (32 : ℝ) ≤ P := by exact_mod_cast hP32
  have h2_le_P15 : (2 : ℝ) ≤ (P : ℝ) ^ (1 / 5 : ℝ) := by
    have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ P := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul zero_le_two]; norm_num
      _ ≤ (P : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hQ2 : 2 ≤ Q := Nat.le_floor h2_le_P15
  have hQ1 : 1 ≤ Q := by omega
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hQ_ge : (P : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((P : ℝ) ^ (1 / 5 : ℝ))
    linarith
  have h2Q_lt_K : 2 * (Q : ℝ) < K := by
    have hP15_lt : 2 * (P : ℝ) ^ (1 / 5 : ℝ) < (P : ℝ) ^ ((k : ℝ) - 1 / 5) := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : (P : ℝ) ^ (1 / 5 : ℝ) * 2 < (P : ℝ) ^ (1 / 5 : ℝ) * (P : ℝ) ^ (8 / 5 : ℝ) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        have hP1 : (1 : ℝ) ≤ P := by linarith
        have hP2_lt : (2 : ℝ) < P := by linarith
        calc (2 : ℝ) < P := hP2_lt
          _ = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (P : ℝ) ^ (8 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      calc 2 * (P : ℝ) ^ (1 / 5 : ℝ) = (P : ℝ) ^ (1 / 5 : ℝ) * 2 := by ring
        _ < (P : ℝ) ^ (1 / 5 : ℝ) * (P : ℝ) ^ (8 / 5 : ℝ) := h1
        _ = (P : ℝ) ^ (9 / 5 : ℝ) := by rw [← Real.rpow_add hP_pos]; norm_num
        _ ≤ (P : ℝ) ^ ((k : ℝ) - 1 / 5) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hK2 : 2 < K := by
    have hQ1_r : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    linarith
  exact ⟨hQ1, hQ_ge, hQ_le, h2Q_lt_K, hK2⟩

private lemma waring_minorArc_bound {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ^ k + 1 ≤ s) :
    ∃ C > 0, ∀ N : ℕ, 32 ≤ ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ →
      let P : ℕ := ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
      let Q : ℕ := ⌊(P : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 5)
      ‖∫ α in minorArcs Q K, weylSum k P α ^ s * stdExp (-(α * N))‖ ≤
        C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - (1 / 20 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ))) := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hs1 : 1 ≤ s := by omega
  have h2k_le_s : 2 ^ k ≤ s := by omega
  set θ : ℝ := (2 : ℝ) ^ (1 - (k : ℝ))
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ_le1 : θ ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_zero 2)
  set ε₁ : ℝ := (1 / 10 : ℝ) * θ
  set ε₂ : ℝ := (1 / 20 : ℝ) * θ
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  obtain ⟨C_w, hC_w_pos, hweyl, _⟩ := exists_weyl_inequality hk hε₁_pos
  obtain ⟨C_h, hC_h_pos, hhua⟩ := exists_hua_inequality hk hε₂_pos
  set C : ℝ := (4 * C_w) ^ (s - 2 ^ k) * C_h
  refine ⟨C, by positivity, fun N hP32 ↦ ?_⟩
  intro P Q K
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP1
  have hP1_r : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP1
  obtain ⟨hQ1, hQ_ge, _, h2QK, _⟩ := waring_param_bounds hk hP32
  have hsup : ∀ α ∈ minorArcs Q K, ‖weylSum k P α‖ ≤ (4 * C_w) * (P : ℝ) ^ (1 - ε₁) := by
    intro α hα
    obtain ⟨q, a, hcop, hQq, hqK, hα_bd⟩ := exists_rat_approx_of_mem_minorArcs hQ1 h2QK hα
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hα_sq : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
      refine hα_bd.trans (one_div_le_one_div_of_le (by positivity) ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hqK hq_pos.le
    have hbd := hweyl P q a α hP1 hq1 hcop hα_sq
    have hq_inv : (q : ℝ)⁻¹ ≤ 2 * (P : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have h1 : (P : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ q := hQ_ge.trans (by exact_mod_cast hQq.le)
      calc (q : ℝ)⁻¹ ≤ ((P : ℝ) ^ (1 / 5 : ℝ) / 2)⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = 2 * (P : ℝ) ^ (-(1 / 5 : ℝ)) := by
            rw [inv_div, Real.rpow_neg hP_pos.le]; ring
    have hP_inv : (P : ℝ)⁻¹ ≤ (P : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [← Real.rpow_neg_one (P : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hP1_r (by norm_num)
    have hq_Pk : (q : ℝ) / (P : ℝ) ^ k ≤ (P : ℝ) ^ (-(1 / 5 : ℝ)) := by
      calc (q : ℝ) / (P : ℝ) ^ k ≤ K / (P : ℝ) ^ k :=
            div_le_div_of_nonneg_right hqK (by positivity)
        _ = (P : ℝ) ^ (-(1 / 5 : ℝ)) := by
            dsimp [K]
            rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_sub hP_pos]
            congr 1; ring
    have hW : (q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k ≤ 4 * (P : ℝ) ^ (-(1 / 5 : ℝ)) := by
      linarith
    have hW_pow : ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ ≤
        4 * (P : ℝ) ^ (-(2 * ε₁)) := by
      calc ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ
          ≤ (4 * (P : ℝ) ^ (-(1 / 5 : ℝ))) ^ θ :=
            Real.rpow_le_rpow (by positivity) hW hθ_pos.le
        _ = (4 : ℝ) ^ θ * ((P : ℝ) ^ (-(1 / 5 : ℝ))) ^ θ :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 * (P : ℝ) ^ (-(2 * ε₁)) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
            · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_le1).trans_eq
                (Real.rpow_one 4)
            · rw [← Real.rpow_mul hP_pos.le]; apply le_of_eq; congr 1; dsimp [ε₁]; ring
    calc ‖weylSum k P α‖
        ≤ C_w * (P : ℝ) ^ (1 + ε₁) *
            ((q : ℝ)⁻¹ + (P : ℝ)⁻¹ + (q : ℝ) / (P : ℝ) ^ k) ^ θ := hbd
      _ ≤ C_w * (P : ℝ) ^ (1 + ε₁) * (4 * (P : ℝ) ^ (-(2 * ε₁))) :=
          mul_le_mul_of_nonneg_left hW_pow (by positivity)
      _ = (4 * C_w) * ((P : ℝ) ^ (1 + ε₁) * (P : ℝ) ^ (-(2 * ε₁))) := by ring
      _ = (4 * C_w) * (P : ℝ) ^ (1 - ε₁) := by
          rw [← Real.rpow_add hP_pos]; congr 2; ring
  have hg_cont : Continuous fun α : ℝ ↦ weylSum k P α ^ s * stdExp (-(α * N)) :=
    ((continuous_weylSum k P).pow s).mul (by fun_prop)
  have h2k_int : MeasureTheory.IntegrableOn (fun α : ℝ ↦ ‖weylSum k P α‖ ^ (2 ^ k)) (Set.Ico 0 1) :=
    (((continuous_weylSum k P).norm.pow (2 ^ k)).continuousOn.integrableOn_Icc).mono_set
      Set.Ico_subset_Icc_self
  have hs_split : s - 2 ^ k + 2 ^ k = s := Nat.sub_add_cancel h2k_le_s
  have hexp_le : ((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁) + (((2 ^ k - k : ℕ) : ℝ) + ε₂) ≤
      (s : ℝ) - (k : ℝ) - ε₂ := by
    have h1 : (1 : ℝ) ≤ ((s - 2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 2 ^ k)
    have hsub1 : ((s - 2 ^ k : ℕ) : ℝ) = (s : ℝ) - ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2k_le_s]
    have hsub2 : ((2 ^ k - k : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (nat_le_two_pow k)]
    have heps : ε₂ = ε₁ - ε₂ := by dsimp [ε₁, ε₂]; ring
    nlinarith
  calc ‖∫ α in minorArcs Q K, weylSum k P α ^ s * stdExp (-(α * N))‖
      ≤ ∫ α in minorArcs Q K, ‖weylSum k P α ^ s * stdExp (-(α * N))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorArcs Q K,
          ((4 * C_w) ^ (s - 2 ^ k) * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁))) *
            ‖weylSum k P α‖ ^ (2 ^ k) :=
        MeasureTheory.setIntegral_mono_on
          (hg_cont.norm.continuousOn.integrableOn_Icc.mono_set
            ((minorArcs_subset_Ico Q K).trans Set.Ico_subset_Icc_self))
          ((h2k_int.mono_set (minorArcs_subset_Ico Q K)).const_mul _)
          (measurableSet_minorArcs Q K) fun α hα ↦ by
            rw [norm_mul, norm_pow, norm_stdExp, mul_one]
            conv_lhs => rw [← hs_split, pow_add]
            have hpow_bd : ‖weylSum k P α‖ ^ (s - 2 ^ k) ≤
                (4 * C_w) ^ (s - 2 ^ k) * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁)) := by
              calc ‖weylSum k P α‖ ^ (s - 2 ^ k)
                  ≤ ((4 * C_w) * (P : ℝ) ^ (1 - ε₁)) ^ (s - 2 ^ k) :=
                    pow_le_pow_left₀ (norm_nonneg _) (hsup α hα) _
                _ = (4 * C_w) ^ (s - 2 ^ k) * ((P : ℝ) ^ (1 - ε₁)) ^ (s - 2 ^ k) := by rw [mul_pow]
                _ = (4 * C_w) ^ (s - 2 ^ k) * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁)) := by
                    rw [← Real.rpow_natCast ((P : ℝ) ^ (1 - ε₁)), ← Real.rpow_mul hP_pos.le,
                      mul_comm (1 - ε₁)]
            exact mul_le_mul_of_nonneg_right hpow_bd (pow_nonneg (norm_nonneg _) _)
    _ = ((4 * C_w) ^ (s - 2 ^ k) * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁))) *
          ∫ α in minorArcs Q K, ‖weylSum k P α‖ ^ (2 ^ k) := MeasureTheory.integral_const_mul _ _
    _ ≤ ((4 * C_w) ^ (s - 2 ^ k) * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁))) *
          ∫ α in (0 : ℝ)..1, ‖weylSum k P α‖ ^ (2 ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [intervalIntegral.integral_of_le zero_le_one,
          ← MeasureTheory.integral_Ico_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set h2k_int
          (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
          (Filter.Eventually.of_forall (minorArcs_subset_Ico Q K))
    _ ≤ ((4 * C_w) ^ (s - 2 ^ k) * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁))) *
          (C_h * (P : ℝ) ^ (((2 ^ k - k : ℕ) : ℝ) + ε₂)) :=
        mul_le_mul_of_nonneg_left (hhua P hP1) (by positivity)
    _ = C * ((P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁)) *
          (P : ℝ) ^ (((2 ^ k - k : ℕ) : ℝ) + ε₂)) := by dsimp [C]; ring
    _ = C * (P : ℝ) ^ (((s - 2 ^ k : ℕ) : ℝ) * (1 - ε₁) + (((2 ^ k - k : ℕ) : ℝ) + ε₂)) := by
        rw [← Real.rpow_add hP_pos]
    _ ≤ C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - ε₂) := by gcongr

private lemma waring_majorArc_approx_bound {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ^ k + 1 ≤ s) :
    ∃ C > 0, ∀ N : ℕ, 32 ≤ ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ →
      let P : ℕ := ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
      let Q : ℕ := ⌊(P : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 5)
      ‖(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylSum k P ((a : ℝ) / q + β) ^ s * stdExp (-(((a : ℝ) / q + β) * N))) -
        (∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylOscIntegral k P β ^ s * stdExp (-(β * N)))‖ ≤
        C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - 2 / 5) := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  set C : ℝ := 2 * (s : ℝ) * (2 + 2 * Real.pi * (k : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun N hP32 ↦ ?_⟩
  intro P Q K
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP1
  obtain ⟨_, _, hQ_le, _, hK2⟩ := waring_param_bounds hk hP32
  have hK_pos : 0 < K := by positivity
  have hMapprox_eq :
      (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          (gaussPowerSum k q a * weylOscIntegral k P β) ^ s * stdExp (-(((a : ℝ) / q + β) * N))) =
      ∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
        ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
          weylOscIntegral k P β ^ s * stdExp (-(β * N)) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [genWaringRamanujanSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    simp only [Nat.cast_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hexp : stdExp (-(((a : ℝ) / q + β) * N)) =
        stdExp (-((N : ℝ) * a / q)) * stdExp (-(β * N)) := by
      rw [← stdExp_add]; congr 1; ring
    rw [hexp, mul_pow]
    ring
  rw [← hMapprox_eq, ← Finset.sum_sub_distrib]
  set Cstep : ℝ :=
    (s : ℝ) * (P : ℝ) ^ (s - 1) * ((2 + 2 * Real.pi * (k : ℝ)) * (P : ℝ) ^ (1 / 5 : ℝ))
  calc ‖∑ q ∈ Finset.Icc 1 Q, _‖
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          Cstep * (2 / ((q : ℝ) * K)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
        have hqQ : (q : ℝ) ≤ (P : ℝ) ^ (1 / 5 : ℝ) :=
          (by exact_mod_cast (Finset.mem_Icc.mp hq).2 : (q : ℝ) ≤ Q).trans hQ_le
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        have hc1 : Continuous (fun β : ℝ ↦ weylSum k P ((a : ℝ) / q + β) ^ s *
            stdExp (-(((a : ℝ) / q + β) * N))) :=
          (((continuous_weylSum k P).comp (continuous_const.add continuous_id)).pow s).mul
            (by fun_prop)
        have hc2 : Continuous (fun β : ℝ ↦ (gaussPowerSum k q a * weylOscIntegral k P β) ^ s *
            stdExp (-(((a : ℝ) / q + β) * N))) := by
          have hosc : Continuous (fun β : ℝ ↦ weylOscIntegral k P β) := by
            simp_rw [← weylOscIntegralReal_natCast]
            exact continuous_weylOscIntegralReal k P
          exact ((continuous_const.mul hosc).pow s).mul (by fun_prop)
        rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
          Cstep) fun β hβ ↦ ?_).trans_eq
          (by rw [show 1 / ((q : ℝ) * K) - -(1 / ((q : ℝ) * K)) = 2 / ((q : ℝ) * K) by ring,
            abs_of_nonneg (by positivity)])
        have hqK_pos : 0 < 1 / ((q : ℝ) * K) := by positivity
        rw [Set.uIoc_of_le (by linarith)] at hβ
        have hβ_abs : |β| ≤ 1 / ((q : ℝ) * K) := abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
        set z : ℂ := weylSum k P ((a : ℝ) / q + β)
        set w : ℂ := gaussPowerSum k q a * weylOscIntegral k P β
        have hz : ‖z‖ ≤ P := norm_weylSum_le k P _
        have hw : ‖w‖ ≤ P := by
          dsimp [w]; rw [norm_mul, ← weylOscIntegralReal_natCast]
          calc ‖gaussPowerSum k q a‖ * ‖weylOscIntegralReal k P β‖
              ≤ 1 * (P : ℝ) := mul_le_mul (norm_gaussPowerSum_le_one k q a)
                (norm_weylOscIntegralReal_le_self (Nat.cast_nonneg P) β) (norm_nonneg _) zero_le_one
            _ = P := one_mul _
        have hzw : ‖z - w‖ ≤ (2 + 2 * Real.pi * (k : ℝ)) * (P : ℝ) ^ (1 / 5 : ℝ) := by
          have hma := norm_weylSum_sub_major_approx_le (k := k) (P := P) hq1 (a : ℤ) β
          rw [← gaussPowerSum_def] at hma
          have hqβP : (q : ℝ) * |β| * (P : ℝ) ^ k ≤ (P : ℝ) ^ (1 / 5 : ℝ) := by
            calc (q : ℝ) * |β| * (P : ℝ) ^ k
                ≤ (q : ℝ) * (1 / ((q : ℝ) * K)) * (P : ℝ) ^ k :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_abs hq_pos.le)
                    (by positivity)
              _ = (P : ℝ) ^ k / K := by field_simp [hq_pos.ne']
              _ = (P : ℝ) ^ (1 / 5 : ℝ) := by
                  dsimp [K]; rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_sub hP_pos]
                  congr 1; ring
          calc ‖z - w‖
              ≤ (q : ℝ) * (2 + 2 * Real.pi * (k : ℝ) * |β| * (P : ℝ) ^ k) := hma
            _ = 2 * (q : ℝ) + 2 * Real.pi * (k : ℝ) * ((q : ℝ) * |β| * (P : ℝ) ^ k) := by ring
            _ ≤ 2 * (P : ℝ) ^ (1 / 5 : ℝ) + 2 * Real.pi * (k : ℝ) * (P : ℝ) ^ (1 / 5 : ℝ) := by
                gcongr
            _ = (2 + 2 * Real.pi * (k : ℝ)) * (P : ℝ) ^ (1 / 5 : ℝ) := by ring
        rw [← sub_mul, norm_mul, norm_stdExp, mul_one]
        have hnonneg : (0 : ℝ) ≤ (s : ℝ) * (P : ℝ) ^ (s - 1) := by positivity
        exact (norm_pow_sub_pow_le (Nat.cast_nonneg P) hz hw s).trans
          ((mul_le_mul_of_nonneg_left hzw hnonneg).trans_eq (by dsimp [Cstep]))
    _ ≤ (Q : ℝ) * (Cstep * (2 / K)) := by
        calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * (Cstep * (2 / ((q : ℝ) * K))) :=
              Finset.sum_le_sum fun q _ ↦ by
                rw [Finset.sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
          _ = ∑ _q ∈ Finset.Icc 1 Q, Cstep * (2 / K) := Finset.sum_congr rfl fun q hq ↦ by
              have hq0 : (q : ℝ) ≠ 0 := by
                exact_mod_cast (by have := (Finset.mem_Icc.mp hq).1; omega : q ≠ 0)
              calc (q : ℝ) * (Cstep * (2 / ((q : ℝ) * K)))
                  = Cstep * (((q : ℝ) * 2) / ((q : ℝ) * K)) := by ring
                _ = Cstep * (2 / K) := by rw [mul_div_mul_left _ _ hq0]
          _ = _ := by simp
    _ ≤ C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - 2 / 5) := by
        have hQK : (Q : ℝ) * (2 / K) ≤ 2 * (P : ℝ) ^ (2 / 5 - (k : ℝ)) := by
          calc (Q : ℝ) * (2 / K)
              ≤ (P : ℝ) ^ (1 / 5 : ℝ) * (2 / (P : ℝ) ^ ((k : ℝ) - 1 / 5)) :=
                mul_le_mul hQ_le le_rfl (by positivity) (by positivity)
            _ = 2 * ((P : ℝ) ^ (1 / 5 : ℝ) / (P : ℝ) ^ ((k : ℝ) - 1 / 5)) := by ring
            _ = 2 * (P : ℝ) ^ (2 / 5 - (k : ℝ)) := by
                rw [← Real.rpow_sub hP_pos]; congr 2; ring
        have hCstep_eq : Cstep = (s : ℝ) * (2 + 2 * Real.pi * (k : ℝ)) *
            (P : ℝ) ^ ((s : ℝ) - 1 + 1 / 5) := by
          dsimp [Cstep]
          have hs1_r : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs1
          rw [← Real.rpow_natCast (P : ℝ) (s - 1), Nat.cast_sub hs1, Nat.cast_one]
          calc (s : ℝ) * (P : ℝ) ^ ((s : ℝ) - 1) *
                ((2 + 2 * Real.pi * (k : ℝ)) * (P : ℝ) ^ (1 / 5 : ℝ))
              = (s : ℝ) * (2 + 2 * Real.pi * (k : ℝ)) *
                  ((P : ℝ) ^ ((s : ℝ) - 1) * (P : ℝ) ^ (1 / 5 : ℝ)) := by ring
            _ = _ := by rw [← Real.rpow_add hP_pos]
        calc (Q : ℝ) * (Cstep * (2 / K)) = Cstep * ((Q : ℝ) * (2 / K)) := by ring
          _ ≤ Cstep * (2 * (P : ℝ) ^ (2 / 5 - (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hQK (by dsimp [Cstep]; positivity)
          _ = C * ((P : ℝ) ^ ((s : ℝ) - 1 + 1 / 5) * (P : ℝ) ^ (2 / 5 - (k : ℝ))) := by
              rw [hCstep_eq]; dsimp [C]; ring
          _ = C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - 2 / 5) := by
              rw [← Real.rpow_add hP_pos]; congr 2; ring

private lemma intervalIntegral_sub_eq_tail {f : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hf : MeasureTheory.Integrable f) :
    (∫ β : ℝ, f β) - (∫ β in (-T)..T, f β) = ∫ β in {β : ℝ | T < |β|}, f β := by
  have heq_norm : {β : ℝ | T < |β|} = {β : ℝ | T < ‖β‖} := by simp only [Real.norm_eq_abs]
  have hcompl : {β : ℝ | T < ‖β‖}ᶜ = Set.Icc (-T) T := by
    ext β; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.norm_eq_abs, not_lt,
      Set.mem_Icc, abs_le]
  have hadd := MeasureTheory.integral_add_compl
    (measurableSet_lt (measurable_const : Measurable fun _ : ℝ ↦ T) measurable_norm) hf
  rw [hcompl, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hadd
  rw [heq_norm, ← hadd, add_sub_cancel_right]

private lemma waring_majorArc_tail_bound {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ^ k + 1 ≤ s) :
    ∃ C > 0, ∀ N : ℕ, 32 ≤ ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊ →
      let P : ℕ := ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
      let Q : ℕ := ⌊(P : ℝ) ^ (1 / 5 : ℝ)⌋₊
      let K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 5)
      ‖(∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylOscIntegral k P β ^ s * stdExp (-(β * N))) -
        (∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N) *
          ∫ β : ℝ, weylOscIntegral k P β ^ s * stdExp (-(β * N))‖ ≤
        C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - 1 / (10 * (k : ℝ))) := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk_pos : (0 : ℝ) < k := by positivity
  have hks_le : k + 1 ≤ s := by
    have := two_mul_add_one_le_two_pow hk
    omega
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  set ε_g : ℝ := 1 / (2 * (k : ℝ) * (s : ℝ))
  have hε_g_pos : 0 < ε_g := by positivity
  obtain ⟨C_g, hC_g_pos, hgauss⟩ := exists_norm_gaussPowerSum_le hk hε_g_pos
  set C_tail : ℝ := 2 * (2 : ℝ) ^ s / ((s : ℝ) / (k : ℝ) - 1)
  have hsk_gt2 : (2 : ℝ) + 1 / (k : ℝ) ≤ (s : ℝ) / (k : ℝ) := by
    have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ (s : ℝ) :=
      Nat.cast_le.mpr ((two_mul_add_one_le_two_pow hk).trans hs)
    rw [le_div_iff₀ hk_pos]
    calc (2 + 1 / (k : ℝ)) * (k : ℝ) = 2 * (k : ℝ) + 1 := by field_simp [hk_pos.ne']
      _ ≤ (s : ℝ) := by push_cast at h1; exact h1
  have hC_tail_pos : 0 < C_tail := by
    dsimp [C_tail]
    have hsub : 0 < (s : ℝ) / (k : ℝ) - 1 := by linarith [one_div_pos.mpr hk_pos]
    positivity
  set C : ℝ := C_g ^ s * C_tail
  refine ⟨C, by positivity, fun N hP32 ↦ ?_⟩
  intro P Q K
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr hP1
  have hP1_r : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP1
  obtain ⟨hQ1, _, hQ_le, _, hK2⟩ := waring_param_bounds hk hP32
  have hK_pos : 0 < K := by positivity
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hint_glob : MeasureTheory.Integrable
      (fun β : ℝ ↦ weylOscIntegral k P β ^ s * stdExp (-(β * N))) := by
    simp_rw [← weylOscIntegralReal_natCast]
    exact integrable_weylOscIntegralReal_pow_mul_stdExp hk hks_le (Nat.cast_nonneg P) N
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      ‖genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
        ((∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylOscIntegral k P β ^ s * stdExp (-(β * N))) -
          ∫ β : ℝ, weylOscIntegral k P β ^ s * stdExp (-(β * N)))‖ ≤
        (C_g ^ s * C_tail) * (q : ℝ) ^ ((s : ℝ) * ε_g) * K ^ ((s : ℝ) / (k : ℝ) - 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hram : ‖genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N‖ ≤
        C_g ^ s * (q : ℝ) ^ (1 - (s : ℝ) / (k : ℝ) + (s : ℝ) * ε_g) := by
      rw [genWaringRamanujanSum_def]
      calc ‖∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), _‖
          ≤ ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
              (C_g * (q : ℝ) ^ (ε_g - 1 / (k : ℝ))) ^ s := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
            have hcop : IsCoprime (a : ℤ) (q : ℤ) :=
              Nat.isCoprime_iff_coprime.mpr (Finset.mem_filter.mp ha).2
            rw [norm_mul, norm_stdExp, mul_one, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, norm_pow]
            simp only [Nat.cast_one, one_mul]
            exact pow_le_pow_left₀ (norm_nonneg _) (hgauss q a hq1 hcop) s
        _ ≤ (q : ℝ) * (C_g * (q : ℝ) ^ (ε_g - 1 / (k : ℝ))) ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
        _ = C_g ^ s * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ ((s : ℝ) * (ε_g - 1 / (k : ℝ)))) := by
            rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le,
              Real.rpow_one, mul_comm (ε_g - 1 / (k : ℝ)) (s : ℝ)]; ring
        _ = C_g ^ s * (q : ℝ) ^ (1 - (s : ℝ) / (k : ℝ) + (s : ℝ) * ε_g) := by
            rw [← Real.rpow_add hq_pos]; congr 2; ring
    have htail_int : ‖(∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylOscIntegral k P β ^ s * stdExp (-(β * N))) -
          ∫ β : ℝ, weylOscIntegral k P β ^ s * stdExp (-(β * N))‖ ≤
        C_tail * (q : ℝ) ^ ((s : ℝ) / (k : ℝ) - 1) * K ^ ((s : ℝ) / (k : ℝ) - 1) := by
      rw [norm_sub_rev, intervalIntegral_sub_eq_tail (by positivity) hint_glob]
      have htb := norm_setIntegral_weylOscIntegralReal_pow_tail_le hk hks_le
        (R := (P : ℝ)) (T := 1 / ((q : ℝ) * K)) (Nat.cast_nonneg P) (by positivity) N
      simp_rw [weylOscIntegralReal_natCast] at htb
      refine htb.trans_eq ?_
      dsimp [C_tail]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show -(1 - (s : ℝ) / (k : ℝ)) = (s : ℝ) / (k : ℝ) - 1 by ring,
        Real.mul_rpow hq_pos.le hK_pos.le]
      ring
    rw [norm_mul]
    calc ‖genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N‖ * _
        ≤ (C_g ^ s * (q : ℝ) ^ (1 - (s : ℝ) / (k : ℝ) + (s : ℝ) * ε_g)) *
            (C_tail * (q : ℝ) ^ ((s : ℝ) / (k : ℝ) - 1) * K ^ ((s : ℝ) / (k : ℝ) - 1)) :=
          mul_le_mul hram htail_int (norm_nonneg _) (by positivity)
      _ = (C_g ^ s * C_tail) *
            ((q : ℝ) ^ (1 - (s : ℝ) / (k : ℝ) +
              (s : ℝ) * ε_g) * (q : ℝ) ^ ((s : ℝ) / (k : ℝ) - 1)) *
            K ^ ((s : ℝ) / (k : ℝ) - 1) := by ring
      _ = (C_g ^ s * C_tail) * (q : ℝ) ^ ((s : ℝ) * ε_g) * K ^ ((s : ℝ) / (k : ℝ) - 1) := by
          rw [← Real.rpow_add hq_pos]; congr 3; ring
  have hQ_sum : ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ ((s : ℝ) * ε_g) ≤
      (P : ℝ) ^ ((1 + (s : ℝ) * ε_g) / 5) := by
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
    calc ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ ((s : ℝ) * ε_g)
        ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) ^ ((s : ℝ) * ε_g) := Finset.sum_le_sum fun q hq ↦
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hq).2)
            (by positivity)
      _ = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ ((s : ℝ) * ε_g) := by simp [Real.rpow_one]
      _ = (Q : ℝ) ^ (1 + (s : ℝ) * ε_g) := (Real.rpow_add hQ_pos _ _).symm
      _ ≤ ((P : ℝ) ^ (1 / 5 : ℝ)) ^ (1 + (s : ℝ) * ε_g) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by positivity)
      _ = (P : ℝ) ^ ((1 + (s : ℝ) * ε_g) / 5) := by
          rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
  have hexp_le : ((k : ℝ) - 1 / 5) * ((s : ℝ) / (k : ℝ) - 1) + (1 + (s : ℝ) * ε_g) / 5 ≤
      (s : ℝ) - (k : ℝ) - 1 / (10 * (k : ℝ)) := by
    have hsε : (s : ℝ) * ε_g = 1 / (2 * (k : ℝ)) := by
      dsimp [ε_g]; field_simp [hs_pos.ne', hk_pos.ne']
    have hdiv : (k : ℝ) * ((s : ℝ) / (k : ℝ) - 1) = (s : ℝ) - (k : ℝ) := by
      field_simp [hk_pos.ne']
    have hsk_ge2 : (2 : ℝ) ≤ (s : ℝ) / (k : ℝ) := by linarith [one_div_pos.mpr hk_pos]
    have hhalf_eq : 1 / (2 * (k : ℝ)) = (1 / 2 : ℝ) * (1 / (k : ℝ)) := by ring
    have htenth_eq : 1 / (10 * (k : ℝ)) = (1 / 10 : ℝ) * (1 / (k : ℝ)) := by ring
    rw [hsε, hhalf_eq, htenth_eq]
    nlinarith [one_div_pos.mpr hk_pos]
  calc ‖∑ q ∈ Finset.Icc 1 Q, _‖
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ‖genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
            ((∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
                weylOscIntegral k P β ^ s * stdExp (-(β * N))) -
              ∫ β : ℝ, weylOscIntegral k P β ^ s * stdExp (-(β * N)))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [mul_sub]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
          (C_g ^ s * C_tail) * (q : ℝ) ^ ((s : ℝ) * ε_g) * K ^ ((s : ℝ) / (k : ℝ) - 1) :=
        Finset.sum_le_sum hterm
    _ = (C_g ^ s * C_tail) * K ^ ((s : ℝ) / (k : ℝ) - 1) *
          ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ ((s : ℝ) * ε_g) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (C_g ^ s * C_tail) * K ^ ((s : ℝ) / (k : ℝ) - 1) *
          (P : ℝ) ^ ((1 + (s : ℝ) * ε_g) / 5) :=
        mul_le_mul_of_nonneg_left hQ_sum (by positivity)
    _ = C * (P : ℝ) ^ (((k : ℝ) - 1 / 5) * ((s : ℝ) / (k : ℝ) - 1) + (1 + (s : ℝ) * ε_g) / 5) := by
        dsimp [C, K]; rw [← Real.rpow_mul hP_pos.le, mul_assoc, ← Real.rpow_add hP_pos]
    _ ≤ C * (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - 1 / (10 * (k : ℝ))) := by gcongr

/-! ### Hardy–Littlewood asymptotic formula and Hilbert–Waring positivity -/

/-- **Hardy–Littlewood Asymptotic Formula for Waring's Problem**: for every integer $k \ge 2$ and
$s \ge 2^k + 1$, there exist $\delta > 0$ and $C > 0$ such that for all $N \ge 1$,
$\bigl|R_{s,k}(N) - \frac{\Gamma(1 + 1/k)^s}{\Gamma(s/k)} \mathrm{Re}(\mathfrak{S}_{s,k}(N))
N^{s/k - 1}\bigr| \le C N^{s/k - 1 - \delta}$. -/
theorem exists_waring_asymptotic {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ^ k + 1 ≤ s) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |((waringRepCount s k N : ℝ) -
        (Real.Gamma (1 + 1 / (k : ℝ)) ^ s / Real.Gamma ((s : ℝ) / k) *
          (waringSingularSeries s k N).re * (N : ℝ) ^ ((s : ℝ) / k - 1)))| ≤
        C * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hks_le : k + 1 ≤ s := by
    have := two_mul_add_one_le_two_pow hk
    omega
  obtain ⟨C₁, hC₁_pos, hminor⟩ := waring_minorArc_bound hk hs
  obtain ⟨C₂, hC₂_pos, happrox⟩ := waring_majorArc_approx_bound hk hs
  obtain ⟨C₃, hC₃_pos, htail⟩ := waring_majorArc_tail_bound hk hs
  obtain ⟨C₄, hC₄_pos, hss_tail⟩ := exists_genWaringSingularSeries_tail_le hk (cMax := 1) le_rfl
  obtain ⟨A_ss, hA_ss_pos, hss_upper⟩ :=
    exists_genWaringSingularSeries_upper_bound hk (cMax := 1) le_rfl
  set δ_P : ℝ := min ((1 / 20 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)))
    (min (2 / 5 : ℝ) (min (1 / (10 * (k : ℝ))) (min (1 / 50 : ℝ) (((s - 1 : ℕ) : ℝ) / k))))
  have hδ_P_pos : 0 < δ_P := by
    have h1 : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s - 1)
    positivity
  set δ : ℝ := δ_P / (k : ℝ)
  have hδ_pos : 0 < δ := div_pos hδ_P_pos hk_pos
  set Γ_ratio : ℝ := Real.Gamma (1 + 1 / (k : ℝ)) ^ s / Real.Gamma ((s : ℝ) / k)
  have hΓ_pos : 0 < Γ_ratio := div_pos
    (pow_pos (Real.Gamma_pos_of_pos (by positivity)) s)
    (Real.Gamma_pos_of_pos (by positivity))
  set C_tr : ℝ := 2 * (s : ℝ) * (2 * (k : ℝ)) ^ (((s - 1 : ℕ) : ℝ) / k) * Γ_ratio
  set C_I : ℝ := Γ_ratio + C_tr
  set C_5 : ℝ := A_ss * C_tr * (2 : ℝ) ^ (((s - 1 : ℕ) : ℝ) / k)
  set C_large : ℝ := C₁ + C₂ + C₃ + 4 * C₄ * C_I + C_5
  have hC_large_pos : 0 < C_large := by positivity
  set N₀ : ℕ := 33 ^ k
  have hlarge : ∀ N : ℕ, N₀ ≤ N →
      |((waringRepCount s k N : ℝ) -
        (Γ_ratio * (waringSingularSeries s k N).re * (N : ℝ) ^ ((s : ℝ) / k - 1)))| ≤
        C_large * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := fun N hN ↦ by
    have hN1 : 1 ≤ N := by
      have h33 : 1 ≤ 33 ^ k := Nat.one_le_pow k 33 (by omega)
      omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1_r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
    set P : ℕ := ⌊(N : ℝ) ^ (1 / (k : ℝ))⌋₊
    set Q : ℕ := ⌊(P : ℝ) ^ (1 / 5 : ℝ)⌋₊
    set K : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 5)
    have hP33 : 33 ≤ P := Nat.le_floor (by
      have hpow : ((33 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      calc (33 : ℝ) = (((33 ^ k : ℕ) : ℝ)) ^ (1 / (k : ℝ)) := by
            push_cast; rw [← Real.rpow_natCast (33 : ℝ) k, ← Real.rpow_mul (by norm_num),
              mul_one_div_cancel hk_pos.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hpow (by positivity))
    have hP32 : 32 ≤ P := by omega
    have hP_pos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hP1_r : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
    obtain ⟨hQ1, hQ_ge, _, h2QK, _⟩ := waring_param_bounds hk hP32
    have hP_le_N : (P : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
    have hN_le_P : (N : ℝ) ^ (1 / (k : ℝ)) ≤ 2 * (P : ℝ) := by
      have h1 : (N : ℝ) ^ (1 / (k : ℝ)) < (P : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hP_pow_le : ∀ e : ℝ, 0 ≤ e → (P : ℝ) ^ e ≤ (N : ℝ) ^ (e / (k : ℝ)) := fun e he ↦ by
      calc (P : ℝ) ^ e ≤ ((N : ℝ) ^ (1 / (k : ℝ))) ^ e :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hP_le_N he
        _ = (N : ℝ) ^ (e / (k : ℝ)) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hP_exp : ∀ e₀ : ℝ, e₀ ≤ (s : ℝ) - (k : ℝ) - δ_P →
        (P : ℝ) ^ e₀ ≤ (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := fun e₀ he₀ ↦ by
      have hnn : 0 ≤ (s : ℝ) - (k : ℝ) - δ_P := by
        have hsk : (k : ℝ) + 1 ≤ s := by exact_mod_cast hks_le
        have hδ1 : δ_P ≤ 2 / 5 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      calc (P : ℝ) ^ e₀ ≤ (P : ℝ) ^ ((s : ℝ) - (k : ℝ) - δ_P) :=
            Real.rpow_le_rpow_of_exponent_le hP1_r he₀
        _ ≤ (N : ℝ) ^ (((s : ℝ) - (k : ℝ) - δ_P) / (k : ℝ)) := hP_pow_le _ hnn
        _ = (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
            congr 1; dsimp [δ]; field_simp [hk_pos.ne']
    have htrunc := waringRepCount_eq_trunc_of_floor (s := s) (N := N) (by omega : 1 ≤ k)
    have hdecomp := waringRepCountTrunc_eq_farey_decomp (s := s) (k := k) (N := N) (P := P) h2QK
    rw [← htrunc] at hdecomp
    set I_full : ℂ := ∫ β : ℝ, weylOscIntegral k P β ^ s * stdExp (-(β * N))
    set S_Q : ℂ := ∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N
    set M_main : ℂ := waringSingularSeries s k N * ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)
    have h1_N : ‖∫ α in minorArcs Q K, weylSum k P α ^ s * stdExp (-(α * N))‖ ≤
        C₁ * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
      have hmin := hminor N hP32
      have hexp1 : (s : ℝ) - (k : ℝ) - (1 / 20 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)) ≤
          (s : ℝ) - (k : ℝ) - δ_P := by
        have hle := min_le_left ((1 / 20 : ℝ) * (2 : ℝ) ^ (1 - (k : ℝ)))
          (min (2 / 5 : ℝ) (min (1 / (10 * (k : ℝ))) (min (1 / 50 : ℝ)
            (((s - 1 : ℕ) : ℝ) / k))))
        linarith
      exact hmin.trans (mul_le_mul_of_nonneg_left (hP_exp _ hexp1) hC₁_pos.le)
    have h2_N : ‖(∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylSum k P ((a : ℝ) / q + β) ^ s * stdExp (-(((a : ℝ) / q + β) * N))) -
          (∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              weylOscIntegral k P β ^ s * stdExp (-(β * N)))‖ ≤
        C₂ * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
      have hmin2 : δ_P ≤ 2 / 5 :=
        (min_le_right _ _).trans (min_le_left (2 / 5 : ℝ)
          (min (1 / (10 * (k : ℝ))) (min (1 / 50 : ℝ) (((s - 1 : ℕ) : ℝ) / k))))
      have hexp2 : (s : ℝ) - (k : ℝ) - 2 / 5 ≤ (s : ℝ) - (k : ℝ) - δ_P := by linarith
      exact (happrox N hP32).trans (mul_le_mul_of_nonneg_left (hP_exp _ hexp2) hC₂_pos.le)
    have h3_N : ‖(∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
          ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
            weylOscIntegral k P β ^ s * stdExp (-(β * N))) - S_Q * I_full‖ ≤
        C₃ * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
      have hmin_le : δ_P ≤ 1 / (10 * (k : ℝ)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hexp_le : (s : ℝ) - (k : ℝ) - 1 / (10 * (k : ℝ)) ≤ (s : ℝ) - (k : ℝ) - δ_P := by
        linarith
      exact (htail N hP32).trans (mul_le_mul_of_nonneg_left (hP_exp _ hexp_le) hC₃_pos.le)
    have htr : ‖I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖ ≤
        C_tr * (P : ℝ) ^ (-(((s - 1 : ℕ) : ℝ) / k)) * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
      have hsub := norm_integral_weylOscIntegral_sub_singularIntegral_le (k := k) (d := s) (N := N)
        hk hks_le hN1
      refine hsub.trans_eq ?_
      dsimp [C_tr, Γ_ratio]
      rw [Real.div_rpow (by positivity) (Nat.cast_nonneg P),
        div_eq_mul_inv ((2 * (k : ℝ)) ^ (((s - 1 : ℕ) : ℝ) / k)),
        ← Real.rpow_neg (Nat.cast_nonneg P)]
      ring
    have hIfull_norm : ‖I_full‖ ≤ C_I * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
      have htr_le : ‖I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖ ≤
          C_tr * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
        refine htr.trans ?_
        have hP_le1 : (P : ℝ) ^ (-(((s - 1 : ℕ) : ℝ) / k)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hP1_r
            (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) hk_pos.le))
        calc C_tr * (P : ℝ) ^ (-(((s - 1 : ℕ) : ℝ) / k)) * (N : ℝ) ^ ((s : ℝ) / k - 1)
            ≤ C_tr * 1 * (N : ℝ) ^ ((s : ℝ) / k - 1) := by gcongr
          _ = C_tr * (N : ℝ) ^ ((s : ℝ) / k - 1) := by ring
      have htri : ‖I_full‖ ≤ ‖I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖ +
          ‖((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖ := by
        calc ‖I_full‖ = ‖(I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)) +
              ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖ := by
                congr 1; exact (sub_add_cancel I_full _).symm
          _ ≤ _ := norm_add_le _ _
      have hmain_norm : ‖((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖ =
          Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hmain_norm] at htri
      dsimp [C_I]
      linarith
    have hP_neg_le_N : ∀ e : ℝ, 0 ≤ e →
        (P : ℝ) ^ (-e) ≤ (2 : ℝ) ^ e * (N : ℝ) ^ (-(e / (k : ℝ))) := fun e he ↦ by
      have h1 : (N : ℝ) ^ (1 / (k : ℝ)) / 2 ≤ (P : ℝ) := by linarith
      calc (P : ℝ) ^ (-e) ≤ ((N : ℝ) ^ (1 / (k : ℝ)) / 2) ^ (-e) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr he)
        _ = (2 : ℝ) ^ e * (N : ℝ) ^ (-(e / (k : ℝ))) := by
            rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two,
              div_inv_eq_mul, ← Real.rpow_mul hN_pos.le, mul_comm ((N : ℝ) ^ _)]
            congr 2; ring
    have h4_N : ‖(S_Q - waringSingularSeries s k N) * I_full‖ ≤
        (4 * C₄ * C_I) * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
      have hss_t := hss_tail (fun _ : Fin s ↦ 1) N Q hs (fun _ ↦ ⟨le_rfl, le_rfl⟩) hQ1
      rw [← waringSingularSeries_def, norm_sub_rev] at hss_t
      have hQ_rpow : (Q : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 2 * (P : ℝ) ^ (-(1 / 50 : ℝ)) := by
        have h210 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one 2)
        calc (Q : ℝ) ^ (-(1 / 10 : ℝ))
            ≤ ((P : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 10 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hQ_ge (by norm_num)
          _ = (P : ℝ) ^ (-(1 / 50 : ℝ)) * (2 : ℝ) ^ (1 / 10 : ℝ) := by
              rw [Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_mul hP_pos.le,
                Real.rpow_neg zero_le_two, div_inv_eq_mul]; congr 2; ring
          _ ≤ 2 * (P : ℝ) ^ (-(1 / 50 : ℝ)) := by
              nlinarith [Real.rpow_pos_of_pos hP_pos (-(1 / 50 : ℝ))]
      have hP50 : (P : ℝ) ^ (-(1 / 50 : ℝ)) ≤ 2 * (N : ℝ) ^ (-(1 / (50 * (k : ℝ)))) := by
        have h2150 : (2 : ℝ) ^ (1 / 50 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 50 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one 2)
        calc (P : ℝ) ^ (-(1 / 50 : ℝ))
            ≤ (2 : ℝ) ^ (1 / 50 : ℝ) * (N : ℝ) ^ (-(1 / 50 / (k : ℝ))) :=
              hP_neg_le_N (1 / 50) (by norm_num)
          _ ≤ 2 * (N : ℝ) ^ (-(1 / (50 * (k : ℝ)))) := by
              rw [show (1 / 50 : ℝ) / (k : ℝ) = 1 / (50 * (k : ℝ)) by ring]
              nlinarith [Real.rpow_pos_of_pos hN_pos (-(1 / (50 * (k : ℝ))))]
      have hδ50 : -(1 / (50 * (k : ℝ))) ≤ -δ := by
        have hδ_le : δ_P ≤ 1 / 50 := (min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
        have hdiv : δ ≤ 1 / (50 * (k : ℝ)) := by
          dsimp [δ]; rw [show 1 / (50 * (k : ℝ)) = (1 / 50) / (k : ℝ) by ring]
          exact div_le_div_of_nonneg_right hδ_le hk_pos.le
        linarith
      rw [norm_mul]
      calc ‖S_Q - waringSingularSeries s k N‖ * ‖I_full‖
          ≤ (C₄ * (Q : ℝ) ^ (-(1 / 10 : ℝ))) * (C_I * (N : ℝ) ^ ((s : ℝ) / k - 1)) :=
            mul_le_mul hss_t hIfull_norm (norm_nonneg _) (by positivity)
        _ ≤ (C₄ * (2 * (2 * (N : ℝ) ^ (-(1 / (50 * (k : ℝ))))))) *
              (C_I * (N : ℝ) ^ ((s : ℝ) / k - 1)) := by
            gcongr; exact hQ_rpow.trans (mul_le_mul_of_nonneg_left hP50 zero_le_two)
        _ = (4 * C₄ * C_I) *
              ((N : ℝ) ^ ((s : ℝ) / k - 1) * (N : ℝ) ^ (-(1 / (50 * (k : ℝ))))) := by ring
        _ ≤ (4 * C₄ * C_I) * ((N : ℝ) ^ ((s : ℝ) / k - 1) * (N : ℝ) ^ (-δ)) := by gcongr
        _ = (4 * C₄ * C_I) * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
            rw [← Real.rpow_add hN_pos]; ring_nf
    have h5_N : ‖waringSingularSeries s k N *
          (I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ))‖ ≤
        C_5 * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
      have hss_bd : ‖waringSingularSeries s k N‖ ≤ A_ss := by
        rw [waringSingularSeries_def]
        exact hss_upper (fun _ : Fin s ↦ 1) N hs (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      have hP_s1 : (P : ℝ) ^ (-(((s - 1 : ℕ) : ℝ) / k)) ≤
          (2 : ℝ) ^ (((s - 1 : ℕ) : ℝ) / k) * (N : ℝ) ^ (-δ) := by
        have h1 := hP_neg_le_N (((s - 1 : ℕ) : ℝ) / k) (by positivity)
        have hδ_le : δ_P ≤ ((s - 1 : ℕ) : ℝ) / k := (min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have hdiv : δ ≤ (((s - 1 : ℕ) : ℝ) / k) / k := by
          dsimp [δ]; exact div_le_div_of_nonneg_right hδ_le hk_pos.le
        calc (P : ℝ) ^ (-(((s - 1 : ℕ) : ℝ) / k))
            ≤ (2 : ℝ) ^ (((s - 1 : ℕ) : ℝ) / k) * (N : ℝ) ^ (-((((s - 1 : ℕ) : ℝ) / k) / k)) := h1
          _ ≤ (2 : ℝ) ^ (((s - 1 : ℕ) : ℝ) / k) * (N : ℝ) ^ (-δ) := by gcongr
      rw [norm_mul]
      calc ‖waringSingularSeries s k N‖ *
              ‖I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)‖
          ≤ A_ss * (C_tr * (P : ℝ) ^ (-(((s - 1 : ℕ) : ℝ) / k)) *
              (N : ℝ) ^ ((s : ℝ) / k - 1)) :=
            mul_le_mul hss_bd htr (norm_nonneg _) hA_ss_pos.le
        _ ≤ A_ss * (C_tr * ((2 : ℝ) ^ (((s - 1 : ℕ) : ℝ) / k) * (N : ℝ) ^ (-δ)) *
              (N : ℝ) ^ ((s : ℝ) / k - 1)) := by gcongr
        _ = C_5 * ((N : ℝ) ^ ((s : ℝ) / k - 1) * (N : ℝ) ^ (-δ)) := by dsimp [C_5]; ring
        _ = C_5 * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
            rw [← Real.rpow_add hN_pos]; ring_nf
    have hre_eq : (waringRepCount s k N : ℝ) -
        (Γ_ratio * (waringSingularSeries s k N).re * (N : ℝ) ^ ((s : ℝ) / k - 1)) =
        ((waringRepCount s k N : ℂ) - M_main).re := by
      dsimp [M_main]; rw [mul_comm (waringSingularSeries s k N)]
      simp only [Complex.re_ofReal_mul]; ring
    rw [hre_eq]
    calc |((waringRepCount s k N : ℂ) - M_main).re|
        ≤ ‖(waringRepCount s k N : ℂ) - M_main‖ := Complex.abs_re_le_norm _
      _ ≤ C_large * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) := by
          rw [hdecomp]
          set A₁ : ℂ := ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              weylSum k P ((a : ℝ) / q + β) ^ s * stdExp (-(((a : ℝ) / q + β) * N))
          set A₂ : ℂ := ∑ q ∈ Finset.Icc 1 Q, genWaringRamanujanSum (fun _ : Fin s ↦ 1) k q N *
            ∫ β in (-(1 / ((q : ℝ) * K)))..(1 / ((q : ℝ) * K)),
              weylOscIntegral k P β ^ s * stdExp (-(β * N))
          set A₃ : ℂ := ∫ α in minorArcs Q K, weylSum k P α ^ s * stdExp (-(α * N))
          have hsplit : (A₁ + A₃) - M_main =
              (A₁ - A₂) + (A₂ - S_Q * I_full) + (S_Q - waringSingularSeries s k N) * I_full +
                waringSingularSeries s k N *
                  (I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)) + A₃ := by
            dsimp [M_main]; ring
          rw [hsplit]
          have htri1 := norm_add_le
            ((A₁ - A₂) + (A₂ - S_Q * I_full) + (S_Q - waringSingularSeries s k N) * I_full +
              waringSingularSeries s k N *
                (I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ))) A₃
          have htri2 := norm_add_le
            ((A₁ - A₂) + (A₂ - S_Q * I_full) + (S_Q - waringSingularSeries s k N) * I_full)
            (waringSingularSeries s k N *
              (I_full - ((Γ_ratio * (N : ℝ) ^ ((s : ℝ) / k - 1) : ℝ) : ℂ)))
          have htri3 := norm_add_le ((A₁ - A₂) + (A₂ - S_Q * I_full))
            ((S_Q - waringSingularSeries s k N) * I_full)
          have htri4 := norm_add_le (A₁ - A₂) (A₂ - S_Q * I_full)
          dsimp [C_large]
          linarith [h1_N, h2_N, h3_N, h4_N, h5_N]
  let f : ℕ → ℝ := fun N ↦
    |((waringRepCount s k N : ℝ) -
      (Γ_ratio * (waringSingularSeries s k N).re * (N : ℝ) ^ ((s : ℝ) / k - 1)))| /
      (N : ℝ) ^ ((s : ℝ) / k - 1 - δ)
  have hf_nn : ∀ M ∈ Finset.Icc 1 N₀, 0 ≤ f M := fun M hM ↦ by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Finset.mem_Icc.mp hM).1
    dsimp [f]; positivity
  set C : ℝ := C_large + ∑ M ∈ Finset.Icc 1 N₀, f M
  refine ⟨δ, C, hδ_pos, by dsimp [C]; positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases le_or_gt N₀ N with hge | hlt
  · have hCl : C_large ≤ C := by dsimp [C]; linarith [Finset.sum_nonneg hf_nn]
    exact (hlarge N hge).trans (mul_le_mul_of_nonneg_right hCl (by positivity))
  · have hf_le : f N ≤ C := by
      have h1 := Finset.single_le_sum hf_nn (Finset.mem_Icc.mpr ⟨hN, hlt.le⟩)
      have hsum_nn : 0 ≤ ∑ M ∈ Finset.Icc 1 N₀, f M := Finset.sum_nonneg hf_nn
      dsimp [C]; linarith
    exact (div_le_iff₀ (by positivity)).mp hf_le

/-! ### Non-vacuity and sharpness witnesses for Waring's problem -/

/-- Non-vacuity witness for Waring's problem with $s = 5$ and $k = 2$:
$5 = 1^2 + 1^2 + 1^2 + 1^2 + 1^2$ gives $R_{5,2}(5) > 0$. -/
theorem waringRepCount_five_two_five_pos : 0 < waringRepCount 5 2 5 := by
  rw [waringRepCount_def]
  refine (Set.ncard_pos (finite_waringRepSet (s := 5) (k := 2) (by decide) 5)).mpr ?_
  exact ⟨fun _ ↦ 1, fun _ ↦ le_rfl, by decide⟩

/-- Sharpness witness for Waring's problem with $s = 5$ and $k = 2$: no tuple of $5$ positive
squares sums to $4$, so $R_{5,2}(4) = 0$. -/
theorem waringRepCount_five_two_four_eq_zero : waringRepCount 5 2 4 = 0 := by
  rw [waringRepCount_def]
  have hempty : {x : Fin 5 → ℕ | (∀ i, 1 ≤ x i) ∧ ∑ i, x i ^ 2 = 4} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hsum
    have hge : 5 ≤ ∑ i : Fin 5, x i ^ 2 := by
      calc 5 = ∑ _i : Fin 5, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin 5, x i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have := hx i; nlinarith
    omega
  rw [hempty, Set.ncard_empty]

/-! ### Positivity of Waring representations for all sufficiently large integers -/

/-- **Hardy–Littlewood Positivity for Waring's Problem**: for every integer $k \ge 2$ and
$s \ge 2^k + 1$, every sufficiently large natural number $N$ is a sum of $s$ positive $k$-th
powers ($R_{s,k}(N) > 0$). -/
theorem exists_waring_large_pos {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ^ k + 1 ≤ s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < waringRepCount s k N := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  obtain ⟨δ, C, hδ_pos, hC_pos, hasymp⟩ := exists_waring_asymptotic hk hs
  obtain ⟨a, _, ha_pos, _, hss_bounds⟩ := exists_waringSingularSeries_bounds hk
  set Γ_ratio : ℝ := Real.Gamma (1 + 1 / (k : ℝ)) ^ s / Real.Gamma ((s : ℝ) / k)
  have h1_gt : (0 : ℝ) < 1 + 1 / (k : ℝ) := by positivity
  have hsk_gt : (0 : ℝ) < (s : ℝ) / k := _root_.div_pos hs_pos hk_pos
  have hΓ_pos : (0 : ℝ) < Γ_ratio :=
    _root_.div_pos (pow_pos (Real.Gamma_pos_of_pos h1_gt) s) (Real.Gamma_pos_of_pos hsk_gt)
  set c_main : ℝ := Γ_ratio * a ^ s
  have hc_pos : 0 < c_main := mul_pos hΓ_pos (pow_pos ha_pos s)
  set N₀ : ℕ := max 1 (Nat.ceil ((2 * C / c_main) ^ (1 / δ)) + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_rpow : 2 * C / c_main ≤ (N : ℝ) ^ δ := by
    have hceil : (2 * C / c_main) ^ (1 / δ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by
        have := (le_max_right 1 _).trans hN; omega :
        Nat.ceil ((2 * C / c_main) ^ (1 / δ)) ≤ N))
    calc 2 * C / c_main = ((2 * C / c_main) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hceil hδ_pos.le
  have herr : C * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ) ≤ (c_main / 2) * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
    have hC_inv : C * (N : ℝ) ^ (-δ) ≤ c_main / 2 := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos δ)]
      have hmul := mul_le_mul_of_nonneg_left hN_rpow hc_pos.le
      have heq : c_main * (2 * C / c_main) = 2 * C := by field_simp [hc_pos.ne']
      linarith
    calc C * (N : ℝ) ^ ((s : ℝ) / k - 1 - δ)
        = C * (N : ℝ) ^ (-δ) * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
          rw [sub_eq_add_neg ((s : ℝ) / k - 1) δ, Real.rpow_add hN_pos]; ring
      _ ≤ (c_main / 2) * (N : ℝ) ^ ((s : ℝ) / k - 1) :=
          mul_le_mul_of_nonneg_right hC_inv (by positivity)
  have hmain_ge : c_main * (N : ℝ) ^ ((s : ℝ) / k - 1) ≤
      Γ_ratio * (waringSingularSeries s k N).re * (N : ℝ) ^ ((s : ℝ) / k - 1) := by
    have hss := (hss_bounds s N hs).1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hss hΓ_pos.le) (by positivity)
  have hbd := (abs_sub_le_iff.mp (hasymp N hN1)).2
  have hpos_real : (0 : ℝ) < (waringRepCount s k N : ℝ) := by
    have hpow_pos : (0 : ℝ) < (N : ℝ) ^ ((s : ℝ) / k - 1) := Real.rpow_pos_of_pos hN_pos _
    have hhalf_pos : 0 < (c_main / 2) * (N : ℝ) ^ ((s : ℝ) / k - 1) := by positivity
    linarith
  exact_mod_cast hpos_real

end PaperLib.CircleMethod
