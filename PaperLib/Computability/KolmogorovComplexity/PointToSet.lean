module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.Computability.KolmogorovComplexity.PointComplexity
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Computability.KolmogorovComplexity.OracleSymmetry
import PaperLib.Computability.KolmogorovComplexity.Symmetry

/-!
# Point Symmetry of Information, Effective Hausdorff Dimension, and the Point-to-Set Principle

This module establishes the relativized Point Symmetry of Information in Euclidean space
`EuclideanSpace ℝ (Fin d)`, defines relativized effective Hausdorff dimension `effectiveDimH`,
proves the Hausdorff null-set theorem and upper bound `dimH E ≤ ⨆ x ∈ E, effectiveDimH A x`,
establishes the Lutz–Lutz Point-to-Set Principle
`dimH E = ⨅ A : Set ℕ, ⨆ x ∈ E, effectiveDimH A x` (together with its 1-dimensional `ℝ`
specialization via `realToEuclid1`), and develops the basic API for oracle-random points
`IsOracleRandom`.

## Main declarations

- `Computability.abs_pointComplexity_pair_sub_add_le_log`,
  `Computability.abs_pointComplexity_cond_self_sub_le_log`,
  `Computability.pointComplexity_cond_self_add_le`,
  `Computability.pointComplexity_le_cond_self_add`: relativized Point Symmetry of Information
  for pairs and multi-scale self-conditioning.
- `Computability.effectiveDimH`, `Computability.effectiveDimH_def`,
  `Computability.effectiveDimH_le_dim`, `Computability.effectiveDimH_mono_turingReducible`,
  `Computability.effectiveDimH_turingJoin_left`, `Computability.effectiveDimH_turingJoin_right`,
  `Computability.effectiveDimH_pointOracle_self`,
  `Computability.effectiveDimH_add_smul_le_of_complexity_bound`: relativized effective Hausdorff
  dimension and its basic bounds.
- `Computability.hausdorffMeasure_effectiveDimH_lt_eq_zero`,
  `Computability.dimH_le_iSup_effectiveDimH`,
  `Computability.volume_effectiveDimH_lt_eq_zero`: Hausdorff null-set theorem and dimension
  upper bound.
- `Computability.exists_oracle_iSup_effectiveDimH_le_dimH`,
  `Computability.exists_oracle_iSup_effectiveDimH_eq_dimH`,
  `Computability.pointToSet_dimH`, `Computability.dimH_realToEuclid1_image`,
  `Computability.exists_oracle_iSup_effectiveDimH_eq_dimH_real`,
  `Computability.pointToSet_dimH_real`: the Point-to-Set Principle in `EuclideanSpace ℝ (Fin d)`
  and `ℝ`.
- `Computability.IsOracleRandom`, `Computability.isOracleRandom_def`,
  `Computability.isOracleRandom_iff`, `Computability.IsOracleRandom.effectiveDimH_eq`,
  `Computability.IsOracleRandom.abs_cond_self_sub_le_log`: effective randomness in Euclidean
  space.
-/

public section

namespace Computability

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

section PrivateArithmeticAndLiminfHelpers

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private lemma lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

private lemma log2_le_self (n : ℕ) : Nat.log2 n ≤ n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_le_self 2 n

private lemma log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases h0 : a * b = 0
  · rw [h0]; simp
  · have hlt : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
      have ha := lt_two_pow_log2_succ a
      have hb := lt_two_pow_log2_succ b
      calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← pow_add]; congr 1; omega
    have hle : 2 ^ Nat.log2 (a * b) ≤ a * b := Nat.log2_self_le h0
    have hpow : 2 ^ Nat.log2 (a * b) < 2 ^ (Nat.log2 a + Nat.log2 b + 2) :=
      lt_of_le_of_lt hle hlt
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
    omega

private lemma log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  have h1 : a + b ≤ 2 * max a b := by omega
  have h2 := (log2_mono h1).trans (log2_mul_le 2 (max a b))
  have hmax : Nat.log2 (max a b) ≤ Nat.log2 a + Nat.log2 b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h2log : Nat.log2 2 = 1 := by decide
  omega

private lemma sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ']
    nlinarith

private lemma eventually_log_add_div_le (c₁ c₀ : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      ((c₁ * Nat.log2 (r + 2) + c₀ : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  have hε_pos : (0 : ℝ) < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε.toReal)
  have hM_pos : 1 ≤ M := by
    have : (0 : ℝ) < 1 / ε.toReal := by positivity
    exact Nat.cast_pos.mp (this.trans hM)
  have hM_inv : (M : ℝ≥0∞)⁻¹ ≤ ε := by
    rw [← ENNReal.ofReal_toReal hε_top]
    have hle : 1 / (M : ℝ) ≤ ε.toReal := by
      have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      rw [div_le_iff₀ hM_real]
      have := (div_lt_iff₀ hε_pos).mp hM
      linarith
    have hinv : (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (M : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hM_pos), ENNReal.ofReal_natCast]
    rw [hinv]
    exact ENNReal.ofReal_le_ofReal hle
  let M' : ℕ := (c₁ + c₀ + 1) * M
  let K : ℕ := max (M' + 2) 4
  refine eventually_atTop.mpr ⟨2 ^ K, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hk_ge : K ≤ Nat.log2 (r + 2) := by
    rw [Nat.le_log2 (by omega)]
    omega
  have hk_pow : 2 ^ Nat.log2 (r + 2) ≤ r + 2 := Nat.log2_self_le (by omega)
  have hk_sq : Nat.log2 (r + 2) * Nat.log2 (r + 2) ≤ r + 2 :=
    (sq_le_two_pow (by omega)).trans hk_pow
  have hMk : M' * Nat.log2 (r + 2) ≤ r := by
    have h1 : (M' + 2) * Nat.log2 (r + 2) ≤ Nat.log2 (r + 2) * Nat.log2 (r + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 4 ≤ Nat.log2 (r + 2) := by omega
    nlinarith
  have hlog_pos : 1 ≤ Nat.log2 (r + 2) := by omega
  have hnum : M * (c₁ * Nat.log2 (r + 2) + c₀) ≤ r := by
    have hle1 : c₁ * Nat.log2 (r + 2) + c₀ ≤ (c₁ + c₀ + 1) * Nat.log2 (r + 2) := by nlinarith
    have hle2 : M * (c₁ * Nat.log2 (r + 2) + c₀) ≤ M * ((c₁ + c₀ + 1) * Nat.log2 (r + 2)) :=
      Nat.mul_le_mul_left M hle1
    have hrew : M * ((c₁ + c₀ + 1) * Nat.log2 (r + 2)) = M' * Nat.log2 (r + 2) := by
      dsimp only [M']; ring
    omega
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr_pos)
  have hr_top : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
  have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_top : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  refine ((ENNReal.div_le_iff_le_mul (Or.inl hr_ne0) (Or.inl hr_top)).mpr ?_).trans hM_inv
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hM_ne0) (Or.inl hM_top), mul_comm]
  exact_mod_cast hnum

private lemma liminf_div_le_of_eventually_le_add_log {f g : ℕ → ℕ} {c₁ c₀ : ℕ}
    (h : ∀ᶠ r : ℕ in atTop, f r ≤ g r + c₁ * Nat.log2 (r + 2) + c₀) :
    liminf (fun r : ℕ ↦ (f r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop ≤
      liminf (fun r : ℕ ↦ (g r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop := by
  set L := liminf (fun r : ℕ ↦ (g r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]; exact le_top
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  obtain ⟨m, hLm, hmb⟩ := exists_between hb
  have hε : 0 < b - m := tsub_pos_of_lt hmb
  have hfreq : ∃ᶠ r : ℕ in atTop, (g r : ℝ≥0∞) / (r : ℝ≥0∞) < m :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hLm
  have hcomb : ∀ᶠ r : ℕ in atTop,
      (f r : ℝ≥0∞) / (r : ℝ≥0∞) ≤ (g r : ℝ≥0∞) / (r : ℝ≥0∞) + (b - m) := by
    filter_upwards [h, eventually_log_add_div_le c₁ c₀ hε] with r hr hlog
    calc (f r : ℝ≥0∞) / (r : ℝ≥0∞)
        ≤ ((g r + (c₁ * Nat.log2 (r + 2) + c₀) : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := by
          gcongr; omega
      _ = (g r : ℝ≥0∞) / (r : ℝ≥0∞) +
            ((c₁ * Nat.log2 (r + 2) + c₀ : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := by
          rw [Nat.cast_add, ENNReal.add_div]
      _ ≤ (g r : ℝ≥0∞) / (r : ℝ≥0∞) + (b - m) := add_le_add_right hlog _
  have hfreq_f : ∃ᶠ r : ℕ in atTop, (f r : ℝ≥0∞) / (r : ℝ≥0∞) ≤ b := by
    refine (hfreq.and_eventually hcomb).mono fun r ⟨hgr, hfr⟩ ↦ ?_
    calc (f r : ℝ≥0∞) / (r : ℝ≥0∞)
        ≤ (g r : ℝ≥0∞) / (r : ℝ≥0∞) + (b - m) := hfr
      _ ≤ m + (b - m) := add_le_add_left hgr.le _
      _ = b := add_tsub_cancel_of_le hmb.le
  exact liminf_le_of_frequently_le' hfreq_f

private lemma liminf_div_le_of_eventually_le_mul_add_log {f : ℕ → ℕ} {m c₁ c₀ : ℕ}
    (h : ∀ᶠ r : ℕ in atTop, f r ≤ m * r + c₁ * Nat.log2 (r + 2) + c₀) :
    liminf (fun r : ℕ ↦ (f r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop ≤ (m : ℝ≥0∞) := by
  have h1 := liminf_div_le_of_eventually_le_add_log (g := fun r ↦ m * r) h
  refine h1.trans ?_
  have hev : ∀ᶠ r : ℕ in atTop, ((m * r : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
    refine eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrt : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
    rw [Nat.cast_mul, ENNReal.mul_div_cancel_right hr0 hrt]
  exact liminf_le_of_frequently_le' hev.frequently

private lemma liminf_shift_div_le (g : ℕ → ℕ) (k : ℕ) :
    liminf (fun r : ℕ ↦ (g (r + k) : ℝ≥0∞) / (r : ℝ≥0∞)) atTop ≤
      liminf (fun r : ℕ ↦ (g r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop := by
  set L := liminf (fun r : ℕ ↦ (g r : ℝ≥0∞) / (r : ℝ≥0∞)) atTop
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]; exact le_top
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  obtain ⟨m, hLm, hmb⟩ := exists_between hb
  have hm_top : m ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hmb le_top)
  have hfreq : ∃ᶠ n : ℕ in atTop, (g n : ℝ≥0∞) / (n : ℝ≥0∞) < m :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hLm
  have hbm_pos : (0 : ℝ) < b.toReal - m.toReal :=
    sub_pos.mpr ((ENNReal.toReal_lt_toReal hm_top hb_top).mpr hmb)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (m.toReal * (k : ℝ) / (b.toReal - m.toReal))
  refine liminf_le_of_frequently_le' (frequently_atTop.mpr fun R ↦ ?_)
  obtain ⟨n, hn_ge, hn_lt⟩ := frequently_atTop.mp hfreq (max (R + k) (N₀ + k + 1))
  refine ⟨n - k, by omega, ?_⟩
  have hnk : n - k + k = n := by omega
  rw [hnk]
  have hr_pos : 0 < n - k := by omega
  have hr0 : ((n - k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrt : ((n - k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hgn : (g n : ℝ≥0∞) ≤ m * (n : ℝ≥0∞) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl hnt)).mp hn_lt.le
  rw [ENNReal.div_le_iff_le_mul (Or.inl hr0) (Or.inl hrt)]
  refine hgn.trans ?_
  have hreal : m.toReal * (n : ℝ) ≤ b.toReal * ((n - k : ℕ) : ℝ) := by
    have hnk_r : (n : ℝ) = ((n - k : ℕ) : ℝ) + (k : ℝ) := by exact_mod_cast hnk.symm
    have hN : (N₀ : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (show N₀ ≤ n - k by omega)
    have h1 : m.toReal * (k : ℝ) < (b.toReal - m.toReal) * (N₀ : ℝ) := by
      have := (div_lt_iff₀ hbm_pos).mp hN₀; linarith
    have h2 : (b.toReal - m.toReal) * (N₀ : ℝ) ≤ (b.toReal - m.toReal) * ((n - k : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hN hbm_pos.le
    rw [hnk_r]; linarith
  have hcast : m * (n : ℝ≥0∞) = ENNReal.ofReal (m.toReal * (n : ℝ)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm_top,
      ENNReal.ofReal_natCast]
  have hcast' : b * ((n - k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (b.toReal * ((n - k : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb_top,
      ENNReal.ofReal_natCast]
  rw [hcast, hcast']
  exact ENNReal.ofReal_le_ofReal hreal

private lemma log2_dyadicApprox_complexity_le (d : ℕ) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (r : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      Nat.log2
          (oraclePrefixComplexity A (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) + 2) ≤
        Nat.log2 (r + 2) + Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) + c := by
  obtain ⟨c_d, hc_d⟩ := oraclePrefixComplexity_dyadicApprox_le d
  let M : ℕ := d + c_d + 16
  refine ⟨Nat.log2 (2 * M) + 2, fun A r x ↦ ?_⟩
  let L : ℕ := Nat.log2 (Nat.ceil ‖x‖ + 2)
  have h1 := hc_d A r x
  have hlog1 : Nat.log2 (r + 2) ≤ r + 2 := log2_le_self _
  have hlog2 : Nat.log2 (r + L + 4) ≤ r + L + 4 := log2_le_self _
  have hsum :
      oraclePrefixComplexity A (encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)) + 2 ≤
        (2 * M) * max (r + 2) (L + 2) := by
    have hmax1 : r + 2 ≤ max (r + 2) (L + 2) := le_max_left _ _
    have hmax2 : L + 2 ≤ max (r + 2) (L + 2) := le_max_right _ _
    have hle : d * r + d * L + 2 * (r + 2) + 2 * (r + L + 4) + c_d + 2 ≤
        (2 * M) * max (r + 2) (L + 2) := by
      dsimp only [M]
      nlinarith
    dsimp only [L] at h1 hlog2 hle ⊢
    omega
  have h3 := (log2_mono hsum).trans (log2_mul_le (2 * M) (max (r + 2) (L + 2)))
  have hmax : Nat.log2 (max (r + 2) (L + 2)) ≤ Nat.log2 (r + 2) + Nat.log2 (L + 2) := by
    rcases le_total (r + 2) (L + 2) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  dsimp only [L] at h3 hmax
  omega

private lemma oraclePrefixComplexity_le_pair_right :
    ∃ c : ℕ, ∀ (A : Set ℕ) (u v : List Bool),
      oraclePrefixComplexity A v ≤ oraclePrefixComplexityPair A u v + c := by
  let sndFn : List Bool → List Bool := fun w ↦ ((unpairStrings w).map Prod.snd).getD []
  have hsnd : Primrec sndFn :=
    Primrec.option_getD_default.comp <|
      Primrec.option_map primrec_unpairStrings (Primrec.snd.comp Primrec.snd).to₂
  obtain ⟨c, hc⟩ := oraclePrefixComplexityCond_map_le hsnd.to_comp
  refine ⟨c, fun A u v ↦ ?_⟩
  have h := hc A (pairStrings u v) []
  simp only [sndFn, unpairStrings_pairStrings, Option.map_some, Option.getD_some,
    oraclePrefixComplexityCond_nil, ← oraclePrefixComplexityPair_def] at h
  exact h

end PrivateArithmeticAndLiminfHelpers

section PointSymmetryOfInformation

/-- **Point Symmetry of Information (Pairs)**: for fixed dimensions `m, n : ℕ`, there exist
constants `c₁ c₂ c₀ : ℕ` independent of the oracle `A`, points `x, y`, and precision `r` such that
$\bigl|(K_r^A(x \mid y) + K_r^A(y)) - K_r^A(x \oplus_{\mathrm{E}} y)\bigr|
  \le c_1 \lfloor \log_2(r + 2) \rfloor
    + c_2 \lfloor \log_2(\lfloor \log_2(\lceil \|y\|_2 \rceil + 2) \rfloor + 2) \rfloor + c_0$. -/
theorem abs_pointComplexity_pair_sub_add_le_log (m n : ℕ) :
    ∃ c₁ c₂ c₀ : ℕ, ∀ (A : Set ℕ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
      (r : ℕ),
      |((oraclePointComplexityCondEq A r x y : ℤ) + (oraclePointComplexity A r y : ℤ)) -
          (oraclePointComplexity A r (pairEuclidean x y) : ℤ)| ≤
        (c₁ : ℤ) * (Nat.log2 (r + 2) : ℤ) +
        (c₂ : ℤ) * (Nat.log2 (Nat.log2 (Nat.ceil ‖y‖ + 2) + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c_u, hc_u⟩ := dyadicApprox_complexity_le_oraclePointComplexity_add_log n
  obtain ⟨c_c1, hc_c1⟩ := dyadic_cond_le_oraclePointComplexityCond m n
  obtain ⟨c_c2, hc_c2⟩ := oraclePointComplexityCond_le_dyadic_cond m n
  obtain ⟨c_p1, hc_p1⟩ := dyadicApprox_pair_complexity_le m n
  obtain ⟨c_p2, hc_p2⟩ := oraclePointComplexity_pair_le_dyadicApprox_pair m n
  obtain ⟨c_s1, c_s0, hc_s⟩ := abs_oraclePrefixComplexityPair_sub_add_le_log2
  obtain ⟨c_b, hc_b⟩ := log2_dyadicApprox_complexity_le n
  refine ⟨c_s1 + 6, c_s1, c_u + c_c1 + c_c2 + c_p1 + c_p2 + c_s1 * c_b + c_s0, fun A x y r ↦ ?_⟩
  let u := encodeRatVecBits (dyadicApprox (r + dyadicShift n) y)
  let v := encodeRatVecBits (dyadicApprox (r + dyadicShift m) x)
  have hu1 : oraclePointComplexity A r y ≤ oraclePrefixComplexity A u :=
    oraclePointComplexity_le_dyadic A r y
  have hu2 : oraclePrefixComplexity A u ≤
    oraclePointComplexity A r y + 2 * Nat.log2 (r + 2) + c_u :=
    hc_u A r y
  have hc1 : oraclePrefixComplexityCond A v u ≤
      oraclePointComplexityCond A r r x y + 2 * Nat.log2 (r + 2) + c_c1 := hc_c1 A r r x y
  have hc2 : oraclePointComplexityCond A r r x y ≤
      oraclePrefixComplexityCond A v u + 2 * Nat.log2 (r + 2) + c_c2 := hc_c2 A r r x y
  have hp1 : oraclePrefixComplexityPair A u v ≤
      oraclePointComplexity A r (pairEuclidean x y) + 2 * Nat.log2 (r + 2) + c_p1 :=
    hc_p1 A r x y
  have hp2 : oraclePointComplexity A r (pairEuclidean x y) ≤
      oraclePrefixComplexityPair A u v + 2 * Nat.log2 (r + 2) + c_p2 := hc_p2 A r x y
  have hsym := abs_le.mp (hc_s A u v)
  have hlog : Nat.log2 (oraclePrefixComplexity A u + 2) ≤
      Nat.log2 (r + 2) + Nat.log2 (Nat.log2 (Nat.ceil ‖y‖ + 2) + 2) + c_b := hc_b A r y
  have hmul : (c_s1 : ℤ) * (Nat.log2 (oraclePrefixComplexity A u + 2) : ℤ) ≤
      (c_s1 : ℤ) * (Nat.log2 (r + 2) : ℤ) +
      (c_s1 : ℤ) * (Nat.log2 (Nat.log2 (Nat.ceil ‖y‖ + 2) + 2) : ℤ) + (c_s1 * c_b : ℕ) := by
    have h1 := Nat.mul_le_mul_left c_s1 hlog
    have h2 : c_s1 * (Nat.log2 (r + 2) + Nat.log2 (Nat.log2 (Nat.ceil ‖y‖ + 2) + 2) + c_b) =
        c_s1 * Nat.log2 (r + 2) + c_s1 * Nat.log2 (Nat.log2 (Nat.ceil ‖y‖ + 2) + 2) +
        c_s1 * c_b := by ring
    omega
  rw [oraclePointComplexityCondEq_def, abs_le]
  push_cast at hmul ⊢
  have hdist : ((c_s1 : ℤ) + 6) * (Nat.log2 (r + 2) : ℤ) =
      (c_s1 : ℤ) * (Nat.log2 (r + 2) : ℤ) + 6 * (Nat.log2 (r + 2) : ℤ) := by ring
  rw [hdist]
  constructor <;> omega

/-- **Point Symmetry of Information (Multi-Scale Self-Conditioning)**: for fixed dimension `d : ℕ`,
there exist constants `c₁ c₂ c₀ : ℕ` independent of `A`, `x`, and `s ≤ r` such that
$\bigl|(K_{r, s}^A(x \mid x) + K_s^A(x)) - K_r^A(x)\bigr|
  \le c_1 \lfloor \log_2(r + 2) \rfloor
    + c_2 \lfloor \log_2(\lfloor \log_2(\lceil \|x\|_2 \rceil + 2) \rfloor + 2) \rfloor + c_0$. -/
theorem abs_pointComplexity_cond_self_sub_le_log (d : ℕ) :
    ∃ c₁ c₂ c₀ : ℕ, ∀ (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) (r s : ℕ), s ≤ r →
      |((oraclePointComplexityCond A r s x x : ℤ) + (oraclePointComplexity A s x : ℤ)) -
          (oraclePointComplexity A r x : ℤ)| ≤
        (c₁ : ℤ) * (Nat.log2 (r + 2) : ℤ) +
        (c₂ : ℤ) * (Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c_u, hc_u⟩ := dyadicApprox_complexity_le_oraclePointComplexity_add_log d
  obtain ⟨c_c1, hc_c1⟩ := dyadic_cond_le_oraclePointComplexityCond d d
  obtain ⟨c_c2, hc_c2⟩ := oraclePointComplexityCond_le_dyadic_cond d d
  obtain ⟨c_f, hc_f⟩ := dyadicApprox_of_finer_le d
  obtain ⟨c_pr, hc_pr⟩ := oraclePrefixComplexity_le_pair_right
  obtain ⟨c_s1, c_s0, hc_s⟩ := abs_oraclePrefixComplexityPair_sub_add_le_log2
  obtain ⟨c_b, hc_b⟩ := log2_dyadicApprox_complexity_le d
  refine ⟨c_s1 + 8, c_s1, c_u + c_u + c_c1 + c_c2 + c_f + c_pr + c_s1 * c_b + c_s0,
    fun A x r s hsr ↦ ?_⟩
  let u := encodeRatVecBits (dyadicApprox (s + dyadicShift d) x)
  let v := encodeRatVecBits (dyadicApprox (r + dyadicShift d) x)
  have hlog_sr : Nat.log2 (s + 2) ≤ Nat.log2 (r + 2) := log2_mono (by omega)
  have hu1 : oraclePointComplexity A s x ≤ oraclePrefixComplexity A u :=
    oraclePointComplexity_le_dyadic A s x
  have hu2 : oraclePrefixComplexity A u ≤
    oraclePointComplexity A s x + 2 * Nat.log2 (s + 2) + c_u :=
    hc_u A s x
  have hv1 : oraclePointComplexity A r x ≤ oraclePrefixComplexity A v :=
    oraclePointComplexity_le_dyadic A r x
  have hv2 : oraclePrefixComplexity A v ≤
    oraclePointComplexity A r x + 2 * Nat.log2 (r + 2) + c_u :=
    hc_u A r x
  have hc1 : oraclePrefixComplexityCond A v u ≤
      oraclePointComplexityCond A r s x x + 2 * Nat.log2 (r + 2) + c_c1 := hc_c1 A r s x x
  have hc2 : oraclePointComplexityCond A r s x x ≤
      oraclePrefixComplexityCond A v u + 2 * Nat.log2 (s + 2) + c_c2 := hc_c2 A r s x x
  have hf : oraclePrefixComplexityPair A u v ≤
      oraclePrefixComplexity A v + 2 * Nat.log2 (s + 2) + c_f := hc_f A r s x hsr
  have hpr : oraclePrefixComplexity A v ≤ oraclePrefixComplexityPair A u v + c_pr := hc_pr A u v
  have hsym := abs_le.mp (hc_s A u v)
  have hlog : Nat.log2 (oraclePrefixComplexity A u + 2) ≤
      Nat.log2 (r + 2) + Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) + c_b :=
    (hc_b A s x).trans (by omega)
  have hmul : (c_s1 : ℤ) * (Nat.log2 (oraclePrefixComplexity A u + 2) : ℤ) ≤
      (c_s1 : ℤ) * (Nat.log2 (r + 2) : ℤ) +
      (c_s1 : ℤ) * (Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) : ℤ) + (c_s1 * c_b : ℕ) := by
    have h1 := Nat.mul_le_mul_left c_s1 hlog
    have h2 : c_s1 * (Nat.log2 (r + 2) + Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) + c_b) =
        c_s1 * Nat.log2 (r + 2) + c_s1 * Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) +
        c_s1 * c_b := by ring
    omega
  rw [abs_le]
  push_cast at hmul ⊢
  have hdist : ((c_s1 : ℤ) + 8) * (Nat.log2 (r + 2) : ℤ) =
      (c_s1 : ℤ) * (Nat.log2 (r + 2) : ℤ) + 8 * (Nat.log2 (r + 2) : ℤ) := by ring
  rw [hdist]
  constructor <;> omega

/-- One-sided upper bound for multi-scale self-conditioning:
$K_{r, s}^A(x \mid x) + K_s^A(x) \le K_r^A(x) + O_d(\log(r + 2))
  + O_d(\log\log(\lceil \|x\|_2 \rceil + 2))$ for $s \le r$. -/
theorem pointComplexity_cond_self_add_le (d : ℕ) :
    ∃ c₁ c₂ c₀ : ℕ, ∀ (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) (r s : ℕ), s ≤ r →
      oraclePointComplexityCond A r s x x + oraclePointComplexity A s x ≤
        oraclePointComplexity A r x + c₁ * Nat.log2 (r + 2) +
        c₂ * Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) + c₀ := by
  obtain ⟨c₁, c₂, c₀, h⟩ := abs_pointComplexity_cond_self_sub_le_log d
  refine ⟨c₁, c₂, c₀, fun A x r s hsr ↦ ?_⟩
  have h' := (abs_le.mp (h A x r s hsr)).2
  omega

/-- One-sided lower bound for multi-scale self-conditioning:
$K_r^A(x) \le K_{r, s}^A(x \mid x) + K_s^A(x) + O_d(\log(r + 2))
  + O_d(\log\log(\lceil \|x\|_2 \rceil + 2))$ for $s \le r$. -/
theorem pointComplexity_le_cond_self_add (d : ℕ) :
    ∃ c₁ c₂ c₀ : ℕ, ∀ (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) (r s : ℕ), s ≤ r →
      oraclePointComplexity A r x ≤
        oraclePointComplexityCond A r s x x + oraclePointComplexity A s x +
        c₁ * Nat.log2 (r + 2) + c₂ * Nat.log2 (Nat.log2 (Nat.ceil ‖x‖ + 2) + 2) + c₀ := by
  obtain ⟨c₁, c₂, c₀, h⟩ := abs_pointComplexity_cond_self_sub_le_log d
  refine ⟨c₁, c₂, c₀, fun A x r s hsr ↦ ?_⟩
  have h' := (abs_le.mp (h A x r s hsr)).1
  omega

end PointSymmetryOfInformation

section EffectiveHausdorffDimension

/-- Relativized effective Hausdorff dimension of `x : EuclideanSpace ℝ (Fin d)` relative to
an oracle `A : Set ℕ`: $\dim^A(x) := \liminf_{r \to \infty} K_r^A(x) / r \in [0, \infty]$. -/
noncomputable def effectiveDimH {d : ℕ} (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  liminf (fun r : ℕ ↦ (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞)) atTop

/-- Definitional equality unfolding `Computability.effectiveDimH`. -/
lemma effectiveDimH_def {d : ℕ} (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDimH A x =
      liminf (fun r : ℕ ↦ (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞)) atTop := by
  rfl

/-- Relativized effective Hausdorff dimension is bounded above by the ambient dimension `d`. -/
theorem effectiveDimH_le_dim {d : ℕ} (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDimH A x ≤ (d : ℝ≥0∞) := by
  obtain ⟨c, hc⟩ := oraclePointComplexity_le_dim_mul_add_log d
  let L : ℕ := Nat.log2 (Nat.ceil ‖x‖ + 2)
  rw [effectiveDimH_def]
  refine liminf_div_le_of_eventually_le_mul_add_log (m := d) (c₁ := 4)
    (c₀ := d * L + 2 * (Nat.log2 (L + 2) + 2) + c) (Eventually.of_forall fun r ↦ ?_)
  have h1 := hc A r x
  have h2 : Nat.log2 (r + L + 4) ≤ Nat.log2 (r + 2) + Nat.log2 (L + 2) + 2 := by
    rw [show r + L + 4 = (r + 2) + (L + 2) by omega]
    exact log2_add_le (r + 2) (L + 2)
  dsimp only [L] at h1 h2 ⊢
  omega

/-- Oracle monotonicity of `Computability.effectiveDimH` under Turing reducibility. -/
theorem effectiveDimH_mono_turingReducible {d : ℕ} {A B : Set ℕ}
    (h : TuringReducible A.oracle B.oracle) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDimH B x ≤ effectiveDimH A x := by
  obtain ⟨c, hc⟩ := oraclePointComplexity_mono_turingReducible (d := d) h
  rw [effectiveDimH_def, effectiveDimH_def]
  exact liminf_div_le_of_eventually_le_add_log (c₁ := 0) (c₀ := c)
    (Eventually.of_forall fun r ↦ by simpa using hc r x)

/-- Turing-join left monotonicity for `Computability.effectiveDimH`. -/
theorem effectiveDimH_turingJoin_left {d : ℕ} (A B : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDimH (A.turingJoin B) x ≤ effectiveDimH A x := by
  obtain ⟨c, hc⟩ := oraclePointComplexity_turingJoin_left (d := d) A B
  rw [effectiveDimH_def, effectiveDimH_def]
  exact liminf_div_le_of_eventually_le_add_log (c₁ := 0) (c₀ := c)
    (Eventually.of_forall fun r ↦ by simpa using hc r x)

/-- Turing-join right monotonicity for `Computability.effectiveDimH`. -/
theorem effectiveDimH_turingJoin_right {d : ℕ} (A B : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDimH (A.turingJoin B) x ≤ effectiveDimH B x := by
  obtain ⟨c, hc⟩ := oraclePointComplexity_turingJoin_right (d := d) A B
  rw [effectiveDimH_def, effectiveDimH_def]
  exact liminf_div_le_of_eventually_le_add_log (c₁ := 0) (c₀ := c)
    (Eventually.of_forall fun r ↦ by simpa using hc r x)

/-- Every point has effective Hausdorff dimension `0` relative to its own canonical point oracle. -/
theorem effectiveDimH_pointOracle_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDimH (pointOracle x) x = 0 := by
  obtain ⟨c, hc⟩ := oraclePointComplexity_pointOracle_self d
  rw [← nonpos_iff_eq_zero, effectiveDimH_def]
  refine (liminf_div_le_of_eventually_le_mul_add_log (m := 0) (c₁ := 2) (c₀ := c)
    (Eventually.of_forall fun r ↦ ?_)).trans_eq Nat.cast_zero
  have h1 := hc x r
  have h2 := log2_mono (show r ≤ r + 2 by omega)
  omega

/-- Affine-combination dimension bound: if `z` has complexity at most `m * r + O(log(r + 2))`
relative to `A ⊕ pointOracle x`, then for every `t ≥ 0`,
$\dim^{A \oplus \mathrm{ora}(x)}(x + t z) \le \dim^{A \oplus \mathrm{ora}(x)}(t) + m$. -/
theorem effectiveDimH_add_smul_le_of_complexity_bound {d m : ℕ} (A : Set ℕ)
    (x z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∃ c₁ c₀ : ℕ, ∀ r : ℕ,
      oraclePointComplexity (A.turingJoin (pointOracle x)) r z ≤
        m * r + c₁ * Nat.log2 (r + 2) + c₀) :
    effectiveDimH (A.turingJoin (pointOracle x)) (x + t • z) ≤
      effectiveDimH (A.turingJoin (pointOracle x)) (realToEuclid1 t) + (m : ℝ≥0∞) := by
  let B : Set ℕ := A.turingJoin (pointOracle x)
  obtain ⟨c_add, hc_add⟩ := oraclePointComplexity_add_smul_le d
  obtain ⟨c₁, c₀, hzb⟩ := hz
  let k₁ : ℕ := Nat.ceil (‖z‖ + 1)
  let k₂ : ℕ := Nat.ceil (t + 1)
  have hpow_le : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := fun n ↦ by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hk₁ : ‖z‖ + 1 ≤ (2 : ℝ) ^ k₁ := (Nat.le_ceil _).trans (hpow_le k₁)
  have hk₂ : t + 1 ≤ (2 : ℝ) ^ k₂ := (Nat.le_ceil _).trans (hpow_le k₂)
  let C₁ : ℕ := c₁ + 2
  let C₀ : ℕ := m * (k₂ + 2) + c₁ * (Nat.log2 (k₂ + 2) + 2) + c₀ + c_add
  have hstep : ∀ r : ℕ,
      oraclePointComplexity B r (x + t • z) ≤
        (oraclePointComplexity B (r + k₁ + 2) (realToEuclid1 t) + m * r) +
          C₁ * Nat.log2 (r + 2) + C₀ := fun r ↦ by
    have h1 := hc_add A x z t k₁ k₂ ht hk₁ hk₂ r
    have h2 := hzb (r + k₂ + 2)
    have hlog : Nat.log2 (r + k₂ + 2 + 2) ≤ Nat.log2 (r + 2) + Nat.log2 (k₂ + 2) + 2 := by
      rw [show r + k₂ + 2 + 2 = (r + 2) + (k₂ + 2) by omega]
      exact log2_add_le (r + 2) (k₂ + 2)
    have hmul : c₁ * Nat.log2 (r + k₂ + 2 + 2) ≤
        c₁ * Nat.log2 (r + 2) + c₁ * (Nat.log2 (k₂ + 2) + 2) := by
      have := Nat.mul_le_mul_left c₁ hlog
      have hring : c₁ * (Nat.log2 (r + 2) + Nat.log2 (k₂ + 2) + 2) =
          c₁ * Nat.log2 (r + 2) + c₁ * (Nat.log2 (k₂ + 2) + 2) := by ring
      omega
    have hm_dist : m * (r + k₂ + 2) = m * r + m * (k₂ + 2) := by ring
    have hC1 : (c₁ + 2) * Nat.log2 (r + 2) = c₁ * Nat.log2 (r + 2) + 2 * Nat.log2 (r + 2) := by
      ring
    dsimp only [B, C₁, C₀] at h1 h2 ⊢
    omega
  rw [effectiveDimH_def, effectiveDimH_def]
  have hlim1 := liminf_div_le_of_eventually_le_add_log
    (f := fun r ↦ oraclePointComplexity B r (x + t • z))
    (g := fun r ↦ oraclePointComplexity B (r + k₁ + 2) (realToEuclid1 t) + m * r)
    (c₁ := C₁) (c₀ := C₀) (Eventually.of_forall hstep)
  refine hlim1.trans ?_
  have hlim2 :
      liminf (fun r : ℕ ↦
        ((oraclePointComplexity B (r + k₁ + 2) (realToEuclid1 t) + m * r : ℕ) : ℝ≥0∞) /
          (r : ℝ≥0∞)) atTop ≤
      liminf (fun r : ℕ ↦
        (oraclePointComplexity B (r + (k₁ + 2)) (realToEuclid1 t) : ℝ≥0∞) / (r : ℝ≥0∞)) atTop +
        (m : ℝ≥0∞) := by
    have heq : ∀ᶠ r : ℕ in atTop,
        ((oraclePointComplexity B (r + k₁ + 2) (realToEuclid1 t) + m * r : ℕ) : ℝ≥0∞) /
          (r : ℝ≥0∞) =
        (oraclePointComplexity B (r + (k₁ + 2)) (realToEuclid1 t) : ℝ≥0∞) / (r : ℝ≥0∞) +
          (m : ℝ≥0∞) := by
      refine eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
      have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrt : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
      rw [show r + k₁ + 2 = r + (k₁ + 2) by omega, Nat.cast_add, ENNReal.add_div, Nat.cast_mul,
        ENNReal.mul_div_cancel_right hr0 hrt]
    rw [liminf_congr heq]
    set L := liminf (fun r : ℕ ↦
      (oraclePointComplexity B (r + (k₁ + 2)) (realToEuclid1 t) : ℝ≥0∞) / (r : ℝ≥0∞)) atTop
    rcases eq_or_ne L ⊤ with hL | hL
    · rw [hL]; simp
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    have hb' : L < b - (m : ℝ≥0∞) := lt_tsub_iff_right.mpr hb
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hb'
    refine liminf_le_of_frequently_le' (hfreq.mono fun r hr ↦ ?_)
    have hle : (m : ℝ≥0∞) ≤ b := le_trans le_add_self hb.le
    calc (oraclePointComplexity B (r + (k₁ + 2)) (realToEuclid1 t) : ℝ≥0∞) / (r : ℝ≥0∞) +
          (m : ℝ≥0∞)
        ≤ (b - (m : ℝ≥0∞)) + (m : ℝ≥0∞) := add_le_add_left hr.le _
      _ = b := tsub_add_cancel_of_le hle
  exact hlim2.trans (add_le_add_left (liminf_shift_div_le
    (fun r ↦ oraclePointComplexity B r (realToEuclid1 t)) (k₁ + 2)) (m : ℝ≥0∞))

end EffectiveHausdorffDimension

section HausdorffNullSetAndUpperBound

private lemma ediam_ball_le {α : Type*} [PseudoMetricSpace α] (x : α) {r : ℝ} :
    Metric.ediam (Metric.ball x r) ≤ 2 * ENNReal.ofReal r := by
  calc Metric.ediam (Metric.ball x r)
      ≤ ENNReal.ofReal (2 * r) := Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ by
        have htri := dist_triangle_right a b x
        rw [Metric.mem_ball] at ha hb
        linarith
    _ = 2 * ENNReal.ofReal r := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

private lemma hausdorffMeasure_effectiveDimH_lt_of_lt {d : ℕ} (A : Set ℕ) {t s : ℝ}
    (ht : 0 < t) (hts : t < s) :
    Measure.hausdorffMeasure s
      {x : EuclideanSpace ℝ (Fin d) | effectiveDimH A x < ENNReal.ofReal t} = 0 := by
  have hs : 0 < s := ht.trans hts
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | effectiveDimH A x < ENNReal.ofReal t}
  let ι : ℕ → Type := fun R ↦
    {rq : ℕ × (Fin d → ℚ) // R ≤ rq.1 ∧
      (oraclePrefixComplexity A (encodeRatVecBits rq.2) : ℝ) ≤ t * (rq.1 : ℝ)}
  let cov : ∀ R : ℕ, ι R → Set (EuclideanSpace ℝ (Fin d)) := fun _ rq ↦
    Metric.ball (ratVecToEuclidean rq.1.2) ((2 : ℝ)⁻¹ ^ rq.1.1)
  let δ : ℕ → ℝ≥0∞ := fun R ↦ 2 * (2 : ℝ≥0∞)⁻¹ ^ R
  have h2inv_lt : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr ENNReal.one_lt_two
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2inv_lt
    simpa [δ] using (ENNReal.Tendsto.const_mul hpow (Or.inr ENNReal.ofNat_ne_top))
  have hdiam : ∀ R : ℕ, ∀ i : ι R, Metric.ediam (cov R i) ≤ δ R := fun R i ↦ by
    have h1 : Metric.ediam (cov R i) ≤ 2 * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ i.1.1) :=
      ediam_ball_le _
    have h2 : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ i.1.1) = (2 : ℝ≥0∞)⁻¹ ^ i.1.1 := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    have h3 : (2 : ℝ≥0∞)⁻¹ ^ i.1.1 ≤ (2 : ℝ≥0∞)⁻¹ ^ R :=
      pow_le_pow_right_of_le_one' h2inv_lt.le i.2.1
    rw [h2] at h1
    exact h1.trans (mul_le_mul_right h3 2)
  have hcov : ∀ R : ℕ, E ⊆ ⋃ i : ι R, cov R i := fun R x hx ↦ by
    have hfreq : ∃ᶠ r : ℕ in atTop,
        (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞) < ENNReal.ofReal t :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hx
    obtain ⟨r, hr_ge, hr_lt⟩ := frequently_atTop.mp hfreq (max R 1)
    have hr_pos : 0 < r := by omega
    have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrt : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
    have hlt_mul : (oraclePointComplexity A r x : ℝ≥0∞) < ENNReal.ofReal (t * (r : ℝ)) := by
      rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast]
      exact (ENNReal.div_lt_iff (Or.inl hr0) (Or.inl hrt)).mp hr_lt
    have hle_real : (oraclePointComplexity A r x : ℝ) ≤ t * (r : ℝ) := by
      rw [← ENNReal.ofReal_natCast] at hlt_mul
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_mul).le
    obtain ⟨q, hq_dist, hq_eq⟩ := exists_ratVec_oraclePointComplexity_eq A r x
    refine Set.mem_iUnion.mpr ⟨⟨(r, q), ⟨by omega, by rwa [hq_eq]⟩⟩, ?_⟩
    simpa [cov, Metric.mem_ball] using hq_dist
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_tsum s E δ hδ cov
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  let ρ : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (s - t)
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]
    rw [← ENNReal.one_rpow (s - t)]
    exact ENNReal.rpow_lt_rpow h2inv_lt (sub_pos.mpr hts)
  have htsum_bound : ∀ R : ℕ,
      (∑' i : ι R, Metric.ediam (cov R i) ^ s) ≤
        (2 : ℝ≥0∞) ^ s * (ρ ^ R * (1 - ρ)⁻¹) := fun R ↦ by
    let Q : ℕ → Type := fun r ↦
      {q : Fin d → ℚ // (oraclePrefixComplexity A (encodeRatVecBits q) : ℝ) ≤ t * (r : ℝ)}
    let e : ι R ≃ Σ m : ℕ, Q (R + m) :=
      { toFun := fun i ↦ ⟨i.1.1 - R, ⟨i.1.2, by
          have : R + (i.1.1 - R) = i.1.1 := Nat.add_sub_cancel' i.2.1
          rw [this]; exact i.2.2⟩⟩
        invFun := fun p ↦ ⟨(R + p.1, p.2.1), ⟨Nat.le_add_right R p.1, p.2.2⟩⟩
        left_inv := fun i ↦ by
          ext : 1
          exact Prod.ext (Nat.add_sub_cancel' i.2.1) rfl
        right_inv := fun p ↦ by
          rcases p with ⟨m, ⟨q, hq⟩⟩
          ext
          · simp
          · simp }
    rw [← e.symm.tsum_eq (fun i ↦ Metric.ediam (cov R i) ^ s),
      tsum_sigma (fun m q ↦ Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s)]
    have hlayer : ∀ m : ℕ,
        (∑' q : Q (R + m), Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s) ≤
          (2 : ℝ≥0∞) ^ s * ρ ^ (R + m) := fun m ↦ by
      let r : ℕ := R + m
      have hterm : ∀ q : Q r,
          Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s ≤
            ((2 : ℝ≥0∞) ^ s * ρ ^ r) *
              (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexity A (encodeRatVecBits q.1) := fun q ↦ by
        have hed : Metric.ediam (cov R (e.symm ⟨m, q⟩)) ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ r := by
          have h1 : Metric.ediam (cov R (e.symm ⟨m, q⟩)) ≤
              2 * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) := ediam_ball_le _
          rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat] at h1
        have hpow_le : Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s ≤
            (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞)⁻¹ ^ r) ^ s := by
          calc Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s
              ≤ (2 * (2 : ℝ≥0∞)⁻¹ ^ r) ^ s := ENNReal.rpow_le_rpow hed hs.le
            _ = (2 : ℝ≥0∞) ^ s * ((2 : ℝ≥0∞)⁻¹ ^ r) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs.le
        refine hpow_le.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_right ?_ ((2 : ℝ≥0∞) ^ s)
        have hsplit : ((2 : ℝ≥0∞)⁻¹ ^ r) ^ s = ρ ^ r * (2 : ℝ≥0∞)⁻¹ ^ (t * (r : ℝ)) := by
          dsimp only [ρ]
          rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) r, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹ ^ (s - t)) r, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
              (ENNReal.inv_ne_top.mpr two_ne_zero)]
          congr 1; ring
        rw [hsplit]
        refine mul_le_mul_right ?_ (ρ ^ r)
        rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) (oraclePrefixComplexity A (encodeRatVecBits q.1))]
        exact ENNReal.rpow_le_rpow_of_exponent_ge h2inv_lt.le q.2
      calc (∑' q : Q r, Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s)
          ≤ ∑' q : Q r, ((2 : ℝ≥0∞) ^ s * ρ ^ r) *
              (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexity A (encodeRatVecBits q.1) := tsum_le_tsum hterm
        _ = ((2 : ℝ≥0∞) ^ s * ρ ^ r) *
              ∑' q : Q r, (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexity A (encodeRatVecBits q.1) :=
            ENNReal.tsum_mul_left
        _ ≤ ((2 : ℝ≥0∞) ^ s * ρ ^ r) *
              ∑' w : List Bool, (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexity A w := by
            refine mul_le_mul_right ?_ _
            exact tsum_comp_le_tsum_of_injective
              (encodeRatVecBits_injective.comp Subtype.val_injective)
              (fun w ↦ (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexity A w)
        _ ≤ ((2 : ℝ≥0∞) ^ s * ρ ^ r) * 1 :=
            mul_le_mul_right (tsum_ennreal_two_inv_pow_oraclePrefixComplexity_le_one A) _
        _ = (2 : ℝ≥0∞) ^ s * ρ ^ r := mul_one _
    calc (∑' m : ℕ, ∑' q : Q (R + m), Metric.ediam (cov R (e.symm ⟨m, q⟩)) ^ s)
        ≤ ∑' m : ℕ, (2 : ℝ≥0∞) ^ s * ρ ^ (R + m) := tsum_le_tsum hlayer
      _ = ∑' m : ℕ, ((2 : ℝ≥0∞) ^ s * ρ ^ R) * ρ ^ m :=
          tsum_congr fun m ↦ by rw [pow_add, mul_assoc]
      _ = ((2 : ℝ≥0∞) ^ s * ρ ^ R) * ∑' m : ℕ, ρ ^ m := ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞) ^ s * (ρ ^ R * (1 - ρ)⁻¹) := by rw [ENNReal.tsum_geometric, mul_assoc]
  have htend : Tendsto (fun R : ℕ ↦ (2 : ℝ≥0∞) ^ s * (ρ ^ R * (1 - ρ)⁻¹)) atTop (𝓝 0) := by
    have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ_lt
    have hinv_top : (1 - ρ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ_lt).ne'
    have h2s_top : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top
    have h1 := ENNReal.Tendsto.mul_const hpow (Or.inr hinv_top)
    rw [zero_mul] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr h2s_top)
  rw [← nonpos_iff_eq_zero]
  refine hmeas_le.trans ?_
  refine (liminf_le_liminf (Eventually.of_forall htsum_bound)).trans ?_
  rw [htend.liminf_eq]

/-- **Hausdorff Null-Set Theorem**: for every oracle `A : Set ℕ` and every `s > 0`, the set of
points in `EuclideanSpace ℝ (Fin d)` of effective Hausdorff dimension strictly less than `s` has
`s`-dimensional Hausdorff measure zero. -/
theorem hausdorffMeasure_effectiveDimH_lt_eq_zero {d : ℕ} (A : Set ℕ) {s : ℝ} (hs : 0 < s) :
    Measure.hausdorffMeasure s
      {x : EuclideanSpace ℝ (Fin d) | effectiveDimH A x < ENNReal.ofReal s} = 0 := by
  let Qpos : Set ℚ := {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) < s}
  have hsub : {x : EuclideanSpace ℝ (Fin d) | effectiveDimH A x < ENNReal.ofReal s} ⊆
      ⋃ q ∈ Qpos, {x : EuclideanSpace ℝ (Fin d) | effectiveDimH A x < ENNReal.ofReal (q : ℝ)} := by
    intro x hx
    have hx_top : effectiveDimH A x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hx le_top)
    have hx_lt : (effectiveDimH A x).toReal < s := by
      have h1 : ENNReal.ofReal (effectiveDimH A x).toReal < ENNReal.ofReal s := by
        rwa [ENNReal.ofReal_toReal hx_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hs).mp h1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hx_lt hs)
    have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    refine Set.mem_biUnion ⟨hq_pos, hq2⟩ ?_
    change effectiveDimH A x < ENNReal.ofReal (q : ℝ)
    rw [← ENNReal.ofReal_toReal hx_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr (lt_of_le_of_lt (le_max_left _ _) hq1)
  refine measure_mono_null hsub ((measure_biUnion_null_iff Qpos.to_countable).mpr fun q hq ↦ ?_)
  exact hausdorffMeasure_effectiveDimH_lt_of_lt A hq.1 hq.2

/-- **Effective Dimension Upper Bound on Classical Hausdorff Dimension**: for every set
`E : Set (EuclideanSpace ℝ (Fin d))` and every oracle `A : Set ℕ`,
$\dim_{\mathrm{H}}(E) \le \sup_{x \in E} \dim^A(x)$. -/
theorem dimH_le_iSup_effectiveDimH {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) (A : Set ℕ) :
    dimH E ≤ ⨆ x ∈ E, effectiveDimH A x := by
  refine dimH_le fun s hs ↦ ?_
  by_cases hs0 : s = 0
  · simp [hs0]
  have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
  by_contra hlt
  push Not at hlt
  have hsub : E ⊆ {x : EuclideanSpace ℝ (Fin d) | effectiveDimH A x < ENNReal.ofReal (s : ℝ)} := by
    intro x hx
    rw [ENNReal.ofReal_coe_nnreal]
    exact lt_of_le_of_lt (le_biSup (effectiveDimH A) hx) hlt
  have hzero : Measure.hausdorffMeasure (s : ℝ) E = 0 :=
    measure_mono_null hsub (hausdorffMeasure_effectiveDimH_lt_eq_zero A hs_pos)
  rw [hzero] at hs
  exact ENNReal.zero_ne_top hs

/-- In dimension `d ≥ 1`, the set of points in `EuclideanSpace ℝ (Fin d)` of effective Hausdorff
dimension strictly less than `d` has Lebesgue measure zero. -/
theorem volume_effectiveDimH_lt_eq_zero {d : ℕ} (hd : 1 ≤ d) (A : Set ℕ) :
    volume {x : EuclideanSpace ℝ (Fin d) | effectiveDimH A x < (d : ℝ≥0∞)} = 0 := by
  rw [EuclideanSpace.volume_eq_smul_hausdorffMeasure d, smul_apply, smul_eq_mul]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hzero := hausdorffMeasure_effectiveDimH_lt_eq_zero (d := d) A hd_pos
  rw [ENNReal.ofReal_natCast] at hzero
  rw [hzero, mul_zero]

end HausdorffNullSetAndUpperBound

section PointToSetPrinciple

private lemma exists_dyadic_ball_cover_of_hausdorffMeasure_zero {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : 0 < s)
    (hmeas : Measure.hausdorffMeasure s E = 0) (n : ℕ) :
    ∃ opt : ℕ → Option (ℕ × (Fin d → ℚ)),
      (∀ x ∈ E, ∃ i r q, opt i = some (r, q) ∧ n ≤ r ∧
        x ∈ Metric.ball (ratVecToEuclidean q) ((2 : ℝ)⁻¹ ^ r)) ∧
      (∑' i : ℕ, match opt i with
        | none => (0 : ℝ≥0∞)
        | some (r, _) => (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ))) ≤ (4 : ℝ≥0∞) ^ s + 1 := by
  have hρ_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (n + 2) :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  have hlt1 :
      (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin d))) (_ : E ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 2)),
        ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) < 1 := by
    have hle :
        (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin d))) (_ : E ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 2)),
          ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) ≤
        Measure.hausdorffMeasure s E := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le ((2 : ℝ≥0∞)⁻¹ ^ (n + 2)) hρ_pos le_rfl
    exact lt_of_le_of_lt (hle.trans_eq hmeas) zero_lt_one
  simp only [iInf_lt_iff] at hlt1
  rcases hlt1 with ⟨t, hcov, hdiam, hsum⟩
  have hpiece : ∀ i : ℕ, ∃ o : Option (ℕ × (Fin d → ℚ)),
      (∀ x ∈ t i, ∃ r q, o = some (r, q) ∧ n ≤ r ∧
        x ∈ Metric.ball (ratVecToEuclidean q) ((2 : ℝ)⁻¹ ^ r)) ∧
      (match o with
        | none => (0 : ℝ≥0∞)
        | some (r, _) => (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ))) ≤
        (4 : ℝ≥0∞) ^ s * (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) +
          (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
    intro i
    by_cases hne : (t i).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      by_cases h0 : Metric.ediam (t i) = 0
      · let r : ℕ := max n (Nat.ceil (((i + 1 : ℕ) : ℝ) / s))
        let q : Fin d → ℚ := dyadicApprox (r + dyadicShift d) x₀
        refine ⟨some (r, q), fun x hx ↦ ⟨r, q, rfl, le_max_left _ _, ?_⟩, ?_⟩
        · have heq : x = x₀ := by
            rw [← edist_eq_zero, ← nonpos_iff_eq_zero, ← h0]
            exact Metric.edist_le_ediam_of_mem hx hx₀
          rw [heq, Metric.mem_ball]
          exact dist_dyadicApprox_lt x₀ r
        · have hir : ((i + 1 : ℕ) : ℝ) ≤ s * (r : ℝ) := by
            have h1 : ((i + 1 : ℕ) : ℝ) / s ≤ (r : ℝ) := by
              have hc : ((i + 1 : ℕ) : ℝ) / s ≤ (Nat.ceil (((i + 1 : ℕ) : ℝ) / s) : ℝ) :=
                Nat.le_ceil _
              exact hc.trans (Nat.cast_le.mpr (le_max_right n _))
            exact (div_le_iff₀ hs).mp h1 |>.trans_eq (mul_comm _ _)
          have hpow : (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
            rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) (i + 1)]
            exact ENNReal.rpow_le_rpow_of_exponent_ge
              (ENNReal.inv_le_one.mpr one_le_two) hir
          exact hpow.trans le_add_self
      · have htop_ed : Metric.ediam (t i) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)) (hdiam i)
        let D : ℝ := (Metric.ediam (t i)).toReal
        have hD_pos : 0 < D := ENNReal.toReal_pos h0 htop_ed
        have hD_le : D ≤ (2 : ℝ)⁻¹ ^ (n + 2) := by
          have hle := hdiam i
          rw [← ENNReal.ofReal_toReal htop_ed,
            show (2 : ℝ≥0∞)⁻¹ ^ (n + 2) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 2)) by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
                ENNReal.ofReal_ofNat]] at hle
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
        have hex_m : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (m + 2) < D := by
          have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 2)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
              (tendsto_add_atTop_nat 2)
          exact ((tendsto_order.mp htend).2 D hD_pos).exists
        classical
        let r : ℕ := Nat.find hex_m
        have hr_lt : (2 : ℝ)⁻¹ ^ (r + 2) < D := Nat.find_spec hex_m
        have hn_lt_r : n < r := by
          by_contra hle
          push Not at hle
          have hpow : (2 : ℝ)⁻¹ ^ (n + 2) ≤ (2 : ℝ)⁻¹ ^ (r + 2) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith
        have hD_le_r : D ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by
          have hnot := Nat.find_min hex_m (show r - 1 < r by omega)
          rw [show r - 1 + 2 = r + 1 by omega] at hnot
          exact not_lt.mp hnot
        let q : Fin d → ℚ := dyadicApprox (r + dyadicShift d) x₀
        refine ⟨some (r, q), fun x hx ↦ ⟨r, q, rfl, le_of_lt hn_lt_r, ?_⟩, ?_⟩
        · rw [Metric.mem_ball]
          have hxx₀ : dist x x₀ ≤ D := by
            rw [dist_edist]
            exact ENNReal.toReal_mono htop_ed (Metric.edist_le_ediam_of_mem hx hx₀)
          have hx₀q : dist x₀ (ratVecToEuclidean q) < (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ r :=
            dist_dyadicApprox_lt_half x₀ r
          have h2 : (2 : ℝ)⁻¹ ^ (r + 1) + (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ r = (2 : ℝ)⁻¹ ^ r := by
            rw [pow_succ']; ring
          linarith [dist_triangle x x₀ (ratVecToEuclidean q)]
        · have h4D : (2 : ℝ)⁻¹ ^ r ≤ 4 * D := by
            have hpow : (2 : ℝ)⁻¹ ^ (r + 2) = (2 : ℝ)⁻¹ ^ r / 4 := by
              rw [pow_add]; norm_num; ring
            linarith
          have h4ed : (2 : ℝ≥0∞)⁻¹ ^ r ≤ 4 * Metric.ediam (t i) := by
            rw [← ENNReal.ofReal_toReal htop_ed,
              show (2 : ℝ≥0∞)⁻¹ ^ r = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) by
                rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
                  ENNReal.ofReal_ofNat],
              show (4 : ℝ≥0∞) * ENNReal.ofReal D = ENNReal.ofReal (4 * D) by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]]
            exact ENNReal.ofReal_le_ofReal h4D
          have hstep : (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ)) ≤ (4 : ℝ≥0∞) ^ s * Metric.ediam (t i) ^ s := by
            calc (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ))
                = ((2 : ℝ≥0∞)⁻¹ ^ r) ^ s := by
                  rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) r, ← ENNReal.rpow_mul, mul_comm]
              _ ≤ (4 * Metric.ediam (t i)) ^ s := ENNReal.rpow_le_rpow h4ed hs.le
              _ = (4 : ℝ≥0∞) ^ s * Metric.ediam (t i) ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs.le
          have hci : (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) = Metric.ediam (t i) ^ s :=
            ciSup_pos ⟨x₀, hx₀⟩
          rw [hci]
          exact hstep.trans le_self_add
    · refine ⟨none, fun x hx ↦ (hne ⟨x, hx⟩).elim, zero_le⟩
  choose opt hopt_cov hopt_wt using hpiece
  refine ⟨opt, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    obtain ⟨r, q, ho, hnr, hball⟩ := hopt_cov i x hi
    exact ⟨i, r, q, ho, hnr, hball⟩
  · have hgeom : (∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (i + 1)) = 1 := by
      have hrew : (fun i : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (i + 1)) =
          fun i : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ i := funext fun i ↦ by rw [pow_succ']
      rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    calc (∑' i : ℕ, match opt i with
            | none => (0 : ℝ≥0∞)
            | some (r, _) => (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ)))
        ≤ ∑' i : ℕ, ((4 : ℝ≥0∞) ^ s * (⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) +
            (2 : ℝ≥0∞)⁻¹ ^ (i + 1)) := tsum_le_tsum hopt_wt
      _ = (4 : ℝ≥0∞) ^ s * (∑' i : ℕ, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ s) +
            ∑' i : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ ≤ (4 : ℝ≥0∞) ^ s * 1 + 1 := by
          rw [hgeom]
          exact add_le_add_left (mul_le_mul_right hsum.le _) 1
      _ = (4 : ℝ≥0∞) ^ s + 1 := by rw [mul_one]

private lemma encard_level_le_two_pow {d : ℕ} (opt : ℕ → Option (ℕ × (Fin d → ℚ))) {s : ℝ}
    (hs_le : s ≤ (d : ℝ) + 1)
    (hwt : (∑' i : ℕ, match opt i with
      | none => (0 : ℝ≥0∞)
      | some (r, _) => (2 : ℝ≥0∞)⁻¹ ^ (s * (r : ℝ))) ≤ (4 : ℝ≥0∞) ^ s + 1)
    (r : ℕ) :
    {i : ℕ | ∃ q : Fin d → ℚ, opt i = some (r, q)}.encard ≤
      (2 ^ (Nat.ceil (s * (r : ℝ)) + 2 * d + 3) : ℕ) := by
  let k : ℕ := Nat.ceil (s * (r : ℝ))
  let Ir : Set ℕ := {i : ℕ | ∃ q : Fin d → ℚ, opt i = some (r, q)}
  have hsum_I : (Ir.encard : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k ≤ (2 : ℝ≥0∞) ^ (2 * d + 3) := by
    have h1 : (Ir.encard : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k = ∑' _ : Ir, (2 : ℝ≥0∞)⁻¹ ^ k := by
      rw [ENNReal.tsum_const, ENat.card_coe_set_eq]
    have h2 : (∑' _ : Ir, (2 : ℝ≥0∞)⁻¹ ^ k) =
        ∑' i : ℕ, Ir.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) i :=
      tsum_subtype Ir (fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ k)
    have h3 : (∑' i : ℕ, Ir.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ k) i) ≤
        ∑' i : ℕ, match opt i with
          | none => (0 : ℝ≥0∞)
          | some (r', _) => (2 : ℝ≥0∞)⁻¹ ^ (s * (r' : ℝ)) := by
      refine tsum_le_tsum fun i ↦ ?_
      by_cases hi : i ∈ Ir
      · obtain ⟨q, hq⟩ := hi
        rw [Set.indicator_of_mem (show i ∈ Ir from ⟨q, hq⟩), hq,
          ← ENNReal.rpow_natCast ((2 : ℝ≥0∞)⁻¹) k]
        exact ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.inv_le_one.mpr one_le_two)
          (Nat.le_ceil _)
      · rw [Set.indicator_of_notMem hi]
        exact zero_le
    have h4 : (4 : ℝ≥0∞) ^ s + 1 ≤ (2 : ℝ≥0∞) ^ (2 * d + 3) := by
      have h4_le : (4 : ℝ≥0∞) ^ s ≤ (4 : ℝ≥0∞) ^ ((d : ℝ) + 1) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hs_le
      have h4_nat : (4 : ℝ≥0∞) ^ ((d : ℝ) + 1) = ((4 ^ (d + 1) : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_add_one, ENNReal.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hnat : 4 ^ (d + 1) + 1 ≤ 2 ^ (2 * d + 3) := by
        have hpow : 4 ^ (d + 1) = 2 ^ (2 * d + 2) := by
          calc 4 ^ (d + 1) = (2 ^ 2) ^ (d + 1) := by norm_num
            _ = 2 ^ (2 * (d + 1)) := (pow_mul 2 2 (d + 1)).symm
            _ = 2 ^ (2 * d + 2) := by ring_nf
        have hpos : 1 ≤ 2 ^ (2 * d + 2) := Nat.one_le_pow _ _ (by omega)
        have hsucc : 2 ^ (2 * d + 3) = 2 ^ (2 * d + 2) + 2 ^ (2 * d + 2) := by
          rw [show 2 * d + 3 = (2 * d + 2) + 1 by omega, pow_succ]; omega
        omega
      calc (4 : ℝ≥0∞) ^ s + 1
          ≤ (4 : ℝ≥0∞) ^ ((d : ℝ) + 1) + 1 := add_le_add_left h4_le 1
        _ = ((4 ^ (d + 1) + 1 : ℕ) : ℝ≥0∞) := by rw [h4_nat, Nat.cast_add, Nat.cast_one]
        _ ≤ ((2 ^ (2 * d + 3) : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hnat
        _ = (2 : ℝ≥0∞) ^ (2 * d + 3) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (h1.trans h2).trans_le ((h3.trans hwt).trans h4)
  have hmul : (Ir.encard : ℝ≥0∞) ≤ ((2 ^ (k + 2 * d + 3) : ℕ) : ℝ≥0∞) := by
    have hcancel : (2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞) ^ k = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    calc (Ir.encard : ℝ≥0∞)
        = (Ir.encard : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ k * (2 : ℝ≥0∞) ^ k) := by rw [hcancel, mul_one]
      _ = ((Ir.encard : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k) * (2 : ℝ≥0∞) ^ k := (mul_assoc _ _ _).symm
      _ ≤ (2 : ℝ≥0∞) ^ (2 * d + 3) * (2 : ℝ≥0∞) ^ k := mul_le_mul_left hsum_I _
      _ = (2 : ℝ≥0∞) ^ (k + 2 * d + 3) := by rw [← pow_add]; congr 1; omega
      _ = ((2 ^ (k + 2 * d + 3) : ℕ) : ℝ≥0∞) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [← ENat.toENNReal_coe (2 ^ (k + 2 * d + 3))] at hmul
  exact ENat.toENNReal_le.mp hmul

private lemma oraclePointComplexity_encodeCover_le {d c_enc : ℕ}
    (s : ℕ → ℝ) (hs_pos : ∀ n : ℕ, 0 < s n) (hs_le_d : ∀ n : ℕ, s n ≤ (d : ℝ) + 1)
    (opt : ℕ → ℕ → Option (ℕ × (Fin d → ℚ)))
    (L : ℕ → ℕ → List ℕ)
    (hL_mem : ∀ m r i q, opt m i = some (r, q) → i ∈ L m r)
    (hL_len : ∀ m r, (L m r).length ≤ 2 ^ (Nat.ceil (s m * (r : ℝ)) + 2 * d + 3))
    (g : ℕ × ℕ → List Bool)
    (hg_def : ∀ p, g p = match (L p.1.unpair.1 p.1.unpair.2)[p.2]? with
      | none => []
      | some i =>
        match opt p.1.unpair.1 i with
        | none => []
        | some (_, q) => encodeRatVecBits q)
    (A : Set ℕ)
    (hc_enc : ∀ (n b j : ℕ), j < 2 ^ b →
      oraclePrefixComplexity A (g (n, j)) ≤ b + 2 * Nat.log2 n + 2 * Nat.log2 b + c_enc)
    (x : EuclideanSpace ℝ (Fin d)) {m r : ℕ} (hmr : m ≤ r)
    (hcov : ∃ i q, opt m i = some (r, q) ∧ dist x (ratVecToEuclidean q) < (2 : ℝ)⁻¹ ^ r) :
    (oraclePointComplexity A r x : ℝ≥0∞) ≤
      ENNReal.ofReal (s m * (r : ℝ)) +
        ((6 * Nat.log2 (r + 2) + (2 * d + 7 + 2 * Nat.log2 (d + 2) + c_enc + 1) : ℕ) : ℝ≥0∞) := by
  rcases hcov with ⟨i, q, ho, hdist⟩
  let bmr : ℕ := Nat.ceil (s m * (r : ℝ)) + 2 * d + 3
  have hi_mem : i ∈ L m r := hL_mem m r i q ho
  let j : ℕ := (L m r).idxOf i
  have hj_lt : j < (L m r).length := List.idxOf_lt_length_of_mem hi_mem
  have hj_pow : j < 2 ^ bmr := hj_lt.trans_le (hL_len m r)
  have hL_get : (L m r)[j]? = some i := by
    rw [List.getElem?_eq_getElem hj_lt, List.getElem_idxOf hj_lt]
  have hg_eq : g (Nat.pair m r, j) = encodeRatVecBits q := by
    simp only [hg_def, Nat.unpair_pair, hL_get, ho]
  have hcomp : oraclePointComplexity A r x ≤
      bmr + 2 * Nat.log2 (Nat.pair m r) + 2 * Nat.log2 bmr + c_enc := by
    calc oraclePointComplexity A r x
        ≤ oraclePrefixComplexity A (encodeRatVecBits q) := oraclePointComplexity_le hdist
      _ = oraclePrefixComplexity A (g (Nat.pair m r, j)) := by rw [hg_eq]
      _ ≤ bmr + 2 * Nat.log2 (Nat.pair m r) + 2 * Nat.log2 bmr + c_enc :=
          hc_enc (Nat.pair m r) bmr j hj_pow
  have hpair_le : Nat.pair m r ≤ (r + 1) * (r + 1) := by
    dsimp [Nat.pair]
    split_ifs <;> nlinarith
  have hlog_pair : 2 * Nat.log2 (Nat.pair m r) ≤ 4 * Nat.log2 (r + 2) + 2 := by
    have h1 := (log2_mono hpair_le).trans (log2_mul_le (r + 1) (r + 1))
    have h2 : Nat.log2 (r + 1) ≤ Nat.log2 (r + 2) := log2_mono (by omega)
    omega
  have hb_le : bmr ≤ (d + 2) * (r + 2) := by
    have hsm : s m * (r : ℝ) ≤ (((d + 1) * r : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_add_one]
      exact mul_le_mul_of_nonneg_right (hs_le_d m) (Nat.cast_nonneg r)
    have hceil : Nat.ceil (s m * (r : ℝ)) ≤ (d + 1) * r := Nat.ceil_le.mpr hsm
    dsimp only [bmr]
    nlinarith
  have hlog_b : 2 * Nat.log2 bmr ≤ 2 * Nat.log2 (r + 2) + 2 * Nat.log2 (d + 2) + 2 := by
    have h1 := (log2_mono hb_le).trans (log2_mul_le (d + 2) (r + 2))
    omega
  have hceil_enn :
      ((Nat.ceil (s m * (r : ℝ)) : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (s m * (r : ℝ)) + 1 := by
    have hlt : ((Nat.ceil (s m * (r : ℝ)) : ℕ) : ℝ) ≤ s m * (r : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (hs_pos m).le (Nat.cast_nonneg r))).le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (mul_nonneg (hs_pos m).le (Nat.cast_nonneg r)) zero_le_one]
    exact ENNReal.ofReal_le_ofReal hlt
  let C₀' : ℕ := 2 * d + 7 + 2 * Nat.log2 (d + 2) + c_enc
  have hnat_bound : oraclePointComplexity A r x ≤
      Nat.ceil (s m * (r : ℝ)) + (6 * Nat.log2 (r + 2) + C₀') := by
    dsimp only [C₀', bmr] at hcomp hlog_b ⊢
    omega
  calc (oraclePointComplexity A r x : ℝ≥0∞)
      ≤ ((Nat.ceil (s m * (r : ℝ)) + (6 * Nat.log2 (r + 2) + C₀') : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr hnat_bound
    _ = ((Nat.ceil (s m * (r : ℝ)) : ℕ) : ℝ≥0∞) +
          ((6 * Nat.log2 (r + 2) + C₀' : ℕ) : ℝ≥0∞) := Nat.cast_add _ _
    _ ≤ (ENNReal.ofReal (s m * (r : ℝ)) + 1) +
          ((6 * Nat.log2 (r + 2) + C₀' : ℕ) : ℝ≥0∞) :=
        add_le_add_left hceil_enn _
    _ = ENNReal.ofReal (s m * (r : ℝ)) +
          ((6 * Nat.log2 (r + 2) + (C₀' + 1) : ℕ) : ℝ≥0∞) := by
        rw [add_assoc]
        congr 1
        push_cast
        ring

private lemma effectiveDimH_le_of_cover_bound {d C₁ C₀ : ℕ}
    (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) {α : ℝ}
    (s : ℕ → ℝ) (hs_pos : ∀ n : ℕ, 0 < s n) (hs_anti : ∀ {n m : ℕ}, n ≤ m → s m ≤ s n)
    (htend_s : Tendsto s atTop (𝓝 α))
    (hcover : ∀ m : ℕ, ∃ r : ℕ, m ≤ r ∧
      (oraclePointComplexity A r x : ℝ≥0∞) ≤
        ENNReal.ofReal (s m * (r : ℝ)) + ((C₁ * Nat.log2 (r + 2) + C₀ : ℕ) : ℝ≥0∞)) :
    effectiveDimH A x ≤ ENNReal.ofReal α := by
  rw [effectiveDimH_def]
  refine le_of_forall_gt_imp_ge_of_dense fun b' hb' ↦ ?_
  rcases eq_or_ne b' ⊤ with rfl | hb'_top
  · exact le_top
  have htend_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (s n)) atTop (𝓝 (ENNReal.ofReal α)) :=
    ENNReal.tendsto_ofReal htend_s
  obtain ⟨n, hn_lt⟩ := ((tendsto_order.mp htend_enn).2 b' hb').exists
  have hε : 0 < b' - ENNReal.ofReal (s n) := tsub_pos_of_lt hn_lt
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_log_add_div_le C₁ C₀ hε)
  refine liminf_le_of_frequently_le' (frequently_atTop.mpr fun R ↦ ?_)
  let m : ℕ := max R (max n (max R₀ 1))
  have hm_R : R ≤ m := le_max_left _ _
  have hm_n : n ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_R₀ : R₀ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hm_1 : 1 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨r, hmr, hcomp_enn⟩ := hcover m
  have hr_pos : 1 ≤ r := hm_1.trans hmr
  have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr_pos)
  have hrt : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
  have hsm_le : s m ≤ s n := hs_anti hm_n
  refine ⟨r, hm_R.trans hmr, ?_⟩
  calc (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞)
      ≤ (ENNReal.ofReal (s m * (r : ℝ)) +
          ((C₁ * Nat.log2 (r + 2) + C₀ : ℕ) : ℝ≥0∞)) / (r : ℝ≥0∞) := by
        gcongr
    _ = ENNReal.ofReal (s m * (r : ℝ)) / (r : ℝ≥0∞) +
          ((C₁ * Nat.log2 (r + 2) + C₀ : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := ENNReal.add_div
    _ ≤ ENNReal.ofReal (s n * (r : ℝ)) / (r : ℝ≥0∞) + (b' - ENNReal.ofReal (s n)) := by
        refine add_le_add ?_ (hR₀ r (hm_R₀.trans hmr))
        gcongr
    _ = ENNReal.ofReal (s n) + (b' - ENNReal.ofReal (s n)) := by
        rw [ENNReal.ofReal_mul (hs_pos n).le, ENNReal.ofReal_natCast,
          ENNReal.mul_div_cancel_right hr0 hrt]
    _ = b' := add_tsub_cancel_of_le hn_lt.le

private lemma exists_dyadic_cover_family {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (hdim : dimH E < (d : ℝ≥0∞)) :
    let α : ℝ := (dimH E).toReal
    let s : ℕ → ℝ := fun n ↦ α + 1 / ((n : ℝ) + 1)
    ∃ opt : ℕ → ℕ → Option (ℕ × (Fin d → ℚ)),
      (∀ n : ℕ, ∀ x ∈ E, ∃ i r q, opt n i = some (r, q) ∧ n ≤ r ∧
        x ∈ Metric.ball (ratVecToEuclidean q) ((2 : ℝ)⁻¹ ^ r)) ∧
      (∀ n : ℕ, (∑' i : ℕ, match opt n i with
        | none => (0 : ℝ≥0∞)
        | some (r, _) => (2 : ℝ≥0∞)⁻¹ ^ (s n * (r : ℝ))) ≤ (4 : ℝ≥0∞) ^ (s n) + 1) := by
  intro α s
  have hdim_top : dimH E ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hdim le_top)
  have hα_nn : 0 ≤ α := ENNReal.toReal_nonneg
  have hinv_pos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦
    one_div_pos.mpr (Nat.cast_add_one_pos n)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ add_pos_of_nonneg_of_pos hα_nn (hinv_pos n)
  have hcov_all : ∀ n : ℕ, ∃ opt : ℕ → Option (ℕ × (Fin d → ℚ)),
      (∀ x ∈ E, ∃ i r q, opt i = some (r, q) ∧ n ≤ r ∧
        x ∈ Metric.ball (ratVecToEuclidean q) ((2 : ℝ)⁻¹ ^ r)) ∧
      (∑' i : ℕ, match opt i with
        | none => (0 : ℝ≥0∞)
        | some (r, _) => (2 : ℝ≥0∞)⁻¹ ^ (s n * (r : ℝ))) ≤ (4 : ℝ≥0∞) ^ (s n) + 1 := fun n ↦ by
    let sNN : ℝ≥0 := ⟨s n, (hs_pos n).le⟩
    have hlt : dimH E < (sNN : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hdim_top, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (hs_pos n)).mpr (lt_add_of_pos_right α (hinv_pos n))
    have hmeas : Measure.hausdorffMeasure (s n) E = 0 := by
      have hs_eq : (sNN : ℝ) = s n := rfl
      rw [← hs_eq]
      exact hausdorffMeasure_of_dimH_lt hlt
    exact exists_dyadic_ball_cover_of_hausdorffMeasure_zero (hs_pos n) hmeas n
  exact ⟨fun n ↦ (hcov_all n).choose, fun n ↦ (hcov_all n).choose_spec.1,
    fun n ↦ (hcov_all n).choose_spec.2⟩

/-- **Lutz–Lutz Point-to-Set Principle (Existence of an Optimal Oracle)**: for every set
`E : Set (EuclideanSpace ℝ (Fin d))`, there exists an oracle `A : Set ℕ` such that
$\sup_{x \in E} \dim^A(x) \le \dim_{\mathrm{H}}(E)$. -/
theorem exists_oracle_iSup_effectiveDimH_le_dimH {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ A : Set ℕ, (⨆ x ∈ E, effectiveDimH A x) ≤ dimH E := by
  by_cases hdim : (d : ℝ≥0∞) ≤ dimH E
  · exact ⟨∅, iSup₂_le fun x _ ↦ (effectiveDimH_le_dim ∅ x).trans hdim⟩
  push Not at hdim
  have hdim_top : dimH E ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hdim le_top)
  let α : ℝ := (dimH E).toReal
  have hα_nn : 0 ≤ α := ENNReal.toReal_nonneg
  have hα_lt : α < (d : ℝ) := by
    have h1 : ENNReal.ofReal α < ENNReal.ofReal (d : ℝ) := by
      rw [ENNReal.ofReal_toReal hdim_top, ENNReal.ofReal_natCast]; exact hdim
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp h1).1
  let s : ℕ → ℝ := fun n ↦ α + 1 / ((n : ℝ) + 1)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp only [s]; positivity
  have hs_le_d : ∀ n : ℕ, s n ≤ (d : ℝ) + 1 := fun n ↦ by
    dsimp only [s]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hs_anti : ∀ {n m : ℕ}, n ≤ m → s m ≤ s n := fun {n m} hnm ↦ by
    dsimp only [s]
    have h1 : ((n : ℝ) + 1) ≤ ((m : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hnm 1
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) h1]
  have htend_s : Tendsto s atTop (𝓝 α) := by
    rw [← add_zero α]
    exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨opt, hopt_cov, hopt_wt⟩ := exists_dyadic_cover_family E hdim
  have hI_card : ∀ n r : ℕ,
      {i : ℕ | ∃ q : Fin d → ℚ, opt n i = some (r, q)}.encard ≤
        (2 ^ (Nat.ceil (s n * (r : ℝ)) + 2 * d + 3) : ℕ) :=
    fun n r ↦ encard_level_le_two_pow (opt n) (hs_le_d n) (hopt_wt n) r
  have hI_fin : ∀ n r : ℕ, {i : ℕ | ∃ q : Fin d → ℚ, opt n i = some (r, q)}.Finite := fun n r ↦
    Set.encard_lt_top_iff.mp ((hI_card n r).trans_lt (ENat.natCast_lt_top _))
  let L : ℕ → ℕ → List ℕ := fun n r ↦ (hI_fin n r).toFinset.toList
  have hL_len : ∀ n r : ℕ, (L n r).length ≤ 2 ^ (Nat.ceil (s n * (r : ℝ)) + 2 * d + 3) :=
    fun n r ↦ by
      dsimp only [L]
      rw [Finset.length_toList]
      have hcard := hI_card n r
      rw [(hI_fin n r).encard_eq_coe_toFinset_card] at hcard
      exact Nat.cast_le.mp hcard
  let g : ℕ × ℕ → List Bool := fun p ↦
    match (L p.1.unpair.1 p.1.unpair.2)[p.2]? with
    | none => []
    | some i =>
      match opt p.1.unpair.1 i with
      | none => []
      | some (_, q) => encodeRatVecBits q
  let A : Set ℕ := encodeFunOracle (fun m ↦ g m.unpair)
  obtain ⟨c_enc, hc_enc⟩ := oraclePrefixComplexity_encodeFunOracle_pair_le
  refine ⟨A, iSup₂_le fun x hx ↦ ?_⟩
  rw [← ENNReal.ofReal_toReal hdim_top]
  exact effectiveDimH_le_of_cover_bound A x s hs_pos hs_anti htend_s fun m ↦ by
    obtain ⟨i, r, q, ho, hmr, hball⟩ := hopt_cov m x hx
    exact ⟨r, hmr, oraclePointComplexity_encodeCover_le s hs_pos hs_le_d opt L
      (fun m' r' i' q' ho' ↦ Finset.mem_toList.mpr ((hI_fin m' r').mem_toFinset.mpr ⟨q', ho'⟩))
      hL_len g (fun _ ↦ rfl) A (hc_enc g) x hmr ⟨i, q, ho, Metric.mem_ball.mp hball⟩⟩

/-- **Lutz–Lutz Point-to-Set Principle (Attainment)**: for every set
`E : Set (EuclideanSpace ℝ (Fin d))`, there exists an oracle `A : Set ℕ` such that
$\sup_{x \in E} \dim^A(x) = \dim_{\mathrm{H}}(E)$. -/
theorem exists_oracle_iSup_effectiveDimH_eq_dimH {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ A : Set ℕ, (⨆ x ∈ E, effectiveDimH A x) = dimH E := by
  obtain ⟨A, hle⟩ := exists_oracle_iSup_effectiveDimH_le_dimH E
  exact ⟨A, le_antisymm hle (dimH_le_iSup_effectiveDimH E A)⟩

/-- **Lutz–Lutz Point-to-Set Principle**: for every set
`E : Set (EuclideanSpace ℝ (Fin d))`,
$\dim_{\mathrm{H}}(E) = \min_{A \subseteq \mathbb{N}} \sup_{x \in E} \dim^A(x)$. -/
theorem pointToSet_dimH {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH E = ⨅ A : Set ℕ, ⨆ x ∈ E, effectiveDimH A x := by
  refine le_antisymm (le_iInf fun A ↦ dimH_le_iSup_effectiveDimH E A) ?_
  obtain ⟨A, hA⟩ := exists_oracle_iSup_effectiveDimH_le_dimH E
  exact iInf_le_of_le A hA

/-- The canonical embedding `Computability.realToEuclid1 : ℝ → EuclideanSpace ℝ (Fin 1)`
preserves Hausdorff dimension. -/
theorem dimH_realToEuclid1_image (S : Set ℝ) : dimH (realToEuclid1 '' S) = dimH S :=
  (Isometry.of_dist_eq fun a b ↦ by rw [dist_realToEuclid1, Real.dist_eq]).dimH_image S

/-- **Lutz–Lutz Point-to-Set Principle on `ℝ` (Attainment)**: for every set `S : Set ℝ`,
there exists an oracle `A : Set ℕ` such that
$\sup_{t \in S} \dim^A(\iota_1^{\mathbb{R}}(t)) = \dim_{\mathrm{H}}(S)$. -/
theorem exists_oracle_iSup_effectiveDimH_eq_dimH_real (S : Set ℝ) :
    ∃ A : Set ℕ, (⨆ t ∈ S, effectiveDimH A (realToEuclid1 t)) = dimH S := by
  obtain ⟨A, hA⟩ := exists_oracle_iSup_effectiveDimH_eq_dimH (realToEuclid1 '' S)
  exact ⟨A, by rwa [iSup_image, dimH_realToEuclid1_image] at hA⟩

/-- **Lutz–Lutz Point-to-Set Principle on `ℝ`**: for every set `S : Set ℝ`,
$\dim_{\mathrm{H}}(S) =
  \min_{A \subseteq \mathbb{N}} \sup_{t \in S} \dim^A(\iota_1^{\mathbb{R}}(t))$. -/
theorem pointToSet_dimH_real (S : Set ℝ) :
    dimH S = ⨅ A : Set ℕ, ⨆ t ∈ S, effectiveDimH A (realToEuclid1 t) := by
  rw [← dimH_realToEuclid1_image S, pointToSet_dimH]
  exact iInf_congr fun _ ↦ iSup_image

end PointToSetPrinciple

section OracleRandomness

/-- A point `x : EuclideanSpace ℝ (Fin d)` is *random relative to an oracle* `A : Set ℕ` if
$d r \le K_r^A(x) + c_1 \lfloor \log_2(r + 2) \rfloor + c_0$ for all $r \in \mathbb{N}$. -/
def IsOracleRandom {d : ℕ} (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ c₁ c₀ : ℕ, ∀ r : ℕ, d * r ≤ oraclePointComplexity A r x + c₁ * Nat.log2 (r + 2) + c₀

/-- Definitional equality unfolding `Computability.IsOracleRandom`. -/
lemma isOracleRandom_def {d : ℕ} (A : Set ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    IsOracleRandom A x =
      (∃ c₁ c₀ : ℕ, ∀ r : ℕ, d * r ≤ oraclePointComplexity A r x + c₁ * Nat.log2 (r + 2) + c₀) := by
  rfl

/-- Characterization of `Computability.IsOracleRandom`. -/
@[simp] lemma isOracleRandom_iff {d : ℕ} {A : Set ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    IsOracleRandom A x ↔
      ∃ c₁ c₀ : ℕ, ∀ r : ℕ, d * r ≤ oraclePointComplexity A r x + c₁ * Nat.log2 (r + 2) + c₀ := by
  rfl

/-- Every point `x : EuclideanSpace ℝ (Fin d)` that is random relative to `A` has relativized
effective Hausdorff dimension `d`. -/
theorem IsOracleRandom.effectiveDimH_eq {d : ℕ} {A : Set ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsOracleRandom A x) : effectiveDimH A x = (d : ℝ≥0∞) := by
  refine le_antisymm (effectiveDimH_le_dim A x) ?_
  obtain ⟨c₁, c₀, hrand⟩ := isOracleRandom_iff.mp hx
  rw [effectiveDimH_def]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  let ε : ℝ≥0∞ := (d : ℝ≥0∞) - b
  have hε_pos : 0 < ε := tsub_pos_of_lt hb
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top hd_top tsub_le_self
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_log_add_div_le c₁ c₀ hε_pos, eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩]
    with r hlog hr1
  have hr0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrt : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
  have hnat : d * r ≤ oraclePointComplexity A r x + (c₁ * Nat.log2 (r + 2) + c₀) := by
    have := hrand r; omega
  have hdiv : (d : ℝ≥0∞) ≤ (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞) + ε := by
    calc (d : ℝ≥0∞)
        = ((d * r : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := by
          rw [Nat.cast_mul, ENNReal.mul_div_cancel_right hr0 hrt]
      _ ≤ ((oraclePointComplexity A r x + (c₁ * Nat.log2 (r + 2) + c₀) : ℕ) : ℝ≥0∞) /
            (r : ℝ≥0∞) := by gcongr
      _ = (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞) +
            ((c₁ * Nat.log2 (r + 2) + c₀ : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) := by
          rw [Nat.cast_add, ENNReal.add_div]
      _ ≤ (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞) + ε := add_le_add_right hlog _
  have hadd : b + ε ≤ (oraclePointComplexity A r x : ℝ≥0∞) / (r : ℝ≥0∞) + ε := by
    rwa [add_tsub_cancel_of_le hb.le]
  exact (ENNReal.add_le_add_iff_right hε_top).mp hadd

/-- For a point `x : EuclideanSpace ℝ (Fin d)` that is random relative to `A`, the multi-scale
self-conditioned complexity $K_{r,t}^A(x \mid x)$ satisfies
$\bigl|K_{r,t}^A(x \mid x) - (r - t) d\bigr| \le c_1 \lfloor \log_2(r + 2) \rfloor + c_0$
for all $t \le r$. -/
theorem IsOracleRandom.abs_cond_self_sub_le_log {d : ℕ} {A : Set ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsOracleRandom A x) :
    ∃ c₁ c₀ : ℕ, ∀ r t : ℕ, t ≤ r →
      |(oraclePointComplexityCond A r t x x : ℤ) - (((r - t : ℕ) * d : ℕ) : ℤ)| ≤
        (c₁ : ℤ) * (Nat.log2 (r + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c_r1, c_r0, hrand⟩ := isOracleRandom_iff.mp hx
  obtain ⟨c_u, hup⟩ := oraclePointComplexity_le_dim_mul_add_log d
  obtain ⟨c_s1, c_s2, c_s0, hsym⟩ := abs_pointComplexity_cond_self_sub_le_log d
  let L : ℕ := Nat.log2 (Nat.ceil ‖x‖ + 2)
  let C_u : ℕ := d * L + 2 * (Nat.log2 (L + 2) + 2) + c_u
  let C_s : ℕ := c_s2 * Nat.log2 (L + 2) + c_s0
  refine ⟨c_s1 + c_r1 + 4, C_s + C_u + c_r0, fun r t htr ↦ ?_⟩
  have hlog_tr : Nat.log2 (t + 2) ≤ Nat.log2 (r + 2) := log2_mono (by omega)
  have hup_k : ∀ k : ℕ, oraclePointComplexity A k x ≤ d * k + 4 * Nat.log2 (k + 2) + C_u :=
    fun k ↦ by
      have h1 := hup A k x
      have h2 : Nat.log2 (k + L + 4) ≤ Nat.log2 (k + 2) + Nat.log2 (L + 2) + 2 := by
        rw [show k + L + 4 = (k + 2) + (L + 2) by omega]
        exact log2_add_le (k + 2) (L + 2)
      dsimp only [L, C_u] at h1 h2 ⊢
      omega
  have hr_up : oraclePointComplexity A r x ≤ d * r + 4 * Nat.log2 (r + 2) + C_u := hup_k r
  have ht_up : oraclePointComplexity A t x ≤ d * t + 4 * Nat.log2 (r + 2) + C_u := by
    have := hup_k t; omega
  have hr_lo : d * r ≤ oraclePointComplexity A r x + c_r1 * Nat.log2 (r + 2) + c_r0 := hrand r
  have ht_lo : d * t ≤ oraclePointComplexity A t x + c_r1 * Nat.log2 (r + 2) + c_r0 := by
    have := hrand t
    have := Nat.mul_le_mul_left c_r1 hlog_tr
    omega
  have hs_abs := abs_le.mp (hsym A x r t htr)
  have hsub : (((r - t : ℕ) * d : ℕ) : ℤ) = (d : ℤ) * (r : ℤ) - (d : ℤ) * (t : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub htr]
    ring
  zify at hr_up ht_up hr_lo ht_lo
  rw [hsub, abs_le]
  dsimp only [L, C_s] at hs_abs ⊢
  constructor <;> push_cast <;> linarith

end OracleRandomness

end Computability
