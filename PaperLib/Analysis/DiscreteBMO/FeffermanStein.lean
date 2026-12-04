module

public import PaperLib.Analysis.DiscreteBMO.BMO
public import PaperLib.Analysis.DiscreteBMO.GoodLambda

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Discrete Fefferman–Stein Sharp Maximal Inequality

Discrete Fefferman–Stein sharp-maximal `ℓ^p` inequality (`1 < p`) with explicit constant
`2 ^ (p ^ 2 + 3 * p + 1)` proved via truncated layer-cake absorption from the discrete good-`λ`
inequality, two-sided `ℓ^p` norm equivalences among `a`, `M^# a`, `M a`, `M' a`, and `M_d a`, and
concrete non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

* Discrete Fefferman–Stein inequalities (`1 < p`) with explicit constant `2 ^ (p ^ 2 + 3 * p + 1)`:
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalENorm_le_sharp`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp_of_tsum_lt_top`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalENorm_le_sharp_of_tsum_lt_top`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp_of_memℓp`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalENorm_le_sharp_of_memℓp`,
  `MeasureTheory.exists_tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp`,
  `MeasureTheory.exists_tsum_rpow_discreteDyadicMaximalENorm_le_sharp`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximalPos_le_sharp`,
  `MeasureTheory.tsum_rpow_discreteDyadicMaximal_le_sharp`,
  `MeasureTheory.lp_norm_discreteDyadicMaximalPos_le_sharp`,
  `MeasureTheory.lp_norm_discreteDyadicMaximal_le_sharp`.
* Two-sided `ℓ^p` norm equivalences with `M^#`:
  `MeasureTheory.lp_norm_discreteSharpMaximal_equiv_pos`,
  `MeasureTheory.lp_norm_discreteSharpMaximal_equiv`.
* Concrete non-vacuity and sharpness witnesses:
  `MeasureTheory.feffermanStein_witness_single_zero`, `MeasureTheory.not_feffermanStein_const_one`.
-/

@[expose] public section

open Finset Filter Set
open scoped BigOperators ENNReal

namespace MeasureTheory

private lemma tsum_rpow_ofReal_abs_lt_top_of_memℓp {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : ∑' k : ℤ, ENNReal.ofReal |a k| ^ p < ⊤ := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hs : Summable fun k : ℤ ↦ |a k| ^ p := by
    simpa only [Real.norm_eq_abs, htoReal] using ha.summable (by rw [htoReal]; exact hp)
  have htsum :
      (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) = ENNReal.ofReal (∑' k : ℤ, |a k| ^ p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
    exact tsum_congr fun k ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le
  rw [htsum]
  exact ENNReal.ofReal_lt_top

private lemma bdd_abs_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : ∃ B : ℝ, ∀ k : ℤ, |a k| ≤ B := by
  obtain ⟨B, hB⟩ := (ha.of_exponent_ge le_top).bddAbove
  refine ⟨B, fun k ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using hB ⟨k, rfl⟩

private lemma tsum_rpow_lt_top_of_lp_bound {F : (ℤ → ℝ) → ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hbound : ∃ C > 0, ∀ a : ℤ → ℝ, (∑' m : ℤ, F a m ^ p) ^ (1 / p) ≤
      ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p))
    {a : ℤ → ℝ} (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, F a m ^ p < ⊤ := by
  obtain ⟨_, _, hC⟩ := hbound
  have ha_top := tsum_rpow_ofReal_abs_lt_top_of_memℓp hp ha
  have hrpow := (hC a).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ha_top.ne))
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hrpow
  exact lt_irrefl ⊤ hrpow

private lemma discreteUncenteredMaximalENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteUncenteredMaximalENorm a m < ⊤ := by
  obtain ⟨B, hB⟩ := bdd_abs_of_memℓp ha
  exact (discreteUncenteredMaximalENorm_le_of_bdd hB m).trans_lt ENNReal.ofReal_lt_top

private lemma discreteDyadicMaximalENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteDyadicMaximalENorm a m < ⊤ :=
  (discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm a m).trans_lt
    (discreteUncenteredMaximalENorm_lt_top_of_memℓp ha m)

private lemma discreteDyadicMaximalPosENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteDyadicMaximalPosENorm a m < ⊤ :=
  (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m).trans_lt
    (discreteDyadicMaximalENorm_lt_top_of_memℓp ha m)

private lemma discreteSharpMaximalENorm_lt_top_of_memℓp {p : ℝ} {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) (m : ℤ) :
    discreteSharpMaximalENorm a m < ⊤ :=
  (discreteSharpMaximalENorm_le_two_mul_discreteUncenteredMaximalENorm a m).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (discreteUncenteredMaximalENorm_lt_top_of_memℓp ha m))

/-! ### 3. Discrete Fefferman–Stein Sharp Maximal Inequality -/

private lemma feffermanStein_core {M : (ℤ → ℝ) → ℤ → ℝ≥0∞} {p : ℝ} (hp : 1 < p)
    {a : ℤ → ℝ} (hfin : ∑' m : ℤ, M a m ^ p < ⊤)
    (hgood : ∀ {γ lam : ℝ}, 0 < γ → 0 < lam →
      Measure.count {n : ℤ | ENNReal.ofReal (2 * lam) < M a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * lam)} ≤
        ENNReal.ofReal (2 * γ) * Measure.count {n : ℤ | ENNReal.ofReal lam < M a n}) :
    ∑' m : ℤ, M a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) * ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set m : ℝ → ℝ≥0∞ := fun t ↦ Measure.count {n : ℤ | ENNReal.ofReal t < M a n}
  set σ : ℝ → ℝ≥0∞ :=
    fun t ↦ Measure.count {n : ℤ | ENNReal.ofReal t < discreteSharpMaximalENorm a n}
  set w : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (p - 1))
  set I : ℝ → ℝ≥0∞ := fun N ↦ ∫⁻ t in Set.Ioo (0 : ℝ) N, m t * w t
  set J : ℝ≥0∞ := ∫⁻ t in Set.Ioi (0 : ℝ), σ t * w t
  set γ : ℝ := (2 : ℝ) ^ (-(p + 2))
  have hγ : 0 < γ := by positivity
  have hσ_anti : Antitone σ := fun s t hst ↦ measure_mono fun n (hn : ENNReal.ofReal t < _) ↦
    (ENNReal.ofReal_le_ofReal hst).trans_lt hn
  have hlevel : ∀ s : ℝ, 0 < s → m (2 * s) ≤ 2 * ENNReal.ofReal γ * m s + σ (γ * s) := by
    intro s hs
    have hcov : {n : ℤ | ENNReal.ofReal (2 * s) < M a n} ⊆
        {n : ℤ | ENNReal.ofReal (2 * s) < M a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * s)} ∪
          {n : ℤ | ENNReal.ofReal (γ * s) < discreteSharpMaximalENorm a n} := by
      intro n hn
      rcases le_or_gt (discreteSharpMaximalENorm a n) (ENNReal.ofReal (γ * s)) with hle | hgt
      · left; exact ⟨hn, hle⟩
      · right; exact hgt
    have hmeas_union : m (2 * s) ≤
        Measure.count {n : ℤ | ENNReal.ofReal (2 * s) < M a n ∧
          discreteSharpMaximalENorm a n ≤ ENNReal.ofReal (γ * s)} +
        Measure.count {n : ℤ | ENNReal.ofReal (γ * s) < discreteSharpMaximalENorm a n} :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hgood' := hgood hγ hs
    have h2γ : ENNReal.ofReal (2 * γ) = 2 * ENNReal.ofReal γ := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2γ] at hgood'
    exact hmeas_union.trans (add_le_add hgood' le_rfl)
  have hJ : ∫⁻ s in Set.Ioi (0 : ℝ), σ (γ * s) * w s = ENNReal.ofReal (γ ^ (-p)) * J := by
    rw [TauCeti.setLIntegral_comp_mul_left_mul_rpow σ hγ measurableSet_Ioi (S := Set.Ioi 0)
      (fun s ↦ (mul_pos_iff_of_pos_left hγ).symm) Set.Ioi_subset_Ici_self (p - 1),
      sub_add_cancel]
  have hconst : ENNReal.ofReal (2 ^ p) * ((2 : ℝ≥0∞) * ENNReal.ofReal γ) = 2⁻¹ := by
    have h2 : (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (-(p + 2))) = 2⁻¹ := by
      calc
        (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (-(p + 2)))
          = (2 : ℝ) ^ p * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(p + 2))) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (p + (1 + -(p + 2))) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ (-1 : ℝ) := by congr 1; ring
        _ = 2⁻¹ := Real.rpow_neg_one 2
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity), h2, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have hcake_M : ∑' n : ℤ, M a n ^ p = ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), m t * w t := by
    rw [← lintegral_count]
    exact TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Measure.count
      (measurable_of_countable (M a)).aemeasurable hp0
  have hcake_S : ∑' n : ℤ, discreteSharpMaximalENorm a n ^ p = ENNReal.ofReal p * J := by
    rw [← lintegral_count]
    exact TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Measure.count
      (measurable_of_countable (discreteSharpMaximalENorm a)).aemeasurable hp0
  have hI_bound : ∀ N : ℕ,
      I N ≤ 2 * (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)) := by
    intro N
    have hstep := TauCeti.setLIntegral_Ioo_mul_rpow_le_inv_two_mul_add hγ N.cast_nonneg
      hσ_anti.measurable hlevel hJ hconst
    have hIN_ne_top : I N ≠ ⊤ := by
      have hle_tot : ENNReal.ofReal p * I N ≤ ∑' n : ℤ, M a n ^ p := by
        rw [hcake_M]
        exact mul_le_mul' le_rfl (lintegral_mono_set Set.Ioo_subset_Ioi_self)
      by_contra htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp0).ne'] at hle_tot
      exact lt_irrefl ⊤ (hle_tot.trans_lt hfin)
    have hhalf : (2 : ℝ≥0∞)⁻¹ * I N ≠ ⊤ := ENNReal.mul_ne_top (by simp) hIN_ne_top
    have hsum_le : (2 : ℝ≥0∞)⁻¹ * I N + 2⁻¹ * I N ≤
        2⁻¹ * I N + ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J) := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact hstep
    calc
      I N = 2 * (2⁻¹ * I N) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ ≤ 2 * (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J)) :=
          mul_le_mul' le_rfl (ENNReal.le_of_add_le_add_left hhalf hsum_le)
  have hIoi : Set.Ioi (0 : ℝ) = ⋃ N : ℕ, Set.Ioo (0 : ℝ) (N : ℝ) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
    exact ⟨fun ht ↦ (exists_nat_gt t).imp fun N hN ↦ ⟨ht, hN⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  have hdir : Directed (· ⊆ ·) fun N : ℕ ↦ Set.Ioo (0 : ℝ) (N : ℝ) :=
    Monotone.directed_le fun _ _ h ↦ Set.Ioo_subset_Ioo_right (by exact_mod_cast h)
  have hconst_p : ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) =
      2 * (ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (γ ^ (-p))) := by
    have hγp : γ ^ (-p) = (2 : ℝ) ^ (p ^ 2 + 2 * p) := by
      dsimp only [γ]
      rw [← Real.rpow_mul zero_le_two]
      congr 1
      ring
    have hreal : (2 : ℝ) ^ (p ^ 2 + 3 * p + 1) = 2 * ((2 : ℝ) ^ p * γ ^ (-p)) := by
      calc
        (2 : ℝ) ^ (p ^ 2 + 3 * p + 1)
          = (2 : ℝ) ^ (1 + (p + (p ^ 2 + 2 * p))) := by congr 1; ring
        _ = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ p * (2 : ℝ) ^ (p ^ 2 + 2 * p)) := by
            rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
        _ = 2 * ((2 : ℝ) ^ p * γ ^ (-p)) := by rw [Real.rpow_one, hγp]
    rw [hreal, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]
  calc
    ∑' n : ℤ, M a n ^ p = ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), m t * w t := hcake_M
    _ = ENNReal.ofReal p * ⨆ N : ℕ, I N := by rw [hIoi, setLIntegral_iUnion_of_directed _ hdir]
    _ ≤ ENNReal.ofReal p * (2 * (ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (γ ^ (-p)) * J))) :=
        mul_le_mul' le_rfl (iSup_le hI_bound)
    _ = (2 * (ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (γ ^ (-p)))) * (ENNReal.ofReal p * J) := by
        ring
    _ = ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) * ∑' n : ℤ, discreteSharpMaximalENorm a n ^ p := by
        rw [hconst_p, hcake_S]

/-- Discrete Fefferman–Stein inequality for `discreteDyadicMaximalPosENorm` under finite `ℓ^p`
energy of `M_d^{(1)} a` (`1 < p`). -/
theorem tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp_of_tsum_lt_top {p : ℝ} (hp : 1 < p)
    {a : ℤ → ℝ} (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) :
    ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) *
        ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p :=
  feffermanStein_core hp ha fun hγ hlam ↦
    count_lt_discreteDyadicMaximalPosENorm_and_sharp_le hp.le
      (memℓp_of_tsum_rpow_discreteDyadicMaximalPosENorm (zero_lt_one.trans hp) ha) hγ hlam

/-- Discrete Fefferman–Stein inequality (`\label{thm:discrete-bmo-fs}`) for
`discreteDyadicMaximalPosENorm`: for `1 < p` and `a ∈ ℓ^p(ℤ)`,
`∑' m, (M_d^{(1)} a m)^p ≤ 2^(p^2 + 3p + 1) ∑' m, (M^# a m)^p` in `ℝ≥0∞`. -/
theorem tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) *
        ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p :=
  tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp_of_tsum_lt_top hp
    (tsum_rpow_lt_top_of_lp_bound (zero_lt_one.trans hp) (discreteDyadicMaximalPos_lp_bound hp) ha)

/-- Existential-constant form of the discrete Fefferman–Stein inequality for
`discreteDyadicMaximalPosENorm`. -/
theorem exists_tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ, Memℓp a (ENNReal.ofReal p) →
      ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p ≤
        ENNReal.ofReal C * ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p :=
  ⟨2 ^ (p ^ 2 + 3 * p + 1), by positivity, fun _ ha ↦
    tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp hp ha⟩

/-- Discrete Fefferman–Stein inequality for `discreteDyadicMaximalENorm` under finite `ℓ^p`
energy of `M_d^{(0)} a` (`1 < p`). -/
theorem tsum_rpow_discreteDyadicMaximalENorm_le_sharp_of_tsum_lt_top {p : ℝ} (hp : 1 < p)
    {a : ℤ → ℝ} (ha : ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p < ⊤) :
    ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) *
        ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p :=
  feffermanStein_core hp ha fun hγ hlam ↦
    count_lt_discreteDyadicMaximalENorm_and_sharp_le hp.le
      (memℓp_of_tsum_rpow_discreteDyadicMaximalENorm (zero_lt_one.trans hp) ha) hγ hlam

/-- Discrete Fefferman–Stein inequality (`\label{thm:discrete-bmo-fs}`) for
`discreteDyadicMaximalENorm`: for `1 < p` and `a ∈ ℓ^p(ℤ)`,
`∑' m, (M_d^{(0)} a m)^p ≤ 2^(p^2 + 3p + 1) ∑' m, (M^# a m)^p` in `ℝ≥0∞`. -/
theorem tsum_rpow_discreteDyadicMaximalENorm_le_sharp {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) *
        ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p :=
  tsum_rpow_discreteDyadicMaximalENorm_le_sharp_of_tsum_lt_top hp
    (tsum_rpow_lt_top_of_lp_bound (zero_lt_one.trans hp) (discreteDyadicMaximal_lp_bound hp) ha)

/-- Existential-constant form of the discrete Fefferman–Stein inequality for
`discreteDyadicMaximalENorm`. -/
theorem exists_tsum_rpow_discreteDyadicMaximalENorm_le_sharp {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ, Memℓp a (ENNReal.ofReal p) →
      ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p ≤
        ENNReal.ofReal C * ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p :=
  ⟨2 ^ (p ^ 2 + 3 * p + 1), by positivity, fun _ ha ↦
    tsum_rpow_discreteDyadicMaximalENorm_le_sharp hp ha⟩

private lemma ofReal_tsum_toReal_rpow_eq' {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hfin : ∀ m, F m < ⊤) (hmem : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p)) :
    ENNReal.ofReal (∑' m : ℤ, (F m).toReal ^ p) = ∑' m : ℤ, F m ^ p := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hs : Summable fun m : ℤ ↦ (F m).toReal ^ p := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, htoReal] using
      hmem.summable (by rw [htoReal]; exact hp)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) hs]
  refine tsum_congr fun m ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ENNReal.ofReal_toReal (hfin m).ne]

/-- Discrete Fefferman–Stein inequality for `discreteDyadicMaximalPosENorm` assuming
`a ∈ ℓ^{p₀}(ℤ)` and `M_d^{(1)} a ∈ ℓ^p(ℤ)` (`1 < p`). -/
theorem tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp_of_memℓp {p p₀ : ℝ} (hp : 1 < p)
    {a : ℤ → ℝ} (ha₀ : Memℓp a (ENNReal.ofReal p₀))
    (hmd : Memℓp (discreteDyadicMaximalPos a) (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) *
        ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p := by
  have hfin : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤ := by
    rw [← ofReal_tsum_toReal_rpow_eq' (zero_lt_one.trans hp)
      (discreteDyadicMaximalPosENorm_lt_top_of_memℓp ha₀) hmd]
    exact ENNReal.ofReal_lt_top
  exact tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp_of_tsum_lt_top hp hfin

/-- Discrete Fefferman–Stein inequality for `discreteDyadicMaximalENorm` assuming
`a ∈ ℓ^{p₀}(ℤ)` and `M_d^{(0)} a ∈ ℓ^p(ℤ)` (`1 < p`). -/
theorem tsum_rpow_discreteDyadicMaximalENorm_le_sharp_of_memℓp {p p₀ : ℝ} (hp : 1 < p)
    {a : ℤ → ℝ} (ha₀ : Memℓp a (ENNReal.ofReal p₀))
    (hmd : Memℓp (discreteDyadicMaximal a) (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p ≤
      ENNReal.ofReal (2 ^ (p ^ 2 + 3 * p + 1)) *
        ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p := by
  have hfin : ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p < ⊤ := by
    rw [← ofReal_tsum_toReal_rpow_eq' (zero_lt_one.trans hp)
      (discreteDyadicMaximalENorm_lt_top_of_memℓp ha₀) hmd]
    exact ENNReal.ofReal_lt_top
  exact tsum_rpow_discreteDyadicMaximalENorm_le_sharp_of_tsum_lt_top hp hfin

private lemma real_tsum_rpow_le_of_ennreal {a : ℤ → ℝ} {F : ℤ → ℝ≥0∞} {p C : ℝ} (hp : 0 < p)
    (hC : 0 ≤ C) (hF_fin : ∀ m, F m < ⊤) (hS_fin : ∀ m, discreteSharpMaximalENorm a m < ⊤)
    (hF_mem : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p))
    (hS_mem : Memℓp (discreteSharpMaximal a) (ENNReal.ofReal p))
    (hle : ∑' m : ℤ, F m ^ p ≤ ENNReal.ofReal C * ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p) :
    ∑' m : ℤ, (F m).toReal ^ p ≤ C * ∑' m : ℤ, discreteSharpMaximal a m ^ p := by
  rw [← ofReal_tsum_toReal_rpow_eq' hp hF_fin hF_mem,
    ← ofReal_tsum_toReal_rpow_eq' hp hS_fin hS_mem, ← ENNReal.ofReal_mul hC] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC (tsum_nonneg fun _ ↦ Real.rpow_nonneg (discreteSharpMaximal_nonneg a _) _))).mp
    hle

/-- Real-valued `tsum` Fefferman–Stein inequality for `discreteDyadicMaximalPos` (`1 < p`,
`a ∈ ℓ^p(ℤ)`). -/
theorem tsum_rpow_discreteDyadicMaximalPos_le_sharp {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteDyadicMaximalPos a m ^ p ≤
      2 ^ (p ^ 2 + 3 * p + 1) * ∑' m : ℤ, discreteSharpMaximal a m ^ p :=
  real_tsum_rpow_le_of_ennreal (zero_lt_one.trans hp) (by positivity)
    (discreteDyadicMaximalPosENorm_lt_top_of_memℓp ha)
    (discreteSharpMaximalENorm_lt_top_of_memℓp ha)
    (memℓp_discreteDyadicMaximalPos hp ha) (memℓp_discreteSharpMaximal hp ha)
    (tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp hp ha)

/-- Real-valued `tsum` Fefferman–Stein inequality for `discreteDyadicMaximal` (`1 < p`,
`a ∈ ℓ^p(ℤ)`). -/
theorem tsum_rpow_discreteDyadicMaximal_le_sharp {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ∑' m : ℤ, discreteDyadicMaximal a m ^ p ≤
      2 ^ (p ^ 2 + 3 * p + 1) * ∑' m : ℤ, discreteSharpMaximal a m ^ p :=
  real_tsum_rpow_le_of_ennreal (zero_lt_one.trans hp) (by positivity)
    (discreteDyadicMaximalENorm_lt_top_of_memℓp ha)
    (discreteSharpMaximalENorm_lt_top_of_memℓp ha)
    (memℓp_discreteDyadicMaximal hp ha) (memℓp_discreteSharpMaximal hp ha)
    (tsum_rpow_discreteDyadicMaximalENorm_le_sharp hp ha)

private lemma lp_norm_le_rpow_of_tsum_rpow_le {f g : ℤ → ℝ} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf0 : ∀ m, 0 ≤ f m) (hg0 : ∀ m, 0 ≤ g m)
    (hf : Memℓp f (ENNReal.ofReal p)) (hg : Memℓp g (ENNReal.ofReal p))
    (hle : ∑' m : ℤ, f m ^ p ≤ C * ∑' m : ℤ, g m ^ p) :
    ‖(⟨f, hf⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      C ^ (1 / p) * ‖(⟨g, hg⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact hp
  rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
  simp only [Real.norm_eq_abs, htoReal]
  have hf_eq : (∑' m : ℤ, |f m| ^ p) = ∑' m : ℤ, f m ^ p :=
    tsum_congr fun m ↦ by rw [abs_of_nonneg (hf0 m)]
  have hg_eq : (∑' m : ℤ, |g m| ^ p) = ∑' m : ℤ, g m ^ p :=
    tsum_congr fun m ↦ by rw [abs_of_nonneg (hg0 m)]
  rw [hf_eq, hg_eq, ← Real.mul_rpow hC (tsum_nonneg fun m ↦ Real.rpow_nonneg (hg0 m) p)]
  exact Real.rpow_le_rpow (tsum_nonneg fun m ↦ Real.rpow_nonneg (hf0 m) p) hle
    (one_div_nonneg.mpr hp.le)

/-- `lp` norm Fefferman–Stein inequality for `discreteDyadicMaximalPos` (`1 < p`, `a ∈ ℓ^p(ℤ)`).
-/
theorem lp_norm_discreteDyadicMaximalPos_le_sharp {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
  lp_norm_le_rpow_of_tsum_rpow_le (zero_lt_one.trans hp) (by positivity)
    (discreteDyadicMaximalPos_nonneg a) (discreteSharpMaximal_nonneg a)
    (memℓp_discreteDyadicMaximalPos hp ha) (memℓp_discreteSharpMaximal hp ha)
    (tsum_rpow_discreteDyadicMaximalPos_le_sharp hp ha)

/-- `lp` norm Fefferman–Stein inequality for `discreteDyadicMaximal` (`1 < p`, `a ∈ ℓ^p(ℤ)`). -/
theorem lp_norm_discreteDyadicMaximal_le_sharp {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
  lp_norm_le_rpow_of_tsum_rpow_le (zero_lt_one.trans hp) (by positivity)
    (discreteDyadicMaximal_nonneg a) (discreteSharpMaximal_nonneg a)
    (memℓp_discreteDyadicMaximal hp ha) (memℓp_discreteSharpMaximal hp ha)
    (tsum_rpow_discreteDyadicMaximal_le_sharp hp ha)

/-! ### 4. Two-Sided `ℓ^p` Equivalence with the Sharp Maximal Operator -/

private lemma lp_norm_le_const_mul_of_forall {f g : ℤ → ℝ} {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hf : Memℓp f (ENNReal.ofReal p)) (hg : Memℓp g (ENNReal.ofReal p))
    (hfg : ∀ m : ℤ, |f m| ≤ c * |g m|) :
    ‖(⟨f, hf⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      c * ‖(⟨g, hg⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  let lf : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := ⟨f, hf⟩
  let lg : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := ⟨g, hg⟩
  have hmono : ‖lf‖ ≤ ‖c • lg‖ := lp.norm_mono hp_ne fun m ↦ by
    change |f m| ≤ |c * g m|
    rw [abs_mul, abs_of_nonneg hc]
    exact hfg m
  have hsmul : ‖c • lg‖ = c * ‖lg‖ := by
    rw [lp.norm_const_smul hp_ne, Real.norm_eq_abs, abs_of_nonneg hc]
  exact hmono.trans_eq hsmul

private lemma lp_norm_sharp_equiv_common {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    (1 / 2 : ℝ) * ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      2 * ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
    lp_norm_le_const_mul_of_forall hp0 zero_le_two _ _ fun m ↦ by
      rw [abs_of_nonneg (discreteSharpMaximal_nonneg a m),
        abs_of_nonneg (discreteUncenteredMaximal_nonneg a m)]
      exact discreteSharpMaximal_le_two_mul_discreteUncenteredMaximal
        (discreteUncenteredMaximalENorm_lt_top_of_memℓp ha m)
  have h2 : ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
    lp_norm_le_const_mul_of_forall hp0 zero_le_three _ _ fun m ↦ by
      rw [abs_of_nonneg (discreteUncenteredMaximal_nonneg a m),
        abs_of_nonneg (discreteCenteredPosMaximal_nonneg a m)]
      exact discreteUncenteredMaximal_le_three_mul_discreteCenteredPosMaximal a m
  exact ⟨by linarith, h2⟩

/-- Two-sided `ℓ^p` norm equivalence (`\label{cor:discrete-bmo-fs-equiv}`) with `M_d^{(1)}`:
`(1 / 2) ‖M^# a‖_{ℓ^p} ≤ ‖M a‖_{ℓ^p} ≤ 3 ‖M' a‖_{ℓ^p} ≤ 3^{1 + 1/p} · 4 ‖M_d^{(1)} a‖_{ℓ^p}
≤ 3^{1 + 1/p} · 4 C_p^{1/p} ‖M^# a‖_{ℓ^p}` and
`‖a‖_{ℓ^p} ≤ 2 ‖M_d^{(1)} a‖_{ℓ^p} ≤ 2 C_p^{1/p} ‖M^# a‖_{ℓ^p}`, where `C_p = 2^{p^2 + 3p + 1}`. -/
theorem lp_norm_discreteSharpMaximal_equiv_pos {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    (1 / 2 : ℝ) * ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 ^ (1 + 1 / p) * 4 *
        ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      2 * ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      2 * (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨h1, h2⟩ := lp_norm_sharp_equiv_common hp ha
  have hMd_top : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤ :=
    tsum_rpow_lt_top_of_lp_bound hp0 (discreteDyadicMaximalPos_lp_bound hp) ha
  have hM'_le := lp_norm_discreteCenteredPosMaximal_le_dyadic hp hMd_top
  have h3 : 3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 ^ (1 + 1 / p) * 4 *
        ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
    have hpow : (3 : ℝ) ^ (1 + 1 / p) = 3 * (3 : ℝ) ^ (1 / p) := by
      rw [Real.rpow_add zero_lt_three, Real.rpow_one]
    calc
      3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
            lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖
        ≤ 3 * ((3 : ℝ) ^ (1 / p) * 4 *
            ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
              lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖) :=
          mul_le_mul_of_nonneg_left hM'_le zero_le_three
      _ = 3 ^ (1 + 1 / p) * 4 *
            ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
              lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by rw [hpow]; ring
  have h4 := lp_norm_discreteDyadicMaximalPos_le_sharp hp ha
  have ha_le : ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      2 * ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
    lp_norm_le_const_mul_of_forall hp0 zero_le_two _ _ fun m ↦ by
      rw [abs_of_nonneg (discreteDyadicMaximalPos_nonneg a m)]
      exact abs_le_two_mul_discreteDyadicMaximalPos
        (discreteDyadicMaximalPosENorm_lt_top_of_memℓp ha m)
  have ha_sharp : ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      2 * (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
    calc
      ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖
        ≤ 2 * ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
            lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := ha_le
      _ ≤ 2 * ((2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
            ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
              lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖) :=
          mul_le_mul_of_nonneg_left h4 zero_le_two
      _ = 2 * (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
            ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
              lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by ring
  exact ⟨h1, h2, h3, h4, ha_le, ha_sharp⟩

/-- Two-sided `ℓ^p` norm equivalence (`\label{cor:discrete-bmo-fs-equiv}`) with `M_d^{(0)}`:
`(1 / 2) ‖M^# a‖_{ℓ^p} ≤ ‖M a‖_{ℓ^p} ≤ 3 ‖M' a‖_{ℓ^p} ≤ 3^{1 + 1/p} · 4 ‖M_d^{(0)} a‖_{ℓ^p}
≤ 3^{1 + 1/p} · 4 C_p^{1/p} ‖M^# a‖_{ℓ^p}` and
`‖a‖_{ℓ^p} ≤ ‖M_d^{(0)} a‖_{ℓ^p} ≤ C_p^{1/p} ‖M^# a‖_{ℓ^p}`, where `C_p = 2^{p^2 + 3p + 1}`. -/
theorem lp_norm_discreteSharpMaximal_equiv {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    (1 / 2 : ℝ) * ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨discreteUncenteredMaximal a, memℓp_discreteUncenteredMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 ^ (1 + 1 / p) * 4 *
        ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ∧
    ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (2 ^ (p ^ 2 + 3 * p + 1)) ^ (1 / p) *
        ‖(⟨discreteSharpMaximal a, memℓp_discreteSharpMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨h1, h2, h3pos, _, _, _⟩ := lp_norm_discreteSharpMaximal_equiv_pos hp ha
  have hpos_le_full :
      ‖(⟨discreteDyadicMaximalPos a, memℓp_discreteDyadicMaximalPos hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
        ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
    (lp_norm_le_const_mul_of_forall hp0 zero_le_one
      (memℓp_discreteDyadicMaximalPos hp ha) (memℓp_discreteDyadicMaximal hp ha) fun m ↦ by
        rw [one_mul, abs_of_nonneg (discreteDyadicMaximalPos_nonneg a m),
          abs_of_nonneg (discreteDyadicMaximal_nonneg a m)]
        exact discreteDyadicMaximalPos_le_discreteDyadicMaximal a m).trans_eq (one_mul _)
  have h3 : 3 * ‖(⟨discreteCenteredPosMaximal a, memℓp_discreteCenteredPosMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      3 ^ (1 + 1 / p) * 4 *
        ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
          lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
    h3pos.trans (mul_le_mul_of_nonneg_left hpos_le_full (by positivity))
  have h4 := lp_norm_discreteDyadicMaximal_le_sharp hp ha
  have ha_le : ‖(⟨a, ha⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      ‖(⟨discreteDyadicMaximal a, memℓp_discreteDyadicMaximal hp ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
    (lp_norm_le_const_mul_of_forall hp0 zero_le_one ha (memℓp_discreteDyadicMaximal hp ha)
      fun m ↦ by
        rw [one_mul, abs_of_nonneg (discreteDyadicMaximal_nonneg a m)]
        exact abs_le_discreteDyadicMaximal
          (discreteDyadicMaximalENorm_lt_top_of_memℓp ha m)).trans_eq (one_mul _)
  exact ⟨h1, h2, h3, h4, ha_le, ha_le.trans h4⟩

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for the discrete Fefferman–Stein inequality at `a = Pi.single 0 (1 : ℝ)`
and `p = 2`: `a ∈ ℓ²(ℤ)`, the `ℓ²` sums of `M_d^{(1)} a`, `M_d^{(0)} a`, and `M^# a` are all
strictly positive and finite, and both Fefferman–Stein inequalities hold nontrivially. -/
theorem feffermanStein_witness_single_zero :
    Memℓp (Pi.single 0 (1 : ℝ) : ℤ → ℝ) (ENNReal.ofReal 2) ∧
      (0 < ∑' m : ℤ, discreteDyadicMaximalPosENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) ∧
        ∑' m : ℤ, discreteDyadicMaximalPosENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) < ⊤) ∧
      (0 < ∑' m : ℤ, discreteDyadicMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) ∧
        ∑' m : ℤ, discreteDyadicMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) < ⊤) ∧
      (0 < ∑' m : ℤ, discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) ∧
        ∑' m : ℤ, discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) < ⊤) ∧
      ∑' m : ℤ, discreteDyadicMaximalPosENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 ^ ((2 : ℝ) ^ 2 + 3 * 2 + 1)) *
          ∑' m : ℤ, discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) ∧
      ∑' m : ℤ, discreteDyadicMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 ^ ((2 : ℝ) ^ 2 + 3 * 2 + 1)) *
          ∑' m : ℤ, discreteSharpMaximalENorm (Pi.single 0 (1 : ℝ)) m ^ (2 : ℝ) := by
  let a : ℤ → ℝ := Pi.single 0 (1 : ℝ)
  have ha : Memℓp a (ENNReal.ofReal 2) := by
    refine memℓp_gen ?_
    have hfin : ∀ k ∉ ({0} : Finset ℤ), ‖a k‖ ^ (ENNReal.ofReal 2).toReal = 0 := by
      intro k hk
      have hne : k ≠ 0 := by simpa using hk
      simp [a, Pi.single_eq_of_ne hne]
    exact summable_of_ne_finset_zero hfin
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hsharp_val := discreteMaximal_sharpness_single_zero
  have hpos_pos : 0 < ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ (2 : ℝ) := by
    have h0 : 0 < discreteDyadicMaximalPosENorm a 0 ^ (2 : ℝ) := by
      rw [hsharp_val.2.2.1]
      exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top
    exact h0.trans_le (le_tsum (f := fun m : ℤ ↦ discreteDyadicMaximalPosENorm a m ^ (2 : ℝ)) 0)
  have hfull_pos : 0 < ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ (2 : ℝ) := by
    have h0 : 0 < discreteDyadicMaximalENorm a 0 ^ (2 : ℝ) := by
      rw [hsharp_val.2.1]
      exact ENNReal.rpow_pos zero_lt_one ENNReal.one_ne_top
    exact h0.trans_le (le_tsum (f := fun m : ℤ ↦ discreteDyadicMaximalENorm a m ^ (2 : ℝ)) 0)
  have hsharp_pos : 0 < ∑' m : ℤ, discreteSharpMaximalENorm a m ^ (2 : ℝ) := by
    let J01 : Finset ℤ := Finset.Icc 0 1
    have hJ01 : IsDiscreteInterval J01 := isDiscreteInterval_Icc zero_le_one
    have hosc01 : discreteMeanOsc a J01 = 1 / 2 := by
      have hJeq : J01 = {0, 1} := by decide
      have hsum : ∑ k ∈ J01, a k = 1 := by simp [hJeq, a]
      have hcard : (J01.card : ℝ) = 2 := by norm_num [hJeq]
      have havg : discreteIntervalAvg a J01 = 1 / 2 := by
        rw [discreteIntervalAvg_of_nonempty a hJ01.nonempty, hsum, hcard]
      rw [discreteMeanOsc_of_nonempty a hJ01.nonempty, havg, hcard]
      simp [hJeq, a]
      norm_num
    have h0 : ENNReal.ofReal (1 / 2) ≤ discreteSharpMaximalENorm a 0 := by
      rw [← hosc01]
      exact discreteMeanOsc_le_discreteSharpMaximalENorm hJ01
        (Finset.left_mem_Icc.mpr zero_le_one)
    have h0_pos : 0 < discreteSharpMaximalENorm a 0 ^ (2 : ℝ) :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top).trans_le
        (ENNReal.rpow_le_rpow h0 zero_le_two)
    exact h0_pos.trans_le (le_tsum (f := fun m : ℤ ↦ discreteSharpMaximalENorm a m ^ (2 : ℝ)) 0)
  have hpos_top : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ (2 : ℝ) < ⊤ :=
    tsum_rpow_lt_top_of_lp_bound (by norm_num) (discreteDyadicMaximalPos_lp_bound h12) ha
  have hfull_top : ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ (2 : ℝ) < ⊤ :=
    tsum_rpow_lt_top_of_lp_bound (by norm_num) (discreteDyadicMaximal_lp_bound h12) ha
  have hsharp_top : ∑' m : ℤ, discreteSharpMaximalENorm a m ^ (2 : ℝ) < ⊤ :=
    tsum_rpow_discreteSharpMaximalENorm_lt_top h12 ha
  exact ⟨ha, ⟨hpos_pos, hpos_top⟩, ⟨hfull_pos, hfull_top⟩, ⟨hsharp_pos, hsharp_top⟩,
    tsum_rpow_discreteDyadicMaximalPosENorm_le_sharp h12 ha,
    tsum_rpow_discreteDyadicMaximalENorm_le_sharp h12 ha⟩

/-- Hypothesis-sharpness witness (`a ≡ 1`): the constant-`1` sequence does not belong to `ℓ^p(ℤ)`
for any `p > 0`, satisfies `M^# 1 ≡ 0` while `M_d^{(1)} 1 ≡ M_d^{(0)} 1 ≡ 1`, and violates the
Fefferman–Stein inequality for every constant `C : ℝ`. -/
theorem not_feffermanStein_const_one {p : ℝ} (hp : 0 < p) (C : ℝ) :
    ¬ Memℓp (fun _ : ℤ ↦ (1 : ℝ)) (ENNReal.ofReal p) ∧
      (∀ m : ℤ, discreteSharpMaximalENorm (fun _ : ℤ ↦ (1 : ℝ)) m = 0) ∧
      (∀ m : ℤ, discreteDyadicMaximalPosENorm (fun _ : ℤ ↦ (1 : ℝ)) m = 1) ∧
      (∀ m : ℤ, discreteDyadicMaximalENorm (fun _ : ℤ ↦ (1 : ℝ)) m = 1) ∧
      ¬ (∑' m : ℤ, discreteDyadicMaximalPosENorm (fun _ : ℤ ↦ (1 : ℝ)) m ^ p ≤
          ENNReal.ofReal C *
            ∑' m : ℤ, discreteSharpMaximalENorm (fun _ : ℤ ↦ (1 : ℝ)) m ^ p) ∧
      ¬ (∑' m : ℤ, discreteDyadicMaximalENorm (fun _ : ℤ ↦ (1 : ℝ)) m ^ p ≤
          ENNReal.ofReal C *
            ∑' m : ℤ, discreteSharpMaximalENorm (fun _ : ℤ ↦ (1 : ℝ)) m ^ p) := by
  let a : ℤ → ℝ := fun _ ↦ 1
  have hnot_mem : ¬ Memℓp a (ENNReal.ofReal p) := by
    intro hmem
    have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
    have hsum : Summable (fun _ : ℤ ↦ (1 : ℝ)) := by
      simpa only [a, Real.norm_eq_abs, abs_one, Real.one_rpow, htoReal] using
        hmem.summable (by rw [htoReal]; exact hp)
    exact Set.infinite_univ (Set.Finite.of_summable_const zero_lt_one hsum)
  have hsharp : ∀ m : ℤ, discreteSharpMaximalENorm a m = 0 := fun m ↦
    discreteSharpMaximalENorm_const 1 m
  have hpos : ∀ m : ℤ, discreteDyadicMaximalPosENorm a m = 1 := fun m ↦ by
    simp [a]
  have hfull : ∀ m : ℤ, discreteDyadicMaximalENorm a m = 1 := fun m ↦ by
    simp [a]
  have hrhs : ENNReal.ofReal C * ∑' m : ℤ, discreteSharpMaximalENorm a m ^ p = 0 := by
    simp [hsharp, ENNReal.zero_rpow_of_pos hp]
  have hlhs_pos : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p = ⊤ := by
    simp [hpos, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  have hlhs_full : ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p = ⊤ := by
    simp [hfull, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  refine ⟨hnot_mem, hsharp, hpos, hfull, ?_, ?_⟩
  · rw [hlhs_pos, hrhs]
    exact not_le_of_gt ENNReal.zero_lt_top
  · rw [hlhs_full, hrhs]
    exact not_le_of_gt ENNReal.zero_lt_top

end MeasureTheory
