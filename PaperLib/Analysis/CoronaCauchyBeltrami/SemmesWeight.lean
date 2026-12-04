module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesWhitney
public import PaperLib.Analysis.Complex.UniformTWB

/-!
# Dyadic Whitney Summing and Global Weighted TWB Bounds

This module sums the localized Whitney square Beurling–Mori estimates from `SemmesWhitney` over
a dyadic Whitney decomposition of `ℂ \ ℝ` with bounded ball overlap `≤ 9`, deducing global
weighted real-axis `L¹` and `L²` integrability of `μ * ∂_z ρ` against the singular TWB weight
`(‖z - t‖ * |z.im|)⁻¹` and the distance-to-axis weight `|z.im|⁻¹`.

Main exports:
- `Complex.volume_realAxis_eq_zero`, `Complex.ae_im_ne_zero`;
- `Complex.exists_global_weighted_wirtinger_bounds`: uniform `L¹` and `L²` bounds on
  `‖μ ∂_z ρ‖ / (‖z - t‖ * |z.im|)` and `‖μ ∂_z ρ‖² / (‖z - t‖ * |z.im|)` together with global
  integrability of `‖μ ∂_z ρ‖ / |z.im|` and `‖μ ∂_z ρ‖² / |z.im|`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology

namespace Complex

open PaperLib.Complex

section DyadicWhitneySumming

/-- The real axis `{z : ℂ | z.im = 0}` has two-dimensional Lebesgue measure zero. -/
theorem volume_realAxis_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  let S : Submodule ℝ ℂ := LinearMap.range Complex.ofRealLI.toLinearMap
  have hS_eq : (S : Set ℂ) = {z : ℂ | z.im = 0} := by
    ext z
    simp only [S, SetLike.mem_coe, LinearMap.mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨r, rfl⟩
      simp
    · intro hz
      exact ⟨z.re, Complex.ext rfl (by simp [hz])⟩
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hI : (I : ℂ) ∈ (S : Set ℂ) := by rw [htop]; trivial
    rw [hS_eq] at hI
    norm_num at hI
  rw [← hS_eq]
  exact Measure.addHaar_submodule volume S hS_ne

/-- Almost every complex number has nonzero imaginary part. -/
theorem ae_im_ne_zero : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  rw [ae_iff]
  simpa [not_not] using volume_realAxis_eq_zero

private def whitneySign (s : Bool) : ℝ := if s then 1 else -1

private lemma whitneySign_abs (s : Bool) : |whitneySign s| = 1 := by
  cases s <;> norm_num [whitneySign]

private noncomputable def whitneyCenter (s : Bool) (m n : ℤ) : ℂ :=
  Complex.ofReal (((n : ℝ) + 1 / 2) * (2 : ℝ) ^ m) +
    I * Complex.ofReal (whitneySign s * (3 / 2) * (2 : ℝ) ^ m)

private lemma whitneyCenter_re (s : Bool) (m n : ℤ) :
    (whitneyCenter s m n).re = ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ m := by
  simp only [whitneyCenter, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, add_zero]

private lemma whitneyCenter_im (s : Bool) (m n : ℤ) :
    (whitneyCenter s m n).im = whitneySign s * (3 / 2) * (2 : ℝ) ^ m := by
  simp only [whitneyCenter, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul,
    zero_add]

private lemma abs_whitneyCenter_im (s : Bool) (m n : ℤ) :
    |(whitneyCenter s m n).im| = (3 / 2 : ℝ) * (2 : ℝ) ^ m := by
  rw [whitneyCenter_im, abs_mul, abs_mul, whitneySign_abs, one_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
    abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) m)]

private noncomputable def whitneySquare (s : Bool) (m n : ℤ) : Set ℂ :=
  axisSquare (whitneyCenter s m n) ((2 : ℝ) ^ m)

private noncomputable def whitneyBall (s : Bool) (m n : ℤ) : Set ℂ :=
  ball (whitneyCenter s m n) ((19 / 20 : ℝ) * (2 : ℝ) ^ m)

private lemma zpow_two_floor_log {y : ℝ} (hy : 0 < y) :
    (2 : ℝ) ^ (Int.floor (Real.log y / Real.log 2)) ≤ y ∧
      y < 2 * (2 : ℝ) ^ (Int.floor (Real.log y / Real.log 2)) := by
  set m : ℤ := Int.floor (Real.log y / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : (m : ℝ) ≤ Real.log y / Real.log 2 := Int.floor_le _
  have hlt : Real.log y / Real.log 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hle' : (m : ℝ) * Real.log 2 ≤ Real.log y := (le_div_iff₀ hlog2).mp hle
  have hlt' : Real.log y < ((m : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
  have hexp_m : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
    rw [← Real.rpow_intCast (2 : ℝ) m, Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have hexp_m1 : Real.exp (((m : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ m := by
    rw [add_mul, one_mul, Real.exp_add, hexp_m, Real.exp_log zero_lt_two, mul_comm]
  constructor
  · calc (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := hexp_m.symm
      _ ≤ Real.exp (Real.log y) := Real.exp_le_exp.mpr hle'
      _ = y := Real.exp_log hy
  · calc y = Real.exp (Real.log y) := (Real.exp_log hy).symm
      _ < Real.exp (((m : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hlt'
      _ = 2 * (2 : ℝ) ^ m := hexp_m1

private lemma exists_mem_whitneySquare {z : ℂ} (hz : z.im ≠ 0) :
    ∃ i : Bool × ℤ × ℤ, z ∈ whitneySquare i.1 i.2.1 i.2.2 := by
  have habs : 0 < |z.im| := abs_pos.mpr hz
  set m : ℤ := Int.floor (Real.log |z.im| / Real.log 2)
  have hm : (2 : ℝ) ^ m ≤ |z.im| ∧ |z.im| < 2 * (2 : ℝ) ^ m := zpow_two_floor_log habs
  have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
  set n : ℤ := Int.floor (z.re / (2 : ℝ) ^ m)
  have hn_le : (n : ℝ) * (2 : ℝ) ^ m ≤ z.re := (le_div_iff₀ h2m).mp (Int.floor_le _)
  have hn_lt : z.re < ((n : ℝ) + 1) * (2 : ℝ) ^ m := (div_lt_iff₀ h2m).mp (Int.lt_floor_add_one _)
  have hre : |z.re - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ m| ≤ (2 : ℝ) ^ m / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hpos : 0 < z.im
  · refine ⟨(true, m, n), ?_⟩
    rw [whitneySquare, mem_axisSquare_iff, sub_re, sub_im, whitneyCenter_re, whitneyCenter_im]
    simp only [whitneySign, ↓reduceIte, one_mul]
    rw [abs_of_pos hpos] at hm
    exact ⟨hre, abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  · have hneg : z.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
    refine ⟨(false, m, n), ?_⟩
    rw [whitneySquare, mem_axisSquare_iff, sub_re, sub_im, whitneyCenter_re, whitneyCenter_im]
    simp only [whitneySign, Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_neg hneg] at hm
    exact ⟨hre, abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩⟩

private lemma whitneyBall_im_bounds {s : Bool} {m n : ℤ} {z : ℂ}
    (hz : z ∈ whitneyBall s m n) :
    (s = true → 0 < z.im) ∧ (s = false → z.im < 0) ∧
      (11 / 20 : ℝ) * (2 : ℝ) ^ m < |z.im| ∧ |z.im| < (49 / 20 : ℝ) * (2 : ℝ) ^ m := by
  have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
  rw [whitneyBall, mem_ball, dist_eq_norm] at hz
  have h1 : |z.im - (whitneyCenter s m n).im| ≤ ‖z - whitneyCenter s m n‖ := by
    simpa [sub_im] using Complex.abs_im_le_norm (z - whitneyCenter s m n)
  have him : |z.im - (whitneyCenter s m n).im| < (19 / 20 : ℝ) * (2 : ℝ) ^ m := h1.trans_lt hz
  rw [whitneyCenter_im, abs_lt] at him
  cases s
  · simp only [whitneySign, Bool.false_eq_true, ↓reduceIte] at him
    have hneg : z.im < 0 := by linarith
    refine ⟨by simp, fun _ ↦ hneg, ?_, ?_⟩
    · rw [abs_of_neg hneg]; linarith
    · rw [abs_of_neg hneg]; linarith
  · simp only [whitneySign, ↓reduceIte, one_mul] at him
    have hpos : 0 < z.im := by linarith
    refine ⟨fun _ ↦ hpos, by simp, ?_, ?_⟩
    · rw [abs_of_pos hpos]; linarith
    · rw [abs_of_pos hpos]; linarith

private lemma tsum_indicator_whitneyBall_le (z : ℂ) :
    (∑' i : Bool × ℤ × ℤ,
      (whitneyBall i.1 i.2.1 i.2.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ≤ 9 := by
  by_cases hz : z.im = 0
  · have hzero : ∀ i : Bool × ℤ × ℤ,
        (whitneyBall i.1 i.2.1 i.2.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 0 := fun i ↦ by
      refine indicator_of_notMem (fun hmem ↦ ?_) _
      have hb := whitneyBall_im_bounds hmem
      have h2m : 0 < (2 : ℝ) ^ i.2.1 := zpow_pos zero_lt_two i.2.1
      rw [hz, abs_zero] at hb
      linarith [hb.2.2.1]
    simp [hzero]
  · have habs : 0 < |z.im| := abs_pos.mpr hz
    let s₀ : Bool := decide (0 < z.im)
    set m₀ : ℤ := Int.floor (Real.log |z.im| / Real.log 2)
    have hm₀ : (2 : ℝ) ^ m₀ ≤ |z.im| ∧ |z.im| < 2 * (2 : ℝ) ^ m₀ := zpow_two_floor_log habs
    have h2m₀ : 0 < (2 : ℝ) ^ m₀ := zpow_pos zero_lt_two m₀
    let ms : Finset ℤ := {m₀ - 1, m₀, m₀ + 1}
    let ns (m : ℤ) : Finset (Bool × ℤ × ℤ) :=
      let k : ℤ := Int.floor (z.re / (2 : ℝ) ^ m)
      {(s₀, m, k - 1), (s₀, m, k), (s₀, m, k + 1)}
    let S : Finset (Bool × ℤ × ℤ) := ms.biUnion ns
    have hcard : S.card ≤ 9 := by
      have h1 : S.card ≤ ∑ m ∈ ms, (ns m).card := Finset.card_biUnion_le
      have h2 : ∀ m ∈ ms, (ns m).card ≤ 3 := fun m _ ↦ Finset.card_le_three
      have h3 : (∑ m ∈ ms, (ns m).card) ≤ ∑ _m ∈ ms, (3 : ℕ) := Finset.sum_le_sum h2
      have hms_le : ms.card ≤ 3 := Finset.card_le_three
      calc S.card ≤ ∑ m ∈ ms, (ns m).card := h1
        _ ≤ ∑ _m ∈ ms, (3 : ℕ) := h3
        _ = ms.card * 3 := by simp
        _ ≤ 3 * 3 := Nat.mul_le_mul_right 3 hms_le
        _ = 9 := by norm_num
    have hsupp : ∀ i : Bool × ℤ × ℤ, i ∉ S →
        (whitneyBall i.1 i.2.1 i.2.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 0 := by
      intro ⟨s, m, n⟩ hnot
      refine indicator_of_notMem (fun hmem ↦ hnot ?_) _
      have hb := whitneyBall_im_bounds hmem
      have hs : s = s₀ := by
        cases s
        · have hneg := hb.2.1 rfl
          simp [s₀, not_lt.mpr hneg.le]
        · have hpos := hb.1 rfl
          simp [s₀, hpos]
      have hm_mem : m ∈ ms := by
        have hlo : m₀ - 1 ≤ m := by
          by_contra hlt
          push Not at hlt
          have hle : m ≤ m₀ - 2 := by omega
          have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m₀ - 2) :=
            zpow_le_zpow_right₀ one_le_two hle
          have hpow2 : (2 : ℝ) ^ (m₀ - 2) = (2 : ℝ) ^ m₀ / 4 := by
            rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          linarith [hb.2.2.2, hm₀.1]
        have hhi : m ≤ m₀ + 1 := by
          by_contra hlt
          push Not at hlt
          have hge : m₀ + 2 ≤ m := by omega
          have hpow : (2 : ℝ) ^ (m₀ + 2) ≤ (2 : ℝ) ^ m :=
            zpow_le_zpow_right₀ one_le_two hge
          have hpow2 : (2 : ℝ) ^ (m₀ + 2) = 4 * (2 : ℝ) ^ m₀ := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
          linarith [hb.2.2.1, hm₀.2]
        have hcases : m = m₀ - 1 ∨ m = m₀ ∨ m = m₀ + 1 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp [ms]
      have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
      rw [whitneyBall, mem_ball, dist_eq_norm] at hmem
      have hre : |z.re - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ m| < (19 / 20 : ℝ) * (2 : ℝ) ^ m := by
        have h1 := (Complex.abs_re_le_norm (z - whitneyCenter s m n)).trans_lt hmem
        simpa [sub_re, whitneyCenter_re] using h1
      rw [abs_lt] at hre
      set k : ℤ := Int.floor (z.re / (2 : ℝ) ^ m)
      have hk_le : (k : ℝ) * (2 : ℝ) ^ m ≤ z.re := (le_div_iff₀ h2m).mp (Int.floor_le _)
      have hk_lt : z.re < ((k : ℝ) + 1) * (2 : ℝ) ^ m :=
        (div_lt_iff₀ h2m).mp (Int.lt_floor_add_one _)
      have hn_lo : k - 1 ≤ n := by
        have hreal : ((k : ℝ) - 2) * (2 : ℝ) ^ m < (n : ℝ) * (2 : ℝ) ^ m := by linarith
        have hlt_r : (k : ℝ) - 2 < (n : ℝ) := lt_of_mul_lt_mul_right hreal h2m.le
        have hlt_z : k - 2 < n := by exact_mod_cast hlt_r
        omega
      have hn_hi : n ≤ k + 1 := by
        have hreal : (n : ℝ) * (2 : ℝ) ^ m < ((k : ℝ) + 2) * (2 : ℝ) ^ m := by linarith
        have hlt_r : (n : ℝ) < (k : ℝ) + 2 := lt_of_mul_lt_mul_right hreal h2m.le
        have hlt_z : n < k + 2 := by exact_mod_cast hlt_r
        omega
      rw [Finset.mem_biUnion]
      refine ⟨m, hm_mem, ?_⟩
      have hncases : n = k - 1 ∨ n = k ∨ n = k + 1 := by omega
      subst hs
      rcases hncases with rfl | rfl | rfl <;> simp [ns, k]
    rw [tsum_eq_sum hsupp]
    calc (∑ i ∈ S, (whitneyBall i.1 i.2.1 i.2.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) z)
        ≤ ∑ _i ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ indicator_le_self _ _ z
      _ = (S.card : ℝ≥0∞) := by simp
      _ ≤ (9 : ℝ≥0∞) := by exact_mod_cast hcard

private lemma inv_weight_le_of_mem_whitneySquare {s : Bool} {m n : ℤ} (t : ℝ) {z : ℂ}
    (hz : z ∈ whitneySquare s m n) :
    (‖z - (t : ℂ)‖ * |z.im|)⁻¹ ≤ 2 * (‖whitneyCenter s m n - (t : ℂ)‖ * (2 : ℝ) ^ m)⁻¹ := by
  set c := whitneyCenter s m n
  have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
  rw [whitneySquare, mem_axisSquare_iff] at hz
  have hre : |z.re - c.re| ≤ (2 : ℝ) ^ m / 2 := by simpa [sub_re] using hz.1
  have him_diff : |z.im - c.im| ≤ (2 : ℝ) ^ m / 2 := by simpa [sub_im] using hz.2
  have him_ge : (2 : ℝ) ^ m ≤ |z.im| := by
    have hc_im := abs_whitneyCenter_im s m n
    have htri : |c.im| - |z.im - c.im| ≤ |z.im| := by
      have := abs_sub_abs_le_abs_sub c.im z.im
      rw [abs_sub_comm] at this
      linarith
    linarith
  have hzt_ge : (2 : ℝ) ^ m ≤ ‖z - (t : ℂ)‖ :=
    him_ge.trans (by simpa [sub_im] using Complex.abs_im_le_norm (z - (t : ℂ)))
  have hzc_le : ‖c - z‖ ≤ (2 : ℝ) ^ m := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - c)
    rw [norm_sub_rev]
    simpa [sub_re, sub_im] using h1.trans (by linarith)
  have hct_le : ‖c - (t : ℂ)‖ ≤ 2 * ‖z - (t : ℂ)‖ := by
    calc ‖c - (t : ℂ)‖ = ‖(c - z) + (z - (t : ℂ))‖ := by congr 1; ring
      _ ≤ ‖c - z‖ + ‖z - (t : ℂ)‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ m + ‖z - (t : ℂ)‖ := add_le_add hzc_le le_rfl
      _ ≤ ‖z - (t : ℂ)‖ + ‖z - (t : ℂ)‖ := add_le_add hzt_ge le_rfl
      _ = 2 * ‖z - (t : ℂ)‖ := by ring
  have hct_pos : 0 < ‖c - (t : ℂ)‖ := by
    have h1 : (3 / 2 : ℝ) * (2 : ℝ) ^ m ≤ ‖c - (t : ℂ)‖ := by
      rw [← abs_whitneyCenter_im s m n]
      simpa [sub_im] using Complex.abs_im_le_norm (c - (t : ℂ))
    linarith
  have hden_pos : 0 < ‖z - (t : ℂ)‖ * |z.im| := mul_pos (h2m.trans_le hzt_ge) (h2m.trans_le him_ge)
  have hden2_pos : 0 < ‖c - (t : ℂ)‖ * (2 : ℝ) ^ m := mul_pos hct_pos h2m
  have hprod : ‖c - (t : ℂ)‖ * (2 : ℝ) ^ m ≤ 2 * (‖z - (t : ℂ)‖ * |z.im|) := by
    have := mul_le_mul hct_le him_ge h2m.le (by positivity)
    linarith
  rw [inv_le_iff_one_le_mul₀ hden_pos]
  have hdiv : 1 ≤ 2 * (‖z - (t : ℂ)‖ * |z.im|) / (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m) :=
    (one_le_div hden2_pos).mpr hprod
  calc 1 ≤ 2 * (‖z - (t : ℂ)‖ * |z.im|) / (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m) := hdiv
    _ = 2 * (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m)⁻¹ * (‖z - (t : ℂ)‖ * |z.im|) := by ring

private lemma inv_weight_le_of_mem_whitneyBall {s : Bool} {m n : ℤ} (t : ℝ) {z : ℂ}
    (hz : z ∈ whitneyBall s m n) :
    (‖whitneyCenter s m n - (t : ℂ)‖ * (2 : ℝ) ^ m)⁻¹ ≤ 6 * (‖z - (t : ℂ)‖ * |z.im|)⁻¹ := by
  set c := whitneyCenter s m n
  have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
  have hb := whitneyBall_im_bounds hz
  rw [whitneyBall, mem_ball, dist_eq_norm] at hz
  have hct_ge : (3 / 2 : ℝ) * (2 : ℝ) ^ m ≤ ‖c - (t : ℂ)‖ := by
    rw [← abs_whitneyCenter_im s m n]
    simpa [sub_im] using Complex.abs_im_le_norm (c - (t : ℂ))
  have hzt_le : ‖z - (t : ℂ)‖ ≤ 2 * ‖c - (t : ℂ)‖ := by
    calc ‖z - (t : ℂ)‖ = ‖(z - c) + (c - (t : ℂ))‖ := by congr 1; ring
      _ ≤ ‖z - c‖ + ‖c - (t : ℂ)‖ := norm_add_le _ _
      _ ≤ (19 / 20 : ℝ) * (2 : ℝ) ^ m + ‖c - (t : ℂ)‖ := add_le_add hz.le le_rfl
      _ ≤ ‖c - (t : ℂ)‖ + ‖c - (t : ℂ)‖ := by linarith
      _ = 2 * ‖c - (t : ℂ)‖ := by ring
  have hzim_le : |z.im| ≤ 3 * (2 : ℝ) ^ m := by linarith [hb.2.2.2]
  have hzim_pos : 0 < |z.im| := lt_trans (by positivity) hb.2.2.1
  have hzt_pos : 0 < ‖z - (t : ℂ)‖ :=
    hzim_pos.trans_le (by simpa [sub_im] using Complex.abs_im_le_norm (z - (t : ℂ)))
  have hct_pos : 0 < ‖c - (t : ℂ)‖ := lt_of_lt_of_le (by positivity) hct_ge
  have hprod : ‖z - (t : ℂ)‖ * |z.im| ≤ 6 * (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m) := by
    have := mul_le_mul hzt_le hzim_le (abs_nonneg _) (by positivity)
    linarith
  rw [inv_le_iff_one_le_mul₀ (mul_pos hct_pos h2m)]
  have hpos : 0 < ‖z - (t : ℂ)‖ * |z.im| := mul_pos hzt_pos hzim_pos
  have hdiv : 1 ≤ 6 * (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m) / (‖z - (t : ℂ)‖ * |z.im|) := by
    rw [one_le_div hpos]; exact hprod
  calc 1 ≤ 6 * (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m) / (‖z - (t : ℂ)‖ * |z.im|) := hdiv
    _ = 6 * (‖z - (t : ℂ)‖ * |z.im|)⁻¹ * (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m) := by ring

private lemma measurable_abs_im : Measurable (fun z : ℂ ↦ |z.im|) :=
  continuous_abs.measurable.comp Complex.continuous_im.measurable

private lemma integrable_div_weight_of_whitney_bound {μ : ℂ → ℂ} {f : ℂ → ℝ} {C_BM M_S : ℝ}
    (hC : 0 ≤ C_BM) (hM : 0 ≤ M_S)
    (hμ_meas : AEStronglyMeasurable μ volume)
    (hμ_twb : ∀ t : ℝ, Integrable (fun w : ℂ ↦ ‖μ w‖ / (‖w - t‖ * |w.im|)) volume ∧
      ∫ w : ℂ, ‖μ w‖ / (‖w - t‖ * |w.im|) ≤ M_S)
    (hμ_ball : ∀ (s : Bool) (m n : ℤ), IntegrableOn (fun w : ℂ ↦ ‖μ w‖) (whitneyBall s m n) volume)
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ z : ℂ, 0 ≤ f z)
    (hf_whitney : ∀ (s : Bool) (m n : ℤ),
      IntegrableOn f (whitneySquare s m n) volume ∧
        ∫ z in whitneySquare s m n, f z ≤ C_BM * ∫ z in whitneyBall s m n, ‖μ z‖)
    (t : ℝ) :
    Integrable (fun z : ℂ ↦ f z / (‖z - (t : ℂ)‖ * |z.im|)) volume ∧
      ∫ z : ℂ, f z / (‖z - (t : ℂ)‖ * |z.im|) ≤ 108 * C_BM * M_S := by
  let wgt : ℂ → ℝ := fun z ↦ ‖z - (t : ℂ)‖ * |z.im|
  let g : ℂ → ℝ := fun z ↦ f z / wgt z
  have hg_nn : ∀ z : ℂ, 0 ≤ g z := fun z ↦ div_nonneg (hf_nn z) (by positivity)
  have hwgt_meas : Measurable wgt :=
    ((measurable_id.sub measurable_const).norm).mul measurable_abs_im
  have hg_meas : AEStronglyMeasurable g volume := by
    have heq : g = fun z ↦ f z * (wgt z)⁻¹ := funext fun z ↦ div_eq_mul_inv _ _
    rw [heq]
    exact hf_meas.mul hwgt_meas.inv.aestronglyMeasurable
  let hμ_wgt : ℂ → ℝ := fun z ↦ ‖μ z‖ / wgt z
  have hμ_wgt_int : Integrable hμ_wgt volume := (hμ_twb t).1
  have hμ_wgt_le : ∫ z : ℂ, hμ_wgt z ≤ M_S := (hμ_twb t).2
  have hμ_wgt_nn : ∀ z : ℂ, 0 ≤ hμ_wgt z := fun z ↦ div_nonneg (norm_nonneg _) (by positivity)
  have hμ_wgt_meas : AEStronglyMeasurable hμ_wgt volume := by
    have heq : hμ_wgt = fun z ↦ ‖μ z‖ * (wgt z)⁻¹ := funext fun z ↦ div_eq_mul_inv _ _
    rw [heq]
    exact hμ_meas.norm.mul hwgt_meas.inv.aestronglyMeasurable
  have hterm : ∀ i : Bool × ℤ × ℤ,
      ∫⁻ z in whitneySquare i.1 i.2.1 i.2.2, ENNReal.ofReal (g z) ≤
        ENNReal.ofReal (12 * C_BM) *
          ∫⁻ z in whitneyBall i.1 i.2.1 i.2.2, ENNReal.ofReal (hμ_wgt z) := by
    intro ⟨s, m, n⟩
    set Q := whitneySquare s m n
    set B := whitneyBall s m n
    set c := whitneyCenter s m n
    set c_w : ℝ := (‖c - (t : ℂ)‖ * (2 : ℝ) ^ m)⁻¹
    have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
    have hc_w_nn : 0 ≤ c_w := inv_nonneg.mpr (by positivity)
    have hQ_int := (hf_whitney s m n).1
    have hQ_le := (hf_whitney s m n).2
    have hB_int := hμ_ball s m n
    have h1 : ∫⁻ z in Q, ENNReal.ofReal (g z) ≤
        ENNReal.ofReal (2 * c_w) * ∫⁻ z in Q, ENNReal.ofReal (f z) := by
      rw [← lintegral_const_mul' (ENNReal.ofReal (2 * c_w)) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_axisSquare c ((2 : ℝ) ^ m))] with z hz
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw := inv_weight_le_of_mem_whitneySquare t hz
      calc g z = f z * (wgt z)⁻¹ := div_eq_mul_inv _ _
        _ ≤ f z * (2 * c_w) := mul_le_mul_of_nonneg_left hw (hf_nn z)
        _ = 2 * c_w * f z := by ring
    have h2 : ∫⁻ z in Q, ENNReal.ofReal (f z) = ENNReal.ofReal (∫ z in Q, f z) :=
      (ofReal_integral_eq_lintegral_ofReal hQ_int (Eventually.of_forall hf_nn)).symm
    have h3 : ∫⁻ z in B, ENNReal.ofReal ‖μ z‖ = ENNReal.ofReal (∫ z in B, ‖μ z‖) :=
      (ofReal_integral_eq_lintegral_ofReal hB_int (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    have h4 : ENNReal.ofReal (2 * c_w) * ENNReal.ofReal (∫ z in Q, f z) ≤
        ENNReal.ofReal (2 * C_BM) * (ENNReal.ofReal c_w * ENNReal.ofReal (∫ z in B, ‖μ z‖)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_w_nn,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_left hQ_le (show 0 ≤ 2 * c_w by positivity)
      linarith
    have h5 : ENNReal.ofReal c_w * ∫⁻ z in B, ENNReal.ofReal ‖μ z‖ ≤
        ENNReal.ofReal 6 * ∫⁻ z in B, ENNReal.ofReal (hμ_wgt z) := by
      rw [← lintegral_const_mul' (ENNReal.ofReal c_w) _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' (ENNReal.ofReal 6) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [← ENNReal.ofReal_mul hc_w_nn, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw := inv_weight_le_of_mem_whitneyBall t hz
      calc c_w * ‖μ z‖ ≤ (6 * (wgt z)⁻¹) * ‖μ z‖ :=
            mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = 6 * hμ_wgt z := by simp only [hμ_wgt, div_eq_mul_inv]; ring
    calc ∫⁻ z in Q, ENNReal.ofReal (g z)
        ≤ ENNReal.ofReal (2 * c_w) * ∫⁻ z in Q, ENNReal.ofReal (f z) := h1
      _ = ENNReal.ofReal (2 * c_w) * ENNReal.ofReal (∫ z in Q, f z) := by rw [h2]
      _ ≤ ENNReal.ofReal (2 * C_BM) * (ENNReal.ofReal c_w * ENNReal.ofReal (∫ z in B, ‖μ z‖)) := h4
      _ = ENNReal.ofReal (2 * C_BM) * (ENNReal.ofReal c_w * ∫⁻ z in B, ENNReal.ofReal ‖μ z‖) := by
            rw [h3]
      _ ≤ ENNReal.ofReal (2 * C_BM) *
            (ENNReal.ofReal 6 * ∫⁻ z in B, ENNReal.ofReal (hμ_wgt z)) := by gcongr
      _ = ENNReal.ofReal (12 * C_BM) * ∫⁻ z in B, ENNReal.ofReal (hμ_wgt z) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
  have hcov : {z : ℂ | z.im ≠ 0} ⊆ ⋃ i : Bool × ℤ × ℤ, whitneySquare i.1 i.2.1 i.2.2 := by
    intro z hz
    obtain ⟨i, hi⟩ := exists_mem_whitneySquare hz
    exact mem_iUnion.mpr ⟨i, hi⟩
  have htsum_eq :
      (∑' i : Bool × ℤ × ℤ, ∫⁻ z in whitneyBall i.1 i.2.1 i.2.2, ENNReal.ofReal (hμ_wgt z)) ≤
        9 * ∫⁻ z : ℂ, ENNReal.ofReal (hμ_wgt z) := by
    have hind : ∀ i : Bool × ℤ × ℤ,
        ∫⁻ z in whitneyBall i.1 i.2.1 i.2.2, ENNReal.ofReal (hμ_wgt z) =
          ∫⁻ z : ℂ, (whitneyBall i.1 i.2.1 i.2.2).indicator
            (fun w ↦ ENNReal.ofReal (hμ_wgt w)) z := fun i ↦
      (lintegral_indicator measurableSet_ball _).symm
    have hmeas_ind : ∀ i : Bool × ℤ × ℤ,
        AEMeasurable ((whitneyBall i.1 i.2.1 i.2.2).indicator
          (fun w ↦ ENNReal.ofReal (hμ_wgt w))) volume := fun i ↦
      (hμ_wgt_meas.aemeasurable.ennreal_ofReal).indicator measurableSet_ball
    simp_rw [hind]
    rw [← lintegral_tsum hmeas_ind, ← lintegral_const_mul' (9 : ℝ≥0∞) _ (by simp)]
    refine lintegral_mono fun z ↦ ?_
    have hfac : ∀ i : Bool × ℤ × ℤ,
        (whitneyBall i.1 i.2.1 i.2.2).indicator (fun w ↦ ENNReal.ofReal (hμ_wgt w)) z =
          (whitneyBall i.1 i.2.1 i.2.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
            ENNReal.ofReal (hμ_wgt z) := fun i ↦ by
      by_cases hz : z ∈ whitneyBall i.1 i.2.1 i.2.2
      · simp [indicator_of_mem hz]
      · simp [indicator_of_notMem hz]
    simp_rw [hfac]
    rw [ENNReal.tsum_mul_right]
    have hle9 := tsum_indicator_whitneyBall_le z
    gcongr
  have hlint_le : ∫⁻ z : ℂ, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (108 * C_BM * M_S) := by
    have hres : volume.restrict {z : ℂ | z.im ≠ 0} = volume := by
      conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_univ]
      simpa [Set.compl_ofPred] using volume_realAxis_eq_zero
    have hsplit : ∫⁻ z : ℂ, ENNReal.ofReal (g z) =
        ∫⁻ z in {z : ℂ | z.im ≠ 0}, ENNReal.ofReal (g z) := by
      rw [hres]
    have hμ_int_eq : ∫⁻ z : ℂ, ENNReal.ofReal (hμ_wgt z) =
        ENNReal.ofReal (∫ z : ℂ, hμ_wgt z) :=
      (ofReal_integral_eq_lintegral_ofReal hμ_wgt_int (Eventually.of_forall hμ_wgt_nn)).symm
    calc ∫⁻ z : ℂ, ENNReal.ofReal (g z)
        = ∫⁻ z in {z : ℂ | z.im ≠ 0}, ENNReal.ofReal (g z) := hsplit
      _ ≤ ∫⁻ z in ⋃ i : Bool × ℤ × ℤ, whitneySquare i.1 i.2.1 i.2.2, ENNReal.ofReal (g z) :=
            lintegral_mono_set hcov
      _ ≤ ∑' i : Bool × ℤ × ℤ, ∫⁻ z in whitneySquare i.1 i.2.1 i.2.2, ENNReal.ofReal (g z) :=
            lintegral_iUnion_le _ _
      _ ≤ ∑' i : Bool × ℤ × ℤ, ENNReal.ofReal (12 * C_BM) *
            ∫⁻ z in whitneyBall i.1 i.2.1 i.2.2, ENNReal.ofReal (hμ_wgt z) :=
            tsum_le_tsum hterm
      _ = ENNReal.ofReal (12 * C_BM) *
            ∑' i : Bool × ℤ × ℤ,
              ∫⁻ z in whitneyBall i.1 i.2.1 i.2.2, ENNReal.ofReal (hμ_wgt z) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (12 * C_BM) * (9 * ∫⁻ z : ℂ, ENNReal.ofReal (hμ_wgt z)) := by gcongr
      _ = ENNReal.ofReal (108 * C_BM) * ENNReal.ofReal (∫ z : ℂ, hμ_wgt z) := by
            rw [hμ_int_eq, ← mul_assoc, show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
      _ ≤ ENNReal.ofReal (108 * C_BM) * ENNReal.ofReal M_S := by gcongr
      _ = ENNReal.ofReal (108 * C_BM * M_S) :=
            (ENNReal.ofReal_mul (by positivity)).symm
  have hfin : HasFiniteIntegral g volume := by
    rw [HasFiniteIntegral]
    have heq : (fun z : ℂ ↦ ‖g z‖ₑ) = fun z : ℂ ↦ ENNReal.ofReal (g z) :=
      funext fun z ↦ Real.eNorm_eq_ofReal (hg_nn z)
    rw [heq]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hg_int : Integrable g volume := ⟨hg_meas, hfin⟩
  have hg_le : ∫ z : ℂ, g z ≤ 108 * C_BM * M_S := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
    exact hlint_le
  exact ⟨hg_int, hg_le⟩

/-- **Global weighted `L¹` and `L²` TWB bounds on `μ ∂_z ρ`**: summing the localized Whitney
square Beurling–Mori estimates from `SemmesWhitney` over `ℂ \ ℝ` yields a uniform constant
`C_W > 0` such that both `‖μ ∂ ρ‖ / (‖z - t‖ * |z.im|)` and `‖μ ∂ ρ‖² / (‖z - t‖ * |z.im|)` are
integrable with integral `≤ C_W` uniformly in `t ∈ ℝ`, and hence `‖μ ∂ ρ‖ / |z.im|` and
`‖μ ∂ ρ‖² / |z.im|` are globally integrable. -/
theorem exists_global_weighted_wirtinger_bounds {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) :
    ∃ C_W : ℝ, 0 < C_W ∧
      (∀ t : ℝ,
        Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (t : ℂ)‖ * |z.im|))
          volume ∧
        ∫ z : ℂ, ‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (t : ℂ)‖ * |z.im|) ≤ C_W) ∧
      (∀ t : ℝ,
        Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / (‖z - (t : ℂ)‖ * |z.im|))
          volume ∧
        ∫ z : ℂ, ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / (‖z - (t : ℂ)‖ * |z.im|) ≤ C_W) ∧
      Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ / |z.im|) volume ∧
      Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / |z.im|) volume := by
  obtain ⟨M_S, hMS_pos, hMS⟩ := hTWB
  obtain ⟨C_BM, hCBM_pos, hBM⟩ := exists_whitney_beurling_mori_L1_L2 hρ hG hH hL hqs hlip
  have hμ_ball : ∀ (s : Bool) (m n : ℤ),
      IntegrableOn (fun w : ℂ ↦ ‖μ w‖) (whitneyBall s m n) volume := fun s m n ↦ by
    refine (integrableOn_const (C := k) measure_ball_lt_top.ne).mono'
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable.norm.restrict ?_
    filter_upwards [ae_restrict_of_ae hρ.isCompactBeltramiCoeff.ae_norm_le] with z hμ
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hμ
  have hm_dz : Measurable (planarWirtingerDeriv (ρ : ℂ → ℂ)) := by
    have heq : planarWirtingerDeriv (ρ : ℂ → ℂ) = fun z ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ (ρ : ℂ → ℂ) z 1 - I * fderiv ℝ (ρ : ℂ → ℂ) z I) :=
      funext fun z ↦ planarWirtingerDeriv_eq_fderiv _ z
    rw [heq]
    have hm1 : Measurable (fun z ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1) :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.measurable.comp
        (measurable_fderiv ℝ (ρ : ℂ → ℂ))
    have hmI : Measurable (fun z ↦ fderiv ℝ (ρ : ℂ → ℂ) z I) :=
      (ContinuousLinearMap.apply ℝ ℂ I).continuous.measurable.comp
        (measurable_fderiv ℝ (ρ : ℂ → ℂ))
    exact (hm1.sub (measurable_const.mul hmI)).const_mul (2 : ℂ)⁻¹
  have hf1_meas : AEStronglyMeasurable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖) volume :=
    (hρ.isCompactBeltramiCoeff.aestronglyMeasurable.mul hm_dz.aestronglyMeasurable).norm
  have hf2_meas : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2) volume :=
    hf1_meas.pow 2
  have hL1 : ∀ t : ℝ,
      Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (t : ℂ)‖ * |z.im|))
        volume ∧
      ∫ z : ℂ, ‖μ z * planarWirtingerDeriv ρ z‖ / (‖z - (t : ℂ)‖ * |z.im|) ≤
        108 * C_BM * M_S := fun t ↦
    integrable_div_weight_of_whitney_bound hCBM_pos.le hMS_pos.le
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable hMS hμ_ball
      hf1_meas (fun _ ↦ norm_nonneg _)
      (fun s m n ↦ by
        have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
        have him : |(whitneyCenter s m n).im| ≤ 2 * (2 : ℝ) ^ m := by
          rw [abs_whitneyCenter_im]; linarith
        have hb := hBM (whitneyCenter s m n) h2m him
        exact ⟨hb.1, hb.2.2.1⟩) t
  have hL2 : ∀ t : ℝ,
      Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / (‖z - (t : ℂ)‖ * |z.im|))
        volume ∧
      ∫ z : ℂ, ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / (‖z - (t : ℂ)‖ * |z.im|) ≤
        108 * C_BM * M_S := fun t ↦
    integrable_div_weight_of_whitney_bound hCBM_pos.le hMS_pos.le
      hρ.isCompactBeltramiCoeff.aestronglyMeasurable hMS hμ_ball
      hf2_meas (fun _ ↦ sq_nonneg _)
      (fun s m n ↦ by
        have h2m : 0 < (2 : ℝ) ^ m := zpow_pos zero_lt_two m
        have him : |(whitneyCenter s m n).im| ≤ 2 * (2 : ℝ) ^ m := by
          rw [abs_whitneyCenter_im]; linarith
        have hb := hBM (whitneyCenter s m n) h2m him
        exact ⟨hb.2.1, hb.2.2.2⟩) t
  obtain ⟨R, hR⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := by positivity
  have hμ_zero : ∀ z : ℂ, R' < ‖z‖ → μ z = 0 := fun z hz ↦ by
    by_contra hne
    have hmem : z ∈ closedBall (0 : ℂ) R := hR (subset_tsupport μ hne)
    rw [mem_closedBall_zero_iff] at hmem
    linarith [le_max_left R 1]
  have hf1_div_meas :
      AEStronglyMeasurable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ / |z.im|) volume := by
    have heq : (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ / |z.im|) =
        fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ * |z.im|⁻¹ :=
      funext fun z ↦ div_eq_mul_inv _ _
    rw [heq]
    exact hf1_meas.mul measurable_abs_im.inv.aestronglyMeasurable
  have hf2_div_meas :
      AEStronglyMeasurable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / |z.im|) volume := by
    have heq : (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / |z.im|) =
        fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 * |z.im|⁻¹ :=
      funext fun z ↦ div_eq_mul_inv _ _
    rw [heq]
    exact hf2_meas.mul measurable_abs_im.inv.aestronglyMeasurable
  have hdiv1 : Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ / |z.im|) volume := by
    refine ((hL1 0).1.const_mul R').mono' hf1_div_meas (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
    by_cases hgt : R' < ‖z‖
    · rw [hμ_zero z hgt, zero_mul, norm_zero, zero_div]
      positivity
    · push Not at hgt
      by_cases him0 : z.im = 0
      · simp [him0]
      · have hnorm_pos : 0 < ‖z‖ :=
          (abs_pos.mpr him0).trans_le (Complex.abs_im_le_norm z)
        have hsub0 : z - ((0 : ℝ) : ℂ) = z := by simp
        rw [hsub0]
        calc ‖μ z * planarWirtingerDeriv ρ z‖ / |z.im|
            = ‖z‖ * (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z‖ * |z.im|)) := by
                field_simp [hnorm_pos.ne']
          _ ≤ R' * (‖μ z * planarWirtingerDeriv ρ z‖ / (‖z‖ * |z.im|)) :=
                mul_le_mul_of_nonneg_right hgt (div_nonneg (norm_nonneg _) (by positivity))
  have hdiv2 :
      Integrable (fun z : ℂ ↦ ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / |z.im|) volume := by
    refine ((hL2 0).1.const_mul R').mono' hf2_div_meas (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (abs_nonneg _))]
    by_cases hgt : R' < ‖z‖
    · rw [hμ_zero z hgt, zero_mul, norm_zero, zero_pow two_ne_zero, zero_div]
      positivity
    · push Not at hgt
      by_cases him0 : z.im = 0
      · simp [him0]
      · have hnorm_pos : 0 < ‖z‖ :=
          (abs_pos.mpr him0).trans_le (Complex.abs_im_le_norm z)
        have hsub0 : z - ((0 : ℝ) : ℂ) = z := by simp
        rw [hsub0]
        calc ‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / |z.im|
            = ‖z‖ * (‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / (‖z‖ * |z.im|)) := by
                field_simp [hnorm_pos.ne']
          _ ≤ R' * (‖μ z * planarWirtingerDeriv ρ z‖ ^ 2 / (‖z‖ * |z.im|)) :=
                mul_le_mul_of_nonneg_right hgt (div_nonneg (sq_nonneg _) (by positivity))
  exact ⟨108 * C_BM * M_S, by positivity, hL1, hL2, hdiv1, hdiv2⟩

end DyadicWhitneySumming

end Complex
