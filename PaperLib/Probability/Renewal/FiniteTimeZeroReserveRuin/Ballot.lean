module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Takács Ballot Theorem and Uniform-Arrival Ruin Survival

This module proves the deterministic continuous Takács ballot (rising-sun) measure identity on a
horizon `[0, T]` and deduces the exact survival probability for `n` independent uniformly
distributed arrival times with nonnegative claim weights:

1. **Cyclic shift on `[0, T)`**: `ProbabilityTheory.cyclicShift`, its measurability, interval
   membership, and measure preservation under `TauCeti.Probability.uniformMeasure 0 T`.
2. **Deterministic continuous Takács ballot theorem**: for any `T > 0`, `c > 0`, arrival times
   `t : Fin n → ℝ`, and nonnegative weights `u : Fin n → ℝ` with total weight `S = ∑ i, u i`,
   the quasi-periodic reserve `ProbabilityTheory.periodicReserve T c t u x =
   c * x - ∑ i, u i * ⌊(x - t i) / T⌋` satisfies
   `volume (ProbabilityTheory.ballotSurvSet T c t u) =
   ENNReal.ofReal (T * max (1 - S / (c * T)) 0)`,
   proved via the lower-envelope partition identity on jump-free subintervals of `[0, T)`.
3. **Uniform-arrival survival probability**: via simultaneous cyclic-shift invariance of
   `Measure.pi (fun _ : Fin n ↦ uniformMeasure 0 T)` and Tonelli's theorem, both for deterministic
   nonnegative weights (`ProbabilityTheory.pi_uniformMeasure_uniformArrivalSurvSet`) and for
   independent random nonnegative claims (`ProbabilityTheory.measureReal_uniformArrivalSurv_iid`),
   the probability that `∑_{i : V_i ≤ r} U_i ≤ c * r` for all `r ∈ [0, T]` equals
   `∫ ω, max (1 - (∑ i, U i ω) / (c * T)) 0 ∂P`.

## Main declarations

* `ProbabilityTheory.cyclicShift`, `ProbabilityTheory.measurePreserving_cyclicShift_uniformMeasure`:
  cyclic shift on `[0, T)` and its invariance under `uniformMeasure 0 T`.
* `ProbabilityTheory.periodicJumpSum`, `ProbabilityTheory.periodicReserve`,
  `ProbabilityTheory.ballotSurvSet`, `ProbabilityTheory.measurableSet_ballotSurvSet`,
  `ProbabilityTheory.volume_ballotSurvSet`, `ProbabilityTheory.uniformMeasure_ballotSurvSet`,
  `ProbabilityTheory.volume_real_ballotSurvSet_div`: quasi-periodic jump reserve and the
  deterministic continuous Takács ballot / rising-sun measure identity.
* `ProbabilityTheory.uniformArrivalSurvSet`,
  `ProbabilityTheory.measurableSet_uniformArrivalSurvSet`,
  `ProbabilityTheory.measurableSet_uniformArrivalSurvSet_prod`,
  `ProbabilityTheory.pi_uniformMeasure_uniformArrivalSurvSet`,
  `ProbabilityTheory.pi_uniformMeasure_real_uniformArrivalSurvSet`,
  `ProbabilityTheory.measureReal_uniformArrivalSurv_iid`: uniform-arrival survival set, joint
  measurability, and exact survival probability for deterministic and random claims.
-/

public section

noncomputable section

open Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Cyclic shift on `[0, T)` and uniform measure invariance -/

section CyclicShift

/-- Cyclic shift `x ↦ T * Int.fract ((x - θ) / T)` reducing `x - θ` modulo `T` into `[0, T)`. -/
def cyclicShift (T θ x : ℝ) : ℝ :=
  T * Int.fract ((x - θ) / T)

/-- Function-level unfolding of `ProbabilityTheory.cyclicShift`. -/
theorem cyclicShift_def (T θ : ℝ) :
    cyclicShift T θ = fun x ↦ T * Int.fract ((x - θ) / T) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.cyclicShift`. -/
@[simp, grind =]
theorem cyclicShift_apply (T θ x : ℝ) :
    cyclicShift T θ x = T * Int.fract ((x - θ) / T) := (rfl)

/-- Joint measurability of `(θ, x) ↦ cyclicShift T θ x`. -/
@[fun_prop]
theorem measurable_cyclicShift_prod (T : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ cyclicShift T p.1 p.2 := by
  unfold cyclicShift
  exact measurable_const.mul
    (measurable_fract.comp ((measurable_snd.sub measurable_fst).div_const T))

/-- Measurability of `x ↦ cyclicShift T θ x` for fixed `T, θ : ℝ`. -/
@[fun_prop]
theorem measurable_cyclicShift (T θ : ℝ) : Measurable (cyclicShift T θ) :=
  (measurable_cyclicShift_prod T).comp (measurable_const.prodMk measurable_id)

/-- For `0 < T`, `cyclicShift T θ x` lies in `[0, T)`. -/
theorem cyclicShift_mem_Ico {T : ℝ} (hT : 0 < T) (θ x : ℝ) :
    cyclicShift T θ x ∈ Set.Ico 0 T := by
  rw [cyclicShift_apply, Set.mem_Ico]
  exact ⟨mul_nonneg hT.le (Int.fract_nonneg _),
    (mul_lt_mul_of_pos_left (Int.fract_lt_one _) hT).trans_eq (mul_one T)⟩

private lemma cyclicShift_reduce_shift {T : ℝ} (hT : 0 < T) (θ x : ℝ) :
    cyclicShift T θ x = cyclicShift T (cyclicShift T 0 θ) x := by
  rw [cyclicShift_apply, cyclicShift_apply, cyclicShift_apply, sub_zero]
  congr 1
  have hθ : (x - θ) / T = (x - T * Int.fract (θ / T)) / T - (⌊θ / T⌋ : ℝ) := by
    rw [Int.fract]; field_simp [hT.ne']; ring
  rw [hθ, Int.fract_sub_intCast]

private lemma cyclicShift_eq_sub_of_le {T θ x : ℝ} (hT : 0 < T) (hθ : θ ∈ Set.Ico 0 T)
    (hx : x ∈ Set.Ico 0 T) (hθx : θ ≤ x) : cyclicShift T θ x = x - θ := by
  rw [cyclicShift_apply, Int.fract_eq_self.mpr ⟨div_nonneg (sub_nonneg.mpr hθx) hT.le,
    (div_lt_one hT).mpr (by linarith [hθ.1, hx.2])⟩, mul_div_cancel₀ _ hT.ne']

private lemma cyclicShift_eq_sub_add_of_lt {T θ x : ℝ} (hT : 0 < T) (hθ : θ ∈ Set.Ico 0 T)
    (hx : x ∈ Set.Ico 0 T) (hxθ : x < θ) : cyclicShift T θ x = x - θ + T := by
  rw [cyclicShift_apply]
  have h1 : (x - θ) / T = (x - θ + T) / T - (1 : ℤ) := by
    push_cast; field_simp [hT.ne']; ring
  rw [h1, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨div_nonneg (by linarith [hx.1, hθ.2]) hT.le,
    (div_lt_one hT).mpr (by linarith)⟩, mul_div_cancel₀ _ hT.ne']

/-- For `0 < T` and every `θ : ℝ`, the cyclic shift `cyclicShift T θ` preserves
`uniformMeasure 0 T`. -/
theorem measurePreserving_cyclicShift_uniformMeasure {T : ℝ} (hT : 0 < T) (θ : ℝ) :
    MeasurePreserving (cyclicShift T θ) (uniformMeasure 0 T) (uniformMeasure 0 T) := by
  refine ⟨measurable_cyclicShift T θ, ?_⟩
  rw [show cyclicShift T θ = cyclicShift T (cyclicShift T 0 θ) from
    funext fun x ↦ cyclicShift_reduce_shift hT θ x]
  set θ₀ := cyclicShift T 0 θ
  have hθ₀ : θ₀ ∈ Set.Ico 0 T := cyclicShift_mem_Ico hT 0 θ
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_cyclicShift T θ₀) hs, uniformMeasure_apply,
    uniformMeasure_apply, sub_zero]
  congr 1
  have hIco_ae : (Set.Ico (0 : ℝ) T : Set ℝ) =ᵐ[volume] Set.Ioc 0 T :=
    Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
  rw [measure_congr (Filter.EventuallyEqSet.inter .rfl hIco_ae.symm),
    measure_congr (Filter.EventuallyEqSet.inter .rfl hIco_ae.symm)]
  have hsplit1 : (cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico 0 T =
      ((cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico 0 θ₀) ∪
      ((cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico θ₀ T) := by
    rw [← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico hθ₀.1 hθ₀.2.le]
  have hdisj1 : Disjoint ((cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico 0 θ₀)
      ((cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico θ₀ T) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2.2 h2.2.1
  have hpiece1 : (cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico 0 θ₀ =
      (fun x ↦ x + (T - θ₀)) ⁻¹' (s ∩ Set.Ico (T - θ₀) T) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    refine ⟨fun ⟨hx_s, hx0, hxθ⟩ ↦ ?_, fun ⟨hx_s, h1, h2⟩ ↦ ?_⟩
    · have hval := cyclicShift_eq_sub_add_of_lt (x := x) hT hθ₀ ⟨hx0, hxθ.trans hθ₀.2⟩ hxθ
      rw [hval, show x - θ₀ + T = x + (T - θ₀) by ring] at hx_s
      exact ⟨hx_s, by linarith, by linarith⟩
    · have hval := cyclicShift_eq_sub_add_of_lt (x := x) hT hθ₀
        ⟨by linarith, by linarith [hθ₀.2]⟩ (by linarith)
      exact ⟨by rwa [hval, show x - θ₀ + T = x + (T - θ₀) by ring], by linarith, by linarith⟩
  have hpiece2 : (cyclicShift T θ₀) ⁻¹' s ∩ Set.Ico θ₀ T =
      (fun x ↦ x + (-θ₀)) ⁻¹' (s ∩ Set.Ico 0 (T - θ₀)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    refine ⟨fun ⟨hx_s, hθx, hxT⟩ ↦ ?_, fun ⟨hx_s, h1, h2⟩ ↦ ?_⟩
    · have hval := cyclicShift_eq_sub_of_le (x := x) hT hθ₀ ⟨hθ₀.1.trans hθx, hxT⟩ hθx
      rw [hval, show x - θ₀ = x + (-θ₀) by ring] at hx_s
      exact ⟨hx_s, by linarith, by linarith⟩
    · have hval := cyclicShift_eq_sub_of_le (x := x) hT hθ₀
        ⟨by linarith [hθ₀.1], by linarith⟩ (by linarith)
      exact ⟨by rwa [hval, show x - θ₀ = x + (-θ₀) by ring], by linarith, by linarith⟩
  have hsplit2 : s ∩ Set.Ico 0 T =
      (s ∩ Set.Ico (T - θ₀) T) ∪ (s ∩ Set.Ico 0 (T - θ₀)) := by
    rw [Set.union_comm, ← Set.inter_union_distrib_left,
      Set.Ico_union_Ico_eq_Ico (sub_nonneg.mpr hθ₀.2.le) (by linarith [hθ₀.1])]
  have hdisj2 : Disjoint (s ∩ Set.Ico (T - θ₀) T) (s ∩ Set.Ico 0 (T - θ₀)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.2 h1.2.1
  rw [hsplit1, measure_union hdisj1 ((measurable_cyclicShift T θ₀ hs).inter measurableSet_Ico),
    hpiece1, hpiece2, measure_preimage_add_right, measure_preimage_add_right,
    ← measure_union hdisj2 (hs.inter measurableSet_Ico), hsplit2]

end CyclicShift

/-! ### Deterministic continuous Takács ballot theorem -/

section ContinuousBallot

/-- Quasi-periodic cumulative jump function `A(x) = ∑ i, u i * ⌊(x - t i) / T⌋` on `ℝ`. -/
def periodicJumpSum {n : ℕ} (T : ℝ) (t u : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, u i * (⌊(x - t i) / T⌋ : ℝ)

/-- Function-level unfolding of `ProbabilityTheory.periodicJumpSum`. -/
theorem periodicJumpSum_def {n : ℕ} (T : ℝ) (t u : Fin n → ℝ) :
    periodicJumpSum T t u = fun x ↦ ∑ i : Fin n, u i * (⌊(x - t i) / T⌋ : ℝ) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.periodicJumpSum`. -/
@[simp, grind =]
theorem periodicJumpSum_apply {n : ℕ} (T : ℝ) (t u : Fin n → ℝ) (x : ℝ) :
    periodicJumpSum T t u x = ∑ i : Fin n, u i * (⌊(x - t i) / T⌋ : ℝ) := (rfl)

/-- Quasi-periodic reserve trajectory `h(x) = c * x - periodicJumpSum T t u x` on `ℝ`. -/
def periodicReserve {n : ℕ} (T c : ℝ) (t u : Fin n → ℝ) (x : ℝ) : ℝ :=
  c * x - periodicJumpSum T t u x

/-- Function-level unfolding of `ProbabilityTheory.periodicReserve`. -/
theorem periodicReserve_def {n : ℕ} (T c : ℝ) (t u : Fin n → ℝ) :
    periodicReserve T c t u = fun x ↦ c * x - periodicJumpSum T t u x := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.periodicReserve`. -/
@[simp, grind =]
theorem periodicReserve_apply {n : ℕ} (T c : ℝ) (t u : Fin n → ℝ) (x : ℝ) :
    periodicReserve T c t u x = c * x - periodicJumpSum T t u x := (rfl)

/-- The set of cyclic starting points `θ ∈ [0, T)` from which the quasi-periodic reserve stays at or
above its starting level over `[θ, θ + T]`. -/
def ballotSurvSet {n : ℕ} (T c : ℝ) (t u : Fin n → ℝ) : Set ℝ :=
  {θ ∈ Set.Ico 0 T | ∀ r ∈ Set.Icc 0 T, periodicReserve T c t u θ ≤ periodicReserve T c t u (θ + r)}

/-- Structural unfolding of `ProbabilityTheory.ballotSurvSet`. -/
theorem ballotSurvSet_def {n : ℕ} (T c : ℝ) (t u : Fin n → ℝ) :
    ballotSurvSet T c t u =
      {θ ∈ Set.Ico 0 T |
        ∀ r ∈ Set.Icc 0 T, periodicReserve T c t u θ ≤ periodicReserve T c t u (θ + r)} := (rfl)

/-- Membership characterization for `ProbabilityTheory.ballotSurvSet`. -/
@[simp, grind =]
theorem mem_ballotSurvSet_iff {n : ℕ} {T c : ℝ} {t u : Fin n → ℝ} {θ : ℝ} :
    θ ∈ ballotSurvSet T c t u ↔
      θ ∈ Set.Ico 0 T ∧
        ∀ r ∈ Set.Icc 0 T, periodicReserve T c t u θ ≤ periodicReserve T c t u (θ + r) := Iff.rfl

private lemma periodicJumpSum_mono {n : ℕ} {T : ℝ} (hT : 0 < T) (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) : Monotone (periodicJumpSum T t u) := fun _ _ hxy ↦
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (by exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hT.le))
    (hu i)

private lemma periodicJumpSum_add_period {n : ℕ} {T : ℝ} (hT : T ≠ 0) (t u : Fin n → ℝ) (x : ℝ) :
    periodicJumpSum T t u (x + T) = periodicJumpSum T t u x + ∑ i : Fin n, u i := by
  simp only [periodicJumpSum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (x + T - t i) / T = (x - t i) / T + (1 : ℤ) := by
    push_cast; field_simp [hT]; ring
  rw [h1, Int.floor_add_intCast]; push_cast; ring

private lemma periodicReserve_add_period {n : ℕ} {T : ℝ} (hT : T ≠ 0) (c : ℝ) (t u : Fin n → ℝ)
    (x : ℝ) :
    periodicReserve T c t u (x + T) = periodicReserve T c t u x + (c * T - ∑ i : Fin n, u i) := by
  rw [periodicReserve_apply, periodicReserve_apply, periodicJumpSum_add_period hT]; ring

private lemma periodicReserve_add_nat_mul_period {n : ℕ} {T : ℝ} (hT : T ≠ 0) (c : ℝ)
    (t u : Fin n → ℝ) (x : ℝ) (k : ℕ) :
    periodicReserve T c t u (x + k * T) =
      periodicReserve T c t u x + k * (c * T - ∑ i : Fin n, u i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, periodicReserve_add_period hT, ih]; ring

private lemma floor_add_sub_floor_eq_indicator {T θ r t : ℝ} (hT : 0 < T) (hr : r ∈ Set.Icc 0 T)
    (hfr : Int.fract ((t - θ) / T) ≠ 0) :
    ((⌊(θ + r - t) / T⌋ : ℝ) - (⌊(θ - t) / T⌋ : ℝ)) =
      (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) (cyclicShift T θ t) := by
  set a := (θ - t) / T
  set δ := r / T
  have hδ0 : 0 ≤ δ := div_nonneg hr.1 hT.le
  have hδ1 : δ ≤ 1 := (div_le_one hT).mpr hr.2
  have hneg : (t - θ) / T = -a := by simp only [a]; ring
  have hfa_ne : Int.fract a ≠ 0 := fun h0 ↦ hfr (by rw [hneg, Int.fract_neg_eq_zero.mpr h0])
  have hfr_eq : Int.fract ((t - θ) / T) = 1 - Int.fract a := by rw [hneg, Int.fract_neg hfa_ne]
  have hsum : (θ + r - t) / T = (⌊a⌋ : ℝ) + (Int.fract a + δ) := by
    rw [show (θ + r - t) / T = a + δ by simp only [a, δ]; ring, ← add_assoc, Int.floor_add_fract]
  have hdiff : (⌊(θ + r - t) / T⌋ : ℝ) - (⌊(θ - t) / T⌋ : ℝ) = (⌊Int.fract a + δ⌋ : ℝ) := by
    change (⌊(θ + r - t) / T⌋ : ℝ) - (⌊a⌋ : ℝ) = _
    rw [hsum, Int.floor_intCast_add]; push_cast; ring
  have hcond : cyclicShift T θ t ≤ r ↔ 1 ≤ Int.fract a + δ := by
    rw [cyclicShift_apply, hfr_eq, show δ = r / T from rfl, ← sub_le_iff_le_add', le_div_iff₀' hT]
  rw [hdiff]
  by_cases hle : cyclicShift T θ t ≤ r
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hle)]
    have hfl1 : ⌊Int.fract a + δ⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast hcond.mp hle, by push_cast; linarith [Int.fract_lt_one a]⟩
    exact_mod_cast hfl1
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr hle)]
    have hfl0 : ⌊Int.fract a + δ⌋ = 0 := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast add_nonneg (Int.fract_nonneg a) hδ0,
       by simpa using not_le.mp (hcond.not.mp hle)⟩
    exact_mod_cast hfl0

/-- Away from the finite jump grid `{t_i + k T}`, increments of `periodicReserve T c t u` over
`r ∈ [0, T]` agree identically with the cyclically shifted cumulative claim reserve. -/
theorem periodicReserve_add_sub_eq {n : ℕ} {T c θ r : ℝ} {t u : Fin n → ℝ} (hT : 0 < T)
    (hr : r ∈ Set.Icc 0 T) (hfr : ∀ i, Int.fract ((t i - θ) / T) ≠ 0) :
    periodicReserve T c t u (θ + r) - periodicReserve T c t u θ =
      c * r - ∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (cyclicShift T θ (t i)) := by
  rw [periodicReserve_apply, periodicReserve_apply, periodicJumpSum_apply, periodicJumpSum_apply]
  have hsub : (∑ i : Fin n, u i * (⌊(θ + r - t i) / T⌋ : ℝ)) -
      (∑ i : Fin n, u i * (⌊(θ - t i) / T⌋ : ℝ)) =
      ∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (cyclicShift T θ (t i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, floor_add_sub_floor_eq_indicator hT hr (hfr i)]
    by_cases hi : cyclicShift T θ (t i) ∈ Set.Iic r <;> simp [Set.indicator]
  linarith

private lemma periodicJumpSum_eq_on_Ico_of_no_jump {n : ℕ} {T a b : ℝ} (t u : Fin n → ℝ)
    (hT : 0 < T) (hno : ∀ y ∈ Set.Ioo a b, ∀ i, Int.fract ((y - t i) / T) ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ico a b) :
    periodicJumpSum T t u x = periodicJumpSum T t u a := by
  simp only [periodicJumpSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) ?_
  have hle : ⌊(a - t i) / T⌋ ≤ ⌊(x - t i) / T⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx.1 _) hT.le)
  have hge : ⌊(x - t i) / T⌋ ≤ ⌊(a - t i) / T⌋ := by
    by_contra! hlt
    set k : ℤ := ⌊(a - t i) / T⌋ + 1
    have hk_gt : (a - t i) / T < (k : ℝ) := by exact_mod_cast Int.lt_floor_add_one ((a - t i) / T)
    have hk_le_x : (k : ℝ) ≤ (x - t i) / T := Int.le_floor.mp hlt
    let y : ℝ := t i + (k : ℝ) * T
    have hy_mem : y ∈ Set.Ioo a b :=
      ⟨by linarith [(div_lt_iff₀ hT).mp hk_gt],
       (show y ≤ x by linarith [(le_div_iff₀ hT).mp hk_le_x]).trans_lt hx.2⟩
    exact hno y hy_mem i (by
      rw [show (y - t i) / T = (k : ℝ) by dsimp [y]; field_simp [hT.ne']; ring, Int.fract_intCast])
  exact_mod_cast le_antisymm hge hle

private def ballotEnvelope {n : ℕ} (T c : ℝ) (t u : Fin n → ℝ) (x : ℝ) : ℝ :=
  sInf (periodicReserve T c t u '' Set.Ici x)

private lemma decompose_Ici_period {T x s : ℝ} (hT : 0 < T) (hs : x ≤ s) :
    ∃ (k : ℕ) (r : ℝ), r ∈ Set.Icc 0 T ∧ s = (x + r) + (k : ℝ) * T := by
  have hsx : 0 ≤ s - x := sub_nonneg.mpr hs
  refine ⟨⌊(s - x) / T⌋₊, s - x - (⌊(s - x) / T⌋₊ : ℝ) * T, ⟨?_, ?_⟩, by ring⟩
  · have := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hsx hT.le)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith
  · have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((s - x) / T)) hT
    rw [div_mul_cancel₀ _ hT.ne'] at this; linarith

private lemma bddBelow_periodicReserve_Ici {n : ℕ} {T c : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T) (x : ℝ) :
    BddBelow (periodicReserve T c t u '' Set.Ici x) := by
  refine ⟨c * x - periodicJumpSum T t u (x + T), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨k, r, hr, rfl⟩ := decompose_Ici_period hT hs
  rw [periodicReserve_add_nat_mul_period hT.ne', periodicReserve_apply]
  have h1 : 0 ≤ (k : ℝ) * (c * T - ∑ i : Fin n, u i) :=
    mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hdrift)
  have h2 : c * x ≤ c * (x + r) := mul_le_mul_of_nonneg_left (by linarith [hr.1]) hc.le
  have h3 : periodicJumpSum T t u (x + r) ≤ periodicJumpSum T t u (x + T) :=
    periodicJumpSum_mono hT t hu (by linarith [hr.2])
  linarith

private lemma ballotEnvelope_le_self {n : ℕ} {T c : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T) (x : ℝ) :
    ballotEnvelope T c t u x ≤ periodicReserve T c t u x :=
  csInf_le (bddBelow_periodicReserve_Ici t hT hc hu hdrift x) ⟨x, le_rfl, rfl⟩

private lemma ballotEnvelope_mono {n : ℕ} {T c : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T) :
    Monotone (ballotEnvelope T c t u) := fun x y hxy ↦
  csInf_le_csInf (bddBelow_periodicReserve_Ici t hT hc hu hdrift x)
    ⟨periodicReserve T c t u y, y, le_rfl, rfl⟩ (Set.image_mono (Set.Ici_subset_Ici.mpr hxy))

private lemma ballotEnvelope_add_period {n : ℕ} {T c : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T) (x : ℝ) :
    ballotEnvelope T c t u (x + T) = ballotEnvelope T c t u x + (c * T - ∑ i : Fin n, u i) := by
  have hne : (periodicReserve T c t u '' Set.Ici x).Nonempty := ⟨_, x, le_rfl, rfl⟩
  have hbdd := bddBelow_periodicReserve_Ici t hT hc hu hdrift x
  have hset : periodicReserve T c t u '' Set.Ici (x + T) =
      (fun y ↦ y + (c * T - ∑ i : Fin n, u i)) '' (periodicReserve T c t u '' Set.Ici x) := by
    ext z
    simp only [Set.mem_image, Set.mem_Ici]
    refine ⟨fun ⟨s, hs, hsz⟩ ↦ ⟨periodicReserve T c t u (s - T), ⟨s - T, by linarith, rfl⟩,
        by rw [← hsz, ← periodicReserve_add_period hT.ne', sub_add_cancel]⟩,
      fun ⟨_, ⟨s, hs, rfl⟩, hsz⟩ ↦
        ⟨s + T, by linarith, by rw [periodicReserve_add_period hT.ne', hsz]⟩⟩
  refine le_antisymm ?_ ?_
  · rw [ballotEnvelope, ballotEnvelope, ← sub_le_iff_le_add]
    refine le_csInf hne ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [sub_le_iff_le_add]
    exact csInf_le (bddBelow_periodicReserve_Ici t hT hc hu hdrift (x + T))
      ⟨s + T, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hs]),
        periodicReserve_add_period hT.ne' c t u s⟩
  · rw [ballotEnvelope, ballotEnvelope, hset]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hle := csInf_le hbdd ⟨s, hs, rfl⟩
    linarith

private lemma ballotEnvelope_eq_self_iff {n : ℕ} {T c : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T) (θ : ℝ) :
    ballotEnvelope T c t u θ = periodicReserve T c t u θ ↔
      ∀ r ∈ Set.Icc 0 T, periodicReserve T c t u θ ≤ periodicReserve T c t u (θ + r) := by
  refine ⟨fun heq r hr ↦ ?_, fun hballot ↦ ?_⟩
  · rw [← heq]
    exact csInf_le (bddBelow_periodicReserve_Ici t hT hc hu hdrift θ)
      ⟨θ + r, Set.mem_Ici.mpr (by linarith [hr.1]), rfl⟩
  · refine le_antisymm (ballotEnvelope_le_self t hT hc hu hdrift θ)
      (le_csInf ⟨_, θ, le_rfl, rfl⟩ ?_)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨k, r, hr, rfl⟩ := decompose_Ici_period hT hs
    rw [periodicReserve_add_nat_mul_period hT.ne']
    have h1 := hballot r hr
    have h2 : 0 ≤ (k : ℝ) * (c * T - ∑ i : Fin n, u i) :=
      mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hdrift)
    linarith

private lemma ballotEnvelope_eq_min_on_Ico {n : ℕ} {T c a b : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T)
    (hno : ∀ y ∈ Set.Ioo a b, ∀ i, Int.fract ((y - t i) / T) ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ico a b) :
    ballotEnvelope T c t u x = min (periodicReserve T c t u x) (ballotEnvelope T c t u b) := by
  refine le_antisymm
    (le_min (ballotEnvelope_le_self t hT hc hu hdrift x)
      (ballotEnvelope_mono t hT hc hu hdrift hx.2.le))
    (le_csInf ⟨_, x, le_rfl, rfl⟩ ?_)
  rintro _ ⟨s, hs, rfl⟩
  have hxs : x ≤ s := Set.mem_Ici.mp hs
  by_cases hsb : s < b
  · have hA : periodicJumpSum T t u s = periodicJumpSum T t u x :=
      (periodicJumpSum_eq_on_Ico_of_no_jump t u hT hno ⟨hx.1.trans hxs, hsb⟩).trans
        (periodicJumpSum_eq_on_Ico_of_no_jump t u hT hno hx).symm
    exact (min_le_left _ _).trans
      (by rw [periodicReserve_apply, periodicReserve_apply, hA]; nlinarith)
  · exact (min_le_right _ _).trans
      (csInf_le (bddBelow_periodicReserve_Ici t hT hc hu hdrift b) ⟨s, not_lt.mp hsb, rfl⟩)

private lemma volume_ballotEnvelope_eq_on_Ico {n : ℕ} {T c a b : ℝ} (t : Fin n → ℝ) {u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) (hdrift : ∑ i : Fin n, u i ≤ c * T)
    (hab : a < b) (hno : ∀ y ∈ Set.Ioo a b, ∀ i, Int.fract ((y - t i) / T) ≠ 0) :
    MeasurableSet {x ∈ Set.Ico a b | ballotEnvelope T c t u x = periodicReserve T c t u x} ∧
      volume {x ∈ Set.Ico a b | ballotEnvelope T c t u x = periodicReserve T c t u x} =
        ENNReal.ofReal ((ballotEnvelope T c t u b - ballotEnvelope T c t u a) / c) := by
  have hHb_le : ballotEnvelope T c t u b ≤ periodicReserve T c t u a + c * (b - a) := by
    have h1 := ballotEnvelope_le_self t hT hc hu hdrift b
    have h2 : periodicJumpSum T t u a ≤ periodicJumpSum T t u b :=
      periodicJumpSum_mono hT t hu hab.le
    rw [periodicReserve_apply] at h1 ⊢; linarith
  have hlin : ∀ x ∈ Set.Ico a b,
      periodicReserve T c t u x = periodicReserve T c t u a + c * (x - a) := fun x hx ↦ by
    rw [periodicReserve_apply, periodicReserve_apply,
      periodicJumpSum_eq_on_Ico_of_no_jump t u hT hno hx]; ring
  set xstar : ℝ := a + (ballotEnvelope T c t u b - periodicReserve T c t u a) / c
  have hmem_iff : ∀ x ∈ Set.Ico a b,
      ballotEnvelope T c t u x = periodicReserve T c t u x ↔ x ≤ xstar := fun x hx ↦ by
    rw [ballotEnvelope_eq_min_on_Ico t hT hc hu hdrift hno hx, min_eq_left_iff, hlin x hx]
    dsimp only [xstar]
    rw [← le_sub_iff_add_le', ← le_div_iff₀' hc, sub_le_iff_le_add']
  have hHa := ballotEnvelope_eq_min_on_Ico t hT hc hu hdrift hno (Set.left_mem_Ico.mpr hab)
  have hset : {x ∈ Set.Ico a b | ballotEnvelope T c t u x = periodicReserve T c t u x} =
      Set.Ico a b ∩ Set.Iic xstar := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun ⟨hx, heq⟩ ↦ ⟨hx, (hmem_iff x hx).mp heq⟩,
      fun ⟨hx, hle⟩ ↦ ⟨hx, (hmem_iff x hx).mpr hle⟩⟩
  rw [hset]
  refine ⟨measurableSet_Ico.inter measurableSet_Iic, ?_⟩
  by_cases hcmp : ballotEnvelope T c t u b ≤ periodicReserve T c t u a
  · have hHa_eq : ballotEnvelope T c t u a = ballotEnvelope T c t u b := by
      rw [hHa, min_eq_right hcmp]
    have hxstar_le : xstar ≤ a := by
      have : (ballotEnvelope T c t u b - periodicReserve T c t u a) / c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcmp) hc.le
      linarith
    have hsub : Set.Ico a b ∩ Set.Iic xstar ⊆ {a} := fun x ⟨hx, hle⟩ ↦
      Set.mem_singleton_iff.mpr (le_antisymm (hle.trans hxstar_le) hx.1)
    rw [measure_mono_null hsub Real.volume_singleton, hHa_eq, sub_self, zero_div,
      ENNReal.ofReal_zero]
  · push Not at hcmp
    have hHa_eq : ballotEnvelope T c t u a = periodicReserve T c t u a := by
      rw [hHa, min_eq_left hcmp.le]
    have hxstar_le : xstar ≤ b := by
      have : (ballotEnvelope T c t u b - periodicReserve T c t u a) / c ≤ b - a :=
        (div_le_iff₀' hc).mpr (by linarith)
      linarith
    have hvol : volume (Set.Ico a b ∩ Set.Iic xstar) = ENNReal.ofReal (xstar - a) := by
      rcases eq_or_lt_of_le hxstar_le with hxb | hxb
      · rw [Set.inter_eq_left.mpr fun _ (hx : _ ∈ Set.Ico a b) ↦ hx.2.le.trans_eq hxb.symm,
          Real.volume_Ico, hxb]
      · have hinter : Set.Ico a b ∩ Set.Iic xstar = Set.Icc a xstar := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hxb⟩, h2⟩⟩
        rw [hinter, Real.volume_Icc]
    rw [hvol, hHa_eq]; congr 1; dsimp only [xstar]; ring

private lemma exists_jump_free_partition {n : ℕ} {T : ℝ} (hT : 0 < T) (t : Fin n → ℝ) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (e : Fin m ↪o ℝ),
      e ⟨0, by omega⟩ = 0 ∧ e ⟨m - 1, by omega⟩ = T ∧
      ∀ j : Fin (m - 1), ∀ y ∈ Set.Ioo (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩),
        ∀ i : Fin n, Int.fract ((y - t i) / T) ≠ 0 := by
  classical
  let pts : Finset ℝ :=
    insert 0 (insert T (Finset.univ.image fun i : Fin n ↦ cyclicShift T 0 (t i)))
  have h0_mem : (0 : ℝ) ∈ pts := Finset.mem_insert_self 0 _
  have hT_mem : T ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self T _)
  have hpts_bounds : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ T := fun x hx ↦ by
    simp only [pts, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨le_rfl, hT.le⟩
    · exact ⟨hT.le, le_rfl⟩
    · exact ⟨(cyclicShift_mem_Ico hT 0 (t i)).1, (cyclicShift_mem_Ico hT 0 (t i)).2.le⟩
  have hm2 : 2 ≤ pts.card := by
    calc 2 = ({0, T} : Finset ℝ).card := by rw [Finset.card_pair hT.ne]
      _ ≤ pts.card := Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (· ▸ h0_mem) (· ▸ hT_mem)
  let e : Fin pts.card ↪o ℝ := pts.orderEmbOfFin rfl
  have he_mem : ∀ k, e k ∈ pts := fun k ↦ Finset.orderEmbOfFin_mem pts rfl k
  have he_range : Set.range e = (pts : Set ℝ) := Finset.range_orderEmbOfFin pts rfl
  have he0 : e ⟨0, by omega⟩ = 0 := by
    obtain ⟨k, hk⟩ : 0 ∈ Set.range e := he_range.symm ▸ h0_mem
    refine le_antisymm ?_ (hpts_bounds _ (he_mem _)).1
    exact hk ▸ e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
  have he_last : e ⟨pts.card - 1, by omega⟩ = T := by
    obtain ⟨k, hk⟩ : T ∈ Set.range e := he_range.symm ▸ hT_mem
    refine le_antisymm (hpts_bounds _ (he_mem _)).2 ?_
    calc T = e k := hk.symm
      _ ≤ e ⟨pts.card - 1, by omega⟩ := e.monotone (Fin.mk_le_mk.mpr (by omega))
  refine ⟨pts.card, hm2, e, he0, he_last, fun j y hy i hfr0 ↦ ?_⟩
  have hy0 : 0 < y :=
    (he0 ▸ e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))).trans_lt hy.1
  have hyT : y < T :=
    hy.2.trans_le (he_last ▸ e.monotone (Fin.mk_le_mk.mpr (show j.val + 1 ≤ pts.card - 1 by omega)))
  have hshift_eq : cyclicShift T 0 (t i) = y := by
    have hsub : (y - t i) / T = (⌊(y - t i) / T⌋ : ℝ) := by
      linarith [Int.floor_add_fract ((y - t i) / T)]
    have hti : (t i - 0) / T = y / T + ((-⌊(y - t i) / T⌋ : ℤ) : ℝ) := by
      push_cast; rw [← hsub]; ring
    rw [cyclicShift_apply, hti, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨div_nonneg hy0.le hT.le, (div_lt_one hT).mpr hyT⟩,
      mul_div_cancel₀ _ hT.ne']
  have hy_pts : y ∈ pts := hshift_eq ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨k, hk⟩ : y ∈ Set.range e := he_range.symm ▸ hy_pts
  have h1 : j.val < k.val := e.lt_iff_lt.mp (hk.symm ▸ hy.1)
  have h2 : k.val < j.val + 1 := e.lt_iff_lt.mp (hk.symm ▸ hy.2)
  omega

private lemma ballotSurvSet_meas_and_vol {n : ℕ} {T c : ℝ} {t u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) :
    MeasurableSet (ballotSurvSet T c t u) ∧
      volume (ballotSurvSet T c t u) =
        ENNReal.ofReal (T * max (1 - (∑ i : Fin n, u i) / (c * T)) 0) := by
  classical
  set S : ℝ := ∑ i : Fin n, u i
  by_cases hgt : c * T < S
  · have hempty : ballotSurvSet T c t u = ∅ := by
      ext θ
      simp only [mem_ballotSurvSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
      intro _
      exact ⟨T, ⟨hT.le, le_rfl⟩, by rw [periodicReserve_add_period hT.ne']; linarith⟩
    have hmax : max (1 - S / (c * T)) 0 = 0 := by
      rw [max_eq_right_iff, sub_nonpos, one_le_div (mul_pos hc hT)]; exact hgt.le
    rw [hempty, hmax, mul_zero, ENNReal.ofReal_zero]
    exact ⟨MeasurableSet.empty, measure_empty⟩
  · push Not at hgt
    obtain ⟨m, hm2, e, he0, he_last, hno_jump⟩ := exists_jump_free_partition hT t
    let cell : Fin (m - 1) → Set ℝ := fun j ↦
      {x ∈ Set.Ico (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) |
        ballotEnvelope T c t u x = periodicReserve T c t u x}
    have hcover : Set.Ico 0 T =
        ⋃ j : Fin (m - 1), Set.Ico (e ⟨j.val, by omega⟩) (e ⟨j.val + 1, by omega⟩) := by
      ext x
      simp only [Set.mem_Ico, Set.mem_iUnion]
      refine ⟨fun ⟨hx0, hxT⟩ ↦ ?_, fun ⟨j, hj1, hj2⟩ ↦
        ⟨(he0 ▸ e.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))).trans hj1,
         hj2.trans_le (he_last ▸ e.monotone (Fin.mk_le_mk.mpr (by omega)))⟩⟩
      let s_le : Finset (Fin m) := Finset.univ.filter fun k ↦ e k ≤ x
      have hs_ne : s_le.Nonempty := ⟨⟨0, by omega⟩, by simp [s_le, he0, hx0]⟩
      set k := s_le.max' hs_ne
      have hk_le : e k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s_le hs_ne)).2
      have hk_lt : k.val < m - 1 := by
        by_contra! hge
        have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext (show k.val = m - 1 by omega)
        rw [hk_eq, he_last] at hk_le; linarith
      refine ⟨⟨k.val, hk_lt⟩, hk_le, ?_⟩
      by_contra! hle_succ
      exact Nat.not_succ_le_self k.val
        (Finset.le_max' s_le ⟨k.val + 1, by omega⟩ (by simp [s_le, hle_succ]))
    have hballot_eq : ballotSurvSet T c t u = ⋃ j : Fin (m - 1), cell j := by
      ext θ
      simp only [mem_ballotSurvSet_iff, ← ballotEnvelope_eq_self_iff t hT hc hu hgt,
        Set.mem_iUnion, cell, Set.mem_ofPred_eq, hcover]
      exact ⟨fun ⟨⟨j, hj⟩, heq⟩ ↦ ⟨j, hj, heq⟩, fun ⟨j, hj, heq⟩ ↦ ⟨⟨j, hj⟩, heq⟩⟩
    have hdisj : Pairwise (Disjoint on cell) := fun j₁ j₂ hne ↦
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hle : e ⟨j₁.val + 1, by omega⟩ ≤ e ⟨j₂.val, by omega⟩ :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [hx1.1.2, hx2.1.1]
        · have hle : e ⟨j₂.val + 1, by omega⟩ ≤ e ⟨j₁.val, by omega⟩ :=
            e.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [hx2.1.2, hx1.1.1]
    have hcell : ∀ j : Fin (m - 1), MeasurableSet (cell j) ∧
        volume (cell j) =
          ENNReal.ofReal ((ballotEnvelope T c t u (e ⟨j.val + 1, by omega⟩) -
            ballotEnvelope T c t u (e ⟨j.val, by omega⟩)) / c) := fun j ↦
      volume_ballotEnvelope_eq_on_Ico t hT hc hu hgt
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))) (hno_jump j)
    rw [hballot_eq]
    refine ⟨MeasurableSet.iUnion fun j ↦ (hcell j).1, ?_⟩
    rw [measure_iUnion hdisj fun j ↦ (hcell j).1]
    simp_rw [tsum_fintype, (hcell _).2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (sub_nonneg.mpr
      (ballotEnvelope_mono t hT hc hu hgt (e.monotone (Fin.mk_le_mk.mpr (by omega))))) hc.le]
    have htele : (∑ j : Fin (m - 1),
        (ballotEnvelope T c t u (e ⟨j.val + 1, by omega⟩) -
          ballotEnvelope T c t u (e ⟨j.val, by omega⟩)) / c) =
        (ballotEnvelope T c t u T - ballotEnvelope T c t u 0) / c := by
      rw [← Finset.sum_div]; congr 1
      let g : ℕ → ℝ := fun k ↦ if h : k < m then ballotEnvelope T c t u (e ⟨k, h⟩) else 0
      have hsum_eq : (∑ j : Fin (m - 1),
          (ballotEnvelope T c t u (e ⟨j.val + 1, by omega⟩) -
            ballotEnvelope T c t u (e ⟨j.val, by omega⟩))) =
          ∑ j ∈ Finset.range (m - 1), (g (j + 1) - g j) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ g (j + 1) - g j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [g, show j.val + 1 < m by omega, show j.val < m by omega]
      rw [hsum_eq, Finset.sum_range_sub g (m - 1)]
      simp [g, show m - 1 < m by omega, show 0 < m by omega, he0, he_last]
    have hper := ballotEnvelope_add_period t hT hc hu hgt 0
    rw [zero_add] at hper
    rw [htele, hper, add_sub_cancel_left]
    congr 1
    rw [max_eq_left (sub_nonneg.mpr ((div_le_one (mul_pos hc hT)).mpr hgt))]
    dsimp only [S]
    field_simp [hc.ne', hT.ne']

/-- Measurability of `ProbabilityTheory.ballotSurvSet T c t u` when `0 < T`, `0 < c`, and
`0 ≤ u i` for all `i`. -/
theorem measurableSet_ballotSurvSet {n : ℕ} {T c : ℝ} {t u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) :
    MeasurableSet (ballotSurvSet T c t u) :=
  (ballotSurvSet_meas_and_vol hT hc hu).1

/-- **Deterministic continuous Takács ballot / rising-sun theorem**: for `0 < T`, `0 < c`, arbitrary
arrival times `t : Fin n → ℝ`, and nonnegative weights `u : Fin n → ℝ`, the Lebesgue measure of
`ballotSurvSet T c t u` equals `ENNReal.ofReal (T * max (1 - (∑ i, u i) / (c * T)) 0)`. -/
theorem volume_ballotSurvSet {n : ℕ} {T c : ℝ} {t u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) :
    volume (ballotSurvSet T c t u) =
      ENNReal.ofReal (T * max (1 - (∑ i : Fin n, u i) / (c * T)) 0) :=
  (ballotSurvSet_meas_and_vol hT hc hu).2

/-- Uniform-measure form of the deterministic continuous Takács ballot theorem:
`uniformMeasure 0 T (ballotSurvSet T c t u) = ENNReal.ofReal (max (1 - (∑ i, u i) / (c * T)) 0)`.
-/
theorem uniformMeasure_ballotSurvSet {n : ℕ} {T c : ℝ} {t u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) :
    uniformMeasure 0 T (ballotSurvSet T c t u) =
      ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) := by
  rw [uniformMeasure_apply, sub_zero]
  have hIco_ae : (Set.Ico (0 : ℝ) T : Set ℝ) =ᵐ[volume] Set.Ioc 0 T :=
    Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
  rw [measure_congr (Filter.EventuallyEqSet.inter .rfl hIco_ae.symm),
    Set.inter_eq_left.mpr fun _ (hθ : _ ∈ ballotSurvSet T c t u) ↦ hθ.1,
    volume_ballotSurvSet hT hc hu, ENNReal.ofReal_mul hT.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Real-valued normalized Lebesgue form of the deterministic continuous Takács ballot theorem:
`volume.real (ballotSurvSet T c t u) / T = max (1 - (∑ i, u i) / (c * T)) 0`. -/
theorem volume_real_ballotSurvSet_div {n : ℕ} {T c : ℝ} {t u : Fin n → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hu : ∀ i, 0 ≤ u i) :
    volume.real (ballotSurvSet T c t u) / T =
      max (1 - (∑ i : Fin n, u i) / (c * T)) 0 := by
  rw [measureReal_def, volume_ballotSurvSet hT hc hu,
    ENNReal.toReal_ofReal (mul_nonneg hT.le (le_max_right _ _)), mul_div_cancel_left₀ _ hT.ne']

end ContinuousBallot

/-! ### Uniform-arrival survival probability -/

section UniformArrivalSurvival

/-- Event on arrival tuples `v : Fin n → ℝ` that zero-reserve survival holds on `[0, T]` with
premium rate `c` and claim weights `u : Fin n → ℝ`: for every `r ∈ [0, T]`,
`∑ i, (Set.Iic r).indicator (fun _ ↦ u i) (v i) ≤ c * r`. -/
def uniformArrivalSurvSet {n : ℕ} (T c : ℝ) (u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ r ∈ Set.Icc 0 T,
    (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (v i)) ≤ c * r}

/-- Structural unfolding of `ProbabilityTheory.uniformArrivalSurvSet`. -/
theorem uniformArrivalSurvSet_def {n : ℕ} (T c : ℝ) (u : Fin n → ℝ) :
    uniformArrivalSurvSet T c u =
      {v | ∀ r ∈ Set.Icc 0 T,
        (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (v i)) ≤ c * r} := (rfl)

/-- Membership characterization for `ProbabilityTheory.uniformArrivalSurvSet`. -/
@[simp, grind =]
theorem mem_uniformArrivalSurvSet_iff {n : ℕ} {T c : ℝ} {u v : Fin n → ℝ} :
    v ∈ uniformArrivalSurvSet T c u ↔
      ∀ r ∈ Set.Icc 0 T,
        (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (v i)) ≤ c * r := Iff.rfl

/-- Diagonal permutation invariance of `ProbabilityTheory.uniformArrivalSurvSet`. -/
theorem uniformArrivalSurvSet_comp_perm {n : ℕ} {T c : ℝ} (σ : Equiv.Perm (Fin n))
    (v u : Fin n → ℝ) :
    (v ∘ σ) ∈ uniformArrivalSurvSet T c (u ∘ σ) ↔ v ∈ uniformArrivalSurvSet T c u := by
  simp only [mem_uniformArrivalSurvSet_iff, Function.comp_apply]
  refine forall₂_congr fun r _ ↦ ?_
  rw [Equiv.sum_comp σ fun i ↦ (Set.Iic r).indicator (fun _ ↦ u i) (v i)]

private lemma mem_uniformArrivalSurvSet_iff_finite {n : ℕ} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    {v u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    v ∈ uniformArrivalSurvSet T c u ↔
      (∑ i : Fin n, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ u i) (v i)) ≤ 0 ∧
        ∀ j : Fin n, v j ∈ Set.Icc 0 T →
          (∑ i : Fin n, (Set.Iic (v j)).indicator (fun _ ↦ u i) (v i)) ≤ c * v j := by
  classical
  refine ⟨fun hv ↦ ⟨by simpa using hv 0 ⟨le_rfl, hT⟩, fun j hj ↦ hv (v j) hj⟩,
    fun ⟨h0, hpts⟩ r hr ↦ ?_⟩
  let S_pos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < v i ∧ v i ≤ r
  by_cases hne : S_pos.Nonempty
  · obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S_pos v hne
    have hj_pos : 0 < v j := (Finset.mem_filter.mp hj_mem).2.1
    have hj_le : v j ≤ r := (Finset.mem_filter.mp hj_mem).2.2
    have hsum_le : (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (v i)) ≤
        ∑ i : Fin n, (Set.Iic (v j)).indicator (fun _ ↦ u i) (v i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hir : v i ≤ r
      · have hivj : v i ≤ v j := by
          by_cases hi0 : 0 < v i
          · exact hj_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, hir⟩)
          · linarith
        simp [Set.indicator, hir, hivj]
      · simp only [Set.indicator, Set.mem_Iic, ite_eq_right hir]
        split_ifs
        · exact hu i
        · exact le_rfl
    exact hsum_le.trans ((hpts j ⟨hj_pos.le, hj_le.trans hr.2⟩).trans
      (mul_le_mul_of_nonneg_left hj_le hc))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsum_eq : (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ u i) (v i)) =
        ∑ i : Fin n, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ u i) (v i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnot : ¬ (0 < v i ∧ v i ≤ r) := fun h ↦ by
        have : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
        rw [hne] at this; exact Finset.notMem_empty i this
      by_cases hi0 : v i ≤ 0
      · simp [Set.indicator, hi0, hi0.trans hr.1]
      · have hir : ¬ v i ≤ r := fun h ↦ hnot ⟨not_le.mp hi0, h⟩
        simp [Set.indicator, hi0, hir]
    rw [hsum_eq]; exact h0.trans (mul_nonneg hc hr.1)

/-- Joint measurability of `{(v, u) | (∀ i, 0 ≤ u i) ∧ v ∈ uniformArrivalSurvSet T c u}` on
`(Fin n → ℝ) × (Fin n → ℝ)` for `0 ≤ T` and `0 ≤ c`. -/
theorem measurableSet_uniformArrivalSurvSet_prod {n : ℕ} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
      (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ uniformArrivalSurvSet T c p.2} := by
  have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) |
      (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ uniformArrivalSurvSet T c p.2} =
      (⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.2 i}) ∩
      {p : (Fin n → ℝ) × (Fin n → ℝ) |
        (∑ i : Fin n, {q : (Fin n → ℝ) × (Fin n → ℝ) | q.1 i ≤ 0}.indicator
          (fun q ↦ q.2 i) p) ≤ 0} ∩
      ⋂ j : Fin n, ({p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 j ∈ Set.Icc 0 T}ᶜ ∪
        {p : (Fin n → ℝ) × (Fin n → ℝ) |
          (∑ i : Fin n, {q : (Fin n → ℝ) × (Fin n → ℝ) | q.1 i ≤ q.1 j}.indicator
            (fun q ↦ q.2 i) p) ≤ c * p.1 j}) := by
    ext ⟨v, u⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff]
    refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨⟨hu, h0⟩, hpts⟩ ↦ ⟨hu, ?_⟩⟩
    · obtain ⟨h0, hpts⟩ := (mem_uniformArrivalSurvSet_iff_finite hT hc hu).mp hv
      refine ⟨⟨hu, by simpa [Set.indicator] using h0⟩, fun j ↦ ?_⟩
      by_cases hj : v j ∈ Set.Icc 0 T
      · exact Or.inr (by simpa [Set.indicator] using hpts j hj)
      · exact Or.inl hj
    · refine (mem_uniformArrivalSurvSet_iff_finite hT hc hu).mpr
        ⟨by simpa [Set.indicator] using h0, fun j hj ↦ ?_⟩
      exact (hpts j).elim (fun hnot ↦ (hnot hj).elim) (fun hle ↦ by simpa [Set.indicator] using hle)
  rw [heq]
  have hm1 : ∀ i : Fin n, Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 i := fun i ↦
    (measurable_pi_apply i).comp measurable_fst
  have hm2 : ∀ i : Fin n, Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 i := fun i ↦
    (measurable_pi_apply i).comp measurable_snd
  refine ((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hm2 i)).inter
    (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      (hm2 i).indicator (measurableSet_le (hm1 i) measurable_const)) measurable_const)).inter
    (MeasurableSet.iInter fun j ↦
      (measurableSet_Icc.preimage (hm1 j)).compl.union
      (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
        (hm2 i).indicator (measurableSet_le (hm1 i) (hm1 j))) (measurable_const.mul (hm1 j))))

/-- Measurability of `ProbabilityTheory.uniformArrivalSurvSet T c u` for `0 ≤ T`, `0 ≤ c`, and
nonnegative weights `u : Fin n → ℝ`. -/
theorem measurableSet_uniformArrivalSurvSet {n : ℕ} {T c : ℝ} (hT : 0 ≤ T) (hc : 0 ≤ c)
    {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    MeasurableSet (uniformArrivalSurvSet T c u) := by
  have heq : uniformArrivalSurvSet T c u =
      (fun v : Fin n → ℝ ↦ (v, u)) ⁻¹' {p : (Fin n → ℝ) × (Fin n → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ uniformArrivalSurvSet T c p.2} := by
    ext v; simp [hu]
  rw [heq]
  exact (measurableSet_uniformArrivalSurvSet_prod hT hc).preimage
    (measurable_id.prodMk measurable_const)

/-- **Uniform-arrival survival probability (`ℝ≥0∞` form)**: under `n` i.i.d. `uniformMeasure 0 T`
arrival times (`0 < T`, `0 < c`) and fixed nonnegative claim weights `u : Fin n → ℝ`, the survival
probability equals `ENNReal.ofReal (max (1 - (∑ i, u i) / (c * T)) 0)`. -/
theorem pi_uniformMeasure_uniformArrivalSurvSet {n : ℕ} {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T) (uniformArrivalSurvSet T c u) =
      ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) := by
  let _ : IsProbabilityMeasure (uniformMeasure 0 T) := isProbabilityMeasure_uniformMeasure hT
  let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T
  let _ : IsProbabilityMeasure μU := inferInstance
  let S : Set (Fin n → ℝ) := uniformArrivalSurvSet T c u
  have hS_meas : MeasurableSet S := measurableSet_uniformArrivalSurvSet hT.le hc.le hu
  let Φ : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p i ↦ cyclicShift T p.1 (p.2 i)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun i ↦ (measurable_cyclicShift_prod T).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hΦ_mp : ∀ θ : ℝ, MeasurePreserving (fun v ↦ Φ (θ, v)) μU μU := fun θ ↦
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦
      measurePreserving_cyclicShift_uniformMeasure hT θ
  have hconst : ∀ θ : ℝ,
      μU S = ∫⁻ v, (Φ ⁻¹' S).indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (θ, v) ∂μU := fun θ ↦ by
    have h1 : (fun v ↦ (Φ ⁻¹' S).indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (θ, v)) =
        ((fun v ↦ Φ (θ, v)) ⁻¹' S).indicator (1 : (Fin n → ℝ) → ℝ≥0∞) := by
      ext v; rfl
    rw [h1, lintegral_indicator_one (hS_meas.preimage (hΦ_mp θ).measurable),
      (hΦ_mp θ).measure_preimage hS_meas.nullMeasurableSet]
  have hslice : ∀ v : Fin n → ℝ,
      (∫⁻ θ, (Φ ⁻¹' S).indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (θ, v) ∂uniformMeasure 0 T) =
        ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) := fun v ↦ by
    have h1 : (fun θ ↦ (Φ ⁻¹' S).indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (θ, v)) =
        ({θ | Φ (θ, v) ∈ S}).indicator (1 : ℝ → ℝ≥0∞) := by
      ext θ; rfl
    have hset_meas : MeasurableSet {θ | Φ (θ, v) ∈ S} :=
      hS_meas.preimage (hΦ_meas.comp (measurable_id.prodMk measurable_const))
    rw [h1, lintegral_indicator_one hset_meas, ← uniformMeasure_ballotSurvSet (t := v) hT hc hu]
    refine measure_congr ?_
    let bad : Set ℝ := Set.range fun i : Fin n ↦ cyclicShift T 0 (v i)
    have hbad_null : uniformMeasure 0 T bad = 0 := by
      rw [uniformMeasure_apply, sub_zero,
        ((Set.finite_range _).subset Set.inter_subset_left).measure_zero, mul_zero]
    have hIco_ae : ∀ᵐ θ ∂uniformMeasure 0 T, θ ∈ Set.Ico 0 T := by
      rw [ae_iff, uniformMeasure_apply, sub_zero]
      have hsub : {θ | θ ∉ Set.Ico 0 T} ∩ Set.Ioc 0 T ⊆ {T} := fun θ ⟨hnot, h0, hTle⟩ ↦
        (eq_or_lt_of_le hTle).elim id fun hlt ↦ (hnot ⟨h0.le, hlt⟩).elim
      rw [measure_mono_null hsub Real.volume_singleton, mul_zero]
    filter_upwards [hIco_ae, compl_mem_ae_iff.mpr hbad_null] with θ hθ_Ico hθ_good
    have hfr : ∀ i : Fin n, Int.fract ((v i - θ) / T) ≠ 0 := fun i h0 ↦ hθ_good ⟨i, by
      dsimp only
      have hsub : (v i - θ) / T = (⌊(v i - θ) / T⌋ : ℝ) := by
        linarith [Int.floor_add_fract ((v i - θ) / T)]
      have hvi : (v i - 0) / T = θ / T + (⌊(v i - θ) / T⌋ : ℝ) := by rw [← hsub]; ring
      rw [cyclicShift_apply, hvi, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨div_nonneg hθ_Ico.1 hT.le, (div_lt_one hT).mpr hθ_Ico.2⟩,
        mul_div_cancel₀ _ hT.ne']⟩
    simp only [mem_ballotSurvSet_iff, hθ_Ico, true_and, S,
      mem_uniformArrivalSurvSet_iff, Φ]
    refine forall₂_congr fun r hr ↦ ?_
    have hinc := periodicReserve_add_sub_eq (c := c) (t := v) (u := u) hT hr hfr
    constructor <;> intro h <;> linarith
  calc μU S
      = ∫⁻ θ, μU S ∂uniformMeasure 0 T := by simp
    _ = ∫⁻ θ, ∫⁻ v, (Φ ⁻¹' S).indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (θ, v) ∂μU
          ∂uniformMeasure 0 T := lintegral_congr hconst
    _ = ∫⁻ v, ∫⁻ θ, (Φ ⁻¹' S).indicator (1 : ℝ × (Fin n → ℝ) → ℝ≥0∞) (θ, v) ∂uniformMeasure 0 T
          ∂μU :=
        lintegral_lintegral_swap
          (measurable_const.indicator (hS_meas.preimage hΦ_meas)).aemeasurable
    _ = ∫⁻ _v, ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) ∂μU :=
        lintegral_congr hslice
    _ = ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) := by simp

/-- **Uniform-arrival survival probability (`ℝ` form)**: for `0 < T`, `0 < c`, and nonnegative
weights `u : Fin n → ℝ`,
`(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T).real (uniformArrivalSurvSet T c u) =
  max (1 - (∑ i, u i) / (c * T)) 0`. -/
theorem pi_uniformMeasure_real_uniformArrivalSurvSet {n : ℕ} {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T).real (uniformArrivalSurvSet T c u) =
      max (1 - (∑ i : Fin n, u i) / (c * T)) 0 := by
  rw [measureReal_def, pi_uniformMeasure_uniformArrivalSurvSet hT hc hu,
    ENNReal.toReal_ofReal (le_max_right _ _)]

/-- **Random-claim uniform-arrival survival probability**: for `n` i.i.d. `uniformMeasure 0 T`
arrival times `V` and an independent measurable tuple `U` of almost surely nonnegative claim sizes
on a probability space `(Ω, P)` with `0 < T` and `0 < c`,
`P.real {ω | ∀ r ∈ Set.Icc 0 T, (∑ i, (Set.Iic r).indicator (fun _ ↦ U i ω) (V i ω)) ≤ c * r} =
  ∫ ω, max (1 - (∑ i, U i ω) / (c * T)) 0 ∂P`. -/
theorem measureReal_uniformArrivalSurv_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {T c : ℝ} {V U : Fin n → Ω → ℝ}
    (hT : 0 < T) (hc : 0 < c)
    (hV_meas : ∀ i, Measurable (V i)) (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (uniformMeasure 0 T) P)
    (hU_meas : ∀ i, Measurable (U i)) (hU_nn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ U i ω)
    (h_indep : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ U i ω) P) :
    P.real {ω | ∀ r ∈ Set.Icc 0 T,
      (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ U i ω) (V i ω)) ≤ c * r} =
      ∫ ω, max (1 - (∑ i : Fin n, U i ω) / (c * T)) 0 ∂P := by
  let _ : IsProbabilityMeasure (uniformMeasure 0 T) := isProbabilityMeasure_uniformMeasure hT
  let μV : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 T
  let Vvec : Ω → Fin n → ℝ := fun ω i ↦ V i ω
  let Uvec : Ω → Fin n → ℝ := fun ω i ↦ U i ω
  have hVvec_meas : Measurable Vvec := measurable_pi_iff.mpr hV_meas
  have hUvec_meas : Measurable Uvec := measurable_pi_iff.mpr hU_meas
  let μU : Measure (Fin n → ℝ) := P.map Uvec
  let _ : IsProbabilityMeasure μU :=
    ⟨by rw [Measure.map_apply hUvec_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprod : P.map (fun ω ↦ (Vvec ω, Uvec ω)) = μV.prod μU := by
    rw [h_indep.map_prod_eq_prod_map_map hVvec_meas.aemeasurable hUvec_meas.aemeasurable,
      (hV_indep.hasLaw_pi hV_law).map_eq]
  let E : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ uniformArrivalSurvSet T c p.2}
  have hE_meas : MeasurableSet E := measurableSet_uniformArrivalSurvSet_prod hT.le hc.le
  have hae_event : {ω | ∀ r ∈ Set.Icc 0 T,
      (∑ i : Fin n, (Set.Iic r).indicator (fun _ ↦ U i ω) (V i ω)) ≤ c * r} =ᵐ[P]
      (fun ω ↦ (Vvec ω, Uvec ω)) ⁻¹' E := by
    filter_upwards [hU_nn] with ω hω
    simp [E, Vvec, Uvec, mem_uniformArrivalSurvSet_iff, hω]
  have hnn_meas : MeasurableSet {u : Fin n → ℝ | ∀ i, 0 ≤ u i} := by
    rw [show {u : Fin n → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : Fin n, {u : Fin n → ℝ | 0 ≤ u i} by
      ext u; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hμU_nn : ∀ᵐ u ∂μU, ∀ i, 0 ≤ u i :=
    (ae_map_iff hUvec_meas.aemeasurable hnn_meas).mpr hU_nn
  have hlint : ∫⁻ u, μV ((fun v ↦ (v, u)) ⁻¹' E) ∂μU =
      ∫⁻ u, ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0) ∂μU := by
    refine lintegral_congr_ae ?_
    filter_upwards [hμU_nn] with u hu
    rw [show (fun v ↦ (v, u)) ⁻¹' E = uniformArrivalSurvSet T c u by ext v; simp [E, hu],
      pi_uniformMeasure_uniformArrivalSurvSet hT hc hu]
  have hmeas_int : Measurable fun u : Fin n → ℝ ↦ max (1 - (∑ i : Fin n, u i) / (c * T)) 0 :=
    (measurable_const.sub ((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_pi_apply i).div_const _)).max measurable_const
  rw [measureReal_congr hae_event, measureReal_def,
    ← Measure.map_apply (hVvec_meas.prodMk hUvec_meas) hE_meas, hprod,
    Measure.prod_apply_symm hE_meas, hlint,
    lintegral_map (f := fun u ↦ ENNReal.ofReal (max (1 - (∑ i : Fin n, u i) / (c * T)) 0))
      (ENNReal.measurable_ofReal.comp hmeas_int) hUvec_meas]
  exact (integral_eq_lintegral_of_nonneg_ae
    (f := fun ω ↦ max (1 - (∑ i : Fin n, U i ω) / (c * T)) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _)
    (hmeas_int.comp hUvec_meas).aestronglyMeasurable).symm

end UniformArrivalSurvival

end ProbabilityTheory

end
