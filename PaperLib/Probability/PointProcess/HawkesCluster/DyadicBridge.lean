module

public import PaperLib.Probability.PointProcess.CountingIntensity.Uniqueness

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral

/-!
# Dyadic Martingale-Transform Bridge for Counting-Process Intensities

Establishes counting-jump truncation helpers, the dyadic time grid `dyadicGrid`, the conditional
expectation orthogonality lemma `integral_mul_eq_zero_of_condExp_eq_zero`, the projected Hawkes
intensity `projHawkesIntensity` with its adapted integral measurability, and the pathwise
dominated bound and convergence theorem (`pathwise_dyadic_bridge_bd`,
`pathwise_dyadic_bridge_tendsto`) for the dyadic martingale-transform backward Volterra bridge.

## Main declarations

- `ProbabilityTheory.countingJumpTime_props_of_lt`,
  `ProbabilityTheory.countingJumpTime_toReal_le_iff`,
  `ProbabilityTheory.integral_Ioo_eq_sum_range_bridge`
- `ProbabilityTheory.dyadicGrid`, `ProbabilityTheory.dyadicGrid_def`,
  `ProbabilityTheory.dyadicGrid_zero`, `ProbabilityTheory.dyadicGrid_two_pow`,
  `ProbabilityTheory.dyadicGrid_mem_Icc`, `ProbabilityTheory.dyadicGrid_mono`
- `ProbabilityTheory.integral_mul_eq_zero_of_condExp_eq_zero`
- `ProbabilityTheory.projHawkesIntensity`, `ProbabilityTheory.projHawkesIntensity_def`,
  `ProbabilityTheory.projHawkesIntensity_apply`, `ProbabilityTheory.projHawkesIntensity_zero`,
  `ProbabilityTheory.projHawkesIntensity_nonneg`,
  `ProbabilityTheory.projHawkesIntensity_measurable_setIntegral`
- `ProbabilityTheory.pathwise_dyadic_bridge_bd`,
  `ProbabilityTheory.pathwise_dyadic_bridge_tendsto`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Counting-Jump Truncation Helpers -/

/-- For `k < ⌊ν.real (Ioc 0 T)⌋₊`, the `k`-th counting jump time of an orderly integer-valued
measure `ν` is finite and lies in `(0, T]`. -/
theorem countingJumpTime_props_of_lt {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    {T : ℝ} (hT : 0 ≤ T) {k : ℕ} (hk : k < ⌊ν.real (Ioc 0 T)⌋₊) :
    countingJumpTime ν k ≠ ∞ ∧
      0 < (countingJumpTime ν k).toReal ∧ (countingJumpTime ν k).toReal ≤ T := by
  obtain ⟨m, _, hm⟩ := orderly_count_nat hint hfin hT
  have hle : countingJumpTime ν k ≤ ENNReal.ofReal T := by
    rw [countingJumpTime_le_ofReal_iff_measureReal hfin k hT, hm]
    exact_mod_cast hk.trans_eq (by simp [hm])
  have hne : countingJumpTime ν k ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact ⟨hne, ENNReal.toReal_pos (countingJumpTime_pos hfin k).ne' hne,
    ((ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hle).trans_eq
      (ENNReal.toReal_ofReal hT)⟩

/-- When `countingJumpTime ν j ≠ ∞`, `(countingJumpTime ν j).toReal ≤ t` holds iff
`j < ⌊ν.real (Ioc 0 t)⌋₊`. -/
theorem countingJumpTime_toReal_le_iff {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hfj : countingJumpTime ν j ≠ ∞) :
    (countingJumpTime ν j).toReal ≤ t ↔ j < ⌊ν.real (Ioc 0 t)⌋₊ := by
  obtain ⟨Nt, _, hNt⟩ := orderly_count_nat hint hfin ht
  rw [show ⌊ν.real (Ioc 0 t)⌋₊ = Nt by simp [hNt]]; refine ⟨fun hjt ↦ ?_, fun hjt ↦ ?_⟩
  · have hle := (ENNReal.ofReal_toReal hfj) ▸ ENNReal.ofReal_le_ofReal hjt
    rw [countingJumpTime_le_ofReal_iff_measureReal hfin j ht, hNt] at hle; exact_mod_cast hle
  · have hle : countingJumpTime ν j ≤ ENNReal.ofReal t := by
      rw [countingJumpTime_le_ofReal_iff_measureReal hfin j ht, hNt]; exact_mod_cast hjt
    exact ((ENNReal.toReal_le_toReal hfj ENNReal.ofReal_ne_top).mpr hle).trans_eq
      (ENNReal.toReal_ofReal ht)

/-- On `u ∈ (0, T]`, the integral `∫ s in Ioo 0 u, φ (u - s) ∂ν` equals the finite sum over
`k < ⌊ν.real (Ioc 0 T)⌋₊` of `φ (u - (countingJumpTime ν k).toReal)` for jumps before `u`. -/
theorem integral_Ioo_eq_sum_range_bridge {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, ν (Ioc 0 T) < ∞)
    (φ : ℝ → ℝ) {u T : ℝ} (hu : u ∈ Ioc 0 T) :
    ∫ s in Ioo 0 u, φ (u - s) ∂ν = ∑ k ∈ Finset.range ⌊ν.real (Ioc 0 T)⌋₊,
      if (countingJumpTime ν k).toReal < u then φ (u - (countingJumpTime ν k).toReal) else 0 := by
  let m₀ : ℕ := ⌊ν.real (Ioc 0 T)⌋₊; have hT0 : 0 ≤ T := hu.1.le.trans hu.2
  have hm_eq : ν.real (Ioc 0 T) = (m₀ : ℝ) := by
    obtain ⟨k, _, hk⟩ := orderly_count_nat hint hfin hT0; simp [m₀, hk]
  have hmeas_eq : ν.restrict (Ioo 0 u) = ∑ k ∈ Finset.range m₀, if (countingJumpTime ν k).toReal < u
      then Measure.dirac (countingJumpTime ν k).toReal else 0 := by
    rw [show ν.restrict (Ioo 0 u) = (ν.restrict (Ioi 0)).restrict (Ioo 0 u) by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self],
      restrict_Ioi_eq_sum_dirac_countingJumpTime hint hfin]
    ext S hS; rw [Measure.restrict_apply hS, Measure.sum_apply _ (hS.inter measurableSet_Ioo),
      FunLike.coe_sum, Finset.sum_apply, tsum_eq_sum (s := Finset.range m₀) fun k hk ↦ ?_]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hfk, hpos_k, _⟩ := countingJumpTime_props_of_lt hint hfin hT0 (Finset.mem_range.mp hk)
      by_cases hlt : (countingJumpTime ν k).toReal < u
      · simp only [hfk, ne_eq, not_false_eq_true, ite_true, hlt,
          Measure.dirac_apply' _ (hS.inter measurableSet_Ioo), Measure.dirac_apply' _ hS]
        by_cases hxS : (countingJumpTime ν k).toReal ∈ S <;> simp [hxS, hpos_k, hlt]
      · simp [hfk, hlt, Measure.dirac_apply' _ (hS.inter measurableSet_Ioo),
          show (countingJumpTime ν k).toReal ∉ S ∩ Ioo 0 u from fun hm ↦ hlt hm.2.2]
    · split_ifs with hfk
      · have hgt := ((orderly_count_le_iff_lt hint hfin m₀ hT0).mp (by linarith [hm_eq])).trans_le
          (monotone_countingJumpTime ν (not_lt.mp (Finset.mem_range.not.mp hk)))
        have hT_lt : T < (countingJumpTime ν k).toReal :=
          (ENNReal.toReal_ofReal hT0) ▸ (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfk).mpr hgt
        simp [Measure.dirac_apply' _ (hS.inter measurableSet_Ioo),
          show (countingJumpTime ν k).toReal ∉ S ∩ Ioo 0 u from
            fun hm ↦ (hm.2.2.trans_le hu.2).not_gt hT_lt]
      · simp
  rw [hmeas_eq, integral_finsetSum_measure fun k _ ↦ by split_ifs <;> simp [integrable_dirac]]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [integral_dirac]

/-! ### 2. Dyadic Grid, Conditional Expectation Orthogonality, and Projected Intensity -/

/-- `k`-th dyadic grid point `k * 2⁻¹ ^ n * T` on `[0, T]` at level `n`. -/
def dyadicGrid (T : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * (2 : ℝ)⁻¹ ^ n * T

/-- Definitional unfolding of `dyadicGrid`. -/
theorem dyadicGrid_def (T : ℝ) (n k : ℕ) :
    dyadicGrid T n k = (k : ℝ) * (2 : ℝ)⁻¹ ^ n * T := (rfl)

@[simp, grind =] theorem dyadicGrid_zero (T : ℝ) (n : ℕ) : dyadicGrid T n 0 = 0 := by
  simp [dyadicGrid]

@[simp, grind =] theorem dyadicGrid_two_pow (T : ℝ) (n : ℕ) : dyadicGrid T n (2 ^ n) = T := by
  dsimp [dyadicGrid]
  rw [inv_pow, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)),
    one_mul]

/-- For `0 ≤ T` and `k ≤ 2 ^ n`, `dyadicGrid T n k ∈ [0, T]`. -/
theorem dyadicGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicGrid T n k ∈ Icc 0 T := by
  have hk_le : (k : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n), one_mul]; exact_mod_cast hk
  exact ⟨mul_nonneg (by positivity) hT, mul_le_of_le_one_left hT hk_le⟩

/-- Monotonicity of `dyadicGrid T n k` in `k` for `0 ≤ T`. -/
theorem dyadicGrid_mono {T : ℝ} (hT : 0 ≤ T) (n k : ℕ) :
    dyadicGrid T n k ≤ dyadicGrid T n (k + 1) := by
  dsimp [dyadicGrid]; have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
  gcongr

private lemma dyadicGrid_sum_range_sub (g : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), (g (dyadicGrid T n (k + 1)) - g (dyadicGrid T n k)) =
      g T - g 0 := by
  rw [Finset.sum_range_sub (fun k ↦ g (dyadicGrid T n k)), dyadicGrid_zero, dyadicGrid_two_pow]

private lemma setIntegral_Ioc_sub_eq {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c)) :
    (∫ s in Ioc a c, f s) - (∫ s in Ioc a b, f s) = ∫ s in Ioc b c, f s := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hbc))
    (hf.mono_set (Ioc_subset_Ioc_left hab)), add_sub_cancel_left]

private lemma dyadicGrid_sum_setIntegral_Ioc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntegrableOn f (Ioc 0 T)) (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), f s =
      ∫ s in Ioc 0 T, f s := by
  have hsp (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
      ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), f s =
        (∫ s in Ioc 0 (dyadicGrid T n (k + 1)), f s) - ∫ s in Ioc 0 (dyadicGrid T n k), f s := by
    have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    exact (setIntegral_Ioc_sub_eq (dyadicGrid_mem_Icc hT n ((Nat.le_succ k).trans hk1)).1
      (dyadicGrid_mono hT n k)
      (hf.mono_set (Ioc_subset_Ioc_right (dyadicGrid_mem_Icc hT n hk1).2))).symm
  rw [Finset.sum_congr rfl hsp, dyadicGrid_sum_range_sub (fun t ↦ ∫ s in Ioc 0 t, f s) T n]; simp

private lemma integrableOn_indicator_Ici_sub_mul {φ g : ℝ → ℝ} (hφ : Measurable φ)
    (hφi : IntegrableOn φ (Ici 0)) (hg : Measurable g) {C : ℝ} (hg_bd : ∀ s, |g s| ≤ C)
    (τ : ℝ) (S : Set ℝ) : IntegrableOn (fun s ↦ (Ici (0 : ℝ)).indicator φ (s - τ) * g s) S :=
  ((((integrable_indicator_iff measurableSet_Ici).mpr hφi).comp_sub_right
    τ).integrableOn.norm.const_mul C).mono'
    (((hφ.indicator measurableSet_Ici).comp (measurable_id.sub measurable_const)).mul
      hg).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hg_bd s) (abs_nonneg _))

private lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have aux {u v : ℝ} (huv : u ≤ v) (hv : v ≤ M) :
      Real.exp v - Real.exp u ≤ Real.exp M * (v - u) := by
    rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)])
      (Real.exp_pos v).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (sub_nonneg.mpr huv))
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]; exact aux hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact aux hba ha

/-- If `W` is `m`-strongly measurable and bounded and `P[D | m] =ᵐ[P] 0`, then
`∫ ω, W ω * D ω ∂P = 0`. -/
theorem integral_mul_eq_zero_of_condExp_eq_zero {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {W D : Ω → ℝ}
    (hW : StronglyMeasurable[m] W) {C : ℝ} (hWb : ∀ ω, |W ω| ≤ C) (hD_int : Integrable D P)
    (hD_cond : P[D | m] =ᵐ[P] 0) : ∫ ω, W ω * D ω ∂P = 0 := by
  have hW_int : Integrable (fun ω ↦ W ω * D ω) P := hD_int.bdd_mul (c := C)
    (hW.mono hm).aestronglyMeasurable (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hWb ω)
  have h1 : P[W * D | m] =ᵐ[P] 0 := (condExp_mul_of_stronglyMeasurable_left hW hW_int hD_int).trans
    (hD_cond.mono fun ω hω ↦ by simp [hω])
  have hint : ∫ ω, P[W * D | m] ω ∂P = 0 := by rw [integral_congr_ae h1, Pi.zero_def, integral_zero]
  rwa [integral_condExp hm] at hint

/-- Projected linear Hawkes intensity at horizon `s ≥ t` given the counting measure `ν` observed up
to time `t`. -/
def projHawkesIntensity (ν : Measure ℝ) (μ φ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  μ s + ∑ k ∈ Finset.range ⌊ν.real (Ioc 0 t)⌋₊,
    φ (s - (min (countingJumpTime ν k) (ENNReal.ofReal t)).toReal)

/-- Definitional unfolding of `projHawkesIntensity`. -/
theorem projHawkesIntensity_def (ν : Measure ℝ) (μ φ : ℝ → ℝ) (t s : ℝ) :
    projHawkesIntensity ν μ φ t s = μ s + ∑ k ∈ Finset.range ⌊ν.real (Ioc 0 t)⌋₊,
      φ (s - (min (countingJumpTime ν k) (ENNReal.ofReal t)).toReal) := (rfl)

@[simp, grind =] theorem projHawkesIntensity_apply (ν : Measure ℝ) (μ φ : ℝ → ℝ) (t s : ℝ) :
    projHawkesIntensity ν μ φ t s = μ s + ∑ k ∈ Finset.range ⌊ν.real (Ioc 0 t)⌋₊,
      φ (s - (min (countingJumpTime ν k) (ENNReal.ofReal t)).toReal) := (rfl)

/-- At `t = 0`, `projHawkesIntensity ν μ φ 0 s = μ s`. -/
theorem projHawkesIntensity_zero (ν : Measure ℝ) (μ φ : ℝ → ℝ) (s : ℝ) :
    projHawkesIntensity ν μ φ 0 s = μ s := by
  simp [projHawkesIntensity_apply]

/-- Nonnegativity of `projHawkesIntensity ν μ φ t s` for `0 ≤ t ≤ s` when `μ, φ ≥ 0` on
`[0, ∞)`. -/
theorem projHawkesIntensity_nonneg (ν : Measure ℝ) {μ φ : ℝ → ℝ} (hμ₀ : ∀ u ≥ 0, 0 ≤ μ u)
    (hφ₀ : ∀ u ≥ 0, 0 ≤ φ u) {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) :
    0 ≤ projHawkesIntensity ν μ φ t s := by
  rw [projHawkesIntensity_apply]
  refine add_nonneg (hμ₀ s (ht0.trans hts)) (Finset.sum_nonneg fun k _ ↦ hφ₀ _ ?_)
  have hle : (min (countingJumpTime ν k) (ENNReal.ofReal t)).toReal ≤ t :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _))).trans_eq
      (ENNReal.toReal_ofReal ht0)
  linarith

/-- Adaptedness of `ω ↦ ∫ s in Ioc t T, projHawkesIntensity (M ω) μ φ t s * f s` with respect
to `ℱ t` for `t ≥ 0`. -/
theorem projHawkesIntensity_measurable_setIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    {μ φ f : ℝ → ℝ} (hμ : Measurable μ) (hφ : Measurable φ) (hf : Measurable f)
    {t T : ℝ} (ht : 0 ≤ t) :
    Measurable[ℱ t] (fun ω ↦ ∫ s in Ioc t T, projHawkesIntensity (M ω) μ φ t s * f s) := by
  let : MeasurableSpace Ω := ℱ t
  have hN_m : Measurable fun ω : Ω ↦ ⌊(M ω).real (Ioc 0 t)⌋₊ :=
    Measurable.nat_floor (hM_adap t ht).ennreal_toReal
  have hτ_m (k : ℕ) : Measurable fun ω : Ω ↦
      (min (countingJumpTime (M ω) k) (ENNReal.ofReal t)).toReal :=
    (measurable_min_countingJumpTime_of_adapted hM_adap k ht).ennreal_toReal
  let G : ℕ → ℝ × Ω → ℝ := fun N p ↦ (μ p.1 + ∑ k ∈ Finset.range N,
    φ (p.1 - (min (countingJumpTime (M p.2) k) (ENNReal.ofReal t)).toReal)) * f p.1
  have hG_m (N : ℕ) : Measurable (G N) := ((hμ.comp measurable_fst).add (Finset.measurable_sum _
    fun k _ ↦ hφ.comp (measurable_fst.sub ((hτ_m k).comp measurable_snd)))).mul
    (hf.comp measurable_fst)
  have hjoint : Measurable (fun p : ℝ × Ω ↦ projHawkesIntensity (M p.2) μ φ t p.1 * f p.1) :=
    (measurable_from_prod_countable_right (f := Function.uncurry G) hG_m).comp
      ((hN_m.comp measurable_snd).prodMk measurable_id)
  rw [show (fun ω ↦ ∫ s in Ioc t T, projHawkesIntensity (M ω) μ φ t s * f s) =
      fun ω ↦ ∫ s, (Ioc t T).indicator (fun s' ↦ projHawkesIntensity (M ω) μ φ t s' * f s') s
      from funext fun ω ↦ (integral_indicator measurableSet_Ioc).symm]
  have hind_m : Measurable (Function.uncurry fun ω s ↦
      (Ioc t T).indicator (fun s' ↦ projHawkesIntensity (M ω) μ φ t s' * f s') s) := by
    rw [show (Function.uncurry fun ω s ↦
        (Ioc t T).indicator (fun s' ↦ projHawkesIntensity (M ω) μ φ t s' * f s') s) =
        (univ ×ˢ Ioc t T).indicator
          (fun p : Ω × ℝ ↦ projHawkesIntensity (M p.1) μ φ t p.2 * f p.2)
      from by ext ⟨ω, s⟩; by_cases hs : s ∈ Ioc t T <;> simp [hs]]
    exact (hjoint.comp measurable_swap).indicator (MeasurableSet.univ.prod measurableSet_Ioc)
  exact hind_m.stronglyMeasurable.integral_prod_right.measurable

/-! ### 3. Pathwise Dyadic Martingale-Transform Convergence -/

private noncomputable def lamProjFin (ν : Measure ℝ) (μ φ : ℝ → ℝ) (T t s : ℝ) : ℝ :=
  μ s + ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
    if (countingJumpTime ν j).toReal ≤ t then φ (s - (countingJumpTime ν j).toReal) else 0

private lemma measureReal_Ioc_eq_floor {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    {t : ℝ} (ht : 0 ≤ t) : ν.real (Ioc 0 t) = (⌊ν.real (Ioc 0 t)⌋₊ : ℝ) := by
  obtain ⟨k, _, hk⟩ := orderly_count_nat hint hfin ht; simp [hk]

private lemma projHawkesIntensity_eq_sum_fin {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    (μ φ : ℝ → ℝ) {t s T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    projHawkesIntensity ν μ φ t s = lamProjFin ν μ φ T t s := by
  let N := ⌊ν.real (Ioc 0 T)⌋₊; let Nt := ⌊ν.real (Ioc 0 t)⌋₊; have hT0 : 0 ≤ T := ht0.trans htT
  have hNt_eq : ν.real (Ioc 0 t) = (Nt : ℝ) := measureReal_Ioc_eq_floor hint hfin ht0
  have hN_eq : ν.real (Ioc 0 T) = (N : ℝ) := measureReal_Ioc_eq_floor hint hfin hT0
  have hNt_le_N : Nt ≤ N := by
    have := measureReal_mono (Ioc_subset_Ioc_right htT) (hfin T hT0).ne
    rw [hNt_eq, hN_eq] at this; exact_mod_cast this
  rw [projHawkesIntensity_apply]; dsimp only [lamProjFin]; congr 1
  rw [Fin.sum_univ_eq_sum_range (n := N) (fun j ↦ if (countingJumpTime ν j).toReal ≤ t then
      φ (s - (countingJumpTime ν j).toReal) else 0),
    ← Finset.union_sdiff_of_subset (Finset.range_mono hNt_le_N),
    Finset.sum_union disjoint_sdiff_self_right,
    Finset.sum_eq_zero (s := Finset.range N \ Finset.range Nt) fun j hj ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr fun hle ↦ absurd ((countingJumpTime_toReal_le_iff hint hfin ht0
        (countingJumpTime_props_of_lt hint hfin hT0 hj.1).1).mp hle) hj.2, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkNt : k < Nt := Finset.mem_range.mp hk
  have hle_t : countingJumpTime ν k ≤ ENNReal.ofReal t := by
    rw [countingJumpTime_le_ofReal_iff_measureReal hfin k ht0, hNt_eq]; exact_mod_cast hkNt
  rw [min_eq_left hle_t]
  exact (ite_eq_left_iff.mpr fun hnot ↦ absurd ((countingJumpTime_toReal_le_iff hint hfin ht0
    (countingJumpTime_props_of_lt hint hfin ht0 hkNt).1).mpr hkNt) hnot).symm

private lemma integrableOn_projHawkesIntensity_mul {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    {μ φ g : ℝ → ℝ} (hμ : Measurable μ) (hφ : Measurable φ) {T C : ℝ}
    (hμi : IntegrableOn μ (Ioc 0 T)) (hφi : IntegrableOn φ (Ici 0)) (hg : Measurable g)
    (hg_bd : ∀ s, |g s| ≤ C) {t : ℝ} (ht0 : 0 ≤ t) :
    IntegrableOn (fun s ↦ projHawkesIntensity ν μ φ t s * g s) (Ioc t T) := by
  let Nt := ⌊ν.real (Ioc 0 t)⌋₊
  have hNt_eq : ν.real (Ioc 0 t) = (Nt : ℝ) := measureReal_Ioc_eq_floor hint hfin ht0
  have hbase : IntegrableOn (fun s ↦ μ s * g s) (Ioc t T) :=
    ((hμi.mono_set (Ioc_subset_Ioc_left ht0)).norm.const_mul C).mono'
      (hμ.mul hg).aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hg_bd s) (abs_nonneg _))
  have hsum_int : IntegrableOn (fun s ↦ (∑ k ∈ Finset.range Nt,
      φ (s - (min (countingJumpTime ν k) (ENNReal.ofReal t)).toReal)) * g s) (Ioc t T) := by
    simp_rw [Finset.sum_mul]; refine integrable_finsetSum (Finset.range Nt) fun k hk ↦ ?_
    have hle_t : countingJumpTime ν k ≤ ENNReal.ofReal t := by
      rw [countingJumpTime_le_ofReal_iff_measureReal hfin k ht0, hNt_eq]
      exact_mod_cast Finset.mem_range.mp hk
    have hτ_le : (countingJumpTime ν k).toReal ≤ t :=
      ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_t)
        ENNReal.ofReal_ne_top).mpr hle_t).trans_eq (ENNReal.toReal_ofReal ht0)
    exact (integrableOn_indicator_Ici_sub_mul hφ hφi hg hg_bd
      (countingJumpTime ν k).toReal (Ioc t T)).congr_fun (fun s hs ↦ by
        dsimp only; rw [min_eq_left hle_t, Set.indicator_of_mem (mem_Ici.mpr (by linarith [hs.1]))])
      measurableSet_Ioc
  exact (hbase.add hsum_int).congr_fun
    (fun s _ ↦ by rw [Pi.add_apply, projHawkesIntensity_apply, add_mul]) measurableSet_Ioc

private noncomputable def dyadicJumpsIn (ν : Measure ℝ) (T : ℝ) (n k : ℕ) :
    Finset (Fin ⌊ν.real (Ioc 0 T)⌋₊) :=
  Finset.univ.filter fun j ↦ dyadicGrid T n k < (countingJumpTime ν j).toReal ∧
    (countingJumpTime ν j).toReal ≤ dyadicGrid T n (k + 1)

private lemma dyadicGrid_jumpsIn_sum_card {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    {T : ℝ} (hT : 0 < T) (n : ℕ) : (∀ k ∈ Finset.range (2 ^ n),
      ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k)) =
        ((dyadicJumpsIn ν T n k).card : ℝ)) ∧
    ((∀ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
        0 < (countingJumpTime ν j).toReal ∧ (countingJumpTime ν j).toReal ≤ T) →
      ∑ k ∈ Finset.range (2 ^ n), ((dyadicJumpsIn ν T n k).card : ℝ) =
        (⌊ν.real (Ioc 0 T)⌋₊ : ℝ)) := by
  let N := ⌊ν.real (Ioc 0 T)⌋₊
  have hN_eq : ν.real (Ioc 0 T) = (N : ℝ) := measureReal_Ioc_eq_floor hint hfin hT.le
  have hne (j : Fin N) : countingJumpTime ν j ≠ ∞ :=
    (countingJumpTime_props_of_lt hint hfin hT.le j.isLt).1
  refine ⟨fun k hk ↦ ?_, fun hτ_bd ↦ ?_⟩
  · have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hcount (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) : ν.real (Ioc 0 t) =
        ∑ j : Fin N, if (countingJumpTime ν j).toReal ≤ t then (1 : ℝ) else 0 := by
      let Nt := ⌊ν.real (Ioc 0 t)⌋₊
      have hNt_eq : ν.real (Ioc 0 t) = (Nt : ℝ) := measureReal_Ioc_eq_floor hint hfin ht0
      have hNt_le : Nt ≤ N := by
        have := measureReal_mono (Ioc_subset_Ioc_right htT) (hfin T hT.le).ne
        rw [hNt_eq, hN_eq] at this; exact_mod_cast this
      have hiff (j : Fin N) : (countingJumpTime ν j).toReal ≤ t ↔ (j : ℕ) < Nt :=
        countingJumpTime_toReal_le_iff hint hfin ht0 (hne j)
      rw [hNt_eq, show (Nt : ℝ) = ∑ _ ∈ Finset.range Nt, (1 : ℝ) by simp,
        show ∑ _ ∈ Finset.range Nt, (1 : ℝ) = ∑ j ∈ Finset.range N, if j < Nt then 1 else 0 by
          rw [← Finset.sum_filter, show (Finset.range N).filter (· < Nt) = Finset.range Nt by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hNt_le, h⟩⟩], ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : (countingJumpTime ν j).toReal ≤ t
        · simp [h, (hiff j).mp h]
        · simp [h, show ¬ (j : ℕ) < Nt from fun hlt ↦ h ((hiff j).mpr hlt)]
    have hm0 := dyadicGrid_mem_Icc hT.le n ((Nat.le_succ k).trans hk1)
    have hm1 := dyadicGrid_mem_Icc hT.le n hk1
    rw [hcount _ hm1.1 hm1.2, hcount _ hm0.1 hm0.2, ← Finset.sum_sub_distrib, dyadicJumpsIn,
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; have hab := dyadicGrid_mono hT.le n k
    by_cases ha : (countingJumpTime ν j).toReal ≤ dyadicGrid T n k
    · simp [ha, ha.trans hab, not_lt.mpr ha]
    · by_cases hb : (countingJumpTime ν j).toReal ≤ dyadicGrid T n (k + 1) <;>
        simp [ha, hb, not_le.mp ha]
  · rw [← Nat.cast_sum, show (N : ℝ) = (Fintype.card (Fin N) : ℝ) by simp]; congr 1
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ n) : Set ℕ) (dyadicJumpsIn ν T n) := by
      intro k₁ _ k₂ _ hne_k; rw [Function.onFun, Finset.disjoint_left]; intro j hj₁ hj₂
      rw [dyadicJumpsIn, Finset.mem_filter] at hj₁ hj₂
      have hord_lt {a b : ℕ} (hab : a < b) : dyadicGrid T n (a + 1) ≤ dyadicGrid T n b := by
        dsimp [dyadicGrid]; have : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        gcongr
      rcases lt_or_gt_of_ne hne_k with h12 | h21
      · linarith [hj₁.2.2, hj₂.2.1, hord_lt h12]
      · linarith [hj₂.2.2, hj₁.2.1, hord_lt h21]
    rw [← Finset.card_biUnion hdisj]; congr 1; ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set τj := (countingJumpTime ν (j : ℕ)).toReal
    let k : ℕ := Nat.ceil ((τj / T) * (2 : ℝ) ^ n) - 1
    have hceil_pos : 0 < Nat.ceil ((τj / T) * (2 : ℝ) ^ n) :=
      Nat.ceil_pos.mpr (by have := (hτ_bd j).1; positivity)
    have hceil_le : Nat.ceil ((τj / T) * (2 : ℝ) ^ n) ≤ 2 ^ n := Nat.ceil_le.mpr (by
      exact_mod_cast (mul_le_mul_of_nonneg_right ((div_le_one hT).mpr (hτ_bd j).2)
        hpow_pos.le).trans_eq (one_mul _))
    have hk1_eq : k + 1 = Nat.ceil ((τj / T) * (2 : ℝ) ^ n) := by omega
    refine ⟨k, by omega, ?_⟩; rw [dyadicJumpsIn, Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
    change dyadicGrid T n k < τj ∧ τj ≤ dyadicGrid T n (k + 1); refine ⟨?_, ?_⟩
    · have hk_lt : (k : ℝ) < (τj / T) * (2 : ℝ) ^ n := by
        by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
      dsimp only [dyadicGrid]; exact (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hk_lt (by positivity)) hT).trans_eq
        (by rw [inv_pow]; field_simp [hT.ne', hpow_pos.ne'])
    · have hle_ceil : (τj / T) * (2 : ℝ) ^ n ≤ (k + 1 : ℕ) := hk1_eq ▸ Nat.le_ceil _
      dsimp only [dyadicGrid]; exact (by rw [inv_pow]; field_simp [hT.ne', hpow_pos.ne'] :
        τj = ((τj / T) * (2 : ℝ) ^ n) * (2 : ℝ)⁻¹ ^ n * T).trans_le (by gcongr)

private noncomputable def hawkesDom (ν : Measure ℝ) (μ φ w : ℝ → ℝ) (T s : ℝ) : ℝ :=
  (μ s + ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
    (Ici (0 : ℝ)).indicator φ (s - (countingJumpTime ν j).toReal)) * w s

private def HasLamProjDiff (ν : Measure ℝ) (μ φ lam w Y : ℝ → ℝ) (T θ : ℝ) : Prop :=
  ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
    Y b - Y a = θ * (∫ s in Ioc a b, lam s) - (∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s) +
      ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊, if a < (countingJumpTime ν j).toReal ∧
        (countingJumpTime ν j).toReal ≤ b then
        ∫ s in Ioc b T, φ (s - (countingJumpTime ν j).toReal) * w s else 0

private lemma pathwise_dyadic_Y_diff {ν : Measure ℝ} {μ φ lam w : ℝ → ℝ} (Y : ℝ → ℝ) (θ : ℝ)
    {T C : ℝ} (hφ : Measurable φ) (hφi : IntegrableOn φ (Ici 0)) (hw_m : Measurable w)
    (hw_bd : ∀ s, |w s| ≤ C) (hlam_int : IntegrableOn lam (Ioc 0 T))
    (hInt_proj : ∀ {a b : ℝ}, 0 ≤ a → a ≤ T → a ≤ b →
      IntegrableOn (fun s ↦ lamProjFin ν μ φ T a s * w s) (Ioc b T))
    (hY_rw : ∀ t, 0 ≤ t → t ≤ T →
      Y t = θ * (∫ s in Ioc 0 t, lam s) + ∫ s in Ioc t T, lamProjFin ν μ φ T t s * w s) :
    HasLamProjDiff ν μ φ lam w Y T θ := by
  intro a b ha0 hab hbT
  let τ (j : Fin ⌊ν.real (Ioc 0 T)⌋₊) : ℝ := (countingJumpTime ν j).toReal
  have hInt_a := hInt_proj ha0 (hab.trans hbT) le_rfl
  have hsplit_a : (∫ s in Ioc a T, lamProjFin ν μ φ T a s * w s) =
      (∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s) +
        ∫ s in Ioc b T, lamProjFin ν μ φ T a s * w s := by
    rw [← Ioc_union_Ioc_eq_Ioc hab hbT]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hInt_a.mono_set (Ioc_subset_Ioc_right hbT)) (hInt_a.mono_set (Ioc_subset_Ioc_left hab))
  have hterm_int (j : Fin ⌊ν.real (Ioc 0 T)⌋₊) :
      IntegrableOn (fun s ↦ if a < τ j ∧ τ j ≤ b then φ (s - τ j) * w s else 0) (Ioc b T) := by
    by_cases hj : a < τ j ∧ τ j ≤ b
    · exact (integrableOn_indicator_Ici_sub_mul hφ hφi hw_m hw_bd (τ j) (Ioc b T)).congr_fun
        (fun s hs ↦ by
          simp [hj, Set.indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr (hj.2.trans hs.1.le)))])
        measurableSet_Ioc
    · simp only [hj, ite_false]; exact integrableOn_zero
  have hdiff_b : (∫ s in Ioc b T, lamProjFin ν μ φ T b s * w s) -
        (∫ s in Ioc b T, lamProjFin ν μ φ T a s * w s) =
      ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
        if a < τ j ∧ τ j ≤ b then ∫ s in Ioc b T, φ (s - τ j) * w s else 0 := by
    rw [← integral_sub (hInt_proj (ha0.trans hab) hbT le_rfl) (hInt_proj ha0 (hab.trans hbT) hab),
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
        show lamProjFin ν μ φ T b s * w s - lamProjFin ν μ φ T a s * w s =
          ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊, if a < τ j ∧ τ j ≤ b then φ (s - τ j) * w s else 0 by
        dsimp only [lamProjFin, τ]; rw [← sub_mul, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hja : (countingJumpTime ν j).toReal ≤ a
        · simp [hja, hja.trans hab]
        · by_cases hjb : (countingJumpTime ν j).toReal ≤ b <;> simp [hja, hjb, not_le.mp hja],
      integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : a < τ j ∧ τ j ≤ b <;> simp [hj]
  rw [hY_rw b (ha0.trans hab) hbT, hY_rw a ha0 (hab.trans hbT), hsplit_a,
    ← setIntegral_Ioc_sub_eq ha0 hab (hlam_int.mono_set (Ioc_subset_Ioc_right hbT)), ← hdiff_b]
  ring

/-- Pathwise uniform dominated bound on the dyadic martingale-transform sums along `dyadicGrid`. -/
theorem pathwise_dyadic_bridge_bd {ν : Measure ℝ} (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞)
    {lam fθ Y : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hY_nn : ∀ t, 0 ≤ t → 0 ≤ Y t)
    (hfθ_nn : ∀ t, 0 ≤ fθ t) (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t)
    (hlam_int : IntegrableOn lam (Ioc 0 T)) (n : ℕ) :
    |-∑ k ∈ Finset.range (2 ^ n),
        Real.exp (-Y (dyadicGrid T n k)) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
          ((ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) -
            ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s)| ≤
      ν.real (Ioc 0 T) + ∫ s in Ioc 0 T, lam s := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
      |Real.exp (-Y (dyadicGrid T n k)) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
        ((ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) -
          ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s)| ≤
      (ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) +
        ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s := by
    have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hm0 := dyadicGrid_mem_Icc hT.le n ((Nat.le_succ k).trans hk1)
    have hm1 := dyadicGrid_mem_Icc hT.le n hk1
    have h1 : |Real.exp (-Y (dyadicGrid T n k))| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn _ hm0.1)))
    have h2 : |1 - Real.exp (-fθ (dyadicGrid T n k))| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn _))))]
      linarith [(Real.exp_pos (-fθ (dyadicGrid T n k))).le]
    have hΔN_nn : 0 ≤ ν.real (Ioc 0 (dyadicGrid T n (k + 1))) -
        ν.real (Ioc 0 (dyadicGrid T n k)) := sub_nonneg.mpr
      (measureReal_mono (Ioc_subset_Ioc_right (dyadicGrid_mono hT.le n k)) (hfin _ hm1.1).ne)
    have hΔΛ_nn : 0 ≤ ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hlam_nn s (hm0.1.trans hs.1.le)
    rw [abs_mul, abs_mul]
    exact (mul_le_mul ((mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hΔN_nn, abs_of_nonneg hΔΛ_nn]))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [abs_neg]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq
    (by rw [Finset.sum_add_distrib, dyadicGrid_sum_range_sub (fun t ↦ ν.real (Ioc 0 t)) T n,
      dyadicGrid_sum_setIntegral_Ioc hT.le hlam_int n]; simp)

private lemma pathwise_dyadic_jump_sep {N : ℕ} {τ : Fin N → ℝ}
    (hτ_pos : ∀ j, 0 < τ j) (hτ_strictMono : StrictMono τ) :
    ∃ δ₀ > 0, ∀ j : Fin N, δ₀ ≤ τ j ∧ (∀ i : Fin N, i < j → δ₀ ≤ τ j - τ i) := by
  by_cases hN0 : N = 0
  · exact ⟨1, zero_lt_one, fun j ↦ absurd j.isLt (by omega)⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    by_cases hp : pairs.Nonempty
    · let minGap : ℝ := pairs.inf' hp fun p ↦ τ p.2 - τ p.1
      have hgap_pos : 0 < minGap := (Finset.lt_inf'_iff hp).mpr fun p hm ↦
        sub_pos.mpr (hτ_strictMono (Finset.mem_filter.mp hm).2)
      exact ⟨min (τ ⟨0, hNpos⟩) minGap, lt_min (hτ_pos ⟨0, hNpos⟩) hgap_pos, fun j ↦
        ⟨(min_le_left _ _).trans (hτ_strictMono.monotone (Nat.zero_le j)), fun i hij ↦
          (min_le_right _ _).trans (Finset.inf'_le (fun p : Fin N × Fin N ↦ τ p.2 - τ p.1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩))⟩⟩
    · exact ⟨τ ⟨0, hNpos⟩, hτ_pos ⟨0, hNpos⟩, fun j ↦
        ⟨hτ_strictMono.monotone (Nat.zero_le j), fun i hij ↦
          False.elim (hp ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)⟩⟩

private lemma exists_tail_uniform_modulus {N : ℕ} (τ : Fin N → ℝ) {φ w : ℝ → ℝ} {T C η : ℝ}
    (hφ : Measurable φ) (hφi : IntegrableOn φ (Ici 0)) (hw_m : Measurable w)
    (hw_bd : ∀ s, |w s| ≤ C) (hη_pos : 0 < η) :
    ∃ δ_tail > 0, ∀ j : Fin N, ∀ b₁ ∈ Icc (τ j) T, ∀ b₂ ∈ Icc (τ j) T, dist b₁ b₂ < δ_tail →
      |(∫ s in Ioc b₁ T, φ (s - τ j) * w s) - ∫ s in Ioc b₂ T, φ (s - τ j) * w s| < η := by
  have hj_cont (j : Fin N) :
      ContinuousOn (fun b : ℝ ↦ ∫ s in Ioc b T, φ (s - τ j) * w s) (Icc (τ j) T) := by
    let g_j : ℝ → ℝ := fun s ↦ (Ici (0 : ℝ)).indicator φ (s - τ j) * w s
    have hg_j_int := integrableOn_indicator_Ici_sub_mul hφ hφi hw_m hw_bd (τ j) (Icc (τ j) T)
    have hc : ContinuousOn
        (fun b : ℝ ↦ (∫ s in Ioc (τ j) T, g_j s) - ∫ s in Ioc (τ j) b, g_j s) (Icc (τ j) T) :=
      continuousOn_const.sub (intervalIntegral.continuousOn_primitive (μ := volume) hg_j_int)
    refine hc.congr fun b hb ↦ ?_
    change (∫ s in Ioc b T, φ (s - τ j) * w s) =
      (∫ s in Ioc (τ j) T, g_j s) - ∫ s in Ioc (τ j) b, g_j s
    rw [setIntegral_Ioc_sub_eq hb.1 hb.2 (hg_j_int.mono_set Ioc_subset_Icc_self)]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [Set.indicator_of_mem (mem_Ici.mpr (sub_nonneg.mpr (hb.1.trans hs.1.le)))]
  by_cases hN0 : N = 0
  · exact ⟨1, zero_lt_one, fun j ↦ absurd j.isLt (by omega)⟩
  · have hex_j (j : Fin N) : ∃ δ > 0, ∀ b₁ ∈ Icc (τ j) T, ∀ b₂ ∈ Icc (τ j) T, dist b₁ b₂ < δ →
        |(∫ s in Ioc b₁ T, φ (s - τ j) * w s) - ∫ s in Ioc b₂ T, φ (s - τ j) * w s| < η := by
      obtain ⟨δ, hδp, hδ⟩ := Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous (hj_cont j)) η hη_pos
      exact ⟨δ, hδp, fun b₁ hb₁ b₂ hb₂ hd ↦ by simpa [Real.dist_eq] using hδ b₁ hb₁ b₂ hb₂ hd⟩
    choose δj hδjp hδj using hex_j
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
    exact ⟨Finset.univ.inf' hne δj, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδjp j, fun j b₁ hb₁ b₂
      hb₂ hd ↦ hδj j b₁ hb₁ b₂ hb₂ (hd.trans_le (Finset.inf'_le δj (Finset.mem_univ j)))⟩

section DyadicStep

variable {ν : Measure ℝ} {μ φ lam fθ w Y : ℝ → ℝ} {T θ : ℝ}

private lemma pathwise_dyadic_err_zero_case (hfθ_cont : Continuous fθ) (hfθ_nn : ∀ t, 0 ≤ fθ t)
    (hw_eq : ∀ s, w s = θ + 1 - Real.exp (-fθ s)) (hY_nn : ∀ t, 0 ≤ t → 0 ≤ Y t)
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hlam_int : IntegrableOn lam (Ioc 0 T))
    (hlam_sum_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), lam s = μ s + ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
        if (countingJumpTime ν j).toReal < s then φ (s - (countingJumpTime ν j).toReal) else 0)
    (hInt_proj : ∀ {a b : ℝ}, 0 ≤ a → a ≤ T → a ≤ b →
      IntegrableOn (fun s ↦ lamProjFin ν μ φ T a s * w s) (Ioc b T))
    (hY_diff : HasLamProjDiff ν μ φ lam w Y T θ)
    {a b η : ℝ} (ha_mem : a ∈ Icc 0 T) (hb_mem : b ∈ Icc 0 T) (hab : a ≤ b) (hη1 : η ≤ 1 / 4)
    (hΔΛ_le_η : ∫ s in Ioc a b, lam s ≤ η)
    (hosc : ∀ s ∈ Icc 0 T, s ∈ Ioc a b → |Real.exp (-fθ a) - Real.exp (-fθ s)| ≤ η)
    (hzero : ν.real (Ioc 0 b) - ν.real (Ioc 0 a) = 0)
    (hno : ∀ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
      ¬ (a < (countingJumpTime ν j).toReal ∧ (countingJumpTime ν j).toReal ≤ b)) :
    |Real.exp (-Y a) * (1 - Real.exp (-fθ a)) *
        ((ν.real (Ioc 0 b) - ν.real (Ioc 0 a)) - ∫ s in Ioc a b, lam s) +
      (Real.exp (-Y b) - Real.exp (-Y a))| ≤ 2 * η * ∫ s in Ioc a b, lam s := by
  have hae_ab : ∀ᵐ s ∂(volume.restrict (Ioc a b)), lam s = lamProjFin ν μ φ T a s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha_mem.1 hb_mem.2) hlam_sum_ae]
      with s hs hs_eq
    rw [hs_eq]; dsimp only [lamProjFin]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hja : (countingJumpTime ν j).toReal ≤ a
    · simp [hja, hja.trans_lt hs.1]
    · simp [hja, not_lt.mpr (hs.2.trans (not_le.mp fun hjb' ↦ hno j ⟨not_le.mp hja, hjb'⟩).le)]
  have hInt_lam_ab := hlam_int.mono_set (Ioc_subset_Ioc ha_mem.1 hb_mem.2)
  have hInt_lam_w : IntegrableOn (fun s ↦ lam s * w s) (Ioc a b) :=
    ((hInt_proj ha_mem.1 (hab.trans hb_mem.2) le_rfl).mono_set
      (Ioc_subset_Ioc_right hb_mem.2)).congr (hae_ab.mono fun s hs ↦ by dsimp only; rw [hs])
  set ΔΛ : ℝ := ∫ s in Ioc a b, lam s; set δk : ℝ := ∫ s in Ioc a b, lam s * (1 - Real.exp (-fθ s))
  have hY_eq : Y b - Y a = -δk := by
    rw [hY_diff ha_mem.1 hab hb_mem.2,
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno j), add_zero,
      integral_congr_ae (hae_ab.mono fun s hs ↦
        show lamProjFin ν μ φ T a s * w s = lam s * w s by rw [hs]),
      show θ * (∫ s in Ioc a b, lam s) = ∫ s in Ioc a b, lam s * θ by
        rw [integral_mul_const]; ring, ← integral_sub (hInt_lam_ab.mul_const θ) hInt_lam_w,
      ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hw_eq]; ring
  have hInt_1m : IntegrableOn (fun s ↦ lam s * (1 - Real.exp (-fθ s))) (Ioc a b) :=
    (hInt_lam_ab.norm.const_mul 1).mono' ((hInt_lam_ab.aestronglyMeasurable).mul
      (measurable_const.sub hfθ_cont.measurable.neg.exp).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn s)))), one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(Real.exp_pos (-fθ s)).le]))
  have hΔΛ_nn : 0 ≤ ΔΛ :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hlam_nn s (ha_mem.1.trans hs.1.le)
  have hδk_nn : 0 ≤ δk := setIntegral_nonneg measurableSet_Ioc fun s hs ↦ mul_nonneg
    (hlam_nn s (ha_mem.1.trans hs.1.le))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn s))))
  have hδk_le : δk ≤ ΔΛ := setIntegral_mono_on hInt_1m hInt_lam_ab measurableSet_Ioc
    fun s hs ↦ mul_le_of_le_one_right (hlam_nn s (ha_mem.1.trans hs.1.le))
      (by linarith [(Real.exp_pos (-fθ s)).le])
  have hosc_err : |δk - (1 - Real.exp (-fθ a)) * ΔΛ| ≤ η * ΔΛ := by
    rw [show δk - (1 - Real.exp (-fθ a)) * ΔΛ =
        ∫ s in Ioc a b, lam s * (Real.exp (-fθ a) - Real.exp (-fθ s)) by
      rw [show (1 - Real.exp (-fθ a)) * ΔΛ = ∫ s in Ioc a b, lam s * (1 - Real.exp (-fθ a)) by
        rw [integral_mul_const]; ring, ← integral_sub hInt_1m (hInt_lam_ab.mul_const _)]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
      (((hInt_1m.sub (hInt_lam_ab.mul_const _)).congr_fun
        (fun s _ ↦ show lam s * (1 - Real.exp (-fθ s)) - lam s * (1 - Real.exp (-fθ a)) =
          lam s * (Real.exp (-fθ a) - Real.exp (-fθ s)) by ring) measurableSet_Ioc).abs)
      (hInt_lam_ab.mul_const η) measurableSet_Ioc fun s hs ↦ ?_).trans_eq
        (by rw [integral_mul_const]; ring))
    have hs_mem : s ∈ Icc 0 T := ⟨ha_mem.1.trans hs.1.le, hs.2.trans hb_mem.2⟩
    rw [abs_mul, abs_of_nonneg (hlam_nn s hs_mem.1)]
    exact mul_le_mul_of_nonneg_left (hosc s hs_mem hs) (hlam_nn s hs_mem.1)
  have hexp_err : |Real.exp δk - 1 - δk| ≤ η * ΔΛ := by
    have hb := Real.exp_bound (x := δk) (n := 2)
      ((abs_of_nonneg hδk_nn).trans_le (hδk_le.trans (hΔΛ_le_η.trans (hη1.trans (by norm_num)))))
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at hb
    calc |Real.exp δk - 1 - δk| = |Real.exp δk - (1 + δk)| := by ring_nf
      _ ≤ δk ^ 2 := hb.trans
          (by rw [sq_abs]; exact mul_le_of_le_one_right (sq_nonneg _) (by norm_num))
      _ ≤ η * ΔΛ := by
          rw [sq]; exact (mul_le_mul hδk_le hδk_le hδk_nn hΔΛ_nn).trans
            (mul_le_mul_of_nonneg_right hΔΛ_le_η hΔΛ_nn)
  rw [hzero, show Real.exp (-Y a) * (1 - Real.exp (-fθ a)) * (0 - ΔΛ) +
      (Real.exp (-Y b) - Real.exp (-Y a)) =
      Real.exp (-Y a) * ((Real.exp δk - 1 - δk) + (δk - (1 - Real.exp (-fθ a)) * ΔΛ)) by
    rw [zero_sub, show -Y b = -Y a - (Y b - Y a) by ring, hY_eq, sub_neg_eq_add, Real.exp_add]
    ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn a ha_mem.1))) (abs_add_le _ _)
    (abs_nonneg _) zero_le_one).trans (by linarith)

private lemma pathwise_dyadic_err_one_case (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hw_nn : ∀ s, 0 ≤ w s) (hfθ_nn : ∀ t, 0 ≤ fθ t) (hY_nn : ∀ t, 0 ≤ t → 0 ≤ Y t)
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hθ : 0 ≤ θ)
    (hInt_proj : ∀ {a b : ℝ}, 0 ≤ a → a ≤ T → a ≤ b →
      IntegrableOn (fun s ↦ lamProjFin ν μ φ T a s * w s) (Ioc b T))
    (hG_dom_int : IntegrableOn (hawkesDom ν μ φ w T) (Ioc 0 T))
    (hY_diff : HasLamProjDiff ν μ φ lam w Y T θ)
    {a b η : ℝ} (ha_mem : a ∈ Icc 0 T) (hb_mem : b ∈ Icc 0 T) (hab : a ≤ b) (hη₀ : 0 ≤ η)
    (hη1 : η ≤ 1 / 4) (hΔΛ_le_η : ∫ s in Ioc a b, lam s ≤ η)
    (hΔΛ_le_θ : θ * ∫ s in Ioc a b, lam s ≤ η)
    (hG_hd : |∫ s in Ioc a b, hawkesDom ν μ φ w T s| < η)
    (hΔN_one : ν.real (Ioc 0 b) - ν.real (Ioc 0 a) = 1) (j : Fin ⌊ν.real (Ioc 0 T)⌋₊)
    (hj_mem : a < (countingJumpTime ν j).toReal ∧ (countingJumpTime ν j).toReal ≤ b)
    (hj_uniq : ∀ i : Fin ⌊ν.real (Ioc 0 T)⌋₊,
      a < (countingJumpTime ν i).toReal ∧ (countingJumpTime ν i).toReal ≤ b → i = j)
    (htail : |(∫ s in Ioc b T, φ (s - (countingJumpTime ν j).toReal) * w s) -
      fθ (countingJumpTime ν j).toReal| < η)
    (hfθ_a : |fθ (countingJumpTime ν j).toReal - fθ a| < η) :
    |Real.exp (-Y a) * (1 - Real.exp (-fθ a)) *
        ((ν.real (Ioc 0 b) - ν.real (Ioc 0 a)) - ∫ s in Ioc a b, lam s) +
      (Real.exp (-Y b) - Real.exp (-Y a))| ≤ (5 * Real.exp 1 + 1) * η := by
  let τ (i : Fin ⌊ν.real (Ioc 0 T)⌋₊) : ℝ := (countingJumpTime ν i).toReal
  set ΔΛ : ℝ := ∫ s in Ioc a b, lam s
  have hΔΛ_nn : 0 ≤ ΔΛ :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hlam_nn s (ha_mem.1.trans hs.1.le)
  have hsum_j : (∑ i : Fin ⌊ν.real (Ioc 0 T)⌋₊, if a < τ i ∧ τ i ≤ b then
        ∫ s in Ioc b T, φ (s - τ i) * w s else 0) = ∫ s in Ioc b T, φ (s - τ j) * w s := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hj_uniq i h) hij)
      (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left_iff.mpr fun h ↦ absurd hj_mem h]
  have hG_bd : |∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s| ≤ η := by
    have h_nn : 0 ≤ ∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s := setIntegral_nonneg
      measurableSet_Ioc fun s hs ↦ mul_nonneg (add_nonneg (hμ₀ s (ha_mem.1.trans hs.1.le))
        (Finset.sum_nonneg fun i _ ↦ by
          split_ifs; exacts [hφ₀ _ (by linarith [hs.1]), le_rfl])) (hw_nn s)
    have h_le := setIntegral_mono_on ((hInt_proj ha_mem.1 (hab.trans hb_mem.2) le_rfl).mono_set
        (Ioc_subset_Ioc_right hb_mem.2))
      (hG_dom_int.mono_set (Ioc_subset_Ioc ha_mem.1 hb_mem.2)) measurableSet_Ioc fun s hs ↦ by
        dsimp only [hawkesDom]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hia
          · rw [Set.indicator_of_mem (sub_nonneg.mpr (hia.trans hs.1.le))]
          · exact Set.indicator_nonneg (fun _ hx ↦ hφ₀ _ (mem_Ici.mp hx)) _)) (hw_nn s)
    rw [abs_of_nonneg (h_nn.trans h_le)] at hG_hd
    exact (abs_of_nonneg h_nn).trans_le (h_le.trans hG_hd.le)
  have hdiff : |(Y b - Y a) - fθ a| ≤ 4 * η := by
    rw [show (Y b - Y a) - fθ a = θ * ΔΛ - (∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s) +
        ((∫ s in Ioc b T, φ (s - τ j) * w s) - fθ (τ j)) + (fθ (τ j) - fθ a) by
      rw [hY_diff ha_mem.1 hab hb_mem.2, hsum_j]; ring]
    have hθ_abs : |θ * ΔΛ| ≤ η := (abs_of_nonneg (mul_nonneg hθ hΔΛ_nn)).trans_le hΔΛ_le_θ
    linarith [abs_add_le (θ * ΔΛ - (∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s) +
        ((∫ s in Ioc b T, φ (s - τ j) * w s) - fθ (τ j))) (fθ (τ j) - fθ a),
      abs_add_le (θ * ΔΛ - (∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s))
        ((∫ s in Ioc b T, φ (s - τ j) * w s) - fθ (τ j)),
      abs_sub (θ * ΔΛ) (∫ s in Ioc a b, lamProjFin ν μ φ T a s * w s)]
  have hexp_diff : |Real.exp (-(Y b - Y a)) - Real.exp (-fθ a)| ≤ Real.exp 1 * (4 * η) :=
    (abs_exp_sub_exp_le (M := 1) (by linarith [(abs_le.mp hdiff).1, hfθ_nn a, hη1])
      (by linarith [hfθ_nn a])).trans
      (by rw [show -(Y b - Y a) - (-fθ a) = -((Y b - Y a) - fθ a) by ring, abs_neg]
          exact mul_le_mul_of_nonneg_left hdiff (Real.exp_pos 1).le)
  have hmul : |1 - Real.exp (-fθ a)| * |ΔΛ| ≤ 1 * η := by
    rw [abs_of_nonneg hΔΛ_nn,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn a))))]
    exact mul_le_mul (by linarith [(Real.exp_pos (-fθ a)).le]) hΔΛ_le_η hΔΛ_nn zero_le_one
  rw [hΔN_one, show Real.exp (-Y a) * (1 - Real.exp (-fθ a)) * (1 - ΔΛ) +
      (Real.exp (-Y b) - Real.exp (-Y a)) =
      Real.exp (-Y a) * ((Real.exp (-(Y b - Y a)) - Real.exp (-fθ a)) -
        (1 - Real.exp (-fθ a)) * ΔΛ) by
    rw [show -Y b = -Y a + -(Y b - Y a) by ring, Real.exp_add]; ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn a ha_mem.1)))
    ((abs_sub _ _).trans (by rw [abs_mul])) (abs_nonneg _) zero_le_one).trans
    (by nlinarith [Real.exp_pos 1, hη₀, hexp_diff, hmul])

private lemma pathwise_dyadic_step_err_le (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hT : 0 < T) (hθ : 0 ≤ θ) (hfθ_cont : Continuous fθ) (hfθ_nn : ∀ t, 0 ≤ fθ t)
    (hfθ_eq : ∀ t ≤ T, fθ t = ∫ s in Ioc t T, φ (s - t) * w s)
    (hw_eq : ∀ s, w s = θ + 1 - Real.exp (-fθ s)) (hw_nn : ∀ s, 0 ≤ w s)
    (hY_nn : ∀ t, 0 ≤ t → 0 ≤ Y t) (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t)
    (hlam_int : IntegrableOn lam (Ioc 0 T))
    (hJ_bd : ∀ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
      0 < (countingJumpTime ν j).toReal ∧ (countingJumpTime ν j).toReal ≤ T)
    (hlam_sum_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), lam s = μ s + ∑ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
        if (countingJumpTime ν j).toReal < s then φ (s - (countingJumpTime ν j).toReal) else 0)
    (hInt_proj : ∀ {a b : ℝ}, 0 ≤ a → a ≤ T → a ≤ b →
      IntegrableOn (fun s ↦ lamProjFin ν μ φ T a s * w s) (Ioc b T))
    (hG_dom_int : IntegrableOn (hawkesDom ν μ φ w T) (Ioc 0 T))
    (hY_diff : HasLamProjDiff ν μ φ lam w Y T θ)
    {η δ_f δ_fθ δ_F δ_G δ_tail : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1 / 4)
    (hδ_f : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ_f →
      dist (Real.exp (-fθ x)) (Real.exp (-fθ y)) < η)
    (hδ_fθ : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ_fθ → dist (fθ x) (fθ y) < η)
    (hδ_F : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ_F →
      dist (∫ s in Ioc 0 x, lam s) (∫ s in Ioc 0 y, lam s) < min η (η / (θ + 1)))
    (hδ_G : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, dist x y < δ_G →
      dist (∫ s in Ioc 0 x, hawkesDom ν μ φ w T s) (∫ s in Ioc 0 y, hawkesDom ν μ φ w T s) < η)
    (hj_tail : ∀ j : Fin ⌊ν.real (Ioc 0 T)⌋₊,
      ∀ b₁ ∈ Icc (countingJumpTime ν j).toReal T, ∀ b₂ ∈ Icc (countingJumpTime ν j).toReal T,
        dist b₁ b₂ < δ_tail → |(∫ s in Ioc b₁ T, φ (s - (countingJumpTime ν j).toReal) * w s) -
            ∫ s in Ioc b₂ T, φ (s - (countingJumpTime ν j).toReal) * w s| < η)
    {n k : ℕ} (hk : k ∈ Finset.range (2 ^ n))
    (hstep_f : (2 : ℝ)⁻¹ ^ n * T < δ_f) (hstep_fθ : (2 : ℝ)⁻¹ ^ n * T < δ_fθ)
    (hstep_F : (2 : ℝ)⁻¹ ^ n * T < δ_F) (hstep_G : (2 : ℝ)⁻¹ ^ n * T < δ_G)
    (hstep_tail : (2 : ℝ)⁻¹ ^ n * T < δ_tail)
    (hΔN_card : ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k)) =
      ((dyadicJumpsIn ν T n k).card : ℝ))
    (hcard_le : (dyadicJumpsIn ν T n k).card ≤ 1) :
    |Real.exp (-Y (dyadicGrid T n k)) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
        ((ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) -
          ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s) +
      (Real.exp (-Y (dyadicGrid T n (k + 1))) - Real.exp (-Y (dyadicGrid T n k)))| ≤
      2 * η * (∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s) +
        (5 * Real.exp 1 + 1) * η * ((dyadicJumpsIn ν T n k).card : ℝ) := by
  have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  set a := dyadicGrid T n k; set b := dyadicGrid T n (k + 1)
  have ha_mem := dyadicGrid_mem_Icc hT.le n ((Nat.le_succ k).trans hk1)
  have hb_mem := dyadicGrid_mem_Icc hT.le n hk1; have hab := dyadicGrid_mono hT.le n k
  have hba_eq : b - a = (2 : ℝ)⁻¹ ^ n * T := by dsimp [a, b, dyadicGrid]; push_cast; ring
  have hdist_ab : dist a b = (2 : ℝ)⁻¹ ^ n * T := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), hba_eq]
  have hΔΛ_nn : 0 ≤ ∫ s in Ioc a b, lam s :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hlam_nn s (ha_mem.1.trans hs.1.le)
  have hΔΛ_lt : ∫ s in Ioc a b, lam s < min η (η / (θ + 1)) := by
    have hd := hδ_F a ha_mem b hb_mem (hdist_ab.trans_lt hstep_F)
    rwa [Real.dist_eq, abs_sub_comm, setIntegral_Ioc_sub_eq ha_mem.1 hab
      (hlam_int.mono_set (Ioc_subset_Ioc_right hb_mem.2)), abs_of_nonneg hΔΛ_nn] at hd
  have hΔΛ_le_η : ∫ s in Ioc a b, lam s ≤ η := (hΔΛ_lt.trans_le (min_le_left _ _)).le
  rcases (show (dyadicJumpsIn ν T n k).card = 0 ∨ (dyadicJumpsIn ν T n k).card = 1 by omega)
      with hcard0 | hcard1
  · have hzero : ν.real (Ioc 0 b) - ν.real (Ioc 0 a) = 0 := by
      rw [hΔN_card, hcard0, Nat.cast_zero]
    have hno (j : Fin ⌊ν.real (Ioc 0 T)⌋₊) :
        ¬ (a < (countingJumpTime ν j).toReal ∧ (countingJumpTime ν j).toReal ≤ b) := fun hmem ↦ by
      have hin : j ∈ dyadicJumpsIn ν T n k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
      rw [Finset.card_eq_zero.mp hcard0] at hin; exact Finset.notMem_empty j hin
    have h0le := pathwise_dyadic_err_zero_case hfθ_cont hfθ_nn hw_eq hY_nn hlam_nn
      hlam_int hlam_sum_ae hInt_proj hY_diff ha_mem hb_mem hab hη1 hΔΛ_le_η
      (fun s hs_mem hs ↦ by
        have hdist_as : dist a s < δ_f := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          exact ((sub_le_sub_right hs.2 a).trans_eq hba_eq).trans_lt hstep_f
        simpa [Real.dist_eq] using (hδ_f a ha_mem s hs_mem hdist_as).le) hzero hno
    rw [hcard0, Nat.cast_zero, mul_zero, add_zero]; exact h0le
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
    have hj_in : j ∈ dyadicJumpsIn ν T n k := hj ▸ Finset.mem_singleton_self j
    have hj_mem : a < (countingJumpTime ν j).toReal ∧ (countingJumpTime ν j).toReal ≤ b := by
      rw [dyadicJumpsIn, Finset.mem_filter] at hj_in; exact hj_in.2
    have hΔΛ_le_θ : θ * (∫ s in Ioc a b, lam s) ≤ η :=
      (mul_le_mul_of_nonneg_left ((hΔΛ_lt.trans_le (min_le_right _ _)).le) hθ).trans
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hη_pos])
    have hG_hd : |∫ s in Ioc a b, hawkesDom ν μ φ w T s| < η := by
      have h := hδ_G a ha_mem b hb_mem (hdist_ab.trans_lt hstep_G)
      rwa [Real.dist_eq, abs_sub_comm, setIntegral_Ioc_sub_eq ha_mem.1 hab
        (hG_dom_int.mono_set (Ioc_subset_Ioc_right hb_mem.2))] at h
    have htail_bd : |(∫ s in Ioc b T, φ (s - (countingJumpTime ν j).toReal) * w s) -
        fθ (countingJumpTime ν j).toReal| < η := by
      rw [hfθ_eq _ (hJ_bd j).2]; refine hj_tail j b ⟨hj_mem.2, hb_mem.2⟩ _ ⟨le_rfl, (hJ_bd j).2⟩ ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj_mem.2)]
      exact ((sub_le_sub_left hj_mem.1.le b).trans_eq hba_eq).trans_lt hstep_tail
    have hfθ_a_bd : |fθ (countingJumpTime ν j).toReal - fθ a| < η := by
      have hdist_ja : dist (countingJumpTime ν j).toReal a < δ_fθ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj_mem.1.le)]
        exact ((sub_le_sub_right hj_mem.2 a).trans_eq hba_eq).trans_lt hstep_fθ
      simpa [Real.dist_eq] using hδ_fθ _ ⟨(hJ_bd j).1.le, (hJ_bd j).2⟩ a ha_mem hdist_ja
    have h1le := pathwise_dyadic_err_one_case hμ₀ hφ₀ hw_nn hfθ_nn hY_nn hlam_nn hθ
      hInt_proj hG_dom_int hY_diff ha_mem hb_mem hab hη_pos.le hη1
      hΔΛ_le_η hΔΛ_le_θ hG_hd (by rw [hΔN_card, hcard1, Nat.cast_one]) j hj_mem
      (fun i hi ↦ by
        have : i ∈ dyadicJumpsIn ν T n k := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rwa [hj, Finset.mem_singleton] at this) htail_bd hfθ_a_bd
    rw [hcard1, Nat.cast_one]; nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * η) hΔΛ_nn]

end DyadicStep

/-- **Pathwise dyadic martingale-transform convergence:** along a simple orderly counting path `ν`
with linear Hawkes intensity `lam`, the dyadic martingale-transform sums converge to
`exp (-Y T) - exp (-Y 0)` whenever `fθ` solves the backward Volterra equation. -/
theorem pathwise_dyadic_bridge_tendsto {ν : Measure ℝ} {μ φ lam fθ w Y : ℝ → ℝ} {T θ : ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued) (hsimp : ∀ x > 0, ν {x} ≤ 1)
    (hfin : ∀ u ≥ 0, ν (Ioc 0 u) < ∞) (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hT : 0 < T) (hθ : 0 ≤ θ) (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hlam_int : IntegrableOn lam (Ioc 0 T))
    (hlam_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)), lam s = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂ν)
    (hfθ_cont : Continuous fθ) (hfθ_nn : ∀ t, 0 ≤ fθ t)
    (hfθ_eq : ∀ t ≤ T, fθ t = ∫ s in Ioc t T, φ (s - t) * w s)
    (hw_eq : ∀ s, w s = θ + 1 - Real.exp (-fθ s))
    (hY_def : ∀ t, Y t = θ * (∫ s in Ioc 0 t, lam s) +
      ∫ s in Ioc t T, projHawkesIntensity ν μ φ t s * w s)
    (hY_nn : ∀ t, 0 ≤ t → 0 ≤ Y t) :
    Tendsto (fun n : ℕ ↦ - ∑ k ∈ Finset.range (2 ^ n),
      Real.exp (-Y (dyadicGrid T n k)) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
        ((ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) -
          ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s))
      atTop (𝓝 (Real.exp (-Y T) - Real.exp (-Y 0))) := by
  have hw_m : Measurable w := (funext hw_eq) ▸ measurable_const.sub hfθ_cont.measurable.neg.exp
  have hw_nn (s : ℝ) : 0 ≤ w s := by
    rw [hw_eq]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn s))]
  have hw_bd (s : ℝ) : |w s| ≤ θ + 1 := by
    rw [abs_of_nonneg (hw_nn s), hw_eq]; linarith [(Real.exp_pos (-fθ s)).le]
  let N : ℕ := ⌊ν.real (Ioc 0 T)⌋₊; let τ : Fin N → ℝ := fun j ↦ (countingJumpTime ν j).toReal
  have hJ_props (j : Fin N) := countingJumpTime_props_of_lt hint hfin hT.le j.isLt
  have hlam_sum_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s = μ s + ∑ j : Fin N, if τ j < s then φ (s - τ j) else 0 :=
    (ae_restrict_mem measurableSet_Ioc).and hlam_ae |>.mono fun s ⟨hs, hs_eq⟩ ↦ by
      rw [hs_eq, integral_Ioo_eq_sum_range_bridge hint hfin φ hs, ← Fin.sum_univ_eq_sum_range]
  have hInt_proj {a b : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T) (hab : a ≤ b) :
      IntegrableOn (fun s ↦ lamProjFin ν μ φ T a s * w s) (Ioc b T) :=
    ((integrableOn_projHawkesIntensity_mul hint hfin hμ hφ hμi hφi hw_m hw_bd ha0).mono_set
      (Ioc_subset_Ioc_left hab)).congr_fun (fun s _ ↦ congrArg (· * w s)
        (projHawkesIntensity_eq_sum_fin hint hfin μ φ (s := s) ha0 haT)) measurableSet_Ioc
  have hY_diff : HasLamProjDiff ν μ φ lam w Y T θ :=
    pathwise_dyadic_Y_diff Y θ hφ hφi hw_m hw_bd hlam_int hInt_proj fun t ht0 htT ↦ by
      rw [hY_def t]; congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
        congrArg (· * w s) (projHawkesIntensity_eq_sum_fin hint hfin μ φ (s := s) ht0 htT)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := pathwise_dyadic_jump_sep (fun j ↦ (hJ_props j).2.1) fun i j hij ↦
    (ENNReal.toReal_lt_toReal (hJ_props i).1 (hJ_props j).1).mpr
      (countingJumpTime_strictMono_of_lt_top hint hsimp hfin hij (hJ_props i).1)
  have hG_dom_int : IntegrableOn (hawkesDom ν μ φ w T) (Ioc 0 T) := by
    have h1 : IntegrableOn (fun s ↦ μ s * w s) (Ioc 0 T) :=
      (hμi.norm.const_mul (θ + 1)).mono' (hμ.mul hw_m).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (θ + 1)]
          exact mul_le_mul_of_nonneg_left (hw_bd s) (abs_nonneg _))
    have h2 : IntegrableOn (fun s ↦ (∑ j : Fin N, (Ici (0 : ℝ)).indicator φ (s - τ j)) * w s)
        (Ioc 0 T) := by
      simp_rw [Finset.sum_mul]; exact integrable_finsetSum Finset.univ fun j _ ↦
        integrableOn_indicator_Ici_sub_mul hφ hφi hw_m hw_bd (τ j) (Ioc 0 T)
    exact (h1.add h2).congr_fun (fun _ _ ↦ (add_mul _ _ _).symm) measurableSet_Ioc
  have huc_prim {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 T)) := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (intervalIntegral.continuousOn_primitive (μ := volume) (hg.congr_set_ae Ioc_ae_eq_Icc.symm)))
  rw [Metric.tendsto_atTop]; intro ε hε; let I_T : ℝ := ∫ s in Ioc 0 T, lam s
  have hI_T_nn : 0 ≤ I_T := setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hlam_nn s hs.1.le
  let M_scale : ℝ := 2 * I_T + (5 * Real.exp 1 + 2) * (N : ℝ) + 1
  have hM_pos : 0 < M_scale := by positivity
  let η : ℝ := min (1 / 4) (ε / (2 * M_scale))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T)
      (Real.continuous_exp.comp hfθ_cont.neg).continuousOn) η hη_pos
  obtain ⟨δ_fθ, hδ_fθ_pos, hδ_fθ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T) hfθ_cont.continuousOn) η hη_pos
  obtain ⟨δ_F, hδ_F_pos, hδ_F⟩ :=
    (huc_prim hlam_int) (min η (η / (θ + 1))) (lt_min hη_pos (div_pos hη_pos (by positivity)))
  obtain ⟨δ_G, hδ_G_pos, hδ_G⟩ := (huc_prim hG_dom_int) η hη_pos
  obtain ⟨δ_tail, hδ_tail_pos, hj_tail⟩ := exists_tail_uniform_modulus τ hφ hφi hw_m hw_bd hη_pos
  let δ : ℝ := min (min δ₀ δ_f) (min (min δ_fθ δ_F) (min δ_G δ_tail))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ_f_pos)
    (lt_min (lt_min hδ_fθ_pos hδ_F_pos) (lt_min hδ_G_pos hδ_tail_pos))
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hT) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hstep : (2 : ℝ)⁻¹ ^ n * T < δ := (lt_div_iff₀ hT).mp
    ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hn₀)
  let err (k : ℕ) : ℝ :=
    Real.exp (-Y (dyadicGrid T n k)) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
      ((ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) -
        ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s) +
      (Real.exp (-Y (dyadicGrid T n (k + 1))) - Real.exp (-Y (dyadicGrid T n k)))
  rw [Real.dist_eq, show (- ∑ k ∈ Finset.range (2 ^ n),
      Real.exp (-Y (dyadicGrid T n k)) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
        ((ν.real (Ioc 0 (dyadicGrid T n (k + 1))) - ν.real (Ioc 0 (dyadicGrid T n k))) -
          ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s)) -
      (Real.exp (-Y T) - Real.exp (-Y 0)) = - ∑ k ∈ Finset.range (2 ^ n), err k by
        dsimp only [err]
        rw [Finset.sum_add_distrib, dyadicGrid_sum_range_sub (fun t ↦ Real.exp (-Y t)) T n]; ring,
    abs_neg]
  obtain ⟨hΔN_eq_card, hsum_cards_fn⟩ := dyadicGrid_jumpsIn_sum_card hint hfin hT n
  have hsum_cards := hsum_cards_fn fun j ↦ ⟨(hJ_props j).2.1, (hJ_props j).2.2⟩
  have hjumps_card {k : ℕ} : (dyadicJumpsIn ν T n k).card ≤ 1 := Finset.card_le_one.mpr
    fun i hi j hj ↦ by
      rw [dyadicJumpsIn, Finset.mem_filter] at hi hj; by_contra hne
      have hsub : dyadicGrid T n (k + 1) - dyadicGrid T n k = (2 : ℝ)⁻¹ ^ n * T := by
        dsimp [dyadicGrid]; push_cast; ring
      have hδ_le : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
      rcases lt_or_gt_of_ne hne with hij | hji
      · linarith [hi.2.1, hj.2.2, (hδ₀ j).2 i hij, hstep, hδ_le]
      · linarith [hj.2.1, hi.2.2, (hδ₀ i).2 j hji, hstep, hδ_le]
  have herr_bd (k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) := pathwise_dyadic_step_err_le
    hμ₀ hφ₀ hT hθ hfθ_cont hfθ_nn hfθ_eq hw_eq hw_nn hY_nn hlam_nn hlam_int
    (fun j ↦ ⟨(hJ_props j).2.1, (hJ_props j).2.2⟩) hlam_sum_ae hInt_proj hG_dom_int hY_diff
    hη_pos (min_le_left _ _) hδ_f hδ_fθ hδ_F hδ_G hj_tail hk
    (hstep.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hstep.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    (hstep.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    (hstep.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hstep.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    (hΔN_eq_card k hk) hjumps_card
  calc |∑ k ∈ Finset.range (2 ^ n), err k| ≤ 2 * η * I_T + (5 * Real.exp 1 + 1) * η * (N : ℝ) :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr_bd)).trans_eq
          (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            dyadicGrid_sum_setIntegral_Ioc hT.le hlam_int n, hsum_cards])
    _ ≤ M_scale * (ε / (2 * M_scale)) :=
        (by dsimp only [M_scale]; nlinarith [hη_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
          2 * η * I_T + (5 * Real.exp 1 + 1) * η * (N : ℝ) ≤ M_scale * η).trans
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le)
    _ < ε := (by field_simp [hM_pos.ne'] : M_scale * (ε / (2 * M_scale)) = ε / 2).trans_lt
        (half_lt_self hε)

end ProbabilityTheory
