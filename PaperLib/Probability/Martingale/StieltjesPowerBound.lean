module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag

import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Process.Progressive

/-!
# Extended-Real Stopped Suprema and Pathwise Stieltjes Power Bounds

This module develops extended-real stopped suprema for nondecreasing processes at arbitrary
stopping times together with right-endpoint Riemann–Stieltjes secant, power, and convex $C^1$
change-of-variables upper bounds for nondecreasing càdlàg paths:

1. **Extended-real stopped suprema**: `MeasureTheory.stoppedSupENNReal`, avoiding the `untopA`
   default at `⊤` for nondecreasing processes stopped at arbitrary stopping times, together with
   monotonicity, finite-truncation convergence, and `ℱ`-measurability.
2. **Càdlàg Stieltjes constructors**: `MeasureTheory.stieltjesOfCadlagMono` packaging a monotone
   càdlàg path `f : ℝ≥0 → ℝ` as a `StieltjesFunction ℝ≥0`.
3. **Pathwise Stieltjes power and convex `C^1` upper bounds**:
   `MeasureTheory.stieltjes_secant_sub_le_lintegral`,
   `MeasureTheory.stieltjes_rpow_le_lintegral_rpow_sub_one` ($m(T)^p \le \int_{(0, T]} p m(s)^{p-1}
   \, dm(s)$ for $p \ge 1$), and `MeasureTheory.stieltjes_convex_c1_le_lintegral`
   ($F(m(T)) - F(m(0)) \le \int_{(0, T]} F'(m(s)) \, dm(s)$).

## Main declarations

* `MeasureTheory.stoppedSupENNReal`, `MeasureTheory.stoppedSupENNReal_def`,
  `MeasureTheory.stoppedSupENNReal_coe`, `MeasureTheory.stoppedSupENNReal_top`,
  `MeasureTheory.stoppedSupENNReal_min_coe`, `MeasureTheory.stoppedSupENNReal_mono`,
  `MeasureTheory.tendsto_stoppedSupENNReal_min_nat`, `MeasureTheory.measurable_stoppedSupENNReal`.
* `MeasureTheory.stieltjesOfCadlagMono`, `MeasureTheory.stieltjesOfCadlagMono_def`,
  `MeasureTheory.stieltjesOfCadlagMono_apply`, `MeasureTheory.stieltjesOfCadlagMono_measure_Ioc`.
* `MeasureTheory.stieltjes_secant_sub_le_lintegral`,
  `MeasureTheory.stieltjes_rpow_le_lintegral_rpow_sub_one`,
  `MeasureTheory.stieltjes_convex_c1_le_lintegral`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Extended-real stopped suprema -/

section StoppedSupENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Extended-real value of a nondecreasing nonnegative process `X : ℝ≥0 → Ω → ℝ` at a stopping
time `τ : Ω → WithTop ℝ≥0`, defined as `ENNReal.ofReal (X t ω)` when `τ ω = t` and as the
monotone supremum `⨆ t : ℝ≥0, ENNReal.ofReal (X t ω)` when `τ ω = ⊤`. -/
def stoppedSupENNReal (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  match τ ω with
  | (t : ℝ≥0) => ENNReal.ofReal (X t ω)
  | ⊤ => ⨆ t : ℝ≥0, ENNReal.ofReal (X t ω)

/-- Definitional equation for `MeasureTheory.stoppedSupENNReal`. -/
theorem stoppedSupENNReal_def (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedSupENNReal X τ ω = match τ ω with
      | (t : ℝ≥0) => ENNReal.ofReal (X t ω)
      | ⊤ => ⨆ t : ℝ≥0, ENNReal.ofReal (X t ω) := by
  unfold stoppedSupENNReal; rfl

/-- Evaluation of `stoppedSupENNReal` at a finite stopping value `τ ω = t`. -/
theorem stoppedSupENNReal_coe (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {t : ℝ≥0} {ω : Ω}
    (h : τ ω = (t : WithTop ℝ≥0)) :
    stoppedSupENNReal X τ ω = ENNReal.ofReal (X t ω) := by
  simp [stoppedSupENNReal_def, h]

/-- Evaluation of `stoppedSupENNReal` at `τ ω = ⊤`. -/
theorem stoppedSupENNReal_top (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) {ω : Ω}
    (h : τ ω = ⊤) :
    stoppedSupENNReal X τ ω = ⨆ t : ℝ≥0, ENNReal.ofReal (X t ω) := by
  simp [stoppedSupENNReal_def, h]

/-- Evaluation of `stoppedSupENNReal` at a bounded stopping time `min (τ ω) (n : ℝ≥0)`. -/
theorem stoppedSupENNReal_min_coe (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    stoppedSupENNReal X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω =
      ENNReal.ofReal (stoppedValue X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω) := by
  cases h : τ ω with
  | top =>
    have hmin : min (τ ω) (n : ℝ≥0) = ((n : ℝ≥0) : WithTop ℝ≥0) := by simp [h]
    rw [stoppedSupENNReal_coe X _ hmin, stoppedValue, hmin]
    rfl
  | coe t =>
    have hmin : min (τ ω) (n : ℝ≥0) = ((min t (n : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) := by
      rw [h]; exact_mod_cast rfl
    rw [stoppedSupENNReal_coe X _ hmin, stoppedValue, hmin]
    rfl

/-- Pathwise monotonicity of `stoppedSupENNReal` in the stopping time for monotone paths. -/
theorem stoppedSupENNReal_mono {X : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone (fun t ↦ X t ω))
    {σ τ : Ω → WithTop ℝ≥0} (hle : σ ≤ τ) (ω : Ω) :
    stoppedSupENNReal X σ ω ≤ stoppedSupENNReal X τ ω := by
  have hω := hle ω
  cases hσ : σ ω with
  | top =>
    rw [hσ, top_le_iff] at hω
    rw [stoppedSupENNReal_top X σ hσ, stoppedSupENNReal_top X τ hω]
  | coe s =>
    cases hτ : τ ω with
    | top =>
      rw [stoppedSupENNReal_coe X σ hσ, stoppedSupENNReal_top X τ hτ]
      exact le_iSup (fun t : ℝ≥0 ↦ ENNReal.ofReal (X t ω)) s
    | coe t =>
      rw [hσ, hτ, WithTop.coe_le_coe] at hω
      rw [stoppedSupENNReal_coe X σ hσ, stoppedSupENNReal_coe X τ hτ]
      exact ENNReal.ofReal_le_ofReal (hmono ω hω)

/-- Pointwise convergence of `stoppedSupENNReal X (τ ∧ n)` to `stoppedSupENNReal X τ` as
`n → ∞`. -/
theorem tendsto_stoppedSupENNReal_min_nat {X : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone (fun t ↦ X t ω)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ stoppedSupENNReal X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω)
      atTop (𝓝 (stoppedSupENNReal X τ ω)) := by
  cases hτ : τ ω with
  | coe t =>
    rw [stoppedSupENNReal_coe X τ hτ]
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have htn : (t : WithTop ℝ≥0) ≤ (n : ℝ≥0) :=
      WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn))
    have hmin : min (τ ω) (n : ℝ≥0) = (t : WithTop ℝ≥0) := by rw [hτ]; exact min_eq_left htn
    exact stoppedSupENNReal_coe X _ hmin
  | top =>
    rw [stoppedSupENNReal_top X τ hτ]
    have hseq : (fun n : ℕ ↦ stoppedSupENNReal X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω) =
        fun n : ℕ ↦ ENNReal.ofReal (X (n : ℝ≥0) ω) := funext fun n ↦
      stoppedSupENNReal_coe X _ (by simp [hτ])
    rw [hseq]
    have hmon_seq : Monotone (fun n : ℕ ↦ ENNReal.ofReal (X (n : ℝ≥0) ω)) := fun m n hmn ↦
      ENNReal.ofReal_le_ofReal (hmono ω (Nat.cast_le.mpr hmn))
    have hsup : (⨆ n : ℕ, ENNReal.ofReal (X (n : ℝ≥0) ω)) =
        ⨆ t : ℝ≥0, ENNReal.ofReal (X t ω) := by
      refine le_antisymm (iSup_le fun n ↦ le_iSup (fun r : ℝ≥0 ↦ ENNReal.ofReal (X r ω)) _)
        (iSup_le fun t ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge t
      exact (ENNReal.ofReal_le_ofReal (hmono ω hN)).trans
        (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (X (n : ℝ≥0) ω)) N)
    rw [← hsup]
    exact tendsto_atTop_iSup hmon_seq

/-- Measurability of `stoppedSupENNReal X τ` for any strongly adapted, right-continuous,
nondecreasing process `X` and any `ℱ`-stopping time `τ`. -/
theorem measurable_stoppedSupENNReal {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hmono : ∀ ω, Monotone (fun t ↦ X t ω))
    (hrc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    Measurable[mΩ] (stoppedSupENNReal X τ) := by
  have hprog := hX.isStronglyProgressive_of_isRightContinuous hrc
  have hmeas_n (n : ℕ) :
      Measurable[mΩ] (stoppedSupENNReal X (fun ω ↦ min (τ ω) (n : ℝ≥0))) := by
    have hτn := hτ.min_const (n : ℝ≥0)
    have hm : Measurable[mΩ] (stoppedValue X (fun ω ↦ min (τ ω) (n : ℝ≥0))) :=
      (measurable_stoppedValue hprog hτn).mono (hτn.measurableSpace_le) le_rfl
    have heq_n : stoppedSupENNReal X (fun ω ↦ min (τ ω) (n : ℝ≥0)) =
        fun ω ↦ ENNReal.ofReal (stoppedValue X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω) :=
      funext (stoppedSupENNReal_min_coe X τ n)
    rw [heq_n]
    exact hm.ennreal_ofReal
  have heq : stoppedSupENNReal X τ =
      fun ω ↦ ⨆ n : ℕ, stoppedSupENNReal X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω := by
    ext ω
    have hmon_ω : Monotone (fun n : ℕ ↦ stoppedSupENNReal X (fun ω' ↦ min (τ ω') (n : ℝ≥0)) ω) :=
      fun m k hmk ↦ stoppedSupENNReal_mono hmono
        (fun ω' ↦ min_le_min_left _ (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmk))) ω
    exact (iSup_eq_of_tendsto hmon_ω (tendsto_stoppedSupENNReal_min_nat hmono τ ω)).symm
  rw [heq]
  exact Measurable.iSup hmeas_n

end StoppedSupENNReal

/-! ### 2. Pathwise Stieltjes power and convex change-of-variables inequalities -/

section StieltjesInequalities

/-- Package a monotone càdlàg path `f : ℝ≥0 → ℝ` as a `StieltjesFunction ℝ≥0`. -/
def stieltjesOfCadlagMono (f : ℝ≥0 → ℝ) (hmono : Monotone f) (hcad : IsCadlag f) :
    StieltjesFunction ℝ≥0 where
  toFun := f
  mono' := hmono
  right_continuous' x := continuousWithinAt_Ioi_iff_Ici.mp (hcad.isRightContinuous x)

/-- Definitional unfolding of `MeasureTheory.stieltjesOfCadlagMono`. -/
theorem stieltjesOfCadlagMono_def (f : ℝ≥0 → ℝ) (hmono : Monotone f) (hcad : IsCadlag f) :
    (stieltjesOfCadlagMono f hmono hcad : ℝ≥0 → ℝ) = f := by
  unfold stieltjesOfCadlagMono; rfl

/-- Pointwise evaluation of `MeasureTheory.stieltjesOfCadlagMono`. -/
@[simp, grind =]
theorem stieltjesOfCadlagMono_apply (f : ℝ≥0 → ℝ) (hmono : Monotone f) (hcad : IsCadlag f)
    (t : ℝ≥0) :
    stieltjesOfCadlagMono f hmono hcad t = f t := by
  unfold stieltjesOfCadlagMono; rfl

/-- Measure of `(a, b]` under `stieltjesOfCadlagMono f hmono hcad`. -/
theorem stieltjesOfCadlagMono_measure_Ioc (f : ℝ≥0 → ℝ) (hmono : Monotone f) (hcad : IsCadlag f)
    (a b : ℝ≥0) :
    (stieltjesOfCadlagMono f hmono hcad).measure (Set.Ioc a b) = ENNReal.ofReal (f b - f a) := by
  rw [(stieltjesOfCadlagMono f hmono hcad).measure_Ioc a b]
  simp only [stieltjesOfCadlagMono_apply]

/-- **General right-endpoint Riemann–Stieltjes secant upper bound**: if `m : StieltjesFunction ℝ≥0`
satisfies `m 0 = 0`, `φ : ℝ → ℝ` is monotone and continuous on `[0, ∞)` with `φ x ≥ 0` for
`x ≥ 0`, and `Φ : ℝ → ℝ` satisfies `Φ b - Φ a ≤ φ b * (b - a)` for all `0 ≤ a ≤ b`, then
`ENNReal.ofReal (Φ (m T) - Φ (m 0)) ≤ ∫⁻ s in Ioc 0 T, ENNReal.ofReal (φ (m s)) ∂m.measure`. -/
theorem stieltjes_secant_sub_le_lintegral (m : StieltjesFunction ℝ≥0) (hm0 : m 0 = 0)
    {Φ φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hφ_nn : ∀ x ≥ 0, 0 ≤ φ x)
    (hsec : ∀ a b, 0 ≤ a → a ≤ b → Φ b - Φ a ≤ φ b * (b - a)) (T : ℝ≥0) :
    ENNReal.ofReal (Φ (m T) - Φ (m 0)) ≤
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (φ (m s)) ∂m.measure := by
  have hm_nn (s : ℝ≥0) : 0 ≤ m s := hm0 ▸ m.mono bot_le
  rcases eq_or_ne T 0 with rfl | hT0
  · simp
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  let t (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * T / (2 : ℝ≥0) ^ n
  have ht_mono (n : ℕ) : Monotone (t n) := fun i j hij ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) bot_le) bot_le
  have ht_zero (n : ℕ) : t n 0 = 0 := by simp [t]
  have ht_last (n : ℕ) : t n (2 ^ n) = T := by
    dsimp [t]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  have ht_le_T (n : ℕ) {k : ℕ} (hk : k ≤ 2 ^ n) : t n k ≤ T :=
    ht_last n ▸ ht_mono n hk
  have hex_cell (n : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
      ∃ k ∈ Finset.range (2 ^ n), s ∈ Set.Ioc (t n k) (t n (k + 1)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs.1
    have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hs.2
    let x : ℝ := (s : ℝ) / (T : ℝ) * (2 : ℝ) ^ n
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ (2 : ℝ) ^ n := by
      dsimp [x]
      calc (s : ℝ) / (T : ℝ) * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right ((div_le_one hT_pos).mpr hs_le) (by positivity)
        _ = (2 : ℝ) ^ n := one_mul _
    let c : ℕ := Nat.ceil x
    have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
    have hc_le : c ≤ 2 ^ n := Nat.ceil_le.mpr (by exact_mod_cast hx_le)
    refine ⟨c - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe]; dsimp [t]
      push_cast; rw [NNReal.coe_sub (Nat.one_le_cast.mpr hc_pos), NNReal.coe_one,
        div_lt_iff₀ (by positivity)]
      have hsub_lt : (c : ℝ) - 1 < x := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hx_pos.le)
      have hmul := mul_lt_mul_of_pos_right hsub_lt hT_pos
      dsimp [x] at hmul
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hT_pos.ne'] at hmul
    · rw [← NNReal.coe_le_coe]; dsimp [t]
      rw [Nat.sub_add_cancel hc_pos]; push_cast
      rw [le_div_iff₀ (by positivity)]
      have hle_c : x ≤ (c : ℝ) := Nat.le_ceil x
      have hmul := mul_le_mul_of_nonneg_right hle_c hT_pos.le
      dsimp [x] at hmul
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hT_pos.ne'] at hmul
  let g (n : ℕ) (s : ℝ≥0) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n), (Set.Ioc (t n k) (t n (k + 1))).indicator
      (fun _ ↦ φ (m (t n (k + 1)))) s
  have hg_meas (n : ℕ) : Measurable (g n) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ioc
  have hg_cell_eq (n : ℕ) {k0 : ℕ} (hk0_mem : k0 ∈ Finset.range (2 ^ n)) {s : ℝ≥0}
      (hs_k0 : s ∈ Set.Ioc (t n k0) (t n (k0 + 1))) :
      g n s = φ (m (t n (k0 + 1))) := by
    dsimp [g]
    rw [Finset.sum_eq_single k0]
    · exact Set.indicator_of_mem hs_k0 _
    · intro k _ hne
      refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
      have hlt1 : k < k0 + 1 := by
        by_contra! hle
        exact not_lt_of_ge (ht_mono n hle) (hmem.1.trans_le hs_k0.2)
      have hlt2 : k0 < k + 1 := by
        by_contra! hle
        exact not_lt_of_ge (ht_mono n hle) (hs_k0.1.trans_le hmem.2)
      omega
    · intro hnot; exact False.elim (hnot hk0_mem)
  have hg_le_bound (n : ℕ) (s : ℝ≥0) : g n s ≤ φ (m T) := by
    by_cases hs : s ∈ Set.Ioc 0 T
    · obtain ⟨k0, hk0_mem, hs_k0⟩ := hex_cell n hs
      rw [hg_cell_eq n hk0_mem hs_k0]
      exact hφ_mono (hm_nn _) (hm_nn _) (m.mono (ht_le_T n (Finset.mem_range.mp hk0_mem)))
    · have hzero : g n s = 0 := Finset.sum_eq_zero fun k hk ↦ by
        refine Set.indicator_of_notMem (fun hmem ↦ hs ⟨?_, ?_⟩) _
        · exact (ht_zero n ▸ ht_mono n (Nat.zero_le k)).trans_lt hmem.1
        · exact hmem.2.trans (ht_le_T n (Finset.mem_range.mp hk))
      rw [hzero]; exact hφ_nn _ (hm_nn T)
  have hstep_le (n : ℕ) : ENNReal.ofReal (Φ (m T) - Φ (m 0)) ≤
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (g n s) ∂m.measure := by
    have htel : Φ (m T) - Φ (m 0) =
        ∑ k ∈ Finset.range (2 ^ n), (Φ (m (t n (k + 1))) - Φ (m (t n k))) := by
      rw [Finset.sum_range_sub (fun k ↦ Φ (m (t n k))) (2 ^ n), ht_last, ht_zero]
    have hsum_le : Φ (m T) - Φ (m 0) ≤
        ∑ k ∈ Finset.range (2 ^ n), φ (m (t n (k + 1))) * (m (t n (k + 1)) - m (t n k)) := by
      rw [htel]
      exact Finset.sum_le_sum fun k _ ↦
        hsec _ _ (hm_nn _) (m.mono (ht_mono n (Nat.le_succ k)))
    have hint_eq : ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (g n s) ∂m.measure =
        ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ n),
          φ (m (t n (k + 1))) * (m (t n (k + 1)) - m (t n k))) := by
      have hg_ofReal (s : ℝ≥0) : ENNReal.ofReal (g n s) =
          ∑ k ∈ Finset.range (2 ^ n), (Set.Ioc (t n k) (t n (k + 1))).indicator
            (fun _ ↦ ENNReal.ofReal (φ (m (t n (k + 1))))) s := by
        dsimp [g]
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          Set.indicator_nonneg (fun _ _ ↦ hφ_nn _ (hm_nn _)) _]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hmem : s ∈ Set.Ioc (t n k) (t n (k + 1)) <;> simp [hmem]
      have hfin_sum : ∫⁻ s in Set.Ioc 0 T,
          (∑ k ∈ Finset.range (2 ^ n), (Set.Ioc (t n k) (t n (k + 1))).indicator
            (fun _ ↦ ENNReal.ofReal (φ (m (t n (k + 1))))) s) ∂m.measure =
          ∑ k ∈ Finset.range (2 ^ n), ∫⁻ s in Set.Ioc 0 T,
            (Set.Ioc (t n k) (t n (k + 1))).indicator
              (fun _ ↦ ENNReal.ofReal (φ (m (t n (k + 1))))) s ∂m.measure := by
        induction Finset.range (2 ^ n) using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc) _, ih]
      simp_rw [hg_ofReal]
      rw [hfin_sum,
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          mul_nonneg (hφ_nn _ (hm_nn _)) (sub_nonneg.mpr (m.mono (ht_mono n (Nat.le_succ k))))]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
        Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (ht_zero n ▸ ht_mono n (Nat.zero_le k))
          (ht_le_T n (Finset.mem_range.mp hk))),
        m.measure_Ioc, ← ENNReal.ofReal_mul (hφ_nn _ (hm_nn _))]
    rw [hint_eq]
    exact ENNReal.ofReal_le_ofReal hsum_le
  have htend (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      Tendsto (fun n ↦ ENNReal.ofReal (g n s)) atTop (𝓝 (ENNReal.ofReal (φ (m s)))) := by
    refine ENNReal.tendsto_ofReal ?_
    choose k0 hk0_mem hs_k0 using fun n ↦ hex_cell n hs
    have hge_eq : (fun n ↦ g n s) = fun n ↦ φ (m (t n (k0 n + 1))) :=
      funext fun n ↦ hg_cell_eq n (hk0_mem n) (hs_k0 n)
    rw [hge_eq]
    refine (hφ_cont (m s) (hm_nn s)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ hm_nn _⟩)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (m.right_continuous s) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdiff_lt : dist (t n (k0 n + 1)) s < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hs_k0 n).2))]
      have hstep_sub : (t n (k0 n + 1) : ℝ) - (t n (k0 n) : ℝ) = (T : ℝ) / (2 : ℝ) ^ n := by
        dsimp [t]; push_cast; ring
      have h2n : (T : ℝ) / δ < (2 : ℝ) ^ n :=
        hN.trans_le ((Nat.cast_le.mpr hn).trans (by exact_mod_cast Nat.lt_two_pow_self.le))
      have hsub_le : (t n (k0 n + 1) : ℝ) - (s : ℝ) ≤ (T : ℝ) / (2 : ℝ) ^ n := by
        linarith [NNReal.coe_lt_coe.mpr (hs_k0 n).1]
      exact hsub_le.trans_lt ((div_lt_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h2n))
    exact hδ (NNReal.coe_le_coe.mpr (hs_k0 n).2) hdiff_lt
  have hfin_meas : IsFiniteMeasure (m.measure.restrict (Set.Ioc 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, m.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hdct := tendsto_lintegral_of_dominated_convergence
    (μ := m.measure.restrict (Set.Ioc 0 T))
    (fun _ ↦ ENNReal.ofReal (φ (m T)))
    (fun n ↦ (hg_meas n).ennreal_ofReal)
    (fun n ↦ Eventually.of_forall fun s ↦ ENNReal.ofReal_le_ofReal (hg_le_bound n s))
    (by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top (m.measure.restrict (Set.Ioc 0 T)) _))
    (ae_restrict_of_forall_mem measurableSet_Ioc htend)
  exact ge_of_tendsto' hdct hstep_le

/-- **Pathwise Stieltjes power bound**: for any `m : StieltjesFunction ℝ≥0` with `m 0 = 0`, any
exponent `p ≥ 1`, and any `T : ℝ≥0`,
`ENNReal.ofReal (m T ^ p) ≤ ∫⁻ s in Ioc 0 T, ENNReal.ofReal (p * m s ^ (p - 1)) ∂m.measure`. -/
theorem stieltjes_rpow_le_lintegral_rpow_sub_one (m : StieltjesFunction ℝ≥0) (hm0 : m 0 = 0)
    {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) :
    ENNReal.ofReal (m T ^ p) ≤
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (p * m s ^ (p - 1)) ∂m.measure := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hsub0 : m T ^ p - m 0 ^ p = m T ^ p := by rw [hm0, Real.zero_rpow hp0.ne', sub_zero]
  rw [← hsub0]
  refine stieltjes_secant_sub_le_lintegral m hm0 (Φ := fun x ↦ x ^ p)
    (fun a ha b _ hab ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hp1) hp0.le)
    ((continuous_const.mul (Real.continuous_rpow_const hp1)).continuousOn)
    (fun x hx ↦ mul_nonneg hp0.le (Real.rpow_nonneg hx _))
    (fun a b ha hab ↦ ?_) T
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (f := fun x : ℝ ↦ x ^ p)
    (f' := fun x : ℝ ↦ p * x ^ (p - 1)) hlt
    (fun x hx ↦ (Real.continuous_rpow_const hp0.le).continuousWithinAt)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt hx.1).ne'))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξ
  rw [← hξ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.trans hξ_mem.1.le) hξ_mem.2.le hp1) hp0.le)
    (sub_nonneg.mpr hab)

/-- **Pathwise Stieltjes convex `C^1` bound**: if `m : StieltjesFunction ℝ≥0` has `m 0 = 0`,
`F : ℝ → ℝ` is differentiable on `[0, ∞)` with continuous nondecreasing derivative `f` satisfying
`f x ≥ 0` on `[0, ∞)` and `F 0 = 0`, then
`ENNReal.ofReal (F (m T)) ≤ ∫⁻ s in Ioc 0 T, ENNReal.ofReal (f (m s)) ∂m.measure`. -/
theorem stieltjes_convex_c1_le_lintegral (m : StieltjesFunction ℝ≥0) (hm0 : m 0 = 0)
    {F f : ℝ → ℝ} (hF0 : F 0 = 0)
    (hderiv : ∀ x ≥ 0, HasDerivWithinAt F (f x) (Set.Ici 0) x)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (T : ℝ≥0) :
    ENNReal.ofReal (F (m T)) ≤
      ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (f (m s)) ∂m.measure := by
  have hsub0 : F (m T) - F (m 0) = F (m T) := by rw [hm0, hF0, sub_zero]
  rw [← hsub0]
  refine stieltjes_secant_sub_le_lintegral m hm0 hf_mono hf_cont hf_nn (fun a b ha hab ↦ ?_) T
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont_ab : ContinuousOn F (Set.Icc a b) := fun x hx ↦
    (hderiv x (ha.trans hx.1)).continuousWithinAt.mono (fun y hy ↦ ha.trans hy.1)
  have hdiff_ab : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x := fun x hx ↦
    (hderiv x (ha.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hx.1))
  obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope F f hlt hcont_ab hdiff_ab
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hξ
  rw [← hξ]
  exact mul_le_mul_of_nonneg_right
    (hf_mono (ha.trans hξ_mem.1.le) (ha.trans hab) hξ_mem.2.le) (sub_nonneg.mpr hab)

end StieltjesInequalities

end MeasureTheory

end
