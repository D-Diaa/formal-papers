module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal
import PaperLib.Analysis.MetricMeasure.DoublingMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Interval Muckenhoupt Weights, Periodic Reflection, and Weighted Fractional Integrals

This module characterizes Muckenhoupt $A_p(a, b)$ weights on bounded open intervals via subinterval
averages, constructs even periodic reflection extensions from $A_p(0, T)$ to $A_p(\mathbb{R})$,
establishes pointwise domination of left-sided Riemann–Liouville fractional integrals on $(0, T)$ by
the uncentered Hardy–Littlewood maximal operator, deduces quantitative weighted $L^p(0, T; w)$
bounds for Riemann–Liouville fractional integrals for every $w \in A_p(0, T)$ ($1 < p < \infty$),
and verifies the $A_p(0, T)$ membership of logarithmic-power and two-endpoint Jacobi weights.

## Main declarations

* `MeasureTheory.muckenhouptConst_restrict_Ioo_eq_iSup`: subinterval supremum characterization of
  the Muckenhoupt $A_p(a, b)$ characteristic on $(a, b)$.
* `MeasureTheory.exists_isMuckenhouptWeight_volume_of_restrict_Ioo`: even periodic reflection
  extension of an $A_p(0, T)$ weight to a global $A_p(\mathbb{R})$ weight.
* `MeasureTheory.enorm_riemannLiouvilleIntegral_le_uncenteredMaximalFunction`,
  `MeasureTheory.norm_riemannLiouvilleIntegral_le_uncenteredMaximalFunction`: pointwise domination
  of left-sided Riemann–Liouville fractional integrals on $(0, T)$ by the uncentered
  Hardy–Littlewood maximal function.
* `MeasureTheory.lintegral_rpow_riemannLiouvilleIntegral_withDensity_le`: quantitative weighted
  $L^p(0, T; w)$ boundedness of the left-sided Riemann–Liouville fractional integral for
  $w \in A_p(0, T)$ ($1 < p < \infty$).
* `MeasureTheory.isMuckenhouptWeight_restrict_Ioo_logPower`,
  `MeasureTheory.isMuckenhouptWeight_restrict_Ioo_jacobi`: $A_p(0, T)$ membership of
  logarithmic-power weights $\log(\mathrm{e} T / t)^{-\mu}$ ($\mu > 0$) and Jacobi weights
  $t^\mu (T - t)^\gamma$ ($-1 < \mu, \gamma < p - 1$).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Interval Characterization of $A_p(a, b)$ -/

section IntervalAp

/-- On any bounded open interval `(a, b)`, the Muckenhoupt $A_p$ characteristic of `w` with
respect to `volume.restrict (Ioo a b)` equals the supremum of the $A_p$ average products over
all nonempty open subintervals `(c, d) ⊆ (a, b)`. -/
theorem muckenhouptConst_restrict_Ioo_eq_iSup {a b p : ℝ} (hab : a < b) (hp : 1 < p)
    (w : ℝ → ℝ≥0∞) :
    muckenhouptConst (volume.restrict (Ioo a b)) p w =
      ⨆ (c : ℝ) (d : ℝ) (_ : a ≤ c) (_ : c < d) (_ : d ≤ b),
        (⨍⁻ y in Ioo c d, w y) * (⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1)))) ^ (p - 1) := by
  have _ := hab
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [muckenhouptConst_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x r ↦ iSup_le fun _ ↦ ?_
    set c : ℝ := max a (x - r)
    set d : ℝ := min b (x + r)
    have hrest : (volume.restrict (Ioo a b)).restrict (ball x r) = volume.restrict (Ioo c d) := by
      rw [Measure.restrict_restrict measurableSet_ball, inter_comm, Real.ball_eq_Ioo,
        Ioo_inter_Ioo]
    rw [hrest]
    rcases lt_or_ge c d with hcd | hdc
    · exact le_iSup₂_of_le c d (le_iSup₂_of_le (le_max_left a (x - r)) hcd
        (le_iSup (fun _ : d ≤ b ↦
          (⨍⁻ y in Ioo c d, w y) * (⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1)))) ^ (p - 1))
          (min_le_left b (x + r))))
    · rw [Ioo_eq_empty_of_le hdc, Measure.restrict_empty, laverage_zero_measure,
        laverage_zero_measure, ENNReal.zero_rpow_of_pos hp1, zero_mul]
      exact zero_le
  · refine iSup₂_le fun c d ↦ iSup₂_le fun hac hcd ↦ iSup_le fun hdb ↦ ?_
    set x : ℝ := (c + d) / 2
    set r : ℝ := (d - c) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hcd)
    have hball : ball x r = Ioo c d := by
      rw [Real.ball_eq_Ioo]; congr 1 <;> dsimp [x, r] <;> ring
    have hrest : (volume.restrict (Ioo a b)).restrict (ball x r) = volume.restrict (Ioo c d) := by
      rw [Measure.restrict_restrict measurableSet_ball, inter_comm, hball,
        inter_eq_right.mpr (Ioo_subset_Ioo hac hdb)]
    rw [← hrest]
    exact le_iSup₂_of_le x r
      (le_iSup (fun _ : 0 < r ↦
        (⨍⁻ y in ball x r, w y ∂(volume.restrict (Ioo a b))) *
          (⨍⁻ y in ball x r, w y ^ (-(1 / (p - 1))) ∂(volume.restrict (Ioo a b))) ^ (p - 1)) hr)

end IntervalAp

/-! ### 2. Even Periodic Reflection Extension of $A_p(0, T)$ Weights -/

section PeriodicReflection

private noncomputable def foldInterval (T x : ℝ) : ℝ :=
  let k : ℤ := ⌊x / T⌋
  if Even k then x - (k : ℝ) * T else ((k : ℝ) + 1) * T - x

private lemma measurable_foldInterval (T : ℝ) : Measurable (foldInterval T) := by
  unfold foldInterval
  have hk : Measurable fun x : ℝ ↦ ⌊x / T⌋ := Int.measurable_floor.comp (measurable_id.div_const T)
  refine Measurable.ite (hk (MeasurableSet.of_discrete (s := {k : ℤ | Even k}))) ?_ ?_
  · exact measurable_id.sub ((measurable_from_top.comp hk).mul_const T)
  · exact (((measurable_from_top.comp hk).add measurable_const).mul_const T).sub measurable_id

private lemma foldInterval_eq_self_of_mem_Ioo {T x : ℝ} (hT : 0 < T) (hx : x ∈ Ioo 0 T) :
    foldInterval T x = x := by
  have hk : ⌊x / T⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx.1.le hT.le, (div_lt_one hT).mpr hx.2⟩
  simp [foldInterval, hk]

private lemma foldInterval_eq_sub_of_mem_block {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : Even k)
    {x : ℝ} (hx : x ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T)) :
    foldInterval T x = x - (k : ℝ) * T := by
  have hfl : ⌊x / T⌋ = k :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hT).mpr hx.1.le, (div_lt_iff₀ hT).mpr hx.2⟩
  simp [foldInterval, hfl, hk]

private lemma foldInterval_eq_sub_left_of_mem_block {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : ¬ Even k)
    {x : ℝ} (hx : x ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T)) :
    foldInterval T x = ((k : ℝ) + 1) * T - x := by
  have hfl : ⌊x / T⌋ = k :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hT).mpr hx.1.le, (div_lt_iff₀ hT).mpr hx.2⟩
  simp [foldInterval, hfl, hk]

private lemma setLIntegral_foldInterval_Ioo_even {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : Even k)
    {u v : ℝ} (hu : (k : ℝ) * T ≤ u) (hv : v ≤ ((k : ℝ) + 1) * T) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo u v, g (foldInterval T x) =
      ∫⁻ y in Ioo (u - (k : ℝ) * T) (v - (k : ℝ) * T), g y := by
  have hcongr : ∫⁻ x in Ioo u v, g (foldInterval T x) = ∫⁻ x in Ioo u v, g (x - (k : ℝ) * T) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [foldInterval_eq_sub_of_mem_block hT hk ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩]
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - (k : ℝ) * T) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right volume (-((k : ℝ) * T))
  have hpre :
      (fun x : ℝ ↦ x - (k : ℝ) * T) ⁻¹' Ioo (u - (k : ℝ) * T) (v - (k : ℝ) * T) = Ioo u v := by
    ext x; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hcongr, ← hpre]
  exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subRight _).measurableEmbedding g _

private lemma setLIntegral_foldInterval_Ioo_odd {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : ¬ Even k)
    {u v : ℝ} (hu : (k : ℝ) * T ≤ u) (hv : v ≤ ((k : ℝ) + 1) * T) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo u v, g (foldInterval T x) =
      ∫⁻ y in Ioo (((k : ℝ) + 1) * T - v) (((k : ℝ) + 1) * T - u), g y := by
  have hcongr :
      ∫⁻ x in Ioo u v, g (foldInterval T x) = ∫⁻ x in Ioo u v, g (((k : ℝ) + 1) * T - x) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [foldInterval_eq_sub_left_of_mem_block hT hk ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩]
  have hpre :
      (fun x : ℝ ↦ ((k : ℝ) + 1) * T - x) ⁻¹'
        Ioo (((k : ℝ) + 1) * T - v) (((k : ℝ) + 1) * T - u) = Ioo u v := by
    ext x; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hcongr, ← hpre]
  have hmp := Measure.measurePreserving_sub_left volume (((k : ℝ) + 1) * T)
  exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft _).measurableEmbedding g _

private lemma setLIntegral_foldInterval_block {T : ℝ} (hT : 0 < T) (k : ℤ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T), g (foldInterval T x) =
      ∫⁻ y in Ioo 0 T, g y := by
  by_cases hk : Even k
  · rw [setLIntegral_foldInterval_Ioo_even hT hk le_rfl le_rfl g, sub_self, add_mul, one_mul,
      add_sub_cancel_left]
  · rw [setLIntegral_foldInterval_Ioo_odd hT hk le_rfl le_rfl g, sub_self, add_mul, one_mul,
      add_sub_cancel_left]

private lemma setLIntegral_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a c, F x = (∫⁻ x in Ioo a b, F x) + (∫⁻ x in Ioo b c, F x) := by
  have hunion : (Ioo a b ∪ Ioo b c : Set ℝ) =ᵐ[volume] Ioo a c := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x hxb
    have hne : x ≠ b := hxb
    simp only [mem_union, mem_Ioo]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_le hbc⟩
      · exact ⟨hab.trans_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, h2⟩
  have hdisj : Disjoint (Ioo a b) (Ioo b c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h1.2 h2.1.not_gt
  rw [← Measure.restrict_congr_set hunion, lintegral_union measurableSet_Ioo hdisj]

private lemma setLIntegral_foldInterval_block_range {T : ℝ} (hT : 0 < T) (k₀ : ℤ) (m : ℕ)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo ((k₀ : ℝ) * T) (((k₀ : ℝ) + (m : ℝ)) * T), g (foldInterval T x) =
      (m : ℝ≥0∞) * ∫⁻ y in Ioo 0 T, g y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (k₀ : ℝ) * T ≤ ((k₀ : ℝ) + (m : ℝ)) * T := by
      nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have h2 : ((k₀ : ℝ) + (m : ℝ)) * T ≤ ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T := by
      push_cast; nlinarith
    have heq1 : ((k₀ : ℝ) + (m : ℝ)) * T = ((k₀ + (m : ℤ) : ℤ) : ℝ) * T := by push_cast; ring
    have heq2 :
        ((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T = (((k₀ + (m : ℤ) : ℤ) : ℝ) + 1) * T := by
      push_cast; ring
    have hstep :
        ∫⁻ x in Ioo (((k₀ : ℝ) + (m : ℝ)) * T) (((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T),
          g (foldInterval T x) = ∫⁻ y in Ioo 0 T, g y := by
      rw [heq1, heq2]; exact setLIntegral_foldInterval_block hT (k₀ + (m : ℤ)) g
    calc ∫⁻ x in Ioo ((k₀ : ℝ) * T) (((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T), g (foldInterval T x)
      _ = (∫⁻ x in Ioo ((k₀ : ℝ) * T) (((k₀ : ℝ) + (m : ℝ)) * T), g (foldInterval T x)) +
            (∫⁻ x in Ioo (((k₀ : ℝ) + (m : ℝ)) * T) (((k₀ : ℝ) + ((m + 1 : ℕ) : ℝ)) * T),
              g (foldInterval T x)) := setLIntegral_Ioo_split h1 h2 _
      _ = (m : ℝ≥0∞) * (∫⁻ y in Ioo 0 T, g y) + ∫⁻ y in Ioo 0 T, g y :=
          congrArg₂ (· + ·) ih hstep
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in Ioo 0 T, g y := by
          rw [Nat.cast_succ, add_mul, one_mul]

private lemma setLIntegral_mul_rpow_le_of_setLAverage {s : Set ℝ} (hs₀ : 0 < volume s)
    (hs_top : volume s ≠ ∞) {p : ℝ} (hp : 1 < p) {f g : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (h : (⨍⁻ y in s, f y) * (⨍⁻ y in s, g y) ^ (p - 1) ≤ K) :
    (∫⁻ y in s, f y) * (∫⁻ y in s, g y) ^ (p - 1) ≤ K * (volume s) ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul] at h
  have hpow : volume s * (volume s) ^ (p - 1) = (volume s) ^ p := by
    have h1 := (ENNReal.rpow_add (x := volume s) 1 (p - 1) hs₀.ne' hs_top).symm
    rwa [ENNReal.rpow_one, add_sub_cancel] at h1
  calc (∫⁻ y in s, f y) * (∫⁻ y in s, g y) ^ (p - 1)
    _ = (((volume s)⁻¹ * volume s) * (((volume s) ^ (p - 1))⁻¹ * (volume s) ^ (p - 1))) *
          ((∫⁻ y in s, f y) * (∫⁻ y in s, g y) ^ (p - 1)) := by
        rw [ENNReal.inv_mul_cancel hs₀.ne' hs_top,
          ENNReal.inv_mul_cancel (ENNReal.rpow_pos hs₀ hs_top).ne'
            (ENNReal.rpow_ne_top_of_nonneg hp1.le hs_top), one_mul, one_mul]
    _ = (((volume s)⁻¹ * ∫⁻ y in s, f y) *
          (((volume s) ^ (p - 1))⁻¹ * (∫⁻ y in s, g y) ^ (p - 1))) *
          (volume s * (volume s) ^ (p - 1)) := by ring
    _ ≤ K * (volume s) ^ p := by rw [hpow]; exact mul_le_mul_left h _

private lemma setLAverage_mul_rpow_le_of_setLIntegral {s : Set ℝ} (hs₀ : 0 < volume s)
    (hs_top : volume s ≠ ∞) {p : ℝ} (hp : 1 < p) {f g : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (h : (∫⁻ y in s, f y) * (∫⁻ y in s, g y) ^ (p - 1) ≤ M * (volume s) ^ p) :
    (⨍⁻ y in s, f y) * (⨍⁻ y in s, g y) ^ (p - 1) ≤ M := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [setLAverage_eq, setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ hp1.le,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  have hpow : volume s * (volume s) ^ (p - 1) = (volume s) ^ p := by
    have h1 := (ENNReal.rpow_add (x := volume s) 1 (p - 1) hs₀.ne' hs_top).symm
    rwa [ENNReal.rpow_one, add_sub_cancel] at h1
  calc ((volume s)⁻¹ * ∫⁻ y in s, f y) * (((volume s) ^ (p - 1))⁻¹ * (∫⁻ y in s, g y) ^ (p - 1))
    _ = ((volume s)⁻¹ * ((volume s) ^ (p - 1))⁻¹) *
          ((∫⁻ y in s, f y) * (∫⁻ y in s, g y) ^ (p - 1)) := by ring
    _ ≤ ((volume s)⁻¹ * ((volume s) ^ (p - 1))⁻¹) * (M * (volume s) ^ p) := by gcongr
    _ = M * (((volume s)⁻¹ * volume s) * (((volume s) ^ (p - 1))⁻¹ * (volume s) ^ (p - 1))) := by
        rw [← hpow]; ring
    _ = M := by
        rw [ENNReal.inv_mul_cancel hs₀.ne' hs_top,
          ENNReal.inv_mul_cancel (ENNReal.rpow_pos hs₀ hs_top).ne'
            (ENNReal.rpow_ne_top_of_nonneg hp1.le hs_top), mul_one, mul_one]

private lemma setLIntegral_foldInterval_two_blocks_bound {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    (g₁ g₂ : ℝ → ℝ≥0∞) {K : ℝ≥0∞}
    (hK : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ T →
      (⨍⁻ y in Ioo c d, g₁ y) * (⨍⁻ y in Ioo c d, g₂ y) ^ (p - 1) ≤ K)
    (k₀ : ℤ) {c r : ℝ} (hr : 0 < r) (hlo : (k₀ : ℝ) * T ≤ c - r)
    (hhi : c + r ≤ ((k₀ : ℝ) + 2) * T) :
    (⨍⁻ x in ball c r, g₁ (foldInterval T x)) *
      (⨍⁻ x in ball c r, g₂ (foldInterval T x)) ^ (p - 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p) * K := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let m₀ : ℝ := ((k₀ : ℝ) + 1) * T
  have hpiece :
      ∃ c₀ d₀ c₁ d₁ : ℝ, 0 ≤ c₀ ∧ c₀ ≤ d₀ ∧ d₀ ≤ T ∧ 0 ≤ c₁ ∧ c₁ ≤ d₁ ∧ d₁ ≤ T ∧
        (Ioo c₀ d₀ ⊆ Ioo c₁ d₁ ∨ Ioo c₁ d₁ ⊆ Ioo c₀ d₀) ∧
        d₀ - c₀ ≤ 2 * r ∧ d₁ - c₁ ≤ 2 * r ∧
        ∀ g : ℝ → ℝ≥0∞,
          ∫⁻ x in ball c r, g (foldInterval T x) =
            (∫⁻ y in Ioo c₀ d₀, g y) + (∫⁻ y in Ioo c₁ d₁, g y) := by
    rcases le_or_gt (c + r) m₀ with hle | hgt
    · by_cases hk : Even k₀
      · refine ⟨c - r - (k₀ : ℝ) * T, c + r - (k₀ : ℝ) * T, 0, 0,
          by linarith, by linarith, by dsimp [m₀] at hle; linarith, le_rfl, le_rfl, hT.le,
          Or.inr (by rw [Ioo_self]; exact empty_subset _), by linarith, by linarith, fun g ↦ ?_⟩
        rw [Real.ball_eq_Ioo, Ioo_self, Measure.restrict_empty, lintegral_zero_measure, add_zero]
        exact setLIntegral_foldInterval_Ioo_even hT hk hlo hle g
      · refine ⟨((k₀ : ℝ) + 1) * T - (c + r), ((k₀ : ℝ) + 1) * T - (c - r), 0, 0,
          by dsimp [m₀] at hle; linarith, by linarith, by linarith, le_rfl, le_rfl, hT.le,
          Or.inr (by rw [Ioo_self]; exact empty_subset _), by linarith, by linarith, fun g ↦ ?_⟩
        rw [Real.ball_eq_Ioo, Ioo_self, Measure.restrict_empty, lintegral_zero_measure, add_zero]
        exact setLIntegral_foldInterval_Ioo_odd hT hk hlo hle g
    · rcases le_or_gt m₀ (c - r) with hle2 | hgt2
      · have hlo' : ((k₀ + 1 : ℤ) : ℝ) * T ≤ c - r := by dsimp [m₀] at hle2; push_cast; linarith
        have hhi' : c + r ≤ (((k₀ + 1 : ℤ) : ℝ) + 1) * T := by push_cast; linarith
        by_cases hk : Even k₀
        · have hk1 : ¬ Even (k₀ + 1) := by simpa [Int.even_add_one] using hk
          refine ⟨0, 0, (((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c + r),
            (((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c - r),
            le_rfl, le_rfl, hT.le, by linarith, by linarith, by linarith,
            Or.inl (by rw [Ioo_self]; exact empty_subset _), by linarith, by linarith, fun g ↦ ?_⟩
          rw [Real.ball_eq_Ioo, Ioo_self, Measure.restrict_empty, lintegral_zero_measure, zero_add]
          exact setLIntegral_foldInterval_Ioo_odd hT hk1 hlo' hhi' g
        · have hk1 : Even (k₀ + 1) := by simpa [Int.even_add_one] using hk
          refine ⟨0, 0, c - r - ((k₀ + 1 : ℤ) : ℝ) * T, c + r - ((k₀ + 1 : ℤ) : ℝ) * T,
            le_rfl, le_rfl, hT.le, by linarith, by linarith, by linarith,
            Or.inl (by rw [Ioo_self]; exact empty_subset _), by linarith, by linarith, fun g ↦ ?_⟩
          rw [Real.ball_eq_Ioo, Ioo_self, Measure.restrict_empty, lintegral_zero_measure, zero_add]
          exact setLIntegral_foldInterval_Ioo_even hT hk1 hlo' hhi' g
      · have hlo' : ((k₀ + 1 : ℤ) : ℝ) * T ≤ ((k₀ : ℝ) + 1) * T := by push_cast; linarith
        have hhi' : c + r ≤ (((k₀ + 1 : ℤ) : ℝ) + 1) * T := by push_cast; linarith
        by_cases hk : Even k₀
        · have hk1 : ¬ Even (k₀ + 1) := by simpa [Int.even_add_one] using hk
          have hsub :
              Ioo (c - r - (k₀ : ℝ) * T) T ⊆ Ioo ((((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c + r)) T ∨
              Ioo ((((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c + r)) T ⊆ Ioo (c - r - (k₀ : ℝ) * T) T := by
            rcases le_or_gt ((((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c + r)) (c - r - (k₀ : ℝ) * T) with
              h1 | h2
            · exact Or.inl (Ioo_subset_Ioo_left h1)
            · exact Or.inr (Ioo_subset_Ioo_left h2.le)
          refine ⟨c - r - (k₀ : ℝ) * T, T, (((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c + r), T,
            by linarith, by dsimp [m₀] at hgt2; linarith, le_rfl, by linarith,
            by dsimp [m₀] at hgt; linarith, le_rfl, hsub,
            by dsimp [m₀] at hgt2; linarith, by dsimp [m₀] at hgt; push_cast; linarith, fun g ↦ ?_⟩
          have hL :
              ∫⁻ x in Ioo (c - r) (((k₀ : ℝ) + 1) * T), g (foldInterval T x) =
                ∫⁻ y in Ioo (c - r - (k₀ : ℝ) * T) T, g y := by
            rw [setLIntegral_foldInterval_Ioo_even hT hk hlo le_rfl g,
              show ((k₀ : ℝ) + 1) * T - (k₀ : ℝ) * T = T by ring]
          have hR :
              ∫⁻ x in Ioo (((k₀ : ℝ) + 1) * T) (c + r), g (foldInterval T x) =
                ∫⁻ y in Ioo ((((k₀ + 1 : ℤ) : ℝ) + 1) * T - (c + r)) T, g y := by
            rw [setLIntegral_foldInterval_Ioo_odd hT hk1 hlo' hhi' g,
              show (((k₀ + 1 : ℤ) : ℝ) + 1) * T - ((k₀ : ℝ) + 1) * T = T by push_cast; ring]
          rw [Real.ball_eq_Ioo, setLIntegral_Ioo_split hgt2.le hgt.le]
          dsimp [m₀]
          exact congrArg₂ (· + ·) hL hR
        · have hk1 : Even (k₀ + 1) := by simpa [Int.even_add_one] using hk
          have hsub :
              Ioo 0 (((k₀ : ℝ) + 1) * T - (c - r)) ⊆ Ioo 0 (c + r - ((k₀ + 1 : ℤ) : ℝ) * T) ∨
              Ioo 0 (c + r - ((k₀ + 1 : ℤ) : ℝ) * T) ⊆ Ioo 0 (((k₀ : ℝ) + 1) * T - (c - r)) := by
            rcases le_or_gt (((k₀ : ℝ) + 1) * T - (c - r)) (c + r - ((k₀ + 1 : ℤ) : ℝ) * T) with
              h1 | h2
            · exact Or.inl (Ioo_subset_Ioo_right h1)
            · exact Or.inr (Ioo_subset_Ioo_right h2.le)
          refine ⟨0, ((k₀ : ℝ) + 1) * T - (c - r), 0, c + r - ((k₀ + 1 : ℤ) : ℝ) * T,
            le_rfl, by dsimp [m₀] at hgt2; linarith, by linarith, le_rfl,
            by dsimp [m₀] at hgt; linarith, by linarith, hsub,
            by dsimp [m₀] at hgt2; linarith, by dsimp [m₀] at hgt; push_cast; linarith, fun g ↦ ?_⟩
          have hL :
              ∫⁻ x in Ioo (c - r) (((k₀ : ℝ) + 1) * T), g (foldInterval T x) =
                ∫⁻ y in Ioo 0 (((k₀ : ℝ) + 1) * T - (c - r)), g y := by
            rw [setLIntegral_foldInterval_Ioo_odd hT hk hlo le_rfl g, sub_self]
          have hR :
              ∫⁻ x in Ioo (((k₀ : ℝ) + 1) * T) (c + r), g (foldInterval T x) =
                ∫⁻ y in Ioo 0 (c + r - ((k₀ + 1 : ℤ) : ℝ) * T), g y := by
            rw [setLIntegral_foldInterval_Ioo_even hT hk1 hlo' hhi' g,
              show ((k₀ : ℝ) + 1) * T - ((k₀ + 1 : ℤ) : ℝ) * T = 0 by push_cast; ring]
          rw [Real.ball_eq_Ioo, setLIntegral_Ioo_split hgt2.le hgt.le]
          dsimp [m₀]
          exact congrArg₂ (· + ·) hL hR
  obtain ⟨c₀, d₀, c₁, d₁, hc₀, hcd₀, hd₀, hc₁, hcd₁, hd₁, hsub, hlen₀, hlen₁, hsum⟩ := hpiece
  have hex_dom : ∃ cs ds : ℝ, 0 ≤ cs ∧ cs ≤ ds ∧ ds ≤ T ∧ ds - cs ≤ 2 * r ∧
      ∀ g : ℝ → ℝ≥0∞, ∫⁻ x in ball c r, g (foldInterval T x) ≤ 2 * ∫⁻ y in Ioo cs ds, g y := by
    rcases hsub with h01 | h10
    · refine ⟨c₁, d₁, hc₁, hcd₁, hd₁, hlen₁, fun g ↦ ?_⟩
      have hle := lintegral_mono_set (μ := volume) (f := g) h01
      rw [hsum g, two_mul]
      exact add_le_add hle le_rfl
    · refine ⟨c₀, d₀, hc₀, hcd₀, hd₀, hlen₀, fun g ↦ ?_⟩
      have hle := lintegral_mono_set (μ := volume) (f := g) h10
      rw [hsum g, two_mul]
      exact add_le_add le_rfl hle
  obtain ⟨cs, ds, hcs, hcds, hds, hlen, hdom⟩ := hex_dom
  rcases eq_or_lt_of_le hcds with rfl | hlt
  · have hzero : ∫⁻ x in ball c r, g₁ (foldInterval T x) = 0 :=
      nonpos_iff_eq_zero.mp ((hdom g₁).trans (by simp))
    rw [setLAverage_eq, hzero, ENNReal.zero_div, zero_mul]
    exact zero_le
  · have hsub_pos : 0 < (volume : Measure ℝ) (Ioo cs ds) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
    have hsub_top : (volume : Measure ℝ) (Ioo cs ds) ≠ ∞ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hball_pos : 0 < (volume : Measure ℝ) (ball c r) := Metric.measure_ball_pos volume c hr
    have hball_top : (volume : Measure ℝ) (ball c r) ≠ ∞ := measure_ball_lt_top.ne
    have hsub_prod :=
      setLIntegral_mul_rpow_le_of_setLAverage hsub_pos hsub_top hp (hK cs ds hcs hlt hds)
    have h2p : (2 : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal ((2 : ℝ) ^ p) := by
      have h := (ENNReal.rpow_add (x := (2 : ℝ≥0∞)) 1 (p - 1) two_ne_zero ENNReal.ofNat_ne_top).symm
      rw [ENNReal.rpow_one, add_sub_cancel] at h
      rw [h, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
    have hvol_le : (volume : Measure ℝ) (Ioo cs ds) ^ p ≤ (volume : Measure ℝ) (ball c r) ^ p := by
      rw [Real.volume_Ioo, Real.volume_ball]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlen) hp_pos.le
    refine setLAverage_mul_rpow_le_of_setLIntegral hball_pos hball_top hp ?_
    calc (∫⁻ x in ball c r, g₁ (foldInterval T x)) *
          (∫⁻ x in ball c r, g₂ (foldInterval T x)) ^ (p - 1)
      _ ≤ (2 * ∫⁻ y in Ioo cs ds, g₁ y) * (2 * ∫⁻ y in Ioo cs ds, g₂ y) ^ (p - 1) := by
          gcongr
          · exact hdom g₁
          · exact hdom g₂
      _ = (2 * (2 : ℝ≥0∞) ^ (p - 1)) *
            ((∫⁻ y in Ioo cs ds, g₁ y) * (∫⁻ y in Ioo cs ds, g₂ y) ^ (p - 1)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]; ring
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (K * (volume : Measure ℝ) (Ioo cs ds) ^ p) := by
          rw [h2p]; exact mul_le_mul_right hsub_prod _
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ p) * K) * (volume : Measure ℝ) (ball c r) ^ p := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right hvol_le K) _

/-- Every Muckenhoupt $A_p(0, T)$ weight on a bounded open interval $(0, T)$ (`0 < T`, `1 < p`)
extends by even periodic reflection to a global Muckenhoupt $A_p(\mathbb{R})$ weight on `ℝ`. -/
theorem exists_isMuckenhouptWeight_volume_of_restrict_Ioo {T p : ℝ} (hT : 0 < T) (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw : IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p w) :
    ∃ wExt : ℝ → ℝ≥0∞, IsMuckenhouptWeight (volume : Measure ℝ) p wExt ∧ EqOn wExt w (Ioo 0 T) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let w₀ : ℝ → ℝ≥0∞ := hw.1.mk w
  have hw₀_meas : Measurable w₀ := hw.1.measurable_mk
  have hw₀_ae : w =ᵐ[volume.restrict (Ioo 0 T)] w₀ := hw.1.ae_eq_mk
  let wExt : ℝ → ℝ≥0∞ := fun x ↦ w (foldInterval T x)
  have heqOn : EqOn wExt w (Ioo 0 T) := fun x hx ↦ by
    dsimp [wExt]; rw [foldInterval_eq_self_of_mem_Ioo hT hx]
  let S : Set ℝ := {y ∈ Ioo 0 T | w y ≠ w₀ y ∨ ¬ (0 < w y ∧ w y < ∞)}
  have hS_null : volume S = 0 := by
    have hrest : (volume.restrict (Ioo 0 T)) S = 0 := by
      have hae1 : ∀ᵐ y ∂(volume.restrict (Ioo 0 T)), w y = w₀ y := hw₀_ae
      rw [ae_iff] at hae1
      have hwpos := hw.2.1
      rw [ae_iff] at hwpos
      exact measure_mono_null (fun _ hy ↦ hy.2) (measure_union_null hae1 hwpos)
    have hS_sub : S ⊆ Ioo 0 T := fun _ hy ↦ hy.1
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_eq_left.mpr hS_sub] at hrest
  let S₀ : Set ℝ := toMeasurable volume S
  have hS₀_meas : MeasurableSet S₀ := measurableSet_toMeasurable volume S
  have hS₀_null : volume S₀ = 0 := (measure_toMeasurable S).trans hS_null
  have hpre_null : ∀ k : ℤ,
      volume ((foldInterval T ⁻¹' S₀) ∩ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T)) = 0 := by
    intro k
    have hlint := setLIntegral_foldInterval_block hT k (S₀.indicator fun _ ↦ (1 : ℝ≥0∞))
    have hzero : ∫⁻ y in Ioo 0 T, S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 0 := by
      rw [setLIntegral_indicator hS₀_meas, setLIntegral_one]
      exact measure_mono_null inter_subset_left hS₀_null
    rw [hzero] at hlint
    have hpre_meas : MeasurableSet (foldInterval T ⁻¹' S₀) := measurable_foldInterval T hS₀_meas
    have hcomp : (fun x ↦ S₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) (foldInterval T x)) =
        (foldInterval T ⁻¹' S₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : foldInterval T x ∈ S₀ <;> simp [hx]
    rw [hcomp, setLIntegral_indicator hpre_meas, setLIntegral_one] at hlint
    exact hlint
  let B : Set ℝ := Set.range (fun k : ℤ ↦ (k : ℝ) * T)
  have hB_null : volume B = 0 := (Set.countable_range _).measure_zero volume
  have hae_good : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∉ B ∧ ∀ k : ℤ, x ∉ (foldInterval T ⁻¹' S₀) ∩ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) := by
    rw [eventually_and]
    exact ⟨compl_mem_ae_iff.mpr hB_null,
      ae_all_iff.mpr fun k ↦ compl_mem_ae_iff.mpr (hpre_null k)⟩
  have hae_ext : ∀ᵐ x ∂(volume : Measure ℝ),
      wExt x = w₀ (foldInterval T x) ∧ 0 < wExt x ∧ wExt x < ∞ := by
    filter_upwards [hae_good] with x ⟨hxB, hxS⟩
    let k : ℤ := ⌊x / T⌋
    have hle : (k : ℝ) * T ≤ x := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
    have hlt : x < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
    have hxblk : x ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) :=
      ⟨lt_of_le_of_ne hle fun h ↦ hxB ⟨k, h⟩, hlt⟩
    have hfold_mem : foldInterval T x ∈ Ioo 0 T := by
      by_cases hk : Even k
      · rw [foldInterval_eq_sub_of_mem_block hT hk hxblk]
        exact ⟨sub_pos.mpr hxblk.1, by linarith [hxblk.2]⟩
      · rw [foldInterval_eq_sub_left_of_mem_block hT hk hxblk]
        exact ⟨sub_pos.mpr hxblk.2, by linarith [hxblk.1]⟩
    have hnotS : foldInterval T x ∉ S := fun h ↦
      hxS k ⟨subset_toMeasurable volume S h, hxblk⟩
    have hcond : ¬ (w (foldInterval T x) ≠ w₀ (foldInterval T x) ∨
        ¬ (0 < w (foldInterval T x) ∧ w (foldInterval T x) < ∞)) :=
      fun h ↦ hnotS ⟨hfold_mem, h⟩
    push Not at hcond
    exact hcond
  have hwExt_congr : wExt =ᵐ[volume] fun x ↦ w₀ (foldInterval T x) :=
    hae_ext.mono fun _ h ↦ h.1
  have hwExt_meas : AEMeasurable wExt volume :=
    (hw₀_meas.comp (measurable_foldInterval T)).aemeasurable.congr hwExt_congr.symm
  have hwExt_pos : ∀ᵐ x ∂(volume : Measure ℝ), 0 < wExt x ∧ wExt x < ∞ :=
    hae_ext.mono fun _ h ↦ h.2
  let K : ℝ≥0∞ := muckenhouptConst (volume.restrict (Ioo 0 T)) p w₀
  have hK_lt : K < ∞ := by
    dsimp [K]; rw [← muckenhouptConst_congr_ae hw₀_ae]; exact hw.2.2
  have hK_sub : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ T →
      (⨍⁻ y in Ioo c d, w₀ y) * (⨍⁻ y in Ioo c d, w₀ y ^ (-(1 / (p - 1)))) ^ (p - 1) ≤ K := by
    intro c d hc hcd hd
    have heq := muckenhouptConst_restrict_Ioo_eq_iSup hT hp w₀
    dsimp [K]; rw [heq]
    exact le_iSup₂_of_le c d (le_iSup₂_of_le hc hcd
      (le_iSup (fun _ : d ≤ T ↦
        (⨍⁻ y in Ioo c d, w₀ y) * (⨍⁻ y in Ioo c d, w₀ y ^ (-(1 / (p - 1)))) ^ (p - 1)) hd))
  have hconst_le :
      muckenhouptConst (volume : Measure ℝ) p (fun x ↦ w₀ (foldInterval T x)) ≤
        ENNReal.ofReal ((6 : ℝ) ^ p) * K := by
    refine muckenhouptConst_le_iff.mpr fun c r hr ↦ ?_
    let k₀ : ℤ := ⌊(c - r) / T⌋
    have hk₀_le : (k₀ : ℝ) * T ≤ c - r := (le_div_iff₀ hT).mp (Int.floor_le ((c - r) / T))
    have hk₀_lt : c - r < ((k₀ : ℝ) + 1) * T :=
      (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((c - r) / T))
    rcases le_or_gt (2 * r) T with hsmall | hlarge
    · have hhi : c + r ≤ ((k₀ : ℝ) + 2) * T := by linarith
      have h2le6 : ENNReal.ofReal ((2 : ℝ) ^ p) ≤ ENNReal.ofReal ((6 : ℝ) ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by norm_num) hp_pos.le)
      exact (setLIntegral_foldInterval_two_blocks_bound hT hp w₀ (fun y ↦ w₀ y ^ (-(1 / (p - 1))))
        hK_sub k₀ hr hk₀_le hhi).trans (mul_le_mul_left h2le6 K)
    · let k₁ : ℤ := ⌊(c + r) / T⌋
      have hk₁_le : (k₁ : ℝ) * T ≤ c + r := (le_div_iff₀ hT).mp (Int.floor_le ((c + r) / T))
      have hk₁_lt : c + r < ((k₁ : ℝ) + 1) * T :=
        (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((c + r) / T))
      have hk_le : k₀ ≤ k₁ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hT.le)
      let m : ℕ := (k₁ - k₀ + 1).toNat
      have hm_cast : (m : ℤ) = k₁ - k₀ + 1 := Int.toNat_of_nonneg (by omega)
      have hm_eq : ((k₀ : ℝ) + (m : ℝ)) * T = ((k₁ : ℝ) + 1) * T := by
        have : (m : ℝ) = ((m : ℤ) : ℝ) := by norm_cast
        rw [this, hm_cast]; push_cast; ring
      have hm_bound : (m : ℝ) * T ≤ 6 * r := by nlinarith [hm_eq]
      have hcov : ball c r ⊆ Ioo ((k₀ : ℝ) * T) (((k₀ : ℝ) + (m : ℝ)) * T) := by
        rw [Real.ball_eq_Ioo, hm_eq]
        exact Ioo_subset_Ioo hk₀_le hk₁_lt.le
      have hIoo_pos : 0 < (volume : Measure ℝ) (Ioo 0 T) := by
        rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hT
      have hIoo_top : (volume : Measure ℝ) (Ioo 0 T) ≠ ∞ := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have hIoo_prod :=
        setLIntegral_mul_rpow_le_of_setLAverage hIoo_pos hIoo_top hp (hK_sub 0 T le_rfl hT le_rfl)
      have hmp : (m : ℝ≥0∞) * (m : ℝ≥0∞) ^ (p - 1) = (m : ℝ≥0∞) ^ p := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0]; simp [ENNReal.zero_rpow_of_pos hp_pos, ENNReal.zero_rpow_of_pos hp1]
        · have h := (ENNReal.rpow_add (x := (m : ℝ≥0∞)) 1 (p - 1) (Nat.cast_ne_zero.mpr hmpos.ne')
            (ENNReal.natCast_ne_top m)).symm
          rwa [ENNReal.rpow_one, add_sub_cancel] at h
      have hpow_le : ((m : ℝ≥0∞) * (volume : Measure ℝ) (Ioo 0 T)) ^ p ≤
          ENNReal.ofReal ((6 : ℝ) ^ p) * (volume : Measure ℝ) (ball c r) ^ p := by
        rw [Real.volume_Ioo, sub_zero, Real.volume_ball]
        have hmT_le : (m : ℝ≥0∞) * ENNReal.ofReal T ≤ ENNReal.ofReal (6 * r) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
          exact ENNReal.ofReal_le_ofReal hm_bound
        have h6r : ENNReal.ofReal (6 * r) = ENNReal.ofReal 3 * ENNReal.ofReal (2 * r) := by
          rw [show (6 : ℝ) * r = 3 * (2 * r) by ring, ENNReal.ofReal_mul (by norm_num)]
        have h3le6 : ENNReal.ofReal ((3 : ℝ) ^ p) ≤ ENNReal.ofReal ((6 : ℝ) ^ p) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) (by norm_num) hp_pos.le)
        calc ((m : ℝ≥0∞) * ENNReal.ofReal T) ^ p
          _ ≤ ENNReal.ofReal (6 * r) ^ p := ENNReal.rpow_le_rpow hmT_le hp_pos.le
          _ = (ENNReal.ofReal 3 * ENNReal.ofReal (2 * r)) ^ p := by rw [h6r]
          _ = ENNReal.ofReal ((3 : ℝ) ^ p) * ENNReal.ofReal (2 * r) ^ p := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
                ENNReal.ofReal_rpow_of_pos (by norm_num)]
          _ ≤ ENNReal.ofReal ((6 : ℝ) ^ p) * ENNReal.ofReal (2 * r) ^ p :=
              mul_le_mul_left h3le6 _
      refine setLAverage_mul_rpow_le_of_setLIntegral (Metric.measure_ball_pos volume c hr)
        measure_ball_lt_top.ne hp ?_
      calc (∫⁻ x in ball c r, w₀ (foldInterval T x)) *
            (∫⁻ x in ball c r, w₀ (foldInterval T x) ^ (-(1 / (p - 1)))) ^ (p - 1)
        _ ≤ ((m : ℝ≥0∞) * ∫⁻ y in Ioo 0 T, w₀ y) *
              ((m : ℝ≥0∞) * ∫⁻ y in Ioo 0 T, w₀ y ^ (-(1 / (p - 1)))) ^ (p - 1) := by
            gcongr
            · exact (lintegral_mono_set hcov).trans_eq
                (setLIntegral_foldInterval_block_range hT k₀ m w₀)
            · exact (lintegral_mono_set hcov).trans_eq
                (setLIntegral_foldInterval_block_range hT k₀ m (fun y ↦ w₀ y ^ (-(1 / (p - 1)))))
        _ = (m : ℝ≥0∞) ^ p *
              ((∫⁻ y in Ioo 0 T, w₀ y) * (∫⁻ y in Ioo 0 T, w₀ y ^ (-(1 / (p - 1)))) ^ (p - 1)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← hmp]; ring
        _ ≤ (m : ℝ≥0∞) ^ p * (K * (volume : Measure ℝ) (Ioo 0 T) ^ p) := by gcongr
        _ = K * ((m : ℝ≥0∞) * (volume : Measure ℝ) (Ioo 0 T)) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]; ring
        _ ≤ (ENNReal.ofReal ((6 : ℝ) ^ p) * K) * (volume : Measure ℝ) (ball c r) ^ p := by
            rw [mul_comm (ENNReal.ofReal ((6 : ℝ) ^ p)) K, mul_assoc]
            exact mul_le_mul_right hpow_le K
  refine ⟨wExt, ⟨hwExt_meas, hwExt_pos, ?_⟩, heqOn⟩
  rw [muckenhouptConst_congr_ae hwExt_congr]
  exact hconst_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_lt)

end PeriodicReflection

/-! ### 3. Pointwise Maximal Domination of Riemann–Liouville Fractional Integrals -/

section PointwiseDomination

/-- Extended-norm pointwise domination of the left-sided Riemann–Liouville fractional integral on
`(0, T)` (`0 < T`, `0 < β`) by the uncentered Hardy–Littlewood maximal function of the zero
extension `Set.indicator (Ioo 0 T) f`. -/
theorem enorm_riemannLiouvilleIntegral_le_uncenteredMaximalFunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T β t : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : t ∈ Ioo 0 T) (f : ℝ → E) :
    ‖riemannLiouvilleIntegral β 0 f t‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / (Real.Gamma β * (1 - (2 : ℝ) ^ (-β)))) *
        TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) (Set.indicator (Ioo 0 T) f) t := by
  have ht0 : 0 < t := ht.1
  have htT : t < T := ht.2
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * t
  let shell : ℕ → Set ℝ := fun k ↦ Ioc (t - r k) (t - r (k + 1))
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hr_succ : ∀ k : ℕ, r (k + 1) = r k / 2 := fun k ↦ by dsimp [r]; rw [pow_succ]; ring
  have hr_anti : Antitone r := fun j k hjk ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk) ht0.le
  have hshell_sub_Ioo : ∀ k : ℕ, shell k ⊆ Ioo 0 t := fun k s hs ↦ by
    have hrk : r k ≤ t := by simpa [r] using hr_anti (Nat.zero_le k)
    exact ⟨by linarith [hs.1, hrk], by linarith [hs.2, hr_pos (k + 1)]⟩
  have hshell_disj : Pairwise fun j k ↦ Disjoint (shell j) (shell k) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
      exact (this hjk.symm hkj).symm
    rw [Set.disjoint_left]
    intro s hsj hsk
    have hle : r k ≤ r (j + 1) := hr_anti (Nat.succ_le_of_lt hlt)
    linarith [hsj.2, hsk.1]
  have hIoo_eq : Ioo 0 t = ⋃ k : ℕ, shell k := by
    refine Subset.antisymm ?_ (iUnion_subset hshell_sub_Ioo)
    intro s hs
    have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    have htend : Tendsto r atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [r] using h0.mul_const t
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (t - s) hts_pos
    have hex : ∃ n : ℕ, r n ≤ t - s := by
      refine ⟨N, ?_⟩
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos N)] at hdist
      exact hdist.le
    classical
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec : r n₀ ≤ t - s := Nat.find_spec hex
    have hn₀_ne : n₀ ≠ 0 := by
      intro h0
      have hr0 : r 0 ≤ t - s := h0 ▸ hn₀_spec
      dsimp [r] at hr0; simp at hr0; linarith [hs.1]
    let k : ℕ := n₀ - 1
    have hk_succ : k + 1 = n₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀_ne)
    have hlt_rk : t - s < r k :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_ne) zero_lt_one))
    exact mem_iUnion.mpr ⟨k, by dsimp [shell]; rw [hk_succ]; exact ⟨by linarith, by linarith⟩⟩
  let M : ℝ≥0∞ :=
    TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) (Set.indicator (Ioo 0 T) f) t
  have hshell_bound : ∀ k : ℕ,
      ∫⁻ s in shell k, ‖((t - s) ^ (β - 1) / Real.Gamma β) • f s‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / Real.Gamma β) *
          ENNReal.ofReal (((2 : ℝ) ^ (-β)) ^ k) * M := by
    intro k
    have hrk : 0 < r k := hr_pos k
    have hker : ∀ s ∈ shell k,
        ‖((t - s) ^ (β - 1) / Real.Gamma β) • f s‖ₑ ≤
          ENNReal.ofReal ((2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) / Real.Gamma β) *
            ‖Set.indicator (Ioo 0 T) f s‖ₑ := by
      intro s hs
      have hts_pos : 0 < t - s := sub_pos.mpr (hshell_sub_Ioo k hs).2
      have hs_Ioo : s ∈ Ioo 0 T := Ioo_subset_Ioo_right htT.le (hshell_sub_Ioo k hs)
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (div_pos (Real.rpow_pos_of_pos hts_pos _) hG), Set.indicator_of_mem hs_Ioo]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hG.le)) _
      rcases le_or_gt 0 (β - 1) with hβ1 | hβ1
      · have h1 : (t - s) ^ (β - 1) ≤ (r k) ^ (β - 1) :=
          Real.rpow_le_rpow hts_pos.le (by linarith [hs.1]) hβ1
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ |β - 1| := Real.one_le_rpow one_le_two (abs_nonneg _)
        calc (t - s) ^ (β - 1) ≤ 1 * (r k) ^ (β - 1) := by linarith
          _ ≤ (2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) :=
              mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hrk.le _)
      · have h1 : (t - s) ^ (β - 1) ≤ (r k / 2) ^ (β - 1) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hrk) (by linarith [hs.2, hr_succ k]) hβ1.le
        have h2 : (r k / 2) ^ (β - 1) = (2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) := by
          rw [div_eq_mul_inv, Real.mul_rpow hrk.le (by norm_num), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), abs_of_neg hβ1, mul_comm]
        linarith
    have hsub_ball : shell k ⊆ ball t (r k) := fun s hs ↦ by
      rw [Real.ball_eq_Ioo]; exact ⟨hs.1, by linarith [hs.2, hr_pos (k + 1), hrk]⟩
    have havg_le : ⨍⁻ s in ball t (r k), ‖Set.indicator (Ioo 0 T) f s‖ₑ ≤ M :=
      TauCeti.setLAverage_le_uncenteredMaximalFunction volume _ (mem_ball_self hrk)
    have hball_int :
        ∫⁻ s in shell k, ‖Set.indicator (Ioo 0 T) f s‖ₑ ≤ ENNReal.ofReal (2 * r k) * M := by
      calc ∫⁻ s in shell k, ‖Set.indicator (Ioo 0 T) f s‖ₑ
        _ ≤ ∫⁻ s in ball t (r k), ‖Set.indicator (Ioo 0 T) f s‖ₑ := lintegral_mono_set hsub_ball
        _ = (volume : Measure ℝ) (ball t (r k)) *
              ⨍⁻ s in ball t (r k), ‖Set.indicator (Ioo 0 T) f s‖ₑ :=
            (measure_mul_setLAverage _ measure_ball_lt_top.ne).symm
        _ ≤ ENNReal.ofReal (2 * r k) * M := by
            rw [Real.volume_ball]; exact mul_le_mul_right havg_le _
    calc ∫⁻ s in shell k, ‖((t - s) ^ (β - 1) / Real.Gamma β) • f s‖ₑ
      _ ≤ ∫⁻ s in shell k,
            ENNReal.ofReal ((2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) / Real.Gamma β) *
              ‖Set.indicator (Ioo 0 T) f s‖ₑ :=
          setLIntegral_mono' measurableSet_Ioc hker
      _ = ENNReal.ofReal ((2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) / Real.Gamma β) *
            ∫⁻ s in shell k, ‖Set.indicator (Ioo 0 T) f s‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) / Real.Gamma β) *
            (ENNReal.ofReal (2 * r k) * M) := mul_le_mul_right hball_int _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / Real.Gamma β) *
            ENNReal.ofReal (((2 : ℝ) ^ (-β)) ^ k) * M := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) M
          have hrk_pow : (r k) ^ (β - 1) * r k = ((2 : ℝ) ^ (-β)) ^ k * t ^ β := by
            have h1 : (r k) ^ (β - 1) * r k = (r k) ^ β := by
              have h := (Real.rpow_add hrk (β - 1) 1).symm
              rwa [Real.rpow_one, sub_add_cancel] at h
            rw [h1]; dsimp [r]
            rw [Real.mul_rpow (by positivity) ht0.le, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
              ← Real.rpow_neg (by norm_num), show -((k : ℝ) * β) = -β * (k : ℝ) by ring,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          have h2_pow : (2 : ℝ) ^ |β - 1| * 2 = (2 : ℝ) ^ (|β - 1| + 1) := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]
          have ht_le : t ^ β ≤ T ^ β := Real.rpow_le_rpow ht0.le htT.le hβ.le
          calc ((2 : ℝ) ^ |β - 1| * (r k) ^ (β - 1) / Real.Gamma β) * (2 * r k)
            _ = (((2 : ℝ) ^ |β - 1| * 2) * ((r k) ^ (β - 1) * r k)) / Real.Gamma β := by ring
            _ = ((2 : ℝ) ^ (|β - 1| + 1) * (((2 : ℝ) ^ (-β)) ^ k * t ^ β)) / Real.Gamma β := by
                rw [h2_pow, hrk_pow]
            _ ≤ ((2 : ℝ) ^ (|β - 1| + 1) * (((2 : ℝ) ^ (-β)) ^ k * T ^ β)) / Real.Gamma β := by
                gcongr
            _ = ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / Real.Gamma β) * ((2 : ℝ) ^ (-β)) ^ k := by ring
  have hq_nonneg : 0 ≤ (2 : ℝ) ^ (-β) := Real.rpow_nonneg (by norm_num) _
  have hq_lt_one : (2 : ℝ) ^ (-β) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hβ)
  have hgeom :
      (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-β)) ^ k)) =
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-β))⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hq_nonneg k)
      (summable_geometric_of_lt_one hq_nonneg hq_lt_one),
      tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
  calc ‖riemannLiouvilleIntegral β 0 f t‖ₑ
    _ = ‖∫ s in Ioo 0 t, ((t - s) ^ (β - 1) / Real.Gamma β) • f s‖ₑ := by
        rw [riemannLiouvilleIntegral_def]
    _ ≤ ∫⁻ s in Ioo 0 t, ‖((t - s) ^ (β - 1) / Real.Gamma β) • f s‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∑' k : ℕ, ∫⁻ s in shell k, ‖((t - s) ^ (β - 1) / Real.Gamma β) • f s‖ₑ := by
        rw [hIoo_eq, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hshell_disj]
    _ ≤ ∑' k : ℕ,
          (ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / Real.Gamma β) *
            ENNReal.ofReal (((2 : ℝ) ^ (-β)) ^ k) * M) :=
        tsum_le_tsum hshell_bound
    _ = ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / Real.Gamma β) *
          (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-β)) ^ k)) * M := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / (Real.Gamma β * (1 - (2 : ℝ) ^ (-β)))) *
          M := by
        rw [hgeom, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, div_eq_mul_inv, mul_inv,
          mul_assoc]

/-- Real-norm pointwise domination of the left-sided Riemann–Liouville fractional integral on
`(0, T)` (`0 < T`, `0 < β`) at any point `t ∈ (0, T)` where the uncentered maximal function
of `Set.indicator (Ioo 0 T) f` is finite. -/
theorem norm_riemannLiouvilleIntegral_le_uncenteredMaximalFunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T β t : ℝ} (hT : 0 < T) (hβ : 0 < β) (ht : t ∈ Ioo 0 T) {f : ℝ → E}
    (hM :
      TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) (Set.indicator (Ioo 0 T) f) t < ∞) :
    ‖riemannLiouvilleIntegral β 0 f t‖ ≤
      ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / (Real.Gamma β * (1 - (2 : ℝ) ^ (-β)))) *
        (TauCeti.uncenteredMaximalFunction (volume : Measure ℝ)
          (Set.indicator (Ioo 0 T) f) t).toReal := by
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hq_lt_one : (2 : ℝ) ^ (-β) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hβ)
  have hC_nonneg :
      0 ≤ (2 : ℝ) ^ (|β - 1| + 1) * T ^ β / (Real.Gamma β * (1 - (2 : ℝ) ^ (-β))) := by
    have : 0 < 1 - (2 : ℝ) ^ (-β) := sub_pos.mpr hq_lt_one
    positivity
  have h := enorm_riemannLiouvilleIntegral_le_uncenteredMaximalFunction hT hβ ht f
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul hC_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nonneg ENNReal.toReal_nonneg)).mp h

end PointwiseDomination

/-! ### 4. Weighted $L^p(w)$ Boundedness of Riemann–Liouville Fractional Integrals on $(0, T)$ -/

section WeightedFractionalLp

/-- Quantitative weighted $L^p(0, T; w)$ boundedness of the left-sided Riemann–Liouville
fractional integral of order `β > 0` for every Muckenhoupt $A_p(0, T)$ weight `w` (`1 < p`). -/
theorem lintegral_rpow_riemannLiouvilleIntegral_withDensity_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T β p : ℝ} (hT : 0 < T) (hβ : 0 < β) (hp : 1 < p)
    {w : ℝ → ℝ≥0∞} (hw : IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : ℝ → E},
      AEStronglyMeasurable f (volume.restrict (Ioo 0 T)) →
      (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable β 0 f t) →
      ∫⁻ t in Ioo 0 T, ‖riemannLiouvilleIntegral β 0 f t‖ₑ ^ p ∂(volume.withDensity w) ≤
        (C : ℝ≥0∞) ^ p * ∫⁻ t in Ioo 0 T, ‖f t‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  obtain ⟨wExt, hwExt, heqOn⟩ := exists_isMuckenhouptWeight_volume_of_restrict_Ioo hT hp hw
  let κ : ℝ≥0 := (muckenhouptConst (volume : Measure ℝ) p wExt).toNNReal
  have hκ : muckenhouptConst (volume : Measure ℝ) p wExt ≤ κ :=
    (ENNReal.coe_toNNReal hwExt.2.2.ne).ge
  obtain ⟨K, _, hK_pos, hK⟩ := exists_lintegral_rpow_uncenteredMaximalFunction_withDensity_le
    (F := E) isDoublingMeasureWith_two_volume_real
    (fun x _ hr ↦ ⟨Metric.measure_ball_pos volume x hr, measure_ball_lt_top⟩) hp
  let C₀ : ℝ≥0 :=
    Real.toNNReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / (Real.Gamma β * (1 - (2 : ℝ) ^ (-β)))) + 1
  have hC₀_pos : 0 < C₀ := add_pos_of_nonneg_of_pos zero_le one_pos
  have hC₀_ge :
      ENNReal.ofReal ((2 : ℝ) ^ (|β - 1| + 1) * T ^ β / (Real.Gamma β * (1 - (2 : ℝ) ^ (-β)))) ≤
        (C₀ : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr le_self_add
  have hrest_eq : (volume.withDensity w).restrict (Ioo 0 T) =
      (volume.withDensity wExt).restrict (Ioo 0 T) := by
    rw [restrict_withDensity measurableSet_Ioo, restrict_withDensity measurableSet_Ioo]
    exact withDensity_congr_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (heqOn hx).symm)
  refine ⟨C₀ * K κ, mul_pos hC₀_pos (hK_pos κ), fun {f} hf_meas _ ↦ ?_⟩
  let g : ℝ → E := Set.indicator (Ioo 0 T) f
  have hg_meas : AEMeasurable (fun x ↦ ‖g x‖ₑ) volume := by
    have heq : (fun x ↦ ‖g x‖ₑ) = Set.indicator (Ioo 0 T) (fun x ↦ ‖f x‖ₑ) := by
      ext x; by_cases hx : x ∈ Ioo 0 T <;> simp [g, hx]
    rw [heq]
    exact (aemeasurable_indicator_iff measurableSet_Ioo).mpr hf_meas.eNorm
  have hpt : ∀ t ∈ Ioo 0 T,
      ‖riemannLiouvilleIntegral β 0 f t‖ₑ ^ p ≤
        (C₀ : ℝ≥0∞) ^ p * TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) g t ^ p := by
    intro t ht
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    exact ENNReal.rpow_le_rpow
      ((enorm_riemannLiouvilleIntegral_le_uncenteredMaximalFunction hT hβ ht f).trans
        (mul_le_mul_left hC₀_ge _)) hp_pos.le
  have hsupp : ∫⁻ t, ‖g t‖ₑ ^ p ∂(volume.withDensity wExt) =
      ∫⁻ t in Ioo 0 T, ‖f t‖ₑ ^ p ∂(volume.withDensity w) := by
    have heq : (fun t ↦ ‖g t‖ₑ ^ p) = Set.indicator (Ioo 0 T) (fun t ↦ ‖f t‖ₑ ^ p) := by
      ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [g, ht, ENNReal.zero_rpow_of_pos hp_pos]
    rw [heq, lintegral_indicator measurableSet_Ioo, ← hrest_eq]
  calc ∫⁻ t in Ioo 0 T, ‖riemannLiouvilleIntegral β 0 f t‖ₑ ^ p ∂(volume.withDensity w)
    _ ≤ ∫⁻ t in Ioo 0 T,
          ((C₀ : ℝ≥0∞) ^ p * TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) g t ^ p)
          ∂(volume.withDensity w) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = (C₀ : ℝ≥0∞) ^ p *
          ∫⁻ t in Ioo 0 T, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) g t ^ p
            ∂(volume.withDensity wExt) := by
        rw [hrest_eq, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.coe_ne_top)]
    _ ≤ (C₀ : ℝ≥0∞) ^ p *
          ∫⁻ t, TauCeti.uncenteredMaximalFunction (volume : Measure ℝ) g t ^ p
            ∂(volume.withDensity wExt) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ (C₀ : ℝ≥0∞) ^ p *
          ((K κ : ℝ≥0∞) ^ p * ∫⁻ t, ‖g t‖ₑ ^ p ∂(volume.withDensity wExt)) :=
        mul_le_mul_right (hK hwExt hκ hg_meas) _
    _ = ((C₀ * K κ : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ t in Ioo 0 T, ‖f t‖ₑ ^ p ∂(volume.withDensity w) := by
        rw [ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, hsupp]; ring

end WeightedFractionalLp

/-! ### 5. Logarithmic-Power and Jacobi $A_p(0, T)$ Weight Families -/

section ConcreteWeights

private lemma summable_logPower_dyadic (α : ℝ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k) := by
  let u : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by dsimp [u]; positivity
  have hratio : Tendsto (fun k : ℕ ↦ u (k + 1) / u k) atTop (𝓝 (1 / 2 : ℝ)) := by
    have heq : (fun k : ℕ ↦ u (k + 1) / u k) =
        fun k : ℕ ↦ (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ α) * (1 / 2 : ℝ) := by
      ext k; dsimp [u]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast, pow_succ,
        show (((k : ℝ) + 2) * Real.log 2) ^ α * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) /
            ((((k : ℝ) + 1) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k) =
          ((((k : ℝ) + 2) * Real.log 2) ^ α / (((k : ℝ) + 1) * Real.log 2) ^ α) *
            (1 / 2 : ℝ) by field_simp [hk1.ne', hlog2.ne'],
        ← Real.div_rpow (by positivity) (by positivity)]
      congr 2; field_simp [hk1.ne', hlog2.ne']
    rw [heq]
    have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1]; ring
    simpa using (hlim.rpow_const (Or.inl one_ne_zero)).mul_const (1 / 2 : ℝ)
  refine summable_of_ratio_test_tendsto_lt_one (by norm_num : (1 / 2 : ℝ) < 1)
    (.of_forall fun k ↦ (hu_pos k).ne') (hratio.congr fun k ↦ ?_)
  dsimp [u]
  rw [abs_of_pos (hu_pos (k + 1)), abs_of_pos (hu_pos k)]

private lemma setLIntegral_log_div_rpow_Ioo_le {d α : ℝ} (hd : 0 < d) (hα : 0 < α) :
    ∫⁻ y in Ioo 0 d, ENNReal.ofReal (Real.log (d / y) ^ α) ≤
      ENNReal.ofReal d *
        ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k) := by
  let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * d
  let J : ℕ → Set ℝ := fun k ↦ Ioc (s (k + 1)) (s k)
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ by dsimp [s]; positivity
  have hs_anti : Antitone s := fun j k hjk ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk) hd.le
  have hJ_sub : ∀ k : ℕ, J k ⊆ Ioc 0 d := fun k y hy ↦ by
    have hsk : s k ≤ d := by simpa [s] using hs_anti (Nat.zero_le k)
    exact ⟨(hs_pos (k + 1)).trans hy.1, le_trans hy.2 hsk⟩
  have hJ_disj : Pairwise fun j k ↦ Disjoint (J j) (J k) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
      exact (this hjk.symm hkj).symm
    rw [Set.disjoint_left]
    intro y hyj hyk
    dsimp [J] at hyj hyk
    have hle : s k ≤ s (j + 1) := hs_anti (Nat.succ_le_of_lt hlt)
    linarith [hyk.2, hyj.1, hle]
  have hIoc_eq : Ioc 0 d = ⋃ k : ℕ, J k := by
    refine Subset.antisymm ?_ (iUnion_subset hJ_sub)
    intro y hy
    have htend : Tendsto s atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [s] using h0.mul_const d
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) y hy.1
    have hex : ∃ n : ℕ, s n < y := by
      refine ⟨N, ?_⟩
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos N)] at hdist
      exact hdist
    classical
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec : s n₀ < y := Nat.find_spec hex
    have hn₀_ne : n₀ ≠ 0 := by
      intro h0
      have hs0 : s 0 < y := h0 ▸ hn₀_spec
      dsimp [s] at hs0; simp at hs0; linarith [hy.2]
    let k : ℕ := n₀ - 1
    have hk_succ : k + 1 = n₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₀_ne)
    have hy_le : y ≤ s k :=
      not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_ne) zero_lt_one))
    exact mem_iUnion.mpr ⟨k, by dsimp [J]; rw [hk_succ]; exact ⟨hn₀_spec, hy_le⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshell : ∀ k : ℕ,
      ∫⁻ y in J k, ENNReal.ofReal (Real.log (d / y) ^ α) ≤
        ENNReal.ofReal d * ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hpt : ∀ y ∈ J k,
        ENNReal.ofReal (Real.log (d / y) ^ α) ≤
          ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) := by
      intro y hy
      have hy_pos : 0 < y := (hs_pos (k + 1)).trans hy.1
      have hdy_ge : 1 ≤ d / y := (one_le_div hy_pos).mpr (hJ_sub k hy).2
      have hlog_nonneg : 0 ≤ Real.log (d / y) := Real.log_nonneg hdy_ge
      have hdy_le : d / y ≤ (2 : ℝ) ^ (k + 1) := by
        rw [div_le_iff₀ hy_pos]
        have hsk1 : s (k + 1) * (2 : ℝ) ^ (k + 1) = d := by
          dsimp [s]
          rw [one_div, inv_pow, mul_comm ((2 : ℝ) ^ (k + 1))⁻¹ d, mul_assoc,
            inv_mul_cancel₀ (by positivity), mul_one]
        nlinarith [hy.1, pow_pos (zero_lt_two (α := ℝ)) (k + 1)]
      have hlog_le : Real.log (d / y) ≤ (k + 1 : ℝ) * Real.log 2 := by
        calc Real.log (d / y) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
              Real.log_le_log (div_pos hd hy_pos) hdy_le
          _ = (k + 1 : ℝ) * Real.log 2 := by rw [Real.log_pow]; norm_cast
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlog_nonneg hlog_le hα.le)
    have hlen : s k - s (k + 1) ≤ d * (1 / 2 : ℝ) ^ k := by
      dsimp [s]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    calc ∫⁻ y in J k, ENNReal.ofReal (Real.log (d / y) ^ α)
      _ ≤ ∫⁻ _ in J k, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) * (volume : Measure ℝ) (J k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) *
            ENNReal.ofReal (d * (1 / 2 : ℝ) ^ k) := by
          rw [Real.volume_Ioc]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hlen) _
      _ = ENNReal.ofReal d *
            ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd.le]; congr 1; ring
  calc ∫⁻ y in Ioo 0 d, ENNReal.ofReal (Real.log (d / y) ^ α)
    _ ≤ ∫⁻ y in Ioc 0 d, ENNReal.ofReal (Real.log (d / y) ^ α) :=
        lintegral_mono_set Ioo_subset_Ioc_self
    _ = ∑' k : ℕ, ∫⁻ y in J k, ENNReal.ofReal (Real.log (d / y) ^ α) := by
        rw [hIoc_eq, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hJ_disj]
    _ ≤ ∑' k : ℕ,
          (ENNReal.ofReal d *
            ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k)) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal d *
          ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k) :=
        ENNReal.tsum_mul_left

private lemma setLAverage_Ioo_le_ofReal {c d M : ℝ} (hcd : c < d) {f : ℝ → ℝ≥0∞}
    (h : ∀ y ∈ Ioo c d, f y ≤ ENNReal.ofReal M) :
    ⨍⁻ y in Ioo c d, f y ≤ ENNReal.ofReal M := by
  rw [setLAverage_eq, Real.volume_Ioo]
  have hvol : 0 < ENNReal.ofReal (d - c) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  calc (∫⁻ y in Ioo c d, f y) / ENNReal.ofReal (d - c)
    _ ≤ (∫⁻ _ in Ioo c d, ENNReal.ofReal M) / ENNReal.ofReal (d - c) :=
        ENNReal.div_le_div_right (setLIntegral_mono' measurableSet_Ioo h) _
    _ = ENNReal.ofReal M := by
        rw [setLIntegral_const, Real.volume_Ioo,
          ENNReal.mul_div_cancel_right hvol.ne' ENNReal.ofReal_ne_top]

/-- For every `0 < T`, `1 < p`, and `0 < μ`, the logarithmic-power weight
`t ↦ log(e T / t)^(-μ)` on `(0, T)` belongs to the Muckenhoupt class $A_p(0, T)$. -/
theorem isMuckenhouptWeight_restrict_Ioo_logPower {T p μ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ : 0 < μ) :
    IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p
      (fun t ↦
        if t ∈ Ioo 0 T then ENNReal.ofReal (Real.log (Real.exp 1 * T / t) ^ (-μ)) else 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.exp 1 * T / t)
  let w : ℝ → ℝ≥0∞ := fun t ↦ if t ∈ Ioo 0 T then ENNReal.ofReal (L t ^ (-μ)) else 1
  have hw_eval : ∀ t ∈ Ioo 0 T, w t = ENNReal.ofReal (L t ^ (-μ)) := fun t ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hL_gt_one : ∀ t ∈ Ioo 0 T, 1 < L t := fun t ht ↦ by
    have hgt : Real.exp 1 < Real.exp 1 * T / t := by
      rw [lt_div_iff₀ ht.1]; nlinarith [Real.exp_pos 1, ht.2]
    simpa [L] using Real.log_lt_log (Real.exp_pos 1) hgt
  have hw_meas : AEMeasurable w (volume.restrict (Ioo 0 T)) := by
    refine (Measurable.ite measurableSet_Ioo ?_ measurable_const).aemeasurable
    exact ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp (measurable_const.div measurable_id)).pow_const (-μ))
  have hw_pos : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 < w t ∧ w t < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hL : 0 < L t := zero_lt_one.trans (hL_gt_one t ht)
    rw [hw_eval t ht]
    exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL _), ENNReal.ofReal_lt_top⟩
  let α : ℝ := μ / (p - 1)
  have hα : 0 < α := div_pos hμ hp1
  have hdual_eq : ∀ y ∈ Ioo 0 T,
      w y ^ (-(1 / (p - 1))) = ENNReal.ofReal (L y ^ α) := fun y hy ↦ by
    have hL : 0 < L y := zero_lt_one.trans (hL_gt_one y hy)
    have hpow : ENNReal.ofReal (L y ^ (-μ)) ^ (-(1 / (p - 1))) =
        ENNReal.ofReal ((L y ^ (-μ)) ^ (-(1 / (p - 1)))) :=
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hL _)
    rw [hw_eval y hy, hpow, ← Real.rpow_mul hL.le]
    congr 2; dsimp [α]; ring
  let C_α : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k
  have hC_nonneg : 0 ≤ C_α :=
    tsum_nonneg fun k ↦ by have := Real.log_pos one_lt_two; positivity
  let K : ℝ := max ((2 : ℝ) ^ μ) ((2 * ((2 : ℝ) ^ α * (1 + C_α))) ^ (p - 1))
  refine ⟨hw_meas, hw_pos, ?_⟩
  rw [muckenhouptConst_restrict_Ioo_eq_iSup hT hp w]
  refine (iSup₂_le fun c d ↦ iSup₂_le fun hc hcd ↦ iSup_le fun hd ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_top : ENNReal.ofReal K < ∞)
  have hd_pos : 0 < d := hc.trans_lt hcd
  have hM_ge_one : 1 ≤ L d := by
    have hge : Real.exp 1 ≤ Real.exp 1 * T / d := by
      rw [le_div_iff₀ hd_pos]; nlinarith [Real.exp_pos 1]
    simpa [L] using Real.log_le_log (Real.exp_pos 1) hge
  have hM_pos : 0 < L d := zero_lt_one.trans_le hM_ge_one
  have hL_ge_M : ∀ y ∈ Ioo c d, L d ≤ L y := fun y hy ↦ by
    have hy_pos : 0 < y := hc.trans_lt hy.1
    refine Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hT) hd_pos) ?_
    exact div_le_div_of_nonneg_left (mul_pos (Real.exp_pos 1) hT).le hy_pos hy.2.le
  have havg1 : ⨍⁻ y in Ioo c d, w y ≤ ENNReal.ofReal (L d ^ (-μ)) :=
    setLAverage_Ioo_le_ofReal hcd fun y hy ↦ by
      rw [hw_eval y (Ioo_subset_Ioo hc hd hy)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hM_pos (hL_ge_M y hy) (neg_nonpos.mpr hμ.le))
  rcases lt_or_ge (d / 2) c with hsmall | hlarge
  · have hL_le_2M : ∀ y ∈ Ioo c d, L y ≤ 2 * L d := fun y hy ↦ by
      have hy_pos : 0 < y := hc.trans_lt hy.1
      have hdiv : Real.exp 1 * T / y ≤ 2 * (Real.exp 1 * T / d) := by
        rw [div_le_iff₀ hy_pos]
        have : d ≤ 2 * y := by linarith [hy.1]
        calc Real.exp 1 * T = (Real.exp 1 * T / d) * d := by field_simp [hd_pos.ne']
          _ ≤ (Real.exp 1 * T / d) * (2 * y) := by gcongr
          _ = 2 * (Real.exp 1 * T / d) * y := by ring
      have hlog2_le : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ Real.log (Real.exp 1) :=
              Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
          _ = 1 := Real.log_exp 1
      calc L y ≤ Real.log (2 * (Real.exp 1 * T / d)) :=
            Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hT) hy_pos) hdiv
        _ = Real.log 2 + L d :=
            Real.log_mul two_ne_zero (div_pos (mul_pos (Real.exp_pos 1) hT) hd_pos).ne'
        _ ≤ 1 + L d := add_le_add_left hlog2_le _
        _ ≤ 2 * L d := by linarith
    have havg2 : ⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1))) ≤ ENNReal.ofReal ((2 * L d) ^ α) :=
      setLAverage_Ioo_le_ofReal hcd fun y hy ↦ by
        rw [hdual_eq y (Ioo_subset_Ioo hc hd hy)]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (hM_pos.trans_le (hL_ge_M y hy)).le (hL_le_2M y hy) hα.le)
    have hpow : ENNReal.ofReal ((2 * L d) ^ α) ^ (p - 1) =
        ENNReal.ofReal (((2 * L d) ^ α) ^ (p - 1)) := ENNReal.ofReal_rpow_of_pos (by positivity)
    calc (⨍⁻ y in Ioo c d, w y) * (⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1)))) ^ (p - 1)
      _ ≤ ENNReal.ofReal (L d ^ (-μ)) * ENNReal.ofReal ((2 * L d) ^ α) ^ (p - 1) :=
          mul_le_mul' havg1 (ENNReal.rpow_le_rpow havg2 hp1.le)
      _ = ENNReal.ofReal (L d ^ (-μ) * ((2 * L d) ^ α) ^ (p - 1)) := by
          rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ μ) := by
          congr 1
          rw [← Real.rpow_mul (by positivity), Real.mul_rpow zero_le_two hM_pos.le,
            show α * (p - 1) = μ by dsimp [α]; field_simp [hp1.ne'],
            mul_left_comm, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have hlen_ge : d / 2 ≤ d - c := by linarith
    have hsplit_log : ∀ y ∈ Ioo 0 d,
        L y ^ α ≤ (2 : ℝ) ^ α * L d ^ α + (2 : ℝ) ^ α * Real.log (d / y) ^ α :=
      fun y hy ↦ by
        have hLeq : L y = L d + Real.log (d / y) := by
          dsimp [L]
          rw [← Real.log_mul (div_pos (mul_pos (Real.exp_pos 1) hT) hd_pos).ne'
            (div_pos hd_pos hy.1).ne']
          congr 1; field_simp [hd_pos.ne', hy.1.ne']
        have hlog_nonneg : 0 ≤ Real.log (d / y) :=
          Real.log_nonneg ((one_le_div hy.1).mpr hy.2.le)
        have hsum_le : L d + Real.log (d / y) ≤ 2 * max (L d) (Real.log (d / y)) := by
          have := le_max_left (L d) (Real.log (d / y))
          have := le_max_right (L d) (Real.log (d / y))
          linarith
        calc L y ^ α = (L d + Real.log (d / y)) ^ α := by rw [hLeq]
          _ ≤ (2 * max (L d) (Real.log (d / y))) ^ α :=
              Real.rpow_le_rpow (by positivity) hsum_le hα.le
          _ = (2 : ℝ) ^ α * max (L d) (Real.log (d / y)) ^ α :=
              Real.mul_rpow zero_le_two (le_max_of_le_left hM_pos.le)
          _ ≤ (2 : ℝ) ^ α * (L d ^ α + Real.log (d / y) ^ α) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total (L d) (Real.log (d / y)) with h1 | h2
              · rw [max_eq_right h1]; linarith [Real.rpow_nonneg hM_pos.le α]
              · rw [max_eq_left h2]; linarith [Real.rpow_nonneg hlog_nonneg α]
          _ = (2 : ℝ) ^ α * L d ^ α + (2 : ℝ) ^ α * Real.log (d / y) ^ α := by ring
    have hInt_Ioo0d :
        ∫⁻ y in Ioo 0 d, w y ^ (-(1 / (p - 1))) ≤
          ENNReal.ofReal (d * ((2 : ℝ) ^ α * (1 + C_α) * L d ^ α)) := by
      have h1 :
          ∫⁻ y in Ioo 0 d, w y ^ (-(1 / (p - 1))) ≤
            ∫⁻ y in Ioo 0 d,
              (ENNReal.ofReal ((2 : ℝ) ^ α * L d ^ α) +
                ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal (Real.log (d / y) ^ α)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
        have hlog_nn : 0 ≤ Real.log (d / y) ^ α :=
          Real.rpow_nonneg (Real.log_nonneg ((one_le_div hy.1).mpr hy.2.le)) _
        rw [hdual_eq y (Ioo_subset_Ioo le_rfl hd hy), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hsplit_log y hy)
      have h2 :
          ∫⁻ y in Ioo 0 d,
            (ENNReal.ofReal ((2 : ℝ) ^ α * L d ^ α) +
              ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal (Real.log (d / y) ^ α)) =
            ENNReal.ofReal ((2 : ℝ) ^ α * L d ^ α) * ENNReal.ofReal d +
              ENNReal.ofReal ((2 : ℝ) ^ α) *
                ∫⁻ y in Ioo 0 d, ENNReal.ofReal (Real.log (d / y) ^ α) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioo, sub_zero,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have htsum_eq :
          (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α * (1 / 2 : ℝ) ^ k)) =
            ENNReal.ofReal C_α := by
        have hlog2 := Real.log_pos one_lt_two
        exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          (summable_logPower_dyadic α)).symm
      have h1_le_M : 1 ≤ L d ^ α := Real.one_le_rpow hM_ge_one hα.le
      calc ∫⁻ y in Ioo 0 d, w y ^ (-(1 / (p - 1)))
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α * L d ^ α) * ENNReal.ofReal d +
              ENNReal.ofReal ((2 : ℝ) ^ α) * (ENNReal.ofReal d * ENNReal.ofReal C_α) := by
            refine h1.trans (h2.trans_le (add_le_add_right ?_ _))
            exact mul_le_mul_right ((setLIntegral_log_div_rpow_Ioo_le hd_pos hα).trans_eq
              (by rw [htsum_eq])) _
        _ = ENNReal.ofReal (d * ((2 : ℝ) ^ α * L d ^ α + (2 : ℝ) ^ α * C_α)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (d * ((2 : ℝ) ^ α * (1 + C_α) * L d ^ α)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hC_le : C_α ≤ C_α * L d ^ α := le_mul_of_one_le_right hC_nonneg h1_le_M
            have hmul : (2 : ℝ) ^ α * C_α ≤ (2 : ℝ) ^ α * (C_α * L d ^ α) :=
              mul_le_mul_of_nonneg_left hC_le (by positivity)
            nlinarith [hd_pos]
    have havg2 :
        ⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1))) ≤
          ENNReal.ofReal (2 * ((2 : ℝ) ^ α * (1 + C_α)) * L d ^ α) := by
      rw [setLAverage_eq, Real.volume_Ioo]
      have hvol_ge : ENNReal.ofReal (d / 2) ≤ ENNReal.ofReal (d - c) :=
        ENNReal.ofReal_le_ofReal hlen_ge
      calc (∫⁻ y in Ioo c d, w y ^ (-(1 / (p - 1)))) / ENNReal.ofReal (d - c)
        _ ≤ (∫⁻ y in Ioo 0 d, w y ^ (-(1 / (p - 1)))) / ENNReal.ofReal (d / 2) :=
            ENNReal.div_le_div (lintegral_mono_set (Ioo_subset_Ioo_left hc)) hvol_ge
        _ ≤ ENNReal.ofReal (d * ((2 : ℝ) ^ α * (1 + C_α) * L d ^ α)) / ENNReal.ofReal (d / 2) :=
            ENNReal.div_le_div_right hInt_Ioo0d _
        _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ α * (1 + C_α)) * L d ^ α) := by
            rw [← ENNReal.ofReal_div_of_pos (half_pos hd_pos)]
            congr 1; field_simp [hd_pos.ne']
    have hpow : ENNReal.ofReal (2 * ((2 : ℝ) ^ α * (1 + C_α)) * L d ^ α) ^ (p - 1) =
        ENNReal.ofReal ((2 * ((2 : ℝ) ^ α * (1 + C_α)) * L d ^ α) ^ (p - 1)) :=
      ENNReal.ofReal_rpow_of_pos (by positivity)
    calc (⨍⁻ y in Ioo c d, w y) * (⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1)))) ^ (p - 1)
      _ ≤ ENNReal.ofReal (L d ^ (-μ)) *
            ENNReal.ofReal (2 * ((2 : ℝ) ^ α * (1 + C_α)) * L d ^ α) ^ (p - 1) :=
          mul_le_mul' havg1 (ENNReal.rpow_le_rpow havg2 hp1.le)
      _ = ENNReal.ofReal
            (L d ^ (-μ) * (2 * ((2 : ℝ) ^ α * (1 + C_α)) * L d ^ α) ^ (p - 1)) := by
          rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 * ((2 : ℝ) ^ α * (1 + C_α))) ^ (p - 1)) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_pos.le,
            show α * (p - 1) = μ by dsimp [α]; field_simp [hp1.ne'],
            mul_left_comm, ← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma realPowerWeight_of_pos {α x : ℝ} (hx : 0 < x) :
    realPowerWeight α x = ENNReal.ofReal (x ^ α) := by
  rw [realPowerWeight_apply, Real.eNorm_eq_ofReal_abs, abs_of_pos hx,
    ← ENNReal.ofReal_rpow_of_pos hx]

private lemma setLAverage_sub_left_realPowerWeight_le {T γ : ℝ} (p : ℝ) {c d : ℝ} (hcd : c < d) :
    (⨍⁻ y in Ioo c d, realPowerWeight γ (T - y)) *
      (⨍⁻ y in Ioo c d, realPowerWeight γ (T - y) ^ (-(1 / (p - 1)))) ^ (p - 1) ≤
      muckenhouptConst (volume : Measure ℝ) p (realPowerWeight γ) := by
  have hmp := Measure.measurePreserving_sub_left volume T
  have hemb := (Homeomorph.subLeft T).measurableEmbedding
  have hpre : (fun y : ℝ ↦ T - y) ⁻¹' Ioo (T - d) (T - c) = Ioo c d := by
    ext y; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h1 : ∫⁻ y in Ioo c d, realPowerWeight γ (T - y) =
      ∫⁻ z in Ioo (T - d) (T - c), realPowerWeight γ z := by
    rw [← hpre]; exact hmp.setLIntegral_comp_preimage_emb hemb (realPowerWeight γ) _
  have h2 : ∫⁻ y in Ioo c d, realPowerWeight γ (T - y) ^ (-(1 / (p - 1))) =
      ∫⁻ z in Ioo (T - d) (T - c), realPowerWeight γ z ^ (-(1 / (p - 1))) := by
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb hemb (fun z ↦ realPowerWeight γ z ^ (-(1 / (p - 1)))) _
  have hvol : (volume : Measure ℝ) (Ioo c d) = (volume : Measure ℝ) (Ioo (T - d) (T - c)) := by
    rw [Real.volume_Ioo, Real.volume_Ioo]; congr 1; ring
  have hball : ball ((2 * T - c - d) / 2) ((d - c) / 2) = Ioo (T - d) (T - c) := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  rw [setLAverage_eq, setLAverage_eq, h1, h2, hvol, ← hball, ← setLAverage_eq, ← setLAverage_eq]
  exact mul_rpow_setLAverage_le_muckenhouptConst volume p (realPowerWeight γ) _
    (half_pos (sub_pos.mpr hcd))

private lemma setLAverage_Ioo_mul_rpow_le_of_pointwise {c d p : ℝ} (hp : 1 < p) {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) {f₁ f₂ g₁ g₂ : ℝ → ℝ≥0∞}
    (h1 : ∀ y ∈ Ioo c d, f₁ y ≤ ENNReal.ofReal C₂ * g₁ y)
    (h2 : ∀ y ∈ Ioo c d, f₂ y ≤ ENNReal.ofReal (C₁ ^ (-(1 / (p - 1)))) * g₂ y) :
    (⨍⁻ y in Ioo c d, f₁ y) * (⨍⁻ y in Ioo c d, f₂ y) ^ (p - 1) ≤
      ENNReal.ofReal (C₂ / C₁) * ((⨍⁻ y in Ioo c d, g₁ y) * (⨍⁻ y in Ioo c d, g₂ y) ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpow : ENNReal.ofReal (C₁ ^ (-(1 / (p - 1)))) ^ (p - 1) =
      ENNReal.ofReal ((C₁ ^ (-(1 / (p - 1)))) ^ (p - 1)) :=
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hC₁ _)
  have hconst : ENNReal.ofReal C₂ * ENNReal.ofReal (C₁ ^ (-(1 / (p - 1)))) ^ (p - 1) =
      ENNReal.ofReal (C₂ / C₁) := by
    rw [hpow, ← ENNReal.ofReal_mul hC₂, ← Real.rpow_mul hC₁.le,
      show -(1 / (p - 1)) * (p - 1) = -1 by field_simp [hp1.ne'], Real.rpow_neg_one, div_eq_mul_inv]
  have havg1 : ⨍⁻ y in Ioo c d, f₁ y ≤ ENNReal.ofReal C₂ * ⨍⁻ y in Ioo c d, g₁ y := by
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo h1) _
  have havg2 :
      ⨍⁻ y in Ioo c d, f₂ y ≤ ENNReal.ofReal (C₁ ^ (-(1 / (p - 1)))) * ⨍⁻ y in Ioo c d, g₂ y := by
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo h2) _
  calc (⨍⁻ y in Ioo c d, f₁ y) * (⨍⁻ y in Ioo c d, f₂ y) ^ (p - 1)
    _ ≤ (ENNReal.ofReal C₂ * ⨍⁻ y in Ioo c d, g₁ y) *
          (ENNReal.ofReal (C₁ ^ (-(1 / (p - 1)))) * ⨍⁻ y in Ioo c d, g₂ y) ^ (p - 1) :=
        mul_le_mul' havg1 (ENNReal.rpow_le_rpow havg2 hp1.le)
    _ = (ENNReal.ofReal C₂ * ENNReal.ofReal (C₁ ^ (-(1 / (p - 1)))) ^ (p - 1)) *
          ((⨍⁻ y in Ioo c d, g₁ y) * (⨍⁻ y in Ioo c d, g₂ y) ^ (p - 1)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]; ring
    _ = ENNReal.ofReal (C₂ / C₁) *
          ((⨍⁻ y in Ioo c d, g₁ y) * (⨍⁻ y in Ioo c d, g₂ y) ^ (p - 1)) := by rw [hconst]

/-- For every `0 < T`, `1 < p`, and `-1 < μ, γ < p - 1`, the two-endpoint Jacobi weight
`t ↦ t ^ μ * (T - t) ^ γ` on `(0, T)` belongs to the Muckenhoupt class $A_p(0, T)$. -/
theorem isMuckenhouptWeight_restrict_Ioo_jacobi {T p μ γ : ℝ} (hT : 0 < T) (hp : 1 < p)
    (hμ_lo : -1 < μ) (hμ_hi : μ < p - 1) (hγ_lo : -1 < γ) (hγ_hi : γ < p - 1) :
    IsMuckenhouptWeight (volume.restrict (Ioo 0 T)) p
      (fun t ↦ if t ∈ Ioo 0 T then ENNReal.ofReal (t ^ μ * (T - t) ^ γ) else 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let w : ℝ → ℝ≥0∞ := fun t ↦ if t ∈ Ioo 0 T then ENNReal.ofReal (t ^ μ * (T - t) ^ γ) else 1
  have hw_eval : ∀ t ∈ Ioo 0 T, w t = ENNReal.ofReal (t ^ μ * (T - t) ^ γ) := fun t ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hw_meas : AEMeasurable w (volume.restrict (Ioo 0 T)) := by
    refine (Measurable.ite measurableSet_Ioo ?_ measurable_const).aemeasurable
    exact ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const μ).mul ((measurable_const.sub measurable_id).pow_const γ))
  have hw_pos : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 < w t ∧ w t < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hw_eval t ht]
    have hprod : 0 < t ^ μ * (T - t) ^ γ :=
      mul_pos (Real.rpow_pos_of_pos ht.1 μ) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) γ)
    exact ⟨ENNReal.ofReal_pos.mpr hprod, ENNReal.ofReal_lt_top⟩
  have hw_fact : ∀ t ∈ Ioo 0 T, w t = realPowerWeight μ t * realPowerWeight γ (T - t) :=
    fun t ht ↦ by
      rw [hw_eval t ht, realPowerWeight_of_pos ht.1, realPowerWeight_of_pos (sub_pos.mpr ht.2)]
      exact ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)
  have hw_dual_fact : ∀ t ∈ Ioo 0 T,
      w t ^ (-(1 / (p - 1))) =
        realPowerWeight μ t ^ (-(1 / (p - 1))) * realPowerWeight γ (T - t) ^ (-(1 / (p - 1))) :=
    fun t ht ↦ by
      have h1 : realPowerWeight μ t ≠ ∞ := by
        rw [realPowerWeight_of_pos ht.1]; exact ENNReal.ofReal_ne_top
      have h2 : realPowerWeight γ (T - t) ≠ ∞ := by
        rw [realPowerWeight_of_pos (sub_pos.mpr ht.2)]; exact ENNReal.ofReal_ne_top
      rw [hw_fact t ht, ENNReal.mul_rpow_of_ne_top h1 h2]
  let A_μ : ℝ≥0∞ := muckenhouptConst (volume : Measure ℝ) p (realPowerWeight μ)
  let A_γ : ℝ≥0∞ := muckenhouptConst (volume : Measure ℝ) p (realPowerWeight γ)
  have hwμ : IsMuckenhouptWeight (volume : Measure ℝ) p (realPowerWeight μ) :=
    isMuckenhouptWeight_realPowerWeight hp hμ_lo hμ_hi
  have hwγ : IsMuckenhouptWeight (volume : Measure ℝ) p (realPowerWeight γ) :=
    isMuckenhouptWeight_realPowerWeight hp hγ_lo hγ_hi
  let c₁ : ℝ := min ((T / 4) ^ γ) (T ^ γ)
  let c₂ : ℝ := max ((T / 4) ^ γ) (T ^ γ)
  let d₁ : ℝ := min ((T / 4) ^ μ) (T ^ μ)
  let d₂ : ℝ := max ((T / 4) ^ μ) (T ^ μ)
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hd₁_pos : 0 < d₁ := lt_min (by positivity) (by positivity)
  have hrpow_range : ∀ β : ℝ, ∀ u ∈ Icc (T / 4) T,
      min ((T / 4) ^ β) (T ^ β) ≤ u ^ β ∧ u ^ β ≤ max ((T / 4) ^ β) (T ^ β) := fun β u hu ↦ by
    have hu_pos : 0 < u := (by positivity : (0 : ℝ) < T / 4).trans_le hu.1
    rcases le_or_gt 0 β with hβ0 | hβ0
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) hu.1 hβ0),
        (Real.rpow_le_rpow hu_pos.le hu.2 hβ0).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hu_pos hu.2 hβ0.le),
        (Real.rpow_le_rpow_of_nonpos (by positivity) hu.1 hβ0.le).trans (le_max_left _ _)⟩
  have hleft_pt1 : ∀ y ∈ Ioo 0 (3 * T / 4), w y ≤ ENNReal.ofReal c₂ * realPowerWeight μ y :=
    fun y hy ↦ by
      have hy_Ioo : y ∈ Ioo 0 T := Ioo_subset_Ioo_right (by linarith) hy
      rw [hw_fact y hy_Ioo, mul_comm, realPowerWeight_of_pos (sub_pos.mpr hy_Ioo.2)]
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal
          (hrpow_range γ (T - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).2) _
  have hleft_pt2 : ∀ y ∈ Ioo 0 (3 * T / 4),
      w y ^ (-(1 / (p - 1))) ≤
        ENNReal.ofReal (c₁ ^ (-(1 / (p - 1)))) * realPowerWeight μ y ^ (-(1 / (p - 1))) :=
    fun y hy ↦ by
      have hy_Ioo : y ∈ Ioo 0 T := Ioo_subset_Ioo_right (by linarith) hy
      have hpow : ENNReal.ofReal ((T - y) ^ γ) ^ (-(1 / (p - 1))) =
          ENNReal.ofReal (((T - y) ^ γ) ^ (-(1 / (p - 1)))) :=
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hy_Ioo.2) _)
      rw [hw_dual_fact y hy_Ioo, mul_comm, realPowerWeight_of_pos (sub_pos.mpr hy_Ioo.2), hpow]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hc₁_pos
        (hrpow_range γ (T - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).1
        (neg_nonpos.mpr (by positivity)))) _
  have hright_pt1 : ∀ y ∈ Ioo (T / 4) T, w y ≤ ENNReal.ofReal d₂ * realPowerWeight γ (T - y) :=
    fun y hy ↦ by
      have hy_Ioo : y ∈ Ioo 0 T := Ioo_subset_Ioo_left (by linarith) hy
      rw [hw_fact y hy_Ioo, realPowerWeight_of_pos hy_Ioo.1]
      exact mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (hrpow_range μ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2) _
  have hright_pt2 : ∀ y ∈ Ioo (T / 4) T,
      w y ^ (-(1 / (p - 1))) ≤
        ENNReal.ofReal (d₁ ^ (-(1 / (p - 1)))) *
          realPowerWeight γ (T - y) ^ (-(1 / (p - 1))) :=
    fun y hy ↦ by
      have hy_Ioo : y ∈ Ioo 0 T := Ioo_subset_Ioo_left (by linarith) hy
      have hpow : ENNReal.ofReal (y ^ μ) ^ (-(1 / (p - 1))) =
          ENNReal.ofReal ((y ^ μ) ^ (-(1 / (p - 1)))) :=
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_Ioo.1 _)
      rw [hw_dual_fact y hy_Ioo, realPowerWeight_of_pos hy_Ioo.1, hpow]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hd₁_pos
        (hrpow_range μ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).1
        (neg_nonpos.mpr (by positivity)))) _
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hdualμ : IsMuckenhouptWeight (volume : Measure ℝ) q
      (fun y ↦ realPowerWeight μ y ^ (-(1 / (p - 1)))) :=
    (isMuckenhouptWeight_dual_iff hpq hwμ.1 hwμ.2.1).mpr hwμ
  have hdualγ : IsMuckenhouptWeight (volume : Measure ℝ) q
      (fun y ↦ realPowerWeight γ y ^ (-(1 / (p - 1)))) :=
    (isMuckenhouptWeight_dual_iff hpq hwγ.1 hwγ.2.1).mpr hwγ
  have hball_fin : ∀ {u : ℝ → ℝ≥0∞}, IsMuckenhouptWeight (volume : Measure ℝ) p u →
      ∫⁻ y in ball (0 : ℝ) T, u y < ∞ := fun hu ↦ by
    have h := hu.withDensity_ball_lt_top hp (x := (0 : ℝ)) hT measure_ball_lt_top
    rwa [withDensity_apply _ measurableSet_ball] at h
  have hball_dual_fin : ∀ {u : ℝ → ℝ≥0∞}, IsMuckenhouptWeight (volume : Measure ℝ) q u →
      ∫⁻ y in ball (0 : ℝ) T, u y < ∞ := fun hu ↦ by
    have h := hu.withDensity_ball_lt_top hpq.symm.lt (x := (0 : ℝ)) hT measure_ball_lt_top
    rwa [withDensity_apply _ measurableSet_ball] at h
  let I₁ : ℝ≥0∞ :=
    (ENNReal.ofReal c₂ * ∫⁻ y in ball (0 : ℝ) T, realPowerWeight μ y) +
      (ENNReal.ofReal d₂ * ∫⁻ y in ball (0 : ℝ) T, realPowerWeight γ y)
  let I₂ : ℝ≥0∞ :=
    (ENNReal.ofReal (c₁ ^ (-(1 / (p - 1)))) *
      ∫⁻ y in ball (0 : ℝ) T, realPowerWeight μ y ^ (-(1 / (p - 1)))) +
    (ENNReal.ofReal (d₁ ^ (-(1 / (p - 1)))) *
      ∫⁻ y in ball (0 : ℝ) T, realPowerWeight γ y ^ (-(1 / (p - 1))))
  let K : ℝ≥0∞ :=
    max (max (ENNReal.ofReal (c₂ / c₁) * A_μ) (ENNReal.ofReal (d₂ / d₁) * A_γ))
      ((ENNReal.ofReal (2 / T) * I₁) * (ENNReal.ofReal (2 / T) * I₂) ^ (p - 1))
  have hK_lt : K < ∞ := by
    have hI₁_lt : I₁ < ∞ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hball_fin hwμ),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hball_fin hwγ)⟩
    have hI₂_lt : I₂ < ∞ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hball_dual_fin hdualμ),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hball_dual_fin hdualγ)⟩
    refine max_lt (max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwμ.2.2)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwγ.2.2)) ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₁_lt)
      (ENNReal.rpow_lt_top_of_nonneg hp1.le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI₂_lt).ne)
  refine ⟨hw_meas, hw_pos, ?_⟩
  rw [muckenhouptConst_restrict_Ioo_eq_iSup hT hp w]
  refine (iSup₂_le fun c d ↦ iSup₂_le fun hc hcd ↦ iSup_le fun hd ↦ ?_).trans_lt hK_lt
  rcases le_or_gt d (3 * T / 4) with hd_le | hd_gt
  · have hball : ball ((c + d) / 2) ((d - c) / 2) = Ioo c d := by
      rw [Real.ball_eq_Ioo]; congr 1 <;> ring
    have hμ_prod :
        (⨍⁻ y in Ioo c d, realPowerWeight μ y) *
          (⨍⁻ y in Ioo c d, realPowerWeight μ y ^ (-(1 / (p - 1)))) ^ (p - 1) ≤ A_μ := by
      rw [← hball]
      exact mul_rpow_setLAverage_le_muckenhouptConst volume p (realPowerWeight μ) _
        (half_pos (sub_pos.mpr hcd))
    exact (setLAverage_Ioo_mul_rpow_le_of_pointwise hp hc₁_pos
      (hc₁_pos.le.trans (min_le_max)) (fun y hy ↦ hleft_pt1 y (Ioo_subset_Ioo hc hd_le hy))
      (fun y hy ↦ hleft_pt2 y (Ioo_subset_Ioo hc hd_le hy))).trans
      ((mul_le_mul_right hμ_prod _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  · rcases le_or_gt (T / 4) c with hc_ge | hc_lt
    · exact (setLAverage_Ioo_mul_rpow_le_of_pointwise hp hd₁_pos
        (hd₁_pos.le.trans (min_le_max)) (fun y hy ↦ hright_pt1 y (Ioo_subset_Ioo hc_ge hd hy))
        (fun y hy ↦ hright_pt2 y (Ioo_subset_Ioo hc_ge hd hy))).trans
        ((mul_le_mul_right (setLAverage_sub_left_realPowerWeight_le p hcd) _).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    · have hlen_ge : T / 2 ≤ d - c := by linarith
      have hsub1 : Ioo 0 (T / 2) ⊆ ball (0 : ℝ) T := fun y hy ↦ by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hmp := Measure.measurePreserving_sub_left volume T
      have hemb := (Homeomorph.subLeft T).measurableEmbedding
      have hrefl_int : ∀ u : ℝ → ℝ≥0∞,
          ∫⁻ y in Ioo (T / 2) T, u (T - y) ≤ ∫⁻ z in ball (0 : ℝ) T, u z := fun u ↦ by
        have hpre_eq : (fun y : ℝ ↦ T - y) ⁻¹' Ioo 0 (T / 2) = Ioo (T / 2) T := by
          ext y; simp only [mem_preimage, mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        rw [← hpre_eq]
        exact (hmp.setLIntegral_comp_preimage_emb hemb u (Ioo 0 (T / 2))).trans_le
          (lintegral_mono_set hsub1)
      have hInt1_left : ∫⁻ y in Ioo 0 (T / 2), w y ≤
          ENNReal.ofReal c₂ * ∫⁻ y in ball (0 : ℝ) T, realPowerWeight μ y :=
        ((setLIntegral_mono' measurableSet_Ioo fun y hy ↦
            hleft_pt1 y (Ioo_subset_Ioo_right (by linarith) hy)).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
          (mul_le_mul_right (lintegral_mono_set hsub1) _)
      have hInt1_right : ∫⁻ y in Ioo (T / 2) T, w y ≤
          ENNReal.ofReal d₂ * ∫⁻ z in ball (0 : ℝ) T, realPowerWeight γ z :=
        ((setLIntegral_mono' measurableSet_Ioo fun y hy ↦
            hright_pt1 y (Ioo_subset_Ioo_left (by linarith) hy)).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
          (mul_le_mul_right (hrefl_int (realPowerWeight γ)) _)
      have hInt1 : ∫⁻ y in Ioo 0 T, w y ≤ I₁ := by
        rw [setLIntegral_Ioo_split (half_pos hT).le (half_le_self hT.le)]
        exact add_le_add hInt1_left hInt1_right
      have hInt2_left : ∫⁻ y in Ioo 0 (T / 2), w y ^ (-(1 / (p - 1))) ≤
          ENNReal.ofReal (c₁ ^ (-(1 / (p - 1)))) *
            ∫⁻ y in ball (0 : ℝ) T, realPowerWeight μ y ^ (-(1 / (p - 1))) :=
        ((setLIntegral_mono' measurableSet_Ioo fun y hy ↦
            hleft_pt2 y (Ioo_subset_Ioo_right (by linarith) hy)).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
          (mul_le_mul_right (lintegral_mono_set hsub1) _)
      have hInt2_right : ∫⁻ y in Ioo (T / 2) T, w y ^ (-(1 / (p - 1))) ≤
          ENNReal.ofReal (d₁ ^ (-(1 / (p - 1)))) *
            ∫⁻ z in ball (0 : ℝ) T, realPowerWeight γ z ^ (-(1 / (p - 1))) :=
        ((setLIntegral_mono' measurableSet_Ioo fun y hy ↦
            hright_pt2 y (Ioo_subset_Ioo_left (by linarith) hy)).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
          (mul_le_mul_right (hrefl_int fun z ↦ realPowerWeight γ z ^ (-(1 / (p - 1)))) _)
      have hInt2 : ∫⁻ y in Ioo 0 T, w y ^ (-(1 / (p - 1))) ≤ I₂ := by
        rw [setLIntegral_Ioo_split (half_pos hT).le (half_le_self hT.le)]
        exact add_le_add hInt2_left hInt2_right
      have hvol_ge : ENNReal.ofReal (T / 2) ≤ ENNReal.ofReal (d - c) :=
        ENNReal.ofReal_le_ofReal hlen_ge
      have hdiv_T2 : ∀ X : ℝ≥0∞,
          X / ENNReal.ofReal (T / 2) = ENNReal.ofReal (2 / T) * X := fun X ↦ by
        rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (half_pos hT)]
        congr 2; field_simp [hT.ne']
      have havg1 : ⨍⁻ y in Ioo c d, w y ≤ ENNReal.ofReal (2 / T) * I₁ := by
        rw [setLAverage_eq, Real.volume_Ioo]
        exact (ENNReal.div_le_div (lintegral_mono_set (Ioo_subset_Ioo hc hd)) hvol_ge).trans
          (by rw [hdiv_T2]; exact mul_le_mul_right hInt1 _)
      have havg2 : ⨍⁻ y in Ioo c d, w y ^ (-(1 / (p - 1))) ≤ ENNReal.ofReal (2 / T) * I₂ := by
        rw [setLAverage_eq, Real.volume_Ioo]
        exact (ENNReal.div_le_div (lintegral_mono_set (Ioo_subset_Ioo hc hd)) hvol_ge).trans
          (by rw [hdiv_T2]; exact mul_le_mul_right hInt2 _)
      exact (mul_le_mul' havg1 (ENNReal.rpow_le_rpow havg2 hp1.le)).trans (le_max_right _ _)

end ConcreteWeights

end MeasureTheory

end
