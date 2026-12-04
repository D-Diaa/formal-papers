module

public import PaperLib.Dynamics.Ergodic.MaximalLargeDeviations.YoungTower
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Return-Count Tail Bounds, Local Large Deviations, and Moving-Window Extrema

Return-count estimates on discrete Young towers and abstract Erdős–Rényi moving-window laws under
local large deviation principles, proved under standard Lean axioms.

## Main declarations

- `Dynamics.YoungTower.returnCount`, `Dynamics.YoungTower.baseProj_map_iterate`,
  `Dynamics.YoungTower.lt_returnCount_add_one_mul`, `Dynamics.YoungTower.goodReturnSet`,
  `Dynamics.YoungTower.measureReal_compl_goodReturnSet_le`.
- `Dynamics.HasLocalLDP`, `Dynamics.HasLocalLDP.rate_pos_of_ne_zero`,
  `Dynamics.HasLocalLDP.strictMonoOn_nonneg`, `Dynamics.HasLocalLDP.strictAntiOn_nonpos`,
  `Dynamics.HasLocalLDP.neg`, `Dynamics.HasLocalLDP.comp_semiconj`,
  `Dynamics.HasLocalLDP.comp_semiconj_of_quasiMeasurePreserving`, `Dynamics.HasLocalLDP.pullback`.
- `Dynamics.movingWindowMax`, `Dynamics.movingWindowMin`, `Dynamics.erdosRenyiWindow`,
  `Dynamics.tendsto_erdosRenyiWindow_atTop`.
- `Dynamics.HasLocalLDP.ae_eventually_movingWindowMax_div_le`,
  `Dynamics.HasLocalLDP.ae_limsup_movingWindowMax_div_le`,
  `Dynamics.ae_eventually_le_movingWindowMax_div_of_summable`,
  `Dynamics.ae_le_liminf_movingWindowMax_div_of_summable`,
  `Dynamics.HasLocalLDP.ae_tendsto_movingWindowMax_div_of_summable`,
  `Dynamics.HasLocalLDP.ae_tendsto_movingWindowMax_div_of_decorrelation`.
-/

@[expose] public section

open Filter Function MeasureTheory Set PaperLib.Dynamics
open scoped ENNReal Pointwise Topology

namespace Dynamics

private lemma measureReal_biUnion_preimage_iterate_le {M : Type*} [MeasurableSpace M]
    {T : M → M} {μ : Measure M} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {s : Set M} (hs : NullMeasurableSet s μ) (n : ℕ) :
    μ.real (⋃ j ∈ Finset.range n, (T^[j]) ⁻¹' s) ≤ (n : ℝ) * μ.real s := by
  have hle : μ (⋃ j ∈ Finset.range n, (T^[j]) ⁻¹' s) ≤ (n : ℝ≥0∞) * μ s := by
    calc μ (⋃ j ∈ Finset.range n, (T^[j]) ⁻¹' s)
        ≤ ∑ j ∈ Finset.range n, μ ((T^[j]) ⁻¹' s) := measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ Finset.range n, μ s :=
          Finset.sum_congr rfl fun j _ ↦ (hT.iterate j).measure_preimage hs
      _ = (n : ℝ≥0∞) * μ s := by simp [nsmul_eq_mul]
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  exact hto

private lemma summable_of_eventually_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : Summable g)
    (hle : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ g n) : Summable f := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  rw [← summable_nat_add_iff N₀] at hg ⊢
  exact Summable.of_nonneg_of_le (fun _ ↦ hf _) (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) hg

/-! ### Base-return counter and stretched-exponential return-count tail bound -/

namespace YoungTower

open PaperLib.Dynamics.YoungTower

section ReturnCount

variable {X : Type*} {R : X → ℕ}

/-- Number of returns of the tower orbit of `p` to the base slice `{ q | q.level = 0 }` during
steps `1, ..., k`. -/
def returnCount (f : X → X) (hR : ∀ x, 1 ≤ R x) (k : ℕ) (p : YoungTower R) : ℕ :=
  ((Finset.range k).filter fun r ↦ ((map f hR)^[r + 1] p).level = 0).card

lemma returnCount_def (f : X → X) (hR : ∀ x, 1 ≤ R x) (k : ℕ) (p : YoungTower R) :
    returnCount f hR k p =
      ((Finset.range k).filter fun r ↦ ((map f hR)^[r + 1] p).level = 0).card := rfl

@[simp]
lemma returnCount_zero (f : X → X) (hR : ∀ x, 1 ≤ R x) (p : YoungTower R) :
    returnCount f hR 0 p = 0 := rfl

lemma returnCount_succ (f : X → X) (hR : ∀ x, 1 ≤ R x) (k : ℕ) (p : YoungTower R) :
    returnCount f hR (k + 1) p =
      returnCount f hR k p + if ((map f hR)^[k + 1] p).level = 0 then 1 else 0 := by
  rw [returnCount_def, returnCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem fun hm ↦
      Nat.lt_irrefl k (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  · rfl

lemma returnCount_mono (f : X → X) (hR : ∀ x, 1 ≤ R x) (p : YoungTower R) :
    Monotone fun k ↦ returnCount f hR k p := fun _ _ hle ↦
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))

lemma returnCount_le (f : X → X) (hR : ∀ x, 1 ≤ R x) (k : ℕ) (p : YoungTower R) :
    returnCount f hR k p ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)

/-- Column iteration formula: after `k` steps of the tower map `YoungTower.map f hR`, the base
coordinate equals `f^[returnCount f hR k p] p.baseProj`. -/
theorem baseProj_map_iterate (f : X → X) (hR : ∀ x, 1 ≤ R x) (k : ℕ) (p : YoungTower R) :
    ((map f hR)^[k] p).baseProj = f^[returnCount f hR k p] p.baseProj := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [returnCount_succ, iterate_succ_apply']
    set q := (map f hR)^[k] p
    by_cases hlt : q.level + 1 < R q.baseProj
    · rw [map_of_lt f hR hlt]; simpa using ih
    · rw [map_of_not_lt f hR hlt]
      simp only [level_baseIncl, baseProj_baseIncl, ↓reduceIte, ih, iterate_succ_apply']

private lemma add_level_le_returnCount_mul_add_level (f : X → X) (hR : ∀ x, 1 ≤ R x)
    {k L : ℕ} {p : YoungTower R} (hL : ∀ r < k, R ((map f hR)^[r] p).baseProj ≤ L) :
    k + p.level ≤ returnCount f hR k p * L + ((map f hR)^[k] p).level := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun r hr ↦ hL r (Nat.lt_succ_of_lt hr)
    have hLk := hL k (Nat.lt_succ_self k)
    rw [returnCount_succ, iterate_succ_apply']
    set q := (map f hR)^[k] p
    by_cases hlt : q.level + 1 < R q.baseProj
    · rw [map_of_lt f hR hlt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]; omega
    · rw [map_of_not_lt f hR hlt]; simp only [level_baseIncl, ↓reduceIte, add_zero]
      have hq := level_lt q
      have hmul := Nat.add_one_mul (returnCount f hR k p) L
      omega

/-- Excursion pigeonhole bound: if every column visited during steps `0, ..., k` has height at most
`L`, then `k < (returnCount f hR k p + 1) * L`. -/
theorem lt_returnCount_add_one_mul (f : X → X) (hR : ∀ x, 1 ≤ R x)
    {k L : ℕ} {p : YoungTower R} (hL : ∀ r ≤ k, R ((map f hR)^[r] p).baseProj ≤ L) :
    k < (returnCount f hR k p + 1) * L := by
  have h1 := add_level_le_returnCount_mul_add_level f hR (fun r hr ↦ hL r hr.le)
  have h2 : ((map f hR)^[k] p).level < L := lt_of_lt_of_le (level_lt _) (hL k le_rfl)
  have hmul := Nat.add_one_mul (returnCount f hR k p) L
  omega

/-- Stretched-exponential good return-count set: points whose base-return count at every time
`k ≥ m` is at least `⌊√k / 2⌋`. -/
def goodReturnSet (f : X → X) (hR : ∀ x, 1 ≤ R x) (m : ℕ) : Set (YoungTower R) :=
  { p | ∀ k ≥ m, Nat.floor (Real.sqrt (k : ℝ) / 2) ≤ returnCount f hR k p }

lemma goodReturnSet_def (f : X → X) (hR : ∀ x, 1 ≤ R x) (m : ℕ) :
    goodReturnSet f hR m =
      { p | ∀ k ≥ m, Nat.floor (Real.sqrt (k : ℝ) / 2) ≤ returnCount f hR k p } := rfl

@[simp, grind =]
lemma mem_goodReturnSet_iff {f : X → X} {hR : ∀ x, 1 ≤ R x} {m : ℕ} {p : YoungTower R} :
    p ∈ goodReturnSet f hR m ↔
      ∀ k ≥ m, Nat.floor (Real.sqrt (k : ℝ) / 2) ≤ returnCount f hR k p := Iff.rfl

lemma goodReturnSet_mono (f : X → X) (hR : ∀ x, 1 ≤ R x) :
    Monotone (goodReturnSet f hR) := fun _ _ hle _ hp k hk ↦ hp k (hle.trans hk)

end ReturnCount

section ReturnCountMeasure

variable {X : Type*} [MeasurableSpace X]

@[fun_prop]
lemma measurable_returnCount {R : X → ℕ} {f : X → X} (hf : Measurable f) (hRm : Measurable R)
    (hR : ∀ x, 1 ≤ R x) (k : ℕ) : Measurable (returnCount f hR k) := by
  induction k with
  | zero => rw [show returnCount f hR 0 = fun _ ↦ 0 from funext (returnCount_zero f hR)]; fun_prop
  | succ k ih =>
    rw [show returnCount f hR (k + 1) =
        fun p ↦ returnCount f hR k p + if ((map f hR)^[k + 1] p).level = 0 then 1 else 0 from
      funext (returnCount_succ f hR k)]
    exact ih.add (Measurable.ite
      ((measurable_level.comp ((measurable_map hf hRm hR).iterate (k + 1)))
        (measurableSet_singleton 0)) measurable_const measurable_const)

lemma measurableSet_goodReturnSet {R : X → ℕ} {f : X → X} (hf : Measurable f) (hRm : Measurable R)
    (hR : ∀ x, 1 ≤ R x) (m : ℕ) : MeasurableSet (goodReturnSet f hR m) := by
  rw [show goodReturnSet f hR m = ⋂ k : ℕ, ⋂ (_ : m ≤ k),
      { p : YoungTower R | Nat.floor (Real.sqrt (k : ℝ) / 2) ≤ returnCount f hR k p } from
    Set.ext fun p ↦ by simp [mem_goodReturnSet_iff]]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (measurable_returnCount hf hRm hR k)

private lemma summable_nat_succ_mul_rpow_sqrt {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ Real.sqrt (k : ℝ) := by
  set α : ℝ := -Real.log r
  have hα : 0 < α := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  refine summable_of_eventually_le (fun _ ↦ by positivity)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (1440 / α ^ 6)) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_lb : α ^ 6 * (k : ℝ) ^ 3 / 720 ≤ Real.exp (α * Real.sqrt (k : ℝ)) := by
    rw [show α ^ 6 * (k : ℝ) ^ 3 / 720 =
        (α * Real.sqrt (k : ℝ)) ^ 6 / (Nat.factorial 6 : ℝ) by
      rw [show (α * Real.sqrt (k : ℝ)) ^ 6 = α ^ 6 * (Real.sqrt (k : ℝ) ^ 2) ^ 3 by ring,
        Real.sq_sqrt hk_pos.le]; norm_num [Nat.factorial]]
    exact Real.pow_div_factorial_le_exp (α * Real.sqrt (k : ℝ))
      (mul_nonneg hα.le (Real.sqrt_nonneg _)) 6
  have hrpow : r ^ Real.sqrt (k : ℝ) ≤ (720 / α ^ 6) * (1 / (k : ℝ) ^ 3) := by
    rw [Real.rpow_def_of_pos hr_pos, show Real.log r * Real.sqrt (k : ℝ) =
        -(α * Real.sqrt (k : ℝ)) by simp only [α]; ring, Real.exp_neg]
    calc (Real.exp (α * Real.sqrt (k : ℝ)))⁻¹ ≤ (α ^ 6 * (k : ℝ) ^ 3 / 720)⁻¹ :=
          inv_anti₀ (by positivity) hexp_lb
      _ = (720 / α ^ 6) * (1 / (k : ℝ) ^ 3) := by field_simp
  calc ((k : ℝ) + 1) * r ^ Real.sqrt (k : ℝ)
      ≤ (2 * (k : ℝ)) * ((720 / α ^ 6) * (1 / (k : ℝ) ^ 3)) :=
        mul_le_mul (by linarith) hrpow (by positivity) (by positivity)
    _ = (1440 / α ^ 6) * (1 / (k : ℝ) ^ 2) := by field_simp; ring

private lemma floor_half_sqrt_sq_le (k : ℕ) :
    Nat.floor (Real.sqrt (k : ℝ) / 2) * Nat.floor (Real.sqrt (k : ℝ) / 2) ≤ k := by
  have hle : (Nat.floor (Real.sqrt (k : ℝ) / 2) : ℝ) ≤ Real.sqrt (k : ℝ) / 2 :=
    Nat.floor_le (by positivity)
  have hsq : ((Nat.floor (Real.sqrt (k : ℝ) / 2) * Nat.floor (Real.sqrt (k : ℝ) / 2) : ℕ) : ℝ) ≤
      (k : ℝ) := by
    push_cast
    calc (Nat.floor (Real.sqrt (k : ℝ) / 2) : ℝ) * (Nat.floor (Real.sqrt (k : ℝ) / 2) : ℝ)
        ≤ (Real.sqrt (k : ℝ) / 2) * (Real.sqrt (k : ℝ) / 2) :=
          mul_le_mul hle hle (Nat.cast_nonneg _) (by positivity)
      _ = (k : ℝ) / 4 := by rw [show Real.sqrt (k : ℝ) / 2 * (Real.sqrt (k : ℝ) / 2) =
          Real.sqrt (k : ℝ) ^ 2 / 4 by ring, Real.sq_sqrt (Nat.cast_nonneg k)]
      _ ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact_mod_cast hsq

private lemma rpow_half_sqrt_bound {β₂ βstar : ℝ} (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (hβstar_gt : Real.sqrt β₂ < βstar) (k : ℕ) :
    β₂ ^ Nat.floor (Real.sqrt (k : ℝ) / 2) ≤
      β₂⁻¹ * ((Real.sqrt β₂ / βstar) ^ Real.sqrt (k : ℝ) * βstar ^ Real.sqrt (k : ℝ)) := by
  set L := Nat.floor (Real.sqrt (k : ℝ) / 2)
  have hβstar_pos : 0 < βstar := (Real.sqrt_pos.mpr hβ₂_pos).trans hβstar_gt
  have h1 : β₂ ^ (L + 1) ≤ β₂ ^ (Real.sqrt (k : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hβ₂_pos hβ₂_lt.le
      (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have h2 : β₂ ^ (Real.sqrt (k : ℝ) / 2) =
      (Real.sqrt β₂ / βstar) ^ Real.sqrt (k : ℝ) * βstar ^ Real.sqrt (k : ℝ) := by
    rw [← Real.mul_rpow (div_nonneg (Real.sqrt_nonneg _) hβstar_pos.le) hβstar_pos.le,
      div_mul_cancel₀ _ hβstar_pos.ne', Real.sqrt_eq_rpow β₂, ← Real.rpow_mul hβ₂_pos.le]
    congr 1; ring
  calc β₂ ^ L = β₂⁻¹ * β₂ ^ (L + 1) := by rw [pow_succ']; field_simp
    _ ≤ β₂⁻¹ * β₂ ^ (Real.sqrt (k : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ₂_pos.le)
    _ = β₂⁻¹ * ((Real.sqrt β₂ / βstar) ^ Real.sqrt (k : ℝ) * βstar ^ Real.sqrt (k : ℝ)) := by
        rw [h2]

/-- Stretched-exponential return-count tail bound on a Young tower: if the tower return-time tail
decays geometrically with rate `β₂ ∈ (0, 1)`, then for every `βstar ∈ (√β₂, 1)` there exists
`Cstar > 0` such that `(measure ν R).real (goodReturnSet f hR m)ᶜ ≤ Cstar * βstar ^ √m` for all
`m : ℕ`. -/
theorem measureReal_compl_goodReturnSet_le {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → X} {R : X → ℕ}
    (hfm : MeasurePreserving f ν ν) (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x)
    (hInt : Integrable (fun x ↦ (R x : ℝ)) ν)
    {C₂ β₂ βstar : ℝ} (hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ, (measure ν R).real { p | j < R p.baseProj } ≤ C₂ * β₂ ^ j)
    (hβstar_gt : Real.sqrt β₂ < βstar) (hβstar_lt : βstar < 1) :
    ∃ Cstar > 0, ∀ m : ℕ,
      (measure ν R).real (goodReturnSet f hR m)ᶜ ≤ Cstar * βstar ^ Real.sqrt (m : ℝ) := by
  have : IsProbabilityMeasure (measure ν R) := isProbabilityMeasure_measure hRm hR hInt
  have hF : MeasurePreserving (map f hR) (measure ν R) (measure ν R) :=
    measurePreserving_map hfm hRm hR
  have hsqrt_pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂_pos
  have hβstar_pos : 0 < βstar := hsqrt_pos.trans hβstar_gt
  set r : ℝ := Real.sqrt β₂ / βstar
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) * r ^ Real.sqrt (k : ℝ)
  have hg_sum : Summable g :=
    summable_nat_succ_mul_rpow_sqrt (div_pos hsqrt_pos hβstar_pos)
      ((div_lt_one hβstar_pos).mpr hβstar_gt)
  have hS_pos : 0 < ∑' k : ℕ, g k :=
    lt_of_lt_of_le (by simp [g] : (0 : ℝ) < g 0) (hg_sum.le_tsum 0 fun _ _ ↦ by positivity)
  refine ⟨(C₂ / β₂) * (∑' k : ℕ, g k), by positivity, fun m ↦ ?_⟩
  have hstep : ∀ k : ℕ,
      measure ν R { p : YoungTower R | returnCount f hR k p < Nat.floor (Real.sqrt (k : ℝ) / 2) } ≤
        ENNReal.ofReal ((C₂ / β₂) * g k * βstar ^ Real.sqrt (k : ℝ)) := fun k ↦ by
    set L := Nat.floor (Real.sqrt (k : ℝ) / 2)
    have hsub : { p : YoungTower R | returnCount f hR k p < L } ⊆
        ⋃ j ∈ Finset.range (k + 1), (map f hR)^[j] ⁻¹' { q : YoungTower R | L < R q.baseProj } := by
      intro p hp; by_contra hnot
      refine not_lt_of_ge ((Nat.mul_le_mul_right L hp).trans (floor_half_sqrt_sq_le k))
        (lt_returnCount_add_one_mul f hR fun j hj ↦ ?_)
      by_contra hgt
      exact hnot (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        not_le.mp hgt⟩)
    have hA_meas : MeasurableSet { q : YoungTower R | L < R q.baseProj } :=
      measurableSet_lt measurable_const (hRm.comp measurable_baseProj)
    have hreal_le : (measure ν R).real { p : YoungTower R | returnCount f hR k p < L } ≤
        (C₂ / β₂) * g k * βstar ^ Real.sqrt (k : ℝ) := by
      have h1 : (measure ν R).real { p : YoungTower R | returnCount f hR k p < L } ≤
          ((k : ℝ) + 1) * (measure ν R).real { q : YoungTower R | L < R q.baseProj } := by
        simpa [Nat.cast_add, Nat.cast_one] using (measureReal_mono hsub (measure_ne_top _ _)).trans
          (measureReal_biUnion_preimage_iterate_le hF hA_meas.nullMeasurableSet (k + 1))
      calc (measure ν R).real { p : YoungTower R | returnCount f hR k p < L }
          ≤ ((k : ℝ) + 1) * (C₂ * β₂ ^ L) :=
            h1.trans (mul_le_mul_of_nonneg_left (htail L) (by positivity))
        _ ≤ ((k : ℝ) + 1) *
              (C₂ * (β₂⁻¹ * (r ^ Real.sqrt (k : ℝ) * βstar ^ Real.sqrt (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (rpow_half_sqrt_bound hβ₂_pos hβ₂_lt hβstar_gt k) hC₂.le)
              (by positivity)
        _ = (C₂ / β₂) * g k * βstar ^ Real.sqrt (k : ℝ) := by simp only [g]; ring
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hreal_le
  have hcompl : (goodReturnSet f hR m)ᶜ =
      ⋃ j : ℕ, { p : YoungTower R |
        returnCount f hR (m + j) p < Nat.floor (Real.sqrt ((m + j : ℕ) : ℝ) / 2) } := by
    ext p
    simp only [Set.mem_compl_iff, mem_goodReturnSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_forall, not_le]
    exact ⟨fun ⟨k, hmk, hlt⟩ ↦ ⟨k - m, by rwa [Nat.add_sub_of_le hmk]⟩,
      fun ⟨j, hlt⟩ ↦ ⟨m + j, Nat.le_add_right m j, hlt⟩⟩
  have hmeas_compl : measure ν R (goodReturnSet f hR m)ᶜ ≤
      ENNReal.ofReal ((C₂ / β₂) * (∑' k : ℕ, g k) * βstar ^ Real.sqrt (m : ℝ)) := by
    calc measure ν R (goodReturnSet f hR m)ᶜ
        ≤ ∑' j : ℕ, measure ν R { p : YoungTower R |
            returnCount f hR (m + j) p < Nat.floor (Real.sqrt ((m + j : ℕ) : ℝ) / 2) } := by
          rw [hcompl]; exact measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((C₂ / β₂) * g (m + j) * βstar ^ Real.sqrt (m : ℝ)) := by
          refine tsum_le_tsum fun j ↦ (hstep (m + j)).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hβstar_pos hβstar_lt.le
            (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right m j))) (by positivity)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((C₂ / β₂) * g k * βstar ^ Real.sqrt (m : ℝ)) :=
          tsum_comp_le_tsum_of_injective (add_right_injective m)
            fun k ↦ ENNReal.ofReal ((C₂ / β₂) * g k * βstar ^ Real.sqrt (m : ℝ))
      _ = ENNReal.ofReal ((C₂ / β₂) * (∑' k : ℕ, g k) * βstar ^ Real.sqrt (m : ℝ)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((hg_sum.mul_left (C₂ / β₂)).mul_right _), tsum_mul_right, tsum_mul_left]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_compl).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end ReturnCountMeasure

end YoungTower

/-! ### Local large deviation principle and moving-window extrema -/

section LocalLDP

private lemma measurable_birkhoffSum {M : Type*} [MeasurableSpace M] {T : M → M} {φ : M → ℝ}
    (hT : Measurable T) (hφ : Measurable φ) (n : ℕ) : Measurable (birkhoffSum T φ n) := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact measurable_const
  | succ n ih => rw [birkhoffSum_succ]; exact ih.add (hφ.comp (hT.iterate n))

private lemma aemeasurable_birkhoffSum {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M}
    {φ : M → ℝ} (hT : QuasiMeasurePreserving T μ μ) (hφ : AEMeasurable φ μ) (n : ℕ) :
    AEMeasurable (birkhoffSum T φ n) μ := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact aemeasurable_const
  | succ n ih => rw [birkhoffSum_succ]; exact ih.add (hφ.comp_quasiMeasurePreserving (hT.iterate n))

/-- Local large deviation principle on an open convex neighborhood `U` of `0` with strictly convex
rate function `I` for the Birkhoff sums of a centered `L¹(μ)` observable `φ` under `(T, μ)`. -/
structure HasLocalLDP {M : Type*} [MeasurableSpace M] (T : M → M) (μ : Measure M)
    (φ : M → ℝ) (U : Set ℝ) (I : ℝ → ℝ) : Prop where
  /-- The rate domain `U` is open in `ℝ`. -/
  isOpen_U : IsOpen U
  /-- The rate domain `U` is convex in `ℝ`. -/
  convex_U : Convex ℝ U
  /-- The origin `0` belongs to `U`. -/
  zero_mem_U : (0 : ℝ) ∈ U
  /-- The observable `φ` is `μ`-integrable. -/
  integrable_φ : Integrable φ μ
  /-- The observable `φ` is centered (`∫ φ dμ = 0`). -/
  integral_eq_zero : ∫ x, φ x ∂μ = 0
  /-- The rate function `I` is strictly convex on `U`. -/
  strictConvexOn_I : StrictConvexOn ℝ U I
  /-- The rate function vanishes at `0`. -/
  rate_zero : I 0 = 0
  /-- The rate function is nonnegative on `U`. -/
  rate_nonneg : ∀ α ∈ U, 0 ≤ I α
  /-- Upper-tail probabilities are eventually strictly positive for every `α ∈ U` with `α > 0`. -/
  pos_tail_pos : ∀ α ∈ U, 0 < α →
    ∀ᶠ n : ℕ in Filter.atTop, 0 < μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }
  /-- Logarithmic upper-tail asymptotics at rate `-I α` for `α ∈ U` with `α > 0`. -/
  tendsto_pos : ∀ α ∈ U, 0 < α →
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }))
      Filter.atTop (nhds (-I α))
  /-- Lower-tail probabilities are eventually strictly positive for every `α ∈ U` with `α < 0`. -/
  neg_tail_pos : ∀ α ∈ U, α < 0 →
    ∀ᶠ n : ℕ in Filter.atTop, 0 < μ.real { x | birkhoffSum T φ n x ≤ (n : ℝ) * α }
  /-- Logarithmic lower-tail asymptotics at rate `-I α` for `α ∈ U` with `α < 0`. -/
  tendsto_neg : ∀ α ∈ U, α < 0 →
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (μ.real { x | birkhoffSum T φ n x ≤ (n : ℝ) * α }))
      Filter.atTop (nhds (-I α))

namespace HasLocalLDP

variable {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M}
  {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ}

/-- Strict positivity of the rate function `I` away from `0` on `U`. -/
theorem rate_pos_of_ne_zero (h : HasLocalLDP T μ φ U I) {α : ℝ} (hαU : α ∈ U) (hα : α ≠ 0) :
    0 < I α := by
  have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • α ∈ U :=
    h.convex_U h.zero_mem_U hαU (by norm_num) (by norm_num) (by norm_num)
  have hlt := h.strictConvexOn_I.2 h.zero_mem_U hαU hα.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hnn := h.rate_nonneg _ hmid
  simp only [smul_eq_mul, h.rate_zero, mul_zero, zero_add] at hlt hnn
  linarith

/-- The rate function `I` is strictly increasing on `U ∩ [0, ∞)`. -/
theorem strictMonoOn_nonneg (h : HasLocalLDP T μ φ U I) :
    StrictMonoOn I (U ∩ Set.Ici 0) := by
  rintro a ⟨haU, ha0⟩ b ⟨hbU, _⟩ hab
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · rw [h.rate_zero]; exact h.rate_pos_of_ne_zero hbU hab.ne'
  · have hb_pos : 0 < b := ha_pos.trans hab
    have hlt := h.strictConvexOn_I.2 h.zero_mem_U hbU hb_pos.ne
      (sub_pos.mpr ((div_lt_one hb_pos).mpr hab)) (div_pos ha_pos hb_pos) (sub_add_cancel 1 (a / b))
    rw [show (1 - a / b) • (0 : ℝ) + (a / b) • b = a by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ a hb_pos.ne'] at hlt
    simp only [smul_eq_mul, h.rate_zero, mul_zero, zero_add] at hlt
    exact hlt.trans
      (by nlinarith [h.rate_pos_of_ne_zero hbU hb_pos.ne', (div_lt_one hb_pos).mpr hab])

/-- The rate function `I` is strictly decreasing on `U ∩ (-∞, 0]`. -/
theorem strictAntiOn_nonpos (h : HasLocalLDP T μ φ U I) :
    StrictAntiOn I (U ∩ Set.Iic 0) := by
  rintro a ⟨haU, _⟩ b ⟨hbU, hb0⟩ hab
  rcases eq_or_lt_of_le hb0 with rfl | hb_neg
  · rw [h.rate_zero]; exact h.rate_pos_of_ne_zero haU hab.ne
  · have ha_neg : a < 0 := hab.trans hb_neg
    have hlt := h.strictConvexOn_I.2 h.zero_mem_U haU ha_neg.ne'
      (sub_pos.mpr ((div_lt_one_of_neg ha_neg).mpr hab))
      (div_pos_of_neg_of_neg hb_neg ha_neg) (sub_add_cancel 1 (b / a))
    rw [show (1 - b / a) • (0 : ℝ) + (b / a) • a = b by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ b ha_neg.ne] at hlt
    simp only [smul_eq_mul, h.rate_zero, mul_zero, zero_add] at hlt
    exact hlt.trans
      (by nlinarith [h.rate_pos_of_ne_zero haU ha_neg.ne, (div_lt_one_of_neg ha_neg).mpr hab])

/-- Negation symmetry of the local large deviation principle: `-φ` satisfies a local LDP on `-U`
with reflected rate function `α ↦ I (-α)`. -/
theorem neg (h : HasLocalLDP T μ φ U I) :
    HasLocalLDP T μ (-φ) (-U) (fun α ↦ I (-α)) := by
  have hpos_set : ∀ (α : ℝ) (n : ℕ), { x | (n : ℝ) * α ≤ birkhoffSum T (-φ) n x } =
      { x | birkhoffSum T φ n x ≤ (n : ℝ) * (-α) } := fun α n ↦ Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, birkhoffSum_neg_apply, mul_neg, le_neg]
  have hneg_set : ∀ (α : ℝ) (n : ℕ), { x | birkhoffSum T (-φ) n x ≤ (n : ℝ) * α } =
      { x | (n : ℝ) * (-α) ≤ birkhoffSum T φ n x } := fun α n ↦ Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, birkhoffSum_neg_apply, mul_neg, neg_le]
  refine ⟨h.isOpen_U.neg, h.convex_U.neg, by simpa using h.zero_mem_U, h.integrable_φ.neg,
    by simp [integral_neg, h.integral_eq_zero],
    ⟨h.convex_U.neg, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩,
    by simpa using h.rate_zero, fun α hα ↦ h.rate_nonneg (-α) hα,
    fun α hα hpos ↦ by simpa only [hpos_set] using h.neg_tail_pos (-α) hα (neg_lt_zero.mpr hpos),
    fun α hα hpos ↦ by simpa only [hpos_set] using h.tendsto_neg (-α) hα (neg_lt_zero.mpr hpos),
    fun α hα hneg ↦ by simpa only [hneg_set] using h.pos_tail_pos (-α) hα (neg_pos.mpr hneg),
    fun α hα hneg ↦ by simpa only [hneg_set] using h.tendsto_pos (-α) hα (neg_pos.mpr hneg)⟩
  change I (-(a • x + b • y)) < a • I (-x) + b • I (-y)
  rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp only [smul_eq_mul]; ring]
  exact h.strictConvexOn_I.2 hx hy (fun heq ↦ hxy (neg_injective heq)) ha hb hab

private lemma comp_semiconj_aux {N : Type*} [MeasurableSpace N]
    {F : N → N} {ν : Measure N} {π : N → M}
    (hπ : Function.Semiconj π F T) (hmp : MeasurePreserving π ν μ)
    (hφ : AEStronglyMeasurable φ μ) (hS : ∀ n : ℕ, AEMeasurable (birkhoffSum T φ n) μ) :
    HasLocalLDP T μ φ U I ↔ HasLocalLDP F ν (φ ∘ π) U I := by
  have hint_eq : ∫ y, (φ ∘ π) y ∂ν = ∫ x, φ x ∂μ := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hφ)]; rfl
  have hpos_eq : ∀ (α : ℝ) (n : ℕ),
      ν.real { y | (n : ℝ) * α ≤ birkhoffSum F (φ ∘ π) n y } =
        μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x } := fun α n ↦ by
    rw [show { y | (n : ℝ) * α ≤ birkhoffSum F (φ ∘ π) n y } =
        π ⁻¹' { x | (n : ℝ) * α ≤ birkhoffSum T φ n x } from
      Set.ext fun y ↦ by simp only [Set.mem_ofPred_eq, Set.mem_preimage, hπ.birkhoffSum_comp_apply]]
    exact hmp.measureReal_preimage ((hS n).nullMeasurable measurableSet_Ici)
  have hneg_eq : ∀ (α : ℝ) (n : ℕ),
      ν.real { y | birkhoffSum F (φ ∘ π) n y ≤ (n : ℝ) * α } =
        μ.real { x | birkhoffSum T φ n x ≤ (n : ℝ) * α } := fun α n ↦ by
    rw [show { y | birkhoffSum F (φ ∘ π) n y ≤ (n : ℝ) * α } =
        π ⁻¹' { x | birkhoffSum T φ n x ≤ (n : ℝ) * α } from
      Set.ext fun y ↦ by simp only [Set.mem_ofPred_eq, Set.mem_preimage, hπ.birkhoffSum_comp_apply]]
    exact hmp.measureReal_preimage ((hS n).nullMeasurable measurableSet_Iic)
  constructor <;> intro h
  · exact ⟨h.isOpen_U, h.convex_U, h.zero_mem_U, hmp.integrable_comp_of_integrable h.integrable_φ,
      hint_eq.trans h.integral_eq_zero, h.strictConvexOn_I, h.rate_zero, h.rate_nonneg,
      fun α hα hpos ↦ by simpa only [hpos_eq] using h.pos_tail_pos α hα hpos,
      fun α hα hpos ↦ by simpa only [hpos_eq] using h.tendsto_pos α hα hpos,
      fun α hα hneg ↦ by simpa only [hneg_eq] using h.neg_tail_pos α hα hneg,
      fun α hα hneg ↦ by simpa only [hneg_eq] using h.tendsto_neg α hα hneg⟩
  · exact ⟨h.isOpen_U, h.convex_U, h.zero_mem_U, (hmp.integrable_comp hφ).mp h.integrable_φ,
      hint_eq.symm.trans h.integral_eq_zero, h.strictConvexOn_I, h.rate_zero, h.rate_nonneg,
      fun α hα hpos ↦ by simpa only [hpos_eq] using h.pos_tail_pos α hα hpos,
      fun α hα hpos ↦ by simpa only [hpos_eq] using h.tendsto_pos α hα hpos,
      fun α hα hneg ↦ by simpa only [hneg_eq] using h.neg_tail_pos α hα hneg,
      fun α hα hneg ↦ by simpa only [hneg_eq] using h.tendsto_neg α hα hneg⟩

/-- Semiconjugacy invariance of `HasLocalLDP` for measurable dynamics and measurable observables
under a measure-preserving factor map `π`. -/
theorem comp_semiconj {N : Type*} [MeasurableSpace N] {F : N → N} {ν : Measure N} {π : N → M}
    (hπ : Function.Semiconj π F T) (hmp : MeasurePreserving π ν μ)
    (hT : Measurable T) (hφ : Measurable φ) :
    HasLocalLDP T μ φ U I ↔ HasLocalLDP F ν (φ ∘ π) U I :=
  comp_semiconj_aux hπ hmp hφ.aestronglyMeasurable fun n ↦
    (measurable_birkhoffSum hT hφ n).aemeasurable

/-- Semiconjugacy invariance of `HasLocalLDP` under a quasi-measure-preserving base map `T` and an
`AEStronglyMeasurable` observable `φ`. -/
theorem comp_semiconj_of_quasiMeasurePreserving {N : Type*} [MeasurableSpace N]
    {F : N → N} {ν : Measure N} {π : N → M}
    (hπ : Function.Semiconj π F T) (hmp : MeasurePreserving π ν μ)
    (hT : QuasiMeasurePreserving T μ μ) (hφ : AEStronglyMeasurable φ μ) :
    HasLocalLDP T μ φ U I ↔ HasLocalLDP F ν (φ ∘ π) U I :=
  comp_semiconj_aux hπ hmp hφ fun n ↦ aemeasurable_birkhoffSum hT hφ.aemeasurable n

/-- Pullback of a local large deviation principle along a measure-preserving semiconjugacy when the
target map `T` is quasi-measure-preserving. -/
theorem pullback {N : Type*} [MeasurableSpace N] {F : N → N} {ν : Measure N} {π : N → M}
    (h : HasLocalLDP T μ φ U I) (hπ : Function.Semiconj π F T) (hmp : MeasurePreserving π ν μ)
    (hT : QuasiMeasurePreserving T μ μ) :
    HasLocalLDP F ν (φ ∘ π) U I :=
  (comp_semiconj_of_quasiMeasurePreserving hπ hmp hT h.integrable_φ.aestronglyMeasurable).mp h

end HasLocalLDP

end LocalLDP

section MovingWindow

variable {M : Type*}

/-- Moving-window maximum of Birkhoff sums of length `L` up to time `n`:
`max_{0 ≤ m ≤ n - L} S_L φ (T^[m] x)`. -/
noncomputable def movingWindowMax (T : M → M) (φ : M → ℝ) (n L : ℕ) (x : M) : ℝ :=
  (Finset.range (n - L + 1)).sup' Finset.nonempty_range_add_one fun m ↦
    birkhoffSum T φ L (T^[m] x)

/-- Moving-window minimum of Birkhoff sums of length `L` up to time `n`:
`min_{0 ≤ m ≤ n - L} S_L φ (T^[m] x)`. -/
noncomputable def movingWindowMin (T : M → M) (φ : M → ℝ) (n L : ℕ) (x : M) : ℝ :=
  (Finset.range (n - L + 1)).inf' Finset.nonempty_range_add_one fun m ↦
    birkhoffSum T φ L (T^[m] x)

/-- Erdős–Rényi logarithmic window length `⌊(log n) / I α⌋`. -/
noncomputable def erdosRenyiWindow (I : ℝ → ℝ) (α : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / I α)

lemma movingWindowMax_def (T : M → M) (φ : M → ℝ) (n L : ℕ) (x : M) :
    movingWindowMax T φ n L x =
      (Finset.range (n - L + 1)).sup' Finset.nonempty_range_add_one fun m ↦
        birkhoffSum T φ L (T^[m] x) := rfl

lemma movingWindowMin_def (T : M → M) (φ : M → ℝ) (n L : ℕ) (x : M) :
    movingWindowMin T φ n L x =
      (Finset.range (n - L + 1)).inf' Finset.nonempty_range_add_one fun m ↦
        birkhoffSum T φ L (T^[m] x) := rfl

lemma erdosRenyiWindow_def (I : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    erdosRenyiWindow I α n = Nat.floor (Real.log (n : ℝ) / I α) := rfl

lemma movingWindowMax_le_iff {T : M → M} {φ : M → ℝ} {n L : ℕ} {x : M} {c : ℝ} :
    movingWindowMax T φ n L x ≤ c ↔ ∀ m ≤ n - L, birkhoffSum T φ L (T^[m] x) ≤ c := by
  simp [movingWindowMax_def, Finset.sup'_le_iff]

lemma lt_movingWindowMax_iff {T : M → M} {φ : M → ℝ} {n L : ℕ} {x : M} {c : ℝ} :
    c < movingWindowMax T φ n L x ↔ ∃ m ≤ n - L, c < birkhoffSum T φ L (T^[m] x) := by
  simp [movingWindowMax_def, Finset.lt_sup'_iff]

lemma le_movingWindowMax_iff {T : M → M} {φ : M → ℝ} {n L : ℕ} {x : M} {c : ℝ} :
    c ≤ movingWindowMax T φ n L x ↔ ∃ m ≤ n - L, c ≤ birkhoffSum T φ L (T^[m] x) := by
  simp [movingWindowMax_def, Finset.le_sup'_iff]

lemma movingWindowMax_mono_left {T : M → M} {φ : M → ℝ} {n₁ n₂ L : ℕ} (h : n₁ ≤ n₂) (x : M) :
    movingWindowMax T φ n₁ L x ≤ movingWindowMax T φ n₂ L x :=
  movingWindowMax_le_iff.mpr fun m hm ↦
    le_movingWindowMax_iff.mpr ⟨m, hm.trans (Nat.sub_le_sub_right h L), le_rfl⟩

@[simp]
lemma movingWindowMax_neg_eq_neg_movingWindowMin (T : M → M) (φ : M → ℝ) (n L : ℕ) (x : M) :
    movingWindowMax T (-φ) n L x = -movingWindowMin T φ n L x := by
  refine le_antisymm (movingWindowMax_le_iff.mpr fun m hm ↦ ?_) ?_
  · rw [birkhoffSum_neg_apply, neg_le_neg_iff, movingWindowMin_def]
    exact Finset.inf'_le (f := fun j ↦ birkhoffSum T φ L (T^[j] x))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
      (fun j ↦ birkhoffSum T φ L (T^[j] x))
    rw [movingWindowMin_def, hmin, le_movingWindowMax_iff]
    exact ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), by rw [birkhoffSum_neg_apply]⟩

@[simp]
lemma movingWindowMin_neg_eq_neg_movingWindowMax (T : M → M) (φ : M → ℝ) (n L : ℕ) (x : M) :
    movingWindowMin T (-φ) n L x = -movingWindowMax T φ n L x := by
  have h := movingWindowMax_neg_eq_neg_movingWindowMin T (-φ) n L x; rw [neg_neg] at h; linarith

lemma movingWindowMax_comp_semiconj {N : Type*} {π : N → M} {F : N → N} {T : M → M}
    (hπ : Function.Semiconj π F T) (φ : M → ℝ) (n L : ℕ) (x : N) :
    movingWindowMax F (φ ∘ π) n L x = movingWindowMax T φ n L (π x) :=
  Finset.sup'_congr _ rfl fun m _ ↦ by rw [hπ.birkhoffSum_comp_apply, hπ.iterate_right m x]

lemma movingWindowMin_comp_semiconj {N : Type*} {π : N → M} {F : N → N} {T : M → M}
    (hπ : Function.Semiconj π F T) (φ : M → ℝ) (n L : ℕ) (x : N) :
    movingWindowMin F (φ ∘ π) n L x = movingWindowMin T φ n L (π x) :=
  Finset.inf'_congr _ rfl fun m _ ↦ by rw [hπ.birkhoffSum_comp_apply, hπ.iterate_right m x]

@[fun_prop]
lemma measurable_movingWindowMax [MeasurableSpace M] {T : M → M} {φ : M → ℝ}
    (hT : Measurable T) (hφ : Measurable φ) (n L : ℕ) :
    Measurable (movingWindowMax T φ n L) := by
  refine measurable_of_Iic fun c ↦ ?_
  rw [show movingWindowMax T φ n L ⁻¹' Set.Iic c =
      ⋂ m ∈ Finset.range (n - L + 1), { x | birkhoffSum T φ L (T^[m] x) ≤ c } from
    Set.ext fun x ↦ by simp [movingWindowMax_le_iff]]
  exact Finset.measurableSet_biInter _ fun m _ ↦
    measurableSet_le ((measurable_birkhoffSum hT hφ L).comp (hT.iterate m)) measurable_const

@[fun_prop]
lemma measurable_movingWindowMin [MeasurableSpace M] {T : M → M} {φ : M → ℝ}
    (hT : Measurable T) (hφ : Measurable φ) (n L : ℕ) :
    Measurable (movingWindowMin T φ n L) := by
  rw [show movingWindowMin T φ n L = fun x ↦ -movingWindowMax T (-φ) n L x from
    funext fun x ↦ by rw [movingWindowMax_neg_eq_neg_movingWindowMin, neg_neg]]
  exact (measurable_movingWindowMax hT hφ.neg n L).neg

/-- Whenever `0 < I α`, the Erdős–Rényi logarithmic window length `erdosRenyiWindow I α n` diverges
to `∞` as `n → ∞`. -/
theorem tendsto_erdosRenyiWindow_atTop {I : ℝ → ℝ} {α : ℝ} (hI : 0 < I α) :
    Filter.Tendsto (erdosRenyiWindow I α) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]; intro k
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hI
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hlog (k : ℝ)).exists_forall_of_atTop
  exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩

end MovingWindow

/-! ### Abstract Erdős–Rényi moving-window bounds under local large deviations -/

section ErdosRenyiLocalLDP

private lemma ereal_le_of_forall_pos_add {y : EReal} {α : ℝ}
    (h : ∀ ε > 0, y ≤ ((α + ε : ℝ) : EReal)) : y ≤ (α : EReal) := by
  induction y using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top (α + 1)))
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (h ε hε))

private lemma le_ereal_of_forall_pos_sub {y : EReal} {α : ℝ}
    (h : ∀ ε > 0, ((α - ε : ℝ) : EReal) ≤ y) : (α : EReal) ≤ y := by
  induction y using EReal.rec with
  | bot => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe (α - 1)))
  | top => exact le_top
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [EReal.coe_le_coe_iff.mp (h ε hε)])

private lemma tsum_measure_ne_top_of_summable_real {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {s : ℕ → Set M}
    (hs : Summable fun n ↦ μ.real (s n)) : ∑' n, μ (s n) ≠ ∞ := by
  rw [show (fun n ↦ μ (s n)) = fun n ↦ ENNReal.ofReal (μ.real (s n)) from
      funext fun n ↦ (ofReal_measureReal (s := s n)).symm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs]
  exact ENNReal.ofReal_ne_top

private lemma HasLocalLDP.ae_eventually_movingWindowMax_div_le_fixed
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ}
    (h : HasLocalLDP T μ φ U I) (hT : MeasurePreserving T μ μ)
    {α : ℝ} (hαU : α ∈ U) (hα : 0 < α) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      movingWindowMax T φ n (erdosRenyiWindow I α n) x / (erdosRenyiWindow I α n : ℝ) ≤
        α + ε' := by
  have hIα : 0 < I α := h.rate_pos_of_ne_zero hαU hα.ne'
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp h.isOpen_U α hαU
  set ε : ℝ := min (ε' / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε') (half_pos hδ_pos)
  have hε_le : ε ≤ ε' := (min_le_left _ _).trans (by linarith)
  have hαεU : α + ε ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hI_lt : I α < I (α + ε) :=
    h.strictMonoOn_nonneg ⟨hαU, hα.le⟩ ⟨hαεU, add_nonneg hα.le hε_pos.le⟩
      (lt_add_of_pos_right α hε_pos)
  set η : ℝ := (I (α + ε) - I α) / 3
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hI_lt) (by norm_num)
  let N : ℕ → ℕ := fun L ↦ Nat.floor (Real.exp (((L : ℝ) + 1) * I α))
  let A : ℕ → Set M := fun L ↦ { x | (L : ℝ) * (α + ε) ≤ birkhoffSum T φ L x }
  let E : ℕ → Set M := fun L ↦ ⋃ m ∈ Finset.range (N L + 1), (T^[m]) ⁻¹' A L
  have hA_nm : ∀ L : ℕ, NullMeasurableSet (A L) μ := fun L ↦
    (aemeasurable_birkhoffSum hT.quasiMeasurePreserving h.integrable_φ.aemeasurable
      L).nullMeasurable measurableSet_Ici
  have hA_bound : ∀ᶠ L : ℕ in Filter.atTop,
      μ.real (A L) ≤ Real.exp (-(L : ℝ) * (I α + 2 * η)) := by
    have hpos := h.pos_tail_pos (α + ε) hαεU (by linarith)
    have hlim := (h.tendsto_pos (α + ε) hαεU (by linarith)).eventually
      (gt_mem_nhds (by linarith : -I (α + ε) < -I (α + ε) + η))
    filter_upwards [hpos, hlim, eventually_ge_atTop 1] with L hLp hLl hL1
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hmul := (mul_lt_mul_iff_right₀ hL_pos).mpr hLl
    rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    have hrhs : (L : ℝ) * (-I (α + ε) + η) = -(L : ℝ) * (I α + 2 * η) := by simp only [η]; ring
    exact (Real.exp_log hLp).symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  have hE_sum : Summable fun L : ℕ ↦ μ.real (E L) := by
    refine summable_of_eventually_le (fun _ ↦ measureReal_nonneg)
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (show -(2 * η) < 0 by linarith))).mul_left (2 * Real.exp (I α))) ?_
    filter_upwards [hA_bound] with L hAL
    have hreal_E : μ.real (E L) ≤ ((N L : ℝ) + 1) * μ.real (A L) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        measureReal_biUnion_preimage_iterate_le hT (hA_nm L) (N L + 1)
    have hNL_le : (N L : ℝ) + 1 ≤ 2 * Real.exp (((L : ℝ) + 1) * I α) := by
      linarith [Nat.floor_le (Real.exp_nonneg (((L : ℝ) + 1) * I α)),
        Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((L : ℝ) + 1) * I α)]
    calc μ.real (E L) ≤ ((N L : ℝ) + 1) * μ.real (A L) := hreal_E
      _ ≤ (2 * Real.exp (((L : ℝ) + 1) * I α)) * Real.exp (-(L : ℝ) * (I α + 2 * η)) :=
          mul_le_mul hNL_le hAL measureReal_nonneg (by positivity)
      _ = (2 * Real.exp (I α)) * (Real.exp (-(2 * η))) ^ L := by
          rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2; ring
  filter_upwards [MeasureTheory.ae_eventually_notMem
    (tsum_measure_ne_top_of_summable_real hE_sum)] with x hx
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hx
  filter_upwards [(tendsto_erdosRenyiWindow_atTop hIα).eventually
    (eventually_ge_atTop (max L₁ 1)), eventually_ge_atTop 1] with n hLn hn1
  set L := erdosRenyiWindow I α n
  have hL_ge : L₁ ≤ L := (le_max_left L₁ 1).trans hLn
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (le_max_right L₁ 1).trans hLn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_le_NL : n ≤ N L := by
    have hlog_lt : Real.log (n : ℝ) < ((L : ℝ) + 1) * I α :=
      (div_lt_iff₀ hIα).mp (Nat.lt_floor_add_one _)
    exact Nat.le_floor (by simpa [Real.exp_log hn_pos] using (Real.exp_lt_exp.mpr hlog_lt).le)
  have hmax_le : movingWindowMax T φ n L x ≤ (L : ℝ) * (α + ε) := by
    rw [movingWindowMax_le_iff]; intro m hm; by_contra hgt
    have hm_lt : m < N L + 1 := Nat.lt_succ_of_le ((hm.trans (Nat.sub_le n L)).trans hn_le_NL)
    exact hL₁ L hL_ge (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt, le_of_not_ge hgt⟩)
  rw [mul_comm] at hmax_le
  exact ((div_le_iff₀ hL_pos).mpr hmax_le).trans (by linarith)

/-- Universal almost-sure upper bound for moving-window maxima under a local LDP and a finite
`T`-invariant measure `μ`: for `μ`-a.e. `x` and every `ε > 0`, eventually
`movingWindowMax T φ n (erdosRenyiWindow I α n) x / erdosRenyiWindow I α n ≤ α + ε`. -/
theorem HasLocalLDP.ae_eventually_movingWindowMax_div_le
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ}
    (h : HasLocalLDP T μ φ U I) (hT : MeasurePreserving T μ μ)
    {α : ℝ} (hαU : α ∈ U) (hα : 0 < α) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      movingWindowMax T φ n (erdosRenyiWindow I α n) x / (erdosRenyiWindow I α n : ℝ) ≤
        α + ε := by
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      movingWindowMax T φ n (erdosRenyiWindow I α n) x / (erdosRenyiWindow I α n : ℝ) ≤
        α + ((k : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun k ↦ h.ae_eventually_movingWindowMax_div_le_fixed hT hαU hα (by positivity)
  filter_upwards [hall] with x hx ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx k] with n hn
  linarith [show ((k : ℝ) + 1)⁻¹ ≤ ε by simpa [one_div] using hk.le]

/-- Universal almost-sure `EReal` limsup upper bound for moving-window maxima under a local LDP and
a finite `T`-invariant measure `μ`. -/
theorem HasLocalLDP.ae_limsup_movingWindowMax_div_le
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ} (h : HasLocalLDP T μ φ U I) (hT : MeasurePreserving T μ μ)
    {α : ℝ} (hαU : α ∈ U) (hα : 0 < α) :
    ∀ᵐ x ∂μ, Filter.limsup (fun n : ℕ ↦ ((movingWindowMax T φ n (erdosRenyiWindow I α n) x /
        (erdosRenyiWindow I α n : ℝ) : ℝ) : EReal)) Filter.atTop ≤ (α : EReal) := by
  filter_upwards [h.ae_eventually_movingWindowMax_div_le hT hαU hα] with x hx
  refine ereal_le_of_forall_pos_add fun ε hε ↦ Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hx ε hε] with n hn; exact EReal.coe_le_coe_iff.mpr hn

/-- Borel–Cantelli almost-sure lower bound for moving-window maxima along any diverging window
sequence `L : ℕ → ℕ` whose lower-deviation probabilities are summable for every `ε ∈ (0, α)`. -/
theorem ae_eventually_le_movingWindowMax_div_of_summable
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {L : ℕ → ℕ} {α : ℝ} (hα : 0 < α) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hsum : ∀ ε ∈ Set.Ioo 0 α,
      Summable fun n : ℕ ↦ μ.real { x | movingWindowMax T φ n (L n) x ≤ (L n : ℝ) * (α - ε) }) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      α - ε ≤ movingWindowMax T φ n (L n) x / (L n : ℝ) := by
  have hfixed : ∀ k : ℕ, ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      α - α / ((k : ℝ) + 2) ≤ movingWindowMax T φ n (L n) x / (L n : ℝ) := fun k ↦ by
    have hk_mem : α / ((k : ℝ) + 2) ∈ Set.Ioo 0 α :=
      ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
    filter_upwards [MeasureTheory.ae_eventually_notMem
      (tsum_measure_ne_top_of_summable_real (hsum _ hk_mem))] with x hx
    filter_upwards [hx, hL.eventually (eventually_ge_atTop 1)] with n hnx hLn
    exact (le_div_iff₀ (by exact_mod_cast hLn : (0 : ℝ) < (L n : ℝ))).mpr
      (by linarith [lt_of_not_ge hnx])
  filter_upwards [ae_all_iff.mpr hfixed] with x hx ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (α / ε)
  have hle : α / ((k : ℝ) + 2) ≤ ε :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hε).mp hk])
  filter_upwards [hx k] with n hn; linarith

/-- Almost-sure `EReal` liminf lower bound for moving-window maxima under summable lower-deviation
probabilities. -/
theorem ae_le_liminf_movingWindowMax_div_of_summable
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {L : ℕ → ℕ} {α : ℝ} (hα : 0 < α) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
    (hsum : ∀ ε ∈ Set.Ioo 0 α,
      Summable fun n : ℕ ↦ μ.real { x | movingWindowMax T φ n (L n) x ≤ (L n : ℝ) * (α - ε) }) :
    ∀ᵐ x ∂μ, (α : EReal) ≤ Filter.liminf
        (fun n : ℕ ↦ ((movingWindowMax T φ n (L n) x / (L n : ℝ) : ℝ) : EReal)) Filter.atTop := by
  filter_upwards [ae_eventually_le_movingWindowMax_div_of_summable hα hL hsum] with x hx
  refine le_ereal_of_forall_pos_sub fun ε hε ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hx ε hε] with n hn; exact EReal.coe_le_coe_iff.mpr hn

/-- Almost-sure Erdős–Rényi convergence of moving-window maxima under a local LDP and summable
lower-deviation probabilities. -/
theorem HasLocalLDP.ae_tendsto_movingWindowMax_div_of_summable
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ} (h : HasLocalLDP T μ φ U I) (hT : MeasurePreserving T μ μ)
    {α : ℝ} (hαU : α ∈ U) (hα : 0 < α)
    (hsum : ∀ ε ∈ Set.Ioo 0 α,
      Summable fun n : ℕ ↦ μ.real { x | movingWindowMax T φ n (erdosRenyiWindow I α n) x ≤
        (erdosRenyiWindow I α n : ℝ) * (α - ε) }) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun n : ℕ ↦
        movingWindowMax T φ n (erdosRenyiWindow I α n) x / (erdosRenyiWindow I α n : ℝ))
        Filter.atTop (nhds α) := by
  have hIα : 0 < I α := h.rate_pos_of_ne_zero hαU hα.ne'
  filter_upwards [h.ae_eventually_movingWindowMax_div_le hT hαU hα,
    ae_eventually_le_movingWindowMax_div_of_summable hα
      (tendsto_erdosRenyiWindow_atTop hIα) hsum] with x hx_up hx_lo
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hx_up (ε / 2) (half_pos hε)).and
    (hx_lo (ε / 2) (half_pos hε)))
  exact ⟨N, fun n hn ↦ by
    rcases hN n hn with ⟨h1, h2⟩; rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

private lemma eventually_exp_neg_rpow_div_window_le {I : ℝ → ℝ} {α ρ κ : ℝ}
    (hIα : 0 < I α) (hρ_lt : ρ < 1) (hκ : 0 ≤ κ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-((n : ℝ) ^ (1 - ρ) / (erdosRenyiWindow I α n : ℝ) ^ κ)) ≤ 1 / ((n : ℝ) ^ 2) := by
  set γ : ℝ := (1 - ρ) / (κ + 1)
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hρ_lt) (by linarith)
  set M₀ : ℝ := 2 * (I α)⁻¹ ^ κ
  have hM₀_pos : 0 < M₀ := by positivity
  set c : ℝ := min 1 M₀⁻¹
  have hc_pos : 0 < c := lt_min zero_lt_one (inv_pos.mpr hM₀_pos)
  have hMc_le : M₀ * c ^ (κ + 1) ≤ 1 := by
    have hcpow : c ^ (κ + 1) ≤ c := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hc_pos (min_le_left _ _)
        (by linarith : (1 : ℝ) ≤ κ + 1)
    calc M₀ * c ^ (κ + 1) ≤ M₀ * c := mul_le_mul_of_nonneg_left hcpow hM₀_pos.le
      _ ≤ M₀ * M₀⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hM₀_pos.le
      _ = 1 := mul_inv_cancel₀ hM₀_pos.ne'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hγ_pos).bound hc_pos),
    (tendsto_erdosRenyiWindow_atTop hIα).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 2] with n hlog_norm hLn1 hn2
  set L := erdosRenyiWindow I α n
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hlog_le : Real.log (n : ℝ) ≤ c * (n : ℝ) ^ γ := by
    simpa only [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le γ)] using hlog_norm
  have hL_le : (L : ℝ) ≤ (I α)⁻¹ * Real.log (n : ℝ) :=
    (Nat.floor_le (div_nonneg hlog_pos.le hIα.le)).trans_eq (div_eq_inv_mul _ _)
  have hLκ_le : (L : ℝ) ^ κ ≤ (I α)⁻¹ ^ κ * (Real.log (n : ℝ)) ^ κ :=
    (Real.rpow_le_rpow hL_pos.le hL_le hκ).trans_eq
      (Real.mul_rpow (inv_nonneg.mpr hIα.le) hlog_pos.le)
  have hrate_ge : 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - ρ) / (L : ℝ) ^ κ := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos κ)]
    calc 2 * Real.log (n : ℝ) * (L : ℝ) ^ κ
        ≤ 2 * Real.log (n : ℝ) * ((I α)⁻¹ ^ κ * (Real.log (n : ℝ)) ^ κ) :=
          mul_le_mul_of_nonneg_left hLκ_le (by positivity)
      _ = M₀ * (Real.log (n : ℝ)) ^ (κ + 1) := by
          rw [Real.rpow_add_one hlog_pos.ne']; simp only [M₀]; ring
      _ ≤ M₀ * (c * (n : ℝ) ^ γ) ^ (κ + 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hlog_pos.le hlog_le (by linarith)) hM₀_pos.le
      _ = (M₀ * c ^ (κ + 1)) * (n : ℝ) ^ (1 - ρ) := by
          rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hn_pos.le γ),
            ← Real.rpow_mul hn_pos.le, ← mul_assoc,
            show γ * (κ + 1) = 1 - ρ from div_mul_cancel₀ (1 - ρ) (by linarith)]
      _ ≤ 1 * (n : ℝ) ^ (1 - ρ) :=
          mul_le_mul_of_nonneg_right hMc_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 - ρ) := one_mul _
  calc Real.exp (-((n : ℝ) ^ (1 - ρ) / (L : ℝ) ^ κ))
      ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hrate_ge)
    _ = ((Real.exp (Real.log (n : ℝ))) ^ 2)⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    _ = 1 / ((n : ℝ) ^ 2) := by rw [Real.exp_log hn_pos, one_div]

/-- Almost-sure Erdős–Rényi moving-window law under a local LDP and polynomial-gap block
decorrelation on a probability space `(M, μ, T)`. -/
theorem HasLocalLDP.ae_tendsto_movingWindowMax_div_of_decorrelation
    {M : Type*} [MeasurableSpace M] {T : M → M} {μ : Measure M} [IsProbabilityMeasure μ]
    {φ : M → ℝ} {U : Set ℝ} {I : ℝ → ℝ}
    (h : HasLocalLDP T μ φ U I) (hT : MeasurePreserving T μ μ)
    {α : ℝ} (hαU : α ∈ U) (hα : 0 < α)
    (hdec : ∀ ε ∈ Set.Ioo 0 α, ∃ ε' ∈ Set.Ioc 0 ε, ∃ C > 0, ∃ κ ≥ (0 : ℝ),
      ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Summable e ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          μ.real { x | movingWindowMax T φ n (erdosRenyiWindow I α n) x ≤
            (erdosRenyiWindow I α n : ℝ) * (α - ε) } ≤
          C * (1 - μ.real { x | (erdosRenyiWindow I α n : ℝ) * (α - ε') <
            birkhoffSum T φ (erdosRenyiWindow I α n) x }) ^
              ((n : ℝ) / (erdosRenyiWindow I α n : ℝ) ^ κ) + e n) :
    ∀ᵐ x ∂μ,
      Filter.Tendsto
        (fun n : ℕ ↦
          movingWindowMax T φ n (erdosRenyiWindow I α n) x / (erdosRenyiWindow I α n : ℝ))
        Filter.atTop (nhds α) := by
  have hIα : 0 < I α := h.rate_pos_of_ne_zero hαU hα.ne'
  have hL_top : Filter.Tendsto (erdosRenyiWindow I α) Filter.atTop Filter.atTop :=
    tendsto_erdosRenyiWindow_atTop hIα
  refine h.ae_tendsto_movingWindowMax_div_of_summable hT hαU hα fun ε hε ↦ ?_
  obtain ⟨ε', ⟨hε'_pos, hε'_le⟩, C, hC, κ, hκ, e, _, he_sum, hbound⟩ := hdec ε hε
  set β : ℝ := α - ε' / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith [hε.2]
  have hβ_lt : β < α := by dsimp only [β]; linarith
  have hβU : β ∈ U := by
    have ht1 : 0 ≤ 1 - ε' / (2 * α) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith [hε.2]
    have hcomb : (ε' / (2 * α)) • (0 : ℝ) + (1 - ε' / (2 * α)) • α = β := by
      simp only [smul_eq_mul, mul_zero, zero_add, β]; field_simp
    rw [← hcomb]; exact h.convex_U h.zero_mem_U hαU (by positivity) ht1 (add_sub_cancel _ _)
  have hIβ_lt : I β < I α := h.strictMonoOn_nonneg ⟨hβU, hβ_pos.le⟩ ⟨hαU, hα.le⟩ hβ_lt
  set δ : ℝ := (I α - I β) / 2
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hIβ_lt) two_pos
  set ρ : ℝ := (I β + δ) / I α
  have hIβδ_pos : 0 < I β + δ := by linarith [h.rate_nonneg β hβU]
  have hρ_lt : ρ < 1 := (div_lt_one hIα).mpr (by dsimp only [δ]; linarith)
  have hpos_ev := hL_top.eventually (h.pos_tail_pos β hβU hβ_pos)
  have hlim_ev := hL_top.eventually ((h.tendsto_pos β hβU hβ_pos).eventually
    (lt_mem_nhds (by linarith : -I β - δ < -I β)))
  refine summable_of_eventually_le (fun _ ↦ measureReal_nonneg)
    (((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C).add he_sum) ?_
  filter_upwards [hbound, hpos_ev, hlim_ev,
    eventually_exp_neg_rpow_div_window_le hIα hρ_lt hκ,
    hL_top.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2]
    with n hbd hq_pos hq_lim hinv_sq hLn1 hn2
  set L := erdosRenyiWindow I α n
  set p := μ.real { x | (L : ℝ) * (α - ε') < birkhoffSum T φ L x }
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hp_ge : (n : ℝ) ^ (-ρ) ≤ p := by
    have hsub : { x | (L : ℝ) * β ≤ birkhoffSum T φ L x } ⊆
        { x | (L : ℝ) * (α - ε') < birkhoffSum T φ L x } := fun x hx ↦
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (by dsimp only [β]; linarith) hL_pos) hx
    have hmul := (mul_lt_mul_iff_right₀ hL_pos).mpr hq_lim
    rw [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    have hL_mul : (L : ℝ) * (I β + δ) ≤ ρ * Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hlog_pos.le hIα.le))
        hIβδ_pos.le).trans_eq (by simp only [ρ]; ring)
    have hexp_le : (n : ℝ) ^ (-ρ) ≤ μ.real { x | (L : ℝ) * β ≤ birkhoffSum T φ L x } := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hq_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hexp_le.trans (measureReal_mono hsub)
  have hp_le1 : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have h1mp_le : 1 - p ≤ Real.exp (-((n : ℝ) ^ (-ρ))) :=
    (by linarith [Real.add_one_le_exp (-p)] : 1 - p ≤ Real.exp (-p)).trans
      (Real.exp_le_exp.mpr (neg_le_neg hp_ge))
  have hexp_pow : (1 - p) ^ ((n : ℝ) / (L : ℝ) ^ κ) ≤
      Real.exp (-((n : ℝ) ^ (1 - ρ) / (L : ℝ) ^ κ)) := by
    calc (1 - p) ^ ((n : ℝ) / (L : ℝ) ^ κ)
        ≤ (Real.exp (-((n : ℝ) ^ (-ρ)))) ^ ((n : ℝ) / (L : ℝ) ^ κ) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hp_le1) h1mp_le (by positivity)
      _ = Real.exp (-((n : ℝ) ^ (1 - ρ) / (L : ℝ) ^ κ)) := by
          rw [← Real.exp_mul, neg_mul, mul_div_assoc',
            show (n : ℝ) ^ (-ρ) * (n : ℝ) = (n : ℝ) ^ (1 - ρ) by
              rw [← Real.rpow_add_one hn_pos.ne']; ring_nf]
  exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (hexp_pow.trans hinv_sq) hC.le) le_rfl)

end ErdosRenyiLocalLDP

end Dynamics
