module

public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic

import Mathlib.Analysis.Complex.ValueDistribution.Cartan

/-!
# Shifted Divisor Counting and Radial Nevanlinna Characteristic Bounds

This module develops translation automorphisms for locally finitely supported integer-valued
divisors, establishes compatibility with global meromorphic divisors, and proves unconditional
quantitative radial inequalities comparing the Nevanlinna counting function and characteristic
function of a translated meromorphic function against those of the original function at any
dilated radius `lam * r` (`1 < lam`), together with multi-increment forward difference bounds:

1. *Translated divisors and radial shift threshold*:
   The ordered additive group automorphism `Function.locallyFinsupp.translate` on
   `Function.locallyFinsupp E ℤ` sending `D` to `z ↦ D (z + c)`, its group-action and lattice
   identities (`translate_zero`, `translate_add`, `translate_symm`, `posPart_translate`,
   `negPart_translate`), unconditional compatibility with global meromorphic divisors
   (`MeromorphicOn.divisor_shift_univ`), and the radial shift threshold
   `ValueDistribution.shiftRadiusThreshold`.
2. *Quantitative radial shift inequality for counting functions*:
   For every proper normed additive commutative group `E`, every non-negative divisor
   `D : Function.locallyFinsupp E ℤ`, every shift `c : E`, every dilation factor `1 < lam`, and
   every radius `shiftRadiusThreshold lam c ≤ r`,
   `logCounting (translate c D) r ≤ logCounting D (lam * r) + logCounting (translate c D) r₀`
   (`Function.locallyFinsuppWithin.logCounting_translate_le`), and consequently the corresponding
   bound for `ValueDistribution.logCounting` at any target value `a : WithTop F`
   (`ValueDistribution.logCounting_shift_le`).
3. *Goldberg--Ostrovskii radial shift sandwich for the Nevanlinna characteristic*:
   The Cartan trailing-coefficient circle average `ValueDistribution.cartanConstant`, upper and
   lower radial shift bounds (`ValueDistribution.characteristic_shift_top_le`,
   `ValueDistribution.characteristic_top_le_shift`), asymptotic shift bounds
   (`ValueDistribution.exists_characteristic_shift_top_eventuallyLE`), and `2 ^ n` dilated bounds
   for multi-increment forward differences `TauCeti.fwdDiffList cs f` and iterated single-step
   forward differences `(Δ_[c])^[n] f`
   (`ValueDistribution.exists_characteristic_fwdDiffList_top_eventuallyLE`,
   `ValueDistribution.exists_characteristic_fwdDiff_iter_top_eventuallyLE`,
   `ValueDistribution.isBigO_posPart_characteristic_fwdDiff_iter_sub`).

## Main declarations

* `Function.locallyFinsupp.translate`: translation automorphism `D ↦ (z ↦ D (z + c))` as an
  ordered additive group isomorphism `locallyFinsupp E ℤ ≃+o locallyFinsupp E ℤ`.
* `MeromorphicOn.divisor_shift_univ`: unconditional compatibility of global meromorphic divisors
  with argument translation `z ↦ z + c`.
* `ValueDistribution.shiftRadiusThreshold`: radial threshold
  `max 1 ((2 * lam - 1) / (lam - 1) * ‖c‖)` above which dilated disks cover shifted disks.
* `Function.locallyFinsuppWithin.logCounting_translate_le`: quantitative radial shift inequality
  for `Function.locallyFinsuppWithin.logCounting` of a non-negative divisor.
* `ValueDistribution.logCounting_shift_le`: quantitative radial shift inequality for
  `ValueDistribution.logCounting` of `z ↦ f (z + c)` at any `a : WithTop F`.
* `ValueDistribution.cartanConstant`: the Cartan trailing-coefficient circle average at the origin.
* `ValueDistribution.characteristic_shift_top_le`,
  `ValueDistribution.characteristic_top_le_shift`: Goldberg--Ostrovskii upper and lower radial
  shift inequalities for the Nevanlinna characteristic.
* `ValueDistribution.exists_characteristic_fwdDiffList_top_eventuallyLE`,
  `ValueDistribution.exists_characteristic_fwdDiff_iter_top_eventuallyLE`: asymptotic `2 ^ n`
  characteristic bounds for multi-increment and iterated forward differences.
-/

public section

open Asymptotics Filter Function MeromorphicOn Metric Real Set Topology
open scoped fwdDiff

/-!
## Translated Locally Finitely Supported Divisors
-/

namespace Function.locallyFinsupp

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def translateAux (c : E) (D : locallyFinsupp E ℤ) : locallyFinsupp E ℤ where
  toFun z := D (z + c)
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain (z + c) (mem_univ _)
    have hcont : ContinuousAt (fun x : E ↦ x + c) z := by fun_prop
    refine ⟨(· + c) ⁻¹' t, hcont.preimage_mem_nhds ht, ?_⟩
    have hsupp : ((· + c) ⁻¹' t ∩ support fun x ↦ D (x + c)) = (· + c) ⁻¹' (t ∩ D.support) := by
      ext x
      simp [Function.mem_support]
    rw [hsupp]
    exact hfin.preimage (add_left_injective c).injOn

@[simp]
private lemma translateAux_apply (c : E) (D : locallyFinsupp E ℤ) (z : E) :
    translateAux c D z = D (z + c) := rfl

/-- Translation of locally finitely supported integer-valued divisors on a normed additive
commutative group `E` by `c : E`, bundled as an ordered additive group automorphism
`(translate c D) z = D (z + c)`. -/
noncomputable def translate (c : E) : locallyFinsupp E ℤ ≃+o locallyFinsupp E ℤ where
  toFun := translateAux c
  invFun := translateAux (-c)
  left_inv D := by ext z; simp
  right_inv D := by ext z; simp
  map_add' D₁ D₂ := by ext z; simp
  map_le_map_iff' {D₁ D₂} := by
    refine ⟨fun h z ↦ ?_, fun h z ↦ h (z + c)⟩
    simpa using h (z - c)

/-- Explicit function-level characterization of `Function.locallyFinsupp.translate`. -/
theorem translate_def (c : E) (D : locallyFinsupp E ℤ) :
    (translate c D : E → ℤ) = fun z ↦ D (z + c) := by
  ext z; rw [translate]; rfl

/-- Evaluating the translated divisor `translate c D` at `z` yields `D (z + c)`. -/
@[simp, grind =]
theorem translate_apply (c : E) (D : locallyFinsupp E ℤ) (z : E) :
    translate c D z = D (z + c) := by
  rw [translate]; rfl

/-- Translating divisors by `0` is the identity ordered additive group automorphism. -/
@[simp]
theorem translate_zero :
    translate (0 : E) = OrderAddMonoidIso.refl (locallyFinsupp E ℤ) := by
  ext D z
  simp

/-- Translating divisors by `c₁ + c₂` equals the composition of translations by `c₂` and `c₁`. -/
theorem translate_add (c₁ c₂ : E) :
    translate (c₁ + c₂) = (translate c₂).trans (translate c₁) := by
  ext D z
  simp [add_assoc, add_comm c₁ c₂]

/-- Applying `translate c₁` after `translate c₂` to a divisor `D` equals `translate (c₁ + c₂) D`. -/
@[simp]
theorem translate_translate (c₁ c₂ : E) (D : locallyFinsupp E ℤ) :
    translate c₁ (translate c₂ D) = translate (c₁ + c₂) D := by
  ext z
  simp [add_assoc, add_comm c₁ c₂]

/-- The inverse of `translate c` is `translate (-c)`. -/
@[simp]
theorem translate_symm (c : E) :
    (translate c).symm = translate (-c) := by
  ext D z
  rw [translate, translate]; rfl

/-- Evaluating `(translate c).symm D` at `z` yields `D (z - c)`. -/
@[grind =]
theorem translate_symm_apply (c : E) (D : locallyFinsupp E ℤ) (z : E) :
    (translate c).symm D z = D (z - c) := by
  simp [sub_eq_add_neg]

/-- Taking the positive part of a locally finitely supported divisor commutes with translation. -/
@[simp]
theorem posPart_translate (c : E) (D : locallyFinsupp E ℤ) :
    (translate c D)⁺ = translate c D⁺ := by
  ext z
  simp

/-- Taking the negative part of a locally finitely supported divisor commutes with translation. -/
@[simp]
theorem negPart_translate (c : E) (D : locallyFinsupp E ℤ) :
    (translate c D)⁻ = translate c D⁻ := by
  ext z
  simp

/-- Translating a divisor preserves point-wise non-negativity. -/
@[simp]
theorem translate_nonneg_iff (c : E) (D : locallyFinsupp E ℤ) :
    0 ≤ translate c D ↔ 0 ≤ D :=
  ⟨fun h z ↦ by simpa using h (z - c), fun h z ↦ h (z + c)⟩

end Function.locallyFinsupp

/-!
## Compatibility of Global Meromorphic Divisors with Translation
-/

namespace MeromorphicOn

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped Pointwise in
/-- The global meromorphic divisor of a shifted map `z ↦ f (z + c)` on `Set.univ` equals the
translation by `c` of the global meromorphic divisor of `f`, unconditionally for any map
`f : 𝕜 → F` without meromorphicity assumptions. -/
theorem divisor_shift_univ (f : 𝕜 → F) (c : 𝕜) :
    divisor (fun z ↦ f (z + c)) Set.univ =
      Function.locallyFinsupp.translate c (divisor f Set.univ) := by
  ext z
  have h1 := divisor_fun_comp_add_const_eq_divisor (U := Set.univ) (c := c) (x := z + c) (f := f)
  have huniv : (Set.univ : Set 𝕜) + {c} = Set.univ := by
    ext w
    simp only [Set.add_singleton, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨w - c, sub_add_cancel w c⟩⟩
  rw [add_sub_cancel_right, huniv] at h1
  exact h1

end MeromorphicOn

/-!
## Radial Shift Threshold
-/

namespace ValueDistribution

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial shift threshold `r₀(lam, c) = max 1 ((2 * lam - 1) / (lam - 1) * ‖c‖)` associated
to a dilation factor `lam : ℝ` and a shift vector `c : E`. -/
noncomputable def shiftRadiusThreshold (lam : ℝ) (c : E) : ℝ :=
  max 1 ((2 * lam - 1) / (lam - 1) * ‖c‖)

/-- Explicit formula for `ValueDistribution.shiftRadiusThreshold`. -/
theorem shiftRadiusThreshold_def (lam : ℝ) (c : E) :
    shiftRadiusThreshold lam c = max 1 ((2 * lam - 1) / (lam - 1) * ‖c‖) := by
  rw [shiftRadiusThreshold]

/-- The radial shift threshold is always at least `1`. -/
theorem one_le_shiftRadiusThreshold (lam : ℝ) (c : E) :
    1 ≤ shiftRadiusThreshold lam c := by
  rw [shiftRadiusThreshold_def]; exact le_max_left _ _

/-- The radial shift threshold is strictly positive. -/
theorem shiftRadiusThreshold_pos (lam : ℝ) (c : E) :
    0 < shiftRadiusThreshold lam c :=
  zero_lt_one.trans_le (one_le_shiftRadiusThreshold lam c)

/-- The radial shift threshold is invariant under negating the shift vector `c`. -/
@[simp, grind =]
theorem shiftRadiusThreshold_neg (lam : ℝ) (c : E) :
    shiftRadiusThreshold lam (-c) = shiftRadiusThreshold lam c := by
  simp [shiftRadiusThreshold]

/-- At zero shift `c = 0`, the radial shift threshold equals `1`. -/
@[simp, grind =]
theorem shiftRadiusThreshold_zero_right (lam : ℝ) :
    shiftRadiusThreshold lam (0 : E) = 1 := by
  simp [shiftRadiusThreshold]

end ValueDistribution

/-!
## Quantitative Radial Shift Inequality for Counting Functions
-/

namespace Function.locallyFinsuppWithin

open Function.locallyFinsupp ValueDistribution

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise summand `Φ(D, s, u)` in the expansion of `logCounting D s` at radius `s` and point
`u : E`. -/
private noncomputable def logCountingTerm [DecidableEq E] (D : locallyFinsupp E ℤ) (s : ℝ)
    (u : E) : ℝ :=
  if u = 0 then (D 0 : ℝ) * log s else (D.toClosedBall s u : ℝ) * log (s * ‖u‖⁻¹)

private lemma logCountingTerm_nonneg [DecidableEq E] {D : locallyFinsupp E ℤ} (hD : 0 ≤ D) {s : ℝ}
    (hs : 1 ≤ s) (u : E) :
    0 ≤ logCountingTerm D s u := by
  dsimp only [logCountingTerm]
  have hs0 : 0 < s := by linarith
  split_ifs with hu
  · exact mul_nonneg (Int.cast_nonneg (hD 0)) (log_nonneg hs)
  · by_cases hmem : u ∈ closedBall (0 : E) |s|
    · rw [toClosedBall_eval_within _ hmem]
      refine mul_nonneg (Int.cast_nonneg (hD u)) (log_nonneg ?_)
      rw [mem_closedBall_zero_iff, abs_of_pos hs0] at hmem
      rwa [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu)]
    · simp [apply_eq_zero_of_notMem _ hmem]

private lemma logCountingTerm_eq_zero_of_lt_norm [DecidableEq E] {D : locallyFinsupp E ℤ} {s : ℝ}
    (hs : 0 < s) {u : E} (hu : s < ‖u‖) :
    logCountingTerm D s u = 0 := by
  have hu0 : u ≠ 0 := by
    intro h0
    subst h0
    simp at hu
    linarith
  have hnotMem : u ∉ closedBall (0 : E) |s| := by
    rw [mem_closedBall_zero_iff, abs_of_pos hs, not_le]
    exact hu
  simp [logCountingTerm, hu0, apply_eq_zero_of_notMem _ hnotMem]

private lemma logCountingTerm_of_ne_zero_of_norm_le [DecidableEq E] {D : locallyFinsupp E ℤ}
    {s : ℝ} (hs : 0 < s) {u : E} (hu0 : u ≠ 0) (hu : ‖u‖ ≤ s) :
    logCountingTerm D s u = (D u : ℝ) * log (s * ‖u‖⁻¹) := by
  have hmem : u ∈ closedBall (0 : E) |s| := by
    rwa [mem_closedBall_zero_iff, abs_of_pos hs]
  simp [logCountingTerm, hu0, toClosedBall_eval_within _ hmem]

private lemma logCounting_eq_sum_of_subset [DecidableEq E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (s : ℝ) {t : Finset E} (ht0 : (0 : E) ∈ t)
    (ht : ∀ u, D.toClosedBall s u ≠ 0 → u ∈ t) :
    logCounting D s = ∑ u ∈ t, logCountingTerm D s u := by
  simp only [logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk, logCountingTerm]
  rw [Finset.sum_ite, Finset.filter_eq' t 0, ite_eq_left ht0, Finset.sum_singleton, add_comm]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := t.filter (· ≠ 0))]
  intro u hu
  rw [mem_support] at hu
  have h1 : D.toClosedBall s u ≠ 0 := fun h0 ↦ hu (by simp [h0])
  have h2 : u ≠ 0 := fun h0 ↦ hu (by simp [h0])
  exact Finset.mem_filter.mpr ⟨ht u h1, h2⟩

private lemma logCountingTerm_shift_le [DecidableEq E] {D : locallyFinsupp E ℤ} (hD : 0 ≤ D)
    (c : E) {lam r : ℝ} (hlam : 1 < lam) (hr : shiftRadiusThreshold lam c ≤ r) (z : E) :
    logCountingTerm (translate c D) r z ≤
      logCountingTerm D (lam * r) (z + c) +
        logCountingTerm (translate c D) (shiftRadiusThreshold lam c) z := by
  set r₀ := shiftRadiusThreshold lam c
  have hr₀_ge_one : 1 ≤ r₀ := le_max_left _ _
  have hr_ge_one : 1 ≤ r := hr₀_ge_one.trans hr
  have hr₀_pos : 0 < r₀ := by linarith
  have hr_pos : 0 < r := by linarith
  have hlam_sub_pos : 0 < lam - 1 := sub_pos.mpr hlam
  have hlamr_gt_r : r < lam * r := lt_mul_of_one_lt_left hr_pos hlam
  have hlamr_ge_one : 1 ≤ lam * r := hr_ge_one.trans hlamr_gt_r.le
  have hlamr_pos : 0 < lam * r := by linarith
  have hD_trans : 0 ≤ translate c D := (translate_nonneg_iff c D).mpr hD
  by_cases hzr : r < ‖z‖
  · rw [logCountingTerm_eq_zero_of_lt_norm hr_pos hzr]
    exact add_nonneg (logCountingTerm_nonneg hD hlamr_ge_one (z + c))
      (logCountingTerm_nonneg hD_trans hr₀_ge_one z)
  push Not at hzr
  set w := z + c
  have hDw : 0 ≤ (D w : ℝ) := Int.cast_nonneg (hD w)
  by_cases hw_large : lam / (lam - 1) * ‖c‖ < ‖w‖
  · have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg c
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hw_large
    have hw0 : w ≠ 0 := norm_pos_iff.mp hw_pos
    have hmul : lam * ‖c‖ < (lam - 1) * ‖w‖ := by
      have h1 := mul_lt_mul_of_pos_left hw_large hlam_sub_pos
      have h2 : (lam - 1) * (lam / (lam - 1) * ‖c‖) = lam * ‖c‖ := by
        have hne : lam - 1 ≠ 0 := hlam_sub_pos.ne'
        field_simp [hne]
      linarith
    have hz_gt : ‖w‖ / lam < ‖z‖ := by
      have htri : ‖w‖ - ‖c‖ ≤ ‖z‖ := by
        simpa [w] using norm_sub_norm_le w c
      have h1 : ‖w‖ / lam < ‖w‖ - ‖c‖ := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
      exact h1.trans_le htri
    have hz_pos : 0 < ‖z‖ := lt_trans (div_pos hw_pos (by linarith)) hz_gt
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hw_lt_lamz : ‖w‖ < lam * ‖z‖ := by
      have := (div_lt_iff₀ (by linarith : 0 < lam)).mp hz_gt
      linarith
    have hw_le_lamr : ‖w‖ ≤ lam * r := hw_lt_lamz.le.trans (by gcongr)
    rw [logCountingTerm_of_ne_zero_of_norm_le hr_pos hz0 hzr,
      logCountingTerm_of_ne_zero_of_norm_le hlamr_pos hw0 hw_le_lamr, translate_apply]
    have hlog_le : log (r * ‖z‖⁻¹) ≤ log (lam * r * ‖w‖⁻¹) := by
      apply log_le_log (by positivity)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hz_pos hw_pos]
      calc r * ‖w‖ ≤ r * (lam * ‖z‖) := by gcongr
        _ = lam * r * ‖z‖ := by ring
    calc (D w : ℝ) * log (r * ‖z‖⁻¹)
        ≤ (D w : ℝ) * log (lam * r * ‖w‖⁻¹) := mul_le_mul_of_nonneg_left hlog_le hDw
      _ ≤ (D w : ℝ) * log (lam * r * ‖w‖⁻¹) +
            logCountingTerm (translate c D) r₀ z :=
          le_add_of_nonneg_right (logCountingTerm_nonneg hD_trans hr₀_ge_one z)
  · push Not at hw_large
    have hr₀_bound : (2 * lam - 1) / (lam - 1) * ‖c‖ ≤ r₀ := le_max_right _ _
    have hz_le_r₀ : ‖z‖ ≤ r₀ := by
      have htri : ‖z‖ ≤ ‖w‖ + ‖c‖ := by
        simpa [w] using norm_sub_le w c
      have hsum : ‖w‖ + ‖c‖ ≤ (2 * lam - 1) / (lam - 1) * ‖c‖ := by
        have hident : lam / (lam - 1) * ‖c‖ + ‖c‖ = (2 * lam - 1) / (lam - 1) * ‖c‖ := by
          have hne : lam - 1 ≠ 0 := hlam_sub_pos.ne'
          field_simp [hne]
          ring
        linarith
      exact htri.trans (hsum.trans hr₀_bound)
    have hw_le_r₀ : ‖w‖ ≤ r₀ := by
      have hle : lam / (lam - 1) * ‖c‖ ≤ (2 * lam - 1) / (lam - 1) * ‖c‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
        exact div_le_div_of_nonneg_right (by linarith) hlam_sub_pos.le
      exact hw_large.trans (hle.trans hr₀_bound)
    have hdiff :
        logCountingTerm (translate c D) r z - logCountingTerm (translate c D) r₀ z =
          (D w : ℝ) * log (r / r₀) := by
      by_cases hz0 : z = 0
      · have hwc : w = c := by simp [w, hz0]
        simp only [logCountingTerm, hz0, ↓reduceIte, translate_apply, zero_add, hwc]
        rw [← mul_sub, ← log_div hr_pos.ne' hr₀_pos.ne']
      · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rw [logCountingTerm_of_ne_zero_of_norm_le hr_pos hz0 hzr,
          logCountingTerm_of_ne_zero_of_norm_le hr₀_pos hz0 hz_le_r₀, translate_apply, ← mul_sub]
        congr 1
        rw [log_mul hr_pos.ne' (inv_ne_zero hz_pos.ne'),
          log_mul hr₀_pos.ne' (inv_ne_zero hz_pos.ne'), add_sub_add_right_eq_sub,
          ← log_div hr_pos.ne' hr₀_pos.ne']
    suffices hbound : (D w : ℝ) * log (r / r₀) ≤ logCountingTerm D (lam * r) w by linarith
    by_cases hw0 : w = 0
    · simp only [logCountingTerm, hw0, ↓reduceIte]
      have hDw0 : 0 ≤ (D 0 : ℝ) := Int.cast_nonneg (hD 0)
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hr_pos hr₀_pos) ?_) hDw0
      exact (div_le_self hr_pos.le hr₀_ge_one).trans hlamr_gt_r.le
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_le_lamr : ‖w‖ ≤ lam * r := hw_le_r₀.trans (hr.trans hlamr_gt_r.le)
      rw [logCountingTerm_of_ne_zero_of_norm_le hlamr_pos hw0 hw_le_lamr]
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos hr_pos hr₀_pos) ?_) hDw
      calc r / r₀ ≤ r / ‖w‖ := div_le_div_of_nonneg_left hr_pos.le hw_pos hw_le_r₀
        _ ≤ (lam * r) / ‖w‖ := div_le_div_of_nonneg_right hlamr_gt_r.le hw_pos.le
        _ = lam * r * ‖w‖⁻¹ := div_eq_mul_inv _ _

/-- **Quantitative radial shift inequality for divisor counting functions**: for any proper normed
additive commutative group `E`, any non-negative locally finitely supported divisor `D` on `E`,
any shift `c : E`, any dilation factor `1 < lam`, and any radius
`shiftRadiusThreshold lam c ≤ r`, the counting function of `translate c D` at radius `r` is
bounded by the counting function of `D` at `lam * r` plus the threshold value at
`shiftRadiusThreshold lam c`. -/
theorem logCounting_translate_le [ProperSpace E] {D : locallyFinsupp E ℤ} (hD : 0 ≤ D)
    (c : E) {lam r : ℝ} (hlam : 1 < lam) (hr : shiftRadiusThreshold lam c ≤ r) :
    logCounting (translate c D) r ≤
      logCounting D (lam * r) + logCounting (translate c D) (shiftRadiusThreshold lam c) := by
  classical
  set r₀ := shiftRadiusThreshold lam c
  have hfin₁ : ((translate c D).toClosedBall r).support.Finite :=
    finiteSupport _ (isCompact_closedBall 0 |r|)
  have hfin₂ : (D.toClosedBall (lam * r)).support.Finite :=
    finiteSupport _ (isCompact_closedBall 0 |lam * r|)
  have hfin₃ : ((translate c D).toClosedBall r₀).support.Finite :=
    finiteSupport _ (isCompact_closedBall 0 |r₀|)
  let sZ : Finset E :=
    insert 0 (insert (-c) (hfin₁.toFinset ∪ hfin₃.toFinset ∪ hfin₂.toFinset.image (· - c)))
  have h0_sZ : (0 : E) ∈ sZ := Finset.mem_insert_self 0 _
  have hnegc_sZ : -c ∈ sZ := Finset.mem_insert_of_mem (Finset.mem_insert_self (-c) _)
  have hmem₁ : ∀ z, (translate c D).toClosedBall r z ≠ 0 → z ∈ sZ := fun z hz ↦
    Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_union_left _ <| Finset.mem_union_left _ <| hfin₁.mem_toFinset.mpr hz
  have hmem₃ : ∀ z, (translate c D).toClosedBall r₀ z ≠ 0 → z ∈ sZ := fun z hz ↦
    Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_union_left _ <| Finset.mem_union_right _ <| hfin₃.mem_toFinset.mpr hz
  let sW : Finset E := sZ.image (· + c)
  have h0_sW : (0 : E) ∈ sW := Finset.mem_image.mpr ⟨-c, hnegc_sZ, neg_add_cancel c⟩
  have hmem₂ : ∀ w, D.toClosedBall (lam * r) w ≠ 0 → w ∈ sW := by
    intro w hw
    refine Finset.mem_image.mpr ⟨w - c, ?_, sub_add_cancel w c⟩
    refine Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨w, hfin₂.mem_toFinset.mpr hw, rfl⟩
  rw [logCounting_eq_sum_of_subset (translate c D) r h0_sZ hmem₁,
    logCounting_eq_sum_of_subset D (lam * r) h0_sW hmem₂,
    logCounting_eq_sum_of_subset (translate c D) r₀ h0_sZ hmem₃,
    Finset.sum_image (fun x _ y _ hxy ↦ add_right_cancel hxy), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ ↦ logCountingTerm_shift_le hD c hlam hr z

end Function.locallyFinsuppWithin

namespace ValueDistribution

section GeneralNormedField

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Quantitative radial shift inequality for Nevanlinna counting functions**: for any proper
nontrivially normed field `𝕜`, any normed `𝕜`-vector space `F`, any map `f : 𝕜 → F`, any target
value `a : WithTop F`, any shift `c : 𝕜`, any dilation factor `1 < lam`, and any radius
`shiftRadiusThreshold lam c ≤ r`,
`logCounting (fun z ↦ f (z + c)) a r ≤ logCounting f a (lam * r) +
  logCounting (fun z ↦ f (z + c)) a (shiftRadiusThreshold lam c)`. -/
theorem logCounting_shift_le (f : 𝕜 → F) (a : WithTop F) (c : 𝕜) {lam r : ℝ}
    (hlam : 1 < lam) (hr : shiftRadiusThreshold lam c ≤ r) :
    logCounting (fun z ↦ f (z + c)) a r ≤
      logCounting f a (lam * r) +
        logCounting (fun z ↦ f (z + c)) a (shiftRadiusThreshold lam c) := by
  cases a with
  | top =>
    simp only [logCounting_top, divisor_shift_univ, Function.locallyFinsupp.negPart_translate]
    exact Function.locallyFinsuppWithin.logCounting_translate_le (negPart_nonneg _) c hlam hr
  | coe a₀ =>
    have hshift :
        divisor (fun z ↦ f (z + c) - a₀) Set.univ =
          Function.locallyFinsupp.translate c (divisor (fun z ↦ f z - a₀) Set.univ) :=
      divisor_shift_univ (fun z ↦ f z - a₀) c
    simp only [logCounting_coe, hshift, Function.locallyFinsupp.posPart_translate]
    exact Function.locallyFinsuppWithin.logCounting_translate_le (posPart_nonneg _) c hlam hr

/-- Negating a function leaves the pole logarithmic counting function `logCounting · ⊤`
unchanged. -/
@[simp]
theorem logCounting_neg (f : 𝕜 → F) :
    logCounting (-f) ⊤ = logCounting f ⊤ := by
  have h1 : (-f) = (-1 : 𝕜) • f := by ext z; simp
  have h2 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [h1, logCounting_const_smul_top h2]

end GeneralNormedField

/-!
## Goldberg--Ostrovskii Radial Shift Sandwich for the Nevanlinna Characteristic
-/

section CharacteristicShift

/-- The Cartan trailing-coefficient circle average of a complex function `g : ℂ → ℂ` at the origin:
`cartanConstant g = circleAverage (fun a ↦ log ‖meromorphicTrailingCoeffAt (g · - a) 0‖) 0 1`. -/
noncomputable def cartanConstant (g : ℂ → ℂ) : ℝ :=
  circleAverage (fun a ↦ log ‖meromorphicTrailingCoeffAt (g · - a) 0‖) 0 1

/-- Explicit definition of `ValueDistribution.cartanConstant`. -/
theorem cartanConstant_def (g : ℂ → ℂ) :
    cartanConstant g =
      circleAverage (fun a ↦ log ‖meromorphicTrailingCoeffAt (g · - a) 0‖) 0 1 := by
  rw [cartanConstant]

/-- When `g` has positive meromorphic order at the origin, `cartanConstant g = 0`. -/
theorem cartanConstant_of_meromorphicOrderAt_pos {g : ℂ → ℂ} (h : 0 < meromorphicOrderAt g 0) :
    cartanConstant g = 0 := by
  rw [cartanConstant_def]
  exact circleAverage_log_norm_meromorphicTrailingCoeffAt_of_meromorphicOrderAt_pos h

/-- When `g` has meromorphic order zero at the origin, `cartanConstant g` equals
`log⁺ ‖meromorphicTrailingCoeffAt g 0‖`. -/
theorem cartanConstant_of_meromorphicOrderAt_eq_zero {g : ℂ → ℂ}
    (h : meromorphicOrderAt g 0 = 0) :
    cartanConstant g = log⁺ ‖meromorphicTrailingCoeffAt g 0‖ :=
  circleAverage_log_norm_meromorphicTrailingCoeffAt_of_meromorphicOrderAt_eq_zero h

/-- When `g` has a pole at the origin (`meromorphicOrderAt g 0 < 0`), `cartanConstant g` equals
`log ‖meromorphicTrailingCoeffAt g 0‖`. -/
theorem cartanConstant_of_meromorphicOrderAt_lt_zero {g : ℂ → ℂ}
    (h : meromorphicOrderAt g 0 < 0) :
    cartanConstant g = log ‖meromorphicTrailingCoeffAt g 0‖ :=
  circleAverage_log_norm_meromorphicTrailingCoeffAt_of_meromorphicOrderAt_lt_zero h

/-- The Cartan constant of the zero function vanishes. -/
@[simp]
theorem cartanConstant_zero : cartanConstant (0 : ℂ → ℂ) = 0 := by
  apply cartanConstant_of_meromorphicOrderAt_pos
  rw [show (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) from rfl, meromorphicOrderAt_const]
  simp

/-- The Cartan constant of a constant function `z ↦ w` equals `log⁺ ‖w‖`. -/
@[simp]
theorem cartanConstant_const (w : ℂ) : cartanConstant (fun _ ↦ w) = log⁺ ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    rw [norm_zero, posLog_zero]
    exact cartanConstant_zero
  · rw [cartanConstant_of_meromorphicOrderAt_eq_zero]
    · simp
    · classical
      simp [meromorphicOrderAt_const, hw]

/-- Cartan's formula expressed in terms of `ValueDistribution.cartanConstant`. -/
theorem characteristic_top_eq_circleAverage_add_cartanConstant {g : ℂ → ℂ} {R : ℝ}
    (hg : Meromorphic g) (hR : R ≠ 0) :
    characteristic g ⊤ R = circleAverage (logCounting g · R) 0 1 + cartanConstant g :=
  characteristic_top_eq_circleAverage_add_circleAverage hg hR

/-- **Goldberg--Ostrovskii upper radial shift inequality**: for any meromorphic function
`f : ℂ → ℂ`, any shift `c : ℂ`, any dilation factor `1 < lam`, and any radius
`shiftRadiusThreshold lam c ≤ r`,
`characteristic (fun z ↦ f (z + c)) ⊤ r ≤ characteristic f ⊤ (lam * r) +
  characteristic (fun z ↦ f (z + c)) ⊤ (shiftRadiusThreshold lam c) - cartanConstant f`. -/
theorem characteristic_shift_top_le {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) {lam r : ℝ}
    (hlam : 1 < lam) (hr : shiftRadiusThreshold lam c ≤ r) :
    characteristic (fun z ↦ f (z + c)) ⊤ r ≤
      characteristic f ⊤ (lam * r) +
        characteristic (fun z ↦ f (z + c)) ⊤ (shiftRadiusThreshold lam c) -
        cartanConstant f := by
  set r₀ := shiftRadiusThreshold lam c
  have hr₀_ge_one : 1 ≤ r₀ := one_le_shiftRadiusThreshold lam c
  have hr_pos : 0 < r := zero_lt_one.trans_le (hr₀_ge_one.trans hr)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_ge_one
  have hlamr_pos : 0 < lam * r := mul_pos (zero_lt_one.trans hlam) hr_pos
  have hf_shift : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  rw [characteristic_top_eq_circleAverage_add_cartanConstant hf_shift hr_pos.ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf hlamr_pos.ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf_shift hr₀_pos.ne']
  have hint₁ : CircleIntegrable (logCounting (fun z ↦ f (z + c)) · r) 0 1 :=
    circleIntegrable_logCounting hf_shift
  have hint₂ : CircleIntegrable (logCounting f · (lam * r)) 0 1 :=
    circleIntegrable_logCounting hf
  have hint₃ : CircleIntegrable (logCounting (fun z ↦ f (z + c)) · r₀) 0 1 :=
    circleIntegrable_logCounting hf_shift
  have havg : circleAverage (logCounting (fun z ↦ f (z + c)) · r) 0 1 ≤
      circleAverage (logCounting f · (lam * r)) 0 1 +
        circleAverage (logCounting (fun z ↦ f (z + c)) · r₀) 0 1 := by
    rw [← circleAverage_add hint₂ hint₃]
    exact circleAverage_mono hint₁ (hint₂.add hint₃) fun a _ ↦ logCounting_shift_le f a c hlam hr
  linarith

/-- **Goldberg--Ostrovskii lower radial shift inequality**: for any meromorphic function
`f : ℂ → ℂ`, any shift `c : ℂ`, any dilation factor `1 < lam`, and any radius
`shiftRadiusThreshold lam c ≤ r`,
`characteristic f ⊤ r ≤ characteristic (fun z ↦ f (z + c)) ⊤ (lam * r) +
  characteristic f ⊤ (shiftRadiusThreshold lam c) - cartanConstant (fun z ↦ f (z + c))`. -/
theorem characteristic_top_le_shift {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) {lam r : ℝ}
    (hlam : 1 < lam) (hr : shiftRadiusThreshold lam c ≤ r) :
    characteristic f ⊤ r ≤
      characteristic (fun z ↦ f (z + c)) ⊤ (lam * r) +
        characteristic f ⊤ (shiftRadiusThreshold lam c) -
        cartanConstant (fun z ↦ f (z + c)) := by
  have hf_shift : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hr' : shiftRadiusThreshold lam (-c) ≤ r := by
    rwa [shiftRadiusThreshold_neg]
  have h := characteristic_shift_top_le hf_shift (-c) hlam hr'
  have heq : (fun z ↦ f (z + c + -c)) = f := by
    ext z
    simp
  simpa [heq] using h

/-- Asymptotic upper shift bound: for any meromorphic function `f : ℂ → ℂ`, shift `c : ℂ`, and
dilation factor `1 < lam`, there exists `K ≥ 0` such that eventually as `r → ∞`,
`characteristic (fun z ↦ f (z + c)) ⊤ r ≤ characteristic f ⊤ (lam * r) + K`. -/
theorem exists_characteristic_shift_top_eventuallyLE {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ K ≥ 0, ∀ᶠ r in atTop,
      characteristic (fun z ↦ f (z + c)) ⊤ r ≤ characteristic f ⊤ (lam * r) + K := by
  let C := characteristic (fun z ↦ f (z + c)) ⊤ (shiftRadiusThreshold lam c) - cartanConstant f
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (shiftRadiusThreshold lam c)] with r hr
  have h1 := characteristic_shift_top_le hf c hlam hr
  have h2 : C ≤ max C 0 := le_max_left _ _
  linarith

/-- Asymptotic lower shift bound: for any meromorphic function `f : ℂ → ℂ`, shift `c : ℂ`, and
dilation factor `1 < lam`, there exists `K ≥ 0` such that eventually as `r → ∞`,
`characteristic f ⊤ r ≤ characteristic (fun z ↦ f (z + c)) ⊤ (lam * r) + K`. -/
theorem exists_characteristic_top_le_shift_eventually {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {lam : ℝ} (hlam : 1 < lam) :
    ∃ K ≥ 0, ∀ᶠ r in atTop,
      characteristic f ⊤ r ≤ characteristic (fun z ↦ f (z + c)) ⊤ (lam * r) + K := by
  let C := characteristic f ⊤ (shiftRadiusThreshold lam c) - cartanConstant (fun z ↦ f (z + c))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (shiftRadiusThreshold lam c)] with r hr
  have h1 := characteristic_top_le_shift hf c hlam hr
  have h2 : C ≤ max C 0 := le_max_left _ _
  linarith

end CharacteristicShift

/-!
## Multi-Increment Forward Differences of Meromorphic Functions
-/

section ForwardDifferences

/-- The single-step forward difference `Δ_[c] f` of a meromorphic function `f` is meromorphic. -/
@[fun_prop]
theorem _root_.Meromorphic.fwdDiff {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : Meromorphic f) (c : 𝕜) :
    Meromorphic (Δ_[c] f) := by
  have hf_shift : Meromorphic (fun z ↦ f (z + c)) :=
    Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  exact hf_shift.sub hf

/-- Any `n`-th iterate `(Δ_[c])^[n] f` of the forward difference of a meromorphic function `f` is
meromorphic. -/
@[fun_prop]
theorem _root_.Meromorphic.fwdDiff_iter {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : Meromorphic f) (c : 𝕜) (n : ℕ) :
    Meromorphic ((Δ_[c])^[n] f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hf.fwdDiff c)

/-- The multi-increment forward difference `TauCeti.fwdDiffList cs f` of a meromorphic function `f`
along any finite list of increments `cs` is meromorphic. -/
@[fun_prop]
theorem _root_.Meromorphic.fwdDiffList {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} (hf : Meromorphic f) (cs : List 𝕜) :
    Meromorphic (TauCeti.fwdDiffList cs f) := by
  induction cs with
  | nil => simpa using hf
  | cons c cs ih =>
    rw [TauCeti.fwdDiffList_cons]
    exact ih.fwdDiff c

/-- Negating a function leaves the proximity function `proximity · ⊤` unchanged. -/
@[simp]
theorem proximity_neg {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) :
    proximity (-f) ⊤ = proximity f ⊤ := by
  ext r
  simp [proximity_top]

/-- Negating a function leaves the Nevanlinna characteristic `characteristic · ⊤` unchanged. -/
@[simp]
theorem characteristic_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) :
    characteristic (-f) ⊤ = characteristic f ⊤ := by
  rw [characteristic, characteristic, proximity_neg, logCounting_neg]

/-- For `1 ≤ r`, the Nevanlinna characteristic of `f₁ - f₂` at `⊤` is bounded by
`characteristic f₁ ⊤ r + characteristic f₂ ⊤ r + log 2`. -/
theorem characteristic_sub_top_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f₁ f₂ : ℂ → E} {r : ℝ} (hf₁ : Meromorphic f₁) (hf₂ : Meromorphic f₂) (hr : 1 ≤ r) :
    characteristic (f₁ - f₂) ⊤ r ≤ characteristic f₁ ⊤ r + characteristic f₂ ⊤ r + log 2 := by
  rw [sub_eq_add_neg, ← characteristic_neg f₂]
  exact characteristic_add_top_le hf₁ hf₂.neg hr

/-- **Multi-increment forward difference characteristic bound**: for any meromorphic function
`f : ℂ → ℂ`, any finite list of complex increments `cs : List ℂ`, and any dilation factor
`1 < lam`, there exists `K ≥ 0` such that eventually as `r → ∞`,
`characteristic (TauCeti.fwdDiffList cs f) ⊤ r ≤
  (2 : ℝ) ^ cs.length * characteristic f ⊤ (lam * r) + K`. -/
theorem exists_characteristic_fwdDiffList_top_eventuallyLE {f : ℂ → ℂ} (hf : Meromorphic f)
    (cs : List ℂ) {lam : ℝ} (hlam : 1 < lam) :
    ∃ K ≥ 0, ∀ᶠ r in atTop,
      characteristic (TauCeti.fwdDiffList cs f) ⊤ r ≤
        (2 : ℝ) ^ cs.length * characteristic f ⊤ (lam * r) + K := by
  induction cs generalizing lam with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hlamr : 0 < lam * r := mul_pos (zero_lt_one.trans hlam) hr
    have hmono : characteristic f ⊤ r ≤ characteristic f ⊤ (lam * r) :=
      characteristic_monotoneOn hf hr hlamr (le_mul_of_one_le_left hr.le hlam.le)
    simpa using hmono
  | cons c cs ih =>
    set μ := √lam
    have hμ_gt_one : 1 < μ := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hlam
    have hμ_sq : μ * μ = lam := Real.mul_self_sqrt (zero_lt_one.trans hlam).le
    set h := TauCeti.fwdDiffList cs f
    have hh_mero : Meromorphic h := hf.fwdDiffList cs
    have hh_shift_mero : Meromorphic (fun z ↦ h (z + c)) :=
      Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hh_mero
    obtain ⟨K₁, hK₁_nonneg, hK₁⟩ := exists_characteristic_shift_top_eventuallyLE hh_mero c hμ_gt_one
    obtain ⟨K₂, hK₂_nonneg, hK₂⟩ := ih hμ_gt_one
    have hK₂_scaled : ∀ᶠ r in atTop,
        characteristic h ⊤ (μ * r) ≤ (2 : ℝ) ^ cs.length * characteristic f ⊤ (lam * r) + K₂ := by
      have htendsto : Tendsto (fun r : ℝ ↦ μ * r) atTop atTop :=
        Filter.tendsto_id.const_mul_atTop (zero_lt_one.trans hμ_gt_one)
      filter_upwards [htendsto.eventually hK₂] with r hr
      simpa [← mul_assoc, hμ_sq] using hr
    refine ⟨2 * K₂ + K₁ + log 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ), hK₁, hK₂_scaled] with r hr1 hr_shift hr_ih
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hμr_pos : 0 < μ * r := mul_pos (zero_lt_one.trans hμ_gt_one) hr_pos
    have hmono_h : characteristic h ⊤ r ≤ characteristic h ⊤ (μ * r) :=
      characteristic_monotoneOn hh_mero hr_pos hμr_pos
        (le_mul_of_one_le_left hr_pos.le hμ_gt_one.le)
    have hsub_le : characteristic (Δ_[c] h) ⊤ r ≤
        characteristic (fun z ↦ h (z + c)) ⊤ r + characteristic h ⊤ r + log 2 :=
      characteristic_sub_top_le hh_shift_mero hh_mero hr1
    rw [TauCeti.fwdDiffList_cons, List.length_cons, pow_succ']
    linarith

/-- **Iterated single-step forward difference characteristic bound**: for any meromorphic function
`f : ℂ → ℂ`, any increment `c : ℂ`, any order `n : ℕ`, and any dilation factor `1 < lam`, there
exists `K ≥ 0` such that eventually as `r → ∞`,
`characteristic ((Δ_[c])^[n] f) ⊤ r ≤ (2 : ℝ) ^ n * characteristic f ⊤ (lam * r) + K`. -/
theorem exists_characteristic_fwdDiff_iter_top_eventuallyLE {f : ℂ → ℂ} (hf : Meromorphic f)
    (c : ℂ) (n : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    ∃ K ≥ 0, ∀ᶠ r in atTop,
      characteristic ((Δ_[c])^[n] f) ⊤ r ≤ (2 : ℝ) ^ n * characteristic f ⊤ (lam * r) + K := by
  simpa [TauCeti.fwdDiffList_replicate] using
    exists_characteristic_fwdDiffList_top_eventuallyLE hf (List.replicate n c) hlam

/-- Asymptotic `O(1)` formulation of the multi-increment forward difference characteristic bound:
the positive part of `characteristic (TauCeti.fwdDiffList cs f) ⊤ r -
  2 ^ cs.length * characteristic f ⊤ (lam * r)` is `O(1)` as `r → ∞`. -/
theorem isBigO_posPart_characteristic_fwdDiffList_sub {f : ℂ → ℂ} (hf : Meromorphic f)
    (cs : List ℂ) {lam : ℝ} (hlam : 1 < lam) :
    (fun r ↦ (characteristic (TauCeti.fwdDiffList cs f) ⊤ r -
      (2 : ℝ) ^ cs.length * characteristic f ⊤ (lam * r))⁺) =O[atTop] (1 : ℝ → ℝ) := by
  obtain ⟨K, hK_nonneg, hK⟩ := exists_characteristic_fwdDiffList_top_eventuallyLE hf cs hlam
  refine isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [hK] with r hr
  have hle : (characteristic (TauCeti.fwdDiffList cs f) ⊤ r -
      (2 : ℝ) ^ cs.length * characteristic f ⊤ (lam * r))⁺ ≤ K := by
    rw [posPart_def]
    exact max_le (by linarith) hK_nonneg
  have hnonneg : 0 ≤ (characteristic (TauCeti.fwdDiffList cs f) ⊤ r -
      (2 : ℝ) ^ cs.length * characteristic f ⊤ (lam * r))⁺ := posPart_nonneg _
  simpa [Real.norm_of_nonneg hnonneg] using hle

/-- Asymptotic `O(1)` formulation of the `n`-th single-step forward difference characteristic bound:
the positive part of `characteristic ((Δ_[c])^[n] f) ⊤ r - 2 ^ n * characteristic f ⊤ (lam * r)` is
`O(1)` as `r → ∞`. -/
theorem isBigO_posPart_characteristic_fwdDiff_iter_sub {f : ℂ → ℂ} (hf : Meromorphic f)
    (c : ℂ) (n : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    (fun r ↦ (characteristic ((Δ_[c])^[n] f) ⊤ r -
      (2 : ℝ) ^ n * characteristic f ⊤ (lam * r))⁺) =O[atTop] (1 : ℝ → ℝ) := by
  simpa [TauCeti.fwdDiffList_replicate] using
    isBigO_posPart_characteristic_fwdDiffList_sub hf (List.replicate n c) hlam

end ForwardDifferences

/-!
## Concrete Witness: Strict Radial Growth Under Shift
-/

section Witness

private lemma divisor_id_sub_const_univ [DecidableEq ℂ] (z₀ : ℂ) :
    divisor (fun z : ℂ ↦ z - z₀) Set.univ = Function.locallyFinsuppWithin.single z₀ 1 := by
  ext z
  rw [Function.locallyFinsuppWithin.single_apply]
  split_ifs with hz
  · subst hz
    exact divisor_sub_const_self (mem_univ z)
  · exact divisor_sub_const_of_ne hz

/-- For the rational function `z ↦ (z - 2)⁻¹`, whose unique pole lies at `z = 2` outside the
closed unit disk, the pole counting function at radius `r = 1` vanishes:
`N(1, ∞, (· - 2)⁻¹) = 0`. -/
theorem logCounting_inv_sub_two_top_one :
    logCounting (fun z : ℂ ↦ (z - 2)⁻¹) ⊤ 1 = 0 := by
  classical
  have h1 : divisor (fun z : ℂ ↦ (z - 2)⁻¹) Set.univ =
      -Function.locallyFinsuppWithin.single (2 : ℂ) 1 := by
    rw [divisor_fun_inv, divisor_id_sub_const_univ]
  have h2 : (divisor (fun z : ℂ ↦ (z - 2)⁻¹) Set.univ)⁻ =
      Function.locallyFinsuppWithin.single (2 : ℂ) 1 := by
    rw [h1, negPart_neg]
    ext z
    simp only [Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> simp
  rw [logCounting_top, h2]
  simp only [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  have h0 : Function.locallyFinsuppWithin.single (2 : ℂ) (1 : ℤ) 0 = 0 := by
    simp [Function.locallyFinsuppWithin.single_apply]
  have hball : Function.locallyFinsuppWithin.toClosedBall 1
      (Function.locallyFinsuppWithin.single (2 : ℂ) 1) = 0 := by
    ext z
    by_cases hz : z ∈ closedBall (0 : ℂ) |1|
    · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within _ hz]
      have hne : z ≠ 2 := by
        intro h2
        subst h2
        rw [mem_closedBall_zero_iff] at hz
        norm_num at hz
      simp [Function.locallyFinsuppWithin.single_apply, hne]
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  simp [h0, hball]

/-- Shifting `z ↦ (z - 2)⁻¹` by `c = 2` moves its pole to the origin `z = 0`, so for every
`0 ≤ r`, `N(r, ∞, (· + 2 - 2)⁻¹) = log r`. -/
theorem logCounting_shift_two_inv_sub_two_top (r : ℝ) (hr : 0 ≤ r) :
    logCounting (fun z : ℂ ↦ ((z + 2) - 2)⁻¹) ⊤ r = log r := by
  classical
  have heq : (fun z : ℂ ↦ ((z + 2) - 2)⁻¹) = (fun z : ℂ ↦ (z - 0)⁻¹) := by
    ext z
    simp
  rw [heq]
  have h1 : divisor (fun z : ℂ ↦ (z - 0)⁻¹) Set.univ =
      -Function.locallyFinsuppWithin.single (0 : ℂ) 1 := by
    rw [divisor_fun_inv, divisor_id_sub_const_univ]
  have h2 : (divisor (fun z : ℂ ↦ (z - 0)⁻¹) Set.univ)⁻ =
      Function.locallyFinsuppWithin.single (0 : ℂ) 1 := by
    rw [h1, negPart_neg]
    ext z
    simp only [Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> simp
  rw [logCounting_top, h2]
  have hr' : ‖(0 : ℂ)‖ ≤ r := by simpa using hr
  rw [Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const hr']
  simp

/-- Non-vacuity witness for radial shift inequalities: for `f(z) = (z - 2)⁻¹` and `c = 2`,
`N(1, ∞, f) = 0 < log 2 = N(2, ∞, f(· + 2))`, demonstrating that shifting a pole to the origin
strictly increases the counting function before the threshold `shiftRadiusThreshold lam 2`. -/
theorem logCounting_inv_sub_two_top_one_lt_shift_two :
    logCounting (fun z : ℂ ↦ (z - 2)⁻¹) ⊤ 1 <
      logCounting (fun z : ℂ ↦ ((z + 2) - 2)⁻¹) ⊤ 2 := by
  rw [logCounting_inv_sub_two_top_one, logCounting_shift_two_inv_sub_two_top 2 (by norm_num)]
  exact log_pos (by norm_num)

end Witness

end ValueDistribution
