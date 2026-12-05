module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Pointwise Band Exceedance, Out-of-Band Rates, and Sample RMSE

This module develops pointwise interval band exceedance losses, nearest-bound distances,
finite-sample empirical strict and weak out-of-band violation rates, and finite-sample root mean
squared error (RMSE) for interval regression in `PaperLib.Statistics`.

## Main declarations

- `PaperLib.Statistics.bandUpperExceedance`, `PaperLib.Statistics.bandLowerExceedance`,
  `PaperLib.Statistics.bandExceedance`: upper, lower, and total pointwise interval band exceedances,
  piecewise boundary characterizations, `bandExceedance_eq_zero_iff`, `bandExceedance_eq_max`,
  `epigraph_bandExceedance_le`, monotonicity under band widening, and joint convexity in `(u, l)`.
- `PaperLib.Statistics.nearestBoundDistance`,
  `PaperLib.Statistics.bandExceedance_eq_nearestBoundDistance`: nearest interval boundary distance
  and exact agreement with `bandExceedance` outside valid bands `[l, u]` versus zero-loss
  separation in the interior.
- `PaperLib.Statistics.strictOutOfBandRate`, `PaperLib.Statistics.weakOutOfBandRate`: empirical
  strict and weak out-of-band rates on finite samples `s : Finset κ`, `[0, 1]` bounds, widening
  monotonicity, `strictOutOfBandRate_le_weakOutOfBandRate`, and strict-vs-weak separation
  witnesses on nonempty samples.
- `PaperLib.Statistics.sampleRMSE`, `PaperLib.Statistics.sampleRMSE_zero_iff`: finite-sample root
  mean squared error and its vanishing characterization on nonempty finite samples.
-/

public section

namespace PaperLib.Statistics

/-! ### Pointwise Band Exceedance and Nearest-Bound Distance -/

section PointwiseBandLoss

/-- Upper band exceedance $\max(y - u, 0)$ measuring how far target $y$ lies above upper
bound $u$. -/
def bandUpperExceedance (y u : ℝ) : ℝ := max (y - u) 0

lemma bandUpperExceedance_def (y : ℝ) :
    bandUpperExceedance y = fun u ↦ max (y - u) 0 := by rfl

@[simp, grind =] lemma bandUpperExceedance_apply (y u : ℝ) :
    bandUpperExceedance y u = max (y - u) 0 := by rfl

lemma bandUpperExceedance_nonneg (y u : ℝ) : 0 ≤ bandUpperExceedance y u := le_max_right _ _

lemma bandUpperExceedance_of_le {y u : ℝ} (h : y ≤ u) : bandUpperExceedance y u = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma bandUpperExceedance_of_ge {y u : ℝ} (h : u ≤ y) : bandUpperExceedance y u = y - u :=
  max_eq_left (sub_nonneg.mpr h)

lemma bandUpperExceedance_eq_zero_iff {y u : ℝ} : bandUpperExceedance y u = 0 ↔ y ≤ u := by
  simp

lemma sub_le_bandUpperExceedance (y u : ℝ) : y - u ≤ bandUpperExceedance y u := le_max_left _ _

lemma bandUpperExceedance_le_of_le {y u u' : ℝ} (hu : u ≤ u') :
    bandUpperExceedance y u' ≤ bandUpperExceedance y u :=
  max_le_max_right 0 (sub_le_sub_left hu y)

/-- Lower band exceedance $\max(l - y, 0)$ measuring how far target $y$ lies below lower
bound $l$. -/
def bandLowerExceedance (y l : ℝ) : ℝ := max (l - y) 0

lemma bandLowerExceedance_def (y : ℝ) :
    bandLowerExceedance y = fun l ↦ max (l - y) 0 := by rfl

@[simp, grind =] lemma bandLowerExceedance_apply (y l : ℝ) :
    bandLowerExceedance y l = max (l - y) 0 := by rfl

lemma bandLowerExceedance_nonneg (y l : ℝ) : 0 ≤ bandLowerExceedance y l := le_max_right _ _

lemma bandLowerExceedance_of_le {y l : ℝ} (h : l ≤ y) : bandLowerExceedance y l = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma bandLowerExceedance_of_ge {y l : ℝ} (h : y ≤ l) : bandLowerExceedance y l = l - y :=
  max_eq_left (sub_nonneg.mpr h)

lemma bandLowerExceedance_eq_zero_iff {y l : ℝ} : bandLowerExceedance y l = 0 ↔ l ≤ y := by
  simp

lemma sub_le_bandLowerExceedance (y l : ℝ) : l - y ≤ bandLowerExceedance y l := le_max_left _ _

lemma bandLowerExceedance_le_of_le {y l l' : ℝ} (hl : l' ≤ l) :
    bandLowerExceedance y l' ≤ bandLowerExceedance y l :=
  max_le_max_right 0 (sub_le_sub_right hl y)

/-- Total pointwise interval band exceedance
$e_{\mathrm{band}}(y; u, l) = \max(y - u, 0) + \max(l - y, 0)$. -/
def bandExceedance (y u l : ℝ) : ℝ := bandUpperExceedance y u + bandLowerExceedance y l

lemma bandExceedance_def (y u : ℝ) :
    bandExceedance y u = fun l ↦ bandUpperExceedance y u + bandLowerExceedance y l := by rfl

@[simp, grind =] lemma bandExceedance_apply (y u l : ℝ) :
    bandExceedance y u l = bandUpperExceedance y u + bandLowerExceedance y l := by rfl

/-- Pointwise band exceedance is always nonnegative. -/
theorem bandExceedance_nonneg (y u l : ℝ) : 0 ≤ bandExceedance y u l :=
  add_nonneg (bandUpperExceedance_nonneg y u) (bandLowerExceedance_nonneg y l)

/-- Pointwise band exceedance vanishes on the collapsed band $u = l = y$. -/
theorem bandExceedance_self (y : ℝ) : bandExceedance y y y = 0 := by simp

/-- Pointwise band exceedance vanishes whenever $l \le y \le u$. -/
theorem bandExceedance_of_le_of_le {y u l : ℝ} (hl : l ≤ y) (hu : y ≤ u) :
    bandExceedance y u l = 0 := by
  rw [bandExceedance_apply, bandUpperExceedance_of_le hu, bandLowerExceedance_of_le hl, add_zero]

/-- Below a valid band ($l \le u$ and $y < l$), band exceedance equals $l - y$. -/
theorem bandExceedance_of_lt_left {y u l : ℝ} (hlu : l ≤ u) (hyl : y < l) :
    bandExceedance y u l = l - y := by
  rw [bandExceedance_apply, bandUpperExceedance_of_le (hyl.le.trans hlu),
    bandLowerExceedance_of_ge hyl.le, zero_add]

/-- Above a valid band ($l \le u$ and $u < y$), band exceedance equals $y - u$. -/
theorem bandExceedance_of_gt_right {y u l : ℝ} (hlu : l ≤ u) (huy : u < y) :
    bandExceedance y u l = y - u := by
  rw [bandExceedance_apply, bandUpperExceedance_of_ge huy.le,
    bandLowerExceedance_of_le (hlu.trans huy.le), add_zero]

/-- Pointwise band exceedance vanishes if and only if $l \le y \le u$. -/
theorem bandExceedance_eq_zero_iff {y u l : ℝ} :
    bandExceedance y u l = 0 ↔ l ≤ y ∧ y ≤ u := by
  rw [bandExceedance_apply, add_eq_zero_iff_of_nonneg (bandUpperExceedance_nonneg y u)
    (bandLowerExceedance_nonneg y l), bandUpperExceedance_eq_zero_iff,
    bandLowerExceedance_eq_zero_iff, and_comm]

/-- For a valid band ($l \le u$), `bandExceedance` equals $\max(\max(y - u, l - y), 0)$. -/
theorem bandExceedance_eq_max {y u l : ℝ} (hlu : l ≤ u) :
    bandExceedance y u l = max (max (y - u) (l - y)) 0 := by
  rcases lt_or_ge y l with hyl | hly
  · rw [bandExceedance_of_lt_left hlu hyl, max_eq_right (show y - u ≤ l - y by linarith),
      max_eq_left (show 0 ≤ l - y by linarith)]
  · rcases le_or_gt y u with hyu | huy
    · rw [bandExceedance_of_le_of_le hly hyu]
      exact (max_eq_right (max_le (sub_nonpos.mpr hyu) (sub_nonpos.mpr hly))).symm
    · rw [bandExceedance_of_gt_right hlu huy, max_eq_left (show l - y ≤ y - u by linarith),
        max_eq_left (show 0 ≤ y - u by linarith)]

/-- Epigraph slack upper bound for `bandExceedance`. -/
theorem epigraph_bandExceedance_le {y u l jU jL : ℝ}
    (hjU₀ : 0 ≤ jU) (hjL₀ : 0 ≤ jL) (hjU : y - u ≤ jU) (hjL : l - y ≤ jL) :
    bandExceedance y u l ≤ jU + jL := by
  rw [bandExceedance_apply, bandUpperExceedance_apply, bandLowerExceedance_apply]
  exact add_le_add (max_le hjU hjU₀) (max_le hjL hjL₀)

/-- Band exceedance is monotone nonincreasing under band widening ($u \le u'$ and $l' \le l$). -/
theorem bandExceedance_le_of_le {y u u' l l' : ℝ} (hu : u ≤ u') (hl : l' ≤ l) :
    bandExceedance y u' l' ≤ bandExceedance y u l :=
  add_le_add (bandUpperExceedance_le_of_le hu) (bandLowerExceedance_le_of_le hl)

/-- Pointwise band exceedance is jointly convex in the bounds $(u, l)$. -/
theorem bandExceedance_convex_comb {y u₁ u₂ l₁ l₂ t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    bandExceedance y ((1 - t) * u₁ + t * u₂) ((1 - t) * l₁ + t * l₂) ≤
      (1 - t) * bandExceedance y u₁ l₁ + t * bandExceedance y u₂ l₂ := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  simp only [bandExceedance_apply, bandUpperExceedance_apply, bandLowerExceedance_apply]
  have hu : max (y - ((1 - t) * u₁ + t * u₂)) 0 ≤
      (1 - t) * max (y - u₁) 0 + t * max (y - u₂) 0 := by
    refine max_le ?_ (by positivity)
    calc
      y - ((1 - t) * u₁ + t * u₂) = (1 - t) * (y - u₁) + t * (y - u₂) := by ring
      _ ≤ (1 - t) * max (y - u₁) 0 + t * max (y - u₂) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₀)
  have hl : max ((1 - t) * l₁ + t * l₂ - y) 0 ≤
      (1 - t) * max (l₁ - y) 0 + t * max (l₂ - y) 0 := by
    refine max_le ?_ (by positivity)
    calc
      (1 - t) * l₁ + t * l₂ - y = (1 - t) * (l₁ - y) + t * (l₂ - y) := by ring
      _ ≤ (1 - t) * max (l₁ - y) 0 + t * max (l₂ - y) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₀)
  linarith

/-- Nearest boundary distance $\min(|y - u|, |y - l|)$ to the interval endpoints $u$ and $l$. -/
def nearestBoundDistance (y u l : ℝ) : ℝ := min |y - u| |y - l|

lemma nearestBoundDistance_def (y u : ℝ) :
    nearestBoundDistance y u = fun l ↦ min |y - u| |y - l| := by rfl

@[simp, grind =] lemma nearestBoundDistance_apply (y u l : ℝ) :
    nearestBoundDistance y u l = min |y - u| |y - l| := by rfl

lemma nearestBoundDistance_nonneg (y u l : ℝ) : 0 ≤ nearestBoundDistance y u l :=
  le_min (abs_nonneg _) (abs_nonneg _)

/-- Outside a valid band ($l \le u$ and $y < l \lor u < y$), `bandExceedance` equals
`nearestBoundDistance`. -/
theorem bandExceedance_eq_nearestBoundDistance {y u l : ℝ} (hlu : l ≤ u)
    (hout : y < l ∨ u < y) : bandExceedance y u l = nearestBoundDistance y u l := by
  rw [nearestBoundDistance_apply]
  rcases hout with hyl | huy
  · rw [bandExceedance_of_lt_left hlu hyl, abs_of_neg (sub_neg.mpr (hyl.trans_le hlu)),
      abs_of_neg (sub_neg.mpr hyl), neg_sub, neg_sub]
    exact (min_eq_right (show l - y ≤ u - y by linarith)).symm
  · rw [bandExceedance_of_gt_right hlu huy, abs_of_pos (sub_pos.mpr huy),
      abs_of_pos (sub_pos.mpr (hlu.trans_lt huy))]
    exact (min_eq_left (show y - u ≤ y - l by linarith)).symm

/-- For every valid band ($l \le u$), `bandExceedance` never exceeds `nearestBoundDistance`:
inside $[l, u]$ it vanishes while `nearestBoundDistance` remains nonnegative, and outside $[l, u]$
the two coincide. -/
theorem bandExceedance_le_nearestBoundDistance {y u l : ℝ} (hlu : l ≤ u) :
    bandExceedance y u l ≤ nearestBoundDistance y u l := by
  rcases lt_or_ge y l with hyl | hly
  · exact (bandExceedance_eq_nearestBoundDistance hlu (Or.inl hyl)).le
  · rcases le_or_gt y u with hyu | huy
    · rw [bandExceedance_of_le_of_le hly hyu]
      exact nearestBoundDistance_nonneg y u l
    · exact (bandExceedance_eq_nearestBoundDistance hlu (Or.inr huy)).le

/-- Inside a band ($l \le y \le u$), `bandExceedance` vanishes and is bounded above by
`nearestBoundDistance`. -/
theorem bandExceedance_eq_zero_le_nearestBoundDistance {y u l : ℝ} (hl : l ≤ y) (hu : y ≤ u) :
    bandExceedance y u l = 0 ∧ bandExceedance y u l ≤ nearestBoundDistance y u l :=
  ⟨bandExceedance_of_le_of_le hl hu,
    (bandExceedance_of_le_of_le hl hu).symm ▸ nearestBoundDistance_nonneg y u l⟩

/-- Strictly inside a band ($l < y < u$), `bandExceedance` is $0$ whereas `nearestBoundDistance`
is strictly positive. -/
theorem bandExceedance_lt_nearestBoundDistance_of_lt {y u l : ℝ} (hl : l < y) (hu : y < u) :
    bandExceedance y u l = 0 ∧ 0 < nearestBoundDistance y u l := by
  refine ⟨bandExceedance_of_le_of_le hl.le hu.le, ?_⟩
  rw [nearestBoundDistance_apply, lt_min_iff]
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr hu.ne), abs_pos.mpr (sub_ne_zero.mpr hl.ne')⟩

end PointwiseBandLoss

/-! ### Empirical Out-of-Band Rates and Sample RMSE -/

section OutOfBandDefs

variable {κ : Type*}

/-- Empirical strict out-of-band rate on a finite index set `s`, equal to the fraction of
indices `k ∈ s` satisfying `u k < y k ∨ y k < l k` (totalized to `0` when `s = ∅`). -/
noncomputable def strictOutOfBandRate (s : Finset κ) (y u l : κ → ℝ) : ℝ :=
  ((@Finset.filter κ (fun k ↦ u k < y k ∨ y k < l k) (Classical.decPred _) s).card : ℝ) /
    (s.card : ℝ)

lemma strictOutOfBandRate_def (s : Finset κ) (y u : κ → ℝ) :
    strictOutOfBandRate s y u = fun l ↦
      ((@Finset.filter κ (fun k ↦ u k < y k ∨ y k < l k) (Classical.decPred _) s).card : ℝ) /
        (s.card : ℝ) := by rfl

@[simp, grind =] lemma strictOutOfBandRate_apply (s : Finset κ) (y u l : κ → ℝ) :
    strictOutOfBandRate s y u l =
      ((@Finset.filter κ (fun k ↦ u k < y k ∨ y k < l k) (Classical.decPred _) s).card : ℝ) /
        (s.card : ℝ) := by rfl

lemma strictOutOfBandRate_eq_card_filter (s : Finset κ) (y u l : κ → ℝ)
    [DecidablePred fun k ↦ u k < y k ∨ y k < l k] :
    strictOutOfBandRate s y u l =
      ((s.filter fun k ↦ u k < y k ∨ y k < l k).card : ℝ) / (s.card : ℝ) := by
  rw [strictOutOfBandRate_apply, Finset.filter_congr_decidable s _ (Classical.decPred _)]

/-- Empirical weak out-of-band rate on a finite index set `s`, equal to the fraction of indices
`k ∈ s` satisfying `u k ≤ y k ∨ y k ≤ l k` (totalized to `0` when `s = ∅`). -/
noncomputable def weakOutOfBandRate (s : Finset κ) (y u l : κ → ℝ) : ℝ :=
  ((@Finset.filter κ (fun k ↦ u k ≤ y k ∨ y k ≤ l k) (Classical.decPred _) s).card : ℝ) /
    (s.card : ℝ)

lemma weakOutOfBandRate_def (s : Finset κ) (y u : κ → ℝ) :
    weakOutOfBandRate s y u = fun l ↦
      ((@Finset.filter κ (fun k ↦ u k ≤ y k ∨ y k ≤ l k) (Classical.decPred _) s).card : ℝ) /
        (s.card : ℝ) := by rfl

@[simp, grind =] lemma weakOutOfBandRate_apply (s : Finset κ) (y u l : κ → ℝ) :
    weakOutOfBandRate s y u l =
      ((@Finset.filter κ (fun k ↦ u k ≤ y k ∨ y k ≤ l k) (Classical.decPred _) s).card : ℝ) /
        (s.card : ℝ) := by rfl

lemma weakOutOfBandRate_eq_card_filter (s : Finset κ) (y u l : κ → ℝ)
    [DecidablePred fun k ↦ u k ≤ y k ∨ y k ≤ l k] :
    weakOutOfBandRate s y u l =
      ((s.filter fun k ↦ u k ≤ y k ∨ y k ≤ l k).card : ℝ) / (s.card : ℝ) := by
  rw [weakOutOfBandRate_apply, Finset.filter_congr_decidable s _ (Classical.decPred _)]

lemma strictOutOfBandRate_empty (y u l : κ → ℝ) : strictOutOfBandRate ∅ y u l = 0 := by simp

lemma weakOutOfBandRate_empty (y u l : κ → ℝ) : weakOutOfBandRate ∅ y u l = 0 := by simp

lemma strictOutOfBandRate_nonneg (s : Finset κ) (y u l : κ → ℝ) :
    0 ≤ strictOutOfBandRate s y u l := by
  rw [strictOutOfBandRate_apply]
  positivity

lemma strictOutOfBandRate_le_one (s : Finset κ) (y u l : κ → ℝ) :
    strictOutOfBandRate s y u l ≤ 1 := by
  classical
  rw [strictOutOfBandRate_eq_card_filter]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hs.card_pos)]
    exact_mod_cast Finset.card_filter_le s _

lemma weakOutOfBandRate_nonneg (s : Finset κ) (y u l : κ → ℝ) :
    0 ≤ weakOutOfBandRate s y u l := by
  rw [weakOutOfBandRate_apply]
  positivity

lemma weakOutOfBandRate_le_one (s : Finset κ) (y u l : κ → ℝ) :
    weakOutOfBandRate s y u l ≤ 1 := by
  classical
  rw [weakOutOfBandRate_eq_card_filter]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hs.card_pos)]
    exact_mod_cast Finset.card_filter_le s _

/-- Strict out-of-band rate never exceeds weak out-of-band rate. -/
theorem strictOutOfBandRate_le_weakOutOfBandRate (s : Finset κ) (y u l : κ → ℝ) :
    strictOutOfBandRate s y u l ≤ weakOutOfBandRate s y u l := by
  classical
  rw [strictOutOfBandRate_eq_card_filter, weakOutOfBandRate_eq_card_filter]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.imp le_of_lt le_of_lt⟩

/-- Strict out-of-band rate is monotone nonincreasing under band widening ($u \le u'$, $l' \le l$
on $s$). -/
theorem strictOutOfBandRate_le_of_le {s : Finset κ} {y u u' l l' : κ → ℝ}
    (hu : ∀ k ∈ s, u k ≤ u' k) (hl : ∀ k ∈ s, l' k ≤ l k) :
    strictOutOfBandRate s y u' l' ≤ strictOutOfBandRate s y u l := by
  classical
  rw [strictOutOfBandRate_eq_card_filter, strictOutOfBandRate_eq_card_filter]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.imp (fun h ↦ (hu k hk.1).trans_lt h) (fun h ↦ h.trans_le (hl k hk.1))⟩

/-- Weak out-of-band rate is monotone nonincreasing under band widening ($u \le u'$, $l' \le l$
on $s$). -/
theorem weakOutOfBandRate_le_of_le {s : Finset κ} {y u u' l l' : κ → ℝ}
    (hu : ∀ k ∈ s, u k ≤ u' k) (hl : ∀ k ∈ s, l' k ≤ l k) :
    weakOutOfBandRate s y u' l' ≤ weakOutOfBandRate s y u l := by
  classical
  rw [weakOutOfBandRate_eq_card_filter, weakOutOfBandRate_eq_card_filter]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.imp (fun h ↦ (hu k hk.1).trans h) (fun h ↦ h.trans (hl k hk.1))⟩

/-- If every sample point $k \in s$ lies in $[l_k, u_k]$, the strict out-of-band rate is $0$. -/
theorem strictOutOfBandRate_eq_zero_of_le {s : Finset κ} {y u l : κ → ℝ}
    (h : ∀ k ∈ s, l k ≤ y k ∧ y k ≤ u k) : strictOutOfBandRate s y u l = 0 := by
  classical
  rw [strictOutOfBandRate_eq_card_filter]
  have hempty : (s.filter fun k ↦ u k < y k ∨ y k < l k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk
    rcases h k hk with ⟨hlk, huk⟩
    exact fun hc ↦ hc.elim (not_lt_of_ge huk) (not_lt_of_ge hlk)
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- On a nonempty sample, `strictOutOfBandRate` vanishes if and only if $l_k \le y_k \le u_k$ for
all $k \in s$. -/
theorem strictOutOfBandRate_eq_zero_iff {s : Finset κ} (hs : s.Nonempty) (y u l : κ → ℝ) :
    strictOutOfBandRate s y u l = 0 ↔ ∀ k ∈ s, l k ≤ y k ∧ y k ≤ u k := by
  classical
  refine ⟨fun hz k hk ↦ ?_, strictOutOfBandRate_eq_zero_of_le⟩
  rw [strictOutOfBandRate_eq_card_filter, div_eq_zero_iff] at hz
  rcases hz with hcard | h0
  · have hflt : (s.filter fun j ↦ u j < y j ∨ y j < l j) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact_mod_cast hcard
    have hk_not : ¬ (u k < y k ∨ y k < l k) := by
      intro hc
      have hmem : k ∈ s.filter fun j ↦ u j < y j ∨ y j < l j :=
        Finset.mem_filter.mpr ⟨hk, hc⟩
      rw [hflt] at hmem
      exact Finset.notMem_empty k hmem
    push Not at hk_not
    exact ⟨hk_not.2, hk_not.1⟩
  · exact absurd h0 (Nat.cast_ne_zero.mpr hs.card_ne_zero)

/-- Strict-vs-weak out-of-band separation: on any nonempty finite sample $s$, a collapsed
zero-error band $u = l = y$ achieves `strictOutOfBandRate s y y y = 0` while
`weakOutOfBandRate s y y y = 1`. -/
theorem strictOutOfBandRate_eq_zero_and_weakOutOfBandRate_eq_one_self {s : Finset κ}
    (hs : s.Nonempty) (y : κ → ℝ) :
    strictOutOfBandRate s y y y = 0 ∧ weakOutOfBandRate s y y y = 1 := by
  classical
  refine ⟨strictOutOfBandRate_eq_zero_of_le fun k _ ↦ ⟨le_rfl, le_rfl⟩, ?_⟩
  rw [weakOutOfBandRate_eq_card_filter]
  have hfull : (s.filter fun k ↦ y k ≤ y k ∨ y k ≤ y k) = s := by
    rw [Finset.filter_eq_self]
    exact fun _ _ ↦ Or.inl le_rfl
  rw [hfull, div_self (Nat.cast_ne_zero.mpr hs.card_ne_zero)]

/-- Concrete separation witness on the nontrivial domain `Fin 2`: setting $u = l = y$ yields strict
out-of-band rate $0$ and weak out-of-band rate $1$. -/
theorem exists_finTwo_strict_weak_rate_separation :
    ∃ (s : Finset (Fin 2)) (y u l : Fin 2 → ℝ),
      s.Nonempty ∧ strictOutOfBandRate s y u l = 0 ∧ weakOutOfBandRate s y u l = 1 :=
  ⟨Finset.univ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, Finset.univ_nonempty,
    strictOutOfBandRate_eq_zero_and_weakOutOfBandRate_eq_one_self Finset.univ_nonempty _⟩

end OutOfBandDefs

section SampleRMSEDefs

variable {κ : Type*}

/-- Finite-sample root mean squared error $\sqrt{\frac{1}{|s|} \sum_{k \in s} e_k^2}$
(totalized to $0$ when $s = \emptyset$). -/
noncomputable def sampleRMSE (s : Finset κ) (e : κ → ℝ) : ℝ :=
  √((∑ k ∈ s, (e k) ^ 2) / (s.card : ℝ))

lemma sampleRMSE_def (s : Finset κ) :
    sampleRMSE s = fun e ↦ √((∑ k ∈ s, (e k) ^ 2) / (s.card : ℝ)) := by rfl

@[simp, grind =] lemma sampleRMSE_apply (s : Finset κ) (e : κ → ℝ) :
    sampleRMSE s e = √((∑ k ∈ s, (e k) ^ 2) / (s.card : ℝ)) := by rfl

lemma sampleRMSE_empty (e : κ → ℝ) : sampleRMSE (∅ : Finset κ) e = 0 := by simp

lemma sampleRMSE_nonneg (s : Finset κ) (e : κ → ℝ) : 0 ≤ sampleRMSE s e := Real.sqrt_nonneg _

/-- Squared sample RMSE equals the mean squared error $\frac{1}{|s|} \sum_{k \in s} e_k^2$. -/
theorem sampleRMSE_sq (s : Finset κ) (e : κ → ℝ) :
    (sampleRMSE s e) ^ 2 = (∑ k ∈ s, (e k) ^ 2) / (s.card : ℝ) := by
  rw [sampleRMSE_apply]
  exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))

/-- On a nonempty finite sample, `sampleRMSE s e = 0` if and only if $e_k = 0$ for every
$k \in s$. -/
theorem sampleRMSE_zero_iff {s : Finset κ} (hs : s.Nonempty) (e : κ → ℝ) :
    sampleRMSE s e = 0 ↔ ∀ k ∈ s, e k = 0 := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hnn : 0 ≤ (∑ k ∈ s, (e k) ^ 2) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpos.le
  rw [sampleRMSE_apply, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff]

/-- If some $k \in s$ has nonzero residual $e_k \ne 0$, then `0 < sampleRMSE s e`. -/
theorem sampleRMSE_pos_of_ne_zero {s : Finset κ} {e : κ → ℝ} {k : κ} (hk : k ∈ s)
    (he : e k ≠ 0) : 0 < sampleRMSE s e := by
  have hne : sampleRMSE s e ≠ 0 := fun h0 ↦ he ((sampleRMSE_zero_iff ⟨k, hk⟩ e).mp h0 k hk)
  exact lt_of_le_of_ne (sampleRMSE_nonneg s e) hne.symm

end SampleRMSEDefs

end PaperLib.Statistics
