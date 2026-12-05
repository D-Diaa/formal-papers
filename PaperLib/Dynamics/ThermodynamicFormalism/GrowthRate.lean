module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Exponential Growth Rates, Window–Cumulative Equivalence, and Poincaré Critical Exponents

Self-contained analytic core for continuous- and discrete-time exponential growth rates in
`EReal` (via `ENNReal.log` on `ℝ≥0∞`-valued observables, extending `ExpGrowth.expGrowthSup` /
`expGrowthInf`), window/shell vs. cumulative equivalences (Pollicott's lemma), ratio decay under
rate gaps, and weighted Poincaré series critical exponents with Cauchy–Hadamard identification.

## Main declarations

- Continuous & discrete rates: `upperExpRate`, `lowerExpRate`, `upperExpRate_inv`,
  `lowerExpRate_inv`, `upperExpRate_le_iff`, `le_upperExpRate_iff`, `le_lowerExpRate_iff`,
  `upperExpRate_ofReal_eq_limsup_log_div`, `lowerExpRate_ofReal_eq_liminf_log_div`,
  `tendsto_real_log_div_of_lowerExpRate_eq_upperExpRate`, `upperExpRate_mul_of_tendsto_zero`,
  `upperExpRate_const_mul`, `upperExpRate_rpow_mul`, `upperExpRate_pow_mul`,
  `upperExpRate_exp_mul`, `upperExpRate_sup`, `upperExpRate_add`, `upperExpRate_sum`,
  `upperExpRate_shift`, `expGrowthSup_le_upperExpRate`, `upperExpRate_comp_floor`,
  `upperExpRate_eq_expGrowthSup_of_monotone`, `Dynamics.expGrowthSup_shift`.
- Sums & exponential gaps: `cumulativeSum`, `discreteWindowSum`, `expGrowthSup_cumulativeSum_le`,
  `expGrowthSup_cumulativeSum_of_ne_zero`, `expGrowthSup_cumulativeSum_eq_of_pos`,
  `expGrowthSup_discreteWindowSum`, `upperExpRate_add_of_lt`,
  `frequently_div_le_exp_of_upperExpRate_lt`, `exists_seq_div_tendsto_zero_of_upperExpRate_lt`,
  `eventually_div_le_exp_of_upperExpRate_lt_lowerExpRate`,
  `tendsto_div_zero_of_upperExpRate_lt_lowerExpRate`,
  `tendsto_div_zero_of_expGrowthSup_lt_expGrowthInf`.
- Weighted families & Poincaré series: `shellSum`, `cumulativeWeight`, `windowWeight`,
  `upperExpRate_windowWeight_eq_of_pos`, `upperExpRate_windowWeight_eq_expGrowthSup_shellSum`,
  `upperExpRate_cumulativeWeight_eq_max_zero_shellSum`,
  `upperExpRate_cumulativeWeight_eq_windowWeight_of_pos`, `poincareSeries`, `criticalExponent`,
  `criticalExponent_add_mul`, `criticalExponent_congr_weight_bounded`,
  `criticalExponent_congr_length_bounded`, `criticalExponent_eq_expGrowthSup_shellSum`,
  `criticalExponent_eq_upperExpRate_windowWeight`,
  `criticalExponent_eq_upperExpRate_cumulativeWeight`, `poincareSeriesOn`, `criticalExponentOn`,
  `criticalExponentOn_union`, `criticalExponentOn_biUnion`.
- Witnesses: `poincareSeries_nat_linear_lt_top_iff`, `criticalExponent_nat_linear`,
  `expGrowthSup_neg_exp_lt_cumulativeSum`, `exp_gap_witness`,
  `criticalExponent_ne_expGrowthSup_shellSum_of_infinite_shell`.
-/

@[expose] public section

open ExpGrowth Filter Function Set
open scoped ENNReal Topology NNReal

namespace Dynamics

section Helpers

private lemma tendsto_coe_ereal {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ (f x : EReal)) l (𝓝 (a : EReal)) :=
  (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hf

private lemma tendsto_log_const_div_atTop {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcT : c ≠ ∞) :
    Tendsto (fun T : ℝ ↦ ENNReal.log c / (T : EReal)) atTop (𝓝 0) := by
  have hlog : ENNReal.log c = ((ENNReal.log c).toReal : EReal) :=
    (EReal.coe_toReal (by simp [hcT]) (by simp [hc0])).symm
  rw [hlog]
  exact (tendsto_coe_ereal (tendsto_const_nhds.div_atTop tendsto_id)).congr
    fun _ ↦ EReal.coe_div _ _

private lemma limsup_add_tendsto_coe {α : Type*} {l : Filter α} [NeBot l]
    {u v : α → EReal} {c : ℝ} (hv : Tendsto v l (𝓝 (c : EReal))) :
    limsup (fun x ↦ u x + v x) l = limsup u l + (c : EReal) := by
  change limsup (u + v) l = limsup u l + (c : EReal)
  refine le_antisymm ?_ ?_
  · simpa [hv.limsup_eq] using EReal.limsup_add_le (u := u) (v := v) (f := l)
      (Or.inr (hv.limsup_eq ▸ EReal.coe_ne_top c)) (Or.inr (hv.limsup_eq ▸ EReal.coe_ne_bot c))
  · have h := EReal.le_limsup_add (u := u) (v := v) (f := l); rwa [hv.liminf_eq] at h

private lemma exp_coe_real (r T : ℝ) :
    EReal.exp ((r : EReal) * (T : EReal)) = ENNReal.ofReal (Real.exp (r * T)) := by
  rw [← EReal.coe_mul, EReal.exp_coe]

private lemma exp_coe_nat (r : ℝ) (n : ℕ) :
    EReal.exp ((r : EReal) * (n : EReal)) = ENNReal.ofReal (Real.exp (r * n)) := by
  rw [← EReal.coe_natCast, exp_coe_real]

private lemma expGrowthSup_ofReal_exp (r : ℝ) :
    expGrowthSup (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (r * (n : ℝ)))) = (r : EReal) := by
  simp_rw [← exp_coe_nat]; exact expGrowthSup_exp

private lemma tsum_finset_sum_ennreal {ι α : Type*} (s : Finset α) (F : α → ι → ℝ≥0∞) :
    (∑' i : ι, ∑ a ∈ s, F a i) = ∑ a ∈ s, ∑' i : ι, F a i := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]

private lemma tsum_expWeight_eq {ι : Type*} (w : ι → ℝ) (S : Set ι) :
    (∑' i : S, ENNReal.ofReal (Real.exp (w i))) =
      ∑' i : ι, S.indicator (fun j ↦ ENNReal.ofReal (Real.exp (w j))) i := by
  classical exact _root_.tsum_subtype S (fun j ↦ ENNReal.ofReal (Real.exp (w j)))

private lemma tsum_subtype_le_of_subset {ι : Type*} {s t : Set ι} (hst : s ⊆ t) (f : ι → ℝ≥0∞) :
    (∑' i : s, f i) ≤ ∑' i : t, f i := by
  classical rw [_root_.tsum_subtype, _root_.tsum_subtype]
  exact tsum_le_tsum fun i ↦ Set.indicator_le_indicator_of_subset hst (fun _ ↦ bot_le) i

private lemma tsum_expWeight_mono {ι : Type*} (w : ι → ℝ) {s t : Set ι} (hst : s ⊆ t) :
    (∑' i : s, ENNReal.ofReal (Real.exp (w i))) ≤ ∑' i : t, ENNReal.ofReal (Real.exp (w i)) :=
  tsum_subtype_le_of_subset hst (fun i ↦ ENNReal.ofReal (Real.exp (w i)))

private lemma div_le_exp_sub {x y : ℝ≥0∞} {α β T : ℝ}
    (hx : x ≤ ENNReal.ofReal (Real.exp (α * T))) (hy : ENNReal.ofReal (Real.exp (β * T)) ≤ y) :
    x / y ≤ ENNReal.ofReal (Real.exp ((α - β) * T)) := by
  refine (ENNReal.div_le_div hx hy).trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg, ← Real.exp_add]
  congr 2; ring

private lemma tendsto_zero_of_le_exp_sub {α : Type*} {l : Filter α} {f : α → ℝ≥0∞} {u : α → ℝ}
    {a b : ℝ} (hab : a < b) (hu : Tendsto u l atTop)
    (hle : ∀ᶠ x in l, f x ≤ ENNReal.ofReal (Real.exp ((a - b) * u x))) :
    Tendsto f l (𝓝 0) := by
  have hexp : Tendsto (fun T : ℝ ↦ ENNReal.ofReal (Real.exp ((a - b) * T))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hab)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp.comp hu)
    (Eventually.of_forall fun _ ↦ bot_le) hle

private lemma le_log_div_iff {x : ℝ≥0∞} {b : EReal} {T : ℝ} (hT : 0 < T) :
    b ≤ ENNReal.log x / (T : EReal) ↔ EReal.exp (b * (T : EReal)) ≤ x := by
  nth_rw 1 [EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hT) (EReal.coe_ne_top T),
    ← EReal.log_exp (b * (T : EReal))]
  exact ENNReal.log_le_log_iff

end Helpers

/-! ### Continuous-time exponential growth rates -/
section ContinuousRates

/-- Upper exponential growth rate of `f : ℝ → ℝ≥0∞` as `T → ∞`, in `EReal` via `ENNReal.log`. -/
noncomputable def upperExpRate (f : ℝ → ℝ≥0∞) : EReal :=
  limsup (fun T : ℝ ↦ ENNReal.log (f T) / (T : EReal)) atTop

/-- Lower exponential growth rate of `f : ℝ → ℝ≥0∞` as `T → ∞`, in `EReal` via `ENNReal.log`. -/
noncomputable def lowerExpRate (f : ℝ → ℝ≥0∞) : EReal :=
  liminf (fun T : ℝ ↦ ENNReal.log (f T) / (T : EReal)) atTop

lemma upperExpRate_def (f : ℝ → ℝ≥0∞) :
    upperExpRate f = limsup (fun T : ℝ ↦ ENNReal.log (f T) / (T : EReal)) atTop := rfl

lemma lowerExpRate_def (f : ℝ → ℝ≥0∞) :
    lowerExpRate f = liminf (fun T : ℝ ↦ ENNReal.log (f T) / (T : EReal)) atTop := rfl

variable {f g : ℝ → ℝ≥0∞} {a : EReal} {c : ℝ≥0∞}

/-- Inversion duality: `upperExpRate f⁻¹ = -lowerExpRate f`. -/
theorem upperExpRate_inv (f : ℝ → ℝ≥0∞) : upperExpRate f⁻¹ = -lowerExpRate f := by
  rw [lowerExpRate, ← EReal.limsup_neg]
  exact limsup_congr (Eventually.of_forall fun _ ↦ by
    rw [Pi.neg_apply, Pi.inv_apply, ENNReal.log_inv, div_eq_mul_inv, div_eq_mul_inv, EReal.neg_mul])

/-- Inversion duality: `lowerExpRate f⁻¹ = -upperExpRate f`. -/
theorem lowerExpRate_inv (f : ℝ → ℝ≥0∞) : lowerExpRate f⁻¹ = -upperExpRate f := by
  rw [← inv_inv f, upperExpRate_inv, inv_inv, neg_neg]

theorem upperExpRate_congr (h : f =ᶠ[atTop] g) : upperExpRate f = upperExpRate g :=
  limsup_congr (h.mono fun _ hf ↦ hf ▸ rfl)

theorem upperExpRate_mono_eventually (h : f ≤ᶠ[atTop] g) : upperExpRate f ≤ upperExpRate g :=
  limsup_le_limsup <| h.and (eventually_ge_atTop (0 : ℝ)) |>.mono fun _ ⟨hfg, hT⟩ ↦
    EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr hT) (ENNReal.log_monotone hfg)

theorem upperExpRate_mono : Monotone upperExpRate :=
  fun _ _ h ↦ upperExpRate_mono_eventually (Eventually.of_forall h)

theorem lowerExpRate_le_upperExpRate (f : ℝ → ℝ≥0∞) : lowerExpRate f ≤ upperExpRate f :=
  liminf_le_limsup

/-- Exponential upper-bound characterization of `upperExpRate`. -/
theorem upperExpRate_le_iff :
    upperExpRate f ≤ a ↔ ∀ b > a, ∀ᶠ T : ℝ in atTop, f T ≤ EReal.exp (b * (T : EReal)) := by
  rw [upperExpRate, limsup_le_iff']
  refine forall₂_congr fun b _ ↦ eventually_congr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hT) (EReal.coe_ne_top T), mul_comm (T : EReal) b]
  nth_rw 1 [← EReal.log_exp (b * (T : EReal))]; exact ENNReal.log_le_log_iff

private lemma upperExpRate_le_of_forall_coe
    (h : ∀ β : ℝ, a < (β : EReal) → ∀ᶠ T : ℝ in atTop, f T ≤ ENNReal.ofReal (Real.exp (β * T))) :
    upperExpRate f ≤ a := by
  refine upperExpRate_le_iff.mpr fun b hb ↦ ?_
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top =>
    exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ by
      rw [EReal.top_mul_of_pos (EReal.coe_pos.mpr hT), EReal.exp_top]; exact le_top
  | coe β => simpa [exp_coe_real] using h β hb

/-- Exponential lower-bound characterization of `upperExpRate`. -/
theorem le_upperExpRate_iff :
    a ≤ upperExpRate f ↔ ∀ b < a, ∃ᶠ T : ℝ in atTop, EReal.exp (b * (T : EReal)) ≤ f T := by
  rw [upperExpRate, le_limsup_iff']
  exact forall₂_congr fun _ _ ↦
    frequently_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ le_log_div_iff hT)

/-- Exponential lower-bound characterization of `lowerExpRate`. -/
theorem le_lowerExpRate_iff :
    a ≤ lowerExpRate f ↔ ∀ b < a, ∀ᶠ T : ℝ in atTop, EReal.exp (b * (T : EReal)) ≤ f T := by
  rw [lowerExpRate, le_liminf_iff']
  exact forall₂_congr fun _ _ ↦
    eventually_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ le_log_div_iff hT)

@[simp, grind =] theorem upperExpRate_zero : upperExpRate 0 = ⊥ := by
  rw [upperExpRate, ← limsup_const (f := atTop (α := ℝ)) (⊥ : EReal)]
  exact limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
    rw [Pi.zero_apply, ENNReal.log_zero,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hT) (EReal.coe_ne_top T)])

@[simp, grind =] theorem upperExpRate_top : upperExpRate ⊤ = ⊤ :=
  top_le_iff.mp ((by
    rw [show (⊤ : ℝ → ℝ≥0∞) = (0 : ℝ → ℝ≥0∞)⁻¹ from funext fun _ ↦ by simp,
      lowerExpRate_inv, upperExpRate_zero]; rfl :
    ⊤ = lowerExpRate ⊤).trans_le (lowerExpRate_le_upperExpRate ⊤))

theorem upperExpRate_const (hc0 : c ≠ 0) (hcT : c ≠ ∞) : upperExpRate (fun _ ↦ c) = 0 :=
  (tendsto_log_const_div_atTop hc0 hcT).limsup_eq

@[simp] theorem upperExpRate_exp (a : EReal) :
    upperExpRate (fun T : ℝ ↦ EReal.exp (a * (T : EReal))) = a :=
  le_antisymm
    (upperExpRate_le_iff.mpr fun _ hb ↦ (eventually_ge_atTop (0 : ℝ)).mono fun _ hT ↦
      EReal.exp_monotone (mul_le_mul_of_nonneg_right hb.le (EReal.coe_nonneg.mpr hT)))
    (le_upperExpRate_iff.mpr fun _ hb ↦ ((eventually_ge_atTop (0 : ℝ)).mono fun _ hT ↦
      EReal.exp_monotone (mul_le_mul_of_nonneg_right hb.le (EReal.coe_nonneg.mpr hT))).frequently)

@[simp] theorem upperExpRate_ofReal_exp (r : ℝ) :
    upperExpRate (fun T : ℝ ↦ ENNReal.ofReal (Real.exp (r * T))) = (r : EReal) := by
  simpa [exp_coe_real] using upperExpRate_exp (r : EReal)

@[simp] theorem lowerExpRate_ofReal_exp (r : ℝ) :
    lowerExpRate (fun T : ℝ ↦ ENNReal.ofReal (Real.exp (r * T))) = (r : EReal) := by
  have h : (fun T : ℝ ↦ ENNReal.ofReal (Real.exp (r * T))) =
      (fun T : ℝ ↦ ENNReal.ofReal (Real.exp ((-r) * T)))⁻¹ := funext fun T ↦ by
    rw [Pi.inv_apply, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]; congr 2; ring
  rw [h, lowerExpRate_inv, upperExpRate_ofReal_exp, ← EReal.coe_neg, neg_neg]

/-- Bridge between `upperExpRate` and `limsup` of `Real.log (f T) / T` for positive `f : ℝ → ℝ`. -/
theorem upperExpRate_ofReal_eq_limsup_log_div {f : ℝ → ℝ} (hf : ∀ᶠ T : ℝ in atTop, 0 < f T) :
    upperExpRate (fun T ↦ ENNReal.ofReal (f T)) =
      limsup (fun T : ℝ ↦ ((Real.log (f T) / T : ℝ) : EReal)) atTop :=
  limsup_congr (hf.mono fun _ hT ↦ by rw [ENNReal.log_ofReal_of_pos hT, EReal.coe_div])

/-- Bridge between `lowerExpRate` and `liminf` of `Real.log (f T) / T` for positive `f : ℝ → ℝ`. -/
theorem lowerExpRate_ofReal_eq_liminf_log_div {f : ℝ → ℝ} (hf : ∀ᶠ T : ℝ in atTop, 0 < f T) :
    lowerExpRate (fun T ↦ ENNReal.ofReal (f T)) =
      liminf (fun T : ℝ ↦ ((Real.log (f T) / T : ℝ) : EReal)) atTop :=
  liminf_congr (hf.mono fun _ hT ↦ by rw [ENNReal.log_ofReal_of_pos hT, EReal.coe_div])

/-- If lower and upper rates of eventually positive `f` equal `r : ℝ`, `Real.log (f T) / T → r`. -/
theorem tendsto_real_log_div_of_lowerExpRate_eq_upperExpRate {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ᶠ T : ℝ in atTop, 0 < f T)
    (hlo : lowerExpRate (fun T ↦ ENNReal.ofReal (f T)) = (r : EReal))
    (hhi : upperExpRate (fun T ↦ ENNReal.ofReal (f T)) = (r : EReal)) :
    Tendsto (fun T : ℝ ↦ Real.log (f T) / T) atTop (𝓝 r) := by
  rw [lowerExpRate_ofReal_eq_liminf_log_div hf] at hlo
  rw [upperExpRate_ofReal_eq_limsup_log_div hf] at hhi
  exact EReal.tendsto_coe.mp (tendsto_of_liminf_eq_limsup hlo hhi)

/-- Subexponential multiplicative factor invariance of `upperExpRate`. -/
theorem upperExpRate_mul_of_tendsto_zero {p : ℝ → ℝ≥0∞}
    (hp : Tendsto (fun T : ℝ ↦ ENNReal.log (p T) / (T : EReal)) atTop (𝓝 0)) :
    upperExpRate (fun T ↦ p T * f T) = upperExpRate f := by
  rw [upperExpRate, upperExpRate]
  refine (limsup_congr ((eventually_ge_atTop (0 : ℝ)).mono fun _ hT ↦ ?_)).trans
    (by simpa using limsup_add_tendsto_coe (c := 0) hp)
  rw [ENNReal.log_mul_add, add_comm, EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hT)]

/-- Constant positive finite factor invariance of `upperExpRate`. -/
theorem upperExpRate_const_mul (hc0 : c ≠ 0) (hcT : c ≠ ∞) :
    upperExpRate (fun T ↦ c * f T) = upperExpRate f :=
  upperExpRate_mul_of_tendsto_zero (tendsto_log_const_div_atTop hc0 hcT)

/-- Real-power factor invariance of `upperExpRate`. -/
theorem upperExpRate_rpow_mul (k : ℝ) :
    upperExpRate (fun T ↦ ENNReal.ofReal (T ^ k) * f T) = upperExpRate f := by
  apply upperExpRate_mul_of_tendsto_zero
  have hlog : Tendsto (fun T : ℝ ↦ Real.log T / T) atTop (𝓝 0) :=
    (_root_.isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by simp [Real.rpow_one])
  refine (tendsto_coe_ereal (by simpa using tendsto_const_nhds.mul hlog :
    Tendsto (fun T : ℝ ↦ k * (Real.log T / T)) atTop (𝓝 0))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
        dsimp only; rw [ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hT k), Real.log_rpow hT,
          ← EReal.coe_div]; congr 1; ring)

/-- Natural-power factor invariance of `upperExpRate`. -/
theorem upperExpRate_pow_mul (k : ℕ) :
    upperExpRate (fun T ↦ ENNReal.ofReal (T ^ k) * f T) = upperExpRate f :=
  (upperExpRate_congr ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
    rw [Real.rpow_natCast])).trans (upperExpRate_rpow_mul (k : ℝ))

/-- Exponential twist formula for `upperExpRate`. -/
theorem upperExpRate_exp_mul (r : ℝ) (f : ℝ → ℝ≥0∞) :
    upperExpRate (fun T ↦ ENNReal.ofReal (Real.exp (r * T)) * f T) =
      (r : EReal) + upperExpRate f := by
  have hadd := limsup_add_tendsto_coe (u := fun T : ℝ ↦ ENNReal.log (f T) / (T : EReal))
    (tendsto_const_nhds (f := atTop (α := ℝ)) (x := (r : EReal)))
  rw [upperExpRate, upperExpRate, add_comm, ← hadd]
  refine limsup_congr ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hT.le), ← EReal.coe_div, add_comm]
  congr 2; exact mul_div_cancel_right₀ r hT.ne'

/-- `upperExpRate` preserves binary suprema. -/
theorem upperExpRate_sup (f g : ℝ → ℝ≥0∞) :
    upperExpRate (f ⊔ g) = upperExpRate f ⊔ upperExpRate g := by
  rw [upperExpRate, upperExpRate, upperExpRate, ← limsup_max]
  refine limsup_congr ((eventually_ge_atTop (0 : ℝ)).mono fun _ hT ↦ ?_)
  rw [Pi.sup_apply, ENNReal.log_monotone.map_max]
  exact (EReal.monotone_div_right_of_nonneg (EReal.coe_nonneg.mpr hT)).map_max

/-- `upperExpRate` of a pointwise sum equals the maximum of the individual rates. -/
theorem upperExpRate_add (f g : ℝ → ℝ≥0∞) :
    upperExpRate (f + g) = upperExpRate f ⊔ upperExpRate g := by
  rw [← upperExpRate_sup]
  refine le_antisymm ((upperExpRate_mono fun T ↦ by
      rw [Pi.add_apply, Pi.sup_apply, two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
    (upperExpRate_const_mul (by norm_num) ENNReal.ofNat_ne_top))
    (upperExpRate_mono fun T ↦ sup_le (self_le_add_right _ _) (self_le_add_left _ _))

/-- `upperExpRate` of a finite sum equals the supremum of the summand rates. -/
theorem upperExpRate_sum {α : Type*} (F : α → ℝ → ℝ≥0∞) (s : Finset α) :
    upperExpRate (∑ x ∈ s, F x) = ⨆ x ∈ s, upperExpRate (F x) := by
  classical induction s using Finset.induction_on with
  | empty => simp [upperExpRate_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, upperExpRate_add, Finset.iSup_insert, ih]

private lemma upperExpRate_shift_le (f : ℝ → ℝ≥0∞) (a : ℝ) :
    upperExpRate (fun T ↦ f (T + a)) ≤ upperExpRate f :=
  upperExpRate_le_of_forall_coe fun β hb ↦ by
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
    obtain ⟨M, hM⟩ := eventually_atTop.mp (upperExpRate_le_iff.mp le_rfl (r : EReal) hr1)
    filter_upwards [eventually_ge_atTop (max (M - a) (r * a / (β - r)))] with T hT
    have h1 := hM (T + a) (by linarith [(le_max_left _ _).trans hT]); rw [exp_coe_real] at h1
    have h2 := (div_le_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr2))).mp
      ((le_max_right _ _).trans hT)
    exact h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))

/-- Time-shift invariance of `upperExpRate`. -/
theorem upperExpRate_shift (f : ℝ → ℝ≥0∞) (a : ℝ) :
    upperExpRate (fun T ↦ f (T + a)) = upperExpRate f :=
  le_antisymm (upperExpRate_shift_le f a) <| by
    simpa [add_assoc] using upperExpRate_shift_le (fun T ↦ f (T + a)) (-a)

/-- Discrete upper growth rate along integer times never exceeds continuous `upperExpRate`. -/
theorem expGrowthSup_le_upperExpRate (f : ℝ → ℝ≥0∞) :
    expGrowthSup (fun n : ℕ ↦ f n) ≤ upperExpRate f :=
  expGrowthSup_le_iff.mpr fun b hb ↦ ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (upperExpRate_le_iff.mp le_rfl b hb)).mono fun _ hn ↦ by simpa [EReal.coe_natCast] using hn

/-- Floor-piecewise extension of `u : ℕ → ℝ≥0∞` preserves its upper exponential growth rate. -/
theorem upperExpRate_comp_floor (u : ℕ → ℝ≥0∞) :
    upperExpRate (fun T : ℝ ↦ u ⌊T⌋₊) = expGrowthSup u := by
  refine le_antisymm (upperExpRate_le_of_forall_coe fun β hb ↦ ?_)
    (by simpa [Nat.floor_natCast] using expGrowthSup_le_upperExpRate (fun T : ℝ ↦ u ⌊T⌋₊))
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ExpGrowth.eventually_le_exp hr1)
  filter_upwards [eventually_ge_atTop (max (N₀ : ℝ) (|r| / (β - r)))] with T hT
  have hT0 : 0 ≤ T := (Nat.cast_nonneg N₀).trans ((le_max_left _ _).trans hT)
  have hdist : r * ((⌊T⌋₊ : ℝ) - T) ≤ |r| := (le_abs_self _).trans <| by
    rw [_root_.abs_mul]; exact (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one T], by linarith [Nat.floor_le hT0]⟩)
      (abs_nonneg r)).trans_eq (mul_one _)
  have h1 := hN₀ ⌊T⌋₊ (Nat.le_floor ((le_max_left _ _).trans hT)); rw [exp_coe_nat] at h1
  have h2 := (div_le_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr2))).mp
    ((le_max_right _ _).trans hT)
  exact h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))

/-- For monotone `f : ℝ → ℝ≥0∞`, continuous and integer-sampled upper growth rates coincide. -/
theorem upperExpRate_eq_expGrowthSup_of_monotone (hf : Monotone f) :
    upperExpRate f = expGrowthSup (fun n : ℕ ↦ f n) :=
  le_antisymm ((upperExpRate_mono_eventually ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hf <| by
      rw [Nat.floor_add_one hT]; push_cast; exact (Nat.lt_floor_add_one T).le)).trans_eq <|
    (upperExpRate_shift (fun T : ℝ ↦ f (⌊T⌋₊ : ℝ)) 1).trans
      (upperExpRate_comp_floor (fun n : ℕ ↦ f n))) (expGrowthSup_le_upperExpRate f)

end ContinuousRates

/-! ### Discrete shifts, cumulative/window sums, and exponential ratio decay -/
section DiscreteAndGaps

/-- Shift invariance of `ExpGrowth.expGrowthSup`. -/
theorem expGrowthSup_shift (u : ℕ → ℝ≥0∞) (k : ℕ) :
    expGrowthSup (fun n ↦ u (n + k)) = expGrowthSup u := by
  rw [← upperExpRate_comp_floor, ← upperExpRate_comp_floor]
  refine (upperExpRate_congr ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ congrArg u <|
    ((Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith [Nat.floor_le hT],
      by push_cast; linarith [Nat.lt_floor_add_one T]⟩ : ⌊T + (k : ℝ)⌋₊ = ⌊T⌋₊ + k).symm)).trans
    (upperExpRate_shift (fun T ↦ u ⌊T⌋₊) (k : ℝ))

private lemma expGrowthSup_nat_add_one_eq_zero :
    expGrowthSup (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ≥0∞)) = 0 := by
  refine le_antisymm ?_ ((expGrowthSup_const one_ne_zero ENNReal.one_ne_top).symm.le.trans
    (expGrowthSup_monotone fun N ↦ by exact_mod_cast Nat.succ_pos N))
  rw [show (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ≥0∞)) = fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ) + 1) from
    funext fun N ↦ by rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]]
  exact (expGrowthSup_le_upperExpRate (fun T : ℝ ↦ ENNReal.ofReal (T + 1))).trans_eq <| by
    rw [upperExpRate_shift (fun T : ℝ ↦ ENNReal.ofReal T) 1]
    simpa using (upperExpRate_pow_mul (f := fun _ ↦ (1 : ℝ≥0∞)) 1).trans
      (upperExpRate_const one_ne_zero ENNReal.one_ne_top)

/-- Cumulative discrete partial sum `S(N) = ∑_{n=0}^N a n`. -/
noncomputable def cumulativeSum (a : ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ := ∑ n ∈ Finset.range (N + 1), a n

lemma cumulativeSum_def (a : ℕ → ℝ≥0∞) (N : ℕ) :
    cumulativeSum a N = ∑ n ∈ Finset.range (N + 1), a n := rfl

@[simp, grind =] lemma cumulativeSum_zero (a : ℕ → ℝ≥0∞) : cumulativeSum a 0 = a 0 := by
  simp [cumulativeSum]

@[simp, grind =] lemma cumulativeSum_succ (a : ℕ → ℝ≥0∞) (N : ℕ) :
    cumulativeSum a (N + 1) = cumulativeSum a N + a (N + 1) := by
  rw [cumulativeSum, Finset.sum_range_succ, cumulativeSum]

theorem cumulativeSum_monotone (a : ℕ → ℝ≥0∞) : Monotone (cumulativeSum a) :=
  fun _ _ hmn ↦ Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hmn))

theorem le_cumulativeSum (a : ℕ → ℝ≥0∞) (N : ℕ) : a N ≤ cumulativeSum a N :=
  Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_self N))

/-- Assuming `∀ n, a n ≠ ⊤`, `expGrowthSup (cumulativeSum a) ≤ max 0 (expGrowthSup a)`. -/
theorem expGrowthSup_cumulativeSum_le {a : ℕ → ℝ≥0∞} (hfin : ∀ n, a n ≠ ⊤) :
    expGrowthSup (cumulativeSum a) ≤ max 0 (expGrowthSup a) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe β =>
    have hβ : 0 < β := EReal.coe_pos.mp ((le_max_left 0 _).trans_lt hb)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (ExpGrowth.eventually_le_exp ((le_max_right _ _).trans_lt hb))
    let C : ℝ≥0∞ := ∑ n ∈ Finset.range N₀, a n
    let p : ℕ → ℝ≥0∞ := fun N ↦ ((N + 1 : ℕ) : ℝ≥0∞)
    let e : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (Real.exp (β * N))
    have hbound : cumulativeSum a ≤ (fun _ ↦ C) + p * e := fun N ↦ by
      by_cases hN : N + 1 ≤ N₀
      · exact (Finset.sum_le_sum_of_subset (Finset.range_mono hN)).trans le_self_add
      · rw [cumulativeSum, ← Finset.sum_range_add_sum_Ico a (by omega : N₀ ≤ N + 1)]
        refine add_le_add_right ?_ C
        have hterm := Finset.sum_le_card_nsmul (Finset.Ico N₀ (N + 1)) a (e N) fun n hn ↦ by
          have hni := Finset.mem_Ico.mp hn
          refine (hN₀ n hni.1).trans ?_; rw [exp_coe_nat]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hβ.le))
        rw [nsmul_eq_mul] at hterm
        exact hterm.trans (by dsimp only [Pi.mul_apply, p]; gcongr; simp only [Nat.card_Ico]; omega)
    refine ((expGrowthSup_monotone hbound).trans_eq expGrowthSup_add).trans (sup_le ?_ ?_)
    · rcases eq_or_ne C 0 with hC0 | hC0
      · rw [hC0]; exact expGrowthSup_zero.le.trans bot_le
      · rw [expGrowthSup_const hC0 (ENNReal.sum_lt_top.mpr fun n _ ↦ (hfin n).lt_top).ne]
        exact EReal.coe_nonneg.mpr hβ.le
    · have hp0 : expGrowthSup p = 0 := expGrowthSup_nat_add_one_eq_zero
      exact (expGrowthSup_mul_le (u := p) (v := e) (Or.inl (hp0 ▸ EReal.zero_ne_bot))
        (Or.inl (hp0 ▸ EReal.zero_ne_top))).trans_eq
        (by rw [hp0, expGrowthSup_ofReal_exp, zero_add])

/-- Pollicott's discrete identity: for `∀ n, a n ≠ ⊤` and `a ≠ 0`,
`expGrowthSup (cumulativeSum a) = max 0 (expGrowthSup a)`. -/
theorem expGrowthSup_cumulativeSum_of_ne_zero {a : ℕ → ℝ≥0∞} (hfin : ∀ n, a n ≠ ⊤) (hne : a ≠ 0) :
    expGrowthSup (cumulativeSum a) = max 0 (expGrowthSup a) :=
  le_antisymm (expGrowthSup_cumulativeSum_le hfin)
    (max_le ((cumulativeSum_monotone a).expGrowthSup_nonneg fun hS ↦ hne (funext fun n ↦
      le_antisymm ((le_cumulativeSum a n).trans_eq (congrFun hS n)) bot_le))
      (expGrowthSup_monotone (le_cumulativeSum a)))

/-- If `∀ n, a n ≠ ⊤` and `0 < expGrowthSup (cumulativeSum a)`, cumulative and shell rates agree. -/
theorem expGrowthSup_cumulativeSum_eq_of_pos {a : ℕ → ℝ≥0∞} (hfin : ∀ n, a n ≠ ⊤)
    (hpos : 0 < expGrowthSup (cumulativeSum a)) :
    expGrowthSup (cumulativeSum a) = expGrowthSup a := by
  have h0 : 0 ≤ expGrowthSup a := le_of_not_gt fun hlt ↦
    not_le_of_gt hpos ((expGrowthSup_cumulativeSum_le hfin).trans_eq (max_eq_left hlt.le))
  rw [expGrowthSup_cumulativeSum_of_ne_zero hfin
    (fun hz ↦ by rw [hz, expGrowthSup_zero] at h0; exact absurd h0 (by decide)), max_eq_right h0]

/-- Discrete backward window sum `W(N, w) = ∑_{n ∈ [N - w, N)} a n`. -/
noncomputable def discreteWindowSum (a : ℕ → ℝ≥0∞) (w N : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.Ico (N - w) N, a n

lemma discreteWindowSum_def (a : ℕ → ℝ≥0∞) (w N : ℕ) :
    discreteWindowSum a w N = ∑ n ∈ Finset.Ico (N - w) N, a n := rfl

@[simp, grind =] lemma discreteWindowSum_zero (a : ℕ → ℝ≥0∞) (N : ℕ) :
    discreteWindowSum a 0 N = 0 := by simp [discreteWindowSum]

theorem discreteWindowSum_le_cumulativeSum (a : ℕ → ℝ≥0∞) (w N : ℕ) :
    discreteWindowSum a w N ≤ cumulativeSum a N :=
  Finset.sum_le_sum_of_subset fun _ hn ↦ by
    simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega

/-- Window-width independence for discrete window sums (`w ≥ 1`). -/
theorem expGrowthSup_discreteWindowSum (a : ℕ → ℝ≥0∞) {w : ℕ} (hw : 1 ≤ w) :
    expGrowthSup (discreteWindowSum a w) = expGrowthSup a := by
  rw [← expGrowthSup_shift (discreteWindowSum a w) w,
    show (fun N : ℕ ↦ discreteWindowSum a w (N + w)) =
      ∑ j ∈ Finset.range w, (fun N : ℕ ↦ a (N + j)) from funext fun N ↦ by
        rw [discreteWindowSum, Nat.add_sub_cancel, Finset.sum_apply, Finset.sum_Ico_eq_sum_range,
          add_tsub_cancel_left], expGrowthSup_sum]
  exact le_antisymm (iSup₂_le fun j _ ↦ (expGrowthSup_shift a j).le) <|
    (expGrowthSup_shift a 0).symm.le.trans (le_iSup₂
      (f := fun j _ ↦ expGrowthSup (fun N ↦ a (N + j))) 0 (Finset.mem_range.mpr (by omega)))

/-! #### Exponential gaps and ratio decay -/

/-- If `upperExpRate a < upperExpRate b`, adding `a` does not change `upperExpRate b`. -/
theorem upperExpRate_add_of_lt {a b : ℝ → ℝ≥0∞} (h : upperExpRate a < upperExpRate b) :
    upperExpRate (a + b) = upperExpRate b := by rw [upperExpRate_add, sup_eq_right.mpr h.le]

/-- Under `upperExpRate a < α` and `β < upperExpRate b`, frequently `a T / b T ≤ exp ((α-β)*T)`. -/
theorem frequently_div_le_exp_of_upperExpRate_lt {a b : ℝ → ℝ≥0∞} {α β : ℝ}
    (ha : upperExpRate a < (α : EReal)) (hb : (β : EReal) < upperExpRate b) :
    ∃ᶠ T : ℝ in atTop, a T / b T ≤ ENNReal.ofReal (Real.exp ((α - β) * T)) :=
  ((le_upperExpRate_iff.mp le_rfl β hb).and_eventually
    (upperExpRate_le_iff.mp le_rfl α ha)).mono fun _ ⟨hbT, haT⟩ ↦
      div_le_exp_sub (by rwa [exp_coe_real] at haT) (by rwa [exp_coe_real] at hbT)

/-- If `upperExpRate a < upperExpRate b`, some `u → ∞` satisfies `a (u n) / b (u n) → 0`. -/
theorem exists_seq_div_tendsto_zero_of_upperExpRate_lt {a b : ℝ → ℝ≥0∞}
    (h : upperExpRate a < upperExpRate b) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ Tendsto (fun n ↦ a (u n) / b (u n)) atTop (𝓝 0) := by
  obtain ⟨α, hα₁, hα₂⟩ := EReal.exists_between_coe_real h
  obtain ⟨β, hβ₁, hβ₂⟩ := EReal.exists_between_coe_real hα₂
  choose u hu_ge hu_le using fun n : ℕ ↦
    frequently_atTop.mp (frequently_div_le_exp_of_upperExpRate_lt hα₁ hβ₂) (n : ℝ)
  have hu : Tendsto u atTop atTop := tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop
  exact ⟨u, hu, tendsto_zero_of_le_exp_sub (EReal.coe_lt_coe_iff.mp hβ₁) hu
    (Eventually.of_forall hu_le)⟩

/-- If `upperExpRate a < α` and `β < lowerExpRate b`, eventually `a T / b T ≤ exp ((α - β) * T)`. -/
theorem eventually_div_le_exp_of_upperExpRate_lt_lowerExpRate {a b : ℝ → ℝ≥0∞} {α β : ℝ}
    (ha : upperExpRate a < (α : EReal)) (hb : (β : EReal) < lowerExpRate b) :
    ∀ᶠ T : ℝ in atTop, a T / b T ≤ ENNReal.ofReal (Real.exp ((α - β) * T)) :=
  ((upperExpRate_le_iff.mp le_rfl α ha).and (le_lowerExpRate_iff.mp le_rfl β hb)).mono
    fun _ ⟨haT, hbT⟩ ↦ div_le_exp_sub (by rwa [exp_coe_real] at haT) (by rwa [exp_coe_real] at hbT)

/-- If `upperExpRate a < lowerExpRate b`, then `a T / b T → 0` as `T → ∞`. -/
theorem tendsto_div_zero_of_upperExpRate_lt_lowerExpRate {a b : ℝ → ℝ≥0∞}
    (h : upperExpRate a < lowerExpRate b) : Tendsto (fun T : ℝ ↦ a T / b T) atTop (𝓝 0) := by
  obtain ⟨α, hα₁, hα₂⟩ := EReal.exists_between_coe_real h
  obtain ⟨β, hβ₁, hβ₂⟩ := EReal.exists_between_coe_real hα₂
  exact tendsto_zero_of_le_exp_sub (EReal.coe_lt_coe_iff.mp hβ₁) tendsto_id
    (eventually_div_le_exp_of_upperExpRate_lt_lowerExpRate hα₁ hβ₂)

/-- Discrete ratio decay: if `expGrowthSup u < expGrowthInf v`, then `u n / v n → 0`. -/
theorem tendsto_div_zero_of_expGrowthSup_lt_expGrowthInf {u v : ℕ → ℝ≥0∞}
    (h : expGrowthSup u < expGrowthInf v) : Tendsto (fun n : ℕ ↦ u n / v n) atTop (𝓝 0) := by
  obtain ⟨α, hα₁, hα₂⟩ := EReal.exists_between_coe_real h
  obtain ⟨β, hβ₁, hβ₂⟩ := EReal.exists_between_coe_real hα₂
  refine tendsto_zero_of_le_exp_sub (EReal.coe_lt_coe_iff.mp hβ₁) tendsto_natCast_atTop_atTop ?_
  filter_upwards [ExpGrowth.eventually_le_exp hα₁, ExpGrowth.eventually_exp_le hβ₂] with n hu hv
  exact div_le_exp_sub (by rwa [exp_coe_nat] at hu) (by rwa [exp_coe_nat] at hv)

end DiscreteAndGaps

/-! ### Weighted shells, windows, cumulative sums, and Poincaré series -/
section WeightedFamilies

variable {ι : Type*}

/-- Unit length-shell weighted sum `∑_{n ≤ ℓ i < n + 1} exp (w i)` in `ℝ≥0∞`. -/
noncomputable def shellSum (ℓ w : ι → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' i : (ℓ ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1)), ENNReal.ofReal (Real.exp (w i))

/-- Cumulative weighted sum `∑_{ℓ i ≤ T} exp (w i)` in `ℝ≥0∞`. -/
noncomputable def cumulativeWeight (ℓ w : ι → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ∑' i : (ℓ ⁻¹' Set.Iic T), ENNReal.ofReal (Real.exp (w i))

/-- Windowed weighted sum `∑_{T - δ ≤ ℓ i < T} exp (w i)` in `ℝ≥0∞`. -/
noncomputable def windowWeight (ℓ w : ι → ℝ) (δ T : ℝ) : ℝ≥0∞ :=
  ∑' i : (ℓ ⁻¹' Set.Ico (T - δ) T), ENNReal.ofReal (Real.exp (w i))

lemma shellSum_def (ℓ w : ι → ℝ) (n : ℕ) : shellSum ℓ w n =
    ∑' i : (ℓ ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1)), ENNReal.ofReal (Real.exp (w i)) := rfl

lemma cumulativeWeight_def (ℓ w : ι → ℝ) (T : ℝ) : cumulativeWeight ℓ w T =
    ∑' i : (ℓ ⁻¹' Set.Iic T), ENNReal.ofReal (Real.exp (w i)) := rfl

lemma windowWeight_def (ℓ w : ι → ℝ) (δ T : ℝ) : windowWeight ℓ w δ T =
    ∑' i : (ℓ ⁻¹' Set.Ico (T - δ) T), ENNReal.ofReal (Real.exp (w i)) := rfl

@[simp, grind =] lemma shellSum_of_isEmpty [IsEmpty ι] (ℓ w : ι → ℝ) (n : ℕ) :
    shellSum ℓ w n = 0 := by simp [shellSum]

@[simp, grind =] lemma cumulativeWeight_of_isEmpty [IsEmpty ι] (ℓ w : ι → ℝ) (T : ℝ) :
    cumulativeWeight ℓ w T = 0 := by simp [cumulativeWeight]

@[simp, grind =] lemma windowWeight_of_isEmpty [IsEmpty ι] (ℓ w : ι → ℝ) (δ T : ℝ) :
    windowWeight ℓ w δ T = 0 := by simp [windowWeight]

@[simp, grind =] lemma windowWeight_one_add_one_eq_shellSum (ℓ w : ι → ℝ) (n : ℕ) :
    windowWeight ℓ w 1 ((n : ℝ) + 1) = shellSum ℓ w n := by
  rw [windowWeight, shellSum, add_sub_cancel_right]

theorem cumulativeWeight_monotone (ℓ w : ι → ℝ) : Monotone (cumulativeWeight ℓ w) :=
  fun _ _ h ↦ tsum_expWeight_mono w (Set.preimage_mono (Set.Iic_subset_Iic.mpr h))

theorem windowWeight_le_cumulativeWeight (ℓ w : ι → ℝ) (δ T : ℝ) :
    windowWeight ℓ w δ T ≤ cumulativeWeight ℓ w T :=
  tsum_expWeight_mono w (Set.preimage_mono fun _ hi ↦ (Set.mem_Ico.mp hi).2.le)

theorem upperExpRate_windowWeight_le_cumulativeWeight (ℓ w : ι → ℝ) (δ : ℝ) :
    upperExpRate (windowWeight ℓ w δ) ≤ upperExpRate (cumulativeWeight ℓ w) :=
  upperExpRate_mono (windowWeight_le_cumulativeWeight ℓ w δ)

private lemma windowWeight_le_sum_shifted (ℓ w : ι → ℝ) {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    {m : ℕ} (hm : δ₁ ≤ (m : ℝ) * δ₂) (T : ℝ) :
    windowWeight ℓ w δ₁ T ≤ ∑ k ∈ Finset.range m, windowWeight ℓ w δ₂ (T - (k : ℝ) * δ₂) := by
  classical simp only [windowWeight, tsum_expWeight_eq]; rw [← tsum_finset_sum_ennreal]
  refine tsum_le_tsum fun i ↦ ?_
  by_cases hi : i ∈ ℓ ⁻¹' Set.Ico (T - δ₁) T
  · simp only [Set.indicator_of_mem hi]; have hi' : T - δ₁ ≤ ℓ i ∧ ℓ i < T := hi
    let c : ℕ := ⌈(T - ℓ i) / δ₂⌉₊; let k : ℕ := c - 1
    have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr hi'.2) hδ₂)
    have hc_le : c ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hδ₂).mpr (by linarith))
    have hk_lt : (k : ℝ) < (T - ℓ i) / δ₂ := Nat.lt_ceil.mp (by omega)
    have hk_ge : (T - ℓ i) / δ₂ ≤ (k : ℝ) + 1 := by
      have : (k : ℝ) + 1 = (c : ℝ) := by exact_mod_cast Nat.sub_add_cancel hc_pos
      exact this ▸ Nat.le_ceil _
    have hi_k : i ∈ ℓ ⁻¹' Set.Ico (T - (k : ℝ) * δ₂ - δ₂) (T - (k : ℝ) * δ₂) :=
      ⟨by have := (div_le_iff₀ hδ₂).mp hk_ge; linarith,
       by have := (lt_div_iff₀ hδ₂).mp hk_lt; linarith⟩
    exact (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (by omega : k < m))).trans'
      (by simp [Set.indicator_of_mem hi_k])
  · simp [Set.indicator_of_notMem hi]

/-- Window-width independence: `upperExpRate (windowWeight ℓ w δ)` is independent of `δ > 0`. -/
theorem upperExpRate_windowWeight_eq_of_pos (ℓ w : ι → ℝ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    upperExpRate (windowWeight ℓ w δ₁) = upperExpRate (windowWeight ℓ w δ₂) := by
  have hle : ∀ {a b : ℝ}, 0 < b →
      upperExpRate (windowWeight ℓ w a) ≤ upperExpRate (windowWeight ℓ w b) := fun {a b} hb ↦ by
    let m : ℕ := max 1 ⌈a / b⌉₊
    have hm : a ≤ (m : ℝ) * b :=
      (div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    refine (upperExpRate_mono (b := ∑ k ∈ Finset.range m, fun T ↦
      windowWeight ℓ w b (T - (k : ℝ) * b)) fun T ↦ by
        rw [Finset.sum_apply]; exact windowWeight_le_sum_shifted ℓ w hb hm T).trans ?_
    rw [upperExpRate_sum]
    exact iSup₂_le fun k _ ↦ by simpa [sub_eq_add_neg, neg_mul] using
      (upperExpRate_shift (windowWeight ℓ w b) (-(k : ℝ) * b)).le
  exact le_antisymm (hle hδ₂) (hle hδ₁)

/-- For any `δ > 0`, `upperExpRate (windowWeight ℓ w δ) = expGrowthSup (shellSum ℓ w)`. -/
theorem upperExpRate_windowWeight_eq_expGrowthSup_shellSum (ℓ w : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    upperExpRate (windowWeight ℓ w δ) = expGrowthSup (shellSum ℓ w) := by
  rw [upperExpRate_windowWeight_eq_of_pos ℓ w hδ one_pos]
  refine le_antisymm ?_ ?_
  · have hcov : windowWeight ℓ w 1 ≤ᶠ[atTop]
        (fun T : ℝ ↦ shellSum ℓ w ⌊T + (-1)⌋₊) + (fun T : ℝ ↦ shellSum ℓ w ⌊T⌋₊) := by
      classical filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hfl : (⌊T + (-1)⌋₊ : ℝ) + 1 = (⌊T⌋₊ : ℝ) := by
        have := Nat.floor_add_one (show 0 ≤ T + (-1) by linarith)
        rw [show T + (-1) + 1 = T by ring] at this; exact_mod_cast this.symm
      simp only [Pi.add_apply, windowWeight, shellSum, tsum_expWeight_eq]; rw [← tsum_add]
      refine tsum_le_tsum fun i ↦ ?_
      by_cases hi : i ∈ ℓ ⁻¹' Set.Ico (T - 1) T
      · simp only [Set.indicator_of_mem hi]; have hi' : T - 1 ≤ ℓ i ∧ ℓ i < T := hi
        rcases lt_or_ge (ℓ i) (⌊T⌋₊ : ℝ) with hlt | hge
        · simp [Set.indicator_of_mem (show i ∈ ℓ ⁻¹' Set.Ico (⌊T + (-1)⌋₊ : ℝ)
            ((⌊T + (-1)⌋₊ : ℝ) + 1) from ⟨(Nat.floor_le (by linarith)).trans (by linarith),
              by linarith⟩)]
        · simp [Set.indicator_of_mem (show i ∈ ℓ ⁻¹' Set.Ico (⌊T⌋₊ : ℝ) ((⌊T⌋₊ : ℝ) + 1) from
            ⟨hge, hi'.2.trans (Nat.lt_floor_add_one T)⟩)]
      · simp [Set.indicator_of_notMem hi]
    exact (upperExpRate_mono_eventually hcov).trans_eq <| by
      rw [upperExpRate_add, upperExpRate_shift (fun T : ℝ ↦ shellSum ℓ w ⌊T⌋₊) (-1),
        upperExpRate_comp_floor, sup_idem]
  · rw [show shellSum ℓ w = fun n : ℕ ↦ windowWeight ℓ w 1 ((n : ℝ) + 1) from
      funext fun n ↦ (windowWeight_one_add_one_eq_shellSum ℓ w n).symm]
    exact (expGrowthSup_le_upperExpRate (fun T : ℝ ↦ windowWeight ℓ w 1 (T + 1))).trans_eq
      (upperExpRate_shift (windowWeight ℓ w 1) 1)

/-- Bridge between `cumulativeWeight` and `cumulativeSum (shellSum ℓ w)` when `ℓ ≥ 0`. -/
theorem upperExpRate_cumulativeWeight_eq_expGrowthSup_cumulativeSum
    {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    upperExpRate (cumulativeWeight ℓ w) = expGrowthSup (cumulativeSum (shellSum ℓ w)) := by
  rw [upperExpRate_eq_expGrowthSup_of_monotone (cumulativeWeight_monotone ℓ w)]
  have hsum_eq : ∀ n : ℕ, cumulativeSum (shellSum ℓ w) n =
      ∑' i : (ℓ ⁻¹' Set.Iio ((n : ℝ) + 1)), ENNReal.ofReal (Real.exp (w i)) := fun n ↦ by
    classical simp only [cumulativeSum, shellSum, tsum_expWeight_eq]; rw [← tsum_finset_sum_ennreal]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : i ∈ ℓ ⁻¹' Set.Iio ((n : ℝ) + 1)
    · simp only [Set.indicator_of_mem hi]; rw [Finset.sum_eq_single ⌊ℓ i⌋₊]
      · exact Set.indicator_of_mem (s := ℓ ⁻¹' Set.Ico _ _)
          ⟨Nat.floor_le (hℓ i), Nat.lt_floor_add_one (ℓ i)⟩ _
      · exact fun _ _ hjk ↦ Set.indicator_of_notMem
          (fun hj ↦ hjk ((Nat.floor_eq_iff (hℓ i)).mpr hj).symm) _
      · exact fun hk ↦ absurd (Finset.mem_range.mpr
          ((Nat.floor_lt (hℓ i)).mpr (by exact_mod_cast (hi : ℓ i < (n : ℝ) + 1)))) hk
    · simp only [Set.indicator_of_notMem hi]
      refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hji ↦ hi ?_) _
      have := Finset.mem_range.mp hj
      exact hji.2.trans_le (by exact_mod_cast Nat.succ_le_succ (by omega : j ≤ n))
  refine le_antisymm (expGrowthSup_monotone fun n ↦ by
      rw [hsum_eq n]
      exact tsum_expWeight_mono w (Set.preimage_mono (Set.Iic_subset_Iio.mpr (lt_add_one _))))
    ((expGrowthSup_monotone fun n ↦ by
      rw [hsum_eq n, cumulativeWeight]
      exact tsum_expWeight_mono w (Set.preimage_mono fun _ hx ↦ by
        rw [Nat.cast_add, Nat.cast_one]; exact (Set.mem_Iio.mp hx).le)).trans_eq
      (expGrowthSup_shift (fun n : ℕ ↦ cumulativeWeight ℓ w n) 1))

/-- For nonempty `ι` with `0 ≤ ℓ i` and finite shells, cumulative rate is `max 0 (shell rate)`. -/
theorem upperExpRate_cumulativeWeight_eq_max_zero_shellSum
    {ℓ w : ι → ℝ} [Nonempty ι] (hℓ : ∀ i, 0 ≤ ℓ i) (hfin : ∀ n, shellSum ℓ w n ≠ ⊤) :
    upperExpRate (cumulativeWeight ℓ w) = max 0 (expGrowthSup (shellSum ℓ w)) := by
  rw [upperExpRate_cumulativeWeight_eq_expGrowthSup_cumulativeSum hℓ]
  refine expGrowthSup_cumulativeSum_of_ne_zero hfin fun hz ↦ ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem : i₀ ∈ ℓ ⁻¹' Set.Ico (⌊ℓ i₀⌋₊ : ℝ) ((⌊ℓ i₀⌋₊ : ℝ) + 1) :=
    ⟨Nat.floor_le (hℓ i₀), Nat.lt_floor_add_one (ℓ i₀)⟩
  exact ((ENNReal.ofReal_pos.mpr (Real.exp_pos (w i₀))).trans_le (le_tsum
    (fun i : (ℓ ⁻¹' Set.Ico (⌊ℓ i₀⌋₊ : ℝ) ((⌊ℓ i₀⌋₊ : ℝ) + 1)) ↦
      ENNReal.ofReal (Real.exp (w i.1))) ⟨i₀, hmem⟩)).ne' (congrFun hz ⌊ℓ i₀⌋₊)

/-- Pollicott's equivalence: under `0 ≤ ℓ i`, finite shells, and positive cumulative rate,
cumulative and window rates coincide for all `δ > 0`. -/
theorem upperExpRate_cumulativeWeight_eq_windowWeight_of_pos
    {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (hfin : ∀ n, shellSum ℓ w n ≠ ⊤)
    (hpos : 0 < upperExpRate (cumulativeWeight ℓ w)) {δ : ℝ} (hδ : 0 < δ) :
    upperExpRate (cumulativeWeight ℓ w) = upperExpRate (windowWeight ℓ w δ) := by
  rw [upperExpRate_cumulativeWeight_eq_expGrowthSup_cumulativeSum hℓ] at hpos ⊢
  rw [upperExpRate_windowWeight_eq_expGrowthSup_shellSum ℓ w hδ]
  exact expGrowthSup_cumulativeSum_eq_of_pos hfin hpos

/-! #### Poincaré series and critical exponent -/

/-- Weighted Poincaré series `∑' i, exp (w i - s * ℓ i)` in `ℝ≥0∞`. -/
noncomputable def poincareSeries (ℓ w : ι → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑' i : ι, ENNReal.ofReal (Real.exp (w i - s * ℓ i))

/-- Critical exponent of the weighted Poincaré series in `EReal`. -/
noncomputable def criticalExponent (ℓ w : ι → ℝ) : EReal :=
  sInf {s : EReal | ∃ r : ℝ, s = (r : EReal) ∧ poincareSeries ℓ w r < ⊤}

lemma poincareSeries_def (ℓ w : ι → ℝ) (s : ℝ) :
    poincareSeries ℓ w s = ∑' i : ι, ENNReal.ofReal (Real.exp (w i - s * ℓ i)) := rfl

lemma criticalExponent_def (ℓ w : ι → ℝ) : criticalExponent ℓ w =
    sInf {s : EReal | ∃ r : ℝ, s = (r : EReal) ∧ poincareSeries ℓ w r < ⊤} := rfl

@[simp, grind =] lemma poincareSeries_of_isEmpty [IsEmpty ι] (ℓ w : ι → ℝ) (s : ℝ) :
    poincareSeries ℓ w s = 0 := by simp [poincareSeries]

private lemma criticalExponent_le_coe {ℓ w : ι → ℝ} {r : ℝ} (hr : poincareSeries ℓ w r < ⊤) :
    criticalExponent ℓ w ≤ (r : EReal) :=
  sInf_le (s := {s : EReal | ∃ r' : ℝ, s = (r' : EReal) ∧ poincareSeries ℓ w r' < ⊤}) ⟨r, rfl, hr⟩

private lemma poincareSeries_le_exp_mul {ℓ ℓ' w w' : ι → ℝ} {C s : ℝ}
    (h : ∀ i, w i - s * ℓ i ≤ C + (w' i - s * ℓ' i)) :
    poincareSeries ℓ w s ≤ ENNReal.ofReal (Real.exp C) * poincareSeries ℓ' w' s := by
  rw [poincareSeries, poincareSeries, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h i))

@[simp, grind =] lemma criticalExponent_of_isEmpty [IsEmpty ι] (ℓ w : ι → ℝ) :
    criticalExponent ℓ w = ⊥ :=
  eq_bot_iff.mpr <| le_of_forall_gt_imp_ge_of_dense fun _ hb ↦ by
    obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real hb
    exact (criticalExponent_le_coe (by simp)).trans hr.le

/-- When `0 ≤ ℓ i`, `poincareSeries ℓ w` is antitone in `s`. -/
theorem poincareSeries_antitone {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    Antitone (poincareSeries ℓ w) := fun _ _ hs ↦ tsum_le_tsum fun i ↦
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (by have := mul_le_mul_of_nonneg_right hs (hℓ i); linarith))

/-- Convergence of `poincareSeries ℓ w s` is equivalent to `Summable` in `ℝ`. -/
theorem poincareSeries_lt_top_iff_summable (ℓ w : ι → ℝ) (s : ℝ) :
    poincareSeries ℓ w s < ⊤ ↔ Summable (fun i : ι ↦ Real.exp (w i - s * ℓ i)) := by
  let g : ι → ℝ≥0 := fun i ↦ ⟨Real.exp (w i - s * ℓ i), (Real.exp_pos _).le⟩
  rw [poincareSeries, lt_top_iff_ne_top,
    show (fun i : ι ↦ ENNReal.ofReal (Real.exp (w i - s * ℓ i))) = fun i ↦ (g i : ℝ≥0∞) from
      funext fun _ ↦ ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; rfl

/-- For `s > criticalExponent ℓ w` (with `0 ≤ ℓ i`), the Poincaré series converges. -/
theorem poincareSeries_lt_top_of_gt_criticalExponent {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    {s : ℝ} (hs : criticalExponent ℓ w < (s : EReal)) : poincareSeries ℓ w s < ⊤ := by
  obtain ⟨_, ⟨r, rfl, hr⟩, hxs⟩ := sInf_lt_iff.mp hs
  exact (poincareSeries_antitone hℓ (EReal.coe_lt_coe_iff.mp hxs).le).trans_lt hr

/-- For `s < criticalExponent ℓ w`, the Poincaré series diverges. -/
theorem poincareSeries_eq_top_of_lt_criticalExponent {ℓ w : ι → ℝ}
    {s : ℝ} (hs : (s : EReal) < criticalExponent ℓ w) : poincareSeries ℓ w s = ⊤ :=
  by_contra fun h ↦ not_le_of_gt hs (criticalExponent_le_coe (lt_top_iff_ne_top.mpr h))

theorem criticalExponent_le_iff {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) {a : EReal} :
    criticalExponent ℓ w ≤ a ↔ ∀ r : ℝ, a < (r : EReal) → poincareSeries ℓ w r < ⊤ :=
  ⟨fun h _ hr ↦ poincareSeries_lt_top_of_gt_criticalExponent hℓ (h.trans_lt hr), fun h ↦
    le_of_forall_gt_imp_ge_of_dense fun _ hb ↦ by
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hb
      exact (criticalExponent_le_coe (h r hr1)).trans hr2.le⟩

theorem le_criticalExponent_iff {ℓ w : ι → ℝ} {a : EReal} :
    a ≤ criticalExponent ℓ w ↔ ∀ r : ℝ, poincareSeries ℓ w r < ⊤ → a ≤ (r : EReal) := by
  rw [criticalExponent, le_sInf_iff]
  exact ⟨fun h r hr ↦ h (r : EReal) ⟨r, rfl, hr⟩, fun h _ ⟨r, hr_eq, hr⟩ ↦ hr_eq ▸ h r hr⟩

@[simp] theorem poincareSeries_add_mul (ℓ w : ι → ℝ) (c s : ℝ) :
    poincareSeries ℓ (fun i ↦ w i + c * ℓ i) s = poincareSeries ℓ w (s - c) :=
  tsum_congr fun _ ↦ by congr 2; ring

/-- Shifting the potential by `c * ℓ` shifts `criticalExponent` by `c`. -/
theorem criticalExponent_add_mul (ℓ w : ι → ℝ) (c : ℝ) :
    criticalExponent ℓ (fun i ↦ w i + c * ℓ i) = criticalExponent ℓ w + (c : EReal) := by
  have hle : ∀ (u : ι → ℝ) (d : ℝ),
      criticalExponent ℓ u + (d : EReal) ≤ criticalExponent ℓ (fun i ↦ u i + d * ℓ i) :=
    fun u d ↦ le_criticalExponent_iff.mpr fun r hr ↦
      (add_le_add_left (criticalExponent_le_coe (poincareSeries_add_mul ℓ u d r ▸ hr))
        (d : EReal)).trans_eq (by norm_cast; ring)
  refine le_antisymm ?_ (hle w c)
  have h1 := hle (fun i ↦ w i + c * ℓ i) (-c)
  rw [show (fun i ↦ (w i + c * ℓ i) + (-c) * ℓ i) = w from funext fun _ ↦ by ring] at h1
  have h2 := add_le_add_left h1 (c : EReal)
  rwa [show ∀ x : EReal, (x + ((-c : ℝ) : EReal)) + (c : EReal) = x from fun x ↦ by
    induction x <;> [simp; (norm_cast; ring); simp]] at h2

/-- One-sided weight distortion monotonicity for `criticalExponent`. -/
theorem criticalExponent_le_of_weight_le_add {ℓ w w' : ι → ℝ} {C : ℝ}
    (h : ∀ i, w i ≤ w' i + C) : criticalExponent ℓ w ≤ criticalExponent ℓ w' :=
  sInf_le_sInf fun _ ⟨r, hr_eq, hr⟩ ↦ ⟨r, hr_eq,
    (poincareSeries_le_exp_mul (C := C) fun i ↦ by linarith [h i]).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr)⟩

/-- Uniformly bounded weight perturbation invariance of `criticalExponent`. -/
theorem criticalExponent_congr_weight_bounded {ℓ w w' : ι → ℝ} {C : ℝ}
    (h : ∀ i, |w i - w' i| ≤ C) : criticalExponent ℓ w = criticalExponent ℓ w' :=
  le_antisymm
    (criticalExponent_le_of_weight_le_add fun i ↦ by linarith [(abs_le.mp (h i)).2])
    (criticalExponent_le_of_weight_le_add fun i ↦ by linarith [(abs_le.mp (h i)).1])

/-- Uniformly bounded length perturbation invariance of `criticalExponent`. -/
theorem criticalExponent_congr_length_bounded {ℓ ℓ' w : ι → ℝ} {C : ℝ}
    (h : ∀ i, |ℓ i - ℓ' i| ≤ C) : criticalExponent ℓ w = criticalExponent ℓ' w := by
  have h1 : ∀ (a b : ι → ℝ), (∀ i, |a i - b i| ≤ C) → ∀ s : ℝ,
      poincareSeries b w s < ⊤ → poincareSeries a w s < ⊤ := fun a b hab s hs ↦
    (poincareSeries_le_exp_mul (C := |s| * C) fun i ↦ by
      have : s * (b i - a i) ≤ |s| * C := (le_abs_self _).trans <| by
        rw [_root_.abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hab i) (abs_nonneg s)
      linarith).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs)
  have hiff : ∀ s : ℝ, poincareSeries ℓ w s < ⊤ ↔ poincareSeries ℓ' w s < ⊤ := fun s ↦
    ⟨h1 ℓ' ℓ (fun i ↦ by rw [abs_sub_comm]; exact h i) s, h1 ℓ ℓ' h s⟩
  simp only [criticalExponent, hiff]

/-! #### Cauchy–Hadamard / Pollicott bridge -/

/-- Exact shell-series comparison when `0 ≤ ℓ i`. -/
theorem poincareSeries_lt_top_iff_tsum_shellSum {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (s : ℝ) :
    poincareSeries ℓ w s < ⊤ ↔
      (∑' n : ℕ, shellSum ℓ w n * ENNReal.ofReal (Real.exp (-s * (n : ℝ)))) < ⊤ := by
  classical
  let g : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Real.exp (w i - s * ℓ i))
  have hfiber : poincareSeries ℓ w s =
      ∑' n : ℕ, ∑' i : (ℓ ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1)), g i := by
    rw [poincareSeries, ← tsum_fiberwise g (fun i ↦ ⌊ℓ i⌋₊)]
    exact tsum_congr fun n ↦ by
      rw [_root_.tsum_subtype _ g, _root_.tsum_subtype _ g,
        show (fun i ↦ ⌊ℓ i⌋₊) ⁻¹' {n} = ℓ ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) from
          Set.ext fun i ↦ Nat.floor_eq_iff (hℓ i)]
  have hcmp : ∀ (n : ℕ) (i : ι), i ∈ ℓ ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) →
      g i ≤ ENNReal.ofReal (Real.exp |s|) *
          (ENNReal.ofReal (Real.exp (w i)) * ENNReal.ofReal (Real.exp (-s * (n : ℝ)))) ∧
      ENNReal.ofReal (Real.exp (w i)) * ENNReal.ofReal (Real.exp (-s * (n : ℝ))) ≤
        ENNReal.ofReal (Real.exp |s|) * g i := fun n i ⟨hi₁, hi₂⟩ ↦ by
    have ⟨hlo, hhi⟩ := abs_le.mp <| show |s * (ℓ i - (n : ℝ))| ≤ |s| by
      rw [_root_.abs_mul]; exact (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg s)).trans_eq (mul_one _)
    constructor <;> (dsimp only [g]; simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
  have hscale : ∀ {f₁ f₂ : ℕ → ℝ≥0∞}, (∀ n, f₁ n ≤ ENNReal.ofReal (Real.exp |s|) * f₂ n) →
      (∑' n, f₂ n) < ⊤ → (∑' n, f₁ n) < ⊤ := fun hle h ↦ (tsum_le_tsum hle).trans_lt
    (by rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
  rw [hfiber]; refine ⟨hscale fun n ↦ ?_, hscale fun n ↦ ?_⟩ <;>
    (dsimp only [shellSum]; rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left])
  · exact tsum_le_tsum fun ⟨i, hi⟩ ↦ (hcmp n i hi).2
  · exact tsum_le_tsum fun ⟨i, hi⟩ ↦ (hcmp n i hi).1

/-- Unconditional lower bound: for `0 ≤ ℓ i`, `expGrowthSup (shellSum ℓ w) ≤ criticalExponent`. -/
theorem expGrowthSup_shellSum_le_criticalExponent {ℓ w : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    expGrowthSup (shellSum ℓ w) ≤ criticalExponent ℓ w := by
  rw [le_criticalExponent_iff]; intro r hr
  refine (expGrowthSup_le_of_eventually_le ((poincareSeries_lt_top_iff_tsum_shellSum hℓ r).mp hr).ne
    (Eventually.of_forall fun n ↦ ?_)).trans_eq (expGrowthSup_ofReal_exp r)
  calc shellSum ℓ w n
      = (shellSum ℓ w n * ENNReal.ofReal (Real.exp (-r * n))) *
          ENNReal.ofReal (Real.exp (r * n)) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ _ * ENNReal.ofReal (Real.exp (r * n)) := by
        gcongr; exact le_tsum (fun m : ℕ ↦ shellSum ℓ w m * ENNReal.ofReal (Real.exp (-r * m))) n

/-- Upper bound: for `0 ≤ ℓ i` and finite shells, `criticalExponent ≤ expGrowthSup shellSum`. -/
theorem criticalExponent_le_expGrowthSup_shellSum {ℓ w : ι → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) (hfin : ∀ n, shellSum ℓ w n ≠ ⊤) :
    criticalExponent ℓ w ≤ expGrowthSup (shellSum ℓ w) := by
  classical
  rw [criticalExponent_le_iff hℓ]; intro s hs; rw [poincareSeries_lt_top_iff_tsum_shellSum hℓ s]
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ExpGrowth.eventually_le_exp hr1)
  let q : ℝ := Real.exp (r - s)
  let F : ℕ → ℝ≥0∞ := fun n ↦ shellSum ℓ w n * ENNReal.ofReal (Real.exp (-s * (n : ℝ)))
  have hgeom : (∑' n : ℕ, (ENNReal.ofReal q) ^ n) < ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top, tsub_pos_iff_lt, ENNReal.ofReal_lt_one,
      Real.exp_lt_one_iff, sub_lt_zero]; exact EReal.coe_lt_coe_iff.mp hr2
  have hle : ∑' n : ℕ, F n ≤
      (∑ n ∈ Finset.range N₀, F n) + ∑' n : ℕ, (ENNReal.ofReal q) ^ n := by
    have hpt : ∀ n, F n ≤ (if n < N₀ then F n else 0) + (ENNReal.ofReal q) ^ n := fun n ↦ by
      by_cases hn : n < N₀
      · simp [hn]
      · simp only [hn, ite_false, zero_add]
        have h := hN₀ n (Nat.le_of_not_lt hn); rw [exp_coe_nat] at h
        refine (mul_le_mul_left h _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring
    refine (tsum_le_tsum hpt).trans_eq ?_; rw [tsum_add]; congr 1
    rw [tsum_eq_sum (s := Finset.range N₀) (fun n hn ↦ by simp [Finset.mem_range.not.mp hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr fun n _ ↦ ENNReal.mul_lt_top (hfin n).lt_top ENNReal.ofReal_lt_top,
      hgeom⟩)

/-- Cauchy–Hadamard formula for weighted Poincaré series. -/
theorem criticalExponent_eq_expGrowthSup_shellSum {ℓ w : ι → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) (hfin : ∀ n, shellSum ℓ w n ≠ ⊤) :
    criticalExponent ℓ w = expGrowthSup (shellSum ℓ w) :=
  le_antisymm (criticalExponent_le_expGrowthSup_shellSum hℓ hfin)
    (expGrowthSup_shellSum_le_criticalExponent hℓ)

/-- Continuous-time window characterization of the Poincaré critical exponent. -/
theorem criticalExponent_eq_upperExpRate_windowWeight {ℓ w : ι → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) (hfin : ∀ n, shellSum ℓ w n ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    criticalExponent ℓ w = upperExpRate (windowWeight ℓ w δ) := by
  rw [criticalExponent_eq_expGrowthSup_shellSum hℓ hfin,
    upperExpRate_windowWeight_eq_expGrowthSup_shellSum ℓ w hδ]

/-- Cumulative-weight characterization of the Poincaré critical exponent when positive. -/
theorem criticalExponent_eq_upperExpRate_cumulativeWeight {ℓ w : ι → ℝ}
    (hℓ : ∀ i, 0 ≤ ℓ i) (hfin : ∀ n, shellSum ℓ w n ≠ ⊤)
    (hpos : 0 < upperExpRate (cumulativeWeight ℓ w)) :
    criticalExponent ℓ w = upperExpRate (cumulativeWeight ℓ w) := by
  rw [upperExpRate_cumulativeWeight_eq_windowWeight_of_pos hℓ hfin hpos one_pos,
    criticalExponent_eq_upperExpRate_windowWeight hℓ hfin one_pos]

/-! #### Subset-restricted Poincaré series and critical exponents -/

/-- Subset-restricted weighted Poincaré series `∑' i : S, exp (w i - s * ℓ i)`. -/
noncomputable def poincareSeriesOn (ℓ w : ι → ℝ) (S : Set ι) (s : ℝ) : ℝ≥0∞ :=
  poincareSeries (fun i : S ↦ ℓ i) (fun i : S ↦ w i) s

/-- Subset-restricted critical exponent. -/
noncomputable def criticalExponentOn (ℓ w : ι → ℝ) (S : Set ι) : EReal :=
  criticalExponent (fun i : S ↦ ℓ i) (fun i : S ↦ w i)

lemma poincareSeriesOn_def (ℓ w : ι → ℝ) (S : Set ι) (s : ℝ) :
    poincareSeriesOn ℓ w S s = poincareSeries (fun i : S ↦ ℓ i) (fun i : S ↦ w i) s := rfl

lemma criticalExponentOn_def (ℓ w : ι → ℝ) (S : Set ι) :
    criticalExponentOn ℓ w S = criticalExponent (fun i : S ↦ ℓ i) (fun i : S ↦ w i) := rfl

@[simp, grind =] lemma poincareSeriesOn_empty (ℓ w : ι → ℝ) (s : ℝ) :
    poincareSeriesOn ℓ w ∅ s = 0 := poincareSeries_of_isEmpty _ _ s

@[simp, grind =] lemma criticalExponentOn_empty (ℓ w : ι → ℝ) :
    criticalExponentOn ℓ w ∅ = ⊥ := criticalExponent_of_isEmpty _ _

@[simp, grind =] lemma poincareSeriesOn_univ (ℓ w : ι → ℝ) (s : ℝ) :
    poincareSeriesOn ℓ w Set.univ s = poincareSeries ℓ w s := by
  classical rw [poincareSeriesOn, poincareSeries, poincareSeries,
    _root_.tsum_subtype Set.univ (fun i ↦ ENNReal.ofReal (Real.exp (w i - s * ℓ i)))]; simp

@[simp, grind =] lemma criticalExponentOn_univ (ℓ w : ι → ℝ) :
    criticalExponentOn ℓ w Set.univ = criticalExponent ℓ w := by
  simp only [criticalExponentOn, criticalExponent]; congr 1; ext x; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun r ↦ and_congr_right fun _ ↦ (poincareSeriesOn_univ ℓ w r) ▸ Iff.rfl

theorem poincareSeriesOn_mono {ℓ w : ι → ℝ} {S₁ S₂ : Set ι} (h : S₁ ⊆ S₂) (s : ℝ) :
    poincareSeriesOn ℓ w S₁ s ≤ poincareSeriesOn ℓ w S₂ s :=
  tsum_subtype_le_of_subset h (fun i ↦ ENNReal.ofReal (Real.exp (w i - s * ℓ i)))

theorem criticalExponentOn_mono {ℓ w : ι → ℝ} {S₁ S₂ : Set ι} (h : S₁ ⊆ S₂) :
    criticalExponentOn ℓ w S₁ ≤ criticalExponentOn ℓ w S₂ :=
  sInf_le_sInf fun _ ⟨r, hr_eq, hr⟩ ↦ ⟨r, hr_eq, (poincareSeriesOn_mono h r).trans_lt hr⟩

theorem poincareSeriesOn_union_le (ℓ w : ι → ℝ) (S₁ S₂ : Set ι) (s : ℝ) :
    poincareSeriesOn ℓ w (S₁ ∪ S₂) s ≤ poincareSeriesOn ℓ w S₁ s + poincareSeriesOn ℓ w S₂ s := by
  classical
  let g : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Real.exp (w i - s * ℓ i))
  change (∑' i : ↑(S₁ ∪ S₂), g i) ≤ (∑' i : ↑S₁, g i) + (∑' i : ↑S₂, g i)
  rw [_root_.tsum_subtype _ g, _root_.tsum_subtype _ g, _root_.tsum_subtype _ g, ← tsum_add]
  exact tsum_le_tsum fun i ↦ by
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2]

/-- Binary union `max` law for `criticalExponentOn` when lengths are nonnegative on `S₁ ∪ S₂`. -/
theorem criticalExponentOn_union {ℓ w : ι → ℝ} {S₁ S₂ : Set ι} (hℓ : ∀ i ∈ S₁ ∪ S₂, 0 ≤ ℓ i) :
    criticalExponentOn ℓ w (S₁ ∪ S₂) = criticalExponentOn ℓ w S₁ ⊔ criticalExponentOn ℓ w S₂ := by
  refine le_antisymm ?_ (sup_le (criticalExponentOn_mono Set.subset_union_left)
    (criticalExponentOn_mono Set.subset_union_right))
  rw [criticalExponentOn, criticalExponent_le_iff (fun i : ↑(S₁ ∪ S₂) ↦ hℓ i.1 i.2)]
  exact fun r hr ↦ (poincareSeriesOn_union_le ℓ w S₁ S₂ r).trans_lt (ENNReal.add_lt_top.mpr
    ⟨poincareSeries_lt_top_of_gt_criticalExponent
        (fun i : S₁ ↦ hℓ i.1 (Set.mem_union_left S₂ i.2)) (le_sup_left.trans_lt hr),
      poincareSeries_lt_top_of_gt_criticalExponent
        (fun i : S₂ ↦ hℓ i.1 (Set.mem_union_right S₁ i.2)) (le_sup_right.trans_lt hr)⟩)

/-- Finite-union supremum law for `criticalExponentOn`. -/
theorem criticalExponentOn_biUnion {α : Type*} {ℓ w : ι → ℝ} (s : Finset α) (S : α → Set ι)
    (hℓ : ∀ a ∈ s, ∀ i ∈ S a, 0 ≤ ℓ i) :
    criticalExponentOn ℓ w (⋃ a ∈ s, S a) = ⨆ a ∈ s, criticalExponentOn ℓ w (S a) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (⋃ b ∈ insert a t, S b) = S a ∪ ⋃ b ∈ t, S b by ext i; simp,
      criticalExponentOn_union, Finset.iSup_insert, ih]
    · exact fun b hb i hi ↦ hℓ b (Finset.mem_insert_of_mem hb) i hi
    · rintro i (hi | hi)
      · exact hℓ a (Finset.mem_insert_self a t) i hi
      · simp only [Set.mem_iUnion] at hi; obtain ⟨b, hb, hib⟩ := hi
        exact hℓ b (Finset.mem_insert_of_mem hb) i hib

end WeightedFamilies

/-! ### Non-vacuous concrete witnesses and sharpness counterexamples -/
section Witnesses

/-- Geometric/exponential witness: `ℓ n = n`, `w n = c * n` on `ℕ` converges iff `c < s`. -/
theorem poincareSeries_nat_linear_lt_top_iff (c s : ℝ) :
    poincareSeries (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ c * (n : ℝ)) s < ⊤ ↔ c < s := by
  rw [poincareSeries, show (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (c * n - s * n))) =
      fun n : ℕ ↦ (ENNReal.ofReal (Real.exp (c - s))) ^ n from funext fun n ↦ by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; ring,
    ENNReal.tsum_geometric, ENNReal.inv_lt_top, tsub_pos_iff_lt,
    ENNReal.ofReal_lt_one, Real.exp_lt_one_iff, sub_lt_zero]

/-- Exact critical exponent of `ℓ n = n`, `w n = c * n` on `ℕ` equals `c`. -/
theorem criticalExponent_nat_linear (c : ℝ) :
    criticalExponent (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ c * (n : ℝ)) = (c : EReal) :=
  le_antisymm ((criticalExponent_le_iff fun n : ℕ ↦ Nat.cast_nonneg n).mpr fun r hr ↦
      (poincareSeries_nat_linear_lt_top_iff c r).mpr (EReal.coe_lt_coe_iff.mp hr))
    (le_criticalExponent_iff.mpr fun r hr ↦
      EReal.coe_le_coe_iff.mpr ((poincareSeries_nat_linear_lt_top_iff c r).mp hr).le)

/-- Separation witness: `a n = exp (-n)` has shell rate `-1` and cumulative rate `0`. -/
theorem expGrowthSup_neg_exp_lt_cumulativeSum :
    let a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n : ℝ)))
    expGrowthSup a = (-1 : EReal) ∧ expGrowthSup (cumulativeSum a) = 0 ∧
      expGrowthSup a < expGrowthSup (cumulativeSum a) := by
  dsimp only; let a : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(n : ℝ)))
  have ha : expGrowthSup a = (-1 : EReal) := by simpa [a] using expGrowthSup_ofReal_exp (-1)
  have hcum : expGrowthSup (cumulativeSum a) = 0 := by
    rw [expGrowthSup_cumulativeSum_of_ne_zero (fun _ ↦ ENNReal.ofReal_ne_top)
      (fun h0 ↦ by simpa [a] using congrFun h0 0), ha]
    exact max_eq_left (by norm_num)
  exact ⟨ha, hcum, by rw [ha, hcum]; norm_num⟩

/-- Exponential gap witness: for `α < β`, `exp (α * T)` vs `exp (β * T)`. -/
theorem exp_gap_witness {α β : ℝ} (hαβ : α < β) :
    let a : ℝ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal (Real.exp (α * T))
    let b : ℝ → ℝ≥0∞ := fun T ↦ ENNReal.ofReal (Real.exp (β * T))
    upperExpRate a = (α : EReal) ∧ lowerExpRate b = (β : EReal) ∧
      upperExpRate a < lowerExpRate b ∧ upperExpRate (a + b) = (β : EReal) ∧
      Tendsto (fun T : ℝ ↦ a T / b T) atTop (𝓝 0) := by
  dsimp only
  have hlt : upperExpRate (fun T ↦ ENNReal.ofReal (Real.exp (α * T))) <
      lowerExpRate (fun T ↦ ENNReal.ofReal (Real.exp (β * T))) := by
    rw [upperExpRate_ofReal_exp, lowerExpRate_ofReal_exp]; exact EReal.coe_lt_coe_iff.mpr hαβ
  exact ⟨upperExpRate_ofReal_exp α, lowerExpRate_ofReal_exp β, hlt,
    by rw [upperExpRate_add_of_lt (by simp [EReal.coe_lt_coe_iff, hαβ]), upperExpRate_ofReal_exp],
    tendsto_div_zero_of_upperExpRate_lt_lowerExpRate hlt⟩

/-- Sharpness counterexample for `∀ n, shellSum ℓ w n ≠ ⊤`: `ℓ = w = 0` on `ℕ` gives
`criticalExponent ℓ w = ⊤` while `expGrowthSup (shellSum ℓ w) = ⊥`. -/
theorem criticalExponent_ne_expGrowthSup_shellSum_of_infinite_shell :
    let ℓ : ℕ → ℝ := fun _ ↦ 0; let w : ℕ → ℝ := fun _ ↦ 0
    criticalExponent ℓ w = ⊤ ∧ expGrowthSup (shellSum ℓ w) = ⊥ ∧
      criticalExponent ℓ w ≠ expGrowthSup (shellSum ℓ w) := by
  dsimp only; let ℓ : ℕ → ℝ := fun _ ↦ 0; let w : ℕ → ℝ := fun _ ↦ 0
  have hcrit : criticalExponent ℓ w = ⊤ := by
    rw [criticalExponent, show {x : EReal | ∃ r : ℝ, x = (r : EReal) ∧ poincareSeries ℓ w r < ⊤} =
      ∅ from Set.ext fun _ ↦ by simp [poincareSeries, ℓ, w], sInf_empty]
  have hshell : expGrowthSup (shellSum ℓ w) = ⊥ :=
    (expGrowthSup_congr ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : IsEmpty (ℓ ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1)) :=
        ⟨fun ⟨_, hle, _⟩ ↦ by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]⟩
      simp [shellSum])).trans expGrowthSup_zero
  exact ⟨hcrit, hshell, by rw [hcrit, hshell]; decide⟩

end Witnesses

end Dynamics
