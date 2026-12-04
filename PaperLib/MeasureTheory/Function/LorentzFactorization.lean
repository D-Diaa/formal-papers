module

public import PaperLib.MeasureTheory.Function.CalderonNormability

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Lozanovskii–Lorist–Nieraeth Factorization of Lorentz Spaces

Constructive pointwise factorization `F = G₀ * G₁` of Lorentz-space functions across all admissible
exponent tuples `(r, s, r₀, s₀, r₁, s₁)` in `[1, ∞]` satisfying `r⁻¹ = r₀⁻¹ + r₁⁻¹`,
`s⁻¹ = s₀⁻¹ + s₁⁻¹`, and `(rᵢ = ∞ → sᵢ = ∞)`:

* **Jointly measurable product factorization**: `F : α × β → 𝕜` (`𝕜 ∈ {ℝ, ℂ}`) factors into jointly
  almost everywhere strongly measurable `G₀ ≥ 0` and `G₁` with slice-wise Lorentz norm control and
  positivity on `{F ≠ 0}`.
* **Single-space and nonnegative real corollaries**: direct factorization in `MemLorentz`, plus a
  non-vacuity witness on `(ℝ, volume)`.

## Main declarations

* `MeasureTheory.lorentzFactorConst`, `MeasureTheory.lorentzFactorConst_def`,
  `MeasureTheory.lorentzFactorConst_pos`: explicit multiplicative constant
  $16 \max\bigl((r_1 s / (r s_1))^{1/s_1}, (r_0 s / (r s_0))^{1/s_0}, 1\bigr)$
  (evaluated via `ENNReal.toReal`) for Lorentz factorization.
* `MeasureTheory.exists_aestronglyMeasurable_mul_eLorentzNorm_le`: jointly almost everywhere
  strongly measurable pointwise factorization $F = G_0 G_1$ on product spaces with $\mu$-a.e.
  slice Lorentz norm product bound.
* `MeasureTheory.exists_memLorentz_mul_eq`, `MeasureTheory.exists_memLorentz_real_nonneg_mul_eq`,
  `MeasureTheory.exists_nontrivial_lorentz_factorization_witness`: single-space `MemLorentz` and
  nonnegative real factorization corollaries and non-vacuity witness on `(ℝ, volume)`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section SharedHelpers

@[local ennreal_toReal]
private lemma toReal_ofReal_zpow_two (k : ℤ) :
    (ENNReal.ofReal ((2 : ℝ) ^ k)).toReal = (2 : ℝ) ^ k :=
  ENNReal.toReal_ofReal (zpow_pos two_pos k).le

@[local ennreal_toReal]
private lemma toReal_ofReal_rpow_two (x : ℝ) :
    (ENNReal.ofReal ((2 : ℝ) ^ x)).toReal = (2 : ℝ) ^ x :=
  ENNReal.toReal_ofReal (Real.rpow_pos_of_pos two_pos x).le

private lemma lt_top_of_mul_le_ofReal_mul {a b c : ℝ≥0∞} {C : ℝ} (ha : 0 < a) (hc : c < ∞)
    (h : a * b ≤ ENNReal.ofReal C * c) : b < ∞ :=
  lt_top_iff_ne_top.mpr fun htop ↦ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc).not_ge
    (by rwa [htop, ENNReal.mul_top ha.ne'] at h)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β}

private lemma zpow_two_le_iff {k : ℤ} {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ k ≤ x ↔ (k : ℝ) ≤ Real.logb 2 x := by
  conv_lhs => rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' hx]
  exact Real.rpow_le_rpow_left_iff one_lt_two

private lemma zpow_two_lt_iff {k : ℤ} {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ k < x ↔ (k : ℝ) < Real.logb 2 x := by
  conv_lhs => rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' hx]
  exact Real.rpow_lt_rpow_left_iff one_lt_two

private lemma zpow_floor_logb_bounds {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ Int.floor (Real.logb 2 x) ≤ x ∧ x < (2 : ℝ) ^ (Int.floor (Real.logb 2 x) + 1) :=
  ⟨(zpow_two_le_iff hx).mpr (Int.floor_le _), by
    conv_lhs => rw [← Real.rpow_logb two_pos one_lt_two.ne' hx]
    rw [← Real.rpow_intCast, Real.rpow_lt_rpow_left_iff one_lt_two]
    push_cast; exact Int.lt_floor_add_one (Real.logb 2 x)⟩

private lemma mul_ite_inv_mul {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} {x : 𝕜} (hc : x ≠ 0 → c ≠ 0) :
    x = (c : 𝕜) * (if x = 0 then 0 else (c : 𝕜)⁻¹ * x) := by
  split_ifs with h0
  · simp [h0]
  · rw [← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hc h0)), one_mul]

private lemma eLorentzNorm_mono_ae {E F : Type*} [ENorm E] [ENorm F] {f : β → E} {g : β → F}
    (h : ∀ᵐ b ∂ν, ‖f b‖ₑ ≤ ‖g b‖ₑ) (p q : ℝ≥0∞) :
    eLorentzNorm f p q ν ≤ eLorentzNorm g p q ν := by
  by_cases hp0 : p = 0; · simp [hp0]
  by_cases hq0 : q = 0; · simp [hq0]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right _ hp0 ν, eLorentzNorm_top_right _ hp0 ν]
    exact iSup₂_le fun t ht ↦ le_iSup₂_of_le t ht
      (mul_le_mul_right (ν.decreasingRearrangement_mono_ae h t) _)
  · rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν,
      eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν]
    exact ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun t _ ↦
      mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right
        (ν.decreasingRearrangement_mono_ae h t) _) ENNReal.toReal_nonneg) _) ENNReal.toReal_nonneg

private lemma eLorentzNorm_rpow_eq {p q p' q' : ℝ≥0∞} {θ : ℝ} (hθ : 0 < θ)
    (hp0 : p ≠ 0) (hp'0 : p' ≠ 0) (hq0 : q ≠ 0) (hq'0 : q' ≠ 0)
    (hpr : (p'⁻¹).toReal = θ * (p⁻¹).toReal)
    (hqr : (q = ∞ ∧ q' = ∞) ∨ (q ≠ ∞ ∧ q' ≠ ∞ ∧ q'.toReal = q.toReal / θ))
    (u : β → ℝ≥0∞) (ν : Measure β) :
    eLorentzNorm (fun b ↦ u b ^ θ) p' q' ν = eLorentzNorm u p q ν ^ θ := by
  have hrearr : ∀ s : ℝ, ν.decreasingRearrangement (‖(fun b ↦ u b ^ θ) ·‖ₑ) s =
      ν.decreasingRearrangement (‖u ·‖ₑ) s ^ θ := fun s ↦ by
    simp only [eNorm_eq_self]; exact ν.decreasingRearrangement_rpow u hθ s
  rcases hqr with ⟨rfl, rfl⟩ | ⟨hqtop, hq'top, hqq'⟩
  · rw [eLorentzNorm_top_right _ hp'0 ν, eLorentzNorm_top_right _ hp0 ν]
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) ?_
    · rw [hrearr, hpr, mul_comm θ, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hθ.le]
      exact ENNReal.rpow_le_rpow (le_iSup₂_of_le s hs le_rfl) hθ.le
    · suffices hinv : (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p⁻¹).toReal *
          ν.decreasingRearrangement (‖u ·‖ₑ) s) ≤
          (⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ (p'⁻¹).toReal *
            ν.decreasingRearrangement (‖(fun b ↦ u b ^ θ) ·‖ₑ) s) ^ θ⁻¹ by
        simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hθ.ne'] using ENNReal.rpow_le_rpow hinv hθ.le
      refine iSup₂_le fun s hs ↦ ?_
      have h1 : (ENNReal.ofReal s ^ (p⁻¹).toReal * ν.decreasingRearrangement (‖u ·‖ₑ) s) ^ θ ≤
          ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ (p'⁻¹).toReal *
            ν.decreasingRearrangement (‖(fun b ↦ u b ^ θ) ·‖ₑ) t := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le, ← ENNReal.rpow_mul, mul_comm _ θ, ← hpr, ← hrearr]
        exact le_iSup₂_of_le s hs le_rfl
      simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hθ.ne'] using
        ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hθ.le)
  · rw [eLorentzNorm_eq_lintegral_rpow _ hp'0 hq'0 hq'top ν,
      eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν, ← ENNReal.rpow_mul,
      show (q'⁻¹).toReal = (q⁻¹).toReal * θ by ennreal_to_real; rw [hqq']; field_simp]
    exact congrArg (· ^ _) (setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [hrearr, hpr, mul_comm θ, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
        ← ENNReal.rpow_mul, hqq', mul_div_cancel₀ _ hθ.ne'])

private lemma eLorentzNorm_enorm_self {E : Type*} [ENorm E] (f : β → E) (p q : ℝ≥0∞) :
    eLorentzNorm (fun b ↦ ‖f b‖ₑ) p q ν = eLorentzNorm f p q ν :=
  (equimeasurableENorm_iff.mpr fun _ ↦ by simp).eLorentzNorm_eq p q

private lemma ofReal_rpow_mul_inv {s a b : ℝ} (hs : 0 < s) :
    (ENNReal.ofReal s ^ a) ^ b * (ENNReal.ofReal s)⁻¹ = ENNReal.ofReal (s ^ (a * b - 1)) := by
  have hsne : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  ennreal_to_real
  rw [← Real.rpow_mul hs.le, ← Real.rpow_neg_one, ← Real.rpow_add hs, sub_eq_add_neg]

end SharedHelpers

/-! ### Lozanovskii–Lorist–Nieraeth Factorization of Lorentz Spaces -/

section LorentzFactorization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The universal multiplicative constant in the Lozanovskii–Lorist–Nieraeth factorization of
`L^{r, s}` into `L^{r₀, s₀} · L^{r₁, s₁}`. -/
def lorentzFactorConst (r s r₀ s₀ r₁ s₁ : ℝ≥0∞) : ℝ :=
  16 * max ((r₁.toReal * s.toReal / (r.toReal * s₁.toReal)) ^ (s₁⁻¹).toReal)
    (max ((r₀.toReal * s.toReal / (r.toReal * s₀.toReal)) ^ (s₀⁻¹).toReal) 1)

/-- Definitional unfolding of `lorentzFactorConst`. -/
theorem lorentzFactorConst_def (r s r₀ s₀ r₁ s₁ : ℝ≥0∞) :
    lorentzFactorConst r s r₀ s₀ r₁ s₁ =
      16 * max ((r₁.toReal * s.toReal / (r.toReal * s₁.toReal)) ^ (s₁⁻¹).toReal)
        (max ((r₀.toReal * s.toReal / (r.toReal * s₀.toReal)) ^ (s₀⁻¹).toReal) 1) := by
  unfold lorentzFactorConst; rfl

/-- `lorentzFactorConst` is strictly positive for all exponent tuples. -/
theorem lorentzFactorConst_pos (r s r₀ s₀ r₁ s₁ : ℝ≥0∞) :
    0 < lorentzFactorConst r s r₀ s₀ r₁ s₁ := by
  rw [lorentzFactorConst_def]; grind

private theorem lorentzFactorConst_ge_sixteen (r s r₀ s₀ r₁ s₁ : ℝ≥0∞) :
    16 ≤ lorentzFactorConst r s r₀ s₀ r₁ s₁ := by
  rw [lorentzFactorConst_def]; grind

private theorem lorentzFactorConst_symm (r s r₀ s₀ r₁ s₁ : ℝ≥0∞) :
    lorentzFactorConst r s r₀ s₀ r₁ s₁ = lorentzFactorConst r s r₁ s₁ r₀ s₀ := by
  simp only [lorentzFactorConst_def, max_left_comm]

private lemma ae_eq_zero_of_eLorentzNorm_eq_zero {E : Type*} [NormedAddCommGroup E]
    {f : β → E} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hf0 : eLorentzNorm f p q ν = 0) :
    f =ᵐ[ν] 0 := by
  have hrearr0 : ∀ t : ℝ, 0 < t → ν.decreasingRearrangement (‖f ·‖ₑ) t = 0 := fun t ht ↦ by
    rcases eq_or_ne q ∞ with rfl | hqtop
    · have hle : ENNReal.ofReal t ^ (p⁻¹).toReal * ν.decreasingRearrangement (‖f ·‖ₑ) t ≤ 0 :=
        hf0 ▸ eLorentzNorm_top_right f hp0 ν ▸ le_iSup₂_of_le t ht le_rfl
      exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hle)).resolve_left
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.2 ht) ENNReal.toReal_nonneg).ne'
    · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
      rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν, ENNReal.rpow_eq_zero_iff] at hf0
      have hint0 := (hf0.resolve_right fun ⟨_, hlt⟩ ↦ by
        ennreal_to_real at hlt; linarith [inv_pos.mpr hq]).left
      have hcle : (ENNReal.ofReal (t / 2) ^ (p⁻¹).toReal *
          ν.decreasingRearrangement (‖f ·‖ₑ) t) ^ q.toReal * (ENNReal.ofReal t)⁻¹ *
            volume (Ioo (t / 2) t) ≤ 0 := by
        rw [← setLIntegral_const, ← hint0]
        refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ mul_le_mul' (ENNReal.rpow_le_rpow
          (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs.1.le)
            ENNReal.toReal_nonneg) (ν.antitone_decreasingRearrangement _ hs.2.le)) hq.le)
          (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hs.2.le))).trans
          (lintegral_mono_set fun _ hs ↦ (half_pos ht).trans hs.1)
      rw [Real.volume_Ioo, show t - t / 2 = t / 2 by ring, nonpos_iff_eq_zero, mul_eq_zero,
        mul_eq_zero] at hcle
      have h1 := (hcle.resolve_right (ENNReal.ofReal_pos.2 (half_pos ht)).ne').resolve_right
        (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      exact (mul_eq_zero.1 ((ENNReal.rpow_eq_zero_iff.1 h1).resolve_right
        (fun ⟨_, hlt⟩ ↦ by linarith)).1).resolve_left
        (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.2 (half_pos ht)) ENNReal.toReal_nonneg).ne'
  have hnull : ν {b | (0 : ℝ≥0∞) < ‖f b‖ₑ} = 0 :=
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      rw [zero_add]
      exact (ν.decreasingRearrangement_le_iff.1 (hrearr0 ε (NNReal.coe_pos.2 hε)).le).trans_eq
        ENNReal.ofReal_coe_nnreal) zero_le
  filter_upwards [compl_mem_ae_iff.2 hnull] with b hb; simpa using hb

private lemma pos_eLorentzNorm_of_zero_imp {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : β → E} {g : β → F} {r s p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hf : 0 < eLorentzNorm f r s ν) (h0 : ∀ b, g b = 0 → f b = 0) :
    0 < eLorentzNorm g p q ν := by
  by_contra hle; push Not at hle
  have hf0 : f =ᵐ[ν] 0 :=
    (ae_eq_zero_of_eLorentzNorm_eq_zero hp0 hq0 (nonpos_iff_eq_zero.mp hle)).mono fun b hb ↦
      h0 b hb
  rw [eLorentzNorm_congr_ae hf0, eLorentzNorm_zero] at hf; exact lt_irrefl _ hf

private lemma rpow_tsum_le_tsum_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (d : ℕ → ℝ≥0∞) :
    (∑' j, d j) ^ p ≤ ∑' j, d j ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg hp0.le]
  refine iSup_le fun s ↦ (?_ : (∑ j ∈ s, d j) ^ p ≤ ∑ j ∈ s, d j ^ p).trans (sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp0.le hp1).trans (add_le_add_right ih _)

private lemma tsum_rpow_tsum_le {q : ℝ} (hq : 1 ≤ q) (a : ℕ → ℤ → ℝ≥0∞) :
    (∑' n : ℤ, (∑' j : ℕ, a j n) ^ q) ^ q⁻¹ ≤ ∑' j : ℕ, (∑' n : ℤ, a j n ^ q) ^ q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hfin : ∀ N : ℕ, (∑' n : ℤ, (∑ j ∈ Finset.range N, a j n) ^ q) ^ q⁻¹ ≤
      ∑ j ∈ Finset.range N, (∑' n : ℤ, a j n ^ q) ^ q⁻¹ := fun N ↦ by
    induction N with
    | zero => simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      have hstep := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ℤ))
        (f := fun n ↦ ∑ j ∈ Finset.range N, a j n) (g := a N)
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable hq
      simp_rw [one_div, Pi.add_apply, lintegral_count] at hstep
      exact hstep.trans (add_le_add_left ih _)
  have hsup : ∀ n : ℤ, (∑' j : ℕ, a j n) ^ q = ⨆ N : ℕ, (∑ j ∈ Finset.range N, a j n) ^ q :=
    fun n ↦ by rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_nonneg hq0.le]
  calc (∑' n : ℤ, (∑' j : ℕ, a j n) ^ q) ^ q⁻¹
      = (∫⁻ n : ℤ, ⨆ N : ℕ, (∑ j ∈ Finset.range N, a j n) ^ q ∂Measure.count) ^ q⁻¹ := by
        simp_rw [hsup, lintegral_count]
    _ = ⨆ N : ℕ, (∑' n : ℤ, (∑ j ∈ Finset.range N, a j n) ^ q) ^ q⁻¹ := by
        rw [lintegral_iSup (fun _ ↦ measurable_of_countable _) fun _ _ hN _ ↦
          ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) hq0.le]
        simp_rw [lintegral_count, ENNReal.iSup_rpow_of_nonneg (inv_nonneg.2 hq0.le)]
    _ ≤ ∑' j : ℕ, (∑' n : ℤ, a j n ^ q) ^ q⁻¹ := iSup_le fun N ↦ (hfin N).trans (sum_le_tsum _)

private lemma measurable_ind_rpow (c : ℝ≥0∞) (e : ℝ) :
    Measurable fun s : ℝ ↦
      {s : ℝ | ENNReal.ofReal (1 * s) < c}.indicator (fun s ↦ ENNReal.ofReal (s ^ e)) s :=
  (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
    (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id))
      measurable_const)

private lemma eLorentzNorm_rpow_le_dyadic_tsum {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (u : β → ℝ≥0∞) (ν : Measure β) :
    eLorentzNorm u p q ν ^ q.toReal ≤
      ENNReal.ofReal ((2 : ℝ) ^ q.toReal * p.toReal / q.toReal) *
        ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ q.toReal *
          ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ u b} ^ (q.toReal / p.toReal) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν, ← ENNReal.rpow_mul,
    show (q⁻¹).toReal * q.toReal = 1 by ennreal_to_real; field_simp, ENNReal.rpow_one]
  set f : ℤ → ℝ → ℝ≥0∞ := fun n s ↦ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ^ q.toReal *
    {s : ℝ | ENNReal.ofReal (1 * s) < ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ u b}}.indicator
      (fun s ↦ ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1))) s
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      (ENNReal.ofReal s ^ (p⁻¹).toReal * ν.decreasingRearrangement (‖u ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹ ≤ ∑' n : ℤ, f n s := fun s (hs : 0 < s) ↦ by
    set y := ν.decreasingRearrangement (‖u ·‖ₑ) s
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_right_comm, ofReal_rpow_mul_inv hs,
      ENNReal.toReal_inv, inv_mul_eq_div, mul_comm]
    have hmem_of : ∀ n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) < y →
        s ∈ {s : ℝ | ENNReal.ofReal (1 * s) < ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ u b}} :=
      fun n hlt ↦ by
        rw [mem_ofPred_eq, one_mul]
        exact (ν.lt_decreasingRearrangement_iff.mp hlt).trans_le (measure_mono fun b hb ↦ by
          simpa [eNorm_eq_self] using hb.le)
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp [hy0, ENNReal.zero_rpow_of_pos hq]
    rcases eq_or_ne y ∞ with hytop | hytop
    · rw [hytop, ENNReal.top_rpow_of_pos hq,
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne']
      refine le_of_forall_lt fun c hc ↦ ?_
      have hcne : c ≠ ∞ := hc.ne
      set sp := s ^ (q.toReal / p.toReal - 1)
      have hsp : 0 < sp := Real.rpow_pos_of_pos hs _
      obtain ⟨N, hN⟩ := exists_nat_gt ((c.toReal / sp) ^ q.toReal⁻¹)
      have h2N : (N : ℝ) < (2 : ℝ) ^ ((N : ℤ) + 1) := by
        rw [show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        exact_mod_cast (Nat.lt_two_pow_self (n := N)).trans
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self N))
      refine lt_of_lt_of_le ?_ (le_tsum (fun n ↦ f n s) (N : ℤ))
      dsimp only [f]
      rw [indicator_of_mem (hmem_of (N : ℤ) (hytop ▸ ENNReal.ofReal_lt_top))]
      have hspnn : 0 ≤ s ^ (q.toReal / p.toReal - 1) := hsp.le
      ennreal_to_real
      have hr := Real.rpow_lt_rpow (by positivity) (hN.trans h2N) hq
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq.ne', Real.rpow_one] at hr
      exact (div_lt_iff₀ hsp).mp hr
    · have hypos : 0 < y.toReal := ENNReal.toReal_pos hy0 hytop
      set n : ℤ := Int.ceil (Real.logb 2 y.toReal) - 1
      have hlo : (2 : ℝ) ^ n < y.toReal := (zpow_two_lt_iff hypos).mpr
        (by dsimp [n]; push_cast; linarith [Int.ceil_lt_add_one (Real.logb 2 y.toReal)])
      have hhi : y.toReal ≤ (2 : ℝ) ^ (n + 1) := by
        rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' hypos,
          Real.rpow_le_rpow_left_iff one_lt_two]
        dsimp [n]; push_cast; linarith [Int.le_ceil (Real.logb 2 y.toReal)]
      refine le_trans ?_ (le_tsum (fun n ↦ f n s) n)
      dsimp only [f]
      have hspnn : 0 ≤ s ^ (q.toReal / p.toReal - 1) := by positivity
      rw [indicator_of_mem (hmem_of n (by ennreal_to_real; exact hlo))]
      ennreal_to_real; gcongr
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
  have hf_meas : ∀ n : ℤ, Measurable (f n) := fun n ↦ measurable_const.mul (measurable_ind_rpow _ _)
  rw [lintegral_tsum fun n ↦ (hf_meas n).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  dsimp only [f]
  rw [lintegral_const_mul _ (measurable_ind_rpow _ _),
    TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by have := div_pos hq hp; linarith) one_pos]
  simp only [sub_add_cancel, Real.one_rpow, one_div_div, ← mul_assoc]
  refine mul_le_mul_left (le_of_eq ?_) _
  have : 0 ≤ p.toReal / q.toReal := by positivity
  have : 0 ≤ (2 : ℝ) ^ q.toReal * p.toReal / q.toReal := by positivity
  ennreal_to_real
  rw [zpow_add₀ two_ne_zero, zpow_one, Real.mul_rpow (zpow_pos two_pos _).le two_pos.le]; ring

private lemma dyadic_tsum_le_eLorentzNorm_rpow {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (u : β → ℝ≥0∞) (ν : Measure β) :
    ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) ^ q.toReal *
        ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b} ^ (q.toReal / p.toReal) ≤
      ENNReal.ofReal (q.toReal / p.toReal / (1 - (2 : ℝ) ^ (-q.toReal))) *
        eLorentzNorm u p q ν ^ q.toReal := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-q.toReal) := sub_pos.2
    ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.2 hq)).trans_eq (Real.rpow_zero 2))
  set g : ℤ → ℝ → ℝ≥0∞ := fun k s ↦ ENNReal.ofReal ((2 : ℝ) ^ k) ^ q.toReal *
    {s : ℝ | ENNReal.ofReal (1 * s) < ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b}}.indicator
      (fun s ↦ ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1))) s
  have hg_meas : ∀ k : ℤ, Measurable (g k) := fun k ↦ measurable_const.mul (measurable_ind_rpow _ _)
  have hlhs : ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) ^ q.toReal *
      ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b} ^ (q.toReal / p.toReal) =
      ENNReal.ofReal (q.toReal / p.toReal) * ∫⁻ s in Ioi (0 : ℝ), ∑' k : ℤ, g k s := by
    rw [lintegral_tsum fun k ↦ (hg_meas k).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp only [g]
    rw [lintegral_const_mul _ (measurable_ind_rpow _ _),
      TauCeti.lintegral_indicator_ofReal_rpow_Ioi (by have := div_pos hq hp; linarith) one_pos]
    simp only [sub_add_cancel, Real.one_rpow, one_div_div]
    rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal (q.toReal / p.toReal)),
      show ENNReal.ofReal (q.toReal / p.toReal) * ENNReal.ofReal (p.toReal / q.toReal) = 1 by
        ennreal_to_real; field_simp, one_mul]
  rw [hlhs, eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop ν, ← ENNReal.rpow_mul,
    show (q⁻¹).toReal * q.toReal = 1 by ennreal_to_real; field_simp, ENNReal.rpow_one,
    show ENNReal.ofReal (q.toReal / p.toReal / (1 - (2 : ℝ) ^ (-q.toReal))) =
      ENNReal.ofReal (q.toReal / p.toReal) * ENNReal.ofReal (1 - (2 : ℝ) ^ (-q.toReal))⁻¹ by
        ennreal_to_real; ring, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hmeas_rhs : Measurable fun s : ℝ ↦
      (ENNReal.ofReal s ^ (p⁻¹).toReal * ν.decreasingRearrangement (‖u ·‖ₑ) s) ^ q.toReal *
        (ENNReal.ofReal s)⁻¹ :=
    (((ENNReal.measurable_ofReal.pow_const _).mul
      (ν.measurable_decreasingRearrangement _)).pow_const _).mul ENNReal.measurable_ofReal.fun_inv
  rw [← lintegral_const_mul _ hmeas_rhs]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  set y := ν.decreasingRearrangement (‖u ·‖ₑ) s
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_right_comm, ofReal_rpow_mul_inv hs,
    ENNReal.toReal_inv, inv_mul_eq_div, ← mul_assoc]
  have hle_y : ∀ k : ℤ, ENNReal.ofReal (1 * s) < ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b} →
      ENNReal.ofReal ((2 : ℝ) ^ k) ≤ y := fun k hk ↦ le_of_forall_lt fun c hc ↦
    ν.lt_decreasingRearrangement_iff.2 ((one_mul s ▸ hk).trans_le
      (measure_mono fun b hb ↦ by simpa [eNorm_eq_self] using hc.trans_le hb))
  have hsum_fact : ∑' k : ℤ, g k s =
      (∑' k : ℤ, if ENNReal.ofReal (1 * s) < ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b} then
        ENNReal.ofReal ((2 : ℝ) ^ k) ^ q.toReal else 0) *
      ENNReal.ofReal (s ^ (q.toReal / p.toReal - 1)) := by
    rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun k ↦ ?_
    simp only [g, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> simp
  rw [hsum_fact, mul_right_comm (ENNReal.ofReal (1 - (2 : ℝ) ^ (-q.toReal))⁻¹)]
  refine mul_le_mul_left ?_ _
  rcases eq_or_ne y 0 with hy0 | hy0
  · rw [tsum_eq_zero_iff.2 fun k ↦ ite_eq_right_iff.2 fun h ↦
      ((ENNReal.ofReal_pos.2 (zpow_pos two_pos _)).not_ge (hy0 ▸ hle_y k h)).elim]
    exact zero_le
  rcases eq_or_ne y ∞ with hytop | hytop
  · rw [hytop, ENNReal.top_rpow_of_pos hq,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 h1sub)).ne']; exact le_top
  · have hypos : 0 < y.toReal := ENNReal.toReal_pos hy0 hytop
    set m : ℤ := Int.floor (Real.logb 2 y.toReal)
    have hbound_k : ∀ k : ℤ,
        ENNReal.ofReal (1 * s) < ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b} → k ≤ m :=
      fun k hk ↦ Int.le_floor.mpr ((zpow_two_le_iff hypos).mp (by
        have h1 := hle_y k hk; ennreal_to_real at h1; exact h1))
    have hsplit : (∑' k : ℤ, if ENNReal.ofReal (1 * s) <
          ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ u b} then
          ENNReal.ofReal ((2 : ℝ) ^ k) ^ q.toReal else 0) ≤
        ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (m - (j : ℤ))) ^ q.toReal := by
      refine (tsum_le_tsum fun k ↦ show _ ≤ if k ≤ m then ENNReal.ofReal ((2 : ℝ) ^ k) ^ q.toReal
          else 0 by split_ifs with h1 h2; exacts [le_rfl, (h2 (hbound_k k h1)).elim, zero_le,
          le_rfl]).trans ?_
      rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
      rw [← Finset.sum_filter]
      set G : Finset ℕ := (F.filter (· ≤ m)).image (fun k ↦ (m - k).toNat)
      rw [Finset.sum_bij (s := F.filter (· ≤ m)) (t := G)
        (g := fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (m - (j : ℤ))) ^ q.toReal)
        (fun k _ ↦ (m - k).toNat) (fun _ hk ↦ Finset.mem_image_of_mem _ hk)
        (fun _ hk₁ _ hk₂ h ↦ by
          have := (Finset.mem_filter.mp hk₁).right
          have := (Finset.mem_filter.mp hk₂).right; omega)
        (fun _ hj ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, hk, rfl⟩)
        (fun k hk ↦ by
          have := (Finset.mem_filter.mp hk).right
          rw [show m - ((m - k).toNat : ℤ) = k by omega])]
      exact sum_le_tsum G
    refine hsplit.trans ?_
    have hgeom : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (m - (j : ℤ))) ^ q.toReal =
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-q.toReal))⁻¹) *
          ENNReal.ofReal ((2 : ℝ) ^ m) ^ q.toReal := by
      have hterm : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (m - (j : ℤ))) ^ q.toReal =
          ENNReal.ofReal ((2 : ℝ) ^ m) ^ q.toReal *
            (ENNReal.ofReal ((2 : ℝ) ^ (-q.toReal))) ^ j := fun j ↦ by
        ennreal_to_real
        rw [zpow_sub₀ two_ne_zero, Real.div_rpow (zpow_pos two_pos _).le (zpow_pos two_pos _).le,
          div_eq_mul_inv, zpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ (-q.toReal)),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
        congr 2; ring
      simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_comm]
      congr 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_inv_of_pos h1sub]
    rw [hgeom]
    ennreal_to_real; gcongr; exact (zpow_floor_logb_bounds hypos).left

private theorem exists_factor_pos_alpha [SigmaFinite ν] {𝕜 : Type*} [RCLike 𝕜]
    {r s r₀ s₀ r₁ s₁ : ℝ≥0∞} (hr : 1 ≤ r) (hs : 1 ≤ s) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hr_top : r ≠ ∞) (hs_top : s ≠ ∞) (hr₀_top : r₀ ≠ ∞) (hr₁_top : r₁ ≠ ∞)
    (hr_sum : r⁻¹ = r₀⁻¹ + r₁⁻¹) (hs_sum : s⁻¹ = s₀⁻¹ + s₁⁻¹)
    (hα_pos : 0 < r₀.toReal⁻¹ - (s.toReal * s₀.toReal⁻¹) * r.toReal⁻¹)
    {F : α × β → 𝕜} (hF : Measurable F) :
    ∃ (G₀ : α × β → ℝ) (G₁ : α × β → 𝕜),
      Measurable G₀ ∧ Measurable G₁ ∧ (∀ z, 0 ≤ G₀ z) ∧
      (∀ z, F z = (G₀ z : 𝕜) * G₁ z) ∧ (∀ z, F z ≠ 0 → 0 < G₀ z) ∧
      (∀ a, eLorentzNorm (fun b ↦ F (a, b)) r s ν < ∞ →
        eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν *
          eLorentzNorm (fun b ↦ G₁ (a, b)) r₁ s₁ ν ≤
            ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) *
              eLorentzNorm (fun b ↦ F (a, b)) r s ν) ∧
      (∀ a, 0 < eLorentzNorm (fun b ↦ F (a, b)) r s ν →
        eLorentzNorm (fun b ↦ F (a, b)) r s ν < ∞ →
        0 < eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν ∧
          eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν < ∞) := by
  classical
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hr₀0 : r₀ ≠ 0 := (zero_lt_one.trans_le hr₀).ne'
  have hs₀0 : s₀ ≠ 0 := (zero_lt_one.trans_le hs₀).ne'
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  have hs₁0 : s₁ ≠ 0 := (zero_lt_one.trans_le hs₁).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  have hr₀_pos : 0 < r₀.toReal := ENNReal.toReal_pos hr₀0 hr₀_top
  have hr₁_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁0 hr₁_top
  have hr_real : r.toReal⁻¹ = r₀.toReal⁻¹ + r₁.toReal⁻¹ := by ennreal_to_real using hr_sum
  have hs_real : s.toReal⁻¹ = s₀.toReal⁻¹ + s₁.toReal⁻¹ := by ennreal_to_real using hs_sum
  set θ₀ : ℝ := s.toReal * s₀.toReal⁻¹; set θ₁ : ℝ := s.toReal * s₁.toReal⁻¹
  set α_exp : ℝ := r₀.toReal⁻¹ - θ₀ * r.toReal⁻¹
  have hθ0_nonneg : 0 ≤ θ₀ := by positivity
  have hθ_sum : θ₀ + θ₁ = 1 := by
    dsimp [θ₀, θ₁]; rw [← mul_add, ← hs_real, mul_inv_cancel₀ hs_pos.ne']
  have hα_alt : α_exp = θ₁ * r.toReal⁻¹ - r₁.toReal⁻¹ := by
    have : (θ₀ + θ₁) * r.toReal⁻¹ = r.toReal⁻¹ := by rw [hθ_sum, one_mul]
    dsimp [α_exp]; linarith [hr_real]
  have hθ1_pos : 0 < θ₁ := by
    nlinarith only [inv_pos.mpr hr₁_pos, inv_pos.mpr hr_pos, hα_pos, hα_alt]
  have hs₁_top : s₁ ≠ ∞ := fun h ↦ by simp [θ₁, h] at hθ1_pos
  have hs₁_pos : 0 < s₁.toReal := ENNReal.toReal_pos hs₁0 hs₁_top
  have hθ1_eq : θ₁ = s.toReal / s₁.toReal := div_eq_mul_inv _ _ |>.symm
  have hr₁_ge1 : (1 : ℝ) ≤ r₁.toReal := by ennreal_to_real using hr₁
  have hs₁_ge1 : (1 : ℝ) ≤ s₁.toReal := by ennreal_to_real using hs₁
  have hs_ge1 : (1 : ℝ) ≤ s.toReal := by ennreal_to_real using hs
  set E : ℤ → Set (α × β) := fun k ↦ {z | (2 : ℝ) ^ k ≤ ‖F z‖ ∧ ‖F z‖ < (2 : ℝ) ^ (k + 1)}
  have hE_meas : ∀ k : ℤ, MeasurableSet (E k) := fun k ↦
    (measurableSet_le measurable_const hF.norm).inter (measurableSet_lt hF.norm measurable_const)
  have hE_disj : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ → Disjoint (E k₁) (E k₂) := fun k₁ k₂ hne ↦
    Set.disjoint_left.2 fun z h1 h2 ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1.2.not_ge ((zpow_le_zpow_right₀ one_le_two (by omega)).trans h2.1)
      · exact h2.2.not_ge ((zpow_le_zpow_right₀ one_le_two (by omega)).trans h1.1)
  set M : ℤ → α → ℝ≥0∞ := fun k a ↦ ν {b | (2 : ℝ) ^ k ≤ ‖F (a, b)‖}
  have hM_meas : ∀ k : ℤ, Measurable (M k) := fun k ↦ by
    have hind : Measurable fun z : α × β ↦
        ({z | (2 : ℝ) ^ k ≤ ‖F z‖}).indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
      measurable_const.indicator (measurableSet_le measurable_const hF.norm)
    convert hind.lintegral_prod_right' (ν := ν) with a
    exact (lintegral_indicator_one
      ((measurableSet_le measurable_const hF.norm).preimage measurable_prodMk_left)).symm
  set kOf : α × β → ℤ := fun z ↦ Int.floor (Real.logb 2 ‖F z‖)
  have hkOf_meas : Measurable kOf :=
    Int.measurable_floor.comp ((Real.measurable_log.comp hF.norm).div_const _)
  have hkOf_mem : ∀ z, F z ≠ 0 → z ∈ E (kOf z) := fun z hz ↦
    zpow_floor_logb_bounds (norm_pos_iff.2 hz)
  have hkOf_eq : ∀ k z, z ∈ E k → kOf z = k := fun k z hz ↦ by
    by_cases h0 : F z = 0
    · exfalso; exact (zpow_pos two_pos k).not_ge (by simpa [h0] using hz.1)
    · by_contra hne
      exact Set.disjoint_left.1 (hE_disj _ _ hne) (hkOf_mem z h0) hz
  set M_of : α × β → ℝ≥0∞ := fun z ↦ ∑' k : ℤ, (E k).indicator (fun z ↦ M k z.1) z
  have hM_of_meas : Measurable M_of := Measurable.tsum fun k ↦
    ((hM_meas k).comp measurable_fst).indicator (hE_meas k)
  have hM_of_eq : ∀ k z, z ∈ E k → M_of z = M k z.1 := fun k z hz ↦ by
    dsimp [M_of]
    rw [tsum_eq_single k (fun j hj ↦ indicator_of_notMem
      (Set.disjoint_left.1 (hE_disj k j (Ne.symm hj)) hz) _), indicator_of_mem hz]
  set G₀ : α × β → ℝ := fun z ↦
    if F z = 0 then 0 else
      if 0 < M_of z ∧ M_of z < ∞ then
        ((2 : ℝ) ^ kOf z) ^ θ₀ * (M_of z).toReal ^ (-α_exp) else 1
  set G₁ : α × β → 𝕜 := fun z ↦ if F z = 0 then 0 else (G₀ z : 𝕜)⁻¹ * F z
  have hG₀_meas : Measurable G₀ :=
    Measurable.ite (measurableSet_eq_fun hF measurable_const) measurable_const
      (Measurable.ite ((measurableSet_lt measurable_const hM_of_meas).inter
        (measurableSet_lt hM_of_meas measurable_const))
        ((((measurable_of_countable (fun k : ℤ ↦ (2 : ℝ) ^ k)).comp hkOf_meas).pow_const _).mul
          (hM_of_meas.ennreal_toReal.pow_const _)) measurable_const)
  have hG₁_meas : Measurable G₁ :=
    Measurable.ite (measurableSet_eq_fun hF measurable_const) measurable_const
      (((RCLike.continuous_ofReal.measurable.comp hG₀_meas).inv).mul hF)
  have hG₀_pos : ∀ z, F z ≠ 0 → 0 < G₀ z := fun z hz ↦ by
    dsimp [G₀]; rw [ite_eq_right_iff.2 fun h ↦ (hz h).elim]; split_ifs with h
    · exact mul_pos (Real.rpow_pos_of_pos (zpow_pos two_pos _) _)
        (Real.rpow_pos_of_pos (ENNReal.toReal_pos h.1.ne' h.2.ne) _)
    · exact zero_lt_one
  have hG₀_nonneg : ∀ z, 0 ≤ G₀ z := fun z ↦ by
    by_cases h0 : F z = 0; · simp [G₀, h0]
    · exact (hG₀_pos z h0).le
  have hmul_eq : ∀ z, F z = (G₀ z : 𝕜) * G₁ z := fun z ↦
    mul_ite_inv_mul fun h0 ↦ (hG₀_pos z h0).ne'
  have hG₀_val : ∀ a b k, F (a, b) ≠ 0 → (a, b) ∈ E k → 0 < M k a → M k a < ∞ →
      G₀ (a, b) = ((2 : ℝ) ^ k) ^ θ₀ * (M k a).toReal ^ (-α_exp) := fun a b k hf0 hmemE h1 h2 ↦ by
    dsimp only [G₀]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hf0 h).elim), hkOf_eq k (a, b) hmemE,
      hM_of_eq k (a, b) hmemE, ite_eq_left_iff.mpr (fun h ↦ (h ⟨h1, h2⟩).elim)]
  have hM_weak_le : ∀ a (k : ℤ),
      ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) * (M k a) ^ (r⁻¹).toReal ≤
        eLorentzNorm (fun b ↦ F (a, b)) r ∞ ν := fun a k ↦ by
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hr0 hr_top ν]
    have hsub : {b | (2 : ℝ) ^ k ≤ ‖F (a, b)‖} ⊆
        {b | ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) < ‖F (a, b)‖ₑ} := fun b hb ↦ by
      change ENNReal.ofReal ((2 : ℝ) ^ (k - 1)) < ‖F (a, b)‖ₑ
      rw [← ofReal_norm]; ennreal_to_real
      exact (zpow_lt_zpow_right₀ one_lt_two (by omega)).trans_le hb
    exact (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hsub)
      ENNReal.toReal_nonneg) _).trans
      (le_iSup₂_of_le ((2 : ℝ) ^ (k - 1)) (zpow_pos two_pos _) le_rfl)
  have hM_fin_of : ∀ a, eLorentzNorm (fun b ↦ F (a, b)) r s ν < ∞ → ∀ k : ℤ, M k a < ∞ :=
    fun a hFa k ↦ by
      have hweak_fin : eLorentzNorm (fun b ↦ F (a, b)) r ∞ ν < ∞ :=
        (eLorentzNorm_le_of_exponent_le _ hr0 hr_top hs0 le_top ν).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFa)
      have hle := hM_weak_le a k
      by_contra htop; push Not at htop; rw [top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by ennreal_to_real; positivity),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zpow_pos two_pos _)).ne'] at hle
      exact hweak_fin.not_ge hle
  have hg0_norm_all : ∀ a, eLorentzNorm (fun b ↦ F (a, b)) r s ν < ∞ →
      eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν ≤
        eLorentzNorm (fun b ↦ F (a, b)) r s ν ^ θ₀ := fun a hFa ↦ by
    set f : β → 𝕜 := fun b ↦ F (a, b)
    set g₀ : β → ℝ := fun b ↦ G₀ (a, b)
    have hM_fin := hM_fin_of a hFa
    have hrearr_g0 : ∀ t : ℝ, 0 < t →
        ν.decreasingRearrangement (‖g₀ ·‖ₑ) t ≤
          ENNReal.ofReal t ^ (-α_exp) * ν.decreasingRearrangement (‖f ·‖ₑ) t ^ θ₀ := fun t ht ↦ by
      set B : ℝ≥0∞ := ENNReal.ofReal t ^ (-α_exp) * ν.decreasingRearrangement (‖f ·‖ₑ) t ^ θ₀
      refine ν.decreasingRearrangement_le_iff.2 ?_
      set K : Set ℤ := {k : ℤ | 0 < M k a ∧
        B < ENNReal.ofReal (((2 : ℝ) ^ k) ^ θ₀ * (M k a).toReal ^ (-α_exp))}
      have hK_le : ∀ k ∈ K, M k a ≤ ENNReal.ofReal t := fun k ⟨_, hklt⟩ ↦ by
        by_contra hgt; push Not at hgt
        have h2k_le : ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ν.decreasingRearrangement (‖f ·‖ₑ) t :=
          le_of_forall_lt fun c hc ↦ ν.lt_decreasingRearrangement_iff.2
            (hgt.trans_le (measure_mono fun b (hb : (2 : ℝ) ^ k ≤ ‖f b‖) ↦ by
              change c < ‖f b‖ₑ
              rw [← ofReal_norm]; exact hc.trans_le (ENNReal.ofReal_le_ofReal hb)))
        have hpow1 : ENNReal.ofReal (((2 : ℝ) ^ k) ^ θ₀) ≤
            ν.decreasingRearrangement (‖f ·‖ₑ) t ^ θ₀ := by
          rw [← ENNReal.ofReal_rpow_of_pos (zpow_pos two_pos _)]
          exact ENNReal.rpow_le_rpow h2k_le hθ0_nonneg
        have hpow2 : ENNReal.ofReal ((M k a).toReal ^ (-α_exp)) ≤
            ENNReal.ofReal t ^ (-α_exp) := by
          have hMne := (hM_fin k).ne
          have htp : 0 ≤ t := ht.le
          have htne : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
          have hMp : 0 ≤ (M k a).toReal ^ (-α_exp) := by positivity
          ennreal_to_real at hgt ⊢
          exact Real.rpow_le_rpow_of_nonpos ht hgt.le (neg_nonpos.mpr hα_pos.le)
        exact hklt.not_ge (by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_pos two_pos _).le _), mul_comm]
          exact mul_le_mul' hpow2 hpow1)
      have hsub_union : {b | B < ‖g₀ b‖ₑ} ⊆
          (⋃ k ∈ K, {b | (2 : ℝ) ^ k ≤ ‖f b‖}) ∪
            ⋃ k ∈ {k : ℤ | M k a = 0}, {b | (2 : ℝ) ^ k ≤ ‖f b‖} := fun b hb ↦ by
        by_cases hf0 : f b = 0
        · exfalso; dsimp [f] at hf0; simp [g₀, G₀, hf0] at hb
        · set k := kOf (a, b)
          have hmemE : (a, b) ∈ E k := hkOf_mem (a, b) hf0
          by_cases hMk0 : M k a = 0
          · exact Or.inr (mem_biUnion hMk0 hmemE.left)
          · refine Or.inl (mem_biUnion ⟨pos_iff_ne_zero.mpr hMk0, ?_⟩ hmemE.left)
            change B < ‖g₀ b‖ₑ at hb
            rw [← ofReal_norm, Real.norm_of_nonneg (hG₀_nonneg (a, b))] at hb
            rwa [hG₀_val a b k hf0 hmemE (pos_iff_ne_zero.mpr hMk0) (hM_fin k)] at hb
      refine (measure_mono hsub_union).trans ((measure_union_le _ _).trans ?_)
      have hnull_M0 : ν (⋃ k ∈ {k : ℤ | M k a = 0}, {b | (2 : ℝ) ^ k ≤ ‖f b‖}) = 0 :=
        (measure_biUnion_null_iff (Set.to_countable _)).2 fun k hk ↦ hk
      rw [hnull_M0, add_zero]
      rcases Set.eq_empty_or_nonempty K with hKe | ⟨k₀, hk₀⟩
      · simp [hKe]
      · by_cases hbdd : ∃ m : ℤ, ∀ k ∈ K, m ≤ k
        · obtain ⟨m, hmK, hm_le⟩ := Int.exists_least_of_bdd hbdd ⟨k₀, hk₀⟩
          have hsub : (⋃ k ∈ K, {b | (2 : ℝ) ^ k ≤ ‖f b‖}) ⊆ {b | (2 : ℝ) ^ m ≤ ‖f b‖} :=
            Set.iUnion₂_subset fun k hk b hb ↦
              (zpow_le_zpow_right₀ one_le_two (hm_le k hk)).trans (Set.mem_ofPred.1 hb)
          exact (measure_mono hsub).trans (hK_le m hmK)
        · push Not at hbdd
          have hmonN : Monotone fun N : ℕ ↦ {b | (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖f b‖} :=
            fun N₁ N₂ hN b hb ↦ (zpow_le_zpow_right₀ one_le_two
              (by omega : -(N₂ : ℤ) ≤ -(N₁ : ℤ))).trans (Set.mem_ofPred.1 hb)
          have hsub : (⋃ k ∈ K, {b | (2 : ℝ) ^ k ≤ ‖f b‖}) ⊆
              ⋃ N : ℕ, {b | (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖f b‖} :=
            Set.iUnion₂_subset fun k _ b hb ↦ mem_iUnion.2 ⟨k.natAbs,
              (zpow_le_zpow_right₀ one_le_two
                (by omega : -(k.natAbs : ℤ) ≤ k)).trans (Set.mem_ofPred.1 hb)⟩
          refine (measure_mono hsub).trans ?_
          rw [hmonN.measure_iUnion]
          exact iSup_le fun N ↦ by
            obtain ⟨k, hkK, hklt⟩ := hbdd (-(N : ℤ))
            have hsubN : {b | (2 : ℝ) ^ (-(N : ℤ)) ≤ ‖f b‖} ⊆ {b | (2 : ℝ) ^ k ≤ ‖f b‖} :=
              fun b hb ↦ (zpow_le_zpow_right₀ one_le_two hklt.le).trans (Set.mem_ofPred.1 hb)
            exact (measure_mono hsubN).trans (hK_le k hkK)
    rcases eq_or_ne s₀ ∞ with rfl | hs₀_top
    · have hθ0_0 : θ₀ = 0 := by simp [θ₀]
      have hα_eq : α_exp = (r₀⁻¹).toReal := by dsimp [α_exp]; rw [hθ0_0]; ennreal_to_real; ring
      rw [hθ0_0, ENNReal.rpow_zero, eLorentzNorm_top_right _ hr₀0 ν]
      refine iSup₂_le fun t (ht : 0 < t) ↦ (mul_le_mul_right (hrearr_g0 t ht) _).trans ?_
      rw [hθ0_0, hα_eq, ENNReal.rpow_zero, mul_one,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
        add_neg_cancel, ENNReal.rpow_zero]
    · have hs₀_pos : 0 < s₀.toReal := ENNReal.toReal_pos hs₀0 hs₀_top
      have hθ0_pos : 0 < θ₀ := by positivity
      have hq' : s₀.toReal = s.toReal / θ₀ := by dsimp [θ₀]; field_simp
      rw [eLorentzNorm_eq_lintegral_rpow _ hr₀0 hs₀0 hs₀_top ν,
        eLorentzNorm_eq_lintegral_rpow _ hr0 hs0 hs_top ν, ← ENNReal.rpow_mul,
        show (s⁻¹).toReal * θ₀ = (s₀⁻¹).toReal by dsimp [θ₀]; ennreal_to_real; field_simp]
      refine ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) ↦
        mul_le_mul_left ?_ _) ENNReal.toReal_nonneg
      refine (ENNReal.rpow_le_rpow (mul_le_mul_right (hrearr_g0 t ht) _) hs₀_pos.le).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
        show (r₀⁻¹).toReal + -α_exp = (r⁻¹).toReal * θ₀ by dsimp [α_exp]; ennreal_to_real; ring,
        ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hθ0_pos.le,
        ← ENNReal.rpow_mul, hq', mul_div_cancel₀ _ hθ0_pos.ne']
  refine ⟨G₀, G₁, hG₀_meas, hG₁_meas, hG₀_nonneg, hmul_eq, hG₀_pos, ?_, ?_⟩
  · intro a hFa_fin
    set f : β → 𝕜 := fun b ↦ F (a, b)
    set g₀ : β → ℝ := fun b ↦ G₀ (a, b)
    set g₁ : β → 𝕜 := fun b ↦ G₁ (a, b)
    have hweak_fin : eLorentzNorm f r ∞ ν < ∞ :=
      (eLorentzNorm_le_of_exponent_le f hr0 hr_top hs0 le_top ν).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFa_fin)
    have hM_fin := hM_fin_of a hFa_fin
    set b_val : ℤ → ℝ := fun k ↦ ((2 : ℝ) ^ k) ^ θ₁ * (M k a).toReal ^ α_exp
    set h : β → ℝ≥0∞ := fun b ↦
      ∑' k : ℤ, ({b | (a, b) ∈ E k ∧ 0 < ν {b' | (a, b') ∈ E k}}).indicator
        (fun _ ↦ ENNReal.ofReal (b_val k)) b
    have hh_eq_of : ∀ b k, (a, b) ∈ E k → 0 < ν {b' | (a, b') ∈ E k} →
        h b = ENNReal.ofReal (b_val k) := fun b k hmemE hEk_pos ↦ by
      dsimp [h]
      rw [tsum_eq_single k (fun j hj ↦ indicator_of_notMem
        (fun (h1 : (a, b) ∈ E j ∧ _) ↦
          Set.disjoint_left.mp (hE_disj k j (Ne.symm hj)) hmemE h1.left) _),
        indicator_of_mem (show b ∈ {b | (a, b) ∈ E k ∧ 0 < ν {b' | (a, b') ∈ E k}} from
          ⟨hmemE, hEk_pos⟩)]
    have hg1_ae : ∀ᵐ b ∂ν, ‖g₁ b‖ₑ ≤ ENNReal.ofReal 2 * h b := by
      have hnull : ν (⋃ k ∈ {k : ℤ | ν {b' | (a, b') ∈ E k} = 0}, {b' | (a, b') ∈ E k}) = 0 :=
        (measure_biUnion_null_iff (Set.to_countable _)).mpr fun k hk ↦ hk
      filter_upwards [compl_mem_ae_iff.mpr hnull] with b hb
      by_cases hf0 : f b = 0
      · dsimp [f] at hf0; simp [g₁, G₁, hf0]
      · set k := kOf (a, b)
        have hmemE : (a, b) ∈ E k := hkOf_mem (a, b) hf0
        have hEk_pos : 0 < ν {b' | (a, b') ∈ E k} := by
          by_contra h0; push Not at h0
          exact hb (mem_biUnion (s := {k : ℤ | ν {b' | (a, b') ∈ E k} = 0})
            (t := fun k ↦ {b' | (a, b') ∈ E k}) (nonpos_iff_eq_zero.mp h0) hmemE)
        have hMk_pos : 0 < M k a := hEk_pos.trans_le (measure_mono fun b' hb' ↦ hb'.left)
        have hg1_norm : ‖g₁ b‖ ≤ 2 * b_val k := by
          dsimp [g₁, G₁]; rw [ite_eq_right_iff.mpr (fun h ↦ (hf0 h).elim), norm_mul, norm_inv,
            RCLike.norm_ofReal, abs_of_pos (hG₀_pos (a, b) hf0),
            hG₀_val a b k hf0 hmemE hMk_pos (hM_fin k)]
          have hMpos : 0 < (M k a).toReal := ENNReal.toReal_pos hMk_pos.ne' (hM_fin k).ne
          have hinv : (((2 : ℝ) ^ k) ^ θ₀ * (M k a).toReal ^ (-α_exp))⁻¹ * (2 : ℝ) ^ (k + 1) =
              2 * b_val k := by
            have h2k_split : (2 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ θ₀ * ((2 : ℝ) ^ k) ^ θ₁ := by
              rw [← Real.rpow_add (zpow_pos two_pos k), hθ_sum, Real.rpow_one]
            rw [zpow_add₀ two_ne_zero, zpow_one, mul_inv, Real.rpow_neg hMpos.le, inv_inv]
            conv_lhs => arg 2; arg 1; rw [h2k_split]
            dsimp [b_val]; field_simp [(Real.rpow_pos_of_pos (zpow_pos two_pos k) θ₀).ne']
          rw [← hinv]
          exact mul_le_mul_of_nonneg_left hmemE.right.le (inv_nonneg.mpr (by positivity))
        rw [hh_eq_of b k hmemE hEk_pos, ← ENNReal.ofReal_mul two_pos.le, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hg1_norm
    have hg1_le_2h : eLorentzNorm g₁ r₁ s₁ ν ≤ ENNReal.ofReal 2 * eLorentzNorm h r₁ s₁ ν := by
      have hsc := eLorentzNorm_const_smul (2⁻¹ : ℝ) g₁ r₁ s₁ ν
      have hle : eLorentzNorm ((2⁻¹ : ℝ) • g₁) r₁ s₁ ν ≤ eLorentzNorm h r₁ s₁ ν :=
        eLorentzNorm_mono_ae (hg1_ae.mono fun b hb ↦ by
          rw [Pi.smul_apply, eNorm_smul, eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg
            (by positivity), ENNReal.ofReal_inv_of_pos two_pos]
          exact (mul_le_mul_right hb _).trans_eq (by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,
              one_mul])) r₁ s₁
      rw [hsc, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos two_pos] at hle
      exact (ENNReal.inv_mul_le_iff (by positivity) ENNReal.ofReal_ne_top).1 hle
    set S : ℤ → Set ℤ := fun n ↦
      {k : ℤ | 0 < ν {b | (a, b) ∈ E k} ∧ (2 : ℝ) ^ n ≤ b_val k ∧ b_val k < (2 : ℝ) ^ (n + 1)}
    set Fset : ℤ → Set β := fun n ↦ ⋃ k ∈ S n, {b | (a, b) ∈ E k}
    set d : ℤ → ℝ≥0∞ := fun n ↦ ν (Fset n)
    have hS_bdd : ∀ n : ℤ, ∃ m : ℤ, ∀ k ∈ S n, m ≤ k := fun n ↦ by
      set W : ℝ := (eLorentzNorm f r ∞ ν).toReal
      have hM_weak : ∀ k : ℤ, (M k a).toReal ≤ (2 * W * (2 : ℝ) ^ (-k)) ^ r.toReal := fun k ↦ by
        have h1 : (2 : ℝ) ^ (k - 1) * (M k a).toReal ^ r.toReal⁻¹ ≤ W := by
          have hwf : eLorentzNorm (fun b ↦ F (a, b)) r ∞ ν ≠ ∞ := hweak_fin.ne
          have h2k : 0 ≤ (2 : ℝ) ^ (k - 1) := by positivity
          ennreal_to_real using hM_weak_le a k
        have h2 : (M k a).toReal ^ r.toReal⁻¹ ≤ 2 * W * (2 : ℝ) ^ (-k) := by
          rw [zpow_sub₀ two_ne_zero, zpow_one] at h1
          exact ((le_div_iff₀' (div_pos (zpow_pos two_pos k) two_pos)).mpr h1).trans_eq
            (by rw [div_div_eq_mul_div, zpow_neg]; ring)
        simpa [← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hr_pos.ne'] using
          Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) h2 hr_pos.le
      have hb_bound : ∀ k : ℤ, b_val k ≤
          (2 * W) ^ (α_exp * r.toReal) * ((2 : ℝ) ^ k) ^ (r.toReal / r₁.toReal) := fun k ↦ by
        dsimp [b_val]
        refine (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ENNReal.toReal_nonneg (hM_weak k) hα_pos.le)
          (Real.rpow_nonneg (zpow_pos two_pos _).le _)).trans_eq ?_
        rw [← Real.rpow_mul (by positivity), mul_comm r.toReal α_exp,
          Real.mul_rpow (by positivity) (zpow_pos two_pos _).le, zpow_neg,
          Real.inv_rpow (zpow_pos two_pos _).le, ← Real.rpow_neg (zpow_pos two_pos _).le,
          mul_left_comm, ← Real.rpow_add (zpow_pos two_pos k)]
        congr 2; rw [hα_alt]; field_simp; ring
      set C := (2 * W) ^ (α_exp * r.toReal) + 1; have hC : 0 < C := by positivity
      obtain ⟨m, hm⟩ := exists_int_lt (Real.logb 2 ((2 : ℝ) ^ n / C) / (r.toReal / r₁.toReal))
      refine ⟨m, fun k hk ↦ ?_⟩; by_contra hlt; push Not at hlt
      have hstep : ((2 : ℝ) ^ k) ^ (r.toReal / r₁.toReal) < (2 : ℝ) ^ n / C := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_logb two_pos one_lt_two.ne' (div_pos (zpow_pos two_pos n) hC)]
        exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
          ((lt_div_iff₀ (div_pos hr_pos hr₁_pos)).1 ((Int.cast_lt.2 hlt).trans hm))
      exact ((hb_bound k).trans_lt ((mul_le_mul_of_nonneg_right (lt_add_one _).le
        (Real.rpow_nonneg (zpow_pos two_pos _).le _)).trans_lt
          ((mul_lt_mul_of_pos_left hstep hC).trans_eq (mul_div_cancel₀ _ hC.ne')))).not_ge hk.2.1
    have hSn_disj : ∀ n₁ n₂ : ℤ, n₁ ≠ n₂ → Disjoint (S n₁) (S n₂) := fun n₁ n₂ hne ↦
      Set.disjoint_left.2 fun k h1 h2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h1.2.2.not_ge ((zpow_le_zpow_right₀ one_le_two (by omega)).trans h2.2.1)
        · exact h2.2.2.not_ge ((zpow_le_zpow_right₀ one_le_two (by omega)).trans h1.2.1)
    have hsum_d : ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ s₁.toReal *
        d n ^ (s₁.toReal / r₁.toReal) ≤
        ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ k) ^ s.toReal * M k a ^ (s.toReal / r.toReal) := by
      set T : Set ℤ := {n : ℤ | (S n).Nonempty}
      choose kmin hkmin_mem hkmin_le using fun n : T ↦ Int.exists_least_of_bdd (hS_bdd n.1) n.2
      have hkmin_inj : Function.Injective kmin := fun n₁ n₂ h ↦ by
        by_contra hne
        exact Set.disjoint_left.1 (hSn_disj n₁.1 n₂.1 (Subtype.coe_ne_coe.2 hne))
          (hkmin_mem n₁) (h ▸ hkmin_mem n₂)
      have hterm_le : ∀ n : T, ENNReal.ofReal ((2 : ℝ) ^ n.val) ^ s₁.toReal *
          d n.val ^ (s₁.toReal / r₁.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ kmin n) ^ s.toReal *
            M (kmin n) a ^ (s.toReal / r.toReal) := fun n ↦ by
        set k := kmin n; have hkS : k ∈ S n.val := hkmin_mem n
        have hd_le : d n.val ≤ M k a := measure_mono (Set.iUnion₂_subset fun k' hk' b hb ↦
          (zpow_le_zpow_right₀ one_le_two (hkmin_le n k' hk')).trans hb.left)
        have hMk_pos : 0 < M k a := hkS.left.trans_le (measure_mono fun b hb ↦ hb.left)
        have hMk_fin : M k a ≠ ∞ := (hM_fin k).ne
        have hd_fin : d n.val ≠ ∞ := ne_top_of_le_ne_top hMk_fin hd_le
        have hMpos : 0 < (M k a).toReal := ENNReal.toReal_pos hMk_pos.ne' hMk_fin
        change ENNReal.ofReal ((2 : ℝ) ^ n.val) ^ s₁.toReal * d n.val ^ (s₁.toReal / r₁.toReal) ≤
          ENNReal.ofReal ((2 : ℝ) ^ k) ^ s.toReal * M k a ^ (s.toReal / r.toReal)
        ennreal_to_real at hd_le ⊢
        refine (mul_le_mul (Real.rpow_le_rpow (zpow_pos two_pos _).le hkS.right.left hs₁_pos.le)
          (Real.rpow_le_rpow ENNReal.toReal_nonneg hd_le (by positivity))
          (by positivity) (by positivity)).trans_eq ?_
        dsimp only [b_val]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (zpow_pos two_pos _).le,
          ← Real.rpow_mul hMpos.le, mul_assoc, ← Real.rpow_add hMpos]
        congr 2
        · rw [hθ1_eq, div_mul_cancel₀ _ hs₁_pos.ne']
        · rw [hα_alt, hθ1_eq]; field_simp; ring
      have hsub_eq : ∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ s₁.toReal *
            d n ^ (s₁.toReal / r₁.toReal) =
          ∑' n : T, ENNReal.ofReal ((2 : ℝ) ^ n.1) ^ s₁.toReal *
            d n.1 ^ (s₁.toReal / r₁.toReal) :=
        (tsum_subtype_eq_of_support_subset fun n hn ↦ by
          by_contra hnot
          exact hn (by simp [d, Fset, Set.not_nonempty_iff_eq_empty.1 hnot,
            ENNReal.zero_rpow_of_pos (div_pos hs₁_pos hr₁_pos)])).symm
      exact hsub_eq ▸ (tsum_le_tsum hterm_le).trans (tsum_comp_le_tsum_of_injective hkmin_inj
        fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ k) ^ s.toReal * M k a ^ (s.toReal / r.toReal))
    have hN_le : ∀ n : ℤ, ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ h b} ≤
        ∑' j : ℕ, d (n + (j : ℤ)) := fun n ↦ by
      refine (measure_mono (t := ⋃ j : ℕ, Fset (n + (j : ℤ))) fun b hb ↦ ?_).trans
        (measure_iUnion_le _)
      change ENNReal.ofReal ((2 : ℝ) ^ n) ≤ h b at hb
      have hhb_ne : h b ≠ 0 :=
        ((ENNReal.ofReal_pos.2 (zpow_pos two_pos n)).trans_le hb).ne'
      have hf0 : f b ≠ 0 := fun h0 ↦ hhb_ne (tsum_eq_zero_iff.2 fun k ↦ indicator_of_notMem
        (fun (h1 : (a, b) ∈ E k ∧ _) ↦
          (zpow_pos two_pos k).not_ge (by simpa [f, h0] using h1.1.1)) _)
      set k := kOf (a, b); have hmemE : (a, b) ∈ E k := hkOf_mem (a, b) hf0
      have hEk_pos : 0 < ν {b' | (a, b') ∈ E k} := pos_iff_ne_zero.2 fun h0 ↦ hhb_ne
        (tsum_eq_zero_iff.2 fun j ↦ indicator_of_notMem
          (fun (h1 : (a, b) ∈ E j ∧ _) ↦ h1.2.ne' ((hkOf_eq j (a, b) h1.1).symm ▸ h0)) _)
      rw [hh_eq_of b k hmemE hEk_pos] at hb
      have hbk_pos : 0 < b_val k := mul_pos (Real.rpow_pos_of_pos (zpow_pos two_pos _) _)
        (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hEk_pos.trans_le
          (measure_mono fun b' hb' ↦ hb'.left)).ne' (hM_fin k).ne) _)
      set m : ℤ := Int.floor (Real.logb 2 (b_val k))
      have hnm : n ≤ m := Int.le_floor.mpr ((zpow_two_le_iff hbk_pos).mp (by
        ennreal_to_real at hb; exact hb))
      refine mem_iUnion.2 ⟨(m - n).toNat, ?_⟩
      rw [show n + ((m - n).toNat : ℤ) = m by omega]
      exact mem_biUnion ⟨hEk_pos, zpow_floor_logb_bounds hbk_pos⟩ hmemE
    have hmink : (∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ s₁.toReal *
        ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ h b} ^ (s₁.toReal / r₁.toReal)) ^ s₁.toReal⁻¹ ≤
        2 * (∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ s₁.toReal *
          d n ^ (s₁.toReal / r₁.toReal)) ^ s₁.toReal⁻¹ := by
      have hterm : ∀ n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) *
          ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ h b} ^ r₁.toReal⁻¹ ≤
          ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (n + (j : ℤ))) * d (n + (j : ℤ)) ^ r₁.toReal⁻¹) := fun n ↦
        (mul_le_mul_right ((ENNReal.rpow_le_rpow (hN_le n) (inv_pos.2 hr₁_pos).le).trans
          (rpow_tsum_le_tsum_rpow (inv_pos.2 hr₁_pos) (inv_le_one_of_one_le₀ hr₁_ge1) _))
          _).trans_eq (by
            rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun j ↦ ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (zpow_pos two_pos _).le,
              ← zpow_add₀ two_ne_zero, show -(j : ℤ) + (n + (j : ℤ)) = n by omega])
      have hlhs_rw : ∀ n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ s₁.toReal *
          ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ h b} ^ (s₁.toReal / r₁.toReal) =
          (ENNReal.ofReal ((2 : ℝ) ^ n) *
            ν {b | ENNReal.ofReal ((2 : ℝ) ^ n) ≤ h b} ^ r₁.toReal⁻¹) ^ s₁.toReal := fun n ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs₁_pos.le, ← ENNReal.rpow_mul, inv_mul_eq_div]
      simp_rw [hlhs_rw]
      refine ((ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦
        ENNReal.rpow_le_rpow (hterm n) hs₁_pos.le) (inv_nonneg.2 hs₁_pos.le)).trans
          (tsum_rpow_tsum_le hs₁_ge1 _)).trans_eq ?_
      have hshift : ∀ j : ℕ,
          (∑' n : ℤ, (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℤ))) *
            (ENNReal.ofReal ((2 : ℝ) ^ (n + (j : ℤ))) *
              d (n + (j : ℤ)) ^ r₁.toReal⁻¹)) ^ s₁.toReal) ^ s₁.toReal⁻¹ =
          ((2 : ℝ≥0∞)⁻¹) ^ j * (∑' n : ℤ, ENNReal.ofReal ((2 : ℝ) ^ n) ^ s₁.toReal *
            d n ^ (s₁.toReal / r₁.toReal)) ^ s₁.toReal⁻¹ := fun j ↦ by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs₁_pos.le, ← ENNReal.rpow_mul, inv_mul_eq_div,
          ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hs₁_pos.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hs₁_pos.ne', ENNReal.rpow_one]
        congr 1
        · ennreal_to_real; rw [zpow_neg, zpow_natCast, inv_pow]
        · exact congrArg (· ^ s₁.toReal⁻¹) ((Equiv.addRight (j : ℤ)).tsum_eq
            fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ m) ^ s₁.toReal * d m ^ (s₁.toReal / r₁.toReal))
      simp_rw [hshift, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      congr 1
      rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
        ENNReal.inv_two_add_inv_two.symm, inv_inv]
    have hg1_norm : eLorentzNorm g₁ r₁ s₁ ν ≤
        ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) * eLorentzNorm f r s ν ^ θ₁ := by
      set C₁ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ s₁.toReal * r₁.toReal / s₁.toReal) ^ s₁.toReal⁻¹
      set C₂ : ℝ≥0∞ := ENNReal.ofReal (s.toReal / r.toReal /
        (1 - (2 : ℝ) ^ (-s.toReal))) ^ s₁.toReal⁻¹
      have hup := ENNReal.rpow_le_rpow
        (eLorentzNorm_rpow_le_dyadic_tsum hr₁0 hr₁_top hs₁0 hs₁_top h ν) (inv_nonneg.2 hs₁_pos.le)
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs₁_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hs₁_pos.le)] at hup
      have hlo := ENNReal.rpow_le_rpow
        (dyadic_tsum_le_eLorentzNorm_rpow hr0 hr_top hs0 hs_top (‖f ·‖ₑ) ν)
        (inv_nonneg.2 hs₁_pos.le)
      have hM_eq : ∀ k : ℤ, ν {b | ENNReal.ofReal ((2 : ℝ) ^ k) ≤ ‖f b‖ₑ} = M k a := fun k ↦ by
        congr 1; ext b; simp [f, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
      simp_rw [hM_eq, eLorentzNorm_enorm_self] at hlo
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hs₁_pos.le), ← ENNReal.rpow_mul,
        show s.toReal * s₁.toReal⁻¹ = θ₁ by rw [hθ1_eq, div_eq_mul_inv]] at hlo
      have hchain : eLorentzNorm g₁ r₁ s₁ ν ≤
          (ENNReal.ofReal 2 * C₁ * 2 * C₂) * eLorentzNorm f r s ν ^ θ₁ :=
        (hg1_le_2h.trans (mul_le_mul_right (hup.trans (mul_le_mul_right (hmink.trans
          (mul_le_mul_right ((ENNReal.rpow_le_rpow hsum_d (inv_nonneg.2 hs₁_pos.le)).trans hlo) _))
          _)) _)).trans_eq (by ring)
      refine hchain.trans (mul_le_mul_left ?_ _)
      have h1sub : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-s.toReal) := by
        have h2s := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hs_ge1)
        rw [Real.rpow_neg_one] at h2s; linarith
      have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-s.toReal) := by linarith
      have hC_nn : 0 ≤ lorentzFactorConst r s r₀ s₀ r₁ s₁ := (lorentzFactorConst_pos ..).le
      have : (0 : ℝ) ≤ 2 := by positivity
      have : 0 ≤ (2 : ℝ) ^ s₁.toReal * r₁.toReal / s₁.toReal := by positivity
      have : 0 ≤ s.toReal / r.toReal / (1 - (2 : ℝ) ^ (-s.toReal)) := by positivity
      dsimp only [C₁, C₂]; ennreal_to_real
      have hprod : 2 * ((2 : ℝ) ^ s₁.toReal * r₁.toReal / s₁.toReal) ^ s₁.toReal⁻¹ * 2 *
          (s.toReal / r.toReal / (1 - (2 : ℝ) ^ (-s.toReal))) ^ s₁.toReal⁻¹ =
          8 * (r₁.toReal * s.toReal /
            (r.toReal * s₁.toReal * (1 - (2 : ℝ) ^ (-s.toReal)))) ^ s₁.toReal⁻¹ := by
        rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul two_pos.le, mul_inv_cancel₀ hs₁_pos.ne', Real.rpow_one,
          show ∀ A B : ℝ, 2 * (2 * A) * 2 * B = 8 * (A * B) from fun _ _ ↦ by ring,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 2; field_simp
      rw [hprod]
      have hdiv : r₁.toReal * s.toReal / (r.toReal * s₁.toReal * (1 - (2 : ℝ) ^ (-s.toReal))) ≤
          2 * (r₁.toReal * s.toReal / (r.toReal * s₁.toReal)) := by
        rw [← div_div, div_le_iff₀ h1sub_pos]
        nlinarith only [h1sub, div_pos (mul_pos hr₁_pos hs_pos) (mul_pos hr_pos hs₁_pos)]
      have h2pow : (2 : ℝ) ^ s₁.toReal⁻¹ ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (inv_le_one_of_one_le₀ hs₁_ge1)).trans_eq (Real.rpow_one 2)
      have hstep : 8 * (r₁.toReal * s.toReal /
            (r.toReal * s₁.toReal * (1 - (2 : ℝ) ^ (-s.toReal)))) ^ s₁.toReal⁻¹ ≤
          16 * (r₁.toReal * s.toReal / (r.toReal * s₁.toReal)) ^ (s₁⁻¹).toReal := by
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdiv
          (inv_nonneg.mpr hs₁_pos.le)) (by norm_num)).trans ?_
        rw [Real.mul_rpow two_pos.le (by positivity), ENNReal.toReal_inv]
        nlinarith only [h2pow, Real.rpow_nonneg
          (div_pos (mul_pos hr₁_pos hs_pos) (mul_pos hr_pos hs₁_pos)).le s₁.toReal⁻¹]
      exact hstep.trans (by rw [lorentzFactorConst_def]
                            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    exact (mul_le_mul' (hg0_norm_all a hFa_fin) hg1_norm).trans_eq (by
      rw [mul_left_comm, ← ENNReal.rpow_add_of_nonneg _ _ hθ0_nonneg hθ1_pos.le, hθ_sum,
        ENNReal.rpow_one])
  · intro a hFa_pos hFa_fin
    refine ⟨pos_eLorentzNorm_of_zero_imp hr₀0 hs₀0 hFa_pos fun b hb ↦ by
        rw [hmul_eq (a, b), hb]; simp,
      (hg0_norm_all a hFa_fin).trans_lt (ENNReal.rpow_lt_top_of_nonneg hθ0_nonneg hFa_fin.ne)⟩

/-- **Lozanovskii–Lorist–Nieraeth factorization of Lorentz spaces (jointly measurable product
version).** Given a measure `μ`, a `σ`-finite measure `ν`, `𝕜 ∈ {ℝ, ℂ}`, and exponents
`r, s, r₀, s₀, r₁, s₁ ∈ [1, ∞]` satisfying `r⁻¹ = r₀⁻¹ + r₁⁻¹`, `s⁻¹ = s₀⁻¹ + s₁⁻¹`, and
`(rᵢ = ∞ → sᵢ = ∞)`, every `(μ.prod ν)`-almost everywhere strongly measurable `F : α × β → 𝕜`
factors pointwise as `F = G₀ * G₁` with jointly almost everywhere strongly measurable `G₀ ≥ 0` and
`G₁` such that for `μ`-a.e. `a`:
* `eLorentzNorm (G₀ (a, ·)) r₀ s₀ ν * eLorentzNorm (G₁ (a, ·)) r₁ s₁ ν ≤
   lorentzFactorConst r s r₀ s₀ r₁ s₁ * eLorentzNorm (F (a, ·)) r s ν`, and
* whenever `0 < eLorentzNorm (F (a, ·)) r s ν < ∞`, one has
  `0 < eLorentzNorm (G₀ (a, ·)) r₀ s₀ ν < ∞` and `0 < G₀ (a, b)` for all `b` with `F (a, b) ≠ 0`. -/
theorem exists_aestronglyMeasurable_mul_eLorentzNorm_le [SigmaFinite ν]
    {𝕜 : Type*} [RCLike 𝕜] {r s r₀ s₀ r₁ s₁ : ℝ≥0∞}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hr_sum : r⁻¹ = r₀⁻¹ + r₁⁻¹) (hs_sum : s⁻¹ = s₀⁻¹ + s₁⁻¹)
    (h₀ : r₀ = ∞ → s₀ = ∞) (h₁ : r₁ = ∞ → s₁ = ∞)
    {F : α × β → 𝕜} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    ∃ (G₀ : α × β → ℝ) (G₁ : α × β → 𝕜),
      AEStronglyMeasurable G₀ (μ.prod ν) ∧ AEStronglyMeasurable G₁ (μ.prod ν) ∧
      (∀ z, 0 ≤ G₀ z) ∧ (∀ z, F z = (G₀ z : 𝕜) * G₁ z) ∧
      (∀ᵐ a ∂μ, eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν *
        eLorentzNorm (fun b ↦ G₁ (a, b)) r₁ s₁ ν ≤
          ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) *
            eLorentzNorm (fun b ↦ F (a, b)) r s ν) ∧
      (∀ᵐ a ∂μ, 0 < eLorentzNorm (fun b ↦ F (a, b)) r s ν →
        eLorentzNorm (fun b ↦ F (a, b)) r s ν < ∞ →
        0 < eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν ∧
          eLorentzNorm (fun b ↦ G₀ (a, b)) r₀ s₀ ν < ∞ ∧
          ∀ b, F (a, b) ≠ 0 → 0 < G₀ (a, b)) := by
  classical
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hr₀0 : r₀ ≠ 0 := (zero_lt_one.trans_le hr₀).ne'
  have hs₀0 : s₀ ≠ 0 := (zero_lt_one.trans_le hs₀).ne'
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  have hs₁0 : s₁ ≠ 0 := (zero_lt_one.trans_le hs₁).ne'
  have hC1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
      (by linarith [lorentzFactorConst_ge_sixteen r s r₀ s₀ r₁ s₁])
  have hCpos : 0 < ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) :=
    ENNReal.ofReal_pos.2 (lorentzFactorConst_pos _ _ _ _ _ _)
  set F_rep : α × β → 𝕜 := hF.mk F
  have hF_meas : Measurable F_rep := hF.stronglyMeasurable_mk.measurable
  have hF_ae : F =ᵐ[μ.prod ν] F_rep := hF.ae_eq_mk
  suffices hrep : ∃ (H₀ : α × β → ℝ) (H₁ : α × β → 𝕜),
      Measurable H₀ ∧ Measurable H₁ ∧ (∀ z, 0 ≤ H₀ z) ∧
      (∀ z, F_rep z = (H₀ z : 𝕜) * H₁ z) ∧ (∀ z, F_rep z ≠ 0 → 0 < H₀ z) ∧
      (∀ a, eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν < ∞ →
        eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν * eLorentzNorm (fun b ↦ H₁ (a, b)) r₁ s₁ ν ≤
          ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) *
            eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν) ∧
      (∀ a, 0 < eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν →
        eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν < ∞ →
        0 < eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν ∧
          eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν < ∞) by
    rcases hrep with ⟨H₀, H₁, hH₀, hH₁, hH₀_nn, hH_eq, hH₀_pos, hH_bound, hH_strict⟩
    set G₀ : α × β → ℝ := fun z ↦ if F z = F_rep z then H₀ z else ‖F z‖
    set G₁ : α × β → 𝕜 := fun z ↦
      if F z = F_rep z then H₁ z else if F z = 0 then 0 else ((‖F z‖ : ℝ) : 𝕜)⁻¹ * F z
    have hG₀_ae : H₀ =ᵐ[μ.prod ν] G₀ := hF_ae.mono fun z hz ↦ by simp [G₀, hz]
    have hG₁_ae : H₁ =ᵐ[μ.prod ν] G₁ := hF_ae.mono fun z hz ↦ by simp [G₁, hz]
    refine ⟨G₀, G₁, hH₀.aestronglyMeasurable.congr hG₀_ae, hH₁.aestronglyMeasurable.congr hG₁_ae,
      fun z ↦ by dsimp [G₀]; split_ifs; exacts [hH₀_nn z, norm_nonneg _],
      fun z ↦ by
        dsimp [G₀, G₁]; split_ifs with h1 h2
        · rw [h1, hH_eq]
        · simp [h2]
        · rw [← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h2)),
            one_mul],
      (Measure.ae_ae_of_ae_prod (hF_ae.and (hG₀_ae.and hG₁_ae))).mono fun a ha ↦ ?_,
      (Measure.ae_ae_of_ae_prod (hF_ae.and hG₀_ae)).mono fun a ha ↦ ?_⟩
    · rw [eLorentzNorm_congr_ae (ha.mono fun _ h ↦ h.1),
        eLorentzNorm_congr_ae (ha.mono fun _ h ↦ h.2.1.symm),
        eLorentzNorm_congr_ae (ha.mono fun _ h ↦ h.2.2.symm)]
      by_cases hfin : eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν < ∞
      · exact hH_bound a hfin
      · rw [not_lt, top_le_iff] at hfin; rw [hfin, ENNReal.mul_top hCpos.ne']; exact le_top
    · intro hpos hfin
      rw [eLorentzNorm_congr_ae (ha.mono fun _ h ↦ h.1)] at hpos hfin
      rw [eLorentzNorm_congr_ae (ha.mono fun _ h ↦ h.2.symm)]
      refine ⟨(hH_strict a hpos hfin).1, (hH_strict a hpos hfin).2, fun b hb ↦ ?_⟩
      dsimp [G₀]; split_ifs with h1
      · exact hH₀_pos (a, b) (h1 ▸ hb)
      · exact norm_pos_iff.2 hb
  by_cases hr₀_top : r₀ = ∞
  · subst hr₀_top; obtain rfl : s₀ = ∞ := h₀ rfl
    obtain rfl : r₁ = r := by simpa using hr_sum.symm
    obtain rfl : s₁ = s := by simpa using hs_sum.symm
    refine ⟨fun _ ↦ 1, F_rep, measurable_const, hF_meas, fun _ ↦ zero_le_one,
      fun _ ↦ by simp, fun _ _ ↦ zero_lt_one, fun a _ ↦ ?_, fun a hpos _ ↦ ?_⟩
    · have h1 : eLorentzNorm (fun _ : β ↦ (1 : ℝ)) ∞ ∞ ν ≤ 1 := by
        rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm]
        exact essSup_le_of_ae_le 1 (ae_of_all _ fun _ ↦ by simp)
      exact (mul_le_mul_left h1 _).trans (mul_le_mul_left hC1 _)
    · have hνne : ν ≠ 0 := fun hν0 ↦ by
        rw [hν0, eLorentzNorm_zero_measure] at hpos; exact lt_irrefl _ hpos
      rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_const (1 : ℝ) hνne]
      simp [ENNReal.one_lt_top]
  by_cases hr₁_top : r₁ = ∞
  · subst hr₁_top; obtain rfl : s₁ = ∞ := h₁ rfl
    obtain rfl : r₀ = r := by simpa using hr_sum.symm
    obtain rfl : s₀ = s := by simpa using hs_sum.symm
    set H₀ : α × β → ℝ := fun z ↦ ‖F_rep z‖
    set H₁ : α × β → 𝕜 := fun z ↦ if F_rep z = 0 then 0 else ((‖F_rep z‖ : ℝ) : 𝕜)⁻¹ * F_rep z
    have hH₀_eq : ∀ a, eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν =
        eLorentzNorm (fun b ↦ F_rep (a, b)) r₀ s₀ ν := fun a ↦
      (equimeasurableENorm_iff.2 fun _ ↦ by congr 1; ext b; simp [H₀]).eLorentzNorm_eq r₀ s₀
    have hH₁_le : ∀ a, eLorentzNorm (fun b ↦ H₁ (a, b)) ∞ ∞ ν ≤ 1 := fun a ↦ by
      rw [eLorentzNorm_top_top_eq_eLpNormEssSup, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le 1 (ae_of_all _ fun b ↦ ?_)
      dsimp [H₁]; split_ifs with h0
      · simp
      · rw [← ofReal_norm, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), ENNReal.ofReal_one]
    refine ⟨H₀, H₁, hF_meas.norm,
      Measurable.ite (measurableSet_eq_fun hF_meas measurable_const) measurable_const
        (((RCLike.continuous_ofReal.measurable.comp hF_meas.norm).inv).mul hF_meas),
      fun _ ↦ norm_nonneg _, fun z ↦ mul_ite_inv_mul fun h0 ↦ norm_ne_zero_iff.mpr h0,
      fun _ h ↦ norm_pos_iff.mpr h, fun a _ ↦ by
        rw [hH₀_eq]
        exact ((mul_le_mul_right (hH₁_le a) _).trans_eq (mul_comm _ _)).trans
          (mul_le_mul_left hC1 _),
      fun a hpos hfin ↦ by rw [hH₀_eq]; exact ⟨hpos, hfin⟩⟩
  have hr_top : r ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.inv_top] at hr_sum
    exact hr₀_top (ENNReal.inv_eq_zero.mp (add_eq_zero.mp hr_sum.symm).left)
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr₀_pos : 0 < r₀.toReal := ENNReal.toReal_pos hr₀0 hr₀_top
  have hr₁_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁0 hr₁_top
  have hr_real : r.toReal⁻¹ = r₀.toReal⁻¹ + r₁.toReal⁻¹ := by ennreal_to_real using hr_sum
  -- Helper for the power-split case (`s = ∞` or `α = 0`).
  have hpower : ∀ (θ₀ θ₁ : ℝ), 0 < θ₀ → 0 < θ₁ → θ₀ + θ₁ = 1 →
      (r₀⁻¹).toReal = θ₀ * (r⁻¹).toReal → (r₁⁻¹).toReal = θ₁ * (r⁻¹).toReal →
      ((s = ∞ ∧ s₀ = ∞) ∨ (s ≠ ∞ ∧ s₀ ≠ ∞ ∧ s₀.toReal = s.toReal / θ₀)) →
      ((s = ∞ ∧ s₁ = ∞) ∨ (s ≠ ∞ ∧ s₁ ≠ ∞ ∧ s₁.toReal = s.toReal / θ₁)) →
      ∃ (H₀ : α × β → ℝ) (H₁ : α × β → 𝕜),
        Measurable H₀ ∧ Measurable H₁ ∧ (∀ z, 0 ≤ H₀ z) ∧
        (∀ z, F_rep z = (H₀ z : 𝕜) * H₁ z) ∧ (∀ z, F_rep z ≠ 0 → 0 < H₀ z) ∧
        (∀ a, eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν < ∞ →
          eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν *
            eLorentzNorm (fun b ↦ H₁ (a, b)) r₁ s₁ ν ≤
              ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) *
                eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν) ∧
        (∀ a, 0 < eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν →
          eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν < ∞ →
          0 < eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν ∧
            eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν < ∞) :=
    fun θ₀ θ₁ hθ0 hθ1 hθsum hr0_eq hr1_eq hs0_eq hs1_eq ↦ by
      set H₀ : α × β → ℝ := fun z ↦ ‖F_rep z‖ ^ θ₀
      set H₁ : α × β → 𝕜 := fun z ↦ if F_rep z = 0 then 0 else ((H₀ z : ℝ) : 𝕜)⁻¹ * F_rep z
      have hH₀_meas : Measurable H₀ := hF_meas.norm.pow_const θ₀
      have hH₁_meas : Measurable H₁ :=
        Measurable.ite (measurableSet_eq_fun hF_meas measurable_const) measurable_const
          (((RCLike.continuous_ofReal.measurable.comp hH₀_meas).inv).mul hF_meas)
      have hH₀_norm : ∀ a, eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν =
          eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν ^ θ₀ := fun a ↦ by
        rw [(equimeasurableENorm_iff.2 fun _ ↦ by
          congr 1; ext b; simp only [mem_ofPred_eq, eNorm_eq_self]
          rw [← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ0.le] :
            EquimeasurableENorm (fun b ↦ H₀ (a, b)) ν (fun b ↦ ‖F_rep (a, b)‖ₑ ^ θ₀) ν
          ).eLorentzNorm_eq, eLorentzNorm_rpow_eq hθ0 hr0 hr₀0 hs0 hs₀0 hr0_eq hs0_eq,
          eLorentzNorm_enorm_self]
      have hH₁_norm : ∀ a, eLorentzNorm (fun b ↦ H₁ (a, b)) r₁ s₁ ν =
          eLorentzNorm (fun b ↦ F_rep (a, b)) r s ν ^ θ₁ := fun a ↦ by
        have heq : EquimeasurableENorm (fun b ↦ H₁ (a, b)) ν
            (fun b ↦ ‖F_rep (a, b)‖ₑ ^ θ₁) ν := equimeasurableENorm_iff.2 fun _ ↦ by
          congr 1; ext b; simp only [mem_ofPred_eq, eNorm_eq_self]
          by_cases h0 : F_rep (a, b) = 0
          · simp [H₁, h0, ENNReal.zero_rpow_of_pos hθ1]
          · have hp : 0 < ‖F_rep (a, b)‖ := norm_pos_iff.2 h0
            have hn : ‖H₁ (a, b)‖ = ‖F_rep (a, b)‖ ^ θ₁ := by
              dsimp [H₁, H₀]; rw [ite_eq_right_iff.2 fun h ↦ (h0 h).elim, norm_mul, norm_inv,
                RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos hp _)]
              conv_lhs => arg 2; rw [show ‖F_rep (a, b)‖ = ‖F_rep (a, b)‖ ^ θ₀ * ‖F_rep (a, b)‖ ^ θ₁
                by rw [← Real.rpow_add hp, hθsum, Real.rpow_one]]
              rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hp _).ne', one_mul]
            rw [← ofReal_norm, ← ofReal_norm, hn, ENNReal.ofReal_rpow_of_nonneg hp.le hθ1.le]
        rw [heq.eLorentzNorm_eq, eLorentzNorm_rpow_eq hθ1 hr0 hr₁0 hs0 hs₁0 hr1_eq hs1_eq,
          eLorentzNorm_enorm_self]
      refine ⟨H₀, H₁, hH₀_meas, hH₁_meas, fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _,
        fun z ↦ mul_ite_inv_mul fun h0 ↦
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) _).ne',
        fun z h ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr h) _,
        fun a _ ↦ by
          rw [hH₀_norm, hH₁_norm, ← ENNReal.rpow_add_of_nonneg _ _ hθ0.le hθ1.le, hθsum,
            ENNReal.rpow_one]
          exact le_mul_of_one_le_left' hC1,
        fun a hpos hfin ↦ by
          rw [hH₀_norm]
          exact ⟨ENNReal.rpow_pos_of_nonneg hpos hθ0.le,
            ENNReal.rpow_lt_top_of_nonneg hθ0.le hfin.ne⟩⟩
  -- Case 3: `s = ∞`
  by_cases hs_top : s = ∞
  · subst hs_top
    have hs_inv0 : s₀⁻¹ + s₁⁻¹ = 0 := by simpa using hs_sum.symm
    set θ₀ : ℝ := r.toReal / r₀.toReal; set θ₁ : ℝ := r.toReal / r₁.toReal
    have hθsum : θ₀ + θ₁ = 1 := by
      dsimp [θ₀, θ₁]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hr_real, mul_inv_cancel₀ hr_pos.ne']
    exact hpower θ₀ θ₁ (div_pos hr_pos hr₀_pos) (div_pos hr_pos hr₁_pos) hθsum
      (by dsimp [θ₀]; ennreal_to_real; field_simp)
      (by dsimp [θ₁]; ennreal_to_real; field_simp)
      (Or.inl ⟨rfl, ENNReal.inv_eq_zero.mp (add_eq_zero.mp hs_inv0).left⟩)
      (Or.inl ⟨rfl, ENNReal.inv_eq_zero.mp (add_eq_zero.mp hs_inv0).right⟩)
  -- Case 4: `r, s, r₀, r₁ < ∞`. Split by sign of `α = r₀⁻¹ - (s / s₀) r⁻¹`.
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  have hs_real : s.toReal⁻¹ = s₀.toReal⁻¹ + s₁.toReal⁻¹ := by ennreal_to_real using hs_sum
  set α_exp : ℝ := r₀.toReal⁻¹ - (s.toReal * s₀.toReal⁻¹) * r.toReal⁻¹
  rcases lt_trichotomy 0 α_exp with hα_pos | hα_zero | hα_neg
  · exact exists_factor_pos_alpha hr hs hr₀ hs₀ hr₁ hs₁ hr_top hs_top hr₀_top hr₁_top
      hr_sum hs_sum hα_pos hF_meas
  · set θ₀ : ℝ := s.toReal * s₀.toReal⁻¹; set θ₁ : ℝ := s.toReal * s₁.toReal⁻¹
    have hθsum : θ₀ + θ₁ = 1 := by
      dsimp [θ₀, θ₁]; rw [← mul_add, ← hs_real, mul_inv_cancel₀ hs_pos.ne']
    have hr0_eq : (r₀⁻¹).toReal = θ₀ * (r⁻¹).toReal := by
      dsimp [α_exp, θ₀] at hα_zero ⊢; ennreal_to_real; linarith
    have hr1_eq : (r₁⁻¹).toReal = θ₁ * (r⁻¹).toReal := by
      have : (θ₀ + θ₁) * r.toReal⁻¹ = r.toReal⁻¹ := by rw [hθsum, one_mul]
      ennreal_to_real at hr0_eq ⊢; linarith [hr_real]
    have hθ0_pos : 0 < θ₀ := by
      ennreal_to_real at hr0_eq; nlinarith only [hr0_eq, inv_pos.mpr hr₀_pos, inv_pos.mpr hr_pos]
    have hθ1_pos : 0 < θ₁ := by
      ennreal_to_real at hr1_eq; nlinarith only [hr1_eq, inv_pos.mpr hr₁_pos, inv_pos.mpr hr_pos]
    have hs₀_top : s₀ ≠ ∞ := fun h ↦ by simp [θ₀, h] at hθ0_pos
    have hs₁_top : s₁ ≠ ∞ := fun h ↦ by simp [θ₁, h] at hθ1_pos
    exact hpower θ₀ θ₁ hθ0_pos hθ1_pos hθsum hr0_eq hr1_eq
      (Or.inr ⟨hs_top, hs₀_top, by dsimp [θ₀]; field_simp [(ENNReal.toReal_pos hs₀0 hs₀_top).ne']⟩)
      (Or.inr ⟨hs_top, hs₁_top, by dsimp [θ₁]; field_simp [(ENNReal.toReal_pos hs₁0 hs₁_top).ne']⟩)
  · have hα_swap : 0 < r₁.toReal⁻¹ - (s.toReal * s₁.toReal⁻¹) * r.toReal⁻¹ := by
      have h1 : (s.toReal * s₀.toReal⁻¹) * r.toReal⁻¹ +
          (s.toReal * s₁.toReal⁻¹) * r.toReal⁻¹ = r.toReal⁻¹ := by
        rw [← add_mul, ← mul_add, ← hs_real, mul_inv_cancel₀ hs_pos.ne', one_mul]
      dsimp [α_exp] at hα_neg; linarith [hr_real]
    obtain ⟨K₀, K₁, hK₀, hK₁, _, hK_eq, _, hK_bound, hK_strict⟩ :=
      exists_factor_pos_alpha (ν := ν) hr hs hr₁ hs₁ hr₀ hs₀ hr_top hs_top hr₁_top
        hr₀_top (by rw [add_comm]; exact hr_sum) (by rw [add_comm]; exact hs_sum) hα_swap hF_meas
    set H₀ : α × β → ℝ := fun z ↦ ‖K₁ z‖
    set H₁ : α × β → 𝕜 := fun z ↦
      if K₁ z = 0 then 0 else ((‖K₁ z‖ : ℝ) : 𝕜)⁻¹ * K₁ z * (K₀ z : 𝕜)
    have hH₀_eq : ∀ a, eLorentzNorm (fun b ↦ H₀ (a, b)) r₀ s₀ ν =
        eLorentzNorm (fun b ↦ K₁ (a, b)) r₀ s₀ ν := fun a ↦
      (equimeasurableENorm_iff.2 fun _ ↦ by congr 1; ext b; simp [H₀]).eLorentzNorm_eq r₀ s₀
    have hH₁_eq : ∀ a, eLorentzNorm (fun b ↦ H₁ (a, b)) r₁ s₁ ν ≤
        eLorentzNorm (fun b ↦ K₀ (a, b)) r₁ s₁ ν := fun a ↦
      eLorentzNorm_mono_ae (ae_of_all _ fun b ↦ by
        dsimp [H₁]; split_ifs with h0
        · simp
        · rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), one_mul,
            RCLike.norm_ofReal, Real.norm_eq_abs]) r₁ s₁
    refine ⟨H₀, H₁, hK₁.norm,
      Measurable.ite (measurableSet_eq_fun hK₁ measurable_const) measurable_const
        ((((RCLike.continuous_ofReal.measurable.comp hK₁.norm).inv).mul hK₁).mul
          (RCLike.continuous_ofReal.measurable.comp hK₀)),
      fun _ ↦ norm_nonneg _,
      fun z ↦ by
        dsimp [H₀, H₁]; split_ifs with h0
        · rw [hK_eq z, h0, mul_zero, mul_zero]
        · rw [← mul_assoc, ← mul_assoc,
            mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)),
            one_mul, mul_comm, ← hK_eq z],
      fun z hz ↦ norm_pos_iff.2 fun h0 ↦ hz (by rw [hK_eq z, h0, mul_zero]),
      fun a hfin ↦ by
        rw [hH₀_eq, mul_comm, lorentzFactorConst_symm]
        exact (mul_le_mul_left (hH₁_eq a) _).trans (hK_bound a hfin),
      fun a hpos hfin ↦ by
        rw [hH₀_eq]
        exact ⟨pos_eLorentzNorm_of_zero_imp hr₀0 hs₀0 hpos fun b hb ↦ by simp [hK_eq (a, b), hb],
          lt_top_of_mul_le_ofReal_mul (hK_strict a hpos hfin).left hfin (hK_bound a hfin)⟩⟩

/-- **Single-space Lozanovskii–Lorist–Nieraeth factorization of Lorentz spaces.** Every
`f ∈ L^{r, s}(ν; 𝕜)` on a `σ`-finite measure space `(β, ν)` factors pointwise as `f = g₀ * g₁` with
`g₀ ∈ L^{r₀, s₀}(ν; ℝ)`, `g₀ ≥ 0`, `g₁ ∈ L^{r₁, s₁}(ν; 𝕜)`, and
`eLorentzNorm g₀ r₀ s₀ ν * eLorentzNorm g₁ r₁ s₁ ν ≤ lorentzFactorConst r s r₀ s₀ r₁ s₁ *
eLorentzNorm f r s ν`. -/
theorem exists_memLorentz_mul_eq [SigmaFinite ν] {𝕜 : Type*} [RCLike 𝕜]
    {r s r₀ s₀ r₁ s₁ : ℝ≥0∞}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hr_sum : r⁻¹ = r₀⁻¹ + r₁⁻¹) (hs_sum : s⁻¹ = s₀⁻¹ + s₁⁻¹)
    (h₀ : r₀ = ∞ → s₀ = ∞) (h₁ : r₁ = ∞ → s₁ = ∞)
    {f : β → 𝕜} (hf : MemLorentz f r s ν) :
    ∃ (g₀ : β → ℝ) (g₁ : β → 𝕜),
      MemLorentz g₀ r₀ s₀ ν ∧ MemLorentz g₁ r₁ s₁ ν ∧
      (∀ b, 0 ≤ g₀ b) ∧ (∀ b, f b = (g₀ b : 𝕜) * g₁ b) ∧
      eLorentzNorm g₀ r₀ s₀ ν * eLorentzNorm g₁ r₁ s₁ ν ≤
        ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) * eLorentzNorm f r s ν := by
  have hfm : AEStronglyMeasurable f ν := (memLorentz_iff.1 hf).1
  have hfn : eLorentzNorm f r s ν < ∞ := (memLorentz_iff.1 hf).2
  by_cases hf0 : eLorentzNorm f r s ν = 0
  · have hfae : f =ᵐ[ν] 0 := ae_eq_zero_of_eLorentzNorm_eq_zero
      (zero_lt_one.trans_le hr).ne' (zero_lt_one.trans_le hs).ne' hf0
    set g₀ : β → ℝ := fun b ↦ ‖f b‖
    set g₁ : β → 𝕜 := fun b ↦ if f b = 0 then 0 else ((‖f b‖ : ℝ) : 𝕜)⁻¹ * f b
    have hg0_ae : g₀ =ᵐ[ν] 0 := hfae.mono fun b hb ↦ by simp [g₀, hb]
    have hg1_ae : g₁ =ᵐ[ν] 0 := hfae.mono fun b hb ↦ by simp [g₁, hb]
    have hg0_0 : eLorentzNorm g₀ r₀ s₀ ν = 0 := by
      rw [eLorentzNorm_congr_ae hg0_ae, eLorentzNorm_zero]
    have hg1_0 : eLorentzNorm g₁ r₁ s₁ ν = 0 := by
      rw [eLorentzNorm_congr_ae hg1_ae, eLorentzNorm_zero]
    refine ⟨g₀, g₁, memLorentz_iff.mpr
        ⟨aestronglyMeasurable_zero.congr hg0_ae.symm, by simp [hg0_0]⟩,
      memLorentz_iff.mpr ⟨aestronglyMeasurable_zero.congr hg1_ae.symm, by simp [hg1_0]⟩,
      fun _ ↦ norm_nonneg _, fun b ↦ mul_ite_inv_mul fun h0 ↦ norm_ne_zero_iff.mpr h0,
      by simp [hg0_0]⟩
  · obtain ⟨G₀, G₁, hG₀, hG₁, hG₀_nn, hmul, hbound, hstrict⟩ :=
      exists_aestronglyMeasurable_mul_eLorentzNorm_le (μ := Measure.dirac ()) (ν := ν)
        hr hs hr₀ hs₀ hr₁ hs₁ hr_sum hs_sum h₀ h₁
        (hfm.comp_measurePreserving (measurePreserving_snd (μ := Measure.dirac ()) (ν := ν)))
    have hbound' := (ae_dirac_iff (by trivial)).1 hbound
    have hstrict' := (ae_dirac_iff (by trivial)).1 hstrict (pos_iff_ne_zero.2 hf0) hfn
    have hG₀_ae : ∀ᵐ b ∂ν, G₀ ((), b) = hG₀.mk G₀ ((), b) :=
      (ae_dirac_iff (p := fun a ↦ ∀ᵐ b ∂ν, G₀ (a, b) = hG₀.mk G₀ (a, b)) (by trivial)).1
        (Measure.ae_ae_of_ae_prod hG₀.ae_eq_mk)
    have hG₁_ae : ∀ᵐ b ∂ν, G₁ ((), b) = hG₁.mk G₁ ((), b) :=
      (ae_dirac_iff (p := fun a ↦ ∀ᵐ b ∂ν, G₁ (a, b) = hG₁.mk G₁ (a, b)) (by trivial)).1
        (Measure.ae_ae_of_ae_prod hG₁.ae_eq_mk)
    have hG1_fin := lt_top_of_mul_le_ofReal_mul hstrict'.left hfn hbound'
    exact ⟨fun b ↦ G₀ ((), b), fun b ↦ G₁ ((), b),
      memLorentz_iff.2 ⟨(hG₀.stronglyMeasurable_mk.comp_measurable
        (measurable_prodMk_left (x := ()))).aestronglyMeasurable.congr
        (hG₀_ae.mono fun _ h ↦ h.symm), hstrict'.2.1⟩,
      memLorentz_iff.2 ⟨(hG₁.stronglyMeasurable_mk.comp_measurable
        (measurable_prodMk_left (x := ()))).aestronglyMeasurable.congr
        (hG₁_ae.mono fun _ h ↦ h.symm), hG1_fin⟩,
      fun b ↦ hG₀_nn ((), b), fun b ↦ hmul ((), b), hbound'⟩

/-- **Nonnegative real single-space Lorentz factorization.** If `f ∈ L^{r, s}(ν; ℝ)` is nonnegative,
both factors `g₀ ∈ L^{r₀, s₀}(ν; ℝ)` and `g₁ ∈ L^{r₁, s₁}(ν; ℝ)` can be chosen nonnegative with
`g₀ b > 0` whenever `f b > 0`. -/
theorem exists_memLorentz_real_nonneg_mul_eq [SigmaFinite ν]
    {r s r₀ s₀ r₁ s₁ : ℝ≥0∞}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hr_sum : r⁻¹ = r₀⁻¹ + r₁⁻¹) (hs_sum : s⁻¹ = s₀⁻¹ + s₁⁻¹)
    (h₀ : r₀ = ∞ → s₀ = ∞) (h₁ : r₁ = ∞ → s₁ = ∞)
    {f : β → ℝ} (hf : MemLorentz f r s ν) (hf_nn : ∀ b, 0 ≤ f b) :
    ∃ (g₀ g₁ : β → ℝ),
      MemLorentz g₀ r₀ s₀ ν ∧ MemLorentz g₁ r₁ s₁ ν ∧
      (∀ b, 0 ≤ g₀ b) ∧ (∀ b, 0 ≤ g₁ b) ∧
      (∀ b, 0 < f b → 0 < g₀ b) ∧ (∀ b, f b = g₀ b * g₁ b) ∧
      eLorentzNorm g₀ r₀ s₀ ν * eLorentzNorm g₁ r₁ s₁ ν ≤
        ENNReal.ofReal (lorentzFactorConst r s r₀ s₀ r₁ s₁) * eLorentzNorm f r s ν := by
  obtain ⟨g₀, g₁, hg₀, hg₁, hg₀_nn, hmul, hbound⟩ :=
    exists_memLorentz_mul_eq hr hs hr₀ hs₀ hr₁ hs₁ hr_sum hs_sum h₀ h₁ hf
  have hnorm_eq : eLorentzNorm (fun b ↦ |g₁ b|) r₁ s₁ ν = eLorentzNorm g₁ r₁ s₁ ν :=
    (equimeasurableENorm_iff.2 fun _ ↦ by congr 1; ext b; simp).eLorentzNorm_eq r₁ s₁
  refine ⟨g₀, fun b ↦ |g₁ b|, hg₀, memLorentz_iff.2 ⟨(memLorentz_iff.1 hg₁).1.norm,
    by rw [hnorm_eq]; exact (memLorentz_iff.1 hg₁).2⟩,
    hg₀_nn, fun _ ↦ abs_nonneg _, fun b hfb ↦ ?_, fun b ↦ ?_, by rw [hnorm_eq]; exact hbound⟩
  · by_contra hle; push Not at hle
    linarith [show f b = 0 by simpa [le_antisymm hle (hg₀_nn b)] using hmul b]
  · simpa [abs_of_nonneg (hf_nn b), abs_mul, abs_of_nonneg (hg₀_nn b)] using congrArg abs (hmul b)

/-- Non-vacuity witness: the unit-interval indicator in `L^{2, 2}(volume)` admits a nontrivial
Lozanovskii–Lorist–Nieraeth factorization into `L^{4, ∞}(volume)` and `L^{4, 2}(volume)`. -/
theorem exists_nontrivial_lorentz_factorization_witness :
    ∃ (g₀ g₁ : ℝ → ℝ),
      MemLorentz g₀ 4 ∞ volume ∧ MemLorentz g₁ 4 2 volume ∧
      (∀ x, 0 ≤ g₀ x) ∧ (∀ x, 0 ≤ g₁ x) ∧
      (∀ x, (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x = g₀ x * g₁ x) ∧
      0 < eLorentzNorm g₀ 4 ∞ volume ∧ 0 < eLorentzNorm g₁ 4 2 volume := by
  set f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hf_val : eLorentzNorm f 2 2 volume = 1 := by
    rw [eLorentzNorm_indicator _ _ two_ne_zero ENNReal.ofNat_ne_top two_ne_zero
      ENNReal.ofNat_ne_top volume, Real.volume_Ioo]; norm_num
  have hf_mem : MemLorentz f 2 2 volume :=
    memLorentz_iff.2 ⟨aestronglyMeasurable_const.indicator measurableSet_Ioo, by simp [hf_val]⟩
  have h4inv : (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := by ennreal_to_real; norm_num
  obtain ⟨g₀, g₁, hg₀, hg₁, hg₀_nn, hg₁_nn, _, hmul, _⟩ :=
    exists_memLorentz_real_nonneg_mul_eq (r := 2) (s := 2) (r₀ := 4) (s₀ := ∞) (r₁ := 4) (s₁ := 2)
      (by norm_num) (by norm_num) (by norm_num) le_top (by norm_num) (by norm_num)
      h4inv (by simp) (fun h ↦ by simp at h) (fun h ↦ by simp at h) hf_mem
      (fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hf_pos : 0 < eLorentzNorm f 2 2 volume := by rw [hf_val]; exact zero_lt_one
  exact ⟨g₀, g₁, hg₀, hg₁, hg₀_nn, hg₁_nn, hmul,
    pos_eLorentzNorm_of_zero_imp (by norm_num) ENNReal.top_ne_zero hf_pos
      fun x hx ↦ by rw [hmul x, hx, zero_mul],
    pos_eLorentzNorm_of_zero_imp (by norm_num) two_ne_zero hf_pos
      fun x hx ↦ by rw [hmul x, hx, mul_zero]⟩

end LorentzFactorization

end MeasureTheory
