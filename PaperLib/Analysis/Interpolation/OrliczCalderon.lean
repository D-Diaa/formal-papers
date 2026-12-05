module

public import PaperLib.MeasureTheory.Function.NFunction

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# Calderón–Lozanovskii Orlicz Interpolation and Complementary Norming

Geometric-inverse interpolation of Krasnosel'skii–Rutickii $N$-functions (`interpNFunction`),
Calderón–Lozanovskii domination on Luxemburg seminorms (`eLuxemburgNorm_interpNFunction_le_two_mul`,
`SatisfiesOrliczYoungDomination`), Krasnosel'skii–Rutickii complementary inverse duality, and exact
constant-`1` simple-function Orlicz norming on σ-finite measure spaces.

## Main declarations

* `MeasureTheory.IsNFunction.pos_nFunctionInv`,
  `MeasureTheory.IsNFunction.concaveOn_nFunctionInv`, `MeasureTheory.IsNFunction.const_mul`,
  `MeasureTheory.IsNFunction.add`, `MeasureTheory.isNFunction_rpow`,
  `MeasureTheory.nFunctionInv_rpow`.
* `MeasureTheory.interpNFunctionInv`, `MeasureTheory.interpNFunction`,
  `MeasureTheory.IsNFunction.isNFunction_interpNFunction`,
  `MeasureTheory.IsNFunction.nFunctionInv_interpNFunction`, `MeasureTheory.interpNFunction_rpow`,
  `MeasureTheory.hasDerivWithinAt_interpNFunction_zero`.
* `MeasureTheory.IsNFunction.interpNFunction_rpow_mul_le_max`,
  `MeasureTheory.IsNFunction.interpNFunction_rpow_mul_le_add`,
  `MeasureTheory.SatisfiesOrliczYoungDomination`,
  `MeasureTheory.IsNFunction.satisfiesOrliczYoungDomination_self`,
  `MeasureTheory.satisfiesOrliczYoungDomination_rpow`,
  `MeasureTheory.eLuxemburgNorm_interpNFunction_le_two_mul`,
  `MeasureTheory.luxemburgNorm_interpNFunction_le_two_mul`,
  `MeasureTheory.eLuxemburgNorm_interpNFunction_le_of_domination`.
* `MeasureTheory.IsNFunction.le_nFunctionInv_mul_nComplement`,
  `MeasureTheory.IsNFunction.nFunctionInv_mul_nComplement_le`,
  `MeasureTheory.IsNFunction.interpNFunction_nComplement_le`,
  `MeasureTheory.IsNFunction.eLuxemburgNorm_interpNFunction_nComplement_le`,
  `MeasureTheory.IsNFunction.eLuxemburgNorm_le_of_forall_enorm_integral_mul_le`.
-/

public noncomputable section

open Filter Set Topology Complex
open scoped ENNReal NNReal

namespace MeasureTheory

section InterpNFunction

/-- Strict positivity of `nFunctionInv Φ u` for `u > 0` and an $N$-function `Φ`. -/
theorem IsNFunction.pos_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {u : ℝ} (hu : 0 < u) :
    0 < nFunctionInv Φ u := by
  simpa [nFunctionInv_zero] using hΦ.strictMonoOn_nFunctionInv (mem_Ici.2 le_rfl) hu.le hu

/-- Concavity of `nFunctionInv Φ` on `[0, ∞)` for every $N$-function `Φ`. -/
theorem IsNFunction.concaveOn_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    ConcaveOn ℝ (Ici 0) (nFunctionInv Φ) := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hc := hΦ.convexOn.2 (mem_univ (nFunctionInv Φ u)) (mem_univ (nFunctionInv Φ v)) ha hb hab
  simp only [smul_eq_mul, hΦ.apply_nFunctionInv hu, hΦ.apply_nFunctionInv hv] at hc
  have hle := hΦ.strictMonoOn_nFunctionInv.monotoneOn (hΦ.nonneg _)
    (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)) hc
  rwa [hΦ.nFunctionInv_apply,
    abs_of_nonneg (add_nonneg (mul_nonneg ha (hΦ.nFunctionInv_nonneg u))
      (mul_nonneg hb (hΦ.nFunctionInv_nonneg v)))] at hle

/-- Positive scalar multiples of an $N$-function are $N$-functions. -/
theorem IsNFunction.const_mul {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {c : ℝ} (hc : 0 < c) :
    IsNFunction (fun t ↦ c * Φ t) :=
  isNFunction_iff.2 ⟨fun t ↦ by simp [hΦ.map_neg], hΦ.convexOn.smul hc.le,
    fun t ↦ by rw [mul_eq_zero, or_iff_right hc.ne', hΦ.eq_zero_iff],
    by simpa [mul_div_assoc] using hΦ.tendsto_div_nhdsWithin_zero.const_mul c,
    by simpa [mul_div_assoc] using hΦ.tendsto_div_atTop.const_mul_atTop hc⟩

/-- Sum of two $N$-functions is an $N$-function. -/
theorem IsNFunction.add {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁) :
    IsNFunction (fun t ↦ Φ₀ t + Φ₁ t) :=
  isNFunction_iff.2 ⟨fun t ↦ by simp [hΦ₀.map_neg, hΦ₁.map_neg], hΦ₀.convexOn.add hΦ₁.convexOn,
    fun t ↦ ⟨fun h ↦ hΦ₀.eq_zero_iff.1 (le_antisymm (by linarith [hΦ₁.nonneg t]) (hΦ₀.nonneg t)),
      fun h ↦ by simp [h, hΦ₀.map_zero, hΦ₁.map_zero]⟩,
    by simpa [add_div] using hΦ₀.tendsto_div_nhdsWithin_zero.add hΦ₁.tendsto_div_nhdsWithin_zero,
    tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only; rw [add_div]; linarith [div_nonneg (hΦ₁.nonneg t) ht.le]) hΦ₀.tendsto_div_atTop⟩

/-- For every `p > 1`, the pure power `t ↦ |t| ^ p` is an $N$-function. -/
theorem isNFunction_rpow {p : ℝ} (hp : 1 < p) : IsNFunction (fun t : ℝ ↦ |t| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa [mul_div_cancel₀ _ hp0.ne'] using (isNFunction_rpow_div hp).const_mul hp0

/-- Exact inverse of `t ↦ |t| ^ p` (`p > 1`): `nFunctionInv (|·|^p) u = u ^ (1 / p)` (`u ≥ 0`). -/
theorem nFunctionInv_rpow {p : ℝ} (hp : 1 < p) {u : ℝ} (hu : 0 ≤ u) :
    nFunctionInv (fun t : ℝ ↦ |t| ^ p) u = u ^ (1 / p) := by
  have h := (isNFunction_rpow hp).nFunctionInv_apply (u ^ (1 / p))
  rwa [abs_of_nonneg (Real.rpow_nonneg hu _), ← Real.rpow_mul hu,
    one_div_mul_cancel (zero_lt_one.trans hp).ne', Real.rpow_one] at h

/-- Geometric-inverse profile `(nFunctionInv Φ₀ u)^(1-θ) * (nFunctionInv Φ₁ u)^θ` (`u > 0`),
extended by `0` on `(-∞, 0]`. -/
def interpNFunctionInv (Φ₀ Φ₁ : ℝ → ℝ) (θ u : ℝ) : ℝ :=
  if 0 < u then (nFunctionInv Φ₀ u) ^ (1 - θ) * (nFunctionInv Φ₁ u) ^ θ else 0

theorem interpNFunctionInv_def (Φ₀ Φ₁ : ℝ → ℝ) (θ u : ℝ) :
    interpNFunctionInv Φ₀ Φ₁ θ u =
      if 0 < u then (nFunctionInv Φ₀ u) ^ (1 - θ) * (nFunctionInv Φ₁ u) ^ θ else 0 := by rfl

theorem interpNFunctionInv_of_nonpos (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    interpNFunctionInv Φ₀ Φ₁ θ u = 0 := ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hu)

@[simp, grind =]
theorem interpNFunctionInv_zero (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ) :
    interpNFunctionInv Φ₀ Φ₁ θ 0 = 0 := interpNFunctionInv_of_nonpos Φ₀ Φ₁ θ le_rfl

theorem interpNFunctionInv_of_pos (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    interpNFunctionInv Φ₀ Φ₁ θ u =
      (nFunctionInv Φ₀ u) ^ (1 - θ) * (nFunctionInv Φ₁ u) ^ θ :=
  ite_eq_left_iff.2 fun h ↦ absurd hu h

@[simp]
theorem interpNFunctionInv_zero_theta (Φ₀ Φ₁ : ℝ → ℝ) (u : ℝ) :
    interpNFunctionInv Φ₀ Φ₁ 0 u = nFunctionInv Φ₀ u := by
  by_cases hu : 0 < u
  · simp [interpNFunctionInv_of_pos, hu]
  · rw [interpNFunctionInv_of_nonpos _ _ _ (not_lt.1 hu), nFunctionInv_of_nonpos _ (not_lt.1 hu)]

@[simp]
theorem interpNFunctionInv_one_theta (Φ₀ Φ₁ : ℝ → ℝ) (u : ℝ) :
    interpNFunctionInv Φ₀ Φ₁ 1 u = nFunctionInv Φ₁ u := by
  by_cases hu : 0 < u
  · simp [interpNFunctionInv_of_pos, hu]
  · rw [interpNFunctionInv_of_nonpos _ _ _ (not_lt.1 hu), nFunctionInv_of_nonpos _ (not_lt.1 hu)]

theorem IsNFunction.interpNFunctionInv_diag {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (θ u : ℝ) :
    interpNFunctionInv Φ Φ θ u = nFunctionInv Φ u := by
  by_cases hu : 0 < u
  · rw [interpNFunctionInv_of_pos _ _ _ hu, ← Real.rpow_add (hΦ.pos_nFunctionInv hu),
      sub_add_cancel, Real.rpow_one]
  · rw [interpNFunctionInv_of_nonpos _ _ _ (not_lt.1 hu), nFunctionInv_of_nonpos _ (not_lt.1 hu)]

theorem interpNFunctionInv_rpow {p₀ p₁ θ u : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    interpNFunctionInv (fun t ↦ |t| ^ p₀) (fun t ↦ |t| ^ p₁) θ u =
      u ^ ((1 - θ) / p₀ + θ / p₁) := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hexp : 0 < (1 - θ) / p₀ + θ / p₁ := (eq_or_lt_of_le hθ.1).elim
    (fun h ↦ by simp [← h, hp₀0])
    (fun h ↦ by linarith [div_nonneg (sub_nonneg.2 hθ.2) hp₀0.le, div_pos h hp₁0])
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [interpNFunctionInv_zero, Real.zero_rpow hexp.ne']
  · rw [interpNFunctionInv_of_pos _ _ _ hu_pos, nFunctionInv_rpow hp₀ hu_pos.le,
      nFunctionInv_rpow hp₁ hu_pos.le, ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le,
      ← Real.rpow_add hu_pos, one_div_mul_eq_div, one_div_mul_eq_div]

theorem IsNFunction.interpNFunctionInv_nonneg {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) (θ u : ℝ) : 0 ≤ interpNFunctionInv Φ₀ Φ₁ θ u := by
  rw [interpNFunctionInv_def]; split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (hΦ₀.nFunctionInv_nonneg u) _)
      (Real.rpow_nonneg (hΦ₁.nFunctionInv_nonneg u) _)
  · exact le_rfl

theorem IsNFunction.interpNFunctionInv_pos {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) (θ : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < interpNFunctionInv Φ₀ Φ₁ θ u := by
  rw [interpNFunctionInv_of_pos _ _ _ hu]
  exact mul_pos (Real.rpow_pos_of_pos (hΦ₀.pos_nFunctionInv hu) _)
    (Real.rpow_pos_of_pos (hΦ₁.pos_nFunctionInv hu) _)

private lemma weighted_geom_add_le {θ a b A₀ B₀ A₁ B₁ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁) :
    a * (A₀ ^ (1 - θ) * A₁ ^ θ) + b * (B₀ ^ (1 - θ) * B₁ ^ θ) ≤
      (a * A₀ + b * B₀) ^ (1 - θ) * (a * A₁ + b * B₁) ^ θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2; have hθ0 : 0 < θ := hθ.1
  set X := a * A₀ + b * B₀; set Y := a * A₁ + b * B₁
  have hXnn : 0 ≤ X := by positivity
  have hYnn : 0 ≤ Y := by positivity
  have hzero : ∀ {c u v : ℝ}, (c * u = 0 ∨ c * v = 0) → c * (u ^ (1 - θ) * v ^ θ) = 0 := by
    intro c u v h; rcases h with h | h <;> rcases mul_eq_zero.1 h with rfl | rfl <;>
      simp [Real.zero_rpow h1θ.ne', Real.zero_rpow hθ0.ne']
  rcases eq_or_lt_of_le hXnn with hX0 | hX_pos
  · rw [hzero (Or.inl (by nlinarith [mul_nonneg ha hA₀, mul_nonneg hb hB₀])),
      hzero (Or.inl (by nlinarith [mul_nonneg ha hA₀, mul_nonneg hb hB₀])), add_zero]
    positivity
  rcases eq_or_lt_of_le hYnn with hY0 | hY_pos
  · rw [hzero (Or.inr (by nlinarith [mul_nonneg ha hA₁, mul_nonneg hb hB₁])),
      hzero (Or.inr (by nlinarith [mul_nonneg ha hA₁, mul_nonneg hb hB₁])), add_zero]
    positivity
  have hterm : ∀ {c u v : ℝ}, 0 ≤ c → 0 ≤ u → 0 ≤ v →
      c * (u ^ (1 - θ) * v ^ θ) / (X ^ (1 - θ) * Y ^ θ) ≤
        (1 - θ) * (c * u / X) + θ * (c * v / Y) := fun {c u v} hc hu hv ↦ by
    have hAM := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
      (by positivity : 0 ≤ c * u / X) (by positivity : 0 ≤ c * v / Y) (sub_add_cancel 1 θ)
    have hc_pow : c ^ (1 - θ) * c ^ θ = c := (eq_or_lt_of_le hc).elim
      (fun h ↦ by simp [← h, Real.zero_rpow h1θ.ne'])
      (fun h ↦ by rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one])
    refine (?_ : _ = _).trans_le hAM
    rw [Real.div_rpow (by positivity) hX_pos.le, Real.div_rpow (by positivity) hY_pos.le,
      Real.mul_rpow hc hu, Real.mul_rpow hc hv, div_mul_div_comm]
    congr 1; linear_combination -(u ^ (1 - θ) * v ^ θ) * hc_pow
  refine (div_le_one (mul_pos (Real.rpow_pos_of_pos hX_pos _) (Real.rpow_pos_of_pos hY_pos _))).1 ?_
  rw [add_div]
  calc _ ≤ ((1 - θ) * (a * A₀ / X) + θ * (a * A₁ / Y)) +
            ((1 - θ) * (b * B₀ / X) + θ * (b * B₁ / Y)) :=
          add_le_add (hterm ha hA₀ hA₁) (hterm hb hB₀ hB₁)
    _ = (1 - θ) * (X / X) + θ * (Y / Y) := by dsimp [X, Y]; ring
    _ = 1 := by rw [div_self hX_pos.ne', div_self hY_pos.ne']; ring

/-- **Concavity of `interpNFunctionInv Φ₀ Φ₁ θ`** on `[0, ∞)` for `θ ∈ [0, 1]`. -/
theorem IsNFunction.concaveOn_interpNFunctionInv {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Ici 0) (interpNFunctionInv Φ₀ Φ₁ θ) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · rw [show interpNFunctionInv Φ₀ Φ₁ 0 = nFunctionInv Φ₀ from
      funext (interpNFunctionInv_zero_theta Φ₀ Φ₁)]; exact hΦ₀.concaveOn_nFunctionInv
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · rw [show interpNFunctionInv Φ₀ Φ₁ 1 = nFunctionInv Φ₁ from
      funext (interpNFunctionInv_one_theta Φ₀ Φ₁)]; exact hΦ₁.concaveOn_nFunctionInv
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have heval : ∀ {w : ℝ}, 0 ≤ w →
      interpNFunctionInv Φ₀ Φ₁ θ w = (nFunctionInv Φ₀ w) ^ (1 - θ) * (nFunctionInv Φ₁ w) ^ θ :=
    fun hw ↦ (eq_or_lt_of_le hw).elim
      (fun h ↦ by simp [← h, Real.zero_rpow h1θ.ne']) (interpNFunctionInv_of_pos Φ₀ Φ₁ θ)
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [heval hu, heval hv, heval (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))]
  have hc0 := hΦ₀.concaveOn_nFunctionInv.2 hu hv ha hb hab
  have hc1 := hΦ₁.concaveOn_nFunctionInv.2 hu hv ha hb hab
  simp only [smul_eq_mul] at hc0 hc1
  exact (weighted_geom_add_le ⟨hθ0, hθ1⟩ ha hb (hΦ₀.nFunctionInv_nonneg u)
    (hΦ₀.nFunctionInv_nonneg v) (hΦ₁.nFunctionInv_nonneg u) (hΦ₁.nFunctionInv_nonneg v)).trans
    (mul_le_mul (Real.rpow_le_rpow (add_nonneg (mul_nonneg ha (hΦ₀.nFunctionInv_nonneg u))
      (mul_nonneg hb (hΦ₀.nFunctionInv_nonneg v))) hc0 h1θ.le)
      (Real.rpow_le_rpow (add_nonneg (mul_nonneg ha (hΦ₁.nFunctionInv_nonneg u))
        (mul_nonneg hb (hΦ₁.nFunctionInv_nonneg v))) hc1 hθ0.le)
      (Real.rpow_nonneg (add_nonneg (mul_nonneg ha (hΦ₁.nFunctionInv_nonneg u))
        (mul_nonneg hb (hΦ₁.nFunctionInv_nonneg v))) _)
      (Real.rpow_nonneg (hΦ₀.nFunctionInv_nonneg _) _))

/-- Strict monotonicity of `interpNFunctionInv Φ₀ Φ₁ θ` on `[0, ∞)`. -/
theorem IsNFunction.strictMonoOn_interpNFunctionInv {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (interpNFunctionInv Φ₀ Φ₁ θ) (Ici 0) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · rw [show interpNFunctionInv Φ₀ Φ₁ 0 = nFunctionInv Φ₀ from
      funext (interpNFunctionInv_zero_theta Φ₀ Φ₁)]; exact hΦ₀.strictMonoOn_nFunctionInv
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · rw [show interpNFunctionInv Φ₀ Φ₁ 1 = nFunctionInv Φ₁ from
      funext (interpNFunctionInv_one_theta Φ₀ Φ₁)]; exact hΦ₁.strictMonoOn_nFunctionInv
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [interpNFunctionInv_zero]; exact hΦ₀.interpNFunctionInv_pos hΦ₁ θ huv
  · rw [interpNFunctionInv_of_pos _ _ _ hu_pos, interpNFunctionInv_of_pos _ _ _ (hu_pos.trans huv)]
    exact mul_lt_mul''
      (Real.rpow_lt_rpow (hΦ₀.nFunctionInv_nonneg u) (hΦ₀.strictMonoOn_nFunctionInv hu hv huv)
        (sub_pos.2 hθ1))
      (Real.rpow_lt_rpow (hΦ₁.nFunctionInv_nonneg u) (hΦ₁.strictMonoOn_nFunctionInv hu hv huv) hθ0)
      (Real.rpow_nonneg (hΦ₀.nFunctionInv_nonneg u) _)
      (Real.rpow_nonneg (hΦ₁.nFunctionInv_nonneg u) _)

/-- Global continuity of `interpNFunctionInv Φ₀ Φ₁ θ` on `ℝ` for `θ ∈ [0, 1]`. -/
@[fun_prop]
theorem IsNFunction.continuous_interpNFunctionInv {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Continuous (interpNFunctionInv Φ₀ Φ₁ θ) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · rw [show interpNFunctionInv Φ₀ Φ₁ 0 = nFunctionInv Φ₀ from
      funext (interpNFunctionInv_zero_theta Φ₀ Φ₁)]; exact hΦ₀.continuous_nFunctionInv
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · rw [show interpNFunctionInv Φ₀ Φ₁ 1 = nFunctionInv Φ₁ from
      funext (interpNFunctionInv_one_theta Φ₀ Φ₁)]; exact hΦ₁.continuous_nFunctionInv
  rw [show interpNFunctionInv Φ₀ Φ₁ θ =
      fun u ↦ (nFunctionInv Φ₀ u) ^ (1 - θ) * (nFunctionInv Φ₁ u) ^ θ from funext fun u ↦ by
    by_cases hu : 0 < u
    · exact interpNFunctionInv_of_pos Φ₀ Φ₁ θ hu
    · rw [interpNFunctionInv_of_nonpos _ _ _ (not_lt.1 hu), nFunctionInv_of_nonpos _ (not_lt.1 hu),
        Real.zero_rpow (sub_pos.2 hθ1).ne', zero_mul]]
  exact (hΦ₀.continuous_nFunctionInv.rpow_const fun _ ↦ Or.inr (sub_pos.2 hθ1).le).mul
    (hΦ₁.continuous_nFunctionInv.rpow_const fun _ ↦ Or.inr hθ0.le)

private lemma min_le_geom_mean {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by
  have hm : 0 < min a b := lt_min ha hb
  calc min a b = (min a b) ^ (1 - θ) * (min a b) ^ θ := by
        rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
    _ ≤ a ^ (1 - θ) * b ^ θ := mul_le_mul
        (Real.rpow_le_rpow hm.le (min_le_left _ _) (sub_nonneg.2 hθ.2))
        (Real.rpow_le_rpow hm.le (min_le_right _ _) hθ.1)
        (Real.rpow_nonneg hm.le _) (by positivity)

private lemma tendsto_min_atTop {l : Filter ℝ} {f g : ℝ → ℝ} (hf : Tendsto f l atTop)
    (hg : Tendsto g l atTop) : Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  Filter.tendsto_atTop.2 fun M ↦ ((Filter.tendsto_atTop.1 hf M).and
    (Filter.tendsto_atTop.1 hg M)).mono fun _ h ↦ le_min h.1 h.2

/-- Coercivity of `interpNFunctionInv Φ₀ Φ₁ θ` at `+∞`. -/
theorem IsNFunction.tendsto_interpNFunctionInv_atTop {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Tendsto (interpNFunctionInv Φ₀ Φ₁ θ) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
    rw [interpNFunctionInv_of_pos _ _ _ hu]
    exact min_le_geom_mean (hΦ₀.pos_nFunctionInv hu) (hΦ₁.pos_nFunctionInv hu) hθ)
    (tendsto_min_atTop hΦ₀.tendsto_nFunctionInv_atTop hΦ₁.tendsto_nFunctionInv_atTop)

/-- Surjectivity of `interpNFunctionInv Φ₀ Φ₁ θ` from `[0, ∞)` onto `[0, ∞)`. -/
theorem IsNFunction.surjOn_interpNFunctionInv_Ici {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    SurjOn (interpNFunctionInv Φ₀ Φ₁ θ) (Ici 0) (Ici 0) :=
  show Ici 0 ⊆ interpNFunctionInv Φ₀ Φ₁ θ '' Ici 0 by
    simpa [interpNFunctionInv_zero] using intermediate_value_Ici (a := (0 : ℝ))
      (hΦ₀.continuous_interpNFunctionInv hΦ₁ hθ).continuousOn
      (hΦ₀.tendsto_interpNFunctionInv_atTop hΦ₁ hθ)

/-- The **geometric-inverse interpolated $N$-function** `interpNFunction Φ₀ Φ₁ θ`,
defined as the right-inverse on `[0, ∞)` of `interpNFunctionInv Φ₀ Φ₁ θ`, extended evenly to `ℝ`. -/
def interpNFunction (Φ₀ Φ₁ : ℝ → ℝ) (θ t : ℝ) : ℝ :=
  if 0 < |t| then sInf {u : ℝ | 0 ≤ u ∧ |t| ≤ interpNFunctionInv Φ₀ Φ₁ θ u} else 0

theorem interpNFunction_def (Φ₀ Φ₁ : ℝ → ℝ) (θ t : ℝ) :
    interpNFunction Φ₀ Φ₁ θ t =
      if 0 < |t| then sInf {u : ℝ | 0 ≤ u ∧ |t| ≤ interpNFunctionInv Φ₀ Φ₁ θ u} else 0 := by rfl

@[simp, grind =]
theorem interpNFunction_zero (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ) : interpNFunction Φ₀ Φ₁ θ 0 = 0 := by
  simp [interpNFunction_def]

@[simp, grind =]
theorem interpNFunction_neg (Φ₀ Φ₁ : ℝ → ℝ) (θ t : ℝ) :
    interpNFunction Φ₀ Φ₁ θ (-t) = interpNFunction Φ₀ Φ₁ θ t := by simp [interpNFunction_def]

@[simp, grind =]
theorem interpNFunction_abs (Φ₀ Φ₁ : ℝ → ℝ) (θ t : ℝ) :
    interpNFunction Φ₀ Φ₁ θ |t| = interpNFunction Φ₀ Φ₁ θ t := by simp [interpNFunction_def]

theorem interpNFunction_nonneg (Φ₀ Φ₁ : ℝ → ℝ) (θ t : ℝ) : 0 ≤ interpNFunction Φ₀ Φ₁ θ t := by
  rw [interpNFunction_def]; split_ifs
  · exact Real.sInf_nonneg fun _ hu ↦ hu.1
  · exact le_rfl

/-- Right-inverse identity: `interpNFunctionInv Φ₀ Φ₁ θ (interpNFunction Φ₀ Φ₁ θ t) = |t|`. -/
theorem IsNFunction.interpNFunctionInv_interpNFunction {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    interpNFunctionInv Φ₀ Φ₁ θ (interpNFunction Φ₀ Φ₁ θ t) = |t| := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  have ht_pos : 0 < |t| := abs_pos.2 ht
  obtain ⟨u₀, hu₀, hval⟩ := hΦ₀.surjOn_interpNFunctionInv_Ici hΦ₁ hθ ht_pos.le
  suffices interpNFunction Φ₀ Φ₁ θ t = u₀ by rw [this, hval]
  rw [interpNFunction_def, ite_eq_left_iff.2 fun h ↦ (h ht_pos).elim]
  refine le_antisymm (csInf_le ⟨0, fun _ hu ↦ hu.1⟩ ⟨hu₀, hval.ge⟩)
    (le_csInf ⟨u₀, hu₀, hval.ge⟩ fun u hu ↦ ?_)
  by_contra hlt; push Not at hlt
  linarith [hΦ₀.strictMonoOn_interpNFunctionInv hΦ₁ hθ hu.1 hu₀ hlt, hu.2]

/-- Left-inverse identity: `interpNFunction Φ₀ Φ₁ θ (interpNFunctionInv Φ₀ Φ₁ θ u) = u`. -/
theorem IsNFunction.interpNFunction_interpNFunctionInv {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : 0 ≤ u) :
    interpNFunction Φ₀ Φ₁ θ (interpNFunctionInv Φ₀ Φ₁ θ u) = u :=
  (hΦ₀.strictMonoOn_interpNFunctionInv hΦ₁ hθ).injOn
    (interpNFunction_nonneg Φ₀ Φ₁ θ _) hu <| by
      rw [hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ,
        abs_of_nonneg (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ u)]

theorem IsNFunction.interpNFunction_zero_theta {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) (t : ℝ) : interpNFunction Φ₀ Φ₁ 0 t = Φ₀ t := by
  have h := hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ (left_mem_Icc.2 zero_le_one) (hΦ₀.nonneg t)
  rwa [interpNFunctionInv_zero_theta, hΦ₀.nFunctionInv_apply, interpNFunction_abs] at h

theorem IsNFunction.interpNFunction_one_theta {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) (t : ℝ) : interpNFunction Φ₀ Φ₁ 1 t = Φ₁ t := by
  have h := hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ (right_mem_Icc.2 zero_le_one) (hΦ₁.nonneg t)
  rwa [interpNFunctionInv_one_theta, hΦ₁.nFunctionInv_apply, interpNFunction_abs] at h

theorem IsNFunction.interpNFunction_diag {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) : interpNFunction Φ Φ θ t = Φ t := by
  have h := hΦ.interpNFunction_interpNFunctionInv hΦ hθ (hΦ.nonneg t)
  rwa [hΦ.interpNFunctionInv_diag, hΦ.nFunctionInv_apply, interpNFunction_abs] at h

/-- Power specialization: `interpNFunction (|·|^p₀) (|·|^p₁) θ t = |t| ^ ((1-θ)/p₀ + θ/p₁)⁻¹`. -/
theorem interpNFunction_rpow {p₀ p₁ θ : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    interpNFunction (fun s ↦ |s| ^ p₀) (fun s ↦ |s| ^ p₁) θ t =
      |t| ^ ((1 - θ) / p₀ + θ / p₁)⁻¹ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hexp : 0 < (1 - θ) / p₀ + θ / p₁ := (eq_or_lt_of_le hθ.1).elim
    (fun h ↦ by simp [← h, hp₀0])
    (fun h ↦ by linarith [div_nonneg (sub_nonneg.2 hθ.2) hp₀0.le, div_pos h hp₁0])
  have h := (isNFunction_rpow hp₀).interpNFunction_interpNFunctionInv (isNFunction_rpow hp₁) hθ
    (Real.rpow_nonneg (abs_nonneg t) ((1 - θ) / p₀ + θ / p₁)⁻¹)
  rwa [interpNFunctionInv_rpow hp₀ hp₁ hθ (Real.rpow_nonneg (abs_nonneg t) _),
    ← Real.rpow_mul (abs_nonneg t), inv_mul_cancel₀ hexp.ne', Real.rpow_one,
    interpNFunction_abs] at h

private lemma IsNFunction.tendsto_nFunctionInv_div_nhdsWithin_zero {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) : Tendsto (fun u ↦ nFunctionInv Φ u / u) (𝓝[>] 0) atTop := by
  have ht0 : Tendsto (nFunctionInv Φ) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hΦ.continuous_nFunctionInv.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    simpa [nFunctionInv_zero] using ht
  have hinv : Tendsto (fun u ↦ Φ (nFunctionInv Φ u) / nFunctionInv Φ u) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hΦ.tendsto_div_nhdsWithin_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
          (eventually_nhdsWithin_of_forall fun _ hu ↦ hΦ.pos_nFunctionInv hu)))
      (eventually_nhdsWithin_of_forall fun u hu ↦ by
        rw [hΦ.apply_nFunctionInv hu.le]; exact div_pos hu (hΦ.pos_nFunctionInv hu))
  exact (tendsto_inv_nhdsGT_zero.comp hinv).congr'
    (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ by
      simp [hΦ.apply_nFunctionInv hu.le, inv_div])

private lemma IsNFunction.tendsto_nFunctionInv_div_atTop {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (fun u ↦ nFunctionInv Φ u / u) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (hΦ.tendsto_div_atTop.comp hΦ.tendsto_nFunctionInv_atTop)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by simp [hΦ.apply_nFunctionInv hu.le, inv_div])

/-- **Main stability theorem**: for any two $N$-functions `Φ₀, Φ₁` and any `θ ∈ [0, 1]`, the
geometric-inverse interpolated profile `interpNFunction Φ₀ Φ₁ θ` is an $N$-function. -/
theorem IsNFunction.isNFunction_interpNFunction {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsNFunction (interpNFunction Φ₀ Φ₁ θ) := by
  have hΦ_mono : StrictMonoOn (interpNFunction Φ₀ Φ₁ θ) (Ici 0) := fun x hx y hy hxy ↦ by
    by_contra hge; push Not at hge
    have hle := (hΦ₀.strictMonoOn_interpNFunctionInv hΦ₁ hθ).monotoneOn
      (interpNFunction_nonneg Φ₀ Φ₁ θ y) (interpNFunction_nonneg Φ₀ Φ₁ θ x) hge
    rw [hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ,
      hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ, abs_of_nonneg hx, abs_of_nonneg hy] at hle
    linarith
  have hΦ_eq0 : ∀ t, interpNFunction Φ₀ Φ₁ θ t = 0 ↔ t = 0 := fun t ↦
    ⟨fun h ↦ by
        have h1 := hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ t
        rw [h, interpNFunctionInv_zero] at h1; exact abs_eq_zero.1 h1.symm,
      fun h ↦ by rw [h, interpNFunction_zero]⟩
  have hΦ_conv : ConvexOn ℝ univ (interpNFunction Φ₀ Φ₁ θ) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hc := (hΦ₀.concaveOn_interpNFunctionInv hΦ₁ hθ).2
      (interpNFunction_nonneg Φ₀ Φ₁ θ x) (interpNFunction_nonneg Φ₀ Φ₁ θ y) ha hb hab
    simp only [smul_eq_mul, hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ] at hc
    have hcomb := hΦ_mono.monotoneOn (abs_nonneg _)
      (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ _) (htri.trans hc)
    rwa [interpNFunction_abs, hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hθ
      (add_nonneg (mul_nonneg ha (interpNFunction_nonneg ..))
        (mul_nonneg hb (interpNFunction_nonneg ..)))] at hcomb
  have hΦ_tend0 : Tendsto (interpNFunction Φ₀ Φ₁ θ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [interpNFunction_zero] using
        ((continuousOn_univ.1 (hΦ_conv.continuousOn isOpen_univ)).continuousAt (x := 0)).tendsto
          |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ lt_of_le_of_ne (interpNFunction_nonneg ..)
        (Ne.symm (mt (hΦ_eq0 _).1 ht.ne')))
  have hΦ_tendTop : Tendsto (interpNFunction Φ₀ Φ₁ θ) atTop atTop :=
    Filter.tendsto_atTop.2 fun M ↦ eventually_atTop.2 ⟨interpNFunctionInv Φ₀ Φ₁ θ (max M 0),
      fun t ht ↦ by
        have hle := hΦ_mono.monotoneOn (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ _)
          (le_trans (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ _) ht) ht
        rw [hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hθ (le_max_right M 0)] at hle
        exact le_trans (le_max_left M 0) hle⟩
  have hφ_div : ∀ {u : ℝ}, 0 < u → interpNFunctionInv Φ₀ Φ₁ θ u / u =
      (nFunctionInv Φ₀ u / u) ^ (1 - θ) * (nFunctionInv Φ₁ u / u) ^ θ := fun {u} hu ↦ by
    rw [interpNFunctionInv_of_pos _ _ _ hu, Real.div_rpow (hΦ₀.nFunctionInv_nonneg u) hu.le,
      Real.div_rpow (hΦ₁.nFunctionInv_nonneg u) hu.le, div_mul_div_comm, ← Real.rpow_add hu,
      sub_add_cancel, Real.rpow_one]
  have hφ_div_top : Tendsto (fun u ↦ interpNFunctionInv Φ₀ Φ₁ θ u / u) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ by
      dsimp only; rw [hφ_div hu]
      exact min_le_geom_mean (div_pos (hΦ₀.pos_nFunctionInv hu) hu)
        (div_pos (hΦ₁.pos_nFunctionInv hu) hu) hθ)
      (tendsto_min_atTop hΦ₀.tendsto_nFunctionInv_div_nhdsWithin_zero
        hΦ₁.tendsto_nFunctionInv_div_nhdsWithin_zero)
  have hφ_div_zero : Tendsto (fun u ↦ interpNFunctionInv Φ₀ Φ₁ θ u / u) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (squeeze_zero'
      (g := fun u ↦ max (nFunctionInv Φ₀ u / u) (nFunctionInv Φ₁ u / u))
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦
        div_nonneg (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ u) hu.le)
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
        rw [hφ_div hu]
        set M := max (nFunctionInv Φ₀ u / u) (nFunctionInv Φ₁ u / u)
        have hM : 0 < M := lt_max_of_lt_left (div_pos (hΦ₀.pos_nFunctionInv hu) hu)
        calc (nFunctionInv Φ₀ u / u) ^ (1 - θ) * (nFunctionInv Φ₁ u / u) ^ θ
            ≤ M ^ (1 - θ) * M ^ θ := mul_le_mul
                (Real.rpow_le_rpow (div_nonneg (hΦ₀.nFunctionInv_nonneg u) hu.le)
                  (le_max_left _ _) (sub_nonneg.2 hθ.2))
                (Real.rpow_le_rpow (div_nonneg (hΦ₁.nFunctionInv_nonneg u) hu.le)
                  (le_max_right _ _) hθ.1)
                (Real.rpow_nonneg (div_nonneg (hΦ₁.nFunctionInv_nonneg u) hu.le) _) (by positivity)
          _ = M := by rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one])
      (by simpa using hΦ₀.tendsto_nFunctionInv_div_atTop.max hΦ₁.tendsto_nFunctionInv_div_atTop))
      ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦
        div_pos (hΦ₀.interpNFunctionInv_pos hΦ₁ θ hu) hu)
  exact isNFunction_iff.2 ⟨interpNFunction_neg Φ₀ Φ₁ θ, hΦ_conv, hΦ_eq0,
    (tendsto_inv_atTop_zero.comp (hφ_div_top.comp hΦ_tend0)).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        simp [hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ t, abs_of_pos ht, inv_div]),
    (tendsto_inv_nhdsGT_zero.comp (hφ_div_zero.comp hΦ_tendTop)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        simp [hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hθ t, abs_of_pos ht, inv_div])⟩

/-- Exact identification of the inverse of `interpNFunction Φ₀ Φ₁ θ`. -/
theorem IsNFunction.nFunctionInv_interpNFunction {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    nFunctionInv (interpNFunction Φ₀ Φ₁ θ) u = interpNFunctionInv Φ₀ Φ₁ θ u := by
  by_cases hu : 0 ≤ u
  · have h := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).nFunctionInv_apply
      (interpNFunctionInv Φ₀ Φ₁ θ u)
    rwa [hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hθ hu,
      abs_of_nonneg (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ u)] at h
  · rw [nFunctionInv_of_nonpos _ (not_le.1 hu).le,
      interpNFunctionInv_of_nonpos _ _ _ (not_le.1 hu).le]

private lemma continuous_interpNFunctionInv_param {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {u : ℝ} (hu : 0 ≤ u) :
    Continuous (fun s : ℝ ↦ interpNFunctionInv Φ₀ Φ₁ s u) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  · rw [show (fun s : ℝ ↦ interpNFunctionInv Φ₀ Φ₁ s u) =
      fun s ↦ (nFunctionInv Φ₀ u) ^ (1 - s) * (nFunctionInv Φ₁ u) ^ s from
      funext fun s ↦ interpNFunctionInv_of_pos Φ₀ Φ₁ s hu_pos]
    exact (Continuous.rpow continuous_const (by fun_prop) fun _ ↦
      Or.inl (hΦ₀.pos_nFunctionInv hu_pos).ne').mul
      (Continuous.rpow continuous_const continuous_id fun _ ↦
        Or.inl (hΦ₁.pos_nFunctionInv hu_pos).ne')

/-- **Time-derivative of the interpolated $N$-function at `θ = 0`**: for any two $N$-functions
`Φ₀, Φ₁`, if `Φ₀` has derivative `d` at `x > 0` (with no differentiability required of `Φ₁`), then
`s ↦ interpNFunction Φ₀ Φ₁ s x` has right-derivative `x * d * Real.log (x / nFunctionInv Φ₁ (Φ₀ x))`
at `0` within `[0, 1]`. -/
theorem hasDerivWithinAt_interpNFunction_zero {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {x d : ℝ} (hx : 0 < x) (hderiv : HasDerivAt Φ₀ d x) :
    HasDerivWithinAt (fun s ↦ interpNFunction Φ₀ Φ₁ s x)
      (x * d * Real.log (x / nFunctionInv Φ₁ (Φ₀ x))) (Icc (0 : ℝ) 1) 0 := by
  set u : ℝ → ℝ := fun s ↦ interpNFunction Φ₀ Φ₁ s x
  have hu0 : u 0 = Φ₀ x := hΦ₀.interpNFunction_zero_theta hΦ₁ x
  have hΦ₀x_pos : 0 < Φ₀ x := hΦ₀.pos_of_ne_zero hx.ne'
  have hu_tend : Tendsto u (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (Φ₀ x)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    set uhi := Φ₀ x + ε; set ulo := max 0 (Φ₀ x - ε)
    have huhi_nn : 0 ≤ uhi := add_nonneg hΦ₀x_pos.le hε.le
    have hulo_nn : 0 ≤ ulo := le_max_left 0 (Φ₀ x - ε)
    have huhi_gt : x < nFunctionInv Φ₀ uhi := by
      have h := hΦ₀.strictMonoOn_nFunctionInv hΦ₀x_pos.le huhi_nn (lt_add_of_pos_right _ hε)
      rwa [hΦ₀.nFunctionInv_apply, abs_of_pos hx] at h
    have hulo_lt : nFunctionInv Φ₀ ulo < x := by
      have h := hΦ₀.strictMonoOn_nFunctionInv hulo_nn hΦ₀x_pos.le
        (max_lt hΦ₀x_pos (by linarith))
      rwa [hΦ₀.nFunctionInv_apply, abs_of_pos hx] at h
    have hhi_ev := (continuous_interpNFunctionInv_param hΦ₀ hΦ₁ huhi_nn).continuousAt.tendsto
      |>.eventually (Ioi_mem_nhds (by rwa [interpNFunctionInv_zero_theta]))
    have hlo_ev := (continuous_interpNFunctionInv_param hΦ₀ hΦ₁ hulo_nn).continuousAt.tendsto
      |>.eventually (Iio_mem_nhds (by rwa [interpNFunctionInv_zero_theta]))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hhi_ev.and hlo_ev)
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    obtain ⟨hhi, hlo⟩ := hball hdist; have hNs := hΦ₀.isNFunction_interpNFunction hΦ₁ hs
    have hlt_hi := hNs.strictMonoOn_Ici hx.le (hΦ₀.interpNFunctionInv_nonneg hΦ₁ s uhi) hhi
    rw [hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hs huhi_nn] at hlt_hi
    have hgt_lo := hNs.strictMonoOn_Ici (hΦ₀.interpNFunctionInv_nonneg hΦ₁ s ulo) hx.le hlo
    rw [hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hs hulo_nn] at hgt_lo
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (Φ₀ x - ε)], by linarith⟩
  set g : ℝ → ℝ := fun s ↦ Real.log (nFunctionInv Φ₀ (u s))
  have hg0 : g 0 = Real.log x := by simp [g, hu0, hΦ₀.nFunctionInv_apply, abs_of_pos hx]
  have hφ₀_ne : nFunctionInv Φ₀ (Φ₀ x) ≠ 0 := by
    rw [hΦ₀.nFunctionInv_apply, abs_of_pos hx]; exact hx.ne'
  have hφ₁_pos : 0 < nFunctionInv Φ₁ (Φ₀ x) := hΦ₁.pos_nFunctionInv hΦ₀x_pos
  have hu_tend' : Tendsto u (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (Φ₀ x)) :=
    hu_tend.mono_left (nhdsWithin_mono 0 (sdiff_subset (t := {(0 : ℝ)})))
  have hg_deriv : HasDerivWithinAt g (Real.log (x / nFunctionInv Φ₁ (Φ₀ x))) (Icc (0 : ℝ) 1) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h0 : Tendsto (fun s ↦ Real.log (nFunctionInv Φ₀ (u s)))
        (𝓝[Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (Real.log x)) := by
      have ht := ((Real.continuousAt_log hφ₀_ne).comp
        hΦ₀.continuous_nFunctionInv.continuousAt).tendsto.comp hu_tend'
      simpa [Function.comp_def, hΦ₀.nFunctionInv_apply, abs_of_pos hx] using ht
    have h1 := ((Real.continuousAt_log hφ₁_pos.ne').comp
      hΦ₁.continuous_nFunctionInv.continuousAt).tendsto.comp hu_tend'
    refine (show Tendsto (fun s ↦ Real.log (nFunctionInv Φ₀ (u s)) -
        Real.log (nFunctionInv Φ₁ (u s))) (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
        (𝓝 (Real.log (x / nFunctionInv Φ₁ (Φ₀ x)))) by
      simpa [Real.log_div hx.ne' hφ₁_pos.ne'] using h0.sub h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hus_pos : 0 < u s := (hΦ₀.isNFunction_interpNFunction hΦ₁ hs.1).pos_of_ne_zero hx.ne'
    have hφ0 := hΦ₀.pos_nFunctionInv hus_pos; have hφ1 := hΦ₁.pos_nFunctionInv hus_pos
    have heq := hΦ₀.interpNFunctionInv_interpNFunction hΦ₁ hs.1 x
    rw [interpNFunctionInv_of_pos _ _ _ hus_pos, abs_of_pos hx] at heq
    have hlog := congrArg Real.log heq
    rw [Real.log_mul (Real.rpow_pos_of_pos hφ0 _).ne' (Real.rpow_pos_of_pos hφ1 _).ne',
      Real.log_rpow hφ0, Real.log_rpow hφ1] at hlog
    rw [slope_def_field, sub_zero, hg0, eq_div_iff hs.2]; dsimp only [g]; linarith
  have hcomp : HasDerivWithinAt (fun s ↦ Φ₀ (Real.exp (g s)))
      (x * d * Real.log (x / nFunctionInv Φ₁ (Φ₀ x))) (Icc (0 : ℝ) 1) 0 := by
    have h := (show HasDerivAt Φ₀ d (Real.exp (g 0)) by
      rwa [hg0, Real.exp_log hx]).comp_hasDerivWithinAt
      0 ((Real.hasDerivAt_exp (g 0)).comp_hasDerivWithinAt 0 hg_deriv)
    rwa [hg0, Real.exp_log hx, show d * (x * Real.log (x / nFunctionInv Φ₁ (Φ₀ x))) =
      x * d * Real.log (x / nFunctionInv Φ₁ (Φ₀ x)) by ring] at h
  refine hcomp.congr (fun s hs ↦ ?_) (by rw [hg0, Real.exp_log hx, hu0])
  have hus_pos : 0 < u s := (hΦ₀.isNFunction_interpNFunction hΦ₁ hs).pos_of_ne_zero hx.ne'
  rw [Real.exp_log (hΦ₀.pos_nFunctionInv hus_pos), hΦ₀.apply_nFunctionInv hus_pos.le]

end InterpNFunction

section CalderonLozanovskii

/-- **Pointwise Calderón–Lozanovskii maximum inequality**:
`interpNFunction Φ₀ Φ₁ θ (a ^ (1 - θ) * b ^ θ) ≤ max (Φ₀ a) (Φ₁ b)` for `a, b ≥ 0`, `θ ∈ [0, 1]`. -/
theorem IsNFunction.interpNFunction_rpow_mul_le_max {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ a b : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interpNFunction Φ₀ Φ₁ θ (a ^ (1 - θ) * b ^ θ) ≤ max (Φ₀ a) (Φ₁ b) := by
  set U := max (Φ₀ a) (Φ₁ b); have hU : 0 ≤ U := le_max_of_le_left (hΦ₀.nonneg a)
  rcases eq_or_lt_of_le hU with hU0 | hU_pos
  · rw [hΦ₀.eq_zero_iff.1 (le_antisymm ((le_max_left _ _).trans hU0.symm.le) (hΦ₀.nonneg a)),
      hΦ₁.eq_zero_iff.1 (le_antisymm ((le_max_right _ _).trans hU0.symm.le) (hΦ₁.nonneg b))]
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · simp [← hU0]
    · simp [← hU0, Real.zero_rpow hθ0.ne']
  have ha_le : a ≤ nFunctionInv Φ₀ U := by
    have h := hΦ₀.strictMonoOn_nFunctionInv.monotoneOn (hΦ₀.nonneg a) hU (le_max_left _ _)
    rwa [hΦ₀.nFunctionInv_apply, abs_of_nonneg ha] at h
  have hb_le : b ≤ nFunctionInv Φ₁ U := by
    have h := hΦ₁.strictMonoOn_nFunctionInv.monotoneOn (hΦ₁.nonneg b) hU (le_max_right _ _)
    rwa [hΦ₁.nFunctionInv_apply, abs_of_nonneg hb] at h
  have hle := (hΦ₀.isNFunction_interpNFunction hΦ₁ hθ).strictMonoOn_Ici.monotoneOn
    (mem_Ici.2 (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)))
    (hΦ₀.interpNFunctionInv_nonneg hΦ₁ θ U) <| by
      rw [interpNFunctionInv_of_pos _ _ _ hU_pos]
      exact mul_le_mul (Real.rpow_le_rpow ha ha_le (sub_nonneg.2 hθ.2))
        (Real.rpow_le_rpow hb hb_le hθ.1) (Real.rpow_nonneg hb _)
        (Real.rpow_nonneg (hΦ₀.nFunctionInv_nonneg U) _)
  rwa [hΦ₀.interpNFunction_interpNFunctionInv hΦ₁ hθ hU] at hle

/-- **Pointwise Calderón–Lozanovskii sum inequality**. -/
theorem IsNFunction.interpNFunction_rpow_mul_le_add {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ a b : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    interpNFunction Φ₀ Φ₁ θ (a ^ (1 - θ) * b ^ θ) ≤ Φ₀ a + Φ₁ b :=
  (hΦ₀.interpNFunction_rpow_mul_le_max hΦ₁ hθ ha hb).trans
    (max_le (le_add_of_nonneg_right (hΦ₁.nonneg b)) (le_add_of_nonneg_left (hΦ₀.nonneg a)))

/-- Constant-`1` pointwise Young–Hölder domination for a pair `(Φ₀, Φ₁)` at `θ`. -/
def SatisfiesOrliczYoungDomination (Φ₀ Φ₁ : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∃ w ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    interpNFunction Φ₀ Φ₁ θ (a ^ (1 - θ) * b ^ θ) ≤ w * Φ₀ a + (1 - w) * Φ₁ b

@[simp, grind =]
theorem satisfiesOrliczYoungDomination_iff {Φ₀ Φ₁ : ℝ → ℝ} {θ : ℝ} :
    SatisfiesOrliczYoungDomination Φ₀ Φ₁ θ ↔
      ∃ w ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        interpNFunction Φ₀ Φ₁ θ (a ^ (1 - θ) * b ^ θ) ≤ w * Φ₀ a + (1 - w) * Φ₁ b := Iff.rfl

/-- Every diagonal pair `(Φ, Φ)` satisfies `SatisfiesOrliczYoungDomination`. -/
theorem IsNFunction.satisfiesOrliczYoungDomination_self {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : SatisfiesOrliczYoungDomination Φ Φ θ := by
  refine ⟨1 - θ, ⟨sub_nonneg.2 hθ.2, by linarith [hθ.1]⟩, fun a b ha hb ↦ ?_⟩
  rw [hΦ.interpNFunction_diag hθ, sub_sub_cancel]
  have h2 := hΦ.convexOn.2 (mem_univ a) (mem_univ b) (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at h2
  exact (hΦ.strictMonoOn_Ici.monotoneOn
    (mem_Ici.2 (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)))
    (add_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) ha) (mul_nonneg hθ.1 hb))
    (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 ha hb
      (sub_add_cancel 1 θ))).trans h2

/-- Every pure power pair `(|·|^p₀, |·|^p₁)` (`1 < p₀, p₁`) satisfies
`SatisfiesOrliczYoungDomination` for all `θ ∈ [0, 1]`. -/
theorem satisfiesOrliczYoungDomination_rpow {p₀ p₁ θ : ℝ} (hp₀ : 1 < p₀) (hp₁ : 1 < p₁)
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    SatisfiesOrliczYoungDomination (fun t ↦ |t| ^ p₀) (fun t ↦ |t| ^ p₁) θ := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁
  have hexp : 0 < (1 - θ) / p₀ + θ / p₁ := (eq_or_lt_of_le hθ.1).elim
    (fun h ↦ by simp [← h, hp₀0])
    (fun h ↦ by linarith [div_nonneg (sub_nonneg.2 hθ.2) hp₀0.le, div_pos h hp₁0])
  set p := ((1 - θ) / p₀ + θ / p₁)⁻¹; set w := (1 - θ) / p₀ * p
  have h1w : 1 - w = θ / p₁ * p := by
    rw [sub_eq_iff_eq_add, show θ / p₁ * p + w = ((1 - θ) / p₀ + θ / p₁) * p by dsimp [w]; ring]
    exact (mul_inv_cancel₀ hexp.ne').symm
  have hw0 : 0 ≤ w := mul_nonneg (div_nonneg (sub_nonneg.2 hθ.2) hp₀0.le) (inv_nonneg.2 hexp.le)
  have hw1 : w ≤ 1 := by
    have h1w_nn : 0 ≤ 1 - w := by
      rw [h1w]; exact mul_nonneg (div_nonneg hθ.1 hp₁0.le) (inv_nonneg.2 hexp.le)
    linarith
  refine ⟨w, ⟨hw0, hw1⟩, fun a b ha hb ↦ ?_⟩; dsimp only
  rw [interpNFunction_rpow hp₀ hp₁ hθ, abs_of_nonneg (by positivity), abs_of_nonneg ha,
    abs_of_nonneg hb, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb,
    show (1 - θ) * p = p₀ * w by dsimp [w]; field_simp [hp₀0.ne'],
    show θ * p = p₁ * (1 - w) by rw [h1w]; field_simp [hp₁0.ne'],
    Real.rpow_mul ha, Real.rpow_mul hb]
  exact Real.geom_mean_le_arith_mean2_weighted hw0 (sub_nonneg.2 hw1)
    (Real.rpow_nonneg ha p₀) (Real.rpow_nonneg hb p₁) (add_sub_cancel w 1)

section LuxemburgProduct

variable {α E E₀ E₁ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₀] [SeminormedAddCommGroup E₁]

private theorem eLuxemburgNorm_interpNFunction_le_of_pointwise
    {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀) (hΦ₁ : IsNFunction Φ₁) {θ K w₀ w₁ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hK1 : 1 ≤ K) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw : w₀ + w₁ = 1)
    (hpt : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      interpNFunction Φ₀ Φ₁ θ (a ^ (1 - θ) * b ^ θ / K) ≤ w₀ * Φ₀ a + w₁ * Φ₁ b)
    {f : α → E} {g₀ : α → E₀} {g₁ : α → E₁} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg₀ : AEStronglyMeasurable g₀ μ)
    (hg₁ : AEStronglyMeasurable g₁ μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g₀ x‖ ^ (1 - θ) * ‖g₁ x‖ ^ θ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ ≤
      ENNReal.ofReal K * (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) ^ (1 - θ) *
        (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) ^ θ := by
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hKe1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hK1
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · rw [sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one,
      show toYoungFunction (interpNFunction Φ₀ Φ₁ 0) = toYoungFunction Φ₀ from
        funext fun t ↦ by simp [hΦ₀.interpNFunction_zero_theta hΦ₁]]
    exact (eLuxemburgNorm_mono_ae hΦ₀.isYoungFunction.monotone (hfg.mono fun x hx ↦ by
      simpa [← NNReal.coe_le_coe] using hx)).trans (le_mul_of_one_le_left zero_le hKe1)
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
  · rw [sub_self, ENNReal.rpow_zero, mul_one, ENNReal.rpow_one,
      show toYoungFunction (interpNFunction Φ₀ Φ₁ 1) = toYoungFunction Φ₁ from
        funext fun t ↦ by simp [hΦ₀.interpNFunction_one_theta hΦ₁]]
    exact (eLuxemburgNorm_mono_ae hΦ₁.isYoungFunction.monotone (hfg.mono fun x hx ↦ by
      simpa [← NNReal.coe_le_coe] using hx)).trans (le_mul_of_one_le_left zero_le hKe1)
  have hΦθ := hΦ₀.isNFunction_interpNFunction hΦ₁ hθ; have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) 0 with h0 | h0
  · rw [(eLuxemburgNorm_eq_zero_iff hΦθ.isYoungFunction hf).2 (by
      filter_upwards [hfg, (eLuxemburgNorm_eq_zero_iff hΦ₀.isYoungFunction hg₀).1 h0] with x hx hgx
      rw [hgx, Real.zero_rpow h1θ.ne', zero_mul] at hx; exact le_antisymm hx (norm_nonneg _))]
    exact zero_le
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) 0 with h1 | h1
  · rw [(eLuxemburgNorm_eq_zero_iff hΦθ.isYoungFunction hf).2 (by
      filter_upwards [hfg, (eLuxemburgNorm_eq_zero_iff hΦ₁.isYoungFunction hg₁).1 h1] with x hx hgx
      rw [hgx, Real.zero_rpow hθ0.ne', mul_zero] at hx; exact le_antisymm hx (norm_nonneg _))]
    exact zero_le
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) ∞ with h0t | h0f
  · have h1r : (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) ^ θ ≠ 0 := fun h ↦
      (ENNReal.rpow_eq_zero_iff.1 h).elim (fun ⟨ha, _⟩ ↦ h1 ha) (fun ⟨_, hb⟩ ↦ by linarith)
    rw [h0t, ENNReal.top_rpow_of_pos h1θ, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne',
      ENNReal.top_mul h1r]; exact le_top
  rcases eq_or_ne (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) ∞ with h1t | h1f
  · have h0r : (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) ^ (1 - θ) ≠ 0 := fun h ↦
      (ENNReal.rpow_eq_zero_iff.1 h).elim (fun ⟨ha, _⟩ ↦ h0 ha) (fun ⟨_, hb⟩ ↦ by linarith)
    rw [h1t, ENNReal.top_rpow_of_pos hθ0,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.2 hK).ne' h0r)]; exact le_top
  lift eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ to ℝ≥0 using h0f with c₀ hc₀
  lift eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ to ℝ≥0 using h1f with c₁ hc₁
  have hc₀_pos : 0 < c₀ := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 h0)
  have hc₁_pos : 0 < c₁ := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 h1)
  have hint₀ := (eLuxemburgNorm_le_coe_iff hΦ₀.isYoungFunction hg₀ hc₀_pos).1 hc₀.symm.le
  have hint₁ := (eLuxemburgNorm_le_coe_iff hΦ₁.isYoungFunction hg₁ hc₁_pos).1 hc₁.symm.le
  set c : ℝ≥0 := ⟨K, hK.le⟩ * (c₀ ^ (1 - θ) * c₁ ^ θ)
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (c : ℝ) := mul_pos hK
      (mul_pos (Real.rpow_pos_of_pos hc₀_pos _) (Real.rpow_pos_of_pos hc₁_pos _))
    exact_mod_cast this
  have hrhs : ENNReal.ofReal K * (c₀ : ℝ≥0∞) ^ (1 - θ) * (c₁ : ℝ≥0∞) ^ θ = (c : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hK.le, ← ENNReal.coe_rpow_of_nonneg _ h1θ.le,
      ← ENNReal.coe_rpow_of_nonneg _ hθ0.le, ← ENNReal.coe_mul, ← ENNReal.coe_mul, mul_assoc]; rfl
  rw [hrhs, eLuxemburgNorm_le_coe_iff hΦθ.isYoungFunction hf hc_pos]
  have hpt_ae : ∀ᵐ x ∂μ, toYoungFunction (interpNFunction Φ₀ Φ₁ θ) (‖f x‖₊ / c) ≤
      ENNReal.ofReal w₀ * toYoungFunction Φ₀ (‖g₀ x‖₊ / c₀) +
        ENNReal.ofReal w₁ * toYoungFunction Φ₁ (‖g₁ x‖₊ / c₁) := by
    filter_upwards [hfg] with x hx
    simp only [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]
    have hdiv : ‖f x‖ / (c : ℝ) ≤ (‖g₀ x‖ / (c₀ : ℝ)) ^ (1 - θ) * (‖g₁ x‖ / (c₁ : ℝ)) ^ θ / K := by
      have hc_eq : (c : ℝ) = K * ((c₀ : ℝ) ^ (1 - θ) * (c₁ : ℝ) ^ θ) := rfl
      rw [hc_eq, Real.div_rpow (norm_nonneg _) c₀.coe_nonneg,
        Real.div_rpow (norm_nonneg _) c₁.coe_nonneg, div_mul_div_comm, div_div, mul_comm _ K]
      exact div_le_div_of_nonneg_right hx (by positivity)
    have h1 := (hΦθ.strictMonoOn_Ici.monotoneOn (div_nonneg (norm_nonneg (f x)) c.coe_nonneg)
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg (g₀ x)) c₀.coe_nonneg) _)
        (Real.rpow_nonneg (div_nonneg (norm_nonneg (g₁ x)) c₁.coe_nonneg) _)) hK.le) hdiv).trans
      (hpt (‖g₀ x‖ / c₀) (‖g₁ x‖ / c₁) (div_nonneg (norm_nonneg (g₀ x)) c₀.coe_nonneg)
        (div_nonneg (norm_nonneg (g₁ x)) c₁.coe_nonneg))
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq (by
      rw [ENNReal.ofReal_add (mul_nonneg hw₀ (hΦ₀.nonneg _)) (mul_nonneg hw₁ (hΦ₁.nonneg _)),
        ENNReal.ofReal_mul hw₀, ENNReal.ofReal_mul hw₁])
  refine (lintegral_mono_ae hpt_ae).trans ?_
  have hm₀ : AEMeasurable (fun x ↦ ENNReal.ofReal w₀ * toYoungFunction Φ₀ (‖g₀ x‖₊ / c₀)) μ :=
    (hΦ₀.isYoungFunction.measurable.comp_aemeasurable
      (hg₀.nnNorm.aemeasurable.div_const c₀)).const_mul _
  rw [lintegral_add_left' hm₀, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ENNReal.ofReal w₀ * 1 + ENNReal.ofReal w₁ * 1 := by gcongr
    _ = 1 := by rw [mul_one, mul_one, ← ENNReal.ofReal_add hw₀ hw₁, hw, ENNReal.ofReal_one]

/-- **Unconditional Calderón–Lozanovskii product bound on extended Luxemburg seminorms** (`2`). -/
theorem eLuxemburgNorm_interpNFunction_le_two_mul {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {f : α → E} {g₀ : α → E₀} {g₁ : α → E₁} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg₀ : AEStronglyMeasurable g₀ μ)
    (hg₁ : AEStronglyMeasurable g₁ μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g₀ x‖ ^ (1 - θ) * ‖g₁ x‖ ^ θ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ ≤
      2 * (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) ^ (1 - θ) *
        (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) ^ θ := by
  have hΦθ := hΦ₀.isNFunction_interpNFunction hΦ₁ hθ
  simpa [ENNReal.ofReal_ofNat] using
    eLuxemburgNorm_interpNFunction_le_of_pointwise hΦ₀ hΦ₁ hθ (K := 2) (w₀ := 1 / 2) (w₁ := 1 / 2)
      one_le_two (by norm_num) (by norm_num) (by norm_num)
      (fun a b ha hb ↦ by
        have hc := hΦθ.convexOn.2 (mem_univ (a ^ (1 - θ) * b ^ θ)) (mem_univ (0 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul, mul_zero, add_zero, hΦθ.map_zero] at hc
        rw [show a ^ (1 - θ) * b ^ θ / 2 = 1 / 2 * (a ^ (1 - θ) * b ^ θ) by ring]
        linarith [hΦ₀.interpNFunction_rpow_mul_le_add hΦ₁ hθ ha hb])
      hf hg₀ hg₁ hfg

/-- Real-valued Calderón–Lozanovskii product bound on `luxemburgNorm` (universal factor `2`). -/
theorem luxemburgNorm_interpNFunction_le_two_mul {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {f : α → E} {g₀ : α → E₀} {g₁ : α → E₁} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg₀ : MemOrlicz (toYoungFunction Φ₀) g₀ μ)
    (hg₁ : MemOrlicz (toYoungFunction Φ₁) g₁ μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g₀ x‖ ^ (1 - θ) * ‖g₁ x‖ ^ θ) :
    luxemburgNorm (interpNFunction Φ₀ Φ₁ θ) f μ ≤
      2 * (luxemburgNorm Φ₀ g₀ μ) ^ (1 - θ) * (luxemburgNorm Φ₁ g₁ μ) ^ θ := by
  have h := eLuxemburgNorm_interpNFunction_le_two_mul hΦ₀ hΦ₁ hθ hf hg₀.aestronglyMeasurable
    hg₁.aestronglyMeasurable hfg
  have hrhs_ne : 2 * (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) ^ (1 - θ) *
      (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) ^ θ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ.2) hg₀.eLuxemburgNorm_lt_top.ne))
      (ENNReal.rpow_ne_top_of_nonneg hθ.1 hg₁.eLuxemburgNorm_lt_top.ne)
  simpa [luxemburgNorm_def, ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hrhs_ne h

/-- **Exact constant-`1` Calderón–Lozanovskii product bound** under
`SatisfiesOrliczYoungDomination Φ₀ Φ₁ θ`. -/
theorem eLuxemburgNorm_interpNFunction_le_of_domination {Φ₀ Φ₁ : ℝ → ℝ} (hΦ₀ : IsNFunction Φ₀)
    (hΦ₁ : IsNFunction Φ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hdom : SatisfiesOrliczYoungDomination Φ₀ Φ₁ θ)
    {f : α → E} {g₀ : α → E₀} {g₁ : α → E₁} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg₀ : AEStronglyMeasurable g₀ μ)
    (hg₁ : AEStronglyMeasurable g₁ μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g₀ x‖ ^ (1 - θ) * ‖g₁ x‖ ^ θ) :
    eLuxemburgNorm (toYoungFunction (interpNFunction Φ₀ Φ₁ θ)) f μ ≤
      (eLuxemburgNorm (toYoungFunction Φ₀) g₀ μ) ^ (1 - θ) *
        (eLuxemburgNorm (toYoungFunction Φ₁) g₁ μ) ^ θ := by
  obtain ⟨w, hw, hpt⟩ := hdom
  simpa using eLuxemburgNorm_interpNFunction_le_of_pointwise hΦ₀ hΦ₁ hθ (K := 1)
    (w₀ := w) (w₁ := 1 - w) le_rfl hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel w 1)
    (fun a b ha hb ↦ by simpa using hpt a b ha hb) hf hg₀ hg₁ hfg

end LuxemburgProduct

section ComplementDuality

/-- **Krasnosel'skii–Rutickii lower inverse inequality**:
`u ≤ nFunctionInv Φ u * nFunctionInv (nComplement Φ) u` for `u ≥ 0`. -/
theorem IsNFunction.le_nFunctionInv_mul_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {u : ℝ}
    (hu : 0 ≤ u) : u ≤ nFunctionInv Φ u * nFunctionInv (MeasureTheory.nComplement Φ) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos; · simp
  have ha := hΦ.pos_nFunctionInv hu_pos
  have hsec := hΦ.nComplement_div_le ha; rw [hΦ.apply_nFunctionInv hu] at hsec
  have hle := hΦ.nComplement.strictMonoOn_nFunctionInv.monotoneOn
    (hΦ.nComplement.nonneg (u / nFunctionInv Φ u)) hu hsec
  rw [hΦ.nComplement.nFunctionInv_apply, abs_of_nonneg (div_nonneg hu ha.le)] at hle
  exact (div_le_iff₀ ha).1 hle |>.trans_eq (mul_comm _ _)

/-- **Krasnosel'skii–Rutickii upper inverse inequality**:
`nFunctionInv Φ u * nFunctionInv (nComplement Φ) u ≤ 2 * u` for `u ≥ 0`. -/
theorem IsNFunction.nFunctionInv_mul_nComplement_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {u : ℝ}
    (hu : 0 ≤ u) : nFunctionInv Φ u * nFunctionInv (MeasureTheory.nComplement Φ) u ≤ 2 * u := by
  have h1 := abs_mul_le_add_nComplement hΦ (nFunctionInv Φ u)
    (nFunctionInv (MeasureTheory.nComplement Φ) u)
  rw [abs_of_nonneg (mul_nonneg (hΦ.nFunctionInv_nonneg u) (hΦ.nComplement.nFunctionInv_nonneg u)),
    hΦ.apply_nFunctionInv hu, hΦ.nComplement.apply_nFunctionInv hu] at h1
  linarith

/-- Pointwise comparison between the interpolated complement and the complement of the
interpolated $N$-function. -/
theorem IsNFunction.interpNFunction_nComplement_le {Ψ₀ Ψ₁ : ℝ → ℝ} (hΨ₀ : IsNFunction Ψ₀)
    (hΨ₁ : IsNFunction Ψ₁) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    interpNFunction (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ t ≤
      MeasureTheory.nComplement (interpNFunction Ψ₀ Ψ₁ θ) (2 * t) := by
  have hΨθ := hΨ₀.isNFunction_interpNFunction hΨ₁ hθ
  have hΨc := hΨ₀.nComplement.isNFunction_interpNFunction hΨ₁.nComplement hθ
  rcases eq_or_ne t 0 with rfl | ht; · simp [hΨθ.nComplement_zero]
  set u := interpNFunction (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ t
  have hu_pos : 0 < u := hΨc.pos_of_ne_zero ht
  have hinv_le : nFunctionInv (MeasureTheory.nComplement (interpNFunction Ψ₀ Ψ₁ θ)) u ≤
      2 * |t| := by
    have hprod_lo : u ≤ interpNFunctionInv Ψ₀ Ψ₁ θ u *
        interpNFunctionInv (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ u := by
      rw [interpNFunctionInv_of_pos _ _ _ hu_pos, interpNFunctionInv_of_pos _ _ _ hu_pos]
      calc u = u ^ (1 - θ) * u ^ θ := by rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ (nFunctionInv Ψ₀ u * nFunctionInv (MeasureTheory.nComplement Ψ₀) u) ^ (1 - θ) *
              (nFunctionInv Ψ₁ u * nFunctionInv (MeasureTheory.nComplement Ψ₁) u) ^ θ :=
            mul_le_mul (Real.rpow_le_rpow hu_pos.le (hΨ₀.le_nFunctionInv_mul_nComplement hu_pos.le)
                (sub_nonneg.2 hθ.2))
              (Real.rpow_le_rpow hu_pos.le (hΨ₁.le_nFunctionInv_mul_nComplement hu_pos.le) hθ.1)
              (Real.rpow_nonneg hu_pos.le _)
              (Real.rpow_nonneg (mul_nonneg (hΨ₀.nFunctionInv_nonneg u)
                (hΨ₀.nComplement.nFunctionInv_nonneg u)) _)
        _ = _ := by
            rw [Real.mul_rpow (hΨ₀.nFunctionInv_nonneg u) (hΨ₀.nComplement.nFunctionInv_nonneg u),
              Real.mul_rpow (hΨ₁.nFunctionInv_nonneg u) (hΨ₁.nComplement.nFunctionInv_nonneg u)]
            ring
    have hprod_hi := hΨθ.nFunctionInv_mul_nComplement_le hu_pos.le
    rw [hΨ₀.nFunctionInv_interpNFunction hΨ₁ hθ u] at hprod_hi
    rw [hΨ₀.nComplement.interpNFunctionInv_interpNFunction hΨ₁.nComplement hθ t] at hprod_lo
    have hφ_pos := hΨ₀.interpNFunctionInv_pos hΨ₁ θ hu_pos; nlinarith
  have hle := hΨθ.nComplement.strictMonoOn_Ici.monotoneOn
    (hΨθ.nComplement.nFunctionInv_nonneg u) (mul_nonneg zero_le_two (abs_nonneg t)) hinv_le
  rwa [hΨθ.nComplement.apply_nFunctionInv hu_pos.le, ← abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
    ← abs_mul, hΨθ.nComplement.abs] at hle

/-- **Factor-`2` Luxemburg norm comparison** between interpolated complement and complement of
interpolated $N$-function. -/
theorem IsNFunction.eLuxemburgNorm_interpNFunction_nComplement_le {β E : Type*} [MeasurableSpace β]
    [SeminormedAddCommGroup E] {Ψ₀ Ψ₁ : ℝ → ℝ} (hΨ₀ : IsNFunction Ψ₀) (hΨ₁ : IsNFunction Ψ₁)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (g : β → E) (ν : Measure β) :
    eLuxemburgNorm (toYoungFunction (interpNFunction
        (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ)) g ν ≤
      2 * eLuxemburgNorm (toYoungFunction
        (MeasureTheory.nComplement (interpNFunction Ψ₀ Ψ₁ θ))) g ν := by
  rw [← ENNReal.inv_mul_le_iff two_ne_zero (ENNReal.ofNat_ne_top (n := 2))]
  nth_rw 2 [eLuxemburgNorm_def]
  refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hint ↦ ?_
  have hle : eLuxemburgNorm (toYoungFunction (interpNFunction
      (MeasureTheory.nComplement Ψ₀) (MeasureTheory.nComplement Ψ₁) θ)) g ν ≤
      ((2 * c : ℝ≥0) : ℝ≥0∞) := by
    rw [eLuxemburgNorm_def]
    refine iInf₂_le_of_le (2 * c) (mul_pos zero_lt_two hc)
      (iInf_le _ ((lintegral_mono fun y ↦ ?_).trans hint))
    simp only [toYoungFunction_apply, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hΨ₀.interpNFunction_nComplement_le hΨ₁ hθ (‖g y‖ / (2 * (c : ℝ)))
    rwa [show 2 * (‖g y‖ / (2 * (c : ℝ))) = ‖g y‖ / (c : ℝ) by field_simp] at h
  exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq (by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero (ENNReal.ofNat_ne_top (n := 2)), one_mul])

private lemma simpleFunc_norm_le_bound {β : Type*} [MeasurableSpace β] (u : SimpleFunc β ℂ) :
    ∃ M ≥ 0, ∀ y, ‖u y‖ ≤ M := by
  rcases (u.range.image norm).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun y ↦ by
      have := Finset.mem_image_of_mem norm (u.mem_range_self y); simp [hemp] at this⟩
  · exact ⟨max ((u.range.image norm).max' hne) 0, le_max_right _ _, fun y ↦
      (Finset.le_max' _ _ (Finset.mem_image_of_mem norm (u.mem_range_self y))).trans
        (le_max_left _ _)⟩

private lemma exists_fin_meas_annulus_lintegral_gt {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SigmaFinite ν] {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) {h₀ : β → ℂ}
    (hh₀ : Measurable h₀) {c : ℝ≥0} (hgt : (1 : ℝ≥0∞) < ∫⁻ y, toYoungFunction Ψ (‖h₀ y‖₊ / c) ∂ν) :
    ∃ (E : Set β) (R : ℝ), MeasurableSet E ∧ ν E < ∞ ∧ 0 < R ∧
      (∀ y ∈ E, 1 / R ≤ ‖h₀ y‖ ∧ ‖h₀ y‖ ≤ R) ∧
      (1 : ℝ≥0∞) < ∫⁻ y in E, toYoungFunction Ψ (‖h₀ y‖₊ / c) ∂ν := by
  set A : ℕ → Set β := fun n ↦
    spanningSets ν n ∩ {y | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖h₀ y‖ ∧ ‖h₀ y‖ ≤ (n : ℝ) + 1}
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (measurableSet_spanningSets ν n).inter
    ((measurableSet_le measurable_const hh₀.norm).inter
      (measurableSet_le hh₀.norm measurable_const))
  have hAmono : Monotone A := fun m n hmn y hy ↦
    ⟨monotone_spanningSets ν hmn hy.1, le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hy.2.1,
      le_trans hy.2.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩
  have hm : ∀ n, Measurable fun y ↦
      (A n).indicator (fun y ↦ toYoungFunction Ψ (‖h₀ y‖₊ / c)) y := fun n ↦
    (hΨ.isYoungFunction.measurable.comp (hh₀.nnNorm.div_const c)).indicator (hAm n)
  have hsup : ⨆ n, ∫⁻ y, (A n).indicator (fun y ↦ toYoungFunction Ψ (‖h₀ y‖₊ / c)) y ∂ν =
      ∫⁻ y, toYoungFunction Ψ (‖h₀ y‖₊ / c) ∂ν := by
    rw [← lintegral_iSup hm
      (fun m n hmn y ↦ indicator_le_indicator_of_subset (hAmono hmn) (fun _ ↦ zero_le) y)]
    refine lintegral_congr fun y ↦ ?_
    rcases eq_or_ne (h₀ y) 0 with hy0 | hy0
    · simp [hy0, hΨ.map_zero]
    · obtain ⟨n₁, hn₁⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ y)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (max ‖h₀ y‖ ‖h₀ y‖⁻¹)
      have hcast : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
      have hyA : y ∈ A (max n₁ n₂) := ⟨monotone_spanningSets ν (le_max_left n₁ n₂) hn₁, by
        rw [one_div, inv_le_comm₀ (by positivity) (norm_pos_iff.2 hy0)]
        linarith [le_max_right ‖h₀ y‖ ‖h₀ y‖⁻¹], by linarith [le_max_left ‖h₀ y‖ ‖h₀ y‖⁻¹]⟩
      exact le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ y)
        (le_iSup_of_le (max n₁ n₂) (by rw [indicator_of_mem hyA]))
  rw [← hsup, lt_iSup_iff] at hgt; obtain ⟨n, hn⟩ := hgt
  exact ⟨A n, (n : ℝ) + 1, hAm n, (measure_mono inter_subset_left).trans_lt
    (measure_spanningSets_lt_top ν n), by positivity, fun _ hy ↦ hy.2,
    by rwa [lintegral_indicator (hAm n)] at hn⟩

private lemma exists_simpleFunc_annulus_approx {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) {h₀ : β → ℂ} (hh₀ : Measurable h₀) {E : Set β} {R δ : ℝ}
    {c : ℝ≥0} (hEm : MeasurableSet E) (hνE : ν E < ∞) (hR : 0 < R) (hδ : 0 < δ)
    (hEbd : ∀ y ∈ E, ‖h₀ y‖ ≤ R)
    (hgt : (1 : ℝ≥0∞) < ∫⁻ y in E, toYoungFunction Ψ (‖h₀ y‖₊ / c) ∂ν) :
    ∃ u : SimpleFunc β ℂ, (∀ y, y ∉ E → u y = 0) ∧ (∀ y ∈ E, ‖h₀ y - u y‖ < δ) ∧
      Integrable (fun y ↦ Ψ (‖u y‖ / (c : ℝ))) ν ∧ 1 < ∫ y, Ψ (‖u y‖ / (c : ℝ)) ∂ν := by
  set φ : β → ℂ := E.indicator h₀; have hφm : Measurable φ := hh₀.indicator hEm
  have hφ_ball : ∀ y, φ y ∈ Metric.closedBall (0 : ℂ) R := fun y ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hy : y ∈ E <;> simp [φ, hy, hR.le, hEbd]
  set uSeq : ℕ → SimpleFunc β ℂ := fun m ↦
    (SimpleFunc.approxOn φ hφm (Metric.closedBall (0 : ℂ) R) 0
      (Metric.mem_closedBall_self hR.le) m).restrict E
  have hunif : TendstoUniformly (fun m ↦ ⇑(uSeq m)) φ atTop := by
    have hraw := SimpleFunc.tendstoUniformly_approxOn hφm (Metric.mem_closedBall_self hR.le)
      (isCompact_closedBall (0 : ℂ) R).totallyBounded fun y ↦ subset_closure (hφ_ball y)
    rw [Metric.tendstoUniformly_iff] at hraw ⊢
    intro η hη; filter_upwards [hraw η hη] with m hm y
    rw [SimpleFunc.restrict_apply _ hEm]; by_cases hy : y ∈ E
    · simpa [φ, indicator_of_mem hy] using hm y
    · simp [φ, indicator_of_notMem hy, hη]
  have hintE : ∀ {f : β → ℂ} {M : ℝ}, 0 ≤ M → AEStronglyMeasurable f ν →
      (∀ y, y ∉ E → f y = 0) → (∀ y ∈ E, ‖f y‖ ≤ M) →
      Integrable (fun y ↦ Ψ (‖f y‖ / (c : ℝ))) ν := fun {f M} hM hf hfs hfb ↦
    Integrable.mono' ((integrableOn_const (C := Ψ (M / c)) (hs := hνE.ne)).integrable_indicator hEm)
      ((hΨ.continuous.comp (continuous_id.div_const _)).comp_aestronglyMeasurable hf.norm)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hΨ.nonneg _)]; by_cases hy : y ∈ E
        · rw [indicator_of_mem hy]
          exact hΨ.strictMonoOn_Ici.monotoneOn (div_nonneg (norm_nonneg _) c.coe_nonneg)
            (div_nonneg hM c.coe_nonneg) (div_le_div_of_nonneg_right (hfb y hy) c.coe_nonneg)
        · simp [indicator_of_notMem hy, hfs y hy, hΨ.map_zero])
  have htend : Tendsto (fun m ↦ ∫ y, Ψ (‖uSeq m y‖ / (c : ℝ)) ∂ν) atTop
      (𝓝 (∫ y, Ψ (‖φ y‖ / (c : ℝ)) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (E.indicator fun _ ↦ Ψ ((R + 1) / (c : ℝ)))
      (Eventually.of_forall fun m ↦ (hΨ.continuous.comp
        (continuous_id.div_const _)).comp_aestronglyMeasurable (uSeq m).aestronglyMeasurable.norm)
      ?_ ((integrableOn_const (hs := hνE.ne)).integrable_indicator hEm)
      (Eventually.of_forall fun y ↦ (hΨ.continuous.comp
        (continuous_id.div_const _)).continuousAt.tendsto.comp
        ((continuous_norm.tendsto _).comp (hunif.tendsto_at y)))
    filter_upwards [Metric.tendstoUniformly_iff.1 hunif 1 zero_lt_one] with m hm
    refine Eventually.of_forall fun y ↦ ?_; rw [Real.norm_of_nonneg (hΨ.nonneg _)]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      have h1 : ‖uSeq m y‖ ≤ R + 1 := by
        have := norm_le_norm_add_norm_sub' (uSeq m y) (φ y)
        have hdist : ‖uSeq m y - φ y‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hm y
        have h2 : ‖φ y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hφ_ball y
        linarith
      exact hΨ.strictMonoOn_Ici.monotoneOn (div_nonneg (norm_nonneg _) c.coe_nonneg)
        (div_nonneg (by linarith) c.coe_nonneg) (div_le_div_of_nonneg_right h1 c.coe_nonneg)
    · simp [uSeq, SimpleFunc.restrict_apply _ hEm, hy, hΨ.map_zero]
  have hφ_gt : 1 < ∫ y, Ψ (‖φ y‖ / (c : ℝ)) ∂ν := by
    have hlint : ENNReal.ofReal (∫ y, Ψ (‖φ y‖ / (c : ℝ)) ∂ν) =
        ∫⁻ y in E, toYoungFunction Ψ (‖h₀ y‖₊ / c) ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal (hintE hR.le hφm.aestronglyMeasurable
          (fun y hy ↦ indicator_of_notMem hy h₀)
          (fun y hy ↦ by simpa [φ, indicator_of_mem hy] using hEbd y hy))
          (Eventually.of_forall fun _ ↦ hΨ.nonneg _), ← lintegral_indicator hEm]
      exact lintegral_congr fun y ↦ by
        by_cases hy : y ∈ E <;> simp [φ, hy, toYoungFunction_apply, hΨ.map_zero]
    rw [← hlint] at hgt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).1 (by simpa using hgt)
  obtain ⟨m, hlam, hm_unif⟩ := ((htend.eventually (Ioi_mem_nhds hφ_gt)).and
    (Metric.tendstoUniformly_iff.1 hunif δ hδ)).exists
  obtain ⟨Mu, hMu0, hMu⟩ := simpleFunc_norm_le_bound (uSeq m)
  refine ⟨uSeq m, fun y hy ↦ by simp [uSeq, SimpleFunc.restrict_apply _ hEm, hy], fun y hy ↦ ?_,
    hintE hMu0 (uSeq m).aestronglyMeasurable
      (fun y hy ↦ by simp [uSeq, SimpleFunc.restrict_apply _ hEm, hy]) (fun y _ ↦ hMu y), hlam⟩
  have := hm_unif y; rwa [show φ y = h₀ y from indicator_of_mem hy h₀, dist_eq_norm] at this

private lemma secant_simpleFunc_norming {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) {h₀ : β → ℂ} (hh₀ : Measurable h₀) {E : Set β} {R ε : ℝ}
    {c : ℝ≥0} (hc : 0 < c) (hEm : MeasurableSet E) (hνE : ν E < ∞) (hR : 0 < R)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hEbd : ∀ y ∈ E, 1 / R ≤ ‖h₀ y‖ ∧ ‖h₀ y‖ ≤ R)
    {u : SimpleFunc β ℂ} (hu_supp : ∀ y, y ∉ E → u y = 0)
    (hu_close : ∀ y ∈ E, ‖h₀ y - u y‖ < ε / (2 * R))
    (hu_int : Integrable (fun y ↦ Ψ (‖u y‖ / (c : ℝ))) ν)
    (hlam : 1 < ∫ y, Ψ (‖u y‖ / (c : ℝ)) ∂ν) :
    ∃ g : SimpleFunc β ℂ, MemLp g 2 ν ∧
      eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν ≤ 1 ∧
      (1 - ε) * (c : ℝ) ≤ ‖∫ y, h₀ y * g y ∂ν‖ := by
  set lam := ∫ y, Ψ (‖u y‖ / (c : ℝ)) ∂ν; have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  let ψ : ℂ → ℂ := fun w ↦ if w = 0 then 0 else
    (((1 / lam) * (Ψ (‖w‖ / (c : ℝ)) / (‖w‖ / (c : ℝ))) : ℝ) : ℂ) * (starRingEnd ℂ w / (‖w‖ : ℂ))
  set g : SimpleFunc β ℂ := u.map ψ
  have hg_supp : ∀ y, y ∉ E → g y = 0 := fun y hy ↦ by
    simp [g, SimpleFunc.map_apply, hu_supp y hy, ψ]
  refine ⟨g, (g.memLp_top ν).mono_exponent_of_measure_support_ne_top hg_supp hνE.ne le_top, ?_, ?_⟩
  · rw [eLuxemburgNorm_le_one_iff hΨ.nComplement.isYoungFunction g.aestronglyMeasurable,
      orliczModular_def]
    refine (lintegral_mono fun y ↦ ?_).trans
      (by rw [← ofReal_integral_eq_lintegral_ofReal (hu_int.const_mul _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (one_div_nonneg.2 hlam_pos.le) (hΨ.nonneg _)),
            integral_const_mul, one_div_mul_cancel hlam_pos.ne', ENNReal.ofReal_one])
    simp only [toYoungFunction_apply, coe_nnNorm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [SimpleFunc.map_apply]; dsimp only [ψ]; split_ifs with hu0
    · simp only [norm_zero, hΨ.nComplement_zero]
      exact mul_nonneg (one_div_nonneg.2 hlam_pos.le) (hΨ.nonneg _)
    · have hu_pos : 0 < ‖u y‖ := norm_pos_iff.2 hu0
      have huc_pos : 0 < ‖u y‖ / (c : ℝ) := div_pos hu_pos hc
      have hsec_pos := div_pos (hΨ.pos_of_ne_zero huc_pos.ne') huc_pos
      have hgn : ‖(((1 / lam) * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) : ℝ) : ℂ) *
          (starRingEnd ℂ (u y) / (‖u y‖ : ℂ))‖ =
          (1 / lam) * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) := by
        rw [norm_mul, norm_div, Complex.norm_conj, norm_real, norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self hu_pos.ne', mul_one,
          Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.2 hlam_pos.le) hsec_pos.le)]
      rw [hgn]
      have hlam_inv_le : 1 / lam ≤ 1 := by
        simpa using one_div_le_one_div_of_le zero_lt_one hlam.le
      have hle_sec : 1 / lam * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) ≤
          Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ)) :=
        mul_le_of_le_one_left hsec_pos.le hlam_inv_le
      have hconv := hΨ.nComplement.le_div_mul_of_le (by positivity) hle_sec hsec_pos
      rw [mul_div_cancel_right₀ _ hsec_pos.ne'] at hconv
      exact hconv.trans (mul_le_mul_of_nonneg_left (hΨ.nComplement_div_le huc_pos)
        (one_div_nonneg.2 hlam_pos.le))
  · have hre_pt : ∀ y, (1 - ε) * (c : ℝ) * ((1 / lam) * Ψ (‖u y‖ / (c : ℝ))) ≤
        (h₀ y * g y).re := fun y ↦ by
      by_cases hy : y ∈ E
      · have hdist := hu_close y hy
        have hu_lo : 1 / (2 * R) < ‖u y‖ := by
          have := norm_sub_norm_le (h₀ y) (u y)
          have : ε / (2 * R) ≤ 1 / (2 * R) := div_le_div_of_nonneg_right hε1.le (by positivity)
          have : 1 / R - 1 / (2 * R) = 1 / (2 * R) := by field_simp [hR.ne']; ring
          linarith [(hEbd y hy).1]
        have hu0 : u y ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hu_lo)
        have hu_pos : 0 < ‖u y‖ := norm_pos_iff.2 hu0
        have hδ_eps : ε / (2 * R) ≤ ε * ‖u y‖ := by
          rw [div_eq_mul_one_div]; exact (mul_lt_mul_of_pos_left hu_lo hε0).le
        have hre_in : (1 - ε) * ‖u y‖ ≤ (h₀ y * (starRingEnd ℂ (u y) / (‖u y‖ : ℂ))).re := by
          have hsplit : h₀ y * starRingEnd ℂ (u y) =
              ((‖u y‖ ^ 2 : ℝ) : ℂ) + (h₀ y - u y) * starRingEnd ℂ (u y) := by
            rw [sub_mul, Complex.mul_conj', ← Complex.ofReal_pow]; ring
          rw [← mul_div_assoc, Complex.div_ofReal_re, hsplit, Complex.add_re, Complex.ofReal_re,
            le_div_iff₀ hu_pos]
          have h1 := Complex.abs_re_le_norm ((h₀ y - u y) * starRingEnd ℂ (u y))
          rw [norm_mul, Complex.norm_conj] at h1
          have h2 := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg (u y))
          nlinarith [(abs_le.1 h1).1]
        rw [show g y = (((1 / lam) * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) : ℝ) : ℂ) *
            (starRingEnd ℂ (u y) / (‖u y‖ : ℂ)) by simp [g, SimpleFunc.map_apply, ψ, hu0],
          show h₀ y * ((((1 / lam) * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) : ℝ) : ℂ) *
            (starRingEnd ℂ (u y) / (‖u y‖ : ℂ))) =
            (((1 / lam) * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) : ℝ) : ℂ) *
            (h₀ y * (starRingEnd ℂ (u y) / (‖u y‖ : ℂ))) by ring, Complex.re_ofReal_mul]
        calc (1 - ε) * (c : ℝ) * ((1 / lam) * Ψ (‖u y‖ / (c : ℝ)))
            = (1 / lam) * (Ψ (‖u y‖ / (c : ℝ)) / (‖u y‖ / (c : ℝ))) * ((1 - ε) * ‖u y‖) := by
                field_simp [hc.ne', hu_pos.ne', hlam_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hre_in
                (mul_nonneg (one_div_nonneg.2 hlam_pos.le)
                  (div_nonneg (hΨ.nonneg _) (div_nonneg hu_pos.le c.coe_nonneg)))
      · simp [hu_supp y hy, hg_supp y hy, hΨ.map_zero]
    obtain ⟨Mg, _, hMg⟩ := simpleFunc_norm_le_bound g
    have hprod_int : Integrable (fun y ↦ h₀ y * g y) ν :=
      Integrable.mono' ((integrableOn_const (C := R * Mg) (hs := hνE.ne)).integrable_indicator hEm)
        (hh₀.aestronglyMeasurable.mul g.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ E
          · rw [indicator_of_mem hy, norm_mul]
            exact mul_le_mul (hEbd y hy).2 (hMg y) (norm_nonneg _) hR.le
          · rw [indicator_of_notMem hy, hg_supp y hy, mul_zero, norm_zero])
    have hre_int := integral_mono ((hu_int.const_mul (1 / lam)).const_mul ((1 - ε) * (c : ℝ)))
      (Complex.reCLM.integrable_comp hprod_int) hre_pt
    rw [integral_const_mul, integral_const_mul, one_div_mul_cancel hlam_pos.ne', mul_one,
      Complex.reCLM.integral_comp_comm hprod_int] at hre_int
    exact hre_int.trans (Complex.re_le_norm _)

/-- **Exact constant-`1` Orlicz norming against finite-measure simple functions** on σ-finite
`(β, ν)`. -/
theorem IsNFunction.eLuxemburgNorm_le_of_forall_enorm_integral_mul_le {β : Type*}
    [MeasurableSpace β] {ν : Measure β} [SigmaFinite ν] {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {h : β → ℂ} (hh : AEStronglyMeasurable h ν) {K : ℝ≥0∞}
    (hpair : ∀ g : SimpleFunc β ℂ, MemLp g 2 ν →
      ‖∫ y, h y * g y ∂ν‖ₑ ≤
        K * eLuxemburgNorm (toYoungFunction (MeasureTheory.nComplement Ψ)) g ν) :
    eLuxemburgNorm (toYoungFunction Ψ) h ν ≤ K := by
  by_contra hlt; push Not at hlt; have hK_ne : K ≠ ∞ := ne_top_of_lt hlt
  obtain ⟨c, hKc, hce⟩ := exists_between hlt; lift c to ℝ≥0 using ne_top_of_lt hce with c_nn
  have hc_pos : 0 < c_nn := ENNReal.coe_pos.1 (lt_of_le_of_lt zero_le hKc)
  have hmod_gt : (1 : ℝ≥0∞) < ∫⁻ y, toYoungFunction Ψ (‖h y‖₊ / c_nn) ∂ν := by
    by_contra hle; push Not at hle
    exact hce.not_ge ((eLuxemburgNorm_le_coe_iff hΨ.isYoungFunction hh hc_pos).2 hle)
  have hK_lt_c : K.toReal < (c_nn : ℝ) := by
    simpa using ENNReal.toReal_strict_mono ENNReal.coe_ne_top hKc
  set ε := ((c_nn : ℝ) - K.toReal) / (2 * (c_nn : ℝ))
  have hε0 : 0 < ε := div_pos (sub_pos.2 hK_lt_c) (by positivity)
  have hε1 : ε < 1 := (div_lt_one (by positivity)).2 (by linarith [ENNReal.toReal_nonneg (a := K)])
  have hK_lt_eps : K.toReal < (1 - ε) * (c_nn : ℝ) := by
    have : (1 - ε) * (c_nn : ℝ) = ((c_nn : ℝ) + K.toReal) / 2 := by
      dsimp [ε]; field_simp [hc_pos.ne']; ring
    linarith
  obtain ⟨E, R, hEm, hνE, hR, hEbd, hn_gt⟩ := exists_fin_meas_annulus_lintegral_gt hΨ
    hh.stronglyMeasurable_mk.measurable (by
      rwa [lintegral_congr_ae (hh.ae_eq_mk.mono fun y hy ↦ by rw [hy])] at hmod_gt)
  obtain ⟨u, hu_supp, hu_close, hu_int, hlam⟩ := exists_simpleFunc_annulus_approx hΨ
    hh.stronglyMeasurable_mk.measurable hEm hνE hR (δ := ε / (2 * R)) (by positivity)
    (fun y hy ↦ (hEbd y hy).2) hn_gt
  obtain ⟨g, hg2, hg_norm, hpair_ge⟩ := secant_simpleFunc_norming hΨ
    hh.stronglyMeasurable_mk.measurable hc_pos hEm hνE hR hε0 hε1 hEbd hu_supp hu_close hu_int hlam
  have hup := (hpair g hg2).trans ((mul_le_mul_of_nonneg_left hg_norm zero_le).trans_eq (mul_one K))
  have heq : ∫ y, h y * g y ∂ν = ∫ y, hh.mk h y * g y ∂ν :=
    integral_congr_ae (hh.ae_eq_mk.mono fun y hy ↦ congrArg (· * g y) hy)
  rw [heq, ← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal hK_ne] at hup; linarith

end ComplementDuality

end CalderonLozanovskii

end MeasureTheory
