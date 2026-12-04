/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalInterval.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Unconstrained Real-Interpolation $K$-Functional Equivalence on Bounded Intervals

Unconstrained Bochner first-order Sobolev space $H^1(a, b; H)$ on a bounded open interval
$(a, b) \subset \mathbb{R}$, its squared Peetre $K_2$-functional for
$(L^2(a, b; H), H^1(a, b; H))$ with full $H^1$-norm $\int_a^b (\|g\|^2 + \|g'\|^2)\,dt$, and
two-sided real-interpolation equivalence with the Sobolev–Slobodeckij norm
$\int_a^b \|v(t)\|^2\,dt + |v|_{H^{1/2}(a, b; H)}^2$ via even reflection across the left
endpoint `a` and Steklov averages.

## Main declarations

- `MeasureTheory.HasBochnerH1`: unconstrained Bochner $H^1(a, b; H)$ predicate
  ($g(t) = g(a) + \int_a^t w(s)\,ds$ with $w \in L^2(a, b; H)$).
- `MeasureTheory.kFuncSqH1`, `MeasureTheory.kInterpHalfEnergy`: squared Peetre $K_2$-functional
  and $(1/2, 2)$ real-interpolation energy $\int_0^\infty K_2(h, v)^2 h^{-2}\,dh$.
- `MeasureTheory.kInterpHalfEnergy_le`: upper bound
  `kInterpHalfEnergy a b v ≤ (2 * (b - a) + (b - a)⁻¹) * ‖v‖_{L²}² + 3 * |v|_{H^{1/2}}²` via
  even reflection across the left endpoint `a` and Steklov averaging.
- `MeasureTheory.l2_add_slobodeckijHalfEnergy_le_kInterp`: lower bound
  `‖v‖_{L²}² + |v|_{H^{1/2}}² ≤ 18 * kInterpHalfEnergy a b v` (universal constant `18`).
- `MeasureTheory.hasBochnerH1_const`, `MeasureTheory.kInterpHalfEnergy_const_one_Ioo_zero_one`:
  nontrivial constant-function witness separating $H^{1/2}(0, 1; \mathbb{R})$ (finite) from
  $H^{1/2}_{0,}(0, 1; \mathbb{R})$ (infinite).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal NNReal Interval

/-! ### Private elementary helpers -/

section Helpers

private lemma enorm_add_sq_le {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  refine (pow_le_pow_left' (eNorm_add_le x y) 2).trans ?_
  lift ‖x‖ₑ to ℝ≥0 using eNorm_ne_top with p hp; lift ‖y‖ₑ to ℝ≥0 using eNorm_ne_top with q hq
  have h : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
    exact_mod_cast (by push_cast; nlinarith [sq_nonneg ((p : ℝ) - q)] :
      ((p + q : ℝ≥0) : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2)
  exact_mod_cast h

private lemma enorm_sub_sq_le {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  simpa [sub_eq_add_neg] using enorm_add_sq_le x (-y)

private lemma exists_sm_ae_eq {H : Type*} [TopologicalSpace H] [Zero H] {a b : ℝ} {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    ∃ v₀ : ℝ → H, StronglyMeasurable v₀ ∧ v =ᵐ[volume.restrict (Ioo a b)] v₀ :=
  ⟨(Ioo a b).indicator (hv.mk v), hv.stronglyMeasurable_mk.indicator measurableSet_Ioo, by
    filter_upwards [hv.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with t ht hm; simp [ht, hm]⟩

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma measurePreserving_sub_left_restrict (c : ℝ) {s t : Set ℝ} (ht : MeasurableSet t)
    (hpre : (fun x : ℝ ↦ c - x) ⁻¹' t = s) :
    MeasurePreserving (fun x : ℝ ↦ c - x) (volume.restrict s) (volume.restrict t) := by
  simpa only [hpre] using (Measure.measurePreserving_sub_left volume c).restrict_preimage ht

private lemma measurePreserving_sub_left_Ioo (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (c - b) (c - a))) :=
  measurePreserving_sub_left_restrict c measurableSet_Ioo (by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith)

private lemma measurePreserving_sub_right_Ioo (a b c : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t - c)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (a - c) (b - c))) := by
  have hpre : (fun t : ℝ ↦ t + (-c)) ⁻¹' Ioo (a - c) (b - c) = Ioo a b := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have h := (measurePreserving_add_right volume (-c)).restrict_preimage
    (s := Ioo (a - c) (b - c)) measurableSet_Ioo
  rw [hpre] at h; simpa only [← sub_eq_add_neg] using h

private lemma lintegral_enorm_sq_cauchy_schwarz {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have hsq := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
    (f := fun _ : α ↦ (1 : ℝ≥0∞)) aemeasurable_const hf) (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at hsq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  simpa only [ENNReal.rpow_two] using hsq

private lemma setLIntegral_Ioi_inv_pow {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 < k) :
    ∫⁻ u in Ioi c, (ENNReal.ofReal (u ^ k))⁻¹ =
      ENNReal.ofReal ((k - 1 : ℝ)⁻¹) * (ENNReal.ofReal (c ^ (k - 1)))⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by have : (1 : ℝ) < k := Nat.one_lt_cast.mpr hk; linarith
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ ENNReal.ofReal (u ^ (-(k : ℝ))))
      fun u hu ↦ by dsimp only; rw [← ENNReal.ofReal_inv_of_pos (pow_pos (hc.trans hu) k),
        Real.rpow_neg (hc.trans hu).le, Real.rpow_natCast],
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ Real.rpow_nonneg (hc.trans hu).le _),
    integral_Ioi_rpow_of_lt (by linarith) hc]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [show -c ^ (-(k : ℝ) + 1) / (-(k : ℝ) + 1) = (k - 1 : ℝ)⁻¹ * (c ^ (k - 1))⁻¹ by
      rw [show -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) by linarith, Real.rpow_neg hc.le,
        Real.rpow_natCast, hcast, neg_div_neg_eq, div_eq_inv_mul],
    ENNReal.ofReal_mul (inv_nonneg.mpr hk1.le), ENNReal.ofReal_inv_of_pos (pow_pos hc _)]

private lemma lintegral_Ioo_mul_lintegral_Ioo_swap {L : ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x in Ioo (0 : ℝ) L, f x * ∫⁻ y in Ioo 0 x, g y =
      ∫⁻ y in Ioo (0 : ℝ) L, g y * ∫⁻ x in Ioo y L, f x := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 L)
  have hioo (x : ℝ) (hx : x ∈ Ioo 0 L) : ∫⁻ y in Ioo 0 x, g y = ∫⁻ y, (Iio x).indicator g y ∂μ := by
    rw [show Ioo (0 : ℝ) x = Iio x ∩ Ioo 0 L by
          ext y; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx.2⟩, fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩,
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  have hm_ind : Measurable fun p : ℝ × ℝ ↦ (Iio p.1).indicator g p.2 := by
    have heq : (fun p : ℝ × ℝ ↦ (Iio p.1).indicator g p.2) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ g p.2) := by
      ext p; by_cases h : p.2 < p.1 <;> simp [h]
    rw [heq]; exact (hg.comp measurable_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  calc
    _ = ∫⁻ x, (∫⁻ y, f x * (Iio x).indicator g y ∂μ) ∂μ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
          rw [hioo x hx, lintegral_const_mul _ (hg.indicator measurableSet_Iio)]
    _ = ∫⁻ y, (∫⁻ x, g y * (Ioi y).indicator f x ∂μ) ∂μ := by
          rw [lintegral_lintegral_swap ((hf.comp measurable_fst).mul hm_ind).aemeasurable]
          exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
            by_cases hxy : y < x <;> simp [hxy, mul_comm]
    _ = ∫⁻ y in Ioo (0 : ℝ) L, g y * ∫⁻ x in Ioo y L, f x :=
          setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
            rw [lintegral_const_mul _ (hf.indicator measurableSet_Ioi),
              lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
              show Ioi y ∩ Ioo 0 L = Ioo y L by
                ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
                exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hy.1.trans h1, h3⟩⟩]

end Helpers

/-! ### Unconstrained Bochner $H^1(a, b; H)$ and Peetre $K$-functional -/

section UnconstrainedKFunctional

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `HasBochnerH1 a b v w` states that `v ∈ H¹(a, b; H)` with derivative `w ∈ L²(a, b; H)`
satisfying `v t = v a + ∫ s in a..t, w s` for all `t ∈ [a, b]`. -/
def HasBochnerH1 (a b : ℝ) (v w : ℝ → H) : Prop :=
  MemLp w 2 (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, v t = v a + ∫ s in a..t, w s

theorem hasBochnerH1_iff (a b : ℝ) (v w : ℝ → H) :
    HasBochnerH1 a b v w ↔
      MemLp w 2 (volume.restrict (Ioo a b)) ∧ ∀ t ∈ Icc a b, v t = v a + ∫ s in a..t, w s :=
  Iff.rfl

/-- Constant functions belong to `H¹(a, b; H)` with derivative `0`. -/
theorem hasBochnerH1_const (a b : ℝ) (c : H) :
    HasBochnerH1 a b (fun _ ↦ c) (0 : ℝ → H) :=
  ⟨MemLp.zero, fun _ _ ↦ by simp⟩

/-- The zero function belongs to `H¹(a, b; H)` with derivative `0`. -/
theorem hasBochnerH1_zero (a b : ℝ) :
    HasBochnerH1 a b (0 : ℝ → H) (0 : ℝ → H) := hasBochnerH1_const a b 0

/-- The squared Peetre $K_2$-functional at scale `h` for $(L^2(a, b; H), H^1(a, b; H))$,
using the full $H^1$ squared norm `∫_a^b (‖g‖² + ‖g'‖²) dt`. -/
def kFuncSqH1 (a b h : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ⨅ (g : ℝ → H) (w : ℝ → H) (_ : HasBochnerH1 a b g w),
    (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
      ENNReal.ofReal (h ^ 2) * ((∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2) + (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2))

theorem kFuncSqH1_def (a b h : ℝ) (v : ℝ → H) :
    kFuncSqH1 a b h v = ⨅ (g : ℝ → H) (w : ℝ → H) (_ : HasBochnerH1 a b g w),
      (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
        ENNReal.ofReal (h ^ 2) * ((∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2) + (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2)) :=
  by rfl

/-- The squared $(1/2, 2)$ real-interpolation energy $\int_0^\infty K_2(h, v)^2 h^{-2}\,dh$ for
$H^{1/2}(a, b; H) = [H^1(a, b; H), L^2(a, b; H)]_{1/2, 2}$. -/
def kInterpHalfEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ h in Ioi (0 : ℝ), kFuncSqH1 a b h v / ENNReal.ofReal (h ^ 2)

theorem kInterpHalfEnergy_def (a b : ℝ) (v : ℝ → H) :
    kInterpHalfEnergy a b v = ∫⁻ h in Ioi (0 : ℝ), kFuncSqH1 a b h v / ENNReal.ofReal (h ^ 2) :=
  by rfl

@[simp] theorem kFuncSqH1_zero (a b h : ℝ) : kFuncSqH1 a b h (0 : ℝ → H) = 0 :=
  le_antisymm (iInf₂_le_of_le 0 0 (iInf_le_of_le (hasBochnerH1_zero a b) (by simp))) zero_le

@[simp] theorem kInterpHalfEnergy_zero (a b : ℝ) : kInterpHalfEnergy a b (0 : ℝ → H) = 0 := by
  simp [kInterpHalfEnergy_def]

/-- Any admissible decomposition `HasBochnerH1 a b g w` upper-bounds `kFuncSqH1`. -/
theorem kFuncSqH1_le {a b h : ℝ} {v g w : ℝ → H} (hgw : HasBochnerH1 a b g w) :
    kFuncSqH1 a b h v ≤ (∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
      ENNReal.ofReal (h ^ 2) * ((∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2) + (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2)) :=
  iInf₂_le_of_le g w (iInf_le _ hgw)

/-- Choosing `g = 0, w = 0` bounds `kFuncSqH1 a b h v` by the `L²` energy of `v`. -/
theorem kFuncSqH1_le_l2 (a b h : ℝ) (v : ℝ → H) :
    kFuncSqH1 a b h v ≤ ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
  simpa using kFuncSqH1_le (h := h) (v := v) (hasBochnerH1_zero a b)

/-- Almost-everywhere congruence for `kFuncSqH1`. -/
theorem kFuncSqH1_congr_ae {a b h : ℝ} {u v : ℝ → H}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    kFuncSqH1 a b h u = kFuncSqH1 a b h v := by
  simp only [kFuncSqH1_def]
  congr 1; ext g; congr 1; ext w; congr 1; ext _; congr 1
  exact lintegral_congr_ae (huv.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Almost-everywhere congruence for `kInterpHalfEnergy`. -/
theorem kInterpHalfEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) :
    kInterpHalfEnergy a b u = kInterpHalfEnergy a b v := by
  simp only [kInterpHalfEnergy_def, kFuncSqH1_congr_ae huv]

private lemma HasBochnerH1.continuousOn {a b : ℝ} (hab : a < b) {g w : ℝ → H}
    (hgw : HasBochnerH1 a b g w) : ContinuousOn g (Icc a b) := by
  have := isFiniteMeasure_Ioo a b
  have hint : IntegrableOn w (uIcc a b) volume := by
    rw [uIcc_of_le hab.le, IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact hgw.1.integrable one_le_two
  have hcont : ContinuousOn (fun t ↦ g a + ∫ s in a..t, w s) (Icc a b) :=
    continuousOn_const.add (by simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval hint)
  exact hcont.congr hgw.2

private lemma enorm_sq_bochner_h1_primitive_le {a b s t : ℝ} {g w : ℝ → H}
    (hgw : HasBochnerH1 a b g w) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖g t - g s‖ₑ ^ 2 ≤ ENNReal.ofReal (t - s) * ∫⁻ u in Ioo s t, ‖w u‖ₑ ^ 2 := by
  have := isFiniteMeasure_Ioo a b
  have hint_ioc : IntegrableOn w (Ioc a b) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hgw.1.integrable one_le_two
  have hint_iv : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable w volume x y :=
    fun x y hx hy ↦ intervalIntegrable_iff.mpr (hint_ioc.mono_set fun _ hu ↦
      ⟨(le_min hx.1 hy.1).trans_lt hu.1, hu.2.trans (max_le hx.2 hy.2)⟩)
  rw [show g t - g s = ∫ u in s..t, w u by
        rw [hgw.2 t ht, hgw.2 s hs, add_sub_add_left_eq_sub]
        exact intervalIntegral.integral_interval_sub_left
          (hint_iv a t ⟨le_rfl, hs.1.trans hs.2⟩ ht) (hint_iv a s ⟨le_rfl, hs.1.trans hs.2⟩ hs),
    intervalIntegral.integral_of_le hst]
  have hcs := lintegral_enorm_sq_cauchy_schwarz (volume.restrict (Ioc s t))
    (hgw.1.aestronglyMeasurable.mono_measure (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact Measure.restrict_mono
        (show Ioo s t ⊆ Ioo a b from fun _ hu ↦ ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩)
        le_rfl)).eNorm
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at hcs
  exact (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans
    (hcs.trans_eq (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]))

/-! #### Upper bound via even reflection across `a` and Steklov averaging -/

end UnconstrainedKFunctional

section ReflectionHelpers

private def reflectLeft {α : Type*} (a : ℝ) (v : ℝ → α) (t : ℝ) : α :=
  if a < t then v t else v (2 * a - t)

private lemma reflectLeft_of_gt {α : Type*} {a t : ℝ} (ht : a < t) (v : ℝ → α) :
    reflectLeft a v t = v t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma reflectLeft_of_le {α : Type*} {a t : ℝ} (ht : t ≤ a) (v : ℝ → α) :
    reflectLeft a v t = v (2 * a - t) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht)

private lemma stronglyMeasurable_reflectLeft {H : Type*} [TopologicalSpace H] (a : ℝ)
    {v : ℝ → H} (hv : StronglyMeasurable v) :
    StronglyMeasurable (reflectLeft a v) :=
  hv.ite measurableSet_Ioi (hv.comp_measurable (measurable_const.sub measurable_id))

end ReflectionHelpers

section UnconstrainedUpperLower

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
private lemma memLp_reflectLeft {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    MemLp (reflectLeft a v) 2 (volume.restrict (Ioo (2 * a - b) b)) := by
  have hsplit : Ioo (2 * a - b) b = Ioo (2 * a - b) a ∪ Ico a b := by
    ext t; simp only [mem_Ioo, mem_union, mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge t a).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hab⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
  have hdisj : Disjoint (Ioo (2 * a - b) a) (Ico a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hmp : MeasurePreserving (fun t : ℝ ↦ 2 * a - t)
      (volume.restrict (Ioo (2 * a - b) a)) (volume.restrict (Ioo a b)) := by
    simpa only [show 2 * a - a = a by ring, show 2 * a - (2 * a - b) = b by ring] using
      measurePreserving_sub_left_Ioo (2 * a) (2 * a - b) a
  have hmeas : AEStronglyMeasurable (reflectLeft a v)
      (volume.restrict (Ioo (2 * a - b) b)) := by
    rw [hsplit, Measure.restrict_union hdisj measurableSet_Ico]
    have hmL : AEStronglyMeasurable (reflectLeft a v) (volume.restrict (Ioo (2 * a - b) a)) :=
      (hv.aestronglyMeasurable.comp_measurePreserving hmp).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ (reflectLeft_of_le ht.2.le v).symm)
    have hmR : AEStronglyMeasurable (reflectLeft a v) (volume.restrict (Ico a b)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      exact hv.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦ (reflectLeft_of_gt ht.1 v).symm)
    exact hmL.add_measure hmR
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hint : ∫⁻ t in Ioo (2 * a - b) b, ‖reflectLeft a v t‖ₑ ^ 2 =
      2 * ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
    rw [hsplit, lintegral_union measurableSet_Ico hdisj]
    have h1 : ∫⁻ t in Ioo (2 * a - b) a, ‖reflectLeft a v t‖ₑ ^ 2 =
        ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
      rw [setLIntegral_congr_fun measurableSet_Ioo
        (g := fun t ↦ ‖v (2 * a - t)‖ₑ ^ 2)
        (fun t ht ↦ by dsimp only; rw [reflectLeft_of_le ht.2.le])]
      exact hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (2 * a)).measurableEmbedding
        (fun u ↦ ‖v u‖ₑ ^ 2)
    have h2 : ∫⁻ t in Ico a b, ‖reflectLeft a v t‖ₑ ^ 2 = ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [reflectLeft_of_gt ht.1]
    rw [h1, h2, two_mul]
  have hv_lt : ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 < ⊤ := by
    have h1 := hv.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hv.aestronglyMeasurable] at h1
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h1
  rw [hint]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by simp) hv_lt.ne)

omit [NormedSpace ℝ H] in
private lemma intervalIntegrable_reflectLeft {a b x y : ℝ} (hab : a < b)
    (hx : 2 * a - b ≤ x) (hy : x ≤ y) (hyb : y ≤ b) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable (reflectLeft a v) volume x y := by
  have := isFiniteMeasure_Ioo (2 * a - b) b
  have hint : IntegrableOn (reflectLeft a v) (Ioo (2 * a - b) b) volume :=
    (memLp_reflectLeft hab hv).integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy]
  exact hint.mono_set fun _ hu ↦ ⟨hx.trans_lt hu.1, hu.2.trans_le hyb⟩

private def reflSteklov (a h : ℝ) (v : ℝ → H) (t : ℝ) : H :=
  h⁻¹ • ∫ r in (0 : ℝ)..h, reflectLeft a v (t - r)

private def reflSteklovDeriv (a h : ℝ) (v : ℝ → H) (t : ℝ) : H :=
  h⁻¹ • (reflectLeft a v t - reflectLeft a v (t - h))

private lemma hasBochnerH1_reflSteklov {a b h : ℝ} (hab : a < b) (hh0 : 0 < h) (hhL : h < b - a)
    {v : ℝ → H} (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    HasBochnerH1 a b (reflSteklov a h v) (reflSteklovDeriv a h v) := by
  have hmem := memLp_reflectLeft hab hv
  refine ⟨((hmem.mono_measure (Measure.restrict_mono (show Ioo a b ⊆ Ioo (2 * a - b) b from
      fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩) le_rfl)).sub
      ((hmem.mono_measure (Measure.restrict_mono (show Ioo (a - h) (b - h) ⊆ Ioo (2 * a - b) b from
        fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) le_rfl)).comp_measurePreserving
        (measurePreserving_sub_right_Ioo a b h))).const_smul h⁻¹, fun t ht ↦ ?_⟩
  change h⁻¹ • ∫ r in (0 : ℝ)..h, reflectLeft a v (t - r) =
    h⁻¹ • (∫ r in (0 : ℝ)..h, reflectLeft a v (a - r)) +
    ∫ s in a..t, h⁻¹ • (reflectLeft a v s - reflectLeft a v (s - h))
  rw [intervalIntegral.integral_smul, ← smul_add]; congr 1
  have hint1 : IntervalIntegrable (reflectLeft a v) volume a t :=
    intervalIntegrable_reflectLeft hab (by linarith) ht.1 ht.2 hv
  have hint2 : IntervalIntegrable (fun s ↦ reflectLeft a v (s - h)) volume a t := by
    simpa only [sub_add_cancel] using (intervalIntegrable_reflectLeft hab
      (x := a - h) (y := t - h) (by linarith) (by linarith [ht.1]) (by linarith [ht.2])
        hv).comp_sub_right h
  have hsub1 : ∫ r in (0 : ℝ)..h, reflectLeft a v (t - r) =
      ∫ u in (t - h)..t, reflectLeft a v u := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (reflectLeft a v) t (a := 0) (b := h)
  have hsub2 : ∫ r in (0 : ℝ)..h, reflectLeft a v (a - r) =
      ∫ u in (a - h)..a, reflectLeft a v u := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (reflectLeft a v) a (a := 0) (b := h)
  rw [hsub1, hsub2, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_comp_sub_right (reflectLeft a v) h]
  have hi_ah_a := intervalIntegrable_reflectLeft hab (x := a - h) (y := a) (by linarith)
    (by linarith) hab.le hv
  have hi_ah_th := intervalIntegrable_reflectLeft hab (x := a - h) (y := t - h) (by linarith)
    (by linarith [ht.1]) (by linarith [ht.2]) hv
  have hi_th_t := intervalIntegrable_reflectLeft hab (x := t - h) (y := t)
    (by linarith [ht.1]) (by linarith) ht.2 hv
  have htot1 := intervalIntegral.integral_add_adjacent_intervals hi_ah_a hint1
  have htot2 := intervalIntegral.integral_add_adjacent_intervals hi_ah_th hi_th_t
  rw [← htot1] at htot2
  calc ∫ u in (t - h)..t, reflectLeft a v u
      = (∫ u in (a - h)..(t - h), reflectLeft a v u) + (∫ u in (t - h)..t, reflectLeft a v u) -
          (∫ u in (a - h)..(t - h), reflectLeft a v u) := by abel
    _ = (∫ u in (a - h)..a, reflectLeft a v u) + (∫ u in a..t, reflectLeft a v u) -
          (∫ u in (a - h)..(t - h), reflectLeft a v u) := by rw [htot2]
    _ = _ := by abel

private lemma reflSteklov_l2_le {a b h : ℝ} (hh0 : 0 < h)
    (hhL : h < b - a) {v₀ : ℝ → H} (hv₀_sm : StronglyMeasurable v₀) :
    ∫⁻ t in Ioo a b, ‖reflSteklov a h v₀ t‖ₑ ^ 2 ≤ 2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
  let E := reflectLeft a v₀
  have hE_sm := stronglyMeasurable_reflectLeft a hv₀_sm
  have hpoint : ∀ t ∈ Ioo a b, ‖reflSteklov a h v₀ t‖ₑ ^ 2 ≤
      (ENNReal.ofReal h)⁻¹ * ∫⁻ r in Ioo 0 h, ‖E (t - r)‖ₑ ^ 2 := fun t _ ↦ by
    change ‖h⁻¹ • ∫ r in (0 : ℝ)..h, E (t - r)‖ₑ ^ 2 ≤ _
    rw [eNorm_smul, mul_pow, intervalIntegral.integral_of_le hh0.le]
    have hcs := lintegral_enorm_sq_cauchy_schwarz (volume.restrict (Ioc 0 h))
      (f := fun r ↦ ‖E (t - r)‖ₑ)
      ((hE_sm.comp_measurable (measurable_const.sub measurable_id)).eNorm.aemeasurable)
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hcs
    have hsq1 : ‖∫ r in Ioc 0 h, E (t - r)‖ₑ ^ 2 ≤
        ENNReal.ofReal h * ∫⁻ r in Ioo 0 h, ‖E (t - r)‖ₑ ^ 2 :=
      (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans
        (hcs.trans_eq (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]))
    refine (mul_le_mul_right hsq1 _).trans_eq ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hh0.le), ENNReal.ofReal_inv_of_pos hh0, sq, mul_assoc,
      ← mul_assoc (ENNReal.ofReal h)⁻¹ (ENNReal.ofReal h) _,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh0).ne' ENNReal.ofReal_ne_top, one_mul]
  have hF_meas : Measurable fun p : ℝ × ℝ ↦ ‖E (p.1 - p.2)‖ₑ ^ 2 :=
    (hE_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
  have hEr_le : ∀ r ∈ Ioo 0 h,
      ∫⁻ t in Ioo a b, ‖E (t - r)‖ₑ ^ 2 ≤ 2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
    intro r hr
    rw [(measurePreserving_sub_right_Ioo a b r).lintegral_comp_emb
      (MeasurableEquiv.subRight r).measurableEmbedding (fun u ↦ ‖E u‖ₑ ^ 2)]
    have hsub : Ioo (a - r) (b - r) ⊆ Ioo (2 * a - b) a ∪ Ico a b := fun u hu ↦
      (lt_or_ge u a).imp (fun h ↦ ⟨by linarith [hu.1, hr.2], h⟩)
        (fun h ↦ ⟨h, by linarith [hu.2, hr.1]⟩)
    refine (lintegral_mono_set hsub).trans ?_
    rw [lintegral_union measurableSet_Ico
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioo (2 * a - b) a) (h2 : _ ∈ Ico a b) ↦
        not_lt_of_ge h2.1 h1.2)]
    have hL : ∫⁻ u in Ioo (2 * a - b) a, ‖E u‖ₑ ^ 2 = ∫⁻ u in Ioo a b, ‖v₀ u‖ₑ ^ 2 := by
      have hmp : MeasurePreserving (fun u : ℝ ↦ 2 * a - u)
          (volume.restrict (Ioo (2 * a - b) a)) (volume.restrict (Ioo a b)) := by
        simpa only [show 2 * a - a = a by ring, show 2 * a - (2 * a - b) = b by ring] using
          measurePreserving_sub_left_Ioo (2 * a) (2 * a - b) a
      rw [setLIntegral_congr_fun measurableSet_Ioo
        (g := fun u ↦ ‖v₀ (2 * a - u)‖ₑ ^ 2)
        (fun u hu ↦ by dsimp only; simp [E, reflectLeft_of_le hu.2.le])]
      exact hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (2 * a)).measurableEmbedding
        (fun u ↦ ‖v₀ u‖ₑ ^ 2)
    have hR : ∫⁻ u in Ico a b, ‖E u‖ₑ ^ 2 = ∫⁻ u in Ioo a b, ‖v₀ u‖ₑ ^ 2 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by simp [E, reflectLeft_of_gt hu.1]
    rw [hL, hR, two_mul]
  calc
    ∫⁻ t in Ioo a b, ‖reflSteklov a h v₀ t‖ₑ ^ 2
        ≤ ∫⁻ t in Ioo a b, (ENNReal.ofReal h)⁻¹ * ∫⁻ r in Ioo 0 h, ‖E (t - r)‖ₑ ^ 2 :=
          setLIntegral_mono' measurableSet_Ioo hpoint
    _ = (ENNReal.ofReal h)⁻¹ * ∫⁻ r in Ioo 0 h, ∫⁻ t in Ioo a b, ‖E (t - r)‖ₑ ^ 2 := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh0).ne'),
            lintegral_lintegral_swap hF_meas.aemeasurable]
    _ ≤ (ENNReal.ofReal h)⁻¹ * ∫⁻ _ in Ioo 0 h, 2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hEr_le) _
    _ = 2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm _ (ENNReal.ofReal h),
            ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh0).ne'
              ENNReal.ofReal_ne_top, one_mul]

private lemma reflSteklov_pointwise_bound [CompleteSpace H] {a b h : ℝ} (hab : a < b) (hh0 : 0 < h)
    (hhL : h < b - a) {v₀ : ℝ → H} (hv₀_mem : MemLp v₀ 2 (volume.restrict (Ioo a b)))
    (hv₀_sm : StronglyMeasurable v₀) :
    kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2) ≤
      (ENNReal.ofReal (h ^ 3))⁻¹ *
        (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h,
          ‖reflectLeft a v₀ t - reflectLeft a v₀ (t - r)‖ₑ ^ 2) +
      (ENNReal.ofReal (h ^ 2))⁻¹ *
        (∫⁻ t in Ioo a b, ‖reflectLeft a v₀ t - reflectLeft a v₀ (t - h)‖ₑ ^ 2) +
      2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
  let E := reflectLeft a v₀
  have hE_sm := stronglyMeasurable_reflectLeft a hv₀_sm
  have hK := kFuncSqH1_le (h := h) (v := v₀) (hasBochnerH1_reflSteklov hab hh0 hhL hv₀_mem)
  have hterm1 : ∫⁻ t in Ioo a b, ‖v₀ t - reflSteklov a h v₀ t‖ₑ ^ 2 ≤
      (ENNReal.ofReal h)⁻¹ * ∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, ‖E t - E (t - r)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh0).ne')]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hint_e : IntervalIntegrable (fun r ↦ E (t - r)) volume 0 h := by
      simpa only [sub_self, sub_sub_cancel] using (intervalIntegrable_reflectLeft hab
        (x := t - h) (y := t) (by linarith [ht.1]) (by linarith) ht.2.le hv₀_mem).comp_sub_left t
        |>.symm
    have hdiff : v₀ t - reflSteklov a h v₀ t = h⁻¹ • ∫ r in (0 : ℝ)..h, (E t - E (t - r)) := by
      have hconst : v₀ t = h⁻¹ • ∫ _ in (0 : ℝ)..h, v₀ t := by
        rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hh0.ne', one_smul]
      conv_lhs => rw [hconst]
      change (h⁻¹ • ∫ _ in (0 : ℝ)..h, v₀ t) - (h⁻¹ • ∫ r in (0 : ℝ)..h, E (t - r)) = _
      rw [← smul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hint_e]
      exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by
        rw [show E t = v₀ t from reflectLeft_of_gt ht.1 v₀])
    rw [hdiff, eNorm_smul, mul_pow, intervalIntegral.integral_of_le hh0.le]
    have hcs := lintegral_enorm_sq_cauchy_schwarz (volume.restrict (Ioc 0 h))
      (f := fun r ↦ ‖E t - E (t - r)‖ₑ) ((stronglyMeasurable_const.sub
        (hE_sm.comp_measurable (measurable_const.sub measurable_id))).eNorm.aemeasurable)
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at hcs
    have hsq1 : ‖∫ r in Ioc 0 h, (E t - E (t - r))‖ₑ ^ 2 ≤
        ENNReal.ofReal h * ∫⁻ r in Ioo 0 h, ‖E t - E (t - r)‖ₑ ^ 2 :=
      (pow_le_pow_left' (eNorm_integral_le_lintegral_eNorm _) 2).trans
        (hcs.trans_eq (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]))
    refine (mul_le_mul_right hsq1 _).trans_eq ?_
    rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr hh0.le), ENNReal.ofReal_inv_of_pos hh0, sq, mul_assoc,
      ← mul_assoc (ENNReal.ofReal h)⁻¹ (ENNReal.ofReal h) _,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh0).ne' ENNReal.ofReal_ne_top, one_mul]
  have hterm2 : ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖reflSteklovDeriv a h v₀ t‖ₑ ^ 2) =
      ∫⁻ t in Ioo a b, ‖E t - E (t - h)‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    change ENNReal.ofReal (h ^ 2) * ‖h⁻¹ • (E t - E (t - h))‖ₑ ^ 2 = _
    rw [eNorm_smul, mul_pow, ← mul_assoc, Real.eNorm_eq_ofReal (inv_nonneg.mpr hh0.le),
      ENNReal.ofReal_inv_of_pos hh0, ENNReal.ofReal_pow hh0.le, ← ENNReal.inv_pow,
      ENNReal.mul_inv_cancel (ENNReal.pow_ne_zero (ENNReal.ofReal_pos.mpr hh0).ne' 2)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]
  have hterm3 : ENNReal.ofReal (h ^ 2) * (∫⁻ t in Ioo a b, ‖reflSteklov a h v₀ t‖ₑ ^ 2) ≤
      ENNReal.ofReal (h ^ 2) * (2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) :=
    mul_le_mul_right (reflSteklov_l2_le hh0 hhL hv₀_sm) _
  have hK' : kFuncSqH1 a b h v₀ ≤
      (ENNReal.ofReal h)⁻¹ * (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, ‖E t - E (t - r)‖ₑ ^ 2) +
      (∫⁻ t in Ioo a b, ‖E t - E (t - h)‖ₑ ^ 2) +
      ENNReal.ofReal (h ^ 2) * (2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) := by
    refine hK.trans ?_
    rw [mul_add, add_comm (ENNReal.ofReal (h ^ 2) * ∫⁻ t in Ioo a b, ‖reflSteklov a h v₀ t‖ₑ ^ 2),
      ← add_assoc]
    exact add_le_add (add_le_add hterm1 hterm2.le) hterm3
  refine (ENNReal.div_le_div_right hK' _).trans_eq ?_
  rw [ENNReal.add_div, ENNReal.add_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm (∫⁻ t in Ioo a b, ‖E t - E (t - h)‖ₑ ^ 2) _, mul_comm (_ * _) _, ← mul_assoc,
    mul_comm (ENNReal.ofReal (h ^ 2) * _) _, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh0)).ne' ENNReal.ofReal_ne_top,
    one_mul]
  congr 3; rw [← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh0)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (sq_nonneg h),
    show h ^ 2 * h = h ^ 3 by ring]

/-- **Upper bound of the unconstrained $K$-functional equivalence on $H^{1/2}(a, b; H)$**:
for any `a < b` and `AEStronglyMeasurable` `v : ℝ → H` on `(a, b)`,
$$\int_0^\infty \frac{K_2(h, v)^2}{h^2}\,dh
  \le \bigl(2(b - a) + (b - a)^{-1}\bigr) \int_a^b \|v(t)\|^2\,dt
      + 3\,|v|_{H^{1/2}(a, b; H)}^2.$$ -/
theorem kInterpHalfEnergy_le [CompleteSpace H] {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    kInterpHalfEnergy a b v ≤
      ENNReal.ofReal (2 * (b - a) + (b - a)⁻¹) * (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) +
        3 * slobodeckijHalfEnergy a b v := by
  have hL : 0 < b - a := sub_pos.mpr hab
  by_cases hl2_top : (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) = ⊤
  · rw [hl2_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add]
    exact le_top
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  have hl2_eq : (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) = ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 :=
    lintegral_congr_ae (hv₀_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
  rw [kInterpHalfEnergy_congr_ae hv₀_ae, slobodeckijHalfEnergy_congr_ae hv₀_ae, hl2_eq]
  have hv₀_l2_ne_top : (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) ≠ ⊤ := hl2_eq ▸ hl2_top
  have hv₀_mem : MemLp v₀ 2 (volume.restrict (Ioo a b)) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hv₀_sm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hv₀_l2_ne_top
  let L := b - a
  have hsplit_Ioi : Ioi (0 : ℝ) = Ioo 0 L ∪ Ici L := by
    ext h; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h0 ↦ (lt_or_ge h L).imp (fun hl ↦ ⟨h0, hl⟩) id,
      fun h ↦ h.elim (·.1) (hL.trans_le ·)⟩
  rw [kInterpHalfEnergy_def, hsplit_Ioi, lintegral_union measurableSet_Ici
    (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 L) (h2 : _ ∈ Ici L) ↦ not_lt_of_ge h2 h1.2)]
  -- Large-h tail: h ≥ L uses g = 0, w = 0
  have htail : ∫⁻ h in Ici L, kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2) ≤
      ENNReal.ofReal L⁻¹ * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
    calc ∫⁻ h in Ici L, kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2)
        ≤ ∫⁻ h in Ici L, (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) * (ENNReal.ofReal (h ^ 2))⁻¹ :=
          setLIntegral_mono' measurableSet_Ici fun h _ ↦ by
            rw [div_eq_mul_inv]; exact mul_le_mul_left (kFuncSqH1_le_l2 a b h v₀) _
      _ = (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) * ∫⁻ h in Ioi L, (ENNReal.ofReal (h ^ 2))⁻¹ := by
            rw [lintegral_const_mul' _ _ hv₀_l2_ne_top,
              Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      _ = ENNReal.ofReal L⁻¹ * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
            rw [setLIntegral_Ioi_inv_pow hL (by decide : 1 < 2)]; norm_num
            rw [ENNReal.ofReal_inv_of_pos hL, mul_comm]
  -- Small-h part: 0 < h < L uses reflected Steklov averages
  let E : ℝ → H := reflectLeft a v₀
  have hE_sm : StronglyMeasurable E := stronglyMeasurable_reflectLeft a hv₀_sm
  let F : ℝ → ℝ → ℝ≥0∞ := fun t r ↦ ‖E t - E (t - r)‖ₑ ^ 2
  have hF_meas : Measurable fun p : ℝ × ℝ ↦ F p.1 p.2 :=
    ((hE_sm.comp_measurable measurable_fst).sub
      (hE_sm.comp_measurable (measurable_fst.sub measurable_snd))).eNorm.pow_const 2
  let G : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ t in Ioo a b, F t r
  have hG_meas : Measurable G := hF_meas.lintegral_prod_left'
  have hI1 : ∫⁻ h in Ioo (0 : ℝ) L, (ENNReal.ofReal (h ^ 3))⁻¹ *
        (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r) ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r := by
    simp_rw [show ∀ h : ℝ, (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r) = ∫⁻ r in Ioo 0 h, G r from
      fun _ ↦ lintegral_lintegral_swap hF_meas.aemeasurable]
    rw [lintegral_Ioo_mul_lintegral_Ioo_swap (f := fun h ↦ (ENNReal.ofReal (h ^ 3))⁻¹)
        ((measurable_id.pow_const 3).ennreal_ofReal.inv) hG_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    have hle : ∫⁻ h in Ioo r L, (ENNReal.ofReal (h ^ 3))⁻¹ ≤
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (r ^ 2))⁻¹ := by
      refine (lintegral_mono_set (show Ioo r L ⊆ Ioi r from fun _ hx ↦ hx.1)).trans_eq ?_
      have hc := setLIntegral_Ioi_inv_pow hr.1 (by decide : 1 < 3); norm_num at hc
      rw [hc, one_div]
    calc G r * ∫⁻ h in Ioo r L, (ENNReal.ofReal (h ^ 3))⁻¹
        ≤ G r * (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (r ^ 2))⁻¹) :=
          mul_le_mul_right hle _
      _ = ENNReal.ofReal (1 / 2) * ((ENNReal.ofReal (r ^ 2))⁻¹ * G r) := by ring
  -- Bound ∫_0^L r^{-2} G(r) dr ≤ 2 * |v₀|_{H^{1/2}(a, b)}^2
  have hG_slob : ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r ≤
      2 * slobodeckijHalfEnergy a b v₀ := by
    -- Split (a, b) into (a, a+r) (reflected across a) and [a+r, b) (direct shift)
    have hG_split : ∀ r ∈ Ioo (0 : ℝ) L, G r ≤
        (∫⁻ t in Ioo a (a + r), ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2) +
        (∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) := by
      intro r hr
      have hpart : Ioo a b = Ioo a (a + r) ∪ Ico (a + r) b := by
        ext t; simp only [mem_Ioo, mem_union, mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge t (a + r)).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [hr.2]⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨by linarith [hr.1], h2⟩)⟩
      dsimp only [G, F]; rw [hpart, lintegral_union measurableSet_Ico
        (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioo a (a + r)) (h2 : _ ∈ Ico (a + r) b) ↦
          not_lt_of_ge h2.1 h1.2),
        Measure.restrict_congr_set (Ioo_ae_eq_Ico (a := a + r) (b := b)).symm]
      refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
      · exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          dsimp only [E]; rw [reflectLeft_of_gt ht.1, reflectLeft_of_le (by linarith [ht.2])]
      · exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          dsimp only [E]; rw [reflectLeft_of_gt (by linarith [ht.1, hr.1]),
            reflectLeft_of_gt (by linarith [ht.1])]
    -- Integrate the second term: equals (1/2) |v₀|_{H^{1/2}}^2
    have hterm_direct : ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ *
          ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 ≤
        slobodeckijHalfEnergy a b v₀ := by
      calc _ ≤ ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ *
              ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 :=
            lintegral_mono_set fun _ (hr : _ ∈ Ioo 0 L) ↦ hr.1
        _ ≤ 2 * ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ *
              ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 :=
            le_mul_of_one_le_left zero_le one_le_two
        _ = slobodeckijHalfEnergy a b v₀ := (slobodeckijHalfEnergy_eq_shift hv₀_sm).symm
    -- Integrate the reflected term: change variables s = 2a - t + r ∈ (a, a+r) ⊆ (a, b),
    -- note |t - s| = |2(t - a) - r| ≤ r so r^{-2} ≤ (t - s)^{-2}!
    have hterm_refl : ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ *
          ∫⁻ t in Ioo a (a + r), ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2 ≤
        slobodeckijHalfEnergy a b v₀ := by
      let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo (q.1 - a) L}
      have hS_meas : MeasurableSet S :=
        (measurableSet_Ioo.preimage measurable_fst).inter
          ((measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const))
      let g₀ : ℝ × ℝ → ℝ≥0∞ :=
        fun q ↦ (ENNReal.ofReal (q.2 ^ 2))⁻¹ * ‖v₀ q.1 - v₀ (2 * a - (q.1 - q.2))‖ₑ ^ 2
      have hm_refl : Measurable (S.indicator g₀) :=
        ((((measurable_snd.pow_const 2).ennreal_ofReal.inv).mul
          (((hv₀_sm.comp_measurable measurable_fst).sub
            (hv₀_sm.comp_measurable
              (measurable_const.sub (measurable_fst.sub measurable_snd)))).eNorm.pow_const
            2)).indicator hS_meas)
      have hswap : ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ *
            ∫⁻ t in Ioo a (a + r), ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2 =
          ∫⁻ t in Ioo a b, ∫⁻ r in Ioo (t - a) L,
            (ENNReal.ofReal (r ^ 2))⁻¹ * ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2 := by
        let f : ℝ → ℝ → ℝ≥0∞ := fun t r ↦ S.indicator g₀ (t, r)
        have hLHS : ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ *
              ∫⁻ t in Ioo a (a + r), ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2 =
            ∫⁻ r, ∫⁻ t, f t r := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun r ↦ ?_
          by_cases hr : r ∈ Ioo 0 L
          · rw [indicator_of_mem hr, ← lintegral_const_mul' _ _
                (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr.1)).ne'),
              ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t ↦ ?_
            by_cases ht : t ∈ Ioo a (a + r)
            · have hmem : (t, r) ∈ S :=
                ⟨⟨ht.1, by linarith [ht.2, hr.2]⟩, ⟨by linarith [ht.2], hr.2⟩⟩
              dsimp only [f]; rw [indicator_of_mem ht, indicator_of_mem hmem]
            · have hnmem : (t, r) ∉ S := fun ⟨h1, h2⟩ ↦ ht ⟨h1.1, by linarith [h2.1]⟩
              dsimp only [f]; rw [indicator_of_notMem ht, indicator_of_notMem hnmem]
          · rw [indicator_of_notMem hr]
            symm; refine (lintegral_eq_zero_iff
              (hm_refl.comp (measurable_id.prodMk measurable_const))).2
              (Eventually.of_forall fun t ↦ ?_)
            have hnmem : (t, r) ∉ S := fun ⟨h1, h2⟩ ↦ hr ⟨by linarith [h1.1, h2.1], h2.2⟩
            exact indicator_of_notMem hnmem g₀
        have hRHS : ∫⁻ t in Ioo a b, ∫⁻ r in Ioo (t - a) L,
              (ENNReal.ofReal (r ^ 2))⁻¹ * ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2 =
            ∫⁻ t, ∫⁻ r, f t r := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Ioo a b
          · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun r ↦ ?_
            by_cases hr : r ∈ Ioo (t - a) L
            · have hmem : (t, r) ∈ S := ⟨ht, hr⟩
              dsimp only [f]; rw [indicator_of_mem hr, indicator_of_mem hmem]
            · have hnmem : (t, r) ∉ S := fun ⟨_, h2⟩ ↦ hr h2
              dsimp only [f]; rw [indicator_of_notMem hr, indicator_of_notMem hnmem]
          · rw [indicator_of_notMem ht]
            symm; refine (lintegral_eq_zero_iff
              (hm_refl.comp (measurable_const.prodMk measurable_id))).2
              (Eventually.of_forall fun r ↦ ?_)
            have hnmem : (t, r) ∉ S := fun ⟨h1, _⟩ ↦ ht h1
            exact indicator_of_notMem hnmem g₀
        have hm_swap : Measurable (Function.uncurry fun r t ↦ f t r) :=
          hm_refl.comp measurable_swap
        rw [hLHS, hRHS, lintegral_lintegral_swap hm_swap.aemeasurable]
      rw [hswap, slobodeckijHalfEnergy_def]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      -- Change variable s = 2a - t + r = r + (2a - t)
      have hmp : MeasurePreserving (fun r : ℝ ↦ r + (2 * a - t))
          (volume.restrict (Ioo (t - a) L)) (volume.restrict (Ioo a (2 * a - t + L))) := by
        have hpre : (fun r : ℝ ↦ r + (2 * a - t)) ⁻¹' Ioo a (2 * a - t + L) = Ioo (t - a) L := by
          ext r; simp only [mem_preimage, mem_Ioo]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        simpa only [hpre] using (measurePreserving_add_right volume (2 * a - t)).restrict_preimage
          (s := Ioo a (2 * a - t + L)) measurableSet_Ioo
      have hpoint : ∫⁻ r in Ioo (t - a) L,
            (ENNReal.ofReal (r ^ 2))⁻¹ * ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2 ≤
          ∫⁻ r in Ioo (t - a) L,
            ‖v₀ t - v₀ (r + (2 * a - t))‖ₑ ^ 2 / ENNReal.ofReal ((t - (r + (2 * a - t))) ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        rw [show 2 * a - (t - r) = r + (2 * a - t) by ring, div_eq_mul_inv, mul_comm]
        refine mul_le_mul_right ?_ _
        have hts_le : (t - (r + (2 * a - t))) ^ 2 ≤ r ^ 2 := by
          have h1 : t - (r + (2 * a - t)) = 2 * (t - a) - r := by ring
          rw [h1]; nlinarith [ht.1, hr.1]
        rcases eq_or_ne (t - (r + (2 * a - t))) 0 with h0 | hne
        · rw [h0, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]; exact le_top
        · exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hts_le)
      refine hpoint.trans ?_
      rw [hmp.lintegral_comp_emb (MeasurableEquiv.addRight (2 * a - t)).measurableEmbedding
        (fun s ↦ ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))]
      exact lintegral_mono_set fun s hs ↦ ⟨hs.1, by linarith [hs.2, ht.1]⟩
    have hm_dir : Measurable fun r : ℝ ↦ (ENNReal.ofReal (r ^ 2))⁻¹ *
        ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 := by
      refine ((measurable_id.pow_const 2).ennreal_ofReal.inv).mul ?_
      have hm : Measurable fun p : ℝ × ℝ ↦
          {q : ℝ × ℝ | a + q.1 < q.2 ∧ q.2 < b}.indicator
            (fun q ↦ ‖v₀ q.2 - v₀ (q.2 - q.1)‖ₑ ^ 2) p :=
        (((hv₀_sm.comp_measurable measurable_snd).sub
          (hv₀_sm.comp_measurable (measurable_snd.sub measurable_fst))).eNorm.pow_const
          2).indicator
          ((measurableSet_lt (measurable_const.add measurable_fst) measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const))
      have heq : (fun r : ℝ ↦ ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) =
          fun r : ℝ ↦ ∫⁻ t, {q : ℝ × ℝ | a + q.1 < q.2 ∧ q.2 < b}.indicator
            (fun q ↦ ‖v₀ q.2 - v₀ (q.2 - q.1)‖ₑ ^ 2) (r, t) := by
        ext r; rw [← lintegral_indicator measurableSet_Ioo]
        exact lintegral_congr fun t ↦ by by_cases ht : a + r < t ∧ t < b <;> simp [ht, mem_Ioo]
      rw [heq]; exact hm.lintegral_prod_right'
    calc ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r
        ≤ ∫⁻ r in Ioo (0 : ℝ) L,
            (((ENNReal.ofReal (r ^ 2))⁻¹ *
                ∫⁻ t in Ioo a (a + r), ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2) +
              ((ENNReal.ofReal (r ^ 2))⁻¹ *
                ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2)) :=
          setLIntegral_mono' measurableSet_Ioo fun r hr ↦ by
            rw [← mul_add]; exact mul_le_mul_right (hG_split r hr) _
      _ = (∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ *
              ∫⁻ t in Ioo a (a + r), ‖v₀ t - v₀ (2 * a - (t - r))‖ₑ ^ 2) +
          (∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ *
              ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) :=
          lintegral_add_right _ hm_dir
      _ ≤ slobodeckijHalfEnergy a b v₀ + slobodeckijHalfEnergy a b v₀ :=
          add_le_add hterm_refl hterm_direct
      _ = 2 * slobodeckijHalfEnergy a b v₀ := (two_mul _).symm
  have hmG2 : Measurable fun h : ℝ ↦ (ENNReal.ofReal (h ^ 2))⁻¹ * G h :=
    ((measurable_id.pow_const 2).ennreal_ofReal.inv).mul hG_meas
  have hsmall : ∫⁻ h in Ioo (0 : ℝ) L, kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2) ≤
      3 * slobodeckijHalfEnergy a b v₀ +
        ENNReal.ofReal (2 * L) * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
    calc ∫⁻ h in Ioo (0 : ℝ) L, kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2)
        ≤ ∫⁻ h in Ioo (0 : ℝ) L,
            (((ENNReal.ofReal (h ^ 3))⁻¹ * (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r) +
              (ENNReal.ofReal (h ^ 2))⁻¹ * G h) + 2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo fun _ hh ↦
            reflSteklov_pointwise_bound hab hh.1 hh.2 hv₀_mem hv₀_sm
      _ = (∫⁻ h in Ioo (0 : ℝ) L,
              (ENNReal.ofReal (h ^ 3))⁻¹ * (∫⁻ t in Ioo a b, ∫⁻ r in Ioo 0 h, F t r)) +
          (∫⁻ h in Ioo (0 : ℝ) L, (ENNReal.ofReal (h ^ 2))⁻¹ * G h) +
          (∫⁻ _ in Ioo (0 : ℝ) L, 2 * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) := by
          rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hmG2]
      _ ≤ ENNReal.ofReal (1 / 2) * (∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r) +
          (∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r) +
          ENNReal.ofReal (2 * L) * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
          refine add_le_add (add_le_add hI1 le_rfl) (le_of_eq ?_)
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
      _ = ENNReal.ofReal (3 / 2) * (∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r) +
          ENNReal.ofReal (2 * L) * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
          congr 1
          set X := ∫⁻ r in Ioo (0 : ℝ) L, (ENNReal.ofReal (r ^ 2))⁻¹ * G r
          calc ENNReal.ofReal (1 / 2) * X + X
              = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal 1) * X := by
                rw [add_mul, ENNReal.ofReal_one, one_mul]
            _ = ENNReal.ofReal (3 / 2) * X := by
                rw [← ENNReal.ofReal_add (by norm_num) zero_le_one]; norm_num
      _ ≤ ENNReal.ofReal (3 / 2) * (2 * slobodeckijHalfEnergy a b v₀) +
          ENNReal.ofReal (2 * L) * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 :=
          add_le_add (mul_le_mul_right hG_slob _) le_rfl
      _ = 3 * slobodeckijHalfEnergy a b v₀ +
          ENNReal.ofReal (2 * L) * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := by
          congr 1; rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc _ ≤ (3 * slobodeckijHalfEnergy a b v₀ +
          ENNReal.ofReal (2 * L) * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) +
        ENNReal.ofReal L⁻¹ * ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 := add_le_add hsmall htail
    _ = ENNReal.ofReal (2 * L + L⁻¹) * (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) +
        3 * slobodeckijHalfEnergy a b v₀ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]; ring

/-! #### Lower bound via direct integral-$K$-functional estimates -/

private lemma le_mul_kFuncSqH1 {a b h : ℝ} {v : ℝ → H} {c X : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hbd : ∀ g w, HasBochnerH1 a b g w →
      X ≤ c * ((∫⁻ t in Ioo a b, ‖v t - g t‖ₑ ^ 2) +
        ENNReal.ofReal (h ^ 2) * ((∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2) + (∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2)))) :
    X ≤ c * kFuncSqH1 a b h v := by
  have h1 : c⁻¹ * X ≤ kFuncSqH1 a b h v := le_iInf fun g ↦ le_iInf fun w ↦ le_iInf fun hgw ↦
    (mul_le_mul_right (hbd g w hgw) c⁻¹).trans_eq
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul])
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul] using mul_le_mul_right h1 c

/-- The `L²` energy on `(a, b)` is bounded by twice `kInterpHalfEnergy a b v` (using `h ∈ (1, ∞)`
where `min(1, h²) = 1`). -/
theorem l2Energy_le_kInterp {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) ≤ 2 * kInterpHalfEnergy a b v := by
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  have hl2_eq : (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) = ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 :=
    lintegral_congr_ae (hv₀_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
  rw [kInterpHalfEnergy_congr_ae hv₀_ae, hl2_eq]
  have hge1 : ∀ h ∈ Ioi (1 : ℝ), ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2 ≤ 2 * kFuncSqH1 a b h v₀ := by
    intro h hh
    refine le_mul_kFuncSqH1 (by norm_num) (by simp) fun g w hgw ↦ ?_
    have hgm : AEMeasurable (fun t : ℝ ↦ 2 * ‖g t‖ₑ ^ 2) (volume.restrict (Ioo a b)) :=
      ((((hgw.continuousOn hab).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).eNorm.pow_const 2).const_mul 2
    have h1 : (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) ≤
        (∫⁻ t in Ioo a b, 2 * ‖v₀ t - g t‖ₑ ^ 2) + (∫⁻ t in Ioo a b, 2 * ‖g t‖ₑ ^ 2) := by
      rw [← lintegral_add_right' _ hgm]
      exact lintegral_mono fun t ↦ by
        simpa only [sub_add_cancel] using enorm_add_sq_le (v₀ t - g t) (g t)
    refine h1.trans ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp), ← mul_add]
    refine mul_le_mul_right (add_le_add le_rfl ?_) 2
    have hh2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (h ^ 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith [mem_Ioi.mp hh])
    calc ∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2
        ≤ 1 * ((∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2) + ∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2) := by
          rw [one_mul]; exact le_self_add
      _ ≤ ENNReal.ofReal (h ^ 2) * ((∫⁻ t in Ioo a b, ‖g t‖ₑ ^ 2) + ∫⁻ t in Ioo a b, ‖w t‖ₑ ^ 2) :=
          mul_le_mul_left hh2 _
  have hint1 : ∫⁻ h in Ioi (1 : ℝ), (ENNReal.ofReal (h ^ 2))⁻¹ = 1 := by
    have hc := setLIntegral_Ioi_inv_pow zero_lt_one (by decide : 1 < 2); norm_num at hc; exact hc
  have hm_inv2 : Measurable fun h : ℝ ↦ (ENNReal.ofReal (h ^ 2))⁻¹ :=
    (measurable_id.pow_const 2).ennreal_ofReal.inv
  calc ∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2
      = (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) * ∫⁻ h in Ioi (1 : ℝ), (ENNReal.ofReal (h ^ 2))⁻¹ := by
        rw [hint1, mul_one]
    _ = ∫⁻ h in Ioi (1 : ℝ), (∫⁻ t in Ioo a b, ‖v₀ t‖ₑ ^ 2) * (ENNReal.ofReal (h ^ 2))⁻¹ :=
        (lintegral_const_mul _ hm_inv2).symm
    _ ≤ ∫⁻ h in Ioi (1 : ℝ), 2 * (kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2)) :=
        setLIntegral_mono' measurableSet_Ioi fun h hh ↦ by
          rw [div_eq_mul_inv, ← mul_assoc]; exact mul_le_mul_left (hge1 h hh) _
    _ ≤ ∫⁻ h in Ioi (0 : ℝ), 2 * (kFuncSqH1 a b h v₀ / ENNReal.ofReal (h ^ 2)) :=
        lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
    _ = 2 * kInterpHalfEnergy a b v₀ := by
        rw [lintegral_const_mul' _ _ (by simp), kInterpHalfEnergy_def]

private lemma slobodeckijHalfEnergy_shift_le_kFuncSqH1 {a b r : ℝ} (hab : a < b) (hr0 : 0 < r)
    {v₀ : ℝ → H} (hv₀_sm : StronglyMeasurable v₀) :
    ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 ≤ 8 * kFuncSqH1 a b r v₀ := by
  refine le_mul_kFuncSqH1 (by norm_num) (by simp) fun g w hgw ↦ ?_
  have hg_ae : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    ((hgw.continuousOn hab).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hsub1 : Ioo (a + r) b ⊆ Ioo a b := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hsub2 : Ioo a (b - r) ⊆ Ioo a b := fun _ ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hmp_r : MeasurePreserving (fun t : ℝ ↦ t - r)
      (volume.restrict (Ioo (a + r) b)) (volume.restrict (Ioo a (b - r))) := by
    simpa only [add_sub_cancel_right] using measurePreserving_sub_right_Ioo (a + r) b r
  have hm1 : AEMeasurable (fun t : ℝ ↦ 4 * ‖v₀ t - g t‖ₑ ^ 2)
      (volume.restrict (Ioo (a + r) b)) := (((hv₀_sm.aestronglyMeasurable.sub
    (hg_ae.mono_measure (Measure.restrict_mono hsub1 le_rfl))).eNorm.pow_const 2).const_mul 4)
  have hm2 : AEMeasurable (fun t : ℝ ↦ 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2)
      (volume.restrict (Ioo (a + r) b)) :=
    ((((hv₀_sm.comp_measurable (measurable_id.sub measurable_const)).aestronglyMeasurable.sub
      ((hg_ae.mono_measure (Measure.restrict_mono hsub2 le_rfl)).comp_measurePreserving
        hmp_r)).eNorm.pow_const 2).const_mul 4)
  have hm12 : AEMeasurable
      (fun t : ℝ ↦ 4 * ‖v₀ t - g t‖ₑ ^ 2 + 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2)
      (volume.restrict (Ioo (a + r) b)) := hm1.add hm2
  have hsplit : (∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) ≤
      (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ t - g t‖ₑ ^ 2) +
      (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2) +
      (∫⁻ t in Ioo (a + r) b, 2 * ‖g t - g (t - r)‖ₑ ^ 2) := by
    rw [← lintegral_add_left' hm1, ← lintegral_add_left' hm12]
    refine lintegral_mono fun t ↦ ?_
    rw [show v₀ t - v₀ (t - r) =
        ((v₀ t - g t) - (v₀ (t - r) - g (t - r))) + (g t - g (t - r)) by abel]
    exact (enorm_add_sq_le _ _).trans
      ((add_le_add (mul_le_mul_right (enorm_sub_sq_le _ _) 2) le_rfl).trans_eq (by ring))
  have hT1 : (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ t - g t‖ₑ ^ 2) ≤
      4 * ∫⁻ t in Ioo a b, ‖v₀ t - g t‖ₑ ^ 2 := by
    rw [lintegral_const_mul' _ _ (by simp)]; exact mul_le_mul_right (lintegral_mono_set hsub1) 4
  have hT2 : (∫⁻ t in Ioo (a + r) b, 4 * ‖v₀ (t - r) - g (t - r)‖ₑ ^ 2) ≤
      4 * ∫⁻ t in Ioo a b, ‖v₀ t - g t‖ₑ ^ 2 := by
    rw [lintegral_const_mul' _ _ (by simp), hmp_r.lintegral_comp_emb
        (MeasurableEquiv.subRight r).measurableEmbedding (fun u ↦ ‖v₀ u - g u‖ₑ ^ 2)]
    exact mul_le_mul_right (lintegral_mono_set hsub2) 4
  have hT3 : (∫⁻ t in Ioo (a + r) b, 2 * ‖g t - g (t - r)‖ₑ ^ 2) ≤
      2 * ENNReal.ofReal (r ^ 2) * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 := by
    rcases exists_sm_ae_eq hgw.1.aestronglyMeasurable with ⟨w₀, hw₀_sm, hw₀_ae⟩
    have hm_w : Measurable fun p : ℝ × ℝ ↦ ‖w₀ (p.1 - p.2)‖ₑ ^ 2 :=
      (hw₀_sm.comp_measurable (measurable_fst.sub measurable_snd)).eNorm.pow_const 2
    have hw_ae_int : (∫⁻ u in Ioo a b, ‖w₀ u‖ₑ ^ 2) = ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 :=
      lintegral_congr_ae (hw₀_ae.symm.mono fun _ hu ↦ by dsimp only; rw [hu])
    calc
      _ ≤ ∫⁻ t in Ioo (a + r) b, 2 * ENNReal.ofReal r * ∫⁻ ξ in Ioo 0 r, ‖w₀ (t - ξ)‖ₑ ^ 2 :=
            setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
              have hbd := enorm_sq_bochner_h1_primitive_le (s := t - r) (t := t) hgw
                ⟨by linarith [ht.1], by linarith [ht.2]⟩ (Ioo_subset_Icc_self (hsub1 ht))
                (by linarith)
              rw [sub_sub_cancel] at hbd
              have hmp_ξ : MeasurePreserving (fun ξ : ℝ ↦ t - ξ)
                  (volume.restrict (Ioo 0 r)) (volume.restrict (Ioo (t - r) t)) := by
                simpa only [sub_zero] using measurePreserving_sub_left_Ioo t 0 r
              have hw_eq : (∫⁻ u in Ioo (t - r) t, ‖w u‖ₑ ^ 2) =
                  ∫⁻ ξ in Ioo 0 r, ‖w₀ (t - ξ)‖ₑ ^ 2 :=
                (lintegral_congr_ae (hw₀_ae.filter_mono (ae_mono (Measure.restrict_mono
                    (show Ioo (t - r) t ⊆ Ioo a b from
                      fun _ hu ↦ ⟨by linarith [ht.1, hu.1], hu.2.trans ht.2⟩) le_rfl))
                  |>.mono fun _ hu ↦ by rw [hu])).trans
                  (hmp_ξ.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding
                    (fun u ↦ ‖w₀ u‖ₑ ^ 2)).symm
              rw [hw_eq] at hbd; rw [mul_assoc]; exact mul_le_mul_right hbd 2
      _ = 2 * ENNReal.ofReal r * ∫⁻ ξ in Ioo 0 r, ∫⁻ t in Ioo (a + r) b, ‖w₀ (t - ξ)‖ₑ ^ 2 := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top),
              lintegral_lintegral_swap hm_w.aemeasurable]
      _ ≤ 2 * ENNReal.ofReal r * ∫⁻ _ in Ioo 0 r, ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun ξ hξ ↦ by
              rw [(measurePreserving_sub_right_Ioo (a + r) b ξ).lintegral_comp_emb
                  (MeasurableEquiv.subRight ξ).measurableEmbedding (fun u ↦ ‖w₀ u‖ₑ ^ 2),
                ← hw_ae_int]
              exact lintegral_mono_set (show Ioo (a + r - ξ) (b - ξ) ⊆ Ioo a b from
                fun _ hu ↦ ⟨by linarith [hu.1, hξ.2], by linarith [hu.2, hξ.1]⟩)) _
      _ = 2 * ENNReal.ofReal (r ^ 2) * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2 := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, sq, ENNReal.ofReal_mul hr0.le]; ring
  refine (hsplit.trans (add_le_add (add_le_add hT1 hT2) hT3)).trans ?_
  rw [mul_assoc 2, show ∀ x y : ℝ≥0∞, 4 * x + 4 * x + 2 * y = 8 * x + 2 * y by intro _ _; ring,
    mul_add]
  refine add_le_add le_rfl ?_
  calc 2 * (ENNReal.ofReal (r ^ 2) * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2)
      ≤ 8 * (ENNReal.ofReal (r ^ 2) * ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2) :=
        mul_le_mul_left (by norm_num) _
    _ ≤ 8 * (ENNReal.ofReal (r ^ 2) *
          ((∫⁻ u in Ioo a b, ‖g u‖ₑ ^ 2) + ∫⁻ u in Ioo a b, ‖w u‖ₑ ^ 2)) :=
        mul_le_mul_right (mul_le_mul_right le_add_self _) _

/-- Slobodeckij energy is bounded by `16` times the unconstrained $(1/2, 2)$ $K$-interpolation
energy. -/
theorem slobodeckijHalfEnergy_le_kInterp_unconstrained {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergy a b v ≤ 16 * kInterpHalfEnergy a b v := by
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀_sm, hv₀_ae⟩
  rw [slobodeckijHalfEnergy_congr_ae hv₀_ae, kInterpHalfEnergy_congr_ae hv₀_ae,
    slobodeckijHalfEnergy_eq_shift hv₀_sm]
  have hmono :
      (∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ *
          ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2) ≤
        ∫⁻ r in Ioi (0 : ℝ), 8 * (kFuncSqH1 a b r v₀ / ENNReal.ofReal (r ^ 2)) :=
    setLIntegral_mono' measurableSet_Ioi fun r hr ↦ by
      rw [div_eq_mul_inv, ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ 2))⁻¹ _]
      exact mul_le_mul_left (slobodeckijHalfEnergy_shift_le_kFuncSqH1 hab hr hv₀_sm) _
  refine (mul_le_mul_right hmono 2).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by simp), kInterpHalfEnergy_def]; ring

/-- **Lower bound of the unconstrained $K$-functional equivalence on $H^{1/2}(a, b; H)$**:
$$\int_a^b \|v(t)\|^2\,dt + |v|_{H^{1/2}(a, b; H)}^2
  \le 18 \int_0^\infty \frac{K_2(h, v)^2}{h^2}\,dh$$
with universal constant `18` independent of `b - a` and `H`. -/
theorem l2_add_slobodeckijHalfEnergy_le_kInterp {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) + slobodeckijHalfEnergy a b v ≤ 18 * kInterpHalfEnergy a b v := by
  calc (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) + slobodeckijHalfEnergy a b v
      ≤ 2 * kInterpHalfEnergy a b v + 16 * kInterpHalfEnergy a b v :=
        add_le_add (l2Energy_le_kInterp hab hv)
          (slobodeckijHalfEnergy_le_kInterp_unconstrained hab hv)
    _ = 18 * kInterpHalfEnergy a b v := by ring

/-- Witness separating unconstrained `H^{1/2}(0, 1; ℝ)` from `H^{1/2}_{0,}(0, 1; ℝ)`: the constant
function `1` has finite unconstrained `K`-interpolation energy (`≤ 3`). -/
theorem kInterpHalfEnergy_const_one_Ioo_zero_one :
    kInterpHalfEnergy 0 1 (fun _ : ℝ ↦ (1 : ℝ)) ≠ ⊤ := by
  have hle := kInterpHalfEnergy_le (a := 0) (b := 1) zero_lt_one
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) _)
  have h1 : (∫⁻ _ in Ioo (0 : ℝ) 1, ‖(1 : ℝ)‖ₑ ^ 2) = 1 := by
    simp [Real.volume_Ioo]
  have h2 : slobodeckijHalfEnergy 0 1 (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    simp [slobodeckijHalfEnergy_def]
  rw [h1, h2, mul_zero, add_zero, mul_one] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

end UnconstrainedUpperLower

end MeasureTheory
