module

public import PaperLib.Probability.StochasticProcess.FractionalVolterraDrift
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional Brownian Motion: Pathwise Volterra Operators and Hölder Regularity

This module defines the pathwise Norros–Valkeila–Virtamo (1999) fractional Volterra operators
`fbmPathY`, `fbmPathM`, `fbmPathBFromM`, `fbmPathB`, `bmPathToY`, `yPathToFBM`, and
`bmPathToFBM`, establishes their linearity, scaling, integrability, and Hölder power-law bounds
on `[0, T]` across all Hurst parameters `0 < H < 1`, and proves pathwise continuity on `[0, T]`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.fbmPartialWeightDeriv`: partial derivative `∂_s w_H(t, s)` of the fractional
  weight kernel on `0 < s < t`.
* `ProbabilityTheory.fbmPathY`, `ProbabilityTheory.fbmPathM`,
  `ProbabilityTheory.fbmPathBFromM`, `ProbabilityTheory.fbmPathB`: forward pathwise operators
  mapping a fractional Brownian path `f` to `Y(f)`, the fundamental martingale path `M(f)`, and
  the underlying Brownian path `B(f)`.
* `ProbabilityTheory.bmPathToY`, `ProbabilityTheory.yPathToFBM`,
  `ProbabilityTheory.bmPathToFBM`: inverse pathwise Volterra operators recovering `Y(b)` and
  `W^H(b)` from a Brownian path `b`.
* `ProbabilityTheory.fbmPathY_abs_le_and_continuousOn`,
  `ProbabilityTheory.fbmPathM_abs_le_and_continuousOn`,
  `ProbabilityTheory.fbmPathBFromM_abs_le_and_continuousOn`,
  `ProbabilityTheory.fbmPathB_abs_le_and_continuousOn`,
  `ProbabilityTheory.bmPathToY_abs_le_and_continuousOn`,
  `ProbabilityTheory.bmPathToFBM_continuousOn`: power-law bounds and pathwise continuity on
  `Set.Icc 0 T` for Hölder input paths.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Pathwise Fractional Volterra Operators and Deterministic Abel Inversion -/

section PathwiseOperators

/-- Partial derivative `∂_s w_H(t, s)` of the fractional weight kernel `fbmWeightKernel H t s` on
`0 < s < t`. -/
noncomputable def fbmPartialWeightDeriv (H t s : ℝ) : ℝ :=
  fbmConstC1 H * (1 / 2 - H) *
    (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) - s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H))

theorem fbmPartialWeightDeriv_def (H t s : ℝ) :
    fbmPartialWeightDeriv H t s =
      fbmConstC1 H * (1 / 2 - H) *
        (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) - s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)) := by
  rfl

@[simp, grind =]
theorem fbmPartialWeightDeriv_apply (H t s : ℝ) :
    fbmPartialWeightDeriv H t s =
      fbmConstC1 H * (1 / 2 - H) *
        (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) - s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)) := by
  rfl

/-- Pathwise intermediate operator `Y_t(f) = ∫₀ᵗ s ^ (1 / 2 - H) df(s)` evaluated via
integration by parts without requiring differentiability of `f`. -/
noncomputable def fbmPathY (H : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else t ^ (1 / 2 - H) * f t - (1 / 2 - H) * ∫ s in Ioo 0 t, s ^ (-1 / 2 - H) * f s

theorem fbmPathY_def (H : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathY H f t =
      if t ≤ 0 then 0
      else t ^ (1 / 2 - H) * f t - (1 / 2 - H) * ∫ s in Ioo 0 t, s ^ (-1 / 2 - H) * f s := by
  rfl

@[simp, grind =]
theorem fbmPathY_of_le {H : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) : fbmPathY H f t = 0 := by
  rw [fbmPathY_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

theorem fbmPathY_apply_of_pos {H : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    fbmPathY H f t =
      t ^ (1 / 2 - H) * f t - (1 / 2 - H) * ∫ s in Ioo 0 t, s ^ (-1 / 2 - H) * f s := by
  rw [fbmPathY_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]

/-- Pathwise Norros–Valkeila–Virtamo martingale operator `M_t(f) = ∫₀ᵗ w_H(t, s) df(s)` split at
`t / 2` with boundary subtraction at `t` so the integral converges for Hölder paths. -/
noncomputable def fbmPathM (H : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    fbmWeightKernel H t (t / 2) * f t -
      (∫ s in Ioo 0 (t / 2), fbmPartialWeightDeriv H t s * f s) -
      ∫ s in Ioo (t / 2) t, fbmPartialWeightDeriv H t s * (f s - f t)

theorem fbmPathM_def (H : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathM H f t =
      if t ≤ 0 then 0
      else
        fbmWeightKernel H t (t / 2) * f t -
          (∫ s in Ioo 0 (t / 2), fbmPartialWeightDeriv H t s * f s) -
          ∫ s in Ioo (t / 2) t, fbmPartialWeightDeriv H t s * (f s - f t) := by
  rfl

@[simp, grind =]
theorem fbmPathM_of_le {H : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) : fbmPathM H f t = 0 := by
  rw [fbmPathM_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

theorem fbmPathM_apply_of_pos {H : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    fbmPathM H f t =
      fbmWeightKernel H t (t / 2) * f t -
        (∫ s in Ioo 0 (t / 2), fbmPartialWeightDeriv H t s * f s) -
        ∫ s in Ioo (t / 2) t, fbmPartialWeightDeriv H t s * (f s - f t) := by
  rw [fbmPathM_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]

/-- Pathwise transformation recovering a Brownian path from the fundamental martingale `m`:
`B_t(m) = (2 H / c_H) ∫₀ᵗ s ^ (H - 1 / 2) dm(s)` via integration by parts. -/
noncomputable def fbmPathBFromM (H : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    (2 * H / fbmConstCH H) *
      (t ^ (H - 1 / 2) * m t - (H - 1 / 2) * ∫ s in Ioo 0 t, s ^ (H - 3 / 2) * m s)

theorem fbmPathBFromM_def (H : ℝ) (m : ℝ → ℝ) (t : ℝ) :
    fbmPathBFromM H m t =
      if t ≤ 0 then 0
      else
        (2 * H / fbmConstCH H) *
          (t ^ (H - 1 / 2) * m t - (H - 1 / 2) * ∫ s in Ioo 0 t, s ^ (H - 3 / 2) * m s) := by
  rfl

@[simp, grind =]
theorem fbmPathBFromM_of_le {H : ℝ} {m : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) :
    fbmPathBFromM H m t = 0 := by
  rw [fbmPathBFromM_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

theorem fbmPathBFromM_apply_of_pos {H : ℝ} {m : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    fbmPathBFromM H m t =
      (2 * H / fbmConstCH H) *
        (t ^ (H - 1 / 2) * m t - (H - 1 / 2) * ∫ s in Ioo 0 t, s ^ (H - 3 / 2) * m s) := by
  rw [fbmPathBFromM_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]

/-- Direct pathwise map from a fractional Brownian path `f` to its underlying Brownian path
`B_t(f) = fbmPathBFromM H (fbmPathM H f) t`. -/
noncomputable def fbmPathB (H : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  fbmPathBFromM H (fbmPathM H f) t

theorem fbmPathB_def (H : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathB H f t = fbmPathBFromM H (fbmPathM H f) t := by
  rfl

@[simp, grind =]
theorem fbmPathB_apply (H : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathB H f t = fbmPathBFromM H (fbmPathM H f) t := by
  rfl

/-- Inverse intermediate operator recovering `Y_u` from a Brownian path `b`:
`bmPathToY H b u = c_H ∫₀ᵘ (u - s) ^ (H - 1 / 2) s ^ (1 / 2 - H) db(s)` integrated by parts
with split at `u / 2`. -/
noncomputable def bmPathToY (H : ℝ) (b : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else
    fbmConstCH H *
      (b u - (1 / 2 - H) * u *
        ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
          ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)))

theorem bmPathToY_def (H : ℝ) (b : ℝ → ℝ) (u : ℝ) :
    bmPathToY H b u =
      if u ≤ 0 then 0
      else
        fbmConstCH H *
          (b u - (1 / 2 - H) * u *
            ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
              ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u))) := by
  rfl

@[simp, grind =]
theorem bmPathToY_of_le {H : ℝ} {b : ℝ → ℝ} {u : ℝ} (hu : u ≤ 0) : bmPathToY H b u = 0 := by
  rw [bmPathToY_def, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]

theorem bmPathToY_apply_of_pos {H : ℝ} {b : ℝ → ℝ} {u : ℝ} (hu : 0 < u) :
    bmPathToY H b u =
      fbmConstCH H *
        (b u - (1 / 2 - H) * u *
          ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
            ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u))) := by
  rw [bmPathToY_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu.not_ge)]

/-- Pathwise operator recovering `W^H_t` from the intermediate process `y`:
`yPathToFBM H y t = ∫₀ᵗ u ^ (H - 1 / 2) dy(u)` integrated by parts. -/
noncomputable def yPathToFBM (H : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else t ^ (H - 1 / 2) * y t - (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * y u

theorem yPathToFBM_def (H : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    yPathToFBM H y t =
      if t ≤ 0 then 0
      else t ^ (H - 1 / 2) * y t - (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * y u := by
  rfl

@[simp, grind =]
theorem yPathToFBM_of_le {H : ℝ} {y : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) : yPathToFBM H y t = 0 := by
  rw [yPathToFBM_def, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

theorem yPathToFBM_apply_of_pos {H : ℝ} {y : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    yPathToFBM H y t =
      t ^ (H - 1 / 2) * y t - (H - 1 / 2) * ∫ u in Ioo 0 t, u ^ (H - 3 / 2) * y u := by
  rw [yPathToFBM_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]

/-- Direct pathwise Volterra operator recovering `W^H_t` from a Brownian path `b`:
`bmPathToFBM H b t = yPathToFBM H (bmPathToY H b) t`. -/
noncomputable def bmPathToFBM (H : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  yPathToFBM H (bmPathToY H b) t

theorem bmPathToFBM_def (H : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    bmPathToFBM H b t = yPathToFBM H (bmPathToY H b) t := by
  rfl

@[simp, grind =]
theorem bmPathToFBM_apply (H : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    bmPathToFBM H b t = yPathToFBM H (bmPathToY H b) t := by
  rfl

/-! #### Scaling, integrability, linearity, and Hölder continuity of pathwise operators -/

private lemma integrableOn_Ioo_rpow_pos' {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ α) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
    (intervalIntegral.intervalIntegrable_rpow' hα)

private lemma integrableOn_Ioo_sub_rpow_pos' {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ α) (Ioo 0 t) := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ α) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ α) volume 0 t := by
    simpa only [sub_zero, sub_self] using (h1.comp_sub_left t).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h2

private lemma integral_Ioo_rpow_pos' {α t : ℝ} (hα : -1 < α) (ht : 0 < t) :
    (∫ s in Ioo 0 t, s ^ α) = t ^ (α + 1) / (α + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl hα), Real.zero_rpow (by linarith), sub_zero]

private lemma integrableOn_Ioo_rpow_mul_sub_rpow' {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * (t - s) ^ (b - 1)) (Ioo 0 t) := by
  have hint : IntegrableOn
      (fun s : ℝ ↦ |s - 0| ^ (a - 1) * |s - t| ^ (b - 1)) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith))
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  simp only [sub_zero, abs_of_pos hs.1, abs_sub_comm s t, abs_of_pos (sub_pos.mpr hs.2)]

private lemma integral_Ioo_scale {a b t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    (∫ s in Ioo (t * a) (t * b), g s) = t * ∫ x in Ioo a b, g (t * x) := by
  have himg : (fun x : ℝ ↦ t * x) '' Ioo a b = Ioo (t * a) (t * b) := by
    ext s; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨h ▸ mul_lt_mul_of_pos_left hx.1 ht,
        h ▸ mul_lt_mul_of_pos_left hx.2 ht⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s / t, ⟨(lt_div_iff₀ ht).mpr (by linarith),
        (div_lt_iff₀ ht).mpr (by linarith)⟩, mul_div_cancel₀ s ht.ne'⟩⟩
  have hinj : InjOn (fun x : ℝ ↦ t * x) (Ioo a b) := fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hd : ∀ x ∈ Ioo a b, HasDerivWithinAt (fun y : ℝ ↦ t * y) t (Ioo a b) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  simp_rw [smul_eq_mul, abs_of_pos ht, integral_const_mul]

private lemma integrableOn_Ioo_scale_iff {a b t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    IntegrableOn g (Ioo (t * a) (t * b)) ↔ IntegrableOn (fun x : ℝ ↦ g (t * x)) (Ioo a b) := by
  have himg : (fun x : ℝ ↦ t * x) '' Ioo a b = Ioo (t * a) (t * b) := by
    ext s; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨h ▸ mul_lt_mul_of_pos_left hx.1 ht,
        h ▸ mul_lt_mul_of_pos_left hx.2 ht⟩,
      fun ⟨hs1, hs2⟩ ↦ ⟨s / t, ⟨(lt_div_iff₀ ht).mpr (by linarith),
        (div_lt_iff₀ ht).mpr (by linarith)⟩, mul_div_cancel₀ s ht.ne'⟩⟩
  have hinj : InjOn (fun x : ℝ ↦ t * x) (Ioo a b) := fun _ _ _ _ h ↦ mul_left_cancel₀ ht.ne' h
  have hd : ∀ x ∈ Ioo a b, HasDerivWithinAt (fun y : ℝ ↦ t * y) t (Ioo a b) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj]
  simp_rw [smul_eq_mul, abs_of_pos ht]
  exact ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul t⁻¹)
    (fun x _ ↦ by change t⁻¹ * (t * g (t * x)) = g (t * x); simp [ht.ne']) measurableSet_Ioo,
    fun h ↦ h.const_mul t⟩

private lemma rpow_add_cancel_prod {x a b : ℝ} (hx : 0 < x) :
    x ^ a * x ^ b = x ^ (a + b) := (Real.rpow_add hx a b).symm

private lemma rpow_scale_pair {t s a b c : ℝ} (ht : 0 < t) (hs : 0 < s) (hst : s < t)
    (_h1 : s = t * (s / t)) (_h2 : t - s = t * (1 - s / t)) :
    s ^ a * (t - s) ^ b * s ^ c = t ^ (a + b + c) * ((s / t) ^ (a + c) * (1 - s / t) ^ b) ∧
    s ^ a * (t - s) ^ b * (t - s) ^ c =
      t ^ (a + b + c) * ((s / t) ^ a * (1 - s / t) ^ (b + c)) := by
  have hx0 : 0 < s / t := div_pos hs ht
  have h1x : 0 < 1 - s / t := sub_pos.mpr ((div_lt_one ht).mpr hst)
  have ht_pow : t ^ a * t ^ b * t ^ c = t ^ (a + b + c) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
  have hsa : s ^ a = t ^ a * (s / t) ^ a := by
    rw [← Real.mul_rpow ht.le hx0.le, mul_div_cancel₀ s ht.ne']
  have hsc : s ^ c = t ^ c * (s / t) ^ c := by
    rw [← Real.mul_rpow ht.le hx0.le, mul_div_cancel₀ s ht.ne']
  have htsb : (t - s) ^ b = t ^ b * (1 - s / t) ^ b := by
    rw [← Real.mul_rpow ht.le h1x.le, mul_sub, mul_one, mul_div_cancel₀ s ht.ne']
  have htsc : (t - s) ^ c = t ^ c * (1 - s / t) ^ c := by
    rw [← Real.mul_rpow ht.le h1x.le, mul_sub, mul_one, mul_div_cancel₀ s ht.ne']
  refine ⟨?_, ?_⟩
  · rw [hsa, htsb, hsc]
    have hx_pow : (s / t) ^ a * (s / t) ^ c = (s / t) ^ (a + c) := by rw [← Real.rpow_add hx0]
    linear_combination (1 - s / t) ^ b *
      ((s / t) ^ (a + c) * ht_pow + t ^ a * t ^ b * t ^ c * hx_pow)
  · rw [hsa, htsb, htsc]
    have h1x_pow : (1 - s / t) ^ b * (1 - s / t) ^ c = (1 - s / t) ^ (b + c) := by
      rw [← Real.rpow_add h1x]
    linear_combination (s / t) ^ a *
      ((1 - s / t) ^ (b + c) * ht_pow + t ^ a * t ^ b * t ^ c * h1x_pow)

private lemma holderOn_bound_zero {C : ℝ≥0} {γ T : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hγ : 0 ≤ γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t| ≤ (C : ℝ) * t ^ γ := by
  have h := hC.dist_le (x := t) (y := 0) ht ⟨le_rfl, ht.1.trans ht.2⟩
  rwa [Real.dist_eq, hf0, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg ht.1,
    Real.coe_toNNReal _ hγ] at h

private lemma holderOn_dist_le {C : ℝ≥0} {γ T : ℝ} {f : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hC : HolderOnWith C γ.toNNReal f (Icc 0 T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |f s - f t| ≤ (C : ℝ) * |s - t| ^ γ := by
  have h := hC.dist_le hs ht
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hγ] at h

/-- Linearity of `fbmPathY H · t` under scalar multiplication. -/
theorem fbmPathY_smul (H c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathY H (fun s ↦ c * f s) t = c * fbmPathY H f t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathY_of_le ht]
  · rw [fbmPathY_apply_of_pos ht, fbmPathY_apply_of_pos ht,
      show (fun s : ℝ ↦ s ^ (-1 / 2 - H) * (c * f s)) =
        fun s ↦ c * (s ^ (-1 / 2 - H) * f s) from funext fun s ↦ by ring,
      integral_const_mul]; ring

/-- Linearity of `fbmPathY H · t` under addition. -/
theorem fbmPathY_add {H : ℝ} {f g : ℝ → ℝ} {t : ℝ}
    (hf : t ≤ 0 ∨ IntegrableOn (fun s ↦ s ^ (-1 / 2 - H) * f s) (Ioo 0 t))
    (hg : t ≤ 0 ∨ IntegrableOn (fun s ↦ s ^ (-1 / 2 - H) * g s) (Ioo 0 t)) :
    fbmPathY H (fun s ↦ f s + g s) t = fbmPathY H f t + fbmPathY H g t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathY_of_le ht]
  · rw [fbmPathY_apply_of_pos ht, fbmPathY_apply_of_pos ht, fbmPathY_apply_of_pos ht,
      show (fun s : ℝ ↦ s ^ (-1 / 2 - H) * (f s + g s)) =
        fun s ↦ s ^ (-1 / 2 - H) * f s + s ^ (-1 / 2 - H) * g s from funext fun s ↦ by ring,
      integral_add (hf.resolve_left ht.not_ge) (hg.resolve_left ht.not_ge)]; ring

/-- Linearity of `fbmPathM H · t` under scalar multiplication. -/
theorem fbmPathM_smul (H c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fbmPathM H (fun s ↦ c * f s) t = c * fbmPathM H f t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathM_of_le ht]
  · rw [fbmPathM_apply_of_pos ht, fbmPathM_apply_of_pos ht,
      show (fun s ↦ fbmPartialWeightDeriv H t s * (c * f s)) =
        fun s ↦ c * (fbmPartialWeightDeriv H t s * f s) from funext fun s ↦ by ring,
      show (fun s ↦ fbmPartialWeightDeriv H t s * (c * f s - c * f t)) =
        fun s ↦ c * (fbmPartialWeightDeriv H t s * (f s - f t)) from funext fun s ↦ by ring,
      integral_const_mul, integral_const_mul]; ring

/-- Linearity of `fbmPathBFromM H · t` under scalar multiplication. -/
theorem fbmPathBFromM_smul (H c : ℝ) (m : ℝ → ℝ) (t : ℝ) :
    fbmPathBFromM H (fun s ↦ c * m s) t = c * fbmPathBFromM H m t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [fbmPathBFromM_of_le ht]
  · rw [fbmPathBFromM_apply_of_pos ht, fbmPathBFromM_apply_of_pos ht,
      show (fun s ↦ s ^ (H - 3 / 2) * (c * m s)) =
        fun s ↦ c * (s ^ (H - 3 / 2) * m s) from funext fun s ↦ by ring,
      integral_const_mul]; ring

/-- Linearity of `bmPathToY H · u` under scalar multiplication. -/
theorem bmPathToY_smul (H c : ℝ) (b : ℝ → ℝ) (u : ℝ) :
    bmPathToY H (fun s ↦ c * b s) u = c * bmPathToY H b u := by
  rcases le_or_gt u 0 with hu | hu
  · simp [bmPathToY_of_le hu]
  · rw [bmPathToY_apply_of_pos hu, bmPathToY_apply_of_pos hu,
      show (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (c * b s)) =
        fun s ↦ c * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) from funext fun s ↦ by ring,
      show (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (c * b s - c * b u)) =
        fun s ↦ c * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)) from
          funext fun s ↦ by ring,
      integral_const_mul, integral_const_mul]; ring

/-- Linearity of `bmPathToY H · u` under addition. -/
theorem bmPathToY_add {H : ℝ} {b₁ b₂ : ℝ → ℝ} {u : ℝ}
    (h1a : u ≤ 0 ∨
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₁ s) (Ioo 0 (u / 2)))
    (h1b : u ≤ 0 ∨
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₁ s - b₁ u))
        (Ioo (u / 2) u))
    (h2a : u ≤ 0 ∨
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₂ s) (Ioo 0 (u / 2)))
    (h2b : u ≤ 0 ∨
      IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₂ s - b₂ u))
        (Ioo (u / 2) u)) :
    bmPathToY H (fun s ↦ b₁ s + b₂ s) u = bmPathToY H b₁ u + bmPathToY H b₂ u := by
  rcases le_or_gt u 0 with hu | hu
  · simp [bmPathToY_of_le hu]
  · rw [bmPathToY_apply_of_pos hu, bmPathToY_apply_of_pos hu, bmPathToY_apply_of_pos hu,
      show (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₁ s + b₂ s)) =
        fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₁ s +
          (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b₂ s from funext fun s ↦ by ring,
      show (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₁ s + b₂ s - (b₁ u + b₂ u))) =
        fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₁ s - b₁ u) +
          (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b₂ s - b₂ u) from funext fun s ↦ by ring,
      integral_add (h1a.resolve_left hu.not_ge) (h2a.resolve_left hu.not_ge),
      integral_add (h1b.resolve_left hu.not_ge) (h2b.resolve_left hu.not_ge)]; ring

/-- Linearity of `yPathToFBM H · t` under scalar multiplication. -/
theorem yPathToFBM_smul (H c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    yPathToFBM H (fun u ↦ c * y u) t = c * yPathToFBM H y t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [yPathToFBM_of_le ht]
  · rw [yPathToFBM_apply_of_pos ht, yPathToFBM_apply_of_pos ht,
      show (fun u ↦ u ^ (H - 3 / 2) * (c * y u)) =
        fun u ↦ c * (u ^ (H - 3 / 2) * y u) from funext fun u ↦ by ring,
      integral_const_mul]; ring

/-- Linearity of `yPathToFBM H · t` under addition. -/
theorem yPathToFBM_add {H : ℝ} {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : t ≤ 0 ∨ IntegrableOn (fun u ↦ u ^ (H - 3 / 2) * y₁ u) (Ioo 0 t))
    (hy₂ : t ≤ 0 ∨ IntegrableOn (fun u ↦ u ^ (H - 3 / 2) * y₂ u) (Ioo 0 t)) :
    yPathToFBM H (fun u ↦ y₁ u + y₂ u) t = yPathToFBM H y₁ t + yPathToFBM H y₂ t := by
  rcases le_or_gt t 0 with ht | ht
  · simp [yPathToFBM_of_le ht]
  · rw [yPathToFBM_apply_of_pos ht, yPathToFBM_apply_of_pos ht, yPathToFBM_apply_of_pos ht,
      show (fun u ↦ u ^ (H - 3 / 2) * (y₁ u + y₂ u)) =
        fun u ↦ u ^ (H - 3 / 2) * y₁ u + u ^ (H - 3 / 2) * y₂ u from funext fun u ↦ by ring,
      integral_add (hy₁.resolve_left ht.not_ge) (hy₂.resolve_left ht.not_ge)]; ring

private lemma continuousOn_power_ibp {T α β C : ℝ} {m : ℝ → ℝ} (hT : 0 ≤ T)
    (hm_cont : ContinuousOn m (Icc 0 T)) (hm_le : ∀ t ∈ Icc 0 T, |m t| ≤ C * t ^ β)
    (hC : 0 ≤ C) (hαβ : 0 < α + β) {k : ℝ} (hk : 0 ≤ k) :
    (∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦ s ^ (α - 1) * m s) (Ioo 0 t)) ∧
    (∀ t ∈ Icc 0 T,
      |k * (t ^ α * m t - α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s)| ≤
        k * C * (1 + |α| / (α + β)) * t ^ (α + β)) ∧
    ContinuousOn (fun t : ℝ ↦
      if t ≤ 0 then 0 else k * (t ^ α * m t - α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s))
      (Icc 0 T) := by
  have hint : ∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦ s ^ (α - 1) * m s) (Ioo 0 t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    refine ((integrableOn_Ioo_rpow_pos' (α := α + β - 1) (by linarith) ht_pos).const_mul C).mono'
      (((by fun_prop : Measurable fun s : ℝ ↦ s ^ (α - 1)).aestronglyMeasurable).mul
        ((hm_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          ).aestronglyMeasurable measurableSet_Ioo))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    calc s ^ (α - 1) * |m s|
        ≤ s ^ (α - 1) * (C * s ^ β) :=
          mul_le_mul_of_nonneg_left (hm_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
            (Real.rpow_nonneg hs.1.le _)
      _ = C * s ^ (α + β - 1) := by
          rw [mul_left_comm, ← Real.rpow_add hs.1, show α - 1 + β = α + β - 1 by ring]
  have hbd : ∀ t ∈ Icc 0 T,
      |k * (t ^ α * m t - α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s)| ≤
        k * C * (1 + |α| / (α + β)) * t ^ (α + β) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [Ioo_self, setIntegral_empty, mul_zero, sub_zero]
      by_cases hα0 : α = 0
      · subst hα0
        rw [Real.zero_rpow (by linarith : (0 + β : ℝ) ≠ 0), Real.rpow_zero, one_mul, abs_mul,
          abs_of_nonneg hk, mul_zero]
        exact (mul_le_mul_of_nonneg_left (hm_le 0 ⟨le_rfl, hT⟩ |>.trans (by rw [Real.zero_rpow
          (by linarith : β ≠ 0), mul_zero])) hk).trans_eq (mul_zero k)
      · rw [Real.zero_rpow hα0, zero_mul, mul_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hk hC) (by positivity)) (Real.rpow_nonneg le_rfl _)
    rw [abs_mul, abs_of_nonneg hk]
    have h1 : |t ^ α * m t| ≤ C * t ^ (α + β) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
      exact (mul_le_mul_of_nonneg_left (hm_le t ht) (Real.rpow_nonneg ht_pos.le _)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add ht_pos])
    have h2 : |∫ s in Ioo 0 t, s ^ (α - 1) * m s| ≤ C * t ^ (α + β) / (α + β) := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae (hint t ht).norm
        ((integrableOn_Ioo_rpow_pos' (α := α + β - 1) (by linarith) ht_pos).const_mul C)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ ?_))).trans_eq ?_
      · dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        exact (mul_le_mul_of_nonneg_left (hm_le s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          (Real.rpow_nonneg hs.1.le _)).trans_eq
          (by rw [mul_left_comm, ← Real.rpow_add hs.1, show α - 1 + β = α + β - 1 by ring])
      · rw [integral_const_mul, integral_Ioo_rpow_pos' (α := α + β - 1) (by linarith) ht_pos,
          show α + β - 1 + 1 = α + β by ring]; ring
    have h2' : |α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s| ≤
        |α| * (C * t ^ (α + β) / (α + β)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hsub : |t ^ α * m t - α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s| ≤
        C * (1 + |α| / (α + β)) * t ^ (α + β) :=
      (abs_sub _ _).trans ((add_le_add h1 h2').trans_eq (by rw [div_eq_mul_inv]; ring))
    exact (mul_le_mul_of_nonneg_left hsub hk).trans_eq (by ring)
  refine ⟨hint, hbd, ?_⟩
  rcases eq_or_lt_of_le hT with rfl | _
  · simpa only [Icc_self] using continuousOn_singleton _ _
  have hprim : ContinuousOn (fun t : ℝ ↦ ∫ s in Ioo 0 t, s ^ (α - 1) * m s) (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (hint T ⟨hT, le_rfl⟩)) left_mem_uIcc
    rw [uIcc_of_le hT] at hp
    exact hp.congr fun t ht ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht0_pos
  · change Tendsto (fun t : ℝ ↦ if t ≤ 0 then 0 else
        k * (t ^ α * m t - α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s)) (𝓝[Icc 0 T] 0)
      (𝓝 ((fun t : ℝ ↦ if t ≤ 0 then 0 else
        k * (t ^ α * m t - α * ∫ s in Ioo 0 t, s ^ (α - 1) * m s)) 0))
    dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ k * C * (1 + |α| / (α + β)) * t ^ (α + β)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hk hC) (by positivity)) (Real.rpow_nonneg ht.1 _)
      · exact hbd t ht
    · simpa [Real.zero_rpow hαβ.ne'] using
        ((Real.continuousAt_rpow_const 0 (α + β) (Or.inr hαβ.le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Icc 0 T))).const_mul (k * C * (1 + |α| / (α + β)))
  have hpos : ∀ᶠ t in 𝓝[Icc 0 T] t₀, 0 < t := nhdsWithin_le_nhds (Ioi_mem_nhds ht0_pos)
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_
    (hpos.mono fun t ht ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge))
    (ite_eq_right_iff.mpr (fun h ↦ absurd h ht0_pos.not_ge))
  exact continuousWithinAt_const.mul
    (((Real.continuousAt_rpow_const t₀ α (Or.inl ht0_pos.ne')).continuousWithinAt.mul
      (hm_cont t₀ ht₀)).sub (continuousWithinAt_const.mul (hprim t₀ ht₀)))

/-- **Regularity and power-law bound for `fbmPathY`**: if `0 < H < 1`, `f 0 = 0`, and `f` is
`γ`-Hölder on `Icc 0 T` with `max 0 (H - 1 / 2) < γ`, then `fbmPathY H f` is continuous on
`Icc 0 T` and satisfies `|fbmPathY H f t| ≤ K * t ^ (1 / 2 - H + γ)` on `Icc 0 T` with a constant
`K` depending only on `H`, `γ`, and the Hölder constant of `f`. -/
theorem fbmPathY_abs_le_and_continuousOn {H T γ : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hf0 : f 0 = 0)
    (hγ0 : 0 < γ) (hγH : H - 1 / 2 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦ s ^ (-1 / 2 - H) * f s) (Ioo 0 t)) ∧
      (∀ t ∈ Icc 0 T,
        |fbmPathY H f t| ≤
          (C : ℝ) * (1 + |1 / 2 - H| / (1 / 2 - H + γ)) * t ^ (1 / 2 - H + γ)) ∧
      ContinuousOn (fbmPathY H f) (Icc 0 T) := by
  have h := continuousOn_power_ibp (T := T) (α := 1 / 2 - H) (β := γ) (C := (C : ℝ))
    hT (hhold.continuousOn (Real.toNNReal_pos.mpr hγ0))
    (fun t ht ↦ holderOn_bound_zero hf0 hγ0.le hhold ht) C.coe_nonneg (by linarith) zero_le_one
  have hexp : (1 / 2 - H) - 1 = -1 / 2 - H := by ring
  refine ⟨fun t ht ↦ by simpa only [hexp] using h.1 t ht, fun t ht ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [fbmPathY_of_le le_rfl, abs_zero]
      have : 0 < 1 / 2 - H + γ := by linarith
      exact mul_nonneg (mul_nonneg C.coe_nonneg (by positivity)) (Real.rpow_nonneg le_rfl _)
    · rw [fbmPathY_apply_of_pos ht_pos]
      simpa only [one_mul, hexp] using h.2.1 t ht
  · refine h.2.2.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp only; rw [fbmPathY_of_le le_rfl, ite_eq_left_iff.mpr (fun h' ↦ absurd le_rfl h')]
    · dsimp only
      rw [fbmPathY_apply_of_pos ht_pos, ite_eq_right_iff.mpr (fun h' ↦ absurd h' ht_pos.not_ge)]
      simp_rw [hexp]; ring

private lemma integrableOn_Ioo_rpow_mul_one_sub_half {a b : ℝ} (ha : -1 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * (1 - x) ^ b) (Ioo 0 (1 / 2)) := by
  refine ((integrableOn_Ioo_rpow_pos' ha (by norm_num)).const_mul
    (max 1 ((1 / 2 : ℝ) ^ b))).mono'
    ((by fun_prop : Measurable fun x : ℝ ↦ x ^ a * (1 - x) ^ b).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦ ?_))
  have hb_le : (1 - x) ^ b ≤ max 1 ((1 / 2 : ℝ) ^ b) := by
    rcases le_or_gt 0 b with hb | hb
    · exact (Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) hb).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hx.2]) hb.le).trans
        (le_max_right _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _), mul_comm]
  exact mul_le_mul_of_nonneg_right hb_le (Real.rpow_nonneg hx.1.le _)

private lemma integrableOn_Ioo_one_sub_rpow_half_one {a b : ℝ} (hb : -1 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * (1 - x) ^ b) (Ioo (1 / 2) 1) := by
  have himg : (fun y : ℝ ↦ 1 - y) '' Ioo 0 (1 / 2) = Ioo (1 / 2) 1 := by
    ext x; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hx ↦ ⟨1 - x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y _ ↦ by simpa using ((hasDerivAt_id y).const_sub 1).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ by linarith)]
  simp only [abs_neg, abs_one, one_smul, sub_sub_cancel]
  exact (integrableOn_Ioo_rpow_mul_one_sub_half hb).congr_fun
    (fun y _ ↦ by dsimp only; ring) measurableSet_Ioo

private lemma integrableOn_Ioo_scale_const_mul {a b t c : ℝ} (ht_pos : 0 < t)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn (fun s : ℝ ↦ c * g (s / t)) (Ioo (t * a) (t * b)) := by
  rw [integrableOn_Ioo_scale_iff ht_pos]
  have hc : IntegrableOn (fun x : ℝ ↦ c * g x) (Ioo a b) := hg.const_mul c
  exact hc.congr_fun (fun x _ ↦ by rw [mul_div_cancel_left₀ x ht_pos.ne']) measurableSet_Ioo

private lemma integral_Ioo_scale_const_mul {a b t c : ℝ} (ht_pos : 0 < t) (g : ℝ → ℝ) :
    (∫ s in Ioo (t * a) (t * b), c * g (s / t)) = c * t * ∫ x in Ioo a b, g x := by
  rw [integral_Ioo_scale ht_pos]
  simp_rw [mul_div_cancel_left₀ _ ht_pos.ne', integral_const_mul]; ring

private lemma split_rpow_kernel_engine {T γ p κ : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    {k : ℝ → ℝ → ℝ} {k₁ : ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hγ0 : 0 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T))
    (hk_meas : ∀ t : ℝ, Measurable (k t))
    (hk_scale : ∀ {t x : ℝ}, 0 < t → 0 < x → x < 1 → k t (t * x) = t ^ p * k₁ x)
    (hk1_meas : Measurable k₁)
    (hD1_int : IntegrableOn g₁ (Ioo 0 (1 / 2)))
    (hD2_int : IntegrableOn g₂ (Ioo (1 / 2) 1))
    (hg1_nn : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ g₁ x)
    (hg2_nn : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, 0 ≤ g₂ x)
    (hκ_nn : 0 ≤ κ) (hp_pos : 0 < p + 1 + γ)
    (hbd_l : ∀ {t s : ℝ}, t ∈ Icc 0 T → 0 < t → 0 < s → s < t →
      |k t s * f s| ≤ κ * (C : ℝ) * t ^ (p + γ) * g₁ (s / t))
    (hbd_r : ∀ {t s : ℝ}, t ∈ Icc 0 T → 0 < t → 0 < s → s < t →
      |k t s * (f s - f t)| ≤ κ * (C : ℝ) * t ^ (p + γ) * g₂ (s / t)) :
    (∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ k t s * f s) (Ioo 0 (t / 2)) ∧
      IntegrableOn (fun s ↦ k t s * (f s - f t)) (Ioo (t / 2) t) ∧
      |∫ s in Ioo 0 (t / 2), k t s * f s| ≤
        κ * (∫ x in Ioo (0 : ℝ) (1 / 2), g₁ x) * (C : ℝ) * t ^ (p + 1 + γ) ∧
      |∫ s in Ioo (t / 2) t, k t s * (f s - f t)| ≤
        κ * (∫ x in Ioo (1 / 2 : ℝ) 1, g₂ x) * (C : ℝ) * t ^ (p + 1 + γ)) ∧
    ContinuousOn (fun t : ℝ ↦
      if t ≤ 0 then 0
      else t * (∫ x in Ioo (0 : ℝ) (1 / 2), k t (t * x) * f (t * x)) +
        t * (∫ x in Ioo (1 / 2 : ℝ) 1, k t (t * x) * (f (t * x) - f t))) (Icc 0 T) ∧
    (∀ t : ℝ, 0 < t →
      (∫ s in Ioo 0 (t / 2), k t s * f s) =
        t * ∫ x in Ioo (0 : ℝ) (1 / 2), k t (t * x) * f (t * x)) ∧
    (∀ t : ℝ, 0 < t →
      (∫ s in Ioo (t / 2) t, k t s * (f s - f t)) =
        t * ∫ x in Ioo (1 / 2 : ℝ) 1, k t (t * x) * (f (t * x) - f t)) := by
  have hf_cont : ContinuousOn f (Icc 0 T) := hhold.continuousOn (Real.toNNReal_pos.mpr hγ0)
  set D₁ : ℝ := ∫ x in Ioo (0 : ℝ) (1 / 2), g₁ x
  set D₂ : ℝ := ∫ x in Ioo (1 / 2 : ℝ) 1, g₂ x
  have hD1_nn : 0 ≤ D₁ := setIntegral_nonneg measurableSet_Ioo hg1_nn
  have hD2_nn : 0 ≤ D₂ := setIntegral_nonneg measurableSet_Ioo hg2_nn
  have hscale_l (t : ℝ) (ht : 0 < t) :
      (∫ s in Ioo 0 (t / 2), k t s * f s) =
        t * ∫ x in Ioo (0 : ℝ) (1 / 2), k t (t * x) * f (t * x) := by
    rw [show Ioo (0 : ℝ) (t / 2) = Ioo (t * 0) (t * (1 / 2)) by ring_nf, integral_Ioo_scale ht]
  have hscale_r (t : ℝ) (ht : 0 < t) :
      (∫ s in Ioo (t / 2) t, k t s * (f s - f t)) =
        t * ∫ x in Ioo (1 / 2 : ℝ) 1, k t (t * x) * (f (t * x) - f t) := by
    rw [show Ioo (t / 2) t = Ioo (t * (1 / 2)) (t * 1) by ring_nf, integral_Ioo_scale ht]
  have hmain : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ k t s * f s) (Ioo 0 (t / 2)) ∧
      IntegrableOn (fun s ↦ k t s * (f s - f t)) (Ioo (t / 2) t) ∧
      |∫ s in Ioo 0 (t / 2), k t s * f s| ≤ κ * D₁ * (C : ℝ) * t ^ (p + 1 + γ) ∧
      |∫ s in Ioo (t / 2) t, k t s * (f s - f t)| ≤ κ * D₂ * (C : ℝ) * t ^ (p + 1 + γ) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [zero_div, Ioo_self, integrableOn_empty, setIntegral_empty, abs_zero, true_and]
      exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hκ_nn hD1_nn) C.coe_nonneg)
          (Real.rpow_nonneg le_rfl _),
        mul_nonneg (mul_nonneg (mul_nonneg hκ_nn hD2_nn) C.coe_nonneg)
          (Real.rpow_nonneg le_rfl _)⟩
    set cB : ℝ := κ * (C : ℝ) * t ^ (p + γ)
    have hdom1 : IntegrableOn (fun s ↦ cB * g₁ (s / t)) (Ioo 0 (t / 2)) := by
      rw [show Ioo (0 : ℝ) (t / 2) = Ioo (t * 0) (t * (1 / 2)) by ring_nf]
      exact integrableOn_Ioo_scale_const_mul ht_pos hD1_int
    have hdom2 : IntegrableOn (fun s ↦ cB * g₂ (s / t)) (Ioo (t / 2) t) := by
      rw [show Ioo (t / 2) t = Ioo (t * (1 / 2)) (t * 1) by ring_nf]
      exact integrableOn_Ioo_scale_const_mul ht_pos hD2_int
    have hint1 : IntegrableOn (fun s ↦ k t s * f s) (Ioo 0 (t / 2)) :=
      hdom1.mono' ((hk_meas t).aestronglyMeasurable.mul
        ((hf_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [ht.2])))
          ).aestronglyMeasurable measurableSet_Ioo))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ by
          change ‖k t s * f s‖ ≤ _; rw [Real.norm_eq_abs]
          exact hbd_l ht ht_pos hs.1 (lt_of_lt_of_le hs.2 (by linarith))))
    have hint2 : IntegrableOn (fun s ↦ k t s * (f s - f t)) (Ioo (t / 2) t) :=
      hdom2.mono' ((hk_meas t).aestronglyMeasurable.mul
        (((hf_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) ht.2))).sub
          continuousOn_const).aestronglyMeasurable measurableSet_Ioo))
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ by
          change ‖k t s * (f s - f t)‖ ≤ _; rw [Real.norm_eq_abs]
          exact hbd_r ht ht_pos (by linarith [hs.1]) hs.2))
    have ht_pow : t ^ (p + γ) * t = t ^ (p + 1 + γ) := by
      nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add ht_pos]; congr 1; ring
    have h1 : |∫ s in Ioo 0 (t / 2), k t s * f s| ≤ κ * D₁ * (C : ℝ) * t ^ (p + 1 + γ) := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae hint1.norm hdom1 ((ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun s hs ↦ by
          change ‖k t s * f s‖ ≤ _; rw [Real.norm_eq_abs]
          exact hbd_l ht ht_pos hs.1 (lt_of_lt_of_le hs.2 (by linarith))))).trans_eq ?_
      rw [show Ioo (0 : ℝ) (t / 2) = Ioo (t * 0) (t * (1 / 2)) by ring_nf,
        integral_Ioo_scale_const_mul ht_pos]
      dsimp only [cB, D₁]; linear_combination κ * (C : ℝ) * D₁ * ht_pow
    have h2 : |∫ s in Ioo (t / 2) t, k t s * (f s - f t)| ≤
        κ * D₂ * (C : ℝ) * t ^ (p + 1 + γ) := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae hint2.norm hdom2 ((ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun s hs ↦ by
          change ‖k t s * (f s - f t)‖ ≤ _; rw [Real.norm_eq_abs]
          exact hbd_r ht ht_pos (by linarith [hs.1]) hs.2))).trans_eq ?_
      rw [show Ioo (t / 2) t = Ioo (t * (1 / 2)) (t * 1) by ring_nf,
        integral_Ioo_scale_const_mul ht_pos]
      dsimp only [cB, D₂]; linear_combination κ * (C : ℝ) * D₂ * ht_pow
    exact ⟨hint1, hint2, h1, h2⟩
  refine ⟨hmain, ?_, hscale_l, hscale_r⟩
  rcases eq_or_lt_of_le hT with rfl | _
  · simpa only [Icc_self] using continuousOn_singleton _ _
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht0_pos
  · change Tendsto (fun t : ℝ ↦ if t ≤ 0 then 0 else
        t * (∫ x in Ioo (0 : ℝ) (1 / 2), k t (t * x) * f (t * x)) +
          t * (∫ x in Ioo (1 / 2 : ℝ) 1, k t (t * x) * (f (t * x) - f t)))
      (𝓝[Icc 0 T] 0) (𝓝 ((fun t : ℝ ↦ if t ≤ 0 then 0 else
        t * (∫ x in Ioo (0 : ℝ) (1 / 2), k t (t * x) * f (t * x)) +
          t * (∫ x in Ioo (1 / 2 : ℝ) 1, k t (t * x) * (f (t * x) - f t))) 0))
    dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    refine squeeze_zero_norm'
      (a := fun t : ℝ ↦ κ * (D₁ + D₂) * (C : ℝ) * t ^ (p + 1 + γ)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs]; split_ifs with h
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hκ_nn (add_nonneg hD1_nn hD2_nn)) C.coe_nonneg)
          (Real.rpow_nonneg ht.1 _)
      · have ht_pos : 0 < t := lt_of_not_ge h
        rw [← hscale_l t ht_pos, ← hscale_r t ht_pos]
        exact (abs_add_le _ _).trans ((add_le_add (hmain t ht).2.2.1
          (hmain t ht).2.2.2).trans_eq (by ring))
    · simpa [Real.zero_rpow hp_pos.ne'] using
        ((Real.continuousAt_rpow_const 0 (p + 1 + γ) (Or.inr hp_pos.le)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Icc 0 T))).const_mul (κ * (D₁ + D₂) * (C : ℝ))
  have hpos_nhds : ∀ᶠ t in 𝓝[Icc 0 T] t₀, 0 < t ∧ t ∈ Icc 0 T :=
    Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds ht0_pos)) eventually_mem_nhdsWithin
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_
    (hpos_nhds.mono fun t ht ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h ht.1.not_ge))
    (ite_eq_right_iff.mpr (fun h ↦ absurd h ht0_pos.not_ge))
  set M_pow : ℝ := max (T ^ (p + γ)) ((t₀ / 2) ^ (p + γ))
  set B₁ : ℝ := κ * (C : ℝ) * M_pow
  have ht_bdd : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T ∧ t₀ / 2 < t ∧ t ^ (p + γ) ≤ M_pow := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht0_pos))] with t ht hth
    refine ⟨ht, hth, ?_⟩
    rcases le_or_gt 0 (p + γ) with he | he
    · exact (Real.rpow_le_rpow ht.1 ht.2 he).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (half_pos ht0_pos) hth.le he.le).trans (le_max_right _ _)
  have hf_t_lim {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
      Tendsto (fun t ↦ f (t * x)) (𝓝[Icc 0 T] t₀) (𝓝 (f (t₀ * x))) := by
    refine (hf_cont (t₀ * x) ⟨mul_nonneg ht0_pos.le hx0,
      (mul_le_of_le_one_right ht0_pos.le hx1).trans ht₀.2⟩).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds, hpos_nhds.mono fun t ht ↦
        ⟨mul_nonneg ht.1.le hx0, (mul_le_of_le_one_right ht.1.le hx1).trans ht.2.2⟩⟩
  have hk_t_lim {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
      Tendsto (fun t ↦ k t (t * x)) (𝓝[Icc 0 T] t₀) (𝓝 (k t₀ (t₀ * x))) := by
    refine Tendsto.congr' (hpos_nhds.mono fun t ht ↦ (hk_scale ht.1 hx0 hx1).symm) ?_
    rw [hk_scale ht0_pos hx0 hx1]
    exact ((Real.continuousAt_rpow_const t₀ p (Or.inl ht0_pos.ne')).tendsto.mono_left
      nhdsWithin_le_nhds).mul tendsto_const_nhds
  have hI1 : Tendsto (fun t ↦ ∫ x in Ioo (0 : ℝ) (1 / 2), k t (t * x) * f (t * x))
      (𝓝[Icc 0 T] t₀) (𝓝 (∫ x in Ioo (0 : ℝ) (1 / 2), k t₀ (t₀ * x) * f (t₀ * x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ B₁ * g₁ x)
      (hpos_nhds.mono fun t ht ↦ AEStronglyMeasurable.congr ?_
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
          congrArg (· * f (t * x)) (hk_scale ht.1 hx.1 (by linarith [hx.2])).symm)))
      (ht_bdd.mono fun t ⟨ht, hth, hpow_le⟩ ↦ (ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun x hx ↦ ?_))
      (hD1_int.const_mul B₁)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
        (hk_t_lim hx.1 (by linarith [hx.2])).mul (hf_t_lim hx.1.le (by linarith [hx.2]))))
    · have hc_f : ContinuousOn (fun x : ℝ ↦ f (t * x)) (Ioo 0 (1 / 2)) :=
        hf_cont.comp (continuousOn_const.mul continuousOn_id)
          fun x (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) ↦ ⟨mul_nonneg ht.1.le hx.1.le,
            (mul_le_of_le_one_right ht.1.le (by linarith [hx.2])).trans ht.2.2⟩
      exact ((measurable_const.mul hk1_meas).aestronglyMeasurable).mul
        (hc_f.aestronglyMeasurable measurableSet_Ioo)
    · have ht_pos : 0 < t := lt_trans (half_pos ht0_pos) hth
      have hbd := hbd_l ht ht_pos (mul_pos ht_pos hx.1)
        (mul_lt_of_lt_one_right ht_pos (by linarith [hx.2]))
      rw [mul_div_cancel_left₀ _ ht_pos.ne'] at hbd
      rw [Real.norm_eq_abs]
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hκ_nn C.coe_nonneg)) (hg1_nn x hx))
  have hI2 : Tendsto (fun t ↦ ∫ x in Ioo (1 / 2 : ℝ) 1, k t (t * x) * (f (t * x) - f t))
      (𝓝[Icc 0 T] t₀)
      (𝓝 (∫ x in Ioo (1 / 2 : ℝ) 1, k t₀ (t₀ * x) * (f (t₀ * x) - f t₀))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ B₁ * g₂ x)
      (hpos_nhds.mono fun t ht ↦ AEStronglyMeasurable.congr ?_
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
          congrArg (· * (f (t * x) - f t)) (hk_scale ht.1 (by linarith [hx.1]) hx.2).symm)))
      (ht_bdd.mono fun t ⟨ht, hth, hpow_le⟩ ↦ (ae_restrict_iff' measurableSet_Ioo).mpr
        (ae_of_all _ fun x hx ↦ ?_))
      (hD2_int.const_mul B₁)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
        (hk_t_lim (by linarith [hx.1]) hx.2).mul
          ((hf_t_lim (by linarith [hx.1]) hx.2.le).sub (hf_cont t₀ ht₀))))
    · have hc_f : ContinuousOn (fun x : ℝ ↦ f (t * x) - f t) (Ioo (1 / 2) 1) :=
        (hf_cont.comp (continuousOn_const.mul continuousOn_id)
          fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) ↦
            ⟨mul_nonneg ht.1.le (by dsimp only [id_eq]; linarith [hx.1]),
              (mul_le_of_le_one_right ht.1.le (by dsimp only [id_eq]; exact hx.2.le)).trans
                ht.2.2⟩).sub continuousOn_const
      exact ((measurable_const.mul hk1_meas).aestronglyMeasurable).mul
        (hc_f.aestronglyMeasurable measurableSet_Ioo)
    · have ht_pos : 0 < t := lt_trans (half_pos ht0_pos) hth
      have hbd := hbd_r ht ht_pos (mul_pos ht_pos (by linarith [hx.1]))
        (mul_lt_of_lt_one_right ht_pos hx.2)
      rw [mul_div_cancel_left₀ _ ht_pos.ne'] at hbd
      rw [Real.norm_eq_abs]
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hκ_nn C.coe_nonneg)) (hg2_nn x hx))
  exact (continuousWithinAt_id.mul hI1).add (continuousWithinAt_id.mul hI2)

/-- **Regularity and power-law bound for `fbmPathM`**: if `0 < H < 1`, `f 0 = 0`, and `f` is
`γ`-Hölder on `Icc 0 T` with `max 0 (2 * H - 1) < γ`, then both split integrals in `fbmPathM H f`
are integrable on `Icc 0 T`, `fbmPathM H f` is continuous on `Icc 0 T`, and
`|fbmPathM H f t| ≤ K * C * t ^ (1 - 2 * H + γ)` for a constant `K` depending only on `H` and
`γ`. -/
theorem fbmPathM_abs_le_and_continuousOn {H T γ : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hf0 : f 0 = 0)
    (hγ0 : 0 < γ) (hγ2H : 2 * H - 1 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ t ∈ Icc 0 T,
        IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * f s) (Ioo 0 (t / 2)) ∧
        IntegrableOn (fun s ↦ fbmPartialWeightDeriv H t s * (f s - f t)) (Ioo (t / 2) t) ∧
        |fbmPathM H f t| ≤ K * (C : ℝ) * t ^ (1 - 2 * H + γ)) ∧
      ContinuousOn (fbmPathM H f) (Icc 0 T) := by
  have hf_cont : ContinuousOn f (Icc 0 T) := hhold.continuousOn (Real.toNNReal_pos.mpr hγ0)
  have hc1_pos : 0 < fbmConstC1 H := fbmConstC1_pos hH0 hH1
  let g₁ : ℝ → ℝ := fun x ↦
    x ^ (-1 / 2 - H + γ) * (1 - x) ^ (1 / 2 - H) + x ^ (1 / 2 - H + γ) * (1 - x) ^ (-1 / 2 - H)
  let g₂ : ℝ → ℝ := fun x ↦
    x ^ (-1 / 2 - H) * (1 - x) ^ (1 / 2 - H + γ) + x ^ (1 / 2 - H) * (1 - x) ^ (-1 / 2 - H + γ)
  have hD1_int : IntegrableOn g₁ (Ioo 0 (1 / 2)) :=
    (integrableOn_Ioo_rpow_mul_one_sub_half (by linarith)).add
      (integrableOn_Ioo_rpow_mul_one_sub_half (by linarith))
  have hD2_int : IntegrableOn g₂ (Ioo (1 / 2) 1) :=
    (integrableOn_Ioo_one_sub_rpow_half_one (by linarith)).add
      (integrableOn_Ioo_one_sub_rpow_half_one (by linarith))
  have hg1_nn : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ g₁ x := fun x hx ↦ add_nonneg
    (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.2]) _))
    (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.2]) _))
  have hg2_nn : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, 0 ≤ g₂ x := fun x hx ↦ add_nonneg
    (mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)
      (Real.rpow_nonneg (sub_pos.mpr hx.2).le _))
    (mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)
      (Real.rpow_nonneg (sub_pos.mpr hx.2).le _))
  have hc1_nn : 0 ≤ fbmConstC1 H * |1 / 2 - H| := mul_nonneg hc1_pos.le (abs_nonneg _)
  have hm_deriv (t : ℝ) : Measurable (fbmPartialWeightDeriv H t) := by
    change Measurable fun s ↦ fbmPartialWeightDeriv H t s
    simp only [fbmPartialWeightDeriv_def]; fun_prop
  have hk_scale {t x : ℝ} (ht : 0 < t) (hx0 : 0 < x) (hx1 : x < 1) :
      fbmPartialWeightDeriv H t (t * x) = t ^ (-2 * H) * fbmPartialWeightDeriv H 1 x := by
    simp only [fbmPartialWeightDeriv_apply, show t - t * x = t * (1 - x) by ring,
      Real.mul_rpow ht.le hx0.le, Real.mul_rpow ht.le (sub_pos.mpr hx1).le]
    have ha : t ^ (-1 / 2 - H) * t ^ (1 / 2 - H) = t ^ (-2 * H) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    linear_combination fbmConstC1 H * (1 / 2 - H) *
      ((x ^ (-1 / 2 - H) * (1 - x) ^ (1 / 2 - H) - x ^ (1 / 2 - H) * (1 - x) ^ (-1 / 2 - H)) * ha)
  have hker_abs {t s : ℝ} (hs0 : 0 < s) (hst : s < t) : |fbmPartialWeightDeriv H t s| ≤
      fbmConstC1 H * |1 / 2 - H| *
        (s ^ (-1 / 2 - H) * (t - s) ^ (1 / 2 - H) + s ^ (1 / 2 - H) * (t - s) ^ (-1 / 2 - H)) := by
    rw [fbmPartialWeightDeriv_apply, abs_mul, abs_mul, abs_of_pos hc1_pos]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_) hc1_nn
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hst) _)),
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs0 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hst) _))]
  have hbd_l : ∀ {t s : ℝ}, t ∈ Icc 0 T → 0 < t → 0 < s → s < t →
      |fbmPartialWeightDeriv H t s * f s| ≤
        fbmConstC1 H * |1 / 2 - H| * (C : ℝ) * t ^ (-2 * H + γ) * g₁ (s / t) := by
    intro t s ht ht_pos hs0 hst
    rw [abs_mul]
    refine (mul_le_mul (hker_abs hs0 hst)
      (holderOn_bound_zero hf0 hγ0.le hhold ⟨hs0.le, hst.le.trans ht.2⟩) (abs_nonneg _)
      (by positivity)).trans_eq ?_
    have h1 := (rpow_scale_pair (a := -1 / 2 - H) (b := 1 / 2 - H) (c := γ) ht_pos hs0 hst
      (mul_div_cancel₀ s ht_pos.ne').symm
      (by field_simp [ht_pos.ne'])).1
    have h2 := (rpow_scale_pair (a := 1 / 2 - H) (b := -1 / 2 - H) (c := γ) ht_pos hs0 hst
      (mul_div_cancel₀ s ht_pos.ne').symm
      (by field_simp [ht_pos.ne'])).1
    rw [show (-1 / 2 - H) + (1 / 2 - H) + γ = -2 * H + γ by ring] at h1
    rw [show (1 / 2 - H) + (-1 / 2 - H) + γ = -2 * H + γ by ring] at h2
    dsimp only [g₁]; linear_combination fbmConstC1 H * |1 / 2 - H| * (C : ℝ) * (h1 + h2)
  have hbd_r : ∀ {t s : ℝ}, t ∈ Icc 0 T → 0 < t → 0 < s → s < t →
      |fbmPartialWeightDeriv H t s * (f s - f t)| ≤
        fbmConstC1 H * |1 / 2 - H| * (C : ℝ) * t ^ (-2 * H + γ) * g₂ (s / t) := by
    intro t s ht ht_pos hs0 hst
    have hfd := holderOn_dist_le hγ0.le hhold ⟨hs0.le, hst.le.trans ht.2⟩ ht
    rw [abs_sub_comm s t, abs_of_pos (sub_pos.mpr hst)] at hfd
    rw [abs_mul]
    refine (mul_le_mul (hker_abs hs0 hst) hfd (abs_nonneg _) (by positivity)).trans_eq ?_
    have h1 := (rpow_scale_pair (a := -1 / 2 - H) (b := 1 / 2 - H) (c := γ) ht_pos hs0 hst
      (mul_div_cancel₀ s ht_pos.ne').symm
      (by field_simp [ht_pos.ne'])).2
    have h2 := (rpow_scale_pair (a := 1 / 2 - H) (b := -1 / 2 - H) (c := γ) ht_pos hs0 hst
      (mul_div_cancel₀ s ht_pos.ne').symm
      (by field_simp [ht_pos.ne'])).2
    rw [show (-1 / 2 - H) + (1 / 2 - H) + γ = -2 * H + γ by ring] at h1
    rw [show (1 / 2 - H) + (-1 / 2 - H) + γ = -2 * H + γ by ring] at h2
    dsimp only [g₂]; linear_combination fbmConstC1 H * |1 / 2 - H| * (C : ℝ) * (h1 + h2)
  obtain ⟨heng, hcont_int, hsc_l, hsc_r⟩ := split_rpow_kernel_engine hT hγ0 hhold hm_deriv
    (fun ht hx0 hx1 ↦ hk_scale ht hx0 hx1) (hm_deriv 1) hD1_int hD2_int
    hg1_nn hg2_nn hc1_nn (by linarith) hbd_l hbd_r
  set D₁ : ℝ := ∫ x in Ioo (0 : ℝ) (1 / 2), g₁ x
  set D₂ : ℝ := ∫ x in Ioo (1 / 2 : ℝ) 1, g₂ x
  set K : ℝ := fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) + fbmConstC1 H * |1 / 2 - H| * (D₁ + D₂)
  have hD1_nn : 0 ≤ D₁ := setIntegral_nonneg measurableSet_Ioo hg1_nn
  have hD2_nn : 0 ≤ D₂ := setIntegral_nonneg measurableSet_Ioo hg2_nn
  have hK_nn : 0 ≤ K := add_nonneg (mul_nonneg hc1_pos.le (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg hc1_nn (add_nonneg hD1_nn hD2_nn))
  have hw_eq {t : ℝ} (ht : 0 < t) : fbmWeightKernel H t (t / 2) =
      fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * t ^ (1 - 2 * H) := by
    rw [fbmWeightKernel_apply_of_mem_Ioo ⟨half_pos ht, half_lt_self ht⟩,
      show t - t / 2 = t / 2 by ring, div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num)]
    have h12 : (2⁻¹ : ℝ) ^ (1 / 2 - H) * (2⁻¹ : ℝ) ^ (1 / 2 - H) =
        (1 / 2 : ℝ) ^ (1 - 2 * H) := by rw [← Real.rpow_add (by norm_num)]; norm_num; ring_nf
    have htt : t ^ (1 / 2 - H) * t ^ (1 / 2 - H) = t ^ (1 - 2 * H) := by
      rw [← Real.rpow_add ht]; ring_nf
    linear_combination fbmConstC1 H * t ^ (1 / 2 - H) * t ^ (1 / 2 - H) * h12 +
      fbmConstC1 H * (1 / 2 : ℝ) ^ (1 - 2 * H) * htt
  refine ⟨K, hK_nn, fun t ht ↦ ⟨(heng t ht).1, (heng t ht).2.1, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [fbmPathM_of_le le_rfl, abs_zero]
      exact mul_nonneg (mul_nonneg hK_nn C.coe_nonneg) (Real.rpow_nonneg le_rfl _)
    rw [fbmPathM_apply_of_pos ht_pos]
    have hterm0 : |fbmWeightKernel H t (t / 2) * f t| ≤
        fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * (C : ℝ) * t ^ (1 - 2 * H + γ) := by
      have hwk_nn : 0 ≤ fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * t ^ (1 - 2 * H) := by positivity
      rw [abs_mul, hw_eq ht_pos, abs_of_nonneg hwk_nn]
      refine (mul_le_mul_of_nonneg_left
        (holderOn_bound_zero hf0 hγ0.le hhold ht) hwk_nn).trans_eq ?_
      calc
        fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * t ^ (1 - 2 * H) * ((C : ℝ) * t ^ γ)
            = fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * (C : ℝ) * (t ^ (1 - 2 * H) * t ^ γ) := by
          ring
        _ = fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * (C : ℝ) * t ^ (1 - 2 * H + γ) := by
          rw [← Real.rpow_add ht_pos]
    have hb1 := (heng t ht).2.2.1; have hb2 := (heng t ht).2.2.2
    rw [show -2 * H + 1 + γ = 1 - 2 * H + γ by ring] at hb1 hb2
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      ((add_le_add (add_le_add hterm0 hb1) hb2).trans_eq (by dsimp [K]; ring))
  · rcases eq_or_lt_of_le hT with rfl | _
    · simpa only [Icc_self] using continuousOn_singleton _ _
    have hw_cont : ContinuousOn (fun t : ℝ ↦ fbmWeightKernel H t (t / 2) * f t) (Icc 0 T) := by
      intro t₀ ht₀
      rcases eq_or_lt_of_le ht₀.1 with rfl | ht0_pos
      · change Tendsto (fun t ↦ fbmWeightKernel H t (t / 2) * f t) (𝓝[Icc 0 T] 0)
          (𝓝 (fbmWeightKernel H 0 (0 / 2) * f 0))
        rw [zero_div, fbmWeightKernel_of_le_zero le_rfl, zero_mul]
        refine squeeze_zero_norm' (a := fun t : ℝ ↦
            fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * (C : ℝ) * t ^ (1 - 2 * H + γ)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with t ht
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp only [zero_div, le_refl, fbmWeightKernel_of_le_zero, zero_mul, norm_zero]
            positivity
          rw [Real.norm_eq_abs, abs_mul, hw_eq ht_pos, abs_of_nonneg (by positivity)]
          refine (mul_le_mul_of_nonneg_left (holderOn_bound_zero hf0 hγ0.le hhold ht)
            (by positivity)).trans_eq ?_
          have htt : t ^ (1 - 2 * H) * t ^ γ = t ^ (1 - 2 * H + γ) := by rw [← Real.rpow_add ht_pos]
          linear_combination fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * (C : ℝ) * htt
        · simpa [Real.zero_rpow (by linarith : 1 - 2 * H + γ ≠ 0)] using
            ((Real.continuousAt_rpow_const 0 (1 - 2 * H + γ)
              (Or.inr (by linarith))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Icc 0 T))).const_mul
              (fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * (C : ℝ))
      have hweq : ∀ᶠ t in 𝓝[Icc 0 T] t₀, fbmWeightKernel H t (t / 2) * f t =
          fbmConstC1 H * (1 / 2) ^ (1 - 2 * H) * t ^ (1 - 2 * H) * f t :=
        Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds ht0_pos)) fun t ht ↦ by
          rw [hw_eq ht]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hweq (by rw [hw_eq ht0_pos])
      exact (continuousWithinAt_const.mul (Real.continuousAt_rpow_const t₀ (1 - 2 * H)
        (Or.inl ht0_pos.ne')).continuousWithinAt).mul (hf_cont t₀ ht₀)
    refine (hw_cont.sub hcont_int).congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp only [Pi.sub_apply, fbmPathM_of_le le_rfl, zero_div, fbmWeightKernel_of_le_zero le_rfl,
        zero_mul, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), sub_zero]
    · simp only [Pi.sub_apply]
      rw [fbmPathM_apply_of_pos ht_pos, ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.not_ge),
        hsc_l t ht_pos, hsc_r t ht_pos]; ring

/-- **Regularity and power-law bound for `fbmPathBFromM`**: if `m` is continuous on `Icc 0 T` with
`|m t| ≤ C * t ^ β` where `H - 1 / 2 + β > 0`, then `fbmPathBFromM H m` is continuous on
`Icc 0 T` and bounded by a constant multiple of `t ^ (H - 1 / 2 + β)`. -/
theorem fbmPathBFromM_abs_le_and_continuousOn {H T C β : ℝ} {m : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hC : 0 ≤ C) (hβ : 0 < H - 1 / 2 + β)
    (hm_cont : ContinuousOn m (Icc 0 T)) (hm_le : ∀ t ∈ Icc 0 T, |m t| ≤ C * t ^ β) :
    (∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦ s ^ (H - 3 / 2) * m s) (Ioo 0 t)) ∧
    (∀ t ∈ Icc 0 T,
      |fbmPathBFromM H m t| ≤
        (2 * H / fbmConstCH H) * C * (1 + |H - 1 / 2| / (H - 1 / 2 + β)) *
          t ^ (H - 1 / 2 + β)) ∧
    ContinuousOn (fbmPathBFromM H m) (Icc 0 T) := by
  have hk : 0 ≤ 2 * H / fbmConstCH H := div_nonneg (by positivity) (fbmConstCH_pos hH0 hH1).le
  have h := continuousOn_power_ibp (T := T) (α := H - 1 / 2) (β := β) (C := C)
    hT hm_cont hm_le hC hβ hk
  have hexp : H - 1 / 2 - 1 = H - 3 / 2 := by ring
  refine ⟨fun t ht ↦ by simpa only [hexp] using h.1 t ht, fun t ht ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [fbmPathBFromM_of_le le_rfl, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hk hC) (by positivity)) (Real.rpow_nonneg le_rfl _)
    · rw [fbmPathBFromM_apply_of_pos ht_pos]
      simpa only [hexp] using h.2.1 t ht
  · refine h.2.2.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · dsimp only; rw [fbmPathBFromM_of_le le_rfl, ite_eq_left_iff.mpr (fun h' ↦ absurd le_rfl h')]
    · dsimp only
      rw [fbmPathBFromM_apply_of_pos ht_pos,
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' ht_pos.not_ge)]
      simp_rw [hexp]

/-- **Regularity and power-law bound for `fbmPathB`**: if `0 < H < 1`, `f 0 = 0`, and `f` is
`γ`-Hölder on `Icc 0 T` with `max 0 (2 * H - 1) < γ`, then `fbmPathB H f` is continuous on
`Icc 0 T`. -/
theorem fbmPathB_abs_le_and_continuousOn {H T γ : ℝ} {C : ℝ≥0} {f : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hf0 : f 0 = 0)
    (hγ0 : 0 < γ) (hγ2H : 2 * H - 1 < γ) (hhold : HolderOnWith C γ.toNNReal f (Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ t ∈ Icc 0 T,
        IntegrableOn (fun s ↦ s ^ (H - 3 / 2) * fbmPathM H f s) (Ioo 0 t) ∧
        |fbmPathB H f t| ≤ K * (C : ℝ) * t ^ (1 / 2 - H + γ)) ∧
      ContinuousOn (fbmPathB H f) (Icc 0 T) := by
  obtain ⟨K_M, hKM_nn, hM_bd, hM_cont⟩ :=
    fbmPathM_abs_le_and_continuousOn hH0 hH1 hT hf0 hγ0 hγ2H hhold
  have hB := fbmPathBFromM_abs_le_and_continuousOn hH0 hH1 hT
    (mul_nonneg hKM_nn C.coe_nonneg) (by linarith) hM_cont (fun t ht ↦ (hM_bd t ht).2.2)
  have hden : 0 < 1 / 2 - H + γ := by linarith
  have hk_nn : 0 ≤ 2 * H / fbmConstCH H := div_nonneg (by positivity) (fbmConstCH_pos hH0 hH1).le
  refine ⟨(2 * H / fbmConstCH H) * K_M * (1 + |H - 1 / 2| / (1 / 2 - H + γ)), by positivity,
    fun t ht ↦ ⟨hB.1 t ht, (hB.2.1 t ht).trans_eq (by
      rw [show H - 1 / 2 + (1 - 2 * H + γ) = 1 / 2 - H + γ by ring]; ring)⟩, hB.2.2⟩

/-- **Regularity and power-law bound for `bmPathToY`**: if `0 < H < 1`, `b 0 = 0`, and `b` is
`γ`-Hölder on `Icc 0 T` with `|H - 1 / 2| < γ`, then both split integrals in `bmPathToY H b` are
integrable on `Icc 0 T`, `bmPathToY H b` is continuous on `Icc 0 T`, and
`|bmPathToY H b u| ≤ K * C * u ^ γ`. -/
theorem bmPathToY_abs_le_and_continuousOn {H T γ : ℝ} {C : ℝ≥0} {b : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hb0 : b 0 = 0)
    (hγ0 : 0 < γ) (hγ_abs : |H - 1 / 2| < γ) (hhold : HolderOnWith C γ.toNNReal b (Icc 0 T)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ u ∈ Icc 0 T,
        IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s)
          (Ioo 0 (u / 2)) ∧
        IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u))
          (Ioo (u / 2) u) ∧
        |bmPathToY H b u| ≤ K * (C : ℝ) * u ^ γ) ∧
      ContinuousOn (bmPathToY H b) (Icc 0 T) := by
  have hb_cont : ContinuousOn b (Icc 0 T) := hhold.continuousOn (Real.toNNReal_pos.mpr hγ0)
  have hcH_pos : 0 < fbmConstCH H := fbmConstCH_pos hH0 hH1
  have hγ_lo : H - 1 / 2 < γ := (le_abs_self _).trans_lt hγ_abs
  have hγ_hi : 1 / 2 - H < γ := by linarith [neg_le_abs (H - 1 / 2)]
  let k : ℝ → ℝ → ℝ := fun u s ↦ u * ((u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H))
  let g₁ : ℝ → ℝ := fun x ↦ x ^ (-1 / 2 - H + γ) * (1 - x) ^ (H - 3 / 2)
  let g₂ : ℝ → ℝ := fun x ↦ x ^ (-1 / 2 - H) * (1 - x) ^ (H - 3 / 2 + γ)
  have hD1_int : IntegrableOn g₁ (Ioo 0 (1 / 2)) :=
    integrableOn_Ioo_rpow_mul_one_sub_half (by linarith)
  have hD2_int : IntegrableOn g₂ (Ioo (1 / 2) 1) :=
    integrableOn_Ioo_one_sub_rpow_half_one (by linarith)
  have hg1_nn : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ g₁ x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.2]) _)
  have hg2_nn : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, 0 ≤ g₂ x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
  have hk_meas (u : ℝ) : Measurable (k u) := by dsimp [k]; fun_prop
  have hk_scale {u x : ℝ} (hu : 0 < u) (hx0 : 0 < x) (hx1 : x < 1) :
      k u (u * x) = u ^ (-1 : ℝ) * k 1 x := by
    dsimp [k]
    rw [show u - u * x = u * (1 - x) by ring, Real.mul_rpow hu.le (sub_pos.mpr hx1).le,
      Real.mul_rpow hu.le hx0.le, one_mul]
    have hu1 : u * (u ^ (H - 3 / 2) * u ^ (-1 / 2 - H)) = u ^ (-1 : ℝ) := by
      nth_rw 1 [← Real.rpow_one u]
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; ring
    linear_combination (1 - x) ^ (H - 3 / 2) * x ^ (-1 / 2 - H) * hu1
  have hbd_l : ∀ {u s : ℝ}, u ∈ Icc 0 T → 0 < u → 0 < s → s < u →
      |k u s * b s| ≤ 1 * (C : ℝ) * u ^ (-1 + γ) * g₁ (s / u) := by
    intro u s hu hu_pos hs0 hsu
    have hk_nn : 0 ≤ k u s :=
      mul_nonneg hu_pos.le (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hsu).le _)
        (Real.rpow_nonneg hs0.le _))
    rw [abs_mul, abs_of_nonneg hk_nn, one_mul]
    refine (mul_le_mul_of_nonneg_left
      (holderOn_bound_zero hb0 hγ0.le hhold ⟨hs0.le, hsu.le.trans hu.2⟩) hk_nn).trans_eq ?_
    have hsc := (rpow_scale_pair (a := -1 / 2 - H) (b := H - 3 / 2) (c := γ) hu_pos hs0 hsu
      (mul_div_cancel₀ s hu_pos.ne').symm (by field_simp [hu_pos.ne'])).1
    rw [show (-1 / 2 - H) + (H - 3 / 2) + γ = -2 + γ by ring] at hsc
    have hu_pow : u * u ^ (-2 + γ) = u ^ (-1 + γ) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu_pos]; congr 1; ring
    dsimp only [k, g₁]
    linear_combination (C : ℝ) * u * hsc + (C : ℝ) * ((s / u) ^ (-1 / 2 - H + γ) *
      (1 - s / u) ^ (H - 3 / 2)) * hu_pow
  have hbd_r : ∀ {u s : ℝ}, u ∈ Icc 0 T → 0 < u → 0 < s → s < u →
      |k u s * (b s - b u)| ≤ 1 * (C : ℝ) * u ^ (-1 + γ) * g₂ (s / u) := by
    intro u s hu hu_pos hs0 hsu
    have hk_nn : 0 ≤ k u s :=
      mul_nonneg hu_pos.le (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hsu).le _)
        (Real.rpow_nonneg hs0.le _))
    have hfd := holderOn_dist_le hγ0.le hhold ⟨hs0.le, hsu.le.trans hu.2⟩ hu
    rw [abs_sub_comm s u, abs_of_pos (sub_pos.mpr hsu)] at hfd
    rw [abs_mul, abs_of_nonneg hk_nn, one_mul]
    refine (mul_le_mul_of_nonneg_left hfd hk_nn).trans_eq ?_
    have hsc := (rpow_scale_pair (a := -1 / 2 - H) (b := H - 3 / 2) (c := γ) hu_pos hs0 hsu
      (mul_div_cancel₀ s hu_pos.ne').symm (by field_simp [hu_pos.ne'])).2
    rw [show (-1 / 2 - H) + (H - 3 / 2) + γ = -2 + γ by ring] at hsc
    have hu_pow : u * u ^ (-2 + γ) = u ^ (-1 + γ) := by
      nth_rw 1 [← Real.rpow_one u]; rw [← Real.rpow_add hu_pos]; congr 1; ring
    dsimp only [k, g₂]
    linear_combination (C : ℝ) * u * hsc + (C : ℝ) * ((s / u) ^ (-1 / 2 - H) *
      (1 - s / u) ^ (H - 3 / 2 + γ)) * hu_pow
  obtain ⟨heng, hcont_int, hsc_l, hsc_r⟩ := split_rpow_kernel_engine (p := -1) (κ := 1)
    hT hγ0 hhold hk_meas (fun hu hx0 hx1 ↦ hk_scale hu hx0 hx1) (hk_meas 1)
    hD1_int hD2_int hg1_nn hg2_nn zero_le_one (by linarith) hbd_l hbd_r
  set D₁ : ℝ := ∫ x in Ioo (0 : ℝ) (1 / 2), g₁ x
  set D₂ : ℝ := ∫ x in Ioo (1 / 2 : ℝ) 1, g₂ x
  set K : ℝ := fbmConstCH H * (1 + |1 / 2 - H| * (D₁ + D₂))
  have hD1_nn : 0 ≤ D₁ := setIntegral_nonneg measurableSet_Ioo hg1_nn
  have hD2_nn : 0 ≤ D₂ := setIntegral_nonneg measurableSet_Ioo hg2_nn
  have hK_nn : 0 ≤ K := mul_nonneg hcH_pos.le (by positivity)
  refine ⟨K, hK_nn, fun u hu ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp only [zero_div, Ioo_self, integrableOn_empty, bmPathToY_of_le le_rfl, abs_zero, true_and]
      exact mul_nonneg (mul_nonneg hK_nn C.coe_nonneg) (Real.rpow_nonneg le_rfl _)
    have hi1 : IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s)
        (Ioo 0 (u / 2)) := by
      refine IntegrableOn.congr_fun ((heng u hu).1.const_mul u⁻¹) (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only [k]; field_simp [hu_pos.ne']
    have hi2 : IntegrableOn (fun s ↦ (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u))
        (Ioo (u / 2) u) := by
      refine IntegrableOn.congr_fun ((heng u hu).2.1.const_mul u⁻¹) (fun s _ ↦ ?_) measurableSet_Ioo
      dsimp only [k]; field_simp [hu_pos.ne']
    refine ⟨hi1, hi2, ?_⟩
    rw [bmPathToY_apply_of_pos hu_pos, abs_mul, abs_of_pos hcH_pos]
    have hl_eq : u * (∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) =
        ∫ s in Ioo 0 (u / 2), k u s * b s := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        dsimp only [k]; ring
    have hr_eq : u * (∫ s in Ioo (u / 2) u,
          (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)) =
        ∫ s in Ioo (u / 2) u, k u s * (b s - b u) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        dsimp only [k]; ring
    have h1 := (heng u hu).2.2.1; have h2 := (heng u hu).2.2.2
    rw [show (-1 : ℝ) + 1 + γ = γ by ring, one_mul] at h1 h2
    have hsub : |b u - (1 / 2 - H) * u *
          ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
            ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u))| ≤
        (C : ℝ) * (1 + |1 / 2 - H| * (D₁ + D₂)) * u ^ γ := by
      rw [show (1 / 2 - H) * u *
          ((∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s) +
            ∫ s in Ioo (u / 2) u, (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u)) =
          (1 / 2 - H) * ((∫ s in Ioo 0 (u / 2), k u s * b s) +
            ∫ s in Ioo (u / 2) u, k u s * (b s - b u)) by rw [← hl_eq, ← hr_eq]; ring]
      have hterm_r :
          |(1 / 2 - H) * ((∫ s in Ioo 0 (u / 2), k u s * b s) +
            ∫ s in Ioo (u / 2) u, k u s * (b s - b u))| ≤
            (C : ℝ) * (|1 / 2 - H| * (D₁ + D₂)) * u ^ γ := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
          (abs_nonneg _)).trans_eq (by dsimp only [D₁, D₂]; ring)
      exact (abs_sub _ _).trans
        ((add_le_add (holderOn_bound_zero hb0 hγ0.le hhold hu) hterm_r).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hsub hcH_pos.le).trans_eq (by dsimp [K]; ring)
  · rcases eq_or_lt_of_le hT with rfl | _
    · simpa only [Icc_self] using continuousOn_singleton _ _
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ fbmConstCH H) (Icc 0 T)).mul
      (hb_cont.sub ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 1 / 2 - H) (Icc 0 T)).mul
        hcont_int))).congr fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp only [Pi.mul_apply, Pi.sub_apply, bmPathToY_of_le le_rfl, hb0,
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), mul_zero, sub_self]
    · simp only [Pi.mul_apply, Pi.sub_apply]
      rw [bmPathToY_apply_of_pos hu_pos, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_pos.not_ge)]
      have hl : u * ∫ s in Ioo 0 (u / 2), (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * b s =
          ∫ s in Ioo 0 (u / 2), k u s * b s := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          dsimp only [k]; ring
      have hr : u * ∫ s in Ioo (u / 2) u,
            (u - s) ^ (H - 3 / 2) * s ^ (-1 / 2 - H) * (b s - b u) =
          ∫ s in Ioo (u / 2) u, k u s * (b s - b u) := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          dsimp only [k]; ring
      rw [mul_assoc (1 / 2 - H) u _, mul_add u, hl, hr, hsc_l u hu_pos, hsc_r u hu_pos]

/-- **Continuity of `bmPathToFBM`**: if `0 < H < 1`, `b 0 = 0`, and `b` is `γ`-Hölder on
`Icc 0 T` with `|H - 1 / 2| < γ`, then `bmPathToFBM H b` is continuous on `Icc 0 T`. -/
theorem bmPathToFBM_continuousOn {H T γ : ℝ} {C : ℝ≥0} {b : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 ≤ T) (hb0 : b 0 = 0)
    (hγ0 : 0 < γ) (hγ_abs : |H - 1 / 2| < γ) (hhold : HolderOnWith C γ.toNNReal b (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, IntegrableOn (fun u ↦ u ^ (H - 3 / 2) * bmPathToY H b u) (Ioo 0 t)) ∧
    ContinuousOn (bmPathToFBM H b) (Icc 0 T) := by
  obtain ⟨K_Y, hKY_nn, hY_bd, hY_cont⟩ :=
    bmPathToY_abs_le_and_continuousOn hH0 hH1 hT hb0 hγ0 hγ_abs hhold
  have hβ : 0 < H - 1 / 2 + γ := by linarith [neg_le_abs (H - 1 / 2)]
  have h := continuousOn_power_ibp (T := T) (α := H - 1 / 2) (β := γ) (C := K_Y * (C : ℝ))
    hT hY_cont (fun u hu ↦ (hY_bd u hu).2.2) (mul_nonneg hKY_nn C.coe_nonneg) hβ zero_le_one
  have hexp : H - 1 / 2 - 1 = H - 3 / 2 := by ring
  refine ⟨fun t ht ↦ by simpa only [hexp] using h.1 t ht, ?_⟩
  refine h.2.2.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · dsimp only; rw [bmPathToFBM_apply, yPathToFBM_of_le le_rfl,
      ite_eq_left_iff.mpr (fun h' ↦ absurd le_rfl h')]
  · dsimp only
    rw [bmPathToFBM_apply, yPathToFBM_apply_of_pos ht_pos,
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' ht_pos.not_ge)]
    simp_rw [hexp]; ring

end PathwiseOperators

end ProbabilityTheory
