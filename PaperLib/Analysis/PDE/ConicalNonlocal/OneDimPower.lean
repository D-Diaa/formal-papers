module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-Dimensional Fractional Power Constant and Sign Trichotomy

For fractional order `s ∈ (0, 1)` and subcritical power exponent `α ∈ (0, 2s)`, this module
studies the universal one-dimensional fractional power integral
`I_1(2s, α) = ∫_{0}^{∞} ((1 + u)^α + (1 - u)_+^α - 2) / u^{1 + 2s} du`
arising from the spherical polar-coordinate evaluation of conical nonlocal operators `L_a^s`
on directional half-space power profiles `w_{η, α}(x) = ⟪x, η⟫_+^α`.

We prove absolute integrability on `(0, ∞)`, establish the `(0, 1)` kernel representation
`I_1(2s, α) = ∫_{0}^{1} ((1 - z^α)(z^{2s - 1 - α} - 1)) / (1 - z)^{1 + 2s} dz - 1 / (2s)`
via change of variables, evaluate the root `I_1(2s, s) = 0` from the explicit antiderivative
`G_s(z) = -(1 / (2s)) (1 - z)^{-2s} (1 - z^s)^2`, deduce the factorized representation and
strict sign trichotomy across `α = s`, and derive the scaled one-dimensional ray evaluation
for arbitrary slope `m : ℝ`.

## Main definitions

* `PaperLib.ConicalNonlocal.oneDimFracPowerIntegrand`: one-dimensional symmetric
  second-difference integrand `((1 + u)^α + (1 - u)_+^α - 2) / u^{1 + 2s}`.
* `PaperLib.ConicalNonlocal.oneDimFracPowerConst`: universal one-dimensional fractional power
  constant `I_1(2s, α) = ∫ u in Set.Ioi 0, oneDimFracPowerIntegrand s α u`.

## Main results

* `PaperLib.ConicalNonlocal.oneDimFracPowerIntegrand_def`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerIntegrand_zero_exp`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerIntegrand_zero`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_def`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_zero_exp`: basic API and boundary values.
* `PaperLib.ConicalNonlocal.integrableOn_oneDimFracPowerIntegrand`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_eq_integral_Ioo_sub`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_self`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_eq_integral_factorized`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_pos`,
  `PaperLib.ConicalNonlocal.oneDimFracPowerConst_neg`: absolute integrability, `(0, 1)`
  representation, vanishing at `α = s`, factorized formula, and strict sign trichotomy.
* `PaperLib.ConicalNonlocal.integrableOn_ray_posPart_rpow_second_diff`,
  `PaperLib.ConicalNonlocal.integral_ray_posPart_rpow_second_diff`: integrability and scaling
  formula for the one-dimensional ray second difference.

## References

* C. Bucur and E. Valdinoci, *Nonlocal Diffusion and Applications*, Springer, Cham (2016),
  DOI `10.1007/978-3-319-28739-3`.
* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer-Verlag, Berlin (1972),
  DOI `10.1007/978-3-642-65183-0`.
* X. Ros-Oton and J. Serra, *The Dirichlet problem for the fractional Laplacian: Regularity up
  to the boundary*, J. Math. Pures Appl. **101** (2014), 275–302,
  DOI `10.1016/j.matpur.2013.06.003`.
* X. Ros-Oton and J. Serra, *Regularity theory for general stable operators*,
  J. Differential Equations **260** (2016), 8675–8715, DOI `10.1016/j.jde.2016.02.033`.
* K. Bogdan, K. Burdzy, and Z.-Q. Chen, *Censored stable processes*,
  Probab. Theory Related Fields **127** (2003), 89–152, DOI `10.1007/s00440-003-0275-1`.
-/

public section

noncomputable section

namespace PaperLib.ConicalNonlocal

open Filter MeasureTheory Set
open scoped Topology

section Definitions

/-- One-dimensional symmetric second-difference integrand for the half-space power profile `t_+^α`:
`((1 + u) ^ α + (max (1 - u) 0) ^ α - 2) / u ^ (1 + 2 * s)`. -/
def oneDimFracPowerIntegrand (s α u : ℝ) : ℝ :=
  ((1 + u) ^ α + (max (1 - u) 0) ^ α - 2) / u ^ (1 + 2 * s)

/-- Definitional formula for `oneDimFracPowerIntegrand`. -/
theorem oneDimFracPowerIntegrand_def (s α u : ℝ) :
    oneDimFracPowerIntegrand s α u =
      ((1 + u) ^ α + (max (1 - u) 0) ^ α - 2) / u ^ (1 + 2 * s) := by rfl

@[simp, grind =]
theorem oneDimFracPowerIntegrand_zero_exp (s u : ℝ) :
    oneDimFracPowerIntegrand s 0 u = 0 := by
  rw [oneDimFracPowerIntegrand_def, Real.rpow_zero, Real.rpow_zero]; norm_num

@[simp, grind =]
theorem oneDimFracPowerIntegrand_zero (s α : ℝ) :
    oneDimFracPowerIntegrand s α 0 = 0 := by
  rw [oneDimFracPowerIntegrand_def]
  simp only [add_zero, sub_zero, max_eq_left zero_le_one, Real.one_rpow]; norm_num

/-- Universal one-dimensional fractional power constant
`I_1(2s, α) = ∫ u in Set.Ioi 0, oneDimFracPowerIntegrand s α u`. -/
def oneDimFracPowerConst (s α : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), oneDimFracPowerIntegrand s α u

/-- Definitional formula for `oneDimFracPowerConst`. -/
theorem oneDimFracPowerConst_def (s α : ℝ) :
    oneDimFracPowerConst s α = ∫ u in Set.Ioi (0 : ℝ), oneDimFracPowerIntegrand s α u := by rfl

@[simp, grind =]
theorem oneDimFracPowerConst_zero_exp (s : ℝ) :
    oneDimFracPowerConst s 0 = 0 := by
  simp [oneDimFracPowerConst_def]

end Definitions

section Helpers

private def oneDimPowerKernel (s α z : ℝ) : ℝ :=
  ((1 - z ^ α) * (z ^ (2 * s - 1 - α) - 1)) / (1 - z) ^ (1 + 2 * s)

private lemma oneDimPowerKernel_sub_self {s α z : ℝ} (hz : 0 < z) :
    oneDimPowerKernel s α z - oneDimPowerKernel s s z =
      ((z ^ (s - α) - 1) * (z ^ (s - 1) - z ^ α)) / (1 - z) ^ (1 + 2 * s) := by
  have h1 : z ^ α * z ^ (2 * s - 1 - α) = z ^ (2 * s - 1) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  have h2 : z ^ s * z ^ (s - 1) = z ^ (2 * s - 1) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  have h3 : z ^ (s - α) * z ^ (s - 1) = z ^ (2 * s - 1 - α) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  have h4 : z ^ (s - α) * z ^ α = z ^ s := by
    rw [← Real.rpow_add hz]; congr 1; ring
  dsimp [oneDimPowerKernel]; rw [show 2 * s - 1 - s = s - 1 by ring, ← sub_div]; congr 1
  linarith [
    show (1 - z ^ α) * (z ^ (2 * s - 1 - α) - 1) =
      z ^ (2 * s - 1 - α) - 1 - z ^ α * z ^ (2 * s - 1 - α) + z ^ α by ring,
    show (1 - z ^ s) * (z ^ (s - 1) - 1) =
      z ^ (s - 1) - 1 - z ^ s * z ^ (s - 1) + z ^ s by ring,
    show (z ^ (s - α) - 1) * (z ^ (s - 1) - z ^ α) =
      z ^ (s - α) * z ^ (s - 1) - z ^ (s - α) * z ^ α - z ^ (s - 1) + z ^ α by ring]

private lemma exists_bound_rpow_sub_one (p : ℝ) :
    ∃ C ≥ 0, ∀ z ∈ Set.Icc (1 / 2 : ℝ) 1, |z ^ p - 1| ≤ C * (1 - z) := by
  let g : ℝ → ℝ := fun z ↦ z ^ p
  let g' : ℝ → ℝ := fun z ↦ p * z ^ (p - 1)
  have hderiv : ∀ z ∈ Set.Icc (1 / 2 : ℝ) 1, HasDerivAt g (g' z) z := fun z hz ↦ by
    simpa [g, g'] using Real.hasDerivAt_rpow_const (p := p) (Or.inl (by linarith [hz.1] : z ≠ 0))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun z (hz : z ∈ Set.Icc (1 / 2 : ℝ) 1) ↦
        Or.inl (by dsimp; linarith [hz.1])) : ContinuousOn g' _)
  refine ⟨max M 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have hbound : ‖g z - g 1‖ ≤ max M 0 * ‖z - 1‖ :=
    (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hderiv x hx).hasDerivWithinAt)
      (fun x hx ↦ (hM x hx).trans (le_max_left _ _)) ⟨by norm_num, le_rfl⟩ hz
  simpa [g, Real.one_rpow, Real.norm_eq_abs, abs_sub_comm z 1, abs_of_nonneg (sub_nonneg.mpr hz.2)]
    using hbound

private lemma exists_bound_second_diff_rpow (α : ℝ) :
    ∃ M ≥ 0, ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), |(1 + u) ^ α + (1 - u) ^ α - 2| ≤ M * u ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ α + (1 - t) ^ α - 2
  let f' : ℝ → ℝ := fun t ↦ α * (1 + t) ^ (α - 1) - α * (1 - t) ^ (α - 1)
  let f'' : ℝ → ℝ := fun t ↦
    α * (α - 1) * (1 + t) ^ (α - 2) + α * (α - 1) * (1 - t) ^ (α - 2)
  have hd_add : ∀ q t : ℝ, 0 ≤ t →
      HasDerivAt (fun x : ℝ ↦ (1 + x) ^ q) (q * (1 + t) ^ (q - 1)) t := fun q t ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := q) (x := 1 + t)
      (Or.inl (by linarith))).comp t ((hasDerivAt_id t).const_add 1)
    have hfun : ((fun x : ℝ ↦ x ^ q) ∘ fun x : ℝ ↦ 1 + x) = fun x : ℝ ↦ (1 + x) ^ q := rfl
    rwa [hfun, mul_one] at h
  have hd_sub : ∀ q t : ℝ, t ≤ 1 / 2 →
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ q) (-(q * (1 - t) ^ (q - 1))) t := fun q t ht ↦ by
    have h := (Real.hasDerivAt_rpow_const (p := q) (x := 1 - t)
      (Or.inl (by linarith))).comp t ((hasDerivAt_id t).const_sub 1)
    have hfun : ((fun x : ℝ ↦ x ^ q) ∘ fun x : ℝ ↦ 1 - x) = fun x : ℝ ↦ (1 - x) ^ q := rfl
    rwa [hfun, mul_neg, mul_one] at h
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (f' t) t := fun t ht ↦ by
    have h := ((hd_add α t ht.1).add (hd_sub α t ht.2)).sub_const 2
    rwa [← sub_eq_add_neg] at h
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have h := ((hd_add (α - 1) t ht.1).const_mul α).sub ((hd_sub (α - 1) t ht.2).const_mul α)
    have hval : α * ((α - 1) * (1 + t) ^ (α - 1 - 1)) -
        α * -((α - 1) * (1 - t) ^ (α - 1 - 1)) = f'' t := by
      dsimp [f'']; rw [show α - 1 - 1 = α - 2 by ring]; ring
    rwa [hval] at h
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
      fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))).add
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun t ht ↦ Or.inl (by dsimp; linarith [ht.2]))) :
      ContinuousOn f'' (Set.Icc (0 : ℝ) (1 / 2)))
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hf'_bound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ‖f' t‖ ≤ M * t := fun t ht ↦ by
    have h := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hf' x hx).hasDerivWithinAt)
      (fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)) ⟨le_rfl, by norm_num⟩ ht
    simpa [show f' 0 = 0 by simp [f'], Real.norm_eq_abs, abs_of_nonneg ht.1] using h
  refine ⟨M, hMnn, fun u hu ↦ ?_⟩
  have hsub : Set.Icc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) (1 / 2) := Set.Icc_subset_Icc_right hu.2
  have h := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hf x (hsub hx)).hasDerivWithinAt)
    (fun x hx ↦ (hf'_bound x (hsub hx)).trans (mul_le_mul_of_nonneg_left hx.2 hMnn))
    ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
  simpa [f, show f 0 = 0 by simp [f]; ring, Real.norm_eq_abs, abs_of_nonneg hu.1,
    show M * u * u = M * u ^ 2 by ring] using h

private lemma continuousOn_oneDimFracPowerIntegrand {s α : ℝ} (hα₀ : 0 < α) :
    ContinuousOn (oneDimFracPowerIntegrand s α) (Set.Ioi 0) :=
  ((((continuousOn_const.add continuousOn_id).rpow_const
      fun u hu ↦ Or.inl (by dsimp; linarith [mem_Ioi.mp hu])).add
    (((continuous_const.sub continuous_id).max continuous_const).continuousOn.rpow_const
      fun _ _ ↦ Or.inr hα₀.le)).sub continuousOn_const).div
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')
    fun u hu ↦ (Real.rpow_pos_of_pos hu _).ne'

private lemma continuousOn_oneDimPowerKernel (s α : ℝ) :
    ContinuousOn (oneDimPowerKernel s α) (Set.Ioo 0 1) :=
  ((continuousOn_const.sub
      (continuousOn_id.rpow_const fun z (hz : z ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hz.1.ne')).mul
    ((continuousOn_id.rpow_const fun z (hz : z ∈ Set.Ioo (0 : ℝ) 1) ↦ Or.inl hz.1.ne').sub
      continuousOn_const)).div
    ((continuousOn_const.sub continuousOn_id).rpow_const
      fun z hz ↦ Or.inl (by dsimp; linarith [hz.2]))
    fun z (hz : z ∈ Set.Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _).ne'

private lemma integrableOn_Ioo_one_sub_rpow {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun z : ℝ ↦ (1 - z) ^ p) (Set.Ioo (1 / 2 : ℝ) 1) volume := by
  have himg : (fun z : ℝ ↦ 1 - z) ⁻¹' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (1 / 2 : ℝ) 1 := by
    ext z; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  rw [← himg]
  exact ((Measure.measurePreserving_sub_left volume 1).integrableOn_comp_preimage
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr hp)

private lemma integrableOn_oneDimPowerKernel {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) :
    IntegrableOn (oneDimPowerKernel s α) (Set.Ioo (0 : ℝ) 1) volume := by
  have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (3 / 4) ∪ Set.Ioo (1 / 2 : ℝ) 1 := by
    ext z; simp only [mem_Ioo, mem_union]
    exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_ge z (3 / 4)).elim (fun h ↦ Or.inl ⟨h0, h⟩)
      (fun h ↦ Or.inr ⟨by linarith, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith [h1]⟩)
        (fun ⟨h0, h1⟩ ↦ ⟨by linarith [h0], h1⟩)⟩
  rw [hunion]; refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn
        (fun z : ℝ ↦ ((1 / 4 : ℝ) ^ (1 + 2 * s))⁻¹ * (z ^ (2 * s - 1 - α) + 1))
        (Set.Ioo (0 : ℝ) (3 / 4)) volume :=
      (((intervalIntegral.integrableOn_Ioo_rpow_iff
        (by norm_num : (0 : ℝ) < 3 / 4)).mpr (by linarith)).add
        (integrableOn_const (by simp))).const_mul _
    refine hdom.mono' (((continuousOn_oneDimPowerKernel s α).mono
      (Set.Ioo_subset_Ioo_right (by norm_num))).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hnum1 : |1 - z ^ α| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_one hz.1.le (by linarith [hz.2]) hα₀.le))]
      linarith [Real.rpow_nonneg hz.1.le α]
    have hnum2 : |z ^ (2 * s - 1 - α) - 1| ≤ z ^ (2 * s - 1 - α) + 1 :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg hz.1.le _), abs_one])
    have hden_le : (1 / 4 : ℝ) ^ (1 + 2 * s) ≤ (1 - z) ^ (1 + 2 * s) :=
      Real.rpow_le_rpow (by norm_num) (by linarith [hz.2]) (by linarith)
    have : 0 < (1 / 4 : ℝ) ^ (1 + 2 * s) := Real.rpow_pos_of_pos (by norm_num) _
    rw [Real.norm_eq_abs, oneDimPowerKernel, abs_div, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hz.2] : 0 < 1 - z) _), div_eq_inv_mul]
    calc ((1 - z) ^ (1 + 2 * s))⁻¹ * (|1 - z ^ α| * |z ^ (2 * s - 1 - α) - 1|)
        ≤ ((1 / 4 : ℝ) ^ (1 + 2 * s))⁻¹ * (1 * (z ^ (2 * s - 1 - α) + 1)) := by gcongr
      _ = ((1 / 4 : ℝ) ^ (1 + 2 * s))⁻¹ * (z ^ (2 * s - 1 - α) + 1) := by ring
  · obtain ⟨C₁, hC₁, hB₁⟩ := exists_bound_rpow_sub_one α
    obtain ⟨C₂, _, hB₂⟩ := exists_bound_rpow_sub_one (2 * s - 1 - α)
    have hdom : IntegrableOn (fun z : ℝ ↦ (C₁ * C₂) * (1 - z) ^ (1 - 2 * s))
        (Set.Ioo (1 / 2 : ℝ) 1) volume :=
      (integrableOn_Ioo_one_sub_rpow (by linarith)).const_mul (C₁ * C₂)
    refine hdom.mono' (((continuousOn_oneDimPowerKernel s α).mono
      (Set.Ioo_subset_Ioo_left (by norm_num))).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have h1 : |1 - z ^ α| ≤ C₁ * (1 - z) := by rw [abs_sub_comm]; exact hB₁ z ⟨hz.1.le, hz.2.le⟩
    have h2 : |z ^ (2 * s - 1 - α) - 1| ≤ C₂ * (1 - z) := hB₂ z ⟨hz.1.le, hz.2.le⟩
    rw [Real.norm_eq_abs, oneDimPowerKernel, abs_div, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos h1z _)]
    calc |1 - z ^ α| * |z ^ (2 * s - 1 - α) - 1| / (1 - z) ^ (1 + 2 * s)
        ≤ (C₁ * (1 - z)) * (C₂ * (1 - z)) / (1 - z) ^ (1 + 2 * s) := by gcongr
      _ = (C₁ * C₂) * ((1 - z) ^ (2 : ℝ) / (1 - z) ^ (1 + 2 * s)) := by rw [Real.rpow_two]; ring
      _ = (C₁ * C₂) * (1 - z) ^ (1 - 2 * s) := by rw [← Real.rpow_sub h1z]; congr 2; ring

private lemma Ioi_eq_Ioc_union_Ioi {ε : ℝ} (hε1 : ε < 1) :
    Set.Ioi ε = Set.Ioc ε 1 ∪ Set.Ioi (1 : ℝ) := by
  ext u; simp only [mem_Ioi, mem_Ioc, mem_union]
  exact ⟨fun hu ↦ (le_or_gt u 1).elim (fun h ↦ Or.inl ⟨hu, h⟩) Or.inr,
    fun h ↦ h.elim And.left (fun hu ↦ hε1.trans hu)⟩

private lemma integrableOn_tail_pos_term {s α ε : ℝ}
    (hs₀ : 0 < s) (hα₀ : 0 < α) (hα₁ : α < 2 * s) (hε : 0 < ε) (hε1 : ε < 1) :
    IntegrableOn (fun u : ℝ ↦ ((1 + u) ^ α - 1) / u ^ (1 + 2 * s)) (Set.Ioi ε) volume := by
  have hcont : ContinuousOn (fun u : ℝ ↦ ((1 + u) ^ α - 1) / u ^ (1 + 2 * s)) (Set.Ici ε) :=
    (((continuousOn_const.add continuousOn_id).rpow_const
        fun u hu ↦ Or.inl (by dsimp; linarith [mem_Ici.mp hu])).sub continuousOn_const).div
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (by dsimp; linarith [mem_Ici.mp hu]))
      fun u hu ↦ (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp hu]) _).ne'
  rw [Ioi_eq_Ioc_union_Ioi hε1]; refine IntegrableOn.union ?_ ?_
  · exact (hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun u : ℝ ↦ 2 ^ α * u ^ (α - 1 - 2 * s) + u ^ (-(1 + 2 * s)))
        (Set.Ioi (1 : ℝ)) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 ^ α)).add
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
    refine hdom.mono' ((hcont.mono (fun u hu ↦ le_of_lt (hε1.trans hu))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have h1u : (1 + u) ^ α ≤ 2 ^ α * u ^ α := by
      rw [← Real.mul_rpow (by norm_num) hu0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith [mem_Ioi.mp hu]) hα₀.le
    have habs : |(1 + u) ^ α - 1| ≤ 2 ^ α * u ^ α + 1 :=
      (abs_sub _ _).trans
        (by rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_one]; linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    calc |(1 + u) ^ α - 1| / u ^ (1 + 2 * s)
        ≤ (2 ^ α * u ^ α + 1) / u ^ (1 + 2 * s) := by gcongr
      _ = 2 ^ α * (u ^ α / u ^ (1 + 2 * s)) + (u ^ (1 + 2 * s))⁻¹ := by ring
      _ = 2 ^ α * u ^ (α - 1 - 2 * s) + u ^ (-(1 + 2 * s)) := by
          rw [← Real.rpow_sub hu0, ← Real.rpow_neg hu0.le]; congr 3; ring

private lemma integral_tail_pos_term_eq {s α ε : ℝ} (hε : 0 < ε) :
    ∫ u in Set.Ioi ε, ((1 + u) ^ α - 1) / u ^ (1 + 2 * s) =
      ∫ z in Set.Ioo (0 : ℝ) (1 + ε)⁻¹,
        ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s) := by
  let φ : ℝ → ℝ := fun z ↦ z⁻¹ - 1
  have himg : φ '' Set.Ioo (0 : ℝ) (1 + ε)⁻¹ = Set.Ioi ε := by
    ext u; simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    exact ⟨fun ⟨z, ⟨hz0, hz1⟩, h⟩ ↦ by linarith [(lt_inv_comm₀ (by linarith) hz0).mpr hz1],
      fun hu ↦ ⟨(1 + u)⁻¹, ⟨inv_pos.mpr (by linarith), inv_strictAnti₀ (by linarith) (by linarith)⟩,
        by rw [inv_inv]; ring⟩⟩
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 + ε)⁻¹, HasDerivWithinAt φ (-(z ^ 2)⁻¹)
      (Set.Ioo (0 : ℝ) (1 + ε)⁻¹) z := fun z hz ↦
    ((hasDerivAt_inv hz.1.ne').sub_const 1).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) (1 + ε)⁻¹) := fun _ _ _ _ h ↦
    inv_injective (by dsimp [φ] at h; linarith)
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hz0 : 0 < z := hz.1
  have h1z : 0 < 1 - z := sub_pos.mpr (hz.2.trans (inv_lt_one_of_one_lt₀ (by linarith)))
  have hφ : φ z = (1 - z) / z := by dsimp [φ]; field_simp [hz0.ne']
  have h1φ : 1 + φ z = z⁻¹ := by dsimp [φ]; ring
  have habs : |-(z ^ 2)⁻¹| = z ^ (-2 : ℝ) := by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hz0)), ← Real.rpow_two z,
      ← Real.rpow_neg hz0.le]
  have hnum : (z⁻¹) ^ α - 1 = (1 - z ^ α) * z ^ (-α) := by
    rw [Real.inv_rpow hz0.le, ← Real.rpow_neg hz0.le]
    have hmul : z ^ α * z ^ (-α) = 1 := by
      rw [← Real.rpow_add hz0, add_neg_cancel, Real.rpow_zero]
    linarith [show (1 - z ^ α) * z ^ (-α) = z ^ (-α) - z ^ α * z ^ (-α) by ring]
  have hden : ((1 - z) / z) ^ (1 + 2 * s) = (1 - z) ^ (1 + 2 * s) / z ^ (1 + 2 * s) :=
    Real.div_rpow h1z.le hz0.le _
  have hexp : z ^ (-2 : ℝ) * z ^ (1 + 2 * s) * z ^ (-α) = z ^ (2 * s - 1 - α) := by
    rw [← Real.rpow_add hz0, ← Real.rpow_add hz0]; congr 1; ring
  rw [smul_eq_mul, habs, h1φ, hφ, hnum, hden]
  calc z ^ (-2 : ℝ) * ((1 - z ^ α) * z ^ (-α) / ((1 - z) ^ (1 + 2 * s) / z ^ (1 + 2 * s)))
      = ((1 - z ^ α) * (z ^ (-2 : ℝ) * z ^ (1 + 2 * s) * z ^ (-α))) / (1 - z) ^ (1 + 2 * s) := by
        rw [div_div_eq_mul_div]; ring
    _ = ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s) := by rw [hexp]

private lemma integral_mid_neg_term_eq {s α ε : ℝ} :
    ∫ u in Set.Ioo ε 1, ((1 - u) ^ α - 1) / u ^ (1 + 2 * s) =
      ∫ z in Set.Ioo (0 : ℝ) (1 - ε), (z ^ α - 1) / (1 - z) ^ (1 + 2 * s) := by
  let ψ : ℝ → ℝ := fun z ↦ 1 - z
  have himg : ψ '' Set.Ioo (0 : ℝ) (1 - ε) = Set.Ioo ε 1 := by
    ext u; simp only [mem_image, mem_Ioo, ψ]
    exact ⟨fun ⟨z, ⟨h0, h1⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨1 - u, ⟨by linarith [h1], by linarith [h0]⟩, by ring⟩⟩
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 - ε),
      HasDerivWithinAt ψ (-1) (Set.Ioo (0 : ℝ) (1 - ε)) z := fun z _ ↦
    ((hasDerivAt_id z).const_sub 1).hasDerivWithinAt
  have hinj : Set.InjOn ψ (Set.Ioo (0 : ℝ) (1 - ε)) := fun _ _ _ _ h ↦ by dsimp [ψ] at h; linarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by simp [ψ]

private lemma tendsto_overlap_integral_zero {s α : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Tendsto
      (fun ε : ℝ ↦ ∫ z in Set.Ico (1 - ε) (1 + ε)⁻¹,
        ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hCnn, hB⟩ := exists_bound_rpow_sub_one α
  let M : ℝ := max 1 ((1 / 2 : ℝ) ^ (2 * s - 1 - α))
  let K : ℝ := C * M * 2 ^ (1 + 2 * s)
  have hKnn : 0 ≤ K := mul_nonneg (mul_nonneg hCnn (le_trans zero_le_one (le_max_left _ _)))
    (Real.rpow_nonneg (by norm_num) _)
  have hlim : Tendsto (fun ε : ℝ ↦ K * ε ^ (2 - 2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 - 2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (2 - 2 * s))) :=
      ((Real.continuous_rpow_const
        (by linarith : (0 : ℝ) ≤ 2 - 2 * s)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by linarith : (2 - 2 * s : ℝ) ≠ 0)] using h0.const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε2 : ε < 1 / 2 := hε.2
  have hle : 1 - ε ≤ (1 + ε)⁻¹ := by
    have hmul : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith [sq_pos_of_pos hε0]
    exact ((le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)).mpr (by linarith)).trans_eq (one_div _)
  have hpt : ∀ z ∈ Set.Ico (1 - ε) (1 + ε)⁻¹,
      ‖((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s)‖ ≤ K * ε ^ (-2 * s) := by
    intro z hz
    have hz_lo : 1 / 2 ≤ z := by linarith [hz.1]
    have hz_hi : z ≤ 1 := hz.2.le.trans (inv_le_one_of_one_le₀ (by linarith))
    have h1z_ge : ε / 2 ≤ 1 - z := by
      have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
        field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
      have h2 : ε / 2 ≤ ε / (1 + ε) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
      linarith [hz.2]
    have hz_rpow : z ^ (2 * s - 1 - α) ≤ M := (le_total 0 (2 * s - 1 - α)).elim
      (fun hp ↦ (Real.rpow_le_one (by linarith) hz_hi hp).trans (le_max_left _ _))
      (fun hp ↦ (Real.rpow_le_rpow_of_nonpos (by norm_num) hz_lo hp).trans (le_max_right _ _))
    have hnum1 : |1 - z ^ α| ≤ C * ε := by
      rw [abs_sub_comm]
      exact (hB z ⟨hz_lo, hz_hi⟩).trans (mul_le_mul_of_nonneg_left (by linarith [hz.1]) hCnn)
    have hden : (ε / 2) ^ (1 + 2 * s) ≤ (1 - z) ^ (1 + 2 * s) :=
      Real.rpow_le_rpow (by linarith) h1z_ge (by linarith)
    have : 0 < (ε / 2) ^ (1 + 2 * s) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc |1 - z ^ α| * z ^ (2 * s - 1 - α) / (1 - z) ^ (1 + 2 * s)
        ≤ (C * ε) * M / (ε / 2) ^ (1 + 2 * s) := by gcongr
      _ = (C * M * 2 ^ (1 + 2 * s)) * (ε / ε ^ (1 + 2 * s)) := by
          rw [Real.div_rpow hε0.le (by norm_num)]; field_simp
      _ = K * ε ^ (-2 * s) := by
          have hdiv := Real.rpow_sub hε0 1 (1 + 2 * s)
          rw [Real.rpow_one] at hdiv; rw [← hdiv]; congr 2; ring
  have hnorm_le :
      ‖∫ z in Set.Ico (1 - ε) (1 + ε)⁻¹,
          ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s)‖ ≤
        (K * ε ^ (-2 * s)) * ((1 + ε)⁻¹ - (1 - ε)) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Set.Ico (1 - ε) (1 + ε)⁻¹) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) hpt
    rw [Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)] at h
    linarith
  have hlen : (1 + ε)⁻¹ - (1 - ε) ≤ ε ^ 2 := by
    rw [show (1 + ε)⁻¹ - (1 - ε) = ε ^ 2 / (1 + ε) by
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring]
    exact div_le_self (sq_nonneg ε) (by linarith)
  calc ‖∫ z in Set.Ico (1 - ε) (1 + ε)⁻¹,
          ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s)‖
      ≤ (K * ε ^ (-2 * s)) * ((1 + ε)⁻¹ - (1 - ε)) := hnorm_le
    _ ≤ (K * ε ^ (-2 * s)) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hlen (mul_nonneg hKnn (Real.rpow_nonneg hε0.le _))
    _ = K * (ε ^ (-2 * s) * ε ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
    _ = K * ε ^ (2 - 2 * s) := by rw [← Real.rpow_add hε0]; congr 2; ring

private lemma oneDimFracPower_trunc_eq {s α ε : ℝ}
    (hs₀ : 0 < s) (hα₀ : 0 < α) (hα₁ : α < 2 * s)
    (hint : IntegrableOn (oneDimFracPowerIntegrand s α) (Set.Ioi 0) volume)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∫ u in Set.Ioi ε, oneDimFracPowerIntegrand s α u =
      (∫ z in Set.Ioo (0 : ℝ) (1 - ε), oneDimPowerKernel s α z) +
        (∫ z in Set.Ico (1 - ε) (1 + ε)⁻¹,
          ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s)) - 1 / (2 * s) := by
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := by linarith [hε.2]
  let f₁ : ℝ → ℝ := fun u ↦ ((1 + u) ^ α - 1) / u ^ (1 + 2 * s)
  let f₂ : ℝ → ℝ := fun u ↦ ((1 - u) ^ α - 1) / u ^ (1 + 2 * s)
  let g₁ : ℝ → ℝ := fun z ↦ ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s)
  let g₂ : ℝ → ℝ := fun z ↦ (z ^ α - 1) / (1 - z) ^ (1 + 2 * s)
  have hf₁ : IntegrableOn f₁ (Set.Ioi ε) volume :=
    integrableOn_tail_pos_term hs₀ hα₀ hα₁ hε0 hε1
  have hf₂ : IntegrableOn f₂ (Set.Ioc ε 1) volume :=
    ((((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hα₀.le).sub
      continuousOn_const).div
      (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Icc ε 1) ↦ Or.inl (by dsimp; linarith [hu.1]))
      fun u hu ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hu.1]) _).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hf₃ : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + 2 * s))) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hdisj : Disjoint (Set.Ioc ε 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hstep1 : ∫ u in Set.Ioi ε, oneDimFracPowerIntegrand s α u =
      (∫ u in Set.Ioi ε, f₁ u) + (∫ u in Set.Ioo ε 1, f₂ u) - 1 / (2 * s) := by
    have hA : ∫ u in Set.Ioc ε 1, oneDimFracPowerIntegrand s α u =
        (∫ u in Set.Ioc ε 1, f₁ u) + ∫ u in Set.Ioc ε 1, f₂ u := by
      rw [← integral_add (hf₁.mono_set Set.Ioc_subset_Ioi_self) hf₂]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        simp only [oneDimFracPowerIntegrand_def, f₁, f₂, max_eq_left (sub_nonneg.mpr hu.2)]; ring
    have hB : ∫ u in Set.Ioi (1 : ℝ), oneDimFracPowerIntegrand s α u =
        (∫ u in Set.Ioi (1 : ℝ), f₁ u) - ∫ u in Set.Ioi (1 : ℝ), u ^ (-(1 + 2 * s)) := by
      rw [← integral_sub (hf₁.mono_set (Set.Ioi_subset_Ioi hε1.le)) hf₃]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        simp only [oneDimFracPowerIntegrand_def, f₁,
          max_eq_right (by linarith [mem_Ioi.mp hu] : 1 - u ≤ 0), Real.zero_rpow hα₀.ne', add_zero,
          Real.rpow_neg (lt_trans zero_lt_one hu).le]; ring
    have hC : ∫ u in Set.Ioi (1 : ℝ), u ^ (-(1 + 2 * s)) = 1 / (2 * s) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow,
        show -(1 + 2 * s) + 1 = -(2 * s) by ring, neg_div_neg_eq]
    have hf₁_split : ∫ u in Set.Ioi ε, f₁ u =
        (∫ u in Set.Ioc ε 1, f₁ u) + ∫ u in Set.Ioi (1 : ℝ), f₁ u := by
      rw [Ioi_eq_Ioc_union_Ioi hε1, setIntegral_union hdisj measurableSet_Ioi
        (hf₁.mono_set Set.Ioc_subset_Ioi_self) (hf₁.mono_set (Set.Ioi_subset_Ioi hε1.le))]
    have hmain_split : ∫ u in Set.Ioi ε, oneDimFracPowerIntegrand s α u =
        (∫ u in Set.Ioc ε 1, oneDimFracPowerIntegrand s α u) +
          ∫ u in Set.Ioi (1 : ℝ), oneDimFracPowerIntegrand s α u := by
      rw [Ioi_eq_Ioc_union_Ioi hε1, setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hε0.le)))
        (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have hf₂_eq : ∫ u in Set.Ioc ε 1, f₂ u = ∫ u in Set.Ioo ε 1, f₂ u :=
      integral_Ioc_eq_integral_Ioo
    rw [hmain_split, hA, hB, hC, hf₁_split, hf₂_eq]; ring
  have hlt_end : 1 - ε < (1 + ε)⁻¹ := by
    have hmul : (1 - ε) * (1 + ε) < 1 := by nlinarith [sq_pos_of_pos hε0]
    exact ((lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)).mpr (by linarith)).trans_eq (one_div _)
  have hinv_lt : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg₁_int : IntegrableOn g₁ (Set.Ioo (0 : ℝ) (1 + ε)⁻¹) volume := by
    have hcont_g₁ : ContinuousOn (fun z : ℝ ↦ (1 - z ^ α) / (1 - z) ^ (1 + 2 * s))
        (Set.Icc (0 : ℝ) (1 + ε)⁻¹) :=
      (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα₀.le)).div
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun z hz ↦ Or.inl (by dsimp; linarith [hz.2, hinv_lt]))
        fun z hz ↦ (Real.rpow_pos_of_pos (by linarith [hz.2, hinv_lt]) _).ne'
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g₁
    have hdom : IntegrableOn (fun z : ℝ ↦ B * z ^ (2 * s - 1 - α))
        (Set.Ioo (0 : ℝ) (1 + ε)⁻¹) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff
        (inv_pos.mpr (by linarith))).mpr (by linarith)).const_mul B
    have hmeas : AEStronglyMeasurable g₁ (volume.restrict (Set.Ioo (0 : ℝ) (1 + ε)⁻¹)) := by
      have h3 : ContinuousOn (fun z : ℝ ↦ z ^ (2 * s - 1 - α)) (Set.Ioo (0 : ℝ) (1 + ε)⁻¹) :=
        continuousOn_id.rpow_const fun z hz ↦ Or.inl hz.1.ne'
      have hmul : ContinuousOn (fun z : ℝ ↦ ((1 - z ^ α) / (1 - z) ^ (1 + 2 * s)) *
          z ^ (2 * s - 1 - α)) (Set.Ioo (0 : ℝ) (1 + ε)⁻¹) :=
        (hcont_g₁.mono Set.Ioo_subset_Icc_self).mul h3
      exact (hmul.congr fun z _ ↦ by dsimp [g₁]; ring).aestronglyMeasurable measurableSet_Ioo
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [show g₁ z = ((1 - z ^ α) / (1 - z) ^ (1 + 2 * s)) * z ^ (2 * s - 1 - α) by
      dsimp [g₁]; ring, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _)]
    exact mul_le_mul_of_nonneg_right (hB z ⟨hz.1.le, hz.2.le⟩) (Real.rpow_nonneg hz.1.le _)
  have hg₂_int : IntegrableOn g₂ (Set.Ioo (0 : ℝ) (1 - ε)) volume :=
    (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα₀.le).sub continuousOn_const).div
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun z (hz : z ∈ Set.Icc (0 : ℝ) (1 - ε)) ↦ Or.inl (by dsimp; linarith [hz.2]))
      fun z hu ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hu.2]) _).ne').integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hz_split : Set.Ioo (0 : ℝ) (1 + ε)⁻¹ =
      Set.Ioo (0 : ℝ) (1 - ε) ∪ Set.Ico (1 - ε) (1 + ε)⁻¹ := by
    ext z; simp only [mem_Ioo, mem_Ico, mem_union]
    exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_ge z (1 - ε)).elim (fun h ↦ Or.inl ⟨h0, h⟩)
        (fun h ↦ Or.inr ⟨h, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans hlt_end⟩)
        (fun ⟨h0, h1⟩ ↦ ⟨by linarith [h0], h1⟩)⟩
  have hz_disj : Disjoint (Set.Ioo (0 : ℝ) (1 - ε)) (Set.Ico (1 - ε) (1 + ε)⁻¹) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hg₁_split : ∫ z in Set.Ioo (0 : ℝ) (1 + ε)⁻¹, g₁ z =
      (∫ z in Set.Ioo (0 : ℝ) (1 - ε), g₁ z) + ∫ z in Set.Ico (1 - ε) (1 + ε)⁻¹, g₁ z := by
    rw [hz_split, setIntegral_union hz_disj measurableSet_Ico
      (hg₁_int.mono_set (Set.Ioo_subset_Ioo_right hlt_end.le))
      (hg₁_int.mono_set (fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩))]
  have hcomb : (∫ z in Set.Ioo (0 : ℝ) (1 - ε), g₁ z) + (∫ z in Set.Ioo (0 : ℝ) (1 - ε), g₂ z) =
      ∫ z in Set.Ioo (0 : ℝ) (1 - ε), oneDimPowerKernel s α z := by
    rw [← integral_add (hg₁_int.mono_set (Set.Ioo_subset_Ioo_right hlt_end.le)) hg₂_int]
    exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by
      dsimp [g₁, g₂, oneDimPowerKernel]; ring
  rw [hstep1, integral_tail_pos_term_eq hε0, integral_mid_neg_term_eq, hg₁_split]; linarith

end Helpers

section SignTrichotomy

/-- For `s ∈ (0, 1)` and `α ∈ (0, 2s)`, the one-dimensional fractional power integrand is
Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_oneDimFracPowerIntegrand {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) :
    IntegrableOn (oneDimFracPowerIntegrand s α) (Set.Ioi 0) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 (1 / 2) ∪ (Set.Icc (1 / 2) 1 ∪ Set.Ioi 1) := by
    ext u; simp only [mem_Ioi, mem_Ioo, mem_Icc, mem_union]
    exact ⟨fun hu ↦ (lt_or_ge u (1 / 2)).elim (fun h1 ↦ Or.inl ⟨hu, h1⟩)
        (fun h1 ↦ (le_or_gt u 1).elim (fun h2 ↦ Or.inr (Or.inl ⟨h1, h2⟩)) (Or.inr ∘ Or.inr)),
      fun h ↦ h.elim And.left
        (fun h ↦ h.elim (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith))⟩
  rw [hunion]; refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · obtain ⟨M, _, hB⟩ := exists_bound_second_diff_rpow α
    have hdom : IntegrableOn (fun u : ℝ ↦ M * u ^ (1 - 2 * s)) (Set.Ioo 0 (1 / 2)) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff
        (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith)).const_mul M
    refine hdom.mono' (((continuousOn_oneDimFracPowerIntegrand hα₀).mono
      Set.Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, oneDimFracPowerIntegrand_def, max_eq_left (by linarith [hu.2]), abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    calc |(1 + u) ^ α + (1 - u) ^ α - 2| / u ^ (1 + 2 * s)
        ≤ (M * u ^ 2) / u ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (hB u ⟨hu.1.le, hu.2.le⟩) (Real.rpow_nonneg hu.1.le _)
      _ = M * (u ^ (2 : ℝ) / u ^ (1 + 2 * s)) := by rw [Real.rpow_two]; ring
      _ = M * u ^ (1 - 2 * s) := by rw [← Real.rpow_sub hu.1]; congr 2; ring
  · exact ((continuousOn_oneDimFracPowerIntegrand hα₀).mono
      (fun u (hu : u ∈ Set.Icc (1 / 2 : ℝ) 1) ↦
        show (0 : ℝ) < u by linarith [hu.1])).integrableOn_Icc
  · have hdom : IntegrableOn
        (fun u : ℝ ↦ 2 ^ α * u ^ (α - 1 - 2 * s) + 2 * u ^ (-(1 + 2 * s)))
        (Set.Ioi (1 : ℝ)) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 ^ α)).add
        ((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul 2)
    refine hdom.mono' (((continuousOn_oneDimFracPowerIntegrand hα₀).mono
      (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have h1u : (1 + u) ^ α ≤ 2 ^ α * u ^ α := by
      rw [← Real.mul_rpow (by norm_num) hu0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith [mem_Ioi.mp hu]) hα₀.le
    have habs : |(1 + u) ^ α - 2| ≤ 2 ^ α * u ^ α + 2 :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_pos (by norm_num)]; linarith)
    rw [Real.norm_eq_abs, oneDimFracPowerIntegrand_def, max_eq_right (by linarith [mem_Ioi.mp hu]),
      Real.zero_rpow hα₀.ne', add_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    calc |(1 + u) ^ α - 2| / u ^ (1 + 2 * s)
        ≤ (2 ^ α * u ^ α + 2) / u ^ (1 + 2 * s) := by gcongr
      _ = 2 ^ α * (u ^ α / u ^ (1 + 2 * s)) + 2 * (u ^ (1 + 2 * s))⁻¹ := by ring
      _ = 2 ^ α * u ^ (α - 1 - 2 * s) + 2 * u ^ (-(1 + 2 * s)) := by
          rw [← Real.rpow_sub hu0, ← Real.rpow_neg hu0.le]; congr 3; ring

/-- Bounded-interval representation of the one-dimensional fractional power constant:
for `s ∈ (0, 1)` and `α ∈ (0, 2s)`, `oneDimFracPowerConst s α` equals the integral of
`((1 - z ^ α) * (z ^ (2 * s - 1 - α) - 1)) / (1 - z) ^ (1 + 2 * s)` over `Set.Ioo 0 1`
minus `1 / (2 * s)`. -/
theorem oneDimFracPowerConst_eq_integral_Ioo_sub {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) :
    oneDimFracPowerConst s α =
      (∫ z in Set.Ioo (0 : ℝ) 1,
        ((1 - z ^ α) * (z ^ (2 * s - 1 - α) - 1)) / (1 - z) ^ (1 + 2 * s)) - 1 / (2 * s) := by
  have hint_main := integrableOn_oneDimFracPowerIntegrand hs₀ hs₁ hα₀ hα₁
  have hlhs : Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioi ε, oneDimFracPowerIntegrand s α u)
      (𝓝[>] (0 : ℝ)) (𝓝 (oneDimFracPowerConst s α)) := by
    have hcov : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦ Set.Ioi ε) :=
      aecover_Ioi_of_Ioi (tendsto_id.mono_left nhdsWithin_le_nhds)
    refine (hcov.integral_tendsto_of_countably_generated hint_main).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left (le_of_lt hε)]
  have hrhs1 : Tendsto (fun ε : ℝ ↦ ∫ z in Set.Ioo (0 : ℝ) (1 - ε), oneDimPowerKernel s α z)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s α z)) := by
    have hsub1 : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using h
    have hcov := aecover_Ioo_of_Ioo (μ := volume) (A := (0 : ℝ)) (B := 1) tendsto_const_nhds hsub1
    refine (hcov.integral_tendsto_of_countably_generated
      (integrableOn_oneDimPowerKernel hs₀ hs₁ hα₀ hα₁)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.Ioo_inter_Ioo, max_self,
      min_eq_left (by linarith [mem_Ioi.mp hε])]
  have hrhs : Tendsto
      (fun ε : ℝ ↦ (∫ z in Set.Ioo (0 : ℝ) (1 - ε), oneDimPowerKernel s α z) +
        (∫ z in Set.Ico (1 - ε) (1 + ε)⁻¹,
          ((1 - z ^ α) * z ^ (2 * s - 1 - α)) / (1 - z) ^ (1 + 2 * s)) - 1 / (2 * s))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s α z) - 1 / (2 * s))) := by
    simpa using (hrhs1.add (tendsto_overlap_integral_zero hs₀ hs₁)).sub_const (1 / (2 * s))
  refine tendsto_nhds_unique hlhs (hrhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact (oneDimFracPower_trunc_eq hs₀ hα₀ hα₁ hint_main hε).symm

/-- At the critical exponent `α = s`, the one-dimensional fractional power constant vanishes:
`oneDimFracPowerConst s s = 0`. -/
theorem oneDimFracPowerConst_self {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    oneDimFracPowerConst s s = 0 := by
  let G : ℝ → ℝ := fun z ↦ -(1 / (2 * s)) * (1 - z) ^ (-2 * s) * (1 - z ^ s) ^ 2
  have hG0 : G 0 = -(1 / (2 * s)) := by simp [G, Real.zero_rpow hs₀.ne']
  have hG1 : G 1 = 0 := by simp [G]
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (oneDimPowerKernel s s z) z := fun z hz ↦ by
    have hz0 : 0 < z := hz.1
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (-2 * s))
        (2 * s * (1 - z) ^ (-(1 + 2 * s))) z := by
      have h := (Real.hasDerivAt_rpow_const (p := -2 * s) (x := 1 - z)
        (Or.inl h1z.ne')).comp z ((hasDerivAt_id z).const_sub 1)
      have hfun : ((fun x : ℝ ↦ x ^ (-2 * s)) ∘ fun x : ℝ ↦ 1 - x) =
          fun x : ℝ ↦ (1 - x) ^ (-2 * s) := rfl
      have hval : -2 * s * (1 - z) ^ (-2 * s - 1) * -1 = 2 * s * (1 - z) ^ (-(1 + 2 * s)) := by
        rw [show -2 * s - 1 = -(1 + 2 * s) by ring]; ring
      rwa [hfun, hval] at h
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ s) ^ 2)
        (-2 * s * z ^ (s - 1) * (1 - z ^ s)) z := by
      have hsq := ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hz0.ne')).const_sub 1).pow 2
      convert hsq using 1; ring
    convert (h1.mul h2).const_mul (-(1 / (2 * s))) using 1
    · ext x; simp [G, mul_assoc]
    · have hr1 : (1 - z) ^ (-2 * s) = (1 - z) * (1 - z) ^ (-(1 + 2 * s)) := by
        have h := Real.rpow_add h1z 1 (-(1 + 2 * s))
        rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
      have hr2 : z * z ^ (s - 1) = z ^ s := by
        have h := Real.rpow_add hz0 1 (s - 1)
        rw [Real.rpow_one] at h; rw [← h]; congr 1; ring
      have hsub : (1 - z) * z ^ (s - 1) = z ^ (s - 1) - z ^ s := by
        calc (1 - z) * z ^ (s - 1) = z ^ (s - 1) - z * z ^ (s - 1) := by ring
          _ = z ^ (s - 1) - z ^ s := by rw [hr2]
      rw [oneDimPowerKernel, show 2 * s - 1 - s = s - 1 by ring, hr1, Real.rpow_neg h1z.le]
      field_simp [show 2 * s ≠ 0 by linarith]
      calc (1 - z ^ s) * (z ^ (s - 1) - 1)
          = -(1 - z ^ s) * (1 - z ^ s - (z ^ (s - 1) - z ^ s)) := by ring
        _ = -(1 - z ^ s) * (1 - z ^ s - (1 - z) * z ^ (s - 1)) := by rw [hsub]
        _ = -((1 - z ^ s) * (1 - z ^ s - z ^ (s - 1) * (1 - z))) := by ring
  have hcont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · exact ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (by norm_num)))).mul ((continuousAt_const.sub
          ((Real.continuous_rpow_const hs₀.le).continuousAt)).pow 2)).continuousWithinAt
    · rcases eq_or_lt_of_le hz.2 with rfl | hz1
      · rw [ContinuousWithinAt, hG1]
        obtain ⟨C, _, hB⟩ := exists_bound_rpow_sub_one s
        let K : ℝ := (1 / (2 * s)) * C ^ 2
        have hlim : Tendsto (fun x : ℝ ↦ K * (1 - x) ^ (2 - 2 * s))
            (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 0) := by
          have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 0) := by
            have h : Tendsto (fun x : ℝ ↦ (1 : ℝ) - x) (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (1 - 1)) :=
              tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
            simpa using h
          have hr : Tendsto (fun x : ℝ ↦ (1 - x) ^ (2 - 2 * s))
              (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 ((0 : ℝ) ^ (2 - 2 * s))) :=
            ((Real.continuous_rpow_const
              (by linarith : (0 : ℝ) ≤ 2 - 2 * s)).continuousAt.tendsto).comp hsub
          simpa [Real.zero_rpow (by linarith : (2 - 2 * s : ℝ) ≠ 0)] using hr.const_mul K
        refine squeeze_zero_norm' ?_ hlim
        have hmem : Set.Icc (1 / 2 : ℝ) 1 ∈ 𝓝[Set.Icc (0 : ℝ) 1] 1 :=
          mem_nhdsWithin.mpr ⟨Set.Ioi (1 / 2 : ℝ), isOpen_Ioi, by norm_num,
            fun x hx ↦ ⟨le_of_lt hx.1, hx.2.2⟩⟩
        filter_upwards [hmem] with x hx
        rcases eq_or_lt_of_le hx.2 with rfl | hx1
        · simp [G, Real.zero_rpow (by linarith : (2 - 2 * s : ℝ) ≠ 0)]
        · have h1x : 0 < 1 - x := sub_pos.mpr hx1
          have hbx : |1 - x ^ s| ≤ C * (1 - x) := by rw [abs_sub_comm]; exact hB x hx
          rw [Real.norm_eq_abs, show G x = -(1 / (2 * s)) * (1 - x) ^ (-2 * s) * (1 - x ^ s) ^ 2
            from rfl, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * s)),
            abs_of_pos (Real.rpow_pos_of_pos h1x _), abs_pow]
          calc 1 / (2 * s) * (1 - x) ^ (-2 * s) * |1 - x ^ s| ^ 2
              ≤ 1 / (2 * s) * (1 - x) ^ (-2 * s) * (C * (1 - x)) ^ 2 := by gcongr
            _ = K * ((1 - x) ^ (-2 * s) * (1 - x) ^ (2 : ℝ)) := by
                rw [Real.rpow_two]; dsimp [K]; ring
            _ = K * (1 - x) ^ (2 - 2 * s) := by rw [← Real.rpow_add h1x]; congr 2; ring
      · exact (hderiv z ⟨hz0, hz1⟩).continuousAt.continuousWithinAt
  have hftc : ∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s s z = 1 / (2 * s) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (integrableOn_oneDimPowerKernel hs₀ hs₁ hs₀ (by linarith)))
    rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hG1, hG0,
      zero_sub, neg_neg] at h
  rw [oneDimFracPowerConst_eq_integral_Ioo_sub hs₀ hs₁ hs₀ (by linarith)]
  change (∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s s z) - 1 / (2 * s) = 0
  rw [hftc, sub_self]

/-- Factorized `(0, 1)` integral representation of `oneDimFracPowerConst s α` obtained by
subtracting the vanishing critical kernel at `α = s`. -/
theorem oneDimFracPowerConst_eq_integral_factorized {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) :
    oneDimFracPowerConst s α =
      ∫ z in Set.Ioo (0 : ℝ) 1,
        ((z ^ (s - α) - 1) * (z ^ (s - 1) - z ^ α)) / (1 - z) ^ (1 + 2 * s) := by
  have hself := oneDimFracPowerConst_self hs₀ hs₁
  have hrep_α := oneDimFracPowerConst_eq_integral_Ioo_sub hs₀ hs₁ hα₀ hα₁
  have hrep_s : oneDimFracPowerConst s s =
      (∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s s z) - 1 / (2 * s) :=
    oneDimFracPowerConst_eq_integral_Ioo_sub hs₀ hs₁ hs₀ (by linarith)
  have h1 : 1 / (2 * s) = ∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s s z := by
    linarith [hself, hrep_s]
  rw [hrep_α]
  change (∫ z in Set.Ioo (0 : ℝ) 1, oneDimPowerKernel s α z) - 1 / (2 * s) = _
  rw [h1, ← integral_sub (integrableOn_oneDimPowerKernel hs₀ hs₁ hα₀ hα₁)
    (integrableOn_oneDimPowerKernel hs₀ hs₁ hs₀ (by linarith))]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hz ↦ oneDimPowerKernel_sub_self hz.1

private lemma integrableOn_factorized_kernel {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) :
    IntegrableOn
      (fun z : ℝ ↦ ((z ^ (s - α) - 1) * (z ^ (s - 1) - z ^ α)) / (1 - z) ^ (1 + 2 * s))
      (Set.Ioo (0 : ℝ) 1) volume :=
  ((integrableOn_oneDimPowerKernel hs₀ hs₁ hα₀ hα₁).sub
    (integrableOn_oneDimPowerKernel hs₀ hs₁ hs₀ (by linarith))).congr_fun
    (fun _ hz ↦ oneDimPowerKernel_sub_self hz.1) measurableSet_Ioo

/-- Strict positivity of `oneDimFracPowerConst s α` in the supercritical regime `α ∈ (s, 2s)`. -/
theorem oneDimFracPowerConst_pos {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hαs : s < α) (hα₁ : α < 2 * s) :
    0 < oneDimFracPowerConst s α := by
  have hα₀ : 0 < α := hs₀.trans hαs
  rw [oneDimFracPowerConst_eq_integral_factorized hs₀ hs₁ hα₀ hα₁]
  let F : ℝ → ℝ := fun z ↦ ((z ^ (s - α) - 1) * (z ^ (s - 1) - z ^ α)) / (1 - z) ^ (1 + 2 * s)
  have hpos : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < F z := fun z hz ↦
    div_pos (mul_pos (sub_pos.mpr (by
        simpa using Real.rpow_lt_rpow_of_exponent_gt hz.1 hz.2 (by linarith : s - α < 0)))
      (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hz.1 hz.2 (by linarith))))
      (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_factorized_kernel hs₀ hs₁ hα₀ hα₁)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using (hpos z hz).le
  · exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num)
      (measure_mono fun z hz ↦ ⟨(hpos z hz).ne', hz⟩)

/-- Strict negativity of `oneDimFracPowerConst s α` in the subcritical regime `α ∈ (0, s)`. -/
theorem oneDimFracPowerConst_neg {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hαs : α < s) :
    oneDimFracPowerConst s α < 0 := by
  have hα₁ : α < 2 * s := by linarith
  rw [oneDimFracPowerConst_eq_integral_factorized hs₀ hs₁ hα₀ hα₁, ← neg_pos, ← integral_neg]
  let F : ℝ → ℝ := fun z ↦
    -(((z ^ (s - α) - 1) * (z ^ (s - 1) - z ^ α)) / (1 - z) ^ (1 + 2 * s))
  have hpos : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < F z := fun z hz ↦ by
    rw [show F z = ((1 - z ^ (s - α)) * (z ^ (s - 1) - z ^ α)) / (1 - z) ^ (1 + 2 * s) by
      dsimp [F]; ring]
    exact div_pos (mul_pos (sub_pos.mpr (by
        simpa using Real.rpow_lt_rpow_of_exponent_gt hz.1 hz.2 (by linarith : (0 : ℝ) < s - α)))
      (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hz.1 hz.2 (by linarith))))
      (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_factorized_kernel hs₀ hs₁ hα₀ hα₁).neg).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz using (hpos z hz).le
  · exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num)
      (measure_mono fun z hz ↦ ⟨(hpos z hz).ne', hz⟩)

end SignTrichotomy

section ScaledRayIntegral

private lemma ray_posPart_rpow_second_diff_eq {s α t m r : ℝ}
    (ht : 0 < t) (hm : m ≠ 0) (hr : 0 < r) :
    ((max (t + r * m) 0) ^ α + (max (t - r * m) 0) ^ α - 2 * t ^ α) / r ^ (1 + 2 * s) =
      t ^ α * (|m| / t) ^ (1 + 2 * s) * oneDimFracPowerIntegrand s α ((|m| / t) * r) := by
  have heven : (max (t + r * m) 0) ^ α + (max (t - r * m) 0) ^ α =
      (max (t + r * |m|) 0) ^ α + (max (t - r * |m|) 0) ^ α := (le_or_gt 0 m).elim
    (fun h ↦ by rw [abs_of_nonneg h])
    (fun h ↦ by rw [abs_of_neg h, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg])
  let c : ℝ := |m| / t
  have hc : 0 < c := div_pos (abs_pos.mpr hm) ht
  have hrm : r * |m| = t * (c * r) := by dsimp [c]; field_simp [ht.ne']
  have h1 : max (t + r * |m|) 0 = t * (1 + c * r) := by
    rw [hrm, show t + t * (c * r) = t * (1 + c * r) by ring]
    exact max_eq_left (mul_nonneg ht.le (by nlinarith [mul_pos hc hr]))
  have h2 : max (t - r * |m|) 0 = t * max (1 - c * r) 0 := by
    rw [hrm, show t - t * (c * r) = t * (1 - c * r) by ring,
      mul_max_of_nonneg (1 - c * r) 0 ht.le, mul_zero]
  have hnum : (max (t + r * |m|) 0) ^ α + (max (t - r * |m|) 0) ^ α - 2 * t ^ α =
      t ^ α * ((1 + c * r) ^ α + (max (1 - c * r) 0) ^ α - 2) := by
    rw [h1, h2, Real.mul_rpow ht.le (by nlinarith [mul_pos hc hr]),
      Real.mul_rpow ht.le (le_max_right _ _)]; ring
  rw [heven, hnum, oneDimFracPowerIntegrand_def]
  change (t ^ α * ((1 + c * r) ^ α + (max (1 - c * r) 0) ^ α - 2)) / r ^ (1 + 2 * s) =
    t ^ α * c ^ (1 + 2 * s) * (((1 + c * r) ^ α + (max (1 - c * r) 0) ^ α - 2) /
      (c * r) ^ (1 + 2 * s))
  rw [Real.mul_rpow hc.le hr.le]
  field_simp [(Real.rpow_pos_of_pos hc _).ne', (Real.rpow_pos_of_pos hr _).ne']

/-- Integrability of the scaled one-dimensional ray second difference for any `t > 0` and
arbitrary slope `m : ℝ` (including `m = 0`). -/
theorem integrableOn_ray_posPart_rpow_second_diff {s α t m : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα₀ : 0 < α) (hα₁ : α < 2 * s) (ht : 0 < t) :
    IntegrableOn
      (fun r : ℝ ↦ ((max (t + r * m) 0) ^ α + (max (t - r * m) 0) ^ α - 2 * t ^ α) /
        r ^ (1 + 2 * s))
      (Set.Ioi 0) volume := by
  by_cases hm : m = 0
  · subst hm
    have hzero : (fun r : ℝ ↦ ((max (t + r * 0) 0) ^ α + (max (t - r * 0) 0) ^ α - 2 * t ^ α) /
        r ^ (1 + 2 * s)) = fun _ ↦ 0 := by
      ext r; rw [mul_zero, add_zero, sub_zero, max_eq_left ht.le,
        show t ^ α + t ^ α - 2 * t ^ α = 0 by ring, zero_div]
    rw [hzero]; exact integrableOn_zero
  · let c : ℝ := |m| / t
    have hc : 0 < c := div_pos (abs_pos.mpr hm) ht
    have hcomp : IntegrableOn (fun r : ℝ ↦ oneDimFracPowerIntegrand s α (c * r))
        (Set.Ioi 0) volume := by
      have himg : (fun r : ℝ ↦ c * r) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext u; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ mul_pos hc hr,
          fun hu ↦ ⟨c⁻¹ * u, mul_pos (inv_pos.mpr hc) hu, by field_simp [hc.ne']⟩⟩
      have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun x : ℝ ↦ c * x) c (Set.Ioi (0 : ℝ)) r := fun r _ ↦
        (hasDerivAt_id r |>.const_mul c |>.congr_deriv (mul_one c)).hasDerivWithinAt
      have h : IntegrableOn (fun x : ℝ ↦ |c| • oneDimFracPowerIntegrand s α (c * x))
          (Set.Ioi 0) volume :=
        (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
          (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) (oneDimFracPowerIntegrand s α)).mp
          (by rw [himg]; exact integrableOn_oneDimFracPowerIntegrand hs₀ hs₁ hα₀ hα₁)
      have h' : IntegrableOn (fun x : ℝ ↦ c⁻¹ * (|c| • oneDimFracPowerIntegrand s α (c * x)))
          (Set.Ioi 0) volume := h.const_mul c⁻¹
      exact h'.congr_fun
        (fun r _ ↦ by simp only [smul_eq_mul, abs_of_pos hc, inv_mul_cancel_left₀ hc.ne'])
        measurableSet_Ioi
    have hmul : IntegrableOn
        (fun r : ℝ ↦ t ^ α * c ^ (1 + 2 * s) * oneDimFracPowerIntegrand s α (c * r))
        (Set.Ioi 0) volume := hcomp.const_mul (t ^ α * c ^ (1 + 2 * s))
    exact hmul.congr_fun
      (fun _ hr ↦ (ray_posPart_rpow_second_diff_eq ht hm hr).symm) measurableSet_Ioi

/-- Exact scaling formula for the one-dimensional ray second-difference integral:
for `0 < s < 1`, `0 < α < 2s`, `t > 0`, and any `m : ℝ` (including `m = 0`), the integral of
`((max (t + r * m) 0) ^ α + (max (t - r * m) 0) ^ α - 2 * t ^ α) / r ^ (1 + 2 * s)` over
`Set.Ioi 0` equals `|m| ^ (2 * s) * t ^ (α - 2 * s) * oneDimFracPowerConst s α`. -/
theorem integral_ray_posPart_rpow_second_diff {s α t m : ℝ}
    (hs₀ : 0 < s) (_hs₁ : s < 1) (_hα₀ : 0 < α) (_hα₁ : α < 2 * s) (ht : 0 < t) :
    ∫ r in Set.Ioi (0 : ℝ),
      ((max (t + r * m) 0) ^ α + (max (t - r * m) 0) ^ α - 2 * t ^ α) / r ^ (1 + 2 * s) =
      |m| ^ (2 * s) * t ^ (α - 2 * s) * oneDimFracPowerConst s α := by
  by_cases hm : m = 0
  · subst hm
    have hzero : (fun r : ℝ ↦ ((max (t + r * 0) 0) ^ α + (max (t - r * 0) 0) ^ α - 2 * t ^ α) /
        r ^ (1 + 2 * s)) = fun _ ↦ 0 := by
      ext r; rw [mul_zero, add_zero, sub_zero, max_eq_left ht.le,
        show t ^ α + t ^ α - 2 * t ^ α = 0 by ring, zero_div]
    rw [hzero, integral_zero, abs_zero, Real.zero_rpow (by linarith), zero_mul, zero_mul]
  · let c : ℝ := |m| / t
    have hc : 0 < c := div_pos (abs_pos.mpr hm) ht
    have hcongr : ∫ r in Set.Ioi (0 : ℝ),
        ((max (t + r * m) 0) ^ α + (max (t - r * m) 0) ^ α - 2 * t ^ α) / r ^ (1 + 2 * s) =
        ∫ r in Set.Ioi (0 : ℝ),
          t ^ α * c ^ (1 + 2 * s) * oneDimFracPowerIntegrand s α (c * r) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hr ↦ ray_posPart_rpow_second_diff_eq ht hm hr
    rw [hcongr, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (oneDimFracPowerIntegrand s α) 0 hc, mul_zero,
      smul_eq_mul, ← oneDimFracPowerConst_def]
    have hc1 : c ^ (1 + 2 * s) * c⁻¹ = c ^ (2 * s) := by
      rw [Real.rpow_add hc, Real.rpow_one]; field_simp [hc.ne']
    have hpow : t ^ α * c ^ (1 + 2 * s) * c⁻¹ = |m| ^ (2 * s) * t ^ (α - 2 * s) := by
      calc t ^ α * c ^ (1 + 2 * s) * c⁻¹ = t ^ α * (c ^ (1 + 2 * s) * c⁻¹) := by ring
        _ = t ^ α * c ^ (2 * s) := by rw [hc1]
        _ = t ^ α * (|m| ^ (2 * s) / t ^ (2 * s)) := by rw [Real.div_rpow (abs_nonneg m) ht.le]
        _ = |m| ^ (2 * s) * (t ^ α / t ^ (2 * s)) := by ring
        _ = |m| ^ (2 * s) * t ^ (α - 2 * s) := by rw [← Real.rpow_sub ht]
    rw [← mul_assoc, hpow]

end ScaledRayIntegral

section ConcreteWitnesses

/-- Concrete vanishing witness at `s = α = 1 / 2`. -/
theorem oneDimFracPowerConst_half_half : oneDimFracPowerConst (1 / 2) (1 / 2) = 0 :=
  oneDimFracPowerConst_self (by norm_num) (by norm_num)

/-- Concrete positive witness at `s = 1 / 2`, `α = 3 / 4`. -/
theorem oneDimFracPowerConst_half_three_quarters_pos :
    0 < oneDimFracPowerConst (1 / 2) (3 / 4) :=
  oneDimFracPowerConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete negative witness at `s = 1 / 2`, `α = 1 / 4`. -/
theorem oneDimFracPowerConst_half_quarter_neg :
    oneDimFracPowerConst (1 / 2) (1 / 4) < 0 :=
  oneDimFracPowerConst_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ConcreteWitnesses

end PaperLib.ConicalNonlocal

end
