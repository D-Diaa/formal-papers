module

public import PaperLib.Analysis.NonlinearParabolicRegularity.MonotoneEvolution.Dissipation
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Stability, Universal Smoothing, and Finite-Time Extinction for Monotone Evolutions

For a real Banach space `V`, a real inner product space `H`, and `ι : V →L[ℝ] H`, this module
proves two-solution stability, uniqueness, contractivity, initial-data-independent universal
smoothing (`2 < p`), and finite-time extinction (`0 < p < 2`) for nonlinear Gelfand-triple
evolutions `u' t + A t (u t) = f t`.

## Main declarations

* `PDE.norm_sq_sub_add_mul_integral_le_of_isStronglyMonotoneOn`,
  `PDE.eqOn_of_isStronglyMonotoneOn`, `PDE.ae_eq_of_isStronglyMonotoneOn`,
  `PDE.norm_sub_le_exp_mul_of_isShiftedMonotoneOn`,
  `PDE.antitoneOn_norm_sub_of_isShiftedMonotoneOn_zero`.
* `PDE.norm_le_rpow_mul_sub_of_isPivotPCoerciveOn`,
  `PDE.norm_le_rpow_add_mul_sub_of_isPivotPCoerciveOn`,
  `PDE.norm_le_max_rpow_of_isPivotPCoerciveOn`,
  `PDE.eq_zero_of_add_div_le_of_isPivotPCoerciveOn`.
-/

public section

noncomputable section

namespace PDE

open Filter MeasureTheory Set TauCeti TauCeti.PDE

/-! ### Two-solution stability and contractivity on Gelfand triples -/

section Stability

private theorem hasWeakLineDerivOn_sub_gelfandDual {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {a b : ℝ}
    {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → StrongDual ℝ V}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((u₁ - u₂) t))) (u₁' - u₂') 1 := by
  have heq : (fun t ↦ ι.gelfandDual (ι ((u₁ - u₂) t))) =
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) - fun t ↦ ι.gelfandDual (ι (u₂ t)) := by
    ext1 t; simp only [Pi.sub_apply, map_sub]
  exact heq ▸ h₁.sub h₂

private theorem sub_deriv_apply_eq_neg_of_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : ℝ → V → StrongDual ℝ V} {u₁ u₂ : ℝ → V} {u₁' u₂' f₁ f₂ : ℝ → StrongDual ℝ V} {r : ℝ}
    (e₁ : u₁' r + A r (u₁ r) = f₁ r) (e₂ : u₂' r + A r (u₂ r) = f₂ r) (ef : f₁ r = f₂ r) :
    (u₁' - u₂') r ((u₁ - u₂) r) = -(A r (u₁ r) - A r (u₂ r)) (u₁ r - u₂ r) := by
  have hdiff : (u₁' - u₂') r = -(A r (u₁ r) - A r (u₂ r)) := by
    simp only [Pi.sub_apply]
    have hsum : (u₁' r + A r (u₁ r)) - (u₂' r + A r (u₂ r)) = 0 := by rw [e₁, e₂, ef, sub_self]
    calc u₁' r - u₂' r
        = ((u₁' r + A r (u₁ r)) - (u₂' r + A r (u₂ r))) - (A r (u₁ r) - A r (u₂ r)) := by abel
      _ = -(A r (u₁ r) - A r (u₂ r)) := by rw [hsum, zero_sub]
  rw [hdiff]; exact neg_apply (A r (u₁ r) - A r (u₂ r)) (u₁ r - u₂ r)

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
  {A : ℝ → V → StrongDual ℝ V} {a b μ ω : ℝ} {u₁ u₂ : ℝ → V}
  {u₁' u₂' f₁ f₂ : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}

private theorem norm_sq_add_mul_integral_le_of_ae_balance {z : ℝ → V}
    {z' g : ℝ → StrongDual ℝ V} {q : ℝ → H}
    (hz : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (z t))) z' 1)
    (hzL : MemLp z 2 (volume.restrict (Ioo a b))) (hz'L : MemLp z' 2 (volume.restrict (Ioo a b)))
    (hgL : MemLp g 2 (volume.restrict (Ioo a b))) (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hq : ContinuousOn q (Icc a b)) (hqae : (fun t ↦ ι (z t)) =ᵐ[volume.restrict (Ioo a b)] q)
    (hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * z' r (z r) ≤ μ⁻¹ * ‖g r‖ ^ 2 - μ * ‖z r‖ ^ 2 + 2 * ω * ‖q r‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖q t‖ ^ 2 + μ * ∫ s in a..t, ‖z s‖ ^ 2 ≤
      Real.exp (2 * ω * (t - a)) * (‖q a‖ ^ 2 + μ⁻¹ * ∫ s in a..t, ‖g s‖ ^ 2) := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  have hp : IntegrableOn (fun r ↦ 2 * z' r (z r)) (Ioo a b) :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hz'L hzL)).const_mul 2
  have hz2 : IntegrableOn (fun r ↦ ‖z r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hzL.aestronglyMeasurable).1 hzL
  have hg2 : IntegrableOn (fun r ↦ ‖g r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hgL.aestronglyMeasurable).1 hgL
  have hq2_cont : ContinuousOn (fun r ↦ ‖q r‖ ^ 2) (Icc a b) := hq.norm.pow 2
  have hq2 : IntegrableOn (fun r ↦ ‖q r‖ ^ 2) (Ioo a b) :=
    hq2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set Φ : ℝ → ℝ := fun s ↦ ‖q s‖ ^ 2 + μ * ∫ r in a..s, ‖z r‖ ^ 2 with hΦ_def
  have hΦ_cont : ContinuousOn Φ (Icc a b) := hq2_cont.add <|
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hz2 ha).const_smul
      μ
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hbound : ∀ s ∈ Icc a t,
      Φ s ≤ (‖q a‖ ^ 2 + μ⁻¹ * ∫ r in a..t, ‖g r‖ ^ 2) + 2 * ω * ∫ r in a..s, Φ r := by
    intro s hs
    have hsb : s ∈ Icc a b := htb hs
    have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hsb.2
    have hqs := hq2.intervalIntegrable_of_mem_Icc ha hsb
    have hgs := hg2.intervalIntegrable_of_mem_Icc ha hsb
    have hzs := hz2.intervalIntegrable_of_mem_Icc ha hsb
    have hid : ‖q s‖ ^ 2 - ‖q a‖ ^ 2 = ∫ r in a..s, 2 * z' r (z r) := by
      rw [hz.norm_sq_sub_norm_sq_eq_of_gelfandDual hzL hz'L hq hqae ha hsb,
        intervalIntegral.integral_const_mul]
    have hint : ∫ r in a..s, 2 * z' r (z r) ≤
        μ⁻¹ * (∫ r in a..s, ‖g r‖ ^ 2) - μ * (∫ r in a..s, ‖z r‖ ^ 2) +
          2 * ω * ∫ r in a..s, ‖q r‖ ^ 2 := by
      have h1 : ∫ r in a..s, 2 * z' r (z r) ≤
          ∫ r in a..s, (μ⁻¹ * ‖g r‖ ^ 2 - μ * ‖z r‖ ^ 2 + 2 * ω * ‖q r‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_ae_restrict (hp.mono_set hsub)
          (IntegrableOn.mono_set (((hg2.const_mul μ⁻¹).sub (hz2.const_mul μ)).add
            (hq2.const_mul (2 * ω))) hsub)
          (ae_restrict_of_ae_restrict_of_subset hsub hpt)
      refine h1.trans_eq ?_
      rw [intervalIntegral.integral_add ((hgs.const_mul μ⁻¹).sub (hzs.const_mul μ))
        (hqs.const_mul (2 * ω)), intervalIntegral.integral_sub (hgs.const_mul μ⁻¹)
        (hzs.const_mul μ)]
      simp only [intervalIntegral.integral_const_mul]
    have hg_mono : ∫ r in a..s, ‖g r‖ ^ 2 ≤ ∫ r in a..t, ‖g r‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ by positivity) (hg2.intervalIntegrable_of_mem_Icc ha ht)
    have hΦ_mono : ∫ r in a..s, ‖q r‖ ^ 2 ≤ ∫ r in a..s, Φ r :=
      intervalIntegral.integral_mono_on hs.1 hqs
        (ContinuousOn.intervalIntegrable_of_Icc hs.1 (hΦ_cont.mono (Icc_subset_Icc_right hsb.2)))
        fun r hr ↦ le_add_of_nonneg_right <| mul_nonneg hμ.le <|
          intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ by positivity
    have hΦs : Φ s = ‖q s‖ ^ 2 + μ * ∫ r in a..s, ‖z r‖ ^ 2 := rfl
    rw [hΦs]
    nlinarith [mul_le_mul_of_nonneg_left hg_mono (inv_nonneg.2 hμ.le),
      mul_le_mul_of_nonneg_left hΦ_mono (by positivity : 0 ≤ 2 * ω)]
  simpa only [hΦ_def, mul_comm (Real.exp _)] using
    TauCeti.le_mul_exp_of_le_add_mul_integral (hΦ_cont.mono htb) (by positivity) hbound t
      (right_mem_Icc.2 ht.1)

/-- **Strongly monotone dual-forcing parabolic stability.** For weak solutions `u₁, u₂` on `(a, b)`
with continuous pivot representatives `w₁, w₂` on `[a, b]` and strongly monotone `A` (`0 < μ`,
`0 ≤ ω`), `‖w₁ t - w₂ t‖ ^ 2 + μ * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 ≤
Real.exp (2 * ω * (t - a)) * (‖w₁ a - w₂ a‖ ^ 2 + μ⁻¹ * ∫ s in a..t, ‖f₁ s - f₂ s‖ ^ 2)`. -/
theorem norm_sq_sub_add_mul_integral_le_of_isStronglyMonotoneOn
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a b))) (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo a b)))
    (hω : 0 ≤ ω) (hA : IsStronglyMonotoneOn ι (Ioo a b) A μ ω)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 + μ * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 ≤
      Real.exp (2 * ω * (t - a)) *
        (‖w₁ a - w₂ a‖ ^ 2 + μ⁻¹ * ∫ s in a..t, ‖f₁ s - f₂ s‖ ^ 2) := by
  have hμ : 0 < μ := hA.pos
  have hqae : (fun r ↦ ι ((u₁ - u₂) r)) =ᵐ[volume.restrict (Ioo a b)] w₁ - w₂ := by
    filter_upwards [hae₁, hae₂] with r e₁ e₂; simp only [Pi.sub_apply, map_sub, e₁, e₂]
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * (u₁' - u₂') r ((u₁ - u₂) r) ≤
        μ⁻¹ * ‖(f₁ - f₂) r‖ ^ 2 - μ * ‖(u₁ - u₂) r‖ ^ 2 + 2 * ω * ‖(w₁ - w₂) r‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, heq₁, heq₂, hqae] with r hr e₁ e₂ eq_q
    simp only [Pi.sub_apply] at eq_q ⊢
    have hdiff : u₁' r - u₂' r = (f₁ r - f₂ r) - (A r (u₁ r) - A r (u₂ r)) := by
      rw [← e₁, ← e₂]; abel
    have hval : (u₁' r - u₂' r) (u₁ r - u₂ r) =
        (f₁ r - f₂ r) (u₁ r - u₂ r) - (A r (u₁ r) - A r (u₂ r)) (u₁ r - u₂ r) := by
      rw [hdiff]; exact sub_apply (f₁ r - f₂ r) (A r (u₁ r) - A r (u₂ r)) (u₁ r - u₂ r)
    have hgx : (f₁ r - f₂ r) (u₁ r - u₂ r) ≤ ‖f₁ r - f₂ r‖ * ‖u₁ r - u₂ r‖ :=
      (le_abs_self _).trans <| by
        simpa only [Real.norm_eq_abs] using (f₁ r - f₂ r).le_opNorm (u₁ r - u₂ r)
    have hyoung : 0 ≤ μ⁻¹ * (‖f₁ r - f₂ r‖ - μ * ‖u₁ r - u₂ r‖) ^ 2 := by positivity
    rw [← eq_q, hval]
    nlinarith [hA.le_sub_apply hr (u₁ r) (u₂ r), hgx, hyoung, inv_mul_cancel₀ hμ.ne']
  simpa only [Pi.sub_apply] using norm_sq_add_mul_integral_le_of_ae_balance
    (hasWeakLineDerivOn_sub_gelfandDual h₁ h₂) (hu₁.sub hu₂) (hu₁'.sub hu₂') (hf₁.sub hf₂)
    hμ hω (hw₁.sub hw₂) hqae hpt ht

private theorem norm_sq_sub_add_mul_integral_nonpos_of_isStronglyMonotoneOn
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hA : IsStronglyMonotoneOn ι (Ioo a b) A μ ω)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hf : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 + μ * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 ≤ 0 := by
  have hA' : IsStronglyMonotoneOn ι (Ioo a b) A μ (max ω 0) := hA.mono_shift (le_max_left ω 0)
  have hqae : (fun r ↦ ι ((u₁ - u₂) r)) =ᵐ[volume.restrict (Ioo a b)] w₁ - w₂ := by
    filter_upwards [hae₁, hae₂] with r e₁ e₂; simp only [Pi.sub_apply, map_sub, e₁, e₂]
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * (u₁' - u₂') r ((u₁ - u₂) r) ≤
        μ⁻¹ * ‖(0 : ℝ → StrongDual ℝ V) r‖ ^ 2 - μ * ‖(u₁ - u₂) r‖ ^ 2 +
          2 * max ω 0 * ‖(w₁ - w₂) r‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, heq₁, heq₂, hf, hqae]
      with r hr e₁ e₂ ef eq_q
    have hval := sub_deriv_apply_eq_neg_of_eq e₁ e₂ ef
    simp only [Pi.sub_apply, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_sub] at eq_q hval ⊢
    rw [← eq_q, hval]
    linarith [hA'.le_sub_apply hr (u₁ r) (u₂ r), mul_nonneg hA.pos.le (sq_nonneg ‖u₁ r - u₂ r‖)]
  have hmain := norm_sq_add_mul_integral_le_of_ae_balance (hasWeakLineDerivOn_sub_gelfandDual h₁ h₂)
    (hu₁.sub hu₂) (hu₁'.sub hu₂') (MemLp.zero (ε := StrongDual ℝ V)) hA.pos (le_max_right ω 0)
    (hw₁.sub hw₂) hqae hpt ht
  simp only [Pi.sub_apply, Pi.zero_apply, h₀, sub_self, norm_zero] at hmain
  simpa using hmain

/-- **Uniqueness of continuous pivot representatives for strongly monotone parabolic equations.**
If `A` is strongly monotone on `(a, b)` (`0 < μ`, arbitrary `ω : ℝ`), `f₁ =ᵐ f₂` on `(a, b)`, and
`w₁ a = w₂ a`, then `EqOn w₁ w₂ (Icc a b)`. -/
theorem eqOn_of_isStronglyMonotoneOn
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hA : IsStronglyMonotoneOn ι (Ioo a b) A μ ω)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hf : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) := fun t ht ↦ by
  have hle := norm_sq_sub_add_mul_integral_nonpos_of_isStronglyMonotoneOn h₁ h₂ hu₁ hu₁' hu₂ hu₂'
    hA heq₁ heq₂ hf hw₁ hae₁ hw₂ hae₂ h₀ ht
  have hint : 0 ≤ μ * ∫ s in a..t, ‖u₁ s - u₂ s‖ ^ 2 :=
    mul_nonneg hA.pos.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
  have hsq : ‖w₁ t - w₂ t‖ ^ 2 = 0 := le_antisymm (by linarith) (by positivity)
  simpa [sub_eq_zero] using hsq

/-- **Almost-everywhere uniqueness in `V` for strongly monotone parabolic equations.** Under the
hypotheses of `eqOn_of_isStronglyMonotoneOn`, `u₁ =ᵐ u₂` on `(a, b)` without assuming injectivity
of `ι`. -/
theorem ae_eq_of_isStronglyMonotoneOn
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hA : IsStronglyMonotoneOn ι (Ioo a b) A μ ω)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hf : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  rcases lt_or_ge b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba.le, EventuallyEq]
  have hle := norm_sq_sub_add_mul_integral_nonpos_of_isStronglyMonotoneOn h₁ h₂ hu₁ hu₁' hu₂ hu₂'
    hA heq₁ heq₂ hf hw₁ hae₁ hw₂ hae₂ h₀ (right_mem_Icc.2 hab)
  have hint : IntegrableOn (fun s ↦ ‖u₁ s - u₂ s‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm (hu₁.sub hu₂).aestronglyMeasurable).1 (hu₁.sub hu₂)
  have hμ : 0 < μ := hA.pos
  have hzero : ∫ s in Ioo a b, ‖u₁ s - u₂ s‖ ^ 2 = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    have hnn : 0 ≤ ∫ s in a..b, ‖u₁ s - u₂ s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
    nlinarith [sq_nonneg ‖w₁ b - w₂ b‖]
  filter_upwards [(setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ by positivity) hint).1 hzero] with s hs
  simpa [sub_eq_zero] using hs

/-- **Shifted-monotone and pivot-coercive contraction in `H`.** If `f₁ =ᵐ f₂` on `(a, b)` and `A`
is shifted monotone on `(a, b)` with arbitrary shift `ω : ℝ` (including `ω < 0`), then
`‖w₁ t - w₂ t‖ ≤ Real.exp (ω * (t - a)) * ‖w₁ a - w₂ a‖` for all `t ∈ [a, b]`. -/
theorem norm_sub_le_exp_mul_of_isShiftedMonotoneOn
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hA : IsShiftedMonotoneOn ι (Ioo a b) A ω)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hf : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ≤ Real.exp (ω * (t - a)) * ‖w₁ a - w₂ a‖ := by
  have hz := hasWeakLineDerivOn_sub_gelfandDual h₁ h₂
  have hzL : MemLp (u₁ - u₂) 2 (volume.restrict (Ioo a b)) := hu₁.sub hu₂
  have hz'L : MemLp (u₁' - u₂') 2 (volume.restrict (Ioo a b)) := hu₁'.sub hu₂'
  have hq : ContinuousOn (w₁ - w₂) (Icc a b) := hw₁.sub hw₂
  have hqae : (fun r ↦ ι ((u₁ - u₂) r)) =ᵐ[volume.restrict (Ioo a b)] w₁ - w₂ := by
    filter_upwards [hae₁, hae₂] with r e₁ e₂; simp only [Pi.sub_apply, map_sub, e₁, e₂]
  have hp : IntegrableOn (fun r ↦ 2 * (u₁' - u₂') r ((u₁ - u₂) r)) (Ioo a b) :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hz'L hzL)).const_mul 2
  have hq2_cont : ContinuousOn (fun r ↦ ‖(w₁ - w₂) r‖ ^ 2) (Icc a b) := hq.norm.pow 2
  have hq2 : IntegrableOn (fun r ↦ ‖(w₁ - w₂) r‖ ^ 2) (Ioo a b) :=
    hq2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * (u₁' - u₂') r ((u₁ - u₂) r) ≤ 2 * ω * ‖(w₁ - w₂) r‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, heq₁, heq₂, hf, hqae]
      with r hr e₁ e₂ ef eq_q
    have hval := sub_deriv_apply_eq_neg_of_eq e₁ e₂ ef
    have hq_eq : ‖ι (u₁ r - u₂ r)‖ ^ 2 = ‖(w₁ - w₂) r‖ ^ 2 :=
      congrArg (fun x : H ↦ ‖x‖ ^ 2) eq_q
    rw [hval, ← hq_eq]
    linarith [hA.le_sub_apply hr (u₁ r) (u₂ r)]
  have hdiss : ∀ ⦃s₁ s₂⦄, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ →
      ‖(w₁ - w₂) s₂‖ ^ 2 - ‖(w₁ - w₂) s₁‖ ^ 2 ≤ -(-2 * ω) * ∫ r in s₁..s₂, ‖(w₁ - w₂) r‖ ^ 2 := by
    intro s₁ s₂ hs₁ hs₂ hs₁₂
    have hsub : Ioo s₁ s₂ ⊆ Ioo a b := Ioo_subset_Ioo hs₁.1 hs₂.2
    have h1 : ‖(w₁ - w₂) s₂‖ ^ 2 - ‖(w₁ - w₂) s₁‖ ^ 2 =
        ∫ r in s₁..s₂, 2 * (u₁' - u₂') r ((u₁ - u₂) r) := by
      rw [hz.norm_sq_sub_norm_sq_eq_of_gelfandDual hzL hz'L hq hqae hs₁ hs₂,
        intervalIntegral.integral_const_mul]
    have h2 : -(-2 * ω) * ∫ r in s₁..s₂, ‖(w₁ - w₂) r‖ ^ 2 =
        ∫ r in s₁..s₂, 2 * ω * ‖(w₁ - w₂) r‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; ring_nf
    rw [h1, h2, intervalIntegral.integral_of_le hs₁₂, intervalIntegral.integral_of_le hs₁₂,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_ae_restrict (hp.mono_set hsub)
      (IntegrableOn.mono_set (hq2.const_mul (2 * ω)) hsub)
      (ae_restrict_of_ae_restrict_of_subset hsub hpt)
  have hsq := le_mul_exp_neg_of_sub_le_neg_mul_integral hq2_cont hdiss ht
  have hsq' : ‖(w₁ - w₂) t‖ ^ 2 ≤ (Real.exp (ω * (t - a)) * ‖(w₁ - w₂) a‖) ^ 2 := by
    refine hsq.trans_eq ?_; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hnn : 0 ≤ Real.exp (ω * (t - a)) * ‖(w₁ - w₂) a‖ := by positivity
  have hle : ‖(w₁ - w₂) t‖ ≤ Real.exp (ω * (t - a)) * ‖(w₁ - w₂) a‖ := by
    nlinarith [norm_nonneg ((w₁ - w₂) t), hnn, hsq']
  simpa only [Pi.sub_apply] using hle

/-- **Monotone (`ω = 0`) nonexpansive semigroup property in `H`.** When `A` is monotone
(`IsShiftedMonotoneOn ι (Ioo a b) A 0`) and `f₁ =ᵐ f₂` on `(a, b)`, `t ↦ ‖w₁ t - w₂ t‖` is
nonincreasing on `[a, b]`. -/
theorem antitoneOn_norm_sub_of_isShiftedMonotoneOn_zero
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo a b)))
    (hA : IsShiftedMonotoneOn ι (Ioo a b) A 0)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₁' t + A t (u₁ t) = f₁ t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), u₂' t + A t (u₂ t) = f₂ t)
    (hf : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂) :
    AntitoneOn (fun t ↦ ‖w₁ t - w₂ t‖) (Icc a b) := fun s hs t ht hst ↦ by
  have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1
  have hμ_sub := Measure.restrict_mono hsub (le_rfl : (volume : Measure ℝ) ≤ volume)
  have hle := norm_sub_le_exp_mul_of_isShiftedMonotoneOn
    (h₁.mono (Ω' := ⟨Ioo s b, isOpen_Ioo⟩) hsub)
    (h₂.mono (Ω' := ⟨Ioo s b, isOpen_Ioo⟩) hsub)
    (hu₁.mono_measure hμ_sub) (hu₁'.mono_measure hμ_sub)
    (hu₂.mono_measure hμ_sub) (hu₂'.mono_measure hμ_sub) (hA.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub heq₁)
    (ae_restrict_of_ae_restrict_of_subset hsub heq₂)
    (ae_restrict_of_ae_restrict_of_subset hsub hf)
    (hw₁.mono (Icc_subset_Icc_left hs.1)) (ae_restrict_of_ae_restrict_of_subset hsub hae₁)
    (hw₂.mono (Icc_subset_Icc_left hs.1)) (ae_restrict_of_ae_restrict_of_subset hsub hae₂)
    ⟨hst, ht.2⟩
  simpa using hle

end Stability

/-! ### Universal smoothing (`2 < p`) and finite-time extinction (`p < 2`) -/

section NonlinearCoerciveDecay

private theorem le_rpow_half_of_sq_le_rpow {x y r q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hle : x ^ 2 ≤ y ^ r) (hrq : r * (1 / 2) = q) :
    x ≤ y ^ q := by
  have hhalf := Real.rpow_le_rpow (sq_nonneg x) hle (by positivity : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num
  rw [hlhs, ← Real.rpow_mul hy, hrq] at hhalf
  exact hhalf

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
  {A : ℝ → V → StrongDual ℝ V} {a b p c₀ : ℝ} {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
  {w : ℝ → H}

private theorem norm_sq_sub_le_neg_two_mul_integral_rpow
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hA : IsPivotPCoerciveOn ι (Ioo a b) A p c₀)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = 0)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 ≤ -(2 * c₀) * ∫ r in s..t, (‖w r‖ ^ 2) ^ (p / 2) := by
  have hp_pos : 0 < p := hA.exponent_pos
  have hp_int : IntegrableOn (fun r ↦ 2 * u' r (u r)) (Ioo a b) :=
    (memLp_one_iff_integrable.1
      ((ContinuousLinearMap.id ℝ (StrongDual ℝ V)).memLp_of_bilin 1 hu' hu)).const_mul 2
  have hw_rpow_cont : ContinuousOn (fun r ↦ (‖w r‖ ^ 2) ^ (p / 2)) (Icc a b) :=
    (hw.norm.pow 2).rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hw_rpow_int : IntegrableOn (fun r ↦ -(2 * c₀) * (‖w r‖ ^ 2) ^ (p / 2)) (Ioo a b) :=
    (hw_rpow_cont.const_mul (-(2 * c₀))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * u' r (u r) ≤ -(2 * c₀) * (‖w r‖ ^ 2) ^ (p / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, heq, hae] with r hr e_r eq_w
    have hu'_eq : u' r (u r) = -A r (u r) (u r) := by
      have h0 : (u' r + A r (u r)) (u r) = 0 := by rw [e_r]; rfl
      rw [add_apply] at h0; linarith
    have hcoer : c₀ * ‖w r‖ ^ p ≤ A r (u r) (u r) := by
      simpa only [eq_w] using hA.le_apply hr (u r)
    have hrpow_sq : (‖w r‖ ^ 2) ^ (p / 2) = ‖w r‖ ^ p := by
      rw [← Real.rpow_natCast ‖w r‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hrpow_sq]; linarith [hu'_eq, hcoer]
  have hsub : Ioo s t ⊆ Ioo a b := Ioo_subset_Ioo hs.1 ht.2
  rw [h.norm_sq_sub_norm_sq_eq_of_gelfandDual hu hu' hw hae hs ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_ae_restrict (hp_int.mono_set hsub) (hw_rpow_int.mono_set hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub hpt)

/-- **Universal initial-data-independent smoothing in slow diffusion (`2 < p`).** For homogeneous
evolutions `u' t + A t (u t) = 0` a.e. on `(a, b)` with `A` pivot `p`-coercive (`2 < p`, `0 < c₀`),
every `t ∈ (a, b]` satisfies `‖w t‖ ≤ ((p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2))`. -/
theorem norm_le_rpow_mul_sub_of_isPivotPCoerciveOn
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hp : 2 < p) (hA : IsPivotPCoerciveOn ι (Ioo a b) A p c₀)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = 0)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Ioc a b) :
    ‖w t‖ ≤ ((p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2)) := by
  have hc₀ : 0 < c₀ := hA.const_pos
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  have hE_le := le_rpow_mul_sub_of_sub_le_neg_mul_integral_rpow (E := fun r ↦ ‖w r‖ ^ 2)
    (by positivity : 0 < 2 * c₀) (by linarith : 1 < p / 2) (hw.norm.pow 2)
    (fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ norm_sq_sub_le_neg_two_mul_integral_rpow h hu hu' hA heq hw hae
      hs₁ hs₂ hs₁₂) ht
  have hbase_eq : (p / 2 - 1) * (2 * c₀) * (t - a) = (p - 2) * c₀ * (t - a) := by ring
  rw [hbase_eq] at hE_le
  refine le_rpow_half_of_sq_le_rpow (norm_nonneg _)
    (mul_pos (mul_pos hp2 hc₀) (sub_pos.2 ht.1)).le hE_le ?_
  have := hp2.ne'; have : p / 2 - 1 ≠ 0 := by linarith
  field_simp

/-- **Sharp initial-data-dependent slow-diffusion bound (`2 < p`, `w a ≠ 0`).** Under the
hypotheses of `norm_le_rpow_mul_sub_of_isPivotPCoerciveOn`, whenever `w a ≠ 0`, every `t ∈ [a, b]`
satisfies `‖w t‖ ≤ (‖w a‖ ^ (2 - p) + (p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2))`. -/
theorem norm_le_rpow_add_mul_sub_of_isPivotPCoerciveOn
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hp : 2 < p) (hA : IsPivotPCoerciveOn ι (Ioo a b) A p c₀)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = 0)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (hwa : w a ≠ 0) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ (‖w a‖ ^ (2 - p) + (p - 2) * c₀ * (t - a)) ^ (-1 / (p - 2)) := by
  have hc₀ : 0 < c₀ := hA.const_pos
  have hp2 : 0 < p - 2 := sub_pos.2 hp
  have hwa_pos : 0 < ‖w a‖ := norm_pos_iff.2 hwa
  have hE_le := le_rpow_add_mul_sub_of_sub_le_neg_mul_integral_rpow (E := fun r ↦ ‖w r‖ ^ 2)
    (by positivity : 0 < 2 * c₀) (by linarith : 1 < p / 2) (hw.norm.pow 2) (sq_pos_of_pos hwa_pos)
    (fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ norm_sq_sub_le_neg_two_mul_integral_rpow h hu hu' hA heq hw hae
      hs₁ hs₂ hs₁₂) ht
  have hwa_pow : (‖w a‖ ^ 2) ^ (1 - p / 2) = ‖w a‖ ^ (2 - p) := by
    rw [← Real.rpow_natCast ‖w a‖ 2, ← Real.rpow_mul hwa_pos.le]; congr 1; ring
  have hbase_eq : (p / 2 - 1) * (2 * c₀) * (t - a) = (p - 2) * c₀ * (t - a) := by ring
  rw [hwa_pow, hbase_eq] at hE_le
  refine le_rpow_half_of_sq_le_rpow (norm_nonneg _)
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hwa_pos _)
      (mul_nonneg (mul_nonneg hp2.le hc₀.le) (sub_nonneg.2 ht.1))).le hE_le ?_
  have := hp2.ne'; have : p / 2 - 1 ≠ 0 := by linarith
  field_simp

/-- **Sublinear decay bound in fast diffusion (`0 < p < 2`).** For homogeneous evolutions
`u' t + A t (u t) = 0` a.e. on `(a, b)` with `A` pivot `p`-coercive (`p < 2`, `0 < c₀`), every
`t ∈ [a, b]` satisfies
`‖w t‖ ≤ max (‖w a‖ ^ (2 - p) - (2 - p) * c₀ * (t - a)) 0 ^ (1 / (2 - p))`. -/
theorem norm_le_max_rpow_of_isPivotPCoerciveOn
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hp : p < 2) (hA : IsPivotPCoerciveOn ι (Ioo a b) A p c₀)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = 0)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ max (‖w a‖ ^ (2 - p) - (2 - p) * c₀ * (t - a)) 0 ^ (1 / (2 - p)) := by
  have hp_pos : 0 < p := hA.exponent_pos
  have hc₀ : 0 < c₀ := hA.const_pos
  have h2p : 0 < 2 - p := sub_pos.2 hp
  have hE_le := le_max_rpow_of_sub_le_neg_mul_integral_rpow (E := fun r ↦ ‖w r‖ ^ 2)
    (by positivity : 0 < 2 * c₀) (by positivity : 0 < p / 2) (by linarith : p / 2 < 1)
    (hw.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
    (fun s₁ s₂ hs₁ hs₂ hs₁₂ ↦ norm_sq_sub_le_neg_two_mul_integral_rpow h hu hu' hA heq hw hae
      hs₁ hs₂ hs₁₂) ht
  have hwa_pow : (‖w a‖ ^ 2) ^ (1 - p / 2) = ‖w a‖ ^ (2 - p) := by
    rw [← Real.rpow_natCast ‖w a‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  have hbase_eq : (1 - p / 2) * (2 * c₀) * (t - a) = (2 - p) * c₀ * (t - a) := by ring
  rw [hwa_pow, hbase_eq] at hE_le
  refine le_rpow_half_of_sq_le_rpow (norm_nonneg _) (le_max_right _ _) hE_le ?_
  have := h2p.ne'; have : 1 - p / 2 ≠ 0 := by linarith
  field_simp

/-- **Finite-time extinction in fast diffusion (`0 < p < 2`).** Under the hypotheses of
`norm_le_max_rpow_of_isPivotPCoerciveOn`, `w t = 0` for every `t ∈ [a, b]` satisfying
`a + ‖w a‖ ^ (2 - p) / ((2 - p) * c₀) ≤ t`. -/
theorem eq_zero_of_add_div_le_of_isPivotPCoerciveOn
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hp : p < 2) (hA : IsPivotPCoerciveOn ι (Ioo a b) A p c₀)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), u' t + A t (u t) = 0)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) (hext : a + ‖w a‖ ^ (2 - p) / ((2 - p) * c₀) ≤ t) :
    w t = 0 := by
  have hle := norm_le_max_rpow_of_isPivotPCoerciveOn h hu hu' hp hA heq hw hae ht
  have h2p : 0 < 2 - p := sub_pos.2 hp
  have hmul : ‖w a‖ ^ (2 - p) ≤ (2 - p) * c₀ * (t - a) := by
    rw [mul_comm]; exact (div_le_iff₀ (mul_pos h2p hA.const_pos)).1 (by linarith)
  rw [max_eq_right (by linarith), Real.zero_rpow (one_div_ne_zero h2p.ne')] at hle
  exact norm_le_zero_iff.1 hle

end NonlinearCoerciveDecay

end PDE
