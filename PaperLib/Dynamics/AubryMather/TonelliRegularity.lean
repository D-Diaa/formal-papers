module

public import PaperLib.Dynamics.AubryMather.TonelliHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Tonelli–Weierstrass Regularity and A Priori `C²` Bounds

Unconditional `C²` regularity, Erdmann energy conservation, Euler–Lagrange equations, and uniform
a priori velocity and acceleration bounds for periodic `C²` Tonelli Lagrangians on
`EuclideanSpace ℝ (Fin d)` and their variational minimal action `Dynamics.minimalAction`:

- Lower action bound and min-plus convolution / dynamic programming concatenation of
  `minimalAction` (`mul_le_minimalAction`, `minimalAction_add`, `exists_minimalAction_add_eq`).
- Erdmann energy conservation (`exists_ae_lagrangianEnergy_eq_const`), Du Bois-Reymond bootstrap,
  full unconditional `C²` regularity and Euler–Lagrange equations for every absolutely continuous
  minimizer (`contDiffOn_two_of_isMinimizer`, `eulerLagrange_of_isMinimizer`,
  `exists_c2_minimizer`), and uniform a priori velocity/acceleration bounds
  (`exists_apriori_c2_bound`).
- Admissibility of piecewise-`C¹` curves (`isAdmissibleActionCurve_of_isPiecewiseC1On`).

## Main declarations

- `Dynamics.IsTonelliLagrangian.mul_le_minimalAction`,
  `Dynamics.IsTonelliLagrangian.minimalAction_add`,
  `Dynamics.IsTonelliLagrangian.exists_minimalAction_add_eq`: global lower bound, min-plus
  convolution property, and attainment for `minimalAction`.
- `Dynamics.IsTonelliLagrangian.exists_ae_lagrangianEnergy_eq_const`,
  `Dynamics.IsTonelliLagrangian.contDiffOn_two_of_isMinimizer`,
  `Dynamics.IsTonelliLagrangian.eulerLagrange_of_isMinimizer`,
  `Dynamics.IsTonelliLagrangian.exists_apriori_c2_bound`,
  `Dynamics.IsTonelliLagrangian.exists_c2_minimizer`: unconditional Tonelli–Weierstrass `C²`
  regularity, Euler–Lagrange equation, energy conservation, and uniform a priori `C²` bounds.
- `Dynamics.isAdmissibleActionCurve_of_isPiecewiseC1On`: every piecewise-`C¹` curve is an
  admissible action curve.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-! ### Concatenation and min-plus convolution of `minimalAction` -/

section MinPlusConvolution

variable {d : ℕ} {L : 𝔼 d × 𝔼 d → ℝ}

private lemma isAdmissibleActionCurve_concat {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x z y : 𝔼 d} {γ₁ γ₂ : ℝ → 𝔼 d}
    (hγ₁ : IsAdmissibleActionCurve L τ x z γ₁) (hγ₂ : IsAdmissibleActionCurve L σ z y γ₂) :
    let γ : ℝ → 𝔼 d := fun t ↦ if t ≤ τ then γ₁ t else γ₂ (t - τ)
    IsAdmissibleActionCurve L (τ + σ) x y γ ∧
      (∫ t in (0 : ℝ)..(τ + σ), L (γ t, deriv γ t)) =
        (∫ t in (0 : ℝ)..τ, L (γ₁ t, deriv γ₁ t)) +
          (∫ t in (0 : ℝ)..σ, L (γ₂ t, deriv γ₂ t)) := by
  intro γ
  let v : ℝ → 𝔼 d := fun t ↦ if t ≤ τ then deriv γ₁ t else deriv γ₂ (t - τ)
  have h1i := hγ₁.1.intervalIntegrable_deriv_of_finiteDimensional
  have h2i := hγ₂.1.intervalIntegrable_deriv_of_finiteDimensional
  have hv1 : IntervalIntegrable v volume 0 τ :=
    h1i.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le hτ.le] at ht; simp [v, ht.2]
  have hv2_raw : IntervalIntegrable (fun t ↦ deriv γ₂ (t - τ)) volume τ (τ + σ) := by
    simpa only [zero_add, add_comm σ τ] using h2i.comp_sub_right τ
  have hv2 : IntervalIntegrable v volume τ (τ + σ) :=
    hv2_raw.congr_ae <|
      (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht; simp [v, not_le.mpr ht.1]
  have hv : IntervalIntegrable v volume 0 (τ + σ) := hv1.trans hv2
  have hγ_int : ∀ t ∈ Icc (0 : ℝ) (τ + σ), γ t = x + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
    by_cases hle : t ≤ τ
    · have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 τ := by
        rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right hle
      rw [intervalIntegral.integral_congr_ae (g := deriv γ₁) (Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le ht.1] at hs; simp [v, hs.2.trans hle]),
        (hγ₁.1.mono hsub).integral_deriv_eq_sub_of_finiteDimensional, hγ₁.2.1]
      simp [γ, hle]
    · have hlt : τ < t := lt_of_not_ge hle
      have hv1' : (∫ s in (0 : ℝ)..τ, v s) = z - x := by
        rw [intervalIntegral.integral_congr_ae (g := deriv γ₁) (Eventually.of_forall fun s hs ↦ by
              rw [uIoc_of_le hτ.le] at hs; simp [v, hs.2]),
          hγ₁.1.integral_deriv_eq_sub_of_finiteDimensional, hγ₁.2.1, hγ₁.2.2.1]
      have hv2' : (∫ s in τ..t, v s) = γ₂ (t - τ) - z := by
        have hsub2 : uIcc (0 : ℝ) (t - τ) ⊆ uIcc 0 σ := by
          rw [uIcc_of_le (sub_nonneg.mpr hlt.le), uIcc_of_le hσ.le]
          exact Icc_subset_Icc_right (by linarith [ht.2])
        rw [intervalIntegral.integral_congr_ae (g := fun s ↦ deriv γ₂ (s - τ))
              (Eventually.of_forall fun s hs ↦ by
                rw [uIoc_of_le hlt.le] at hs; simp [v, not_le.mpr hs.1]),
          intervalIntegral.integral_comp_sub_right (deriv γ₂) τ, sub_self,
          (hγ₂.1.mono hsub2).integral_deriv_eq_sub_of_finiteDimensional, hγ₂.2.1]
      have hadd := intervalIntegral.integral_add_adjacent_intervals hv1 (hv2.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right ht.2))
      rw [← hadd, hv1', hv2']; simp only [γ, hle, ↓reduceIte]; abel
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (τ + σ) :=
    (((LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hv.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩))).congr fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht; exact (hγ_int t ht).symm
  have hd1 : ∀ t ∈ Ioo (0 : ℝ) τ, deriv γ t = deriv γ₁ t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq <| Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ by
      simp [γ, le_of_lt hs]
  have hd2 : ∀ t ∈ Ioo τ (τ + σ), deriv γ t = deriv γ₂ (t - τ) := fun t ht ↦ by
    have heq : γ =ᶠ[𝓝 t] fun s ↦ γ₂ (s - τ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by simp [γ, not_le.mpr hs]
    rw [heq.deriv_eq, deriv_comp_sub_const]
  have hae1 : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ → L (γ t, deriv γ t) = L (γ₁ t, deriv γ₁ t) := by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff]] with t ht hmem
    rw [uIoc_of_le hτ.le] at hmem
    have hlt := lt_of_le_of_ne hmem.2 ht
    rw [hd1 t ⟨hmem.1, hlt⟩]; simp [γ, hlt.le]
  have hae2 : ∀ᵐ t ∂volume, t ∈ uIoc τ (τ + σ) →
      L (γ t, deriv γ t) = L (γ₂ (t - τ), deriv γ₂ (t - τ)) := by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ τ + σ by simp [ae_iff]] with t ht hmem
    rw [uIoc_of_le (by linarith)] at hmem
    rw [hd2 t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩]; simp [γ, not_le.mpr hmem.1]
  have hL1 : IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ :=
    hγ₁.2.2.2.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <| by
      filter_upwards [hae1] with t ht hm; exact (ht hm).symm
  have hL2_raw :
      IntervalIntegrable (fun t ↦ L (γ₂ (t - τ), deriv γ₂ (t - τ))) volume τ (τ + σ) := by
    simpa only [zero_add, add_comm σ τ] using hγ₂.2.2.2.comp_sub_right τ
  have hL2 : IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume τ (τ + σ) :=
    hL2_raw.congr_ae <|
      (ae_restrict_iff' measurableSet_uIoc).mpr <| by
        filter_upwards [hae2] with t ht hm; exact (ht hm).symm
  refine ⟨⟨hγ_ac, by simp [γ, hτ.le, hγ₁.2.1],
    by simp [γ, show ¬ τ + σ ≤ τ by linarith, hγ₂.2.2.1], hL1.trans hL2⟩, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hL1 hL2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_comp_sub_right (fun r ↦ L (γ₂ r, deriv γ₂ r)) τ, sub_self,
    add_sub_cancel_left]

private lemma isAdmissibleActionCurve_split {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x y : 𝔼 d} {γ : ℝ → 𝔼 d} (hγ : IsAdmissibleActionCurve L (τ + σ) x y γ) :
    IsAdmissibleActionCurve L τ x (γ τ) γ ∧
      IsAdmissibleActionCurve L σ (γ τ) y (fun t ↦ γ (t + τ)) ∧
      (∫ t in (0 : ℝ)..(τ + σ), L (γ t, deriv γ t)) =
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) +
          (∫ t in (0 : ℝ)..σ, L (γ (t + τ), deriv (fun s ↦ γ (s + τ)) t)) := by
  have hsub1 : uIcc (0 : ℝ) τ ⊆ uIcc 0 (τ + σ) := by
    rw [uIcc_of_le hτ.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith)
  have hsub2 : uIcc τ (τ + σ) ⊆ uIcc 0 (τ + σ) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left hτ.le
  have hdi2 : IntervalIntegrable (fun t ↦ deriv γ (t + τ)) volume 0 σ := by
    simpa only [sub_self, add_sub_cancel_left] using
      (hγ.1.mono hsub2).intervalIntegrable_deriv_of_finiteDimensional.comp_add_right τ
  have hγ2_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ (t + τ)) 0 σ :=
    (((LipschitzWith.const (γ τ)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hdi2.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le hσ.le]; exact ⟨le_rfl, hσ.le⟩))).congr fun t ht ↦ by
      rw [uIcc_of_le hσ.le] at ht
      have hsubt : uIcc τ (t + τ) ⊆ uIcc 0 (τ + σ) := by
        rw [uIcc_of_le (by linarith [ht.1]), uIcc_of_le (by linarith)]
        exact Icc_subset_Icc hτ.le (by linarith [ht.2])
      simp only [Pi.add_apply]
      rw [intervalIntegral.integral_comp_add_right (deriv γ) τ, zero_add,
        (hγ.1.mono hsubt).integral_deriv_eq_sub_of_finiteDimensional]; abel
  have hL2_raw : IntervalIntegrable (fun t ↦ L (γ (t + τ), deriv γ (t + τ))) volume 0 σ := by
    simpa only [sub_self, add_sub_cancel_left] using (hγ.2.2.2.mono_set hsub2).comp_add_right τ
  have hL2 : IntervalIntegrable
      (fun t ↦ L (γ (t + τ), deriv (fun s ↦ γ (s + τ)) t)) volume 0 σ :=
    hL2_raw.congr_ae <| Eventually.of_forall fun t ↦ by dsimp only; rw [deriv_comp_add_const]
  refine ⟨⟨hγ.1.mono hsub1, hγ.2.1, rfl, hγ.2.2.2.mono_set hsub1⟩,
    ⟨hγ2_ac, by simp, by dsimp only; rw [add_comm σ τ, hγ.2.2.1], hL2⟩, ?_⟩
  simp_rw [deriv_comp_add_const]
  rw [intervalIntegral.integral_comp_add_right (fun r ↦ L (γ r, deriv γ r)) τ, zero_add,
    add_comm σ τ, intervalIntegral.integral_add_adjacent_intervals (hγ.2.2.2.mono_set hsub1)
      (hγ.2.2.2.mono_set hsub2)]

/-- Lower bound for `minimalAction L τ x y` from a global lower bound on `L`. -/
lemma IsTonelliLagrangian.mul_le_minimalAction (hL : IsTonelliLagrangian L)
    {τ m₀ : ℝ} (hτ : 0 < τ) (hm₀ : ∀ q v, m₀ ≤ L (q, v)) (x y : 𝔼 d) :
    τ * m₀ ≤ minimalAction L τ x y := by
  rw [minimalAction_apply]
  refine le_csInf (hL.nonempty_admissibleActionValueSet hτ x y) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
    intervalIntegral.integral_mono_on hτ.le intervalIntegrable_const hγ.2.2.2
      fun t _ ↦ hm₀ (γ t) (deriv γ t)

/-- **Min-plus convolution property** for `Dynamics.minimalAction`:
`ℰ_{τ + σ}(x, y) = inf_z (ℰ_τ(x, z) + ℰ_σ(z, y))` for all `τ, σ > 0`. -/
theorem IsTonelliLagrangian.minimalAction_add (hL : IsTonelliLagrangian L)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x y : 𝔼 d) :
    minimalAction L (τ + σ) x y =
      ⨅ z : 𝔼 d, (minimalAction L τ x z + minimalAction L σ z y) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  have hbdd : BddBelow (Set.range fun z : 𝔼 d ↦ minimalAction L τ x z + minimalAction L σ z y) :=
    ⟨(τ + σ) * m₀, by
      rintro _ ⟨z, rfl⟩
      linarith [hL.mul_le_minimalAction hτ hm₀ x z, hL.mul_le_minimalAction hσ hm₀ z y]⟩
  refine le_antisymm (le_ciInf fun z ↦ ?_) ?_
  · obtain ⟨γ₁, hγ₁, hmin₁⟩ := hL.exists_isAdmissibleActionCurve_eq_minimalAction hτ x z
    obtain ⟨γ₂, hγ₂, hmin₂⟩ := hL.exists_isAdmissibleActionCurve_eq_minimalAction hσ z y
    obtain ⟨hγ, hact⟩ := isAdmissibleActionCurve_concat hτ hσ hγ₁ hγ₂
    linarith [hL.minimalAction_le_integral_of_isAdmissibleActionCurve (by linarith) hγ]
  · obtain ⟨γ, hγ, hmin⟩ :=
      hL.exists_isAdmissibleActionCurve_eq_minimalAction (by linarith : 0 < τ + σ) x y
    obtain ⟨hγ1, hγ2, hact⟩ := isAdmissibleActionCurve_split hτ hσ hγ
    refine (ciInf_le hbdd (γ τ)).trans ?_
    linarith [hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ hγ1,
      hL.minimalAction_le_integral_of_isAdmissibleActionCurve hσ hγ2]

/-- **Attainment of min-plus convolution**: for all `τ, σ > 0` and `x, y`, there exists `z` such
that `minimalAction L (τ + σ) x y = minimalAction L τ x z + minimalAction L σ z y`. -/
theorem IsTonelliLagrangian.exists_minimalAction_add_eq (hL : IsTonelliLagrangian L)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x y : 𝔼 d) :
    ∃ z : 𝔼 d, minimalAction L (τ + σ) x y = minimalAction L τ x z + minimalAction L σ z y := by
  obtain ⟨γ, hγ, hmin⟩ :=
    hL.exists_isAdmissibleActionCurve_eq_minimalAction (by linarith : 0 < τ + σ) x y
  obtain ⟨hγ1, hγ2, hact⟩ := isAdmissibleActionCurve_split hτ hσ hγ
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  have hbdd : BddBelow (Set.range fun z : 𝔼 d ↦ minimalAction L τ x z + minimalAction L σ z y) :=
    ⟨(τ + σ) * m₀, by
      rintro _ ⟨z, rfl⟩
      linarith [hL.mul_le_minimalAction hτ hm₀ x z, hL.mul_le_minimalAction hσ hm₀ z y]⟩
  refine ⟨γ τ, le_antisymm (by rw [hL.minimalAction_add hτ hσ x y]; exact ciInf_le hbdd (γ τ)) ?_⟩
  linarith [hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ hγ1,
    hL.minimalAction_le_integral_of_isAdmissibleActionCurve hσ hγ2]

end MinPlusConvolution

/-! ### Erdmann energy conservation and Tonelli–Weierstrass `C²` regularity -/

section TonelliRegularity

variable {d : ℕ} {L : 𝔼 d × 𝔼 d → ℝ}

/-- Bound `|lagrangianEnergy L (q, v)| ≤ B * M + B` from `C²` bounds on `{‖v‖ ≤ M}`. -/
private lemma abs_lagrangianEnergy_le (hL : IsTonelliLagrangian L) {M B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x v : 𝔼 d, ‖v‖ ≤ M →
      |L (x, v)| ≤ B ∧ ‖fderiv ℝ L (x, v)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 L (x, v)‖ ≤ B)
    {q v : 𝔼 d} (hv : ‖v‖ ≤ M) :
    |lagrangianEnergy L (q, v)| ≤ B * M + B := by
  rw [lagrangianEnergy_apply]
  have hfd : ‖fderiv ℝ (fun u ↦ L (q, u)) v‖ ≤ B := by
    rw [TauCeti.fderiv_slice_right (hL.contDiff.differentiable (by norm_num) (q, v))]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul (hB q v hv).2.1
      (ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := 𝔼 d) (F := 𝔼 d))
      (opNorm_nonneg _) hB_nn).trans_eq (mul_one B))
  have h1 : |fderiv ℝ (fun u ↦ L (q, u)) v v| ≤ B * M := by
    rw [← Real.norm_eq_abs]; exact (le_opNorm _ v).trans (mul_le_mul hfd hv (norm_nonneg _) hB_nn)
  exact (abs_sub _ _).trans (add_le_add h1 (hB q v hv).1)

/-- If `f ε ≥ 0` for `|ε| ≤ δ` and `(seq n)⁻¹ * f (seq n) → L` for every nonzero `seq → 0` with
`|seq n| ≤ δ`, then `L = 0`. -/
private lemma eq_zero_of_tendsto_inv_mul_nonneg {f : ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ ε, |ε| ≤ δ → 0 ≤ f ε)
    (htend : ∀ seq : ℕ → ℝ, (∀ n, |seq n| ≤ δ) → (∀ n, seq n ≠ 0) →
      Tendsto seq atTop (𝓝 0) → Tendsto (fun n ↦ (seq n)⁻¹ * f (seq n)) atTop (𝓝 L)) :
    L = 0 := by
  let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_le : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_pos (ha_pos n)]; exact div_le_self hδ.le (by linarith)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero, div_eq_mul_inv, one_div, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hge : 0 ≤ L := ge_of_tendsto (htend a ha_le (fun n ↦ (ha_pos n).ne') ha_lim)
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (ha_pos n).le) (hnonneg _ (ha_le n)))
  have hle : L ≤ 0 := le_of_tendsto (htend (fun n ↦ -a n) (fun n ↦ by rw [abs_neg]; exact ha_le n)
      (fun n ↦ neg_ne_zero.mpr (ha_pos n).ne') (by simpa only [neg_zero] using ha_lim.neg))
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr (ha_pos n).le)) (hnonneg _ (by rw [abs_neg]; exact ha_le n)))
  exact le_antisymm hle hge

/-- Pre-composing an AC curve with a strictly increasing Lipschitz map preserves AC. -/
private lemma ac_comp_strictMono_lipschitz {φ : ℝ → ℝ} {K : ℝ≥0} {γ : ℝ → 𝔼 d} {a b : ℝ}
    (hab : a ≤ b) (hmono : StrictMono φ) (hLip : LipschitzWith K φ)
    (hγ : AbsolutelyContinuousOnInterval γ (φ a) (φ b)) :
    AbsolutelyContinuousOnInterval (γ ∘ φ) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_ac⟩ := hγ ε hε
  refine ⟨δ / ((K : ℝ) + 1), by positivity, fun E hE hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (φ (E.2 i).1, φ (E.2 i).2))
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (φ a) (φ b) := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have h1 := hE.1 i hi; rw [uIcc_of_le hab] at h1; rw [uIcc_of_le (hmono.monotone hab)]
      exact ⟨⟨hmono.monotone h1.1.1, hmono.monotone h1.1.2⟩,
        ⟨hmono.monotone h1.2.1, hmono.monotone h1.2.2⟩⟩
    · rw [Function.onFun, Set.disjoint_left]
      intro r hr1 hr2; simp only [E', uIoc, mem_Ioc] at hr1 hr2
      rw [← hmono.monotone.map_min, ← hmono.monotone.map_max] at hr1 hr2
      set a₁ := min (E.2 i).1 (E.2 i).2; set b₁ := max (E.2 i).1 (E.2 i).2
      set a₂ := min (E.2 j).1 (E.2 j).2; set b₂ := max (E.2 j).1 (E.2 j).2
      exact Set.disjoint_left.mp (hE.2 hi hj hij)
        ⟨lt_min (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr1.1 hr1.2))
          (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr1.1 hr2.2)), min_le_left b₁ b₂⟩
        ⟨lt_min (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr2.1 hr1.2))
          (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr2.1 hr2.2)), min_le_right b₁ b₂⟩
  have hlen' : (∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2) < δ :=
    calc (∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2))
        ≤ (K : ℝ) * ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hLip.dist_le_mul _ _
      _ ≤ (K : ℝ) * (δ / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlen.le K.coe_nonneg
      _ < ((K : ℝ) + 1) * (δ / ((K : ℝ) + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ δ (by positivity)
  simpa only [E', Function.comp_apply] using hδ_ac E' hE' hlen'

/-- A Lipschitz self-map of `ℝ` preserves Lebesgue null sets. -/
private lemma volume_image_eq_zero_of_lipschitzWith {φ : ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K φ) {s : Set ℝ} (hs : volume s = 0) : volume (φ '' s) = 0 := by
  rw [← MeasureTheory.hausdorffMeasure_real] at hs ⊢
  exact le_antisymm
    ((hLip.hausdorffMeasure_image_le zero_le_one s).trans (by rw [hs, mul_zero])) zero_le

/-- Bi-Lipschitz global time-reparametrization `φ_ε(s) = s + ε ∫_0^s ψ` supported on `(0, τ)`. -/
private lemma biLipschitz_time_reparam {τ : ℝ} (hτ : 0 < τ) {ψ : ℝ → ℝ}
    (hψ_m : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ 1)
    (hψ_supp : ∀ s, s ∉ Ioo 0 τ → ψ s = 0)
    (hψ_zero : (∫ s in (0 : ℝ)..τ, ψ s) = 0) {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    let φ : ℝ → ℝ := fun s ↦ s + ε * ∫ r in (0 : ℝ)..s, ψ r
    let ρ : ℝ → ℝ := Function.invFun φ
    StrictMono φ ∧ LipschitzWith (3 / 2 : ℝ≥0) φ ∧
      φ 0 = 0 ∧ φ τ = τ ∧ φ '' Ioo 0 τ = Ioo 0 τ ∧
      (∀ s, ρ (φ s) = s) ∧ (∀ u, φ (ρ u) = u) ∧
      StrictMono ρ ∧ LipschitzWith 2 ρ ∧ ρ 0 = 0 ∧ ρ τ = τ ∧
      (∀ᵐ s ∂volume, HasDerivAt φ (1 + ε * ψ s) s) := by
  intro φ ρ
  have hψ_int : Integrable ψ volume :=
    ((integrable_indicator_iff (s := Ioo 0 τ) measurableSet_Ioo).mpr
      (IntegrableOn.of_bound measure_Ioo_lt_top hψ_m.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd s))).congr
      (Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Ioo 0 τ
        · simp [hs]
        · simp [hs, hψ_supp s hs])
  have hφ_bounds : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      (1 / 2 : ℝ) * (s₂ - s₁) ≤ φ s₂ - φ s₁ ∧ φ s₂ - φ s₁ ≤ (3 / 2 : ℝ) * (s₂ - s₁) := by
    intro s₁ s₂ hle
    have hη : |(∫ r in (0 : ℝ)..s₂, ψ r) - (∫ r in (0 : ℝ)..s₁, ψ r)| ≤ s₂ - s₁ := by
      rw [intervalIntegral.integral_interval_sub_left hψ_int.intervalIntegrable
        hψ_int.intervalIntegrable]
      simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := ψ) (a := s₁) (b := s₂) (C := 1)
          fun r _ ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd r
    set Δ := ε * ((∫ r in (0 : ℝ)..s₂, ψ r) - ∫ r in (0 : ℝ)..s₁, ψ r)
    have hprod : |Δ| ≤ (1 / 2 : ℝ) * (s₂ - s₁) := by
      rw [abs_mul]; exact mul_le_mul hε hη (abs_nonneg _) (by positivity)
    rw [show φ s₂ - φ s₁ = (s₂ - s₁) + Δ by dsimp only [φ, Δ]; ring]
    constructor <;> linarith [neg_abs_le Δ, le_abs_self Δ]
  have hφ_sm : StrictMono φ := fun s₁ s₂ hlt ↦ by linarith [(hφ_bounds s₁ s₂ hlt.le).1]
  have hφ_lip : LipschitzWith (3 / 2 : ℝ≥0) φ := LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
    wlog h : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm, dist_comm s₁]; exact this s₂ s₁ (le_of_not_ge h)
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (φ s₁), abs_sub_comm s₁,
      abs_of_nonneg (sub_nonneg.mpr (hφ_sm.monotone h)), abs_of_nonneg (sub_nonneg.mpr h)]
    simpa using (hφ_bounds s₁ s₂ h).2
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφτ : φ τ = τ := by simp [φ, hψ_zero]
  have hφ_surj : Function.Surjective φ := fun u ↦ by
    by_cases h1 : u ≤ 0
    · refine ⟨u, ?_⟩
      have h0 : (∫ r in (0 : ℝ)..u, ψ r) = 0 := by
        rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
            rw [uIcc_of_le h1] at hr; exact hψ_supp r fun h ↦ not_lt.mpr hr.2 h.1,
          intervalIntegral.integral_zero, neg_zero]
      simp [φ, h0]
    · by_cases h2 : τ ≤ u
      · refine ⟨u, ?_⟩
        have h0 : (∫ r in τ..u, ψ r) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
            rw [uIcc_of_le h2] at hr; exact hψ_supp r fun h ↦ not_lt.mpr hr.1 h.2,
            intervalIntegral.integral_zero]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (a := 0) (b := τ) (c := u) hψ_int.intervalIntegrable hψ_int.intervalIntegrable
        rw [hψ_zero, h0, add_zero] at hadd; dsimp only [φ]; rw [← hadd, mul_zero, add_zero]
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hτ.le hφ_lip.continuous.continuousOn
          (show u ∈ Icc (φ 0) (φ τ) by rw [hφ0, hφτ]; exact ⟨le_of_not_ge h1, le_of_not_ge h2⟩)
        exact ⟨s, hs⟩
  have hρ_left : ∀ s, ρ (φ s) = s := Function.leftInverse_invFun hφ_sm.injective
  have hρ_right : ∀ u, φ (ρ u) = u := Function.rightInverse_invFun hφ_surj
  have hρ_sm : StrictMono ρ := fun u₁ u₂ hlt ↦ by
    by_contra hge; have := hφ_sm.monotone (le_of_not_gt hge)
    rw [hρ_right u₁, hρ_right u₂] at this; linarith
  have hρ_lip : LipschitzWith 2 ρ := LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
    wlog h : u₁ ≤ u₂ generalizing u₁ u₂
    · rw [dist_comm, dist_comm u₁]; exact this u₂ u₁ (le_of_not_ge h)
    have hle := hρ_sm.monotone h
    have hb := (hφ_bounds (ρ u₁) (ρ u₂) hle).1
    rw [hρ_right u₁, hρ_right u₂] at hb
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (ρ u₁), abs_sub_comm u₁,
      abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr h)]
    push_cast; linarith
  have hφ_img : φ '' Ioo 0 τ = Ioo 0 τ := Set.ext fun u ↦ ⟨by
    rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨hφ0 ▸ hφ_sm h1, hφτ ▸ hφ_sm h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨ρ u, ⟨by rw [← hρ_left 0, hφ0]; exact hρ_sm h1,
      by rw [← hρ_left τ, hφτ]; exact hρ_sm h2⟩, hρ_right u⟩⟩
  have hae_deriv : ∀ᵐ s ∂volume, HasDerivAt φ (1 + ε * ψ s) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hψ_int.locallyIntegrable] with s hs
    exact (hasDerivAt_id' s).add ((hs 0).const_mul ε)
  exact ⟨hφ_sm, hφ_lip, hφ0, hφτ, hφ_img, hρ_left, hρ_right, hρ_sm, hρ_lip,
    by simpa only [hφ0] using hρ_left 0, by simpa only [hφτ] using hρ_left τ, hae_deriv⟩

/-- Derivative of the time-reparametrization integrand `t ↦ (1 + t a) L(q, (1 + t a)⁻¹ • v)`. -/
private lemma hasDerivAt_reparam_integrand (hL : IsTonelliLagrangian L) (q v : 𝔼 d)
    (a t : ℝ) (hu : 0 < 1 + t * a) :
    HasDerivAt (fun r ↦ (1 + r * a) * L (q, (1 + r * a)⁻¹ • v))
      (-a * lagrangianEnergy L (q, (1 + t * a)⁻¹ • v)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r * a) a t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const a).const_add 1
  have hLq : ContDiff ℝ 2 (fun u : 𝔼 d ↦ L (q, u)) :=
    hL.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcomp := ((hLq.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t
    ((h1.inv hu.ne').smul_const v)
  refine (h1.mul hcomp).congr_deriv ?_
  simp only [lagrangianEnergy_apply, Function.comp_apply, Pi.inv_apply, map_smul, smul_eq_mul]
  field_simp [hu.ne']
  ring

/-- Stationarity of the action under time reparametrizations supported on `S_M = {‖v₀‖ ≤ M}`. -/
private lemma integral_mul_lagrangianEnergy_eq_zero (hL : IsTonelliLagrangian L) {τ : ℝ}
    (hτ : 0 < τ) {x y : 𝔼 d} {γ : ℝ → 𝔼 d} (hγ : IsAdmissibleActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y)
    {v₀ : ℝ → 𝔼 d} (hv₀_m : Measurable v₀) (hv₀_ae : v₀ =ᵐ[volume.restrict (Ioc 0 τ)] deriv γ)
    {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ 1)
    (hψ_supp : ∀ s, s ∉ {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ M} → ψ s = 0)
    (hψ_zero : (∫ s in (0 : ℝ)..τ, ψ s) = 0) :
    (∫ s in {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ M}, ψ s * lagrangianEnergy L (γ s, v₀ s)) = 0 := by
  set S := {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ M}
  have hS_m : MeasurableSet S := measurableSet_Ioo.inter
    ((isClosed_le continuous_norm continuous_const).measurableSet.preimage hv₀_m)
  have hS_sub : S ⊆ Ioc 0 τ := fun r hr ↦ ⟨hr.1.1, hr.1.2.le⟩
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_ball (by linarith : 0 ≤ 2 * M)
  have hL_v0_ae : (fun s ↦ L (γ s, v₀ s)) =ᵐ[volume.restrict (Ioc 0 τ)]
      fun s ↦ L (γ s, deriv γ s) := by filter_upwards [hv₀_ae] with s hs; rw [hs]
  have hL_v0_int : IntegrableOn (fun s ↦ L (γ s, v₀ s)) (Ioc 0 τ) volume :=
    hγ.2.2.2.1.congr_fun_ae hL_v0_ae.symm
  have hγ_c : ContinuousOn γ (Ioc 0 τ) :=
    hγ.1.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hτ.le).symm.subset)
  have hscale : ∀ {r s : ℝ}, |r| ≤ 1 / 2 → (1 / 2 : ℝ) ≤ 1 + r * ψ s ∧ 1 + r * ψ s ≤ 3 / 2 :=
    fun {r s} hr ↦ by
      have h : |r * ψ s| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul hr (hψ_bdd s) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      exact ⟨by linarith [neg_abs_le (r * ψ s)], by linarith [le_abs_self (r * ψ s)]⟩
  have hvel2M : ∀ {r s : ℝ}, |r| ≤ 1 / 2 → s ∈ S → ‖(1 + r * ψ s)⁻¹ • v₀ s‖ ≤ 2 * M :=
    fun {r s} hr hs ↦ by
      have h12 := (hscale (s := s) hr).1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact mul_le_mul ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)) hs.2
        (norm_nonneg _) two_pos.le
  have hmeas_diff : ∀ (r : ℝ) (T : Set ℝ), T ⊆ Ioc 0 τ → MeasurableSet T →
      AEStronglyMeasurable
        (fun s ↦ (1 + r * ψ s) * L (γ s, (1 + r * ψ s)⁻¹ • v₀ s) - L (γ s, v₀ s))
        (volume.restrict T) := fun r T hT hTm ↦ by
    have hγ_m : AEStronglyMeasurable γ (volume.restrict T) :=
      (hγ_c.mono hT).aestronglyMeasurable hTm
    have h1_m : Measurable (fun s ↦ 1 + r * ψ s) := measurable_const.add (measurable_const.mul hψ_m)
    exact (h1_m.aestronglyMeasurable.mul (hL.contDiff.continuous.comp_aestronglyMeasurable
      (hγ_m.prodMk (h1_m.inv.aestronglyMeasurable.smul hv₀_m.aestronglyMeasurable)))).sub
      (hL.contDiff.continuous.comp_aestronglyMeasurable (hγ_m.prodMk hv₀_m.aestronglyMeasurable))
  -- Step 1: nonnegativity of the reparametrization variation for `|ε| ≤ 1/2`.
  have hvar_nonneg : ∀ ε : ℝ, |ε| ≤ 1 / 2 →
      0 ≤ ∫ s in S, ((1 + ε * ψ s) * L (γ s, (1 + ε * ψ s)⁻¹ • v₀ s) - L (γ s, v₀ s)) := by
    intro ε hε
    obtain ⟨hφ_sm, hφ_lip, hφ0, hφτ, hφ_img, hρ_left, hρ_right, hρ_sm, hρ_lip, hρ0, hρτ,
      hφ_deriv⟩ := biLipschitz_time_reparam hτ hψ_m hψ_bdd
      (fun s hs ↦ hψ_supp s fun h ↦ hs h.1) hψ_zero hε
    set φ : ℝ → ℝ := fun s ↦ s + ε * ∫ r in (0 : ℝ)..s, ψ r
    set ρ : ℝ → ℝ := Function.invFun φ
    set γ_ε : ℝ → 𝔼 d := γ ∘ ρ
    have hγ_ε_ac : AbsolutelyContinuousOnInterval γ_ε 0 τ :=
      ac_comp_strictMono_lipschitz hτ.le hρ_sm hρ_lip (by rw [hρ0, hρτ]; exact hγ.1)
    have hae_good : ∀ᵐ s ∂volume, s ∈ Ioo 0 τ →
        HasDerivAt γ (v₀ s) s ∧ HasDerivAt φ (1 + ε * ψ s) s := by
      filter_upwards [hγ.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
        (ae_restrict_iff' measurableSet_Ioc).mp hv₀_ae, hφ_deriv] with s hs_d hs_v hs_φ hs_mem
      have hs_u : s ∈ uIcc 0 τ := by rw [uIcc_of_le hτ.le]; exact ⟨hs_mem.1.le, hs_mem.2.le⟩
      exact ⟨(hs_v ⟨hs_mem.1, hs_mem.2.le⟩).symm ▸ (hs_d hs_u).hasDerivAt, hs_φ⟩
    set N := {s ∈ Ioo 0 τ | ¬ (HasDerivAt γ (v₀ s) s ∧ HasDerivAt φ (1 + ε * ψ s) s)}
    have hN_null : volume N = 0 := by
      rw [ae_iff] at hae_good
      exact measure_mono_null (fun s hs ↦ by simpa [N, mem_Ioo, and_assoc] using hs) hae_good
    obtain ⟨N', hNN', hN'_m, hN'_null⟩ := exists_measurable_superset_of_null hN_null
    set D := Ioo 0 τ \ N'
    have hD_m : MeasurableSet D := measurableSet_Ioo.diff hN'_m
    have hD_compl_null : volume (Ioo 0 τ \ D) = 0 :=
      measure_mono_null (fun s ⟨h1, h2⟩ ↦ by by_contra h; exact h2 ⟨h1, h⟩) hN'_null
    have hD_ae : (D : Set ℝ) =ᵐ[volume] Ioc 0 τ := by
      change ∀ᵐ s ∂volume, s ∈ D ↔ s ∈ Ioc 0 τ; rw [ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_)
        (measure_union_null hD_compl_null (measure_singleton τ))
      by_cases h1 : s ∈ Ioo 0 τ
      · exact Or.inl ⟨h1, fun hD ↦ hs (by simp [hD, h1.1, h1.2.le])⟩
      · by_cases h2 : s ∈ Ioc 0 τ
        · exact Or.inr (eq_of_le_of_not_lt h2.2 fun hlt ↦ h1 ⟨h2.1, hlt⟩)
        · exact False.elim (hs (by simp [h2, show s ∉ D from fun hD ↦ h1 hD.1]))
    have hφD_ae : (φ '' D : Set ℝ) =ᵐ[volume] Ioc 0 τ := by
      change ∀ᵐ u ∂volume, u ∈ φ '' D ↔ u ∈ Ioc 0 τ; rw [ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_)
        (measure_union_null (volume_image_eq_zero_of_lipschitzWith hφ_lip hD_compl_null)
          (measure_singleton τ))
      by_cases h1 : u ∈ Ioo 0 τ
      · obtain ⟨s, hs, rfl⟩ := hφ_img.symm ▸ h1
        exact Or.inl ⟨s, ⟨hs, fun hD ↦ hu (by simp [mem_image_of_mem φ hD, h1.1, h1.2.le])⟩, rfl⟩
      · by_cases h2 : u ∈ Ioc 0 τ
        · exact Or.inr (eq_of_le_of_not_lt h2.2 fun hlt ↦ h1 ⟨h2.1, hlt⟩)
        · exact False.elim (hu (by
            simp [h2, show u ∉ φ '' D from fun ⟨s, hs, heq⟩ ↦ h1 (hφ_img ▸ ⟨s, hs.1, heq⟩)]))
    have hD_good : ∀ s ∈ D, HasDerivAt γ (v₀ s) s ∧ HasDerivAt φ (1 + ε * ψ s) s := fun s hs ↦ by
      by_contra h; exact hs.2 (hNN' ⟨hs.1, h⟩)
    have hγ_ε_deriv : ∀ s ∈ D, deriv γ_ε (φ s) = (1 + ε * ψ s)⁻¹ • v₀ s := fun s hs ↦ by
      obtain ⟨hγs, hφs⟩ := hD_good s hs
      have hφs' : HasDerivAt φ (1 + ε * ψ s) (ρ (φ s)) := by rwa [hρ_left s]
      have hγs' : HasDerivAt γ (v₀ s) (ρ (φ s)) := by rwa [hρ_left s]
      have hρ_d : HasDerivAt ρ (1 + ε * ψ s)⁻¹ (φ s) :=
        hφs'.of_local_left_inverse hρ_lip.continuous.continuousAt
          (by linarith [(hscale (s := s) hε).1]) (Eventually.of_forall hρ_right)
      simpa only [γ_ε, Function.comp_apply] using (hγs'.scomp (φ s) hρ_d).deriv
    let F_eps : ℝ → ℝ := fun s ↦ (1 + ε * ψ s) * L (γ s, (1 + ε * ψ s)⁻¹ • v₀ s)
    have hdiff_zero : ∀ s, s ∉ S → F_eps s - L (γ s, v₀ s) = 0 := fun s hs ↦ by
      simp [F_eps, hψ_supp s hs]
    have hdiff_int_Ioc : IntegrableOn (fun s ↦ F_eps s - L (γ s, v₀ s)) (Ioc 0 τ) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top (hmeas_diff ε (Ioc 0 τ) subset_rfl measurableSet_Ioc)
        ((3 / 2 : ℝ) * B + B) (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]
          by_cases hs : s ∈ S
          · obtain ⟨h12, h32⟩ := hscale (s := s) hε
            have hL1 := (hB (γ s) _ (hvel2M hε hs)).1
            have hL2 := (hB (γ s) (v₀ s) (hs.2.trans (by linarith))).1
            calc |F_eps s - L (γ s, v₀ s)| ≤ |F_eps s| + |L (γ s, v₀ s)| := abs_sub _ _
              _ = (1 + ε * ψ s) * |L (γ s, (1 + ε * ψ s)⁻¹ • v₀ s)| + |L (γ s, v₀ s)| := by
                  dsimp only [F_eps]; rw [abs_mul, abs_of_nonneg (by linarith)]
              _ ≤ (3 / 2 : ℝ) * B + B := by nlinarith [abs_nonneg (L (γ s, (1 + ε * ψ s)⁻¹ • v₀ s))]
          · rw [hdiff_zero s hs, abs_zero]; positivity)
    have hF_int_Ioc : IntegrableOn F_eps (Ioc 0 τ) volume :=
      (hdiff_int_Ioc.add hL_v0_int).congr_fun (fun s _ ↦ sub_add_cancel _ _) measurableSet_Ioc
    have hcov_eq : ∀ s ∈ D, |1 + ε * ψ s| • L (γ_ε (φ s), deriv γ_ε (φ s)) = F_eps s :=
      fun s hs ↦ by
        rw [smul_eq_mul, abs_of_nonneg (by linarith [(hscale (s := s) hε).1]), hγ_ε_deriv s hs]
        simp [F_eps, γ_ε, hρ_left s]
    have hg_int_Ioc : IntegrableOn (fun u ↦ L (γ_ε u, deriv γ_ε u)) (Ioc 0 τ) volume :=
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul hD_m
        (fun s hs ↦ (hD_good s hs).2.hasDerivWithinAt) hφ_sm.injective.injOn
        (fun u ↦ L (γ_ε u, deriv γ_ε u))).mpr
        ((hF_int_Ioc.congr_set_ae hD_ae).congr_fun (fun s hs ↦ (hcov_eq s hs).symm)
          hD_m)).congr_set_ae hφD_ae.symm
    have hact_le : (∫ s in (0 : ℝ)..τ, L (γ s, deriv γ s)) ≤
        ∫ u in (0 : ℝ)..τ, L (γ_ε u, deriv γ_ε u) :=
      hmin.symm ▸ hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ
        ⟨hγ_ε_ac, by simp [γ_ε, hρ0, hγ.2.1], by simp [γ_ε, hρτ, hγ.2.2.1],
          ⟨hg_int_Ioc, by simp [Ioc_eq_empty_of_le hτ.le]⟩⟩
    have hact_eq : (∫ u in (0 : ℝ)..τ, L (γ_ε u, deriv γ_ε u)) = ∫ s in Ioc 0 τ, F_eps s := by
      rw [intervalIntegral.integral_of_le hτ.le, setIntegral_congr_set hφD_ae.symm,
        integral_image_eq_integral_abs_deriv_smul hD_m
          (fun s hs ↦ (hD_good s hs).2.hasDerivWithinAt) hφ_sm.injective.injOn,
        setIntegral_congr_fun hD_m hcov_eq, setIntegral_congr_set hD_ae]
    have hsub_eq : (∫ s in S, (F_eps s - L (γ s, v₀ s))) =
        (∫ s in Ioc 0 τ, F_eps s) - ∫ s in (0 : ℝ)..τ, L (γ s, deriv γ s) := by
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hS_sub
        (fun s hs ↦ hdiff_zero s hs.2), integral_sub hF_int_Ioc hL_v0_int,
        intervalIntegral.integral_of_le hτ.le, integral_congr_ae hL_v0_ae]
    linarith
  -- Step 2: differentiate at `ε = 0` via dominated convergence on `S`.
  have hneg : (∫ s in S, (-ψ s * lagrangianEnergy L (γ s, v₀ s))) = 0 :=
    eq_zero_of_tendsto_inv_mul_nonneg (δ := 1 / 2) (by norm_num) hvar_nonneg
      fun seq hseq_le hseq_ne hseq_lim ↦ by
        simp_rw [← integral_const_mul]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ B * (2 * M) + B)
          (fun n ↦ aestronglyMeasurable_const.mul (hmeas_diff (seq n) S hS_sub hS_m))
          (integrableOn_const (hs := (measure_mono hS_sub).trans_lt measure_Ioc_lt_top |>.ne))
          (fun n ↦ (ae_restrict_iff' hS_m).mpr (Eventually.of_forall fun s hs ↦ ?_))
          ((ae_restrict_iff' hS_m).mpr (Eventually.of_forall fun s _ ↦ ?_))
        · let h : ℝ → ℝ := fun r ↦ (1 + r * ψ s) * L (γ s, (1 + r * ψ s)⁻¹ • v₀ s)
          have hhd : ∀ r ∈ Icc (-1 / 2 : ℝ) (1 / 2),
              HasDerivAt h (-ψ s * lagrangianEnergy L (γ s, (1 + r * ψ s)⁻¹ • v₀ s)) r :=
            fun r hr ↦ hasDerivAt_reparam_integrand hL (γ s) (v₀ s) (ψ s) r
              (by linarith [(hscale (s := s) (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)).1])
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := Icc (-1 / 2 : ℝ) (1 / 2)) (f := h)
            (f' := fun r ↦ -ψ s * lagrangianEnergy L (γ s, (1 + r * ψ s)⁻¹ • v₀ s))
            (C := B * (2 * M) + B) (x := 0) (y := seq n)
            (fun r hr ↦ (hhd r hr).hasDerivWithinAt) (fun r hr ↦ by
              have hrb : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
              rw [Real.norm_eq_abs, abs_mul, abs_neg]
              exact (mul_le_mul (hψ_bdd s) (abs_lagrangianEnergy_le hL hB_nn hB (hvel2M hrb hs))
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
            (convex_Icc _ _) ⟨by norm_num, by norm_num⟩
            (by have := abs_le.mp (hseq_le n); exact ⟨by linarith [this.1], this.2⟩)
          rw [show (seq n)⁻¹ * (h (seq n) - L (γ s, v₀ s)) = (seq n)⁻¹ * (h (seq n) - h 0) by
                simp [h], norm_mul, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul,
            div_le_iff₀ (abs_pos.mpr (hseq_ne n))]
          simpa only [sub_zero, Real.norm_eq_abs] using hmvt
        · have hd0 := hasDerivAt_reparam_integrand hL (γ s) (v₀ s) (ψ s) 0 (by norm_num)
          simp only [zero_mul, add_zero, inv_one, one_smul] at hd0
          exact ((hasDerivAt_iff_tendsto_slope.mp hd0).comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
            Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (hseq_ne n)⟩)).congr
            fun n ↦ by simp [Function.comp_apply, slope_def_field, div_eq_inv_mul]
  simpa only [neg_mul, integral_neg, neg_eq_zero] using hneg

/-- **Erdmann's theorem (a.e. energy conservation for AC minimizers).** Along every admissible
absolutely continuous minimizer `γ` of a periodic `C²` Tonelli Lagrangian `L` on `[0, τ]`
(`τ > 0`), the Lagrangian energy `lagrangianEnergy L (γ s, deriv γ s)` is a.e. constant on
`(0, τ)`. -/
theorem IsTonelliLagrangian.exists_ae_lagrangianEnergy_eq_const (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) {x y : 𝔼 d} {γ : ℝ → 𝔼 d} (hγ : IsAdmissibleActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y) :
    ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Ioo 0 τ), lagrangianEnergy L (γ s, deriv γ s) = c := by
  have hv_asm := hγ.1.integrableOn_deriv_Ioc.aestronglyMeasurable
  set v₀ := hv_asm.mk (deriv γ)
  have hv₀_m : Measurable v₀ := hv_asm.stronglyMeasurable_mk.measurable
  have hv₀_ae : v₀ =ᵐ[volume.restrict (Ioc 0 τ)] deriv γ := hv_asm.ae_eq_mk.symm
  have hγ_c : ContinuousOn γ (Ioc 0 τ) :=
    hγ.1.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hτ.le).symm.subset)
  let S : ℕ → Set ℝ := fun n ↦ {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ (n : ℝ)}
  have hS_m : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_Ioo.inter
    ((isClosed_le continuous_norm continuous_const).measurableSet.preimage hv₀_m)
  have hS_union : (⋃ n : ℕ, S n) = Ioo 0 τ := Set.ext fun r ↦
    ⟨by rintro ⟨_, ⟨n, rfl⟩, hr⟩; exact hr.1,
      fun hr ↦ ⟨S ⌈‖v₀ r‖⌉₊, ⟨⌈‖v₀ r‖⌉₊, rfl⟩, ⟨hr, Nat.le_ceil _⟩⟩⟩
  let E₀ : ℝ → ℝ := fun s ↦ lagrangianEnergy L (γ s, v₀ s)
  have hG_c : Continuous (lagrangianEnergy L) := by
    have heq : lagrangianEnergy L = fun xv ↦
        ⟪(fun z ↦ (z.1, gradient (fun v ↦ L (z.1, v)) z.2)) xv |>.2, xv.2⟫_ℝ - L xv :=
      funext fun ⟨q, v⟩ ↦ by rw [lagrangianEnergy_apply]; dsimp only; rw [inner_gradient_left]
    rw [heq]
    exact (continuous_inner.comp ((continuous_snd.comp
      (contDiff_fiberGradientMap hL.contDiff).continuous).prodMk continuous_snd)).sub
      hL.contDiff.continuous
  have hE₀_const : ∀ n : ℕ, volume (S n) ≠ 0 →
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (S n), E₀ s = c := by
    intro n hn_pos
    obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_ball (Nat.cast_nonneg n)
    set K₀ := B * (n : ℝ) + B
    have hE₀_bdd : ∀ s ∈ S n, |E₀ s| ≤ K₀ := fun s hs ↦
      abs_lagrangianEnergy_le hL hB_nn hB hs.2
    have hS_sub : S n ⊆ Ioo 0 τ := fun _ hr ↦ hr.1
    have hE₀_m : AEStronglyMeasurable E₀ (volume.restrict (S n)) :=
      hG_c.comp_aestronglyMeasurable (((hγ_c.mono (hS_sub.trans Ioo_subset_Ioc_self)
        ).aestronglyMeasurable (hS_m n)).prodMk hv₀_m.aestronglyMeasurable)
    have hS_fin : volume (S n) ≠ ⊤ :=
      ((measure_mono hS_sub).trans_lt measure_Ioo_lt_top).ne
    have hE₀_int : IntegrableOn E₀ (S n) volume := IntegrableOn.of_bound hS_fin.lt_top hE₀_m K₀
      ((ae_restrict_iff' (hS_m n)).mpr (Eventually.of_forall fun s hs ↦ by
        simpa only [Real.norm_eq_abs] using hE₀_bdd s hs))
    have hvol_pos : 0 < volume.real (S n) := ENNReal.toReal_pos hn_pos hS_fin
    set c := (volume.real (S n))⁻¹ * ∫ s in S n, E₀ s
    have hc_bdd : |c| ≤ K₀ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hvol_pos), inv_mul_le_iff₀ hvol_pos]
      simpa only [Real.norm_eq_abs, mul_comm] using
        norm_setIntegral_le_of_norm_le_const hS_fin.lt_top
          (fun s hs ↦ show ‖E₀ s‖ ≤ K₀ by simpa only [Real.norm_eq_abs] using hE₀_bdd s hs)
    set K := max (2 * K₀) 1
    have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
    let ψ' : ℝ → ℝ := fun s ↦ max (-1) (min 1 (if s ∈ S n then K⁻¹ * (hE₀_m.mk E₀ s - c) else 0))
    have hψ'_eq : ∀ᵐ s ∂volume.restrict (S n), ψ' s = K⁻¹ * (E₀ s - c) := by
      filter_upwards [hE₀_m.ae_eq_mk, ae_restrict_mem (hS_m n)] with s hs_eq hs_mem
      have hbd := abs_le.mp (show |K⁻¹ * (E₀ s - c)| ≤ 1 by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hK_pos), inv_mul_le_iff₀ hK_pos, mul_one]
        exact ((abs_sub _ _).trans (add_le_add (hE₀_bdd s hs_mem) hc_bdd)).trans
          (by linarith [le_max_left (2 * K₀) 1]))
      simp only [ψ', hs_mem, ↓reduceIte, ← hs_eq, min_eq_right hbd.2, max_eq_right hbd.1]
    have hψ'_m : Measurable ψ' := measurable_const.max (measurable_const.min
      (Measurable.ite (hS_m n)
        (measurable_const.mul (hE₀_m.stronglyMeasurable_mk.measurable.sub measurable_const))
        measurable_const))
    have hmean_zero : (∫ s in S n, (E₀ s - c)) = 0 := by
      rw [integral_sub hE₀_int (integrableOn_const (hs := hS_fin)), setIntegral_const, smul_eq_mul]
      dsimp only [c]; field_simp [hvol_pos.ne']; ring
    have hψ'_zero_out : ∀ s, s ∉ S n → ψ' s = 0 := fun s hs ↦ by
      simp only [ψ', hs, ↓reduceIte]; norm_num
    have hstat := integral_mul_lagrangianEnergy_eq_zero hL hτ hγ hmin hv₀_m hv₀_ae
      (Nat.cast_nonneg n) hψ'_m (fun s ↦ abs_le.mpr
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
      hψ'_zero_out (by
        rw [intervalIntegral.integral_of_le hτ.le,
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
            (hS_sub.trans Ioo_subset_Ioc_self) (fun s hs ↦ hψ'_zero_out s hs.2),
          integral_congr_ae hψ'_eq, integral_const_mul, hmean_zero, mul_zero])
    have h2 : (∫ s in S n, (E₀ s - c) * E₀ s) = 0 := by
      have h1 : (∫ s in S n, K⁻¹ * ((E₀ s - c) * E₀ s)) = 0 := by
        rw [← hstat]; refine integral_congr_ae ?_
        filter_upwards [hψ'_eq] with s hs; rw [hs, mul_assoc]
      rw [integral_const_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hK_pos.ne')
    have hsq_eq : (∫ s in S n, (E₀ s - c) ^ 2) = 0 := by
      have hint1 : IntegrableOn (fun s ↦ (E₀ s - c) * E₀ s) (S n) volume :=
        IntegrableOn.of_bound hS_fin.lt_top ((hE₀_m.sub aestronglyMeasurable_const).mul hE₀_m)
          ((2 * K₀) * K₀) ((ae_restrict_iff' (hS_m n)).mpr (Eventually.of_forall fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((abs_sub _ _).trans (by linarith [hE₀_bdd s hs, hc_bdd]))
              (hE₀_bdd s hs) (abs_nonneg _) (by positivity)))
      have hint2 : IntegrableOn (fun s ↦ c * (E₀ s - c)) (S n) volume :=
        (hE₀_int.sub (integrableOn_const (hs := hS_fin))).const_mul c
      rw [show (fun s ↦ (E₀ s - c) ^ 2) = fun s ↦ (E₀ s - c) * E₀ s - c * (E₀ s - c) from
            funext fun s ↦ by ring,
        integral_sub hint1 hint2,
        h2, integral_const_mul, hmean_zero, mul_zero, sub_zero]
    have hsq_int : IntegrableOn (fun s ↦ (E₀ s - c) ^ 2) (S n) volume :=
      IntegrableOn.of_bound hS_fin.lt_top ((hE₀_m.sub aestronglyMeasurable_const).pow 2)
        ((2 * K₀) ^ 2) ((ae_restrict_iff' (hS_m n)).mpr (Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (by linarith [hE₀_bdd s hs, hc_bdd])) 2))
    refine ⟨c, ?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun s ↦ sq_nonneg _) hsq_int).mp hsq_eq] with s hs
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hex_n0 : ∃ n₀ : ℕ, volume (S n₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : volume (Ioo 0 τ) = 0 := hS_union ▸ measure_iUnion_null hall
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0; linarith
  obtain ⟨n₀, hn₀⟩ := hex_n0
  obtain ⟨c, hc⟩ := hE₀_const n₀ hn₀
  have hE₀_all : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (S n), E₀ s = c := fun n ↦ by
    by_cases hn : volume (S n) = 0
    · simp [Measure.restrict_eq_zero.mpr hn]
    · set m := max n n₀
      have hsub1 : S n₀ ⊆ S m := fun r hr ↦ ⟨hr.1, hr.2.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
      have hsub2 : S n ⊆ S m := fun r hr ↦ ⟨hr.1, hr.2.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
      obtain ⟨cm, hcm⟩ := hE₀_const m fun h ↦ hn₀ (measure_mono_null hsub1 h)
      have hcm_eq : cm = c := by
        by_contra hne
        have hfalse : ∀ᵐ s ∂volume.restrict (S n₀), False := by
          filter_upwards [hc, ae_restrict_of_ae_restrict_of_subset hsub1 hcm] with s h1 h2
          exact hne (h2.symm.trans h1)
        exact hn₀ (by simpa [ae_iff] using hfalse)
      exact hcm_eq ▸ ae_restrict_of_ae_restrict_of_subset hsub2 hcm
  have hE₀_Ioo : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), E₀ s = c := by
    rw [← hS_union, ae_restrict_iff' (MeasurableSet.iUnion hS_m)]
    filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' (hS_m n)).mp (hE₀_all n)] with s hs
    rintro ⟨_, ⟨n, rfl⟩, hsn⟩; exact hs n hsn
  refine ⟨c, ?_⟩
  filter_upwards [hE₀_Ioo, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hv₀_ae]
    with s h1 h2; rwa [← h2]

/-! ### Du Bois-Reymond bootstrap, `C²` regularity, Euler–Lagrange, and a priori bounds -/

private noncomputable def dualComp {d : ℕ} (i : 𝔼 d →L[ℝ] 𝔼 d × 𝔼 d) (hi : ‖i‖ ≤ 1) :
    (𝔼 d × 𝔼 d →L[ℝ] ℝ) →L[ℝ] 𝔼 d :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (InnerProductSpace.toDual ℝ (𝔼 d)).symm (φ.comp i)
      map_add' := fun φ₁ φ₂ ↦ by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply]; rw [ContinuousLinearMap.smul_comp, map_smul] }
    1 fun φ ↦ by
      change ‖(InnerProductSpace.toDual ℝ (𝔼 d)).symm (φ.comp i)‖ ≤ 1 * ‖φ‖
      rw [one_mul, LinearIsometryEquiv.norm_map]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hi)

private lemma norm_dualComp_le {d : ℕ} {i : 𝔼 d →L[ℝ] 𝔼 d × 𝔼 d} (hi : ‖i‖ ≤ 1) :
    ‖dualComp i hi‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def dualCompInl (d : ℕ) : (𝔼 d × 𝔼 d →L[ℝ] ℝ) →L[ℝ] 𝔼 d :=
  dualComp (ContinuousLinearMap.inl ℝ (𝔼 d) (𝔼 d)) (ContinuousLinearMap.norm_inl_le_one ℝ _ _)

private noncomputable def dualCompInr (d : ℕ) : (𝔼 d × 𝔼 d →L[ℝ] ℝ) →L[ℝ] 𝔼 d :=
  dualComp (ContinuousLinearMap.inr ℝ (𝔼 d) (𝔼 d)) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)

/-- Position gradient `∇_x L(q, v)` of a Lagrangian. -/
private noncomputable def lagrangianGradX (L : 𝔼 d × 𝔼 d → ℝ) (qv : 𝔼 d × 𝔼 d) : 𝔼 d :=
  gradient (fun q ↦ L (q, qv.2)) qv.1

/-- Velocity gradient `∇_v L(q, v)` of a Lagrangian. -/
private noncomputable def lagrangianGradV (L : 𝔼 d × 𝔼 d → ℝ) (qv : 𝔼 d × 𝔼 d) : 𝔼 d :=
  gradient (fun v ↦ L (qv.1, v)) qv.2

private lemma lagrangianGradX_eq (hL : IsTonelliLagrangian L) (qv : 𝔼 d × 𝔼 d) :
    lagrangianGradX L qv = dualCompInl d (fderiv ℝ L qv) := by
  change (InnerProductSpace.toDual ℝ (𝔼 d)).symm (fderiv ℝ (fun q ↦ L (q, qv.2)) qv.1) =
    (InnerProductSpace.toDual ℝ (𝔼 d)).symm
      ((fderiv ℝ L qv).comp (ContinuousLinearMap.inl ℝ (𝔼 d) (𝔼 d)))
  congr 1
  exact ((hL.contDiff.differentiable (by norm_num) qv).hasFDerivAt.comp qv.1
    ((hasFDerivAt_id (𝕜 := ℝ) qv.1).prodMk (hasFDerivAt_const qv.2 qv.1))).fderiv

private lemma lagrangianGradV_eq (hL : IsTonelliLagrangian L) (qv : 𝔼 d × 𝔼 d) :
    lagrangianGradV L qv = dualCompInr d (fderiv ℝ L qv) := by
  change (InnerProductSpace.toDual ℝ (𝔼 d)).symm (fderiv ℝ (fun v ↦ L (qv.1, v)) qv.2) =
    (InnerProductSpace.toDual ℝ (𝔼 d)).symm
      ((fderiv ℝ L qv).comp (ContinuousLinearMap.inr ℝ (𝔼 d) (𝔼 d)))
  congr 1
  exact ((hL.contDiff.differentiable (by norm_num) qv).hasFDerivAt.comp qv.2
    ((hasFDerivAt_const qv.1 qv.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) qv.2))).fderiv

private lemma norm_dualCompInl_le (φ : 𝔼 d × 𝔼 d →L[ℝ] ℝ) : ‖dualCompInl d φ‖ ≤ ‖φ‖ :=
  ((dualCompInl d).le_opNorm φ).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_dualComp_le _))

private lemma norm_dualCompInr_le (φ : 𝔼 d × 𝔼 d →L[ℝ] ℝ) : ‖dualCompInr d φ‖ ≤ ‖φ‖ :=
  ((dualCompInr d).le_opNorm φ).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_dualComp_le _))

private lemma fderiv_L_eq_inner_grad (hL : IsTonelliLagrangian L) (qv : 𝔼 d × 𝔼 d)
    (dq dv : 𝔼 d) :
    fderiv ℝ L qv (dq, dv) =
      ⟪lagrangianGradX L qv, dq⟫_ℝ + ⟪lagrangianGradV L qv, dv⟫_ℝ := by
  rw [lagrangianGradX_eq hL, lagrangianGradV_eq hL]
  change fderiv ℝ L qv (dq, dv) =
    ⟪(InnerProductSpace.toDual ℝ (𝔼 d)).symm
      ((fderiv ℝ L qv).comp (ContinuousLinearMap.inl ℝ (𝔼 d) (𝔼 d))), dq⟫_ℝ +
    ⟪(InnerProductSpace.toDual ℝ (𝔼 d)).symm
      ((fderiv ℝ L qv).comp (ContinuousLinearMap.inr ℝ (𝔼 d) (𝔼 d))), dv⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add]

private lemma fenchelLagrangian_gradV_eq_energy (hL : IsTonelliLagrangian L) (q v : 𝔼 d) :
    fenchelLagrangian L (q, lagrangianGradV L (q, v)) = lagrangianEnergy L (q, v) := by
  rw [fenchelLagrangian_apply, lagrangianGradV,
    fenchelDual_eq_of_gradient_eq (hL.isLocallyUniformlyConvex_fiber q) rfl,
    lagrangianEnergy_apply, real_inner_comm, inner_gradient_left]

private lemma norm_fderiv_fderiv_le {f : 𝔼 d × 𝔼 d → ℝ} (z : 𝔼 d × 𝔼 d) :
    ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ‖iteratedFDeriv ℝ 2 f z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_
  have h2 : ((fderiv ℝ (fderiv ℝ f) z) w₁) w₂ = iteratedFDeriv ℝ 2 f z ![w₁, w₂] := by
    rw [iteratedFDeriv_two_apply]; simp
  rw [h2]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using
    ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f z) ![w₁, w₂]

private lemma norm_legendreMomentum_and_fderiv_le (hL : IsTonelliLagrangian L) (qp : 𝔼 d × 𝔼 d) :
    ‖legendreMomentum L qp‖ ≤ ‖fderiv ℝ (fenchelLagrangian L) qp‖ ∧
      ‖fderiv ℝ (legendreMomentum L) qp‖ ≤ ‖iteratedFDeriv ℝ 2 (fenchelLagrangian L) qp‖ := by
  have hH := hL.isTonelliHamiltonian_fenchelLagrangian
  have hT_norm : ‖dualCompInr d‖ ≤ 1 := norm_dualComp_le _
  have hlm_eq : legendreMomentum L = fun z ↦ dualCompInr d (fderiv ℝ (fenchelLagrangian L) z) := by
    funext z
    have h1 : gradient (fun p ↦ fenchelLagrangian L (z.1, p)) z.2 = legendreMomentum L z := by
      rw [legendreMomentum_apply]
      exact gradient_fenchelDual_apply (hL.isLocallyUniformlyConvex_fiber z.1)
        (hL.isSuperlinear_fiber z.1) z.2
    rw [← h1]
    change (InnerProductSpace.toDual ℝ (𝔼 d)).symm
      (fderiv ℝ (fun p ↦ fenchelLagrangian L (z.1, p)) z.2) =
      (InnerProductSpace.toDual ℝ (𝔼 d)).symm
        ((fderiv ℝ (fenchelLagrangian L) z).comp (ContinuousLinearMap.inr ℝ (𝔼 d) (𝔼 d)))
    congr 1
    exact ((hH.contDiff.differentiable (by norm_num) z).hasFDerivAt.comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))).fderiv
  refine ⟨by rw [hlm_eq]; exact norm_dualCompInr_le _, ?_⟩
  have hfd_H : DifferentiableAt ℝ (fderiv ℝ (fenchelLagrangian L)) qp :=
    (hH.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) qp
  have hfd_lm : fderiv ℝ (legendreMomentum L) qp =
      (dualCompInr d).comp (fderiv ℝ (fderiv ℝ (fenchelLagrangian L)) qp) := by
    rw [hlm_eq]; exact ((dualCompInr d).hasFDerivAt.comp qp hfd_H.hasFDerivAt).fderiv
  rw [hfd_lm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hT_norm).trans (norm_fderiv_fderiv_le qp))

/-- A continuous function on `Icc 0 τ` (`τ > 0`) bounded a.e. on `Ioo 0 τ` by `C` is bounded by `C`
everywhere on `Icc 0 τ`. -/
private lemma forall_Icc_le_of_continuousOn_of_ae_Ioo_le {f : ℝ → ℝ} {τ C : ℝ} (hτ : 0 < τ)
    (hf : ContinuousOn f (Icc 0 τ)) (hae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), f s ≤ C) :
    ∀ s ∈ Icc 0 τ, f s ≤ C := by
  intro s hs; by_contra hlt; push Not at hlt
  obtain ⟨U, hU_open, hsU, hU_sub⟩ := mem_nhdsWithin.mp ((hf s hs).eventually (Ioi_mem_nhds hlt))
  have hV_open : IsOpen (U ∩ Ioo 0 τ) := hU_open.inter isOpen_Ioo
  have hV_ne : (U ∩ Ioo 0 τ).Nonempty :=
    mem_closure_iff.mp (by rw [closure_Ioo hτ.ne]; exact hs) U hU_open hsU
  have hfalse : ∀ᵐ r ∂volume.restrict (U ∩ Ioo 0 τ), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hae,
      (ae_restrict_iff' hV_open.measurableSet).mpr (Eventually.of_forall fun r hr ↦
        hU_sub ⟨hr.1, Ioo_subset_Icc_self hr.2⟩)] with r h1 h2; linarith
  have h0 : volume (U ∩ Ioo 0 τ) = 0 := by
    rw [← Measure.restrict_apply_univ]; simpa [ae_iff] using hfalse
  exact (hV_open.measure_pos volume hV_ne).ne' h0

/-- Fundamental theorem of calculus on `Icc 0 τ` for a primitive `f t = c + ∫_0^t g` of a continuous
integrand `g` on `Icc 0 τ`. -/
private lemma hasDerivWithinAt_of_eq_add_integral {f g : ℝ → 𝔼 d} {c : 𝔼 d} {τ : ℝ} (hτ : 0 < τ)
    (hg : ContinuousOn g (Icc 0 τ)) (heq : ∀ t ∈ Icc 0 τ, f t = c + ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (g t) (Icc 0 τ) t := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min τ s)
  let g' : ℝ → 𝔼 d := g ∘ clamp
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 τ := fun s ↦
    ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
  have hclamp_id : ∀ s ∈ Icc 0 τ, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hg'_cont : Continuous g' :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  intro t ht
  have hhd : HasDerivWithinAt (fun r ↦ c + ∫ s in (0 : ℝ)..r, g' s) (g' t) (Icc 0 τ) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable 0 t)
      (hg'_cont.stronglyMeasurableAtFilter _ _) hg'_cont.continuousAt).const_add c).hasDerivWithinAt
  have hcongr : ∀ r ∈ Icc 0 τ, c + ∫ s in (0 : ℝ)..r, g' s = f r := fun r hr ↦ by
    rw [heq r hr]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs; simp [g', hclamp_id s ⟨hs.1, hs.2.trans hr.2⟩]
  rw [show g' t = g t by simp [g', hclamp_id t ht]] at hhd
  exact hhd.congr (fun r hr ↦ (hcongr r hr).symm) (hcongr t ht).symm

/-- First-variation Euler–Lagrange identity along a smooth compactly supported scalar test function
`ψ` and direction `e` for an AC minimizer with a.e. bounded velocity. -/
private lemma first_variation_eq_zero (hL : IsTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ)
    {x y : 𝔼 d} {γ : ℝ → 𝔼 d} (hγ : IsAdmissibleActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y)
    {V : ℝ} (hV : 0 ≤ V) (hv_ae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ‖deriv γ s‖ ≤ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : tsupport ψ ⊆ Ioo 0 τ) (e : 𝔼 d) :
    (∫ s in Ioc 0 τ, (ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ +
      deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ)) = 0 := by
  have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
  have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc 0 τ)) :=
    (hγ.1.continuousOn.mono
      (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hψ_c : Continuous ψ := hψ.continuous
  have hψ'_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ_out : ∀ s, s ∉ Ioo 0 τ → ψ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp h)
  obtain ⟨Mψ, hMψ⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hψ_c.continuousOn (s := Icc 0 τ))
  obtain ⟨Mψ', hMψ'⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hψ'_c.continuousOn (s := Icc 0 τ))
  set M_tot : ℝ := max Mψ 0 + max Mψ' 0
  set R_var : ℝ := V + max Mψ' 0 * ‖e‖
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hL.exists_c2_bounds_on_ball (by positivity : 0 ≤ R_var)
  have hψ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ψ t • e) 0 τ :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (hψ_c.continuousOn.smul continuousOn_const) countable_empty
      (fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt.smul_const e)
      ((hψ'_c.smul continuous_const).intervalIntegrable 0 τ)
  have hv_bound : ∀ {r s : ℝ}, |r| ≤ 1 → s ∈ Icc 0 τ → ‖deriv γ s‖ ≤ V →
      ‖deriv γ s + r • (deriv ψ s • e)‖ ≤ R_var := fun {r s} hr hs hvs ↦ by
    calc ‖deriv γ s + r • (deriv ψ s • e)‖
        ≤ ‖deriv γ s‖ + |r| * (‖deriv ψ s‖ * ‖e‖) := by
          simpa only [norm_smul, Real.norm_eq_abs] using
            norm_add_le (deriv γ s) (r • (deriv ψ s • e))
      _ ≤ V + 1 * (max Mψ' 0 * ‖e‖) := add_le_add hvs (mul_le_mul hr
          (mul_le_mul_of_nonneg_right ((hMψ' s hs).trans (le_max_left _ _)) (norm_nonneg _))
          (by positivity) zero_le_one)
      _ = R_var := by simp [R_var]
  have hLε_asm : ∀ ε : ℝ, AEStronglyMeasurable
      (fun s ↦ L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)))
      (volume.restrict (Ioc 0 τ)) := fun ε ↦ by
    have h1 : Continuous fun s : ℝ ↦ ε • (ψ s • e) := by fun_prop
    have h2 : Continuous fun s : ℝ ↦ ε • (deriv ψ s • e) := by fun_prop
    exact hL.contDiff.continuous.comp_aestronglyMeasurable
      ((hγ_m.add h1.aestronglyMeasurable).prodMk (hv_asm.add h2.aestronglyMeasurable))
  have hvar_nonneg : ∀ ε : ℝ, |ε| ≤ 1 → 0 ≤ ∫ s in Ioc 0 τ,
      (L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)) - L (γ s, deriv γ s)) := by
    intro ε hε
    let γ_ε : ℝ → 𝔼 d := γ + fun t ↦ ε • (ψ t • e)
    have hderiv_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 τ),
        deriv γ_ε s = deriv γ s + ε • (deriv ψ s • e) := by
      have hae := hγ.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
      rw [uIcc_of_le hτ.le] at hae
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
      exact ((hs (Ioc_subset_Icc_self hsIoc)).hasDerivAt.add
        (((hψ.differentiable (by norm_num) s).hasDerivAt.smul_const e).const_smul ε)).deriv
    have hLε_int : IntegrableOn
        (fun s ↦ L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e))) (Ioc 0 τ) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top (hLε_asm ε) B₁ (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hs
        rw [Real.norm_eq_abs]; exact (hB₁ _ _ (hv_bound hε (Ioc_subset_Icc_self hs) hvs)).1)
    have hLγ_ae : (fun s ↦ L (γ_ε s, deriv γ_ε s)) =ᵐ[volume.restrict (Ioc 0 τ)]
        fun s ↦ L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)) := by
      filter_upwards [hderiv_ae] with s hs; simp [γ_ε, hs]
    have hact := hmin.symm ▸ hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ
      ⟨hγ.1.add (hψ_ac.const_smul ε), by simp [hψ_out 0 (by simp), hγ.2.1],
        by simp [hψ_out τ (by simp), hγ.2.2.1],
        ⟨hLε_int.congr hLγ_ae.symm, by simp [Ioc_eq_empty_of_le hτ.le]⟩⟩
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le] at hact
    rw [integral_sub hLε_int hγ.2.2.2.1, ← integral_congr_ae hLγ_ae]
    exact sub_nonneg.mpr hact
  have hdom : ∀ (seq : ℕ → ℝ), (∀ n, |seq n| ≤ 1) → (∀ n, seq n ≠ 0) →
      Tendsto seq atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫ s in Ioc 0 τ, (seq n)⁻¹ *
        (L (γ s + seq n • (ψ s • e), deriv γ s + seq n • (deriv ψ s • e)) - L (γ s, deriv γ s)))
        atTop (𝓝 (∫ s in Ioc 0 τ,
          (ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ +
            deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ))) := by
    intro seq hseq_le hseq_ne hseq_lim
    set K := B₁ * (M_tot * ‖e‖)
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun n ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · exact aestronglyMeasurable_const.mul ((hLε_asm (seq n)).sub
        (hL.contDiff.continuous.comp_aestronglyMeasurable (hγ_m.prodMk hv_asm)))
    · filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hs
      have hsIcc := Ioc_subset_Icc_self hs
      let h : ℝ → ℝ := fun r ↦ L (γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
      have hhd : ∀ r : ℝ, HasDerivAt h (fderiv ℝ L
          (γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e)) (ψ s • e, deriv ψ s • e)) r :=
        fun r ↦ by
          have hp : HasDerivAt (fun r : ℝ ↦ (γ s + r • (ψ s • e),
              deriv γ s + r • (deriv ψ s • e))) (ψ s • e, deriv ψ s • e) r := by
            simpa only [one_smul] using
              ((((hasDerivAt_id' r).smul_const (ψ s • e)).const_add (γ s)).prodMk
                (((hasDerivAt_id' r).smul_const (deriv ψ s • e)).const_add (deriv γ s)))
          exact (hL.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r hp
      have hmvt : ‖h (seq n) - h 0‖ ≤ K * ‖seq n - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-1 : ℝ) 1)
          (fun r _ ↦ (hhd r).hasDerivWithinAt) (fun r hr ↦ by
            refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
              (hB₁ _ _ (hv_bound (abs_le.mpr hr) hsIcc hvs)).2.1 ?_ (norm_nonneg _) hB₁_nn)
            rw [Prod.norm_def, norm_smul, norm_smul]
            exact max_le
              (mul_le_mul_of_nonneg_right (((hMψ s hsIcc).trans (le_max_left _ _)).trans
                (le_add_of_nonneg_right (le_max_right _ _))) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (((hMψ' s hsIcc).trans (le_max_left _ _)).trans
                (le_add_of_nonneg_left (le_max_right _ _))) (norm_nonneg _)))
          (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ (abs_le.mp (hseq_le n))
      rw [show (seq n)⁻¹ * (h (seq n) - L (γ s, deriv γ s)) = (seq n)⁻¹ * (h (seq n) - h 0) by
          simp [h], norm_mul, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul,
        div_le_iff₀ (abs_pos.mpr (hseq_ne n))]
      simpa only [sub_zero, Real.norm_eq_abs] using hmvt
    · filter_upwards with s
      let h : ℝ → ℝ := fun r ↦ L (γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
      have hd0 : HasDerivAt h (ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ +
          deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ) 0 := by
        have hp : HasDerivAt (fun r : ℝ ↦ (γ s + r • (ψ s • e),
            deriv γ s + r • (deriv ψ s • e))) (ψ s • e, deriv ψ s • e) 0 := by
          simpa only [one_smul] using
            ((((hasDerivAt_id' (0 : ℝ)).smul_const (ψ s • e)).const_add (γ s)).prodMk
              (((hasDerivAt_id' (0 : ℝ)).smul_const (deriv ψ s • e)).const_add (deriv γ s)))
        have h0 := (hL.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hp
        simp only [zero_smul, add_zero] at h0
        exact h0.congr_deriv (by rw [fderiv_L_eq_inner_grad hL, inner_smul_right, inner_smul_right])
      exact ((hasDerivAt_iff_tendsto_slope.mp hd0).comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
        Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (hseq_ne n)⟩)).congr fun n ↦ by
          simp [h, Function.comp_apply, slope_def_field, div_eq_inv_mul]
  exact eq_zero_of_tendsto_inv_mul_nonneg (δ := 1) zero_lt_one hvar_nonneg
    fun seq hseq_le hseq_ne hseq_lim ↦ by
      simpa only [integral_const_mul] using hdom seq hseq_le hseq_ne hseq_lim

/-- Du Bois-Reymond integrated Euler–Lagrange equation for any AC minimizer with a.e. bounded
velocity on `(0, τ)`. -/
private lemma exists_const_gradV_eq_add_integral (hL : IsTonelliLagrangian L) {τ : ℝ}
    (hτ : 0 < τ) {x y : 𝔼 d} {γ : ℝ → 𝔼 d} (hγ : IsAdmissibleActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y)
    {V : ℝ} (hV : 0 ≤ V) (hv_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖deriv γ s‖ ≤ V) :
    ∃ p₀ : 𝔼 d, ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
      lagrangianGradV L (γ t, deriv γ t) = p₀ + ∫ s in (0 : ℝ)..t,
        lagrangianGradX L (γ s, deriv γ s) := by
  have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
  have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc 0 τ)) :=
    (hγ.1.continuousOn.mono
      (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hv_ae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ‖deriv γ s‖ ≤ V := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  obtain ⟨B₀, _, hB₀⟩ := hL.exists_c2_bounds_on_ball hV
  have hGx_cont : Continuous (lagrangianGradX L) :=
    (funext (lagrangianGradX_eq hL)).symm ▸
      (dualCompInl d).continuous.comp (hL.contDiff.continuous_fderiv (by norm_num))
  have hGv_cont : Continuous (lagrangianGradV L) :=
    (funext (lagrangianGradV_eq hL)).symm ▸
      (dualCompInr d).continuous.comp (hL.contDiff.continuous_fderiv (by norm_num))
  have hGx_int : IntegrableOn (fun s ↦ lagrangianGradX L (γ s, deriv γ s)) (Ioc 0 τ) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hGx_cont.comp_aestronglyMeasurable (hγ_m.prodMk hv_asm)) B₀ (by
        filter_upwards [hv_ae_Ioc] with s hs
        rw [lagrangianGradX_eq hL]; exact (norm_dualCompInl_le _).trans (hB₀ _ _ hs).2.1)
  have hGv_int : IntegrableOn (fun s ↦ lagrangianGradV L (γ s, deriv γ s)) (Ioc 0 τ) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (hGv_cont.comp_aestronglyMeasurable (hγ_m.prodMk hv_asm)) B₀ (by
        filter_upwards [hv_ae_Ioc] with s hs
        rw [lagrangianGradV_eq hL]; exact (norm_dualCompInr_le _).trans (hB₀ _ _ hs).2.1)
  have hGx_ii : IntervalIntegrable (fun s ↦ lagrangianGradX L (γ s, deriv γ s)) volume 0 τ :=
    ⟨hGx_int, by simp [Ioc_eq_empty_of_le hτ.le]⟩
  set F : ℝ → 𝔼 d := fun t ↦ ∫ s in (0 : ℝ)..t, lagrangianGradX L (γ s, deriv γ s)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 τ :=
    hGx_ii.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le hτ.le]; exact ⟨le_rfl, hτ.le⟩)
  have hF_cont : ContinuousOn F (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ.le] using hF_ac.continuousOn
  have hF_int : IntegrableOn F (Ioc 0 τ) volume :=
    hF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_loc : LocallyIntegrableOn (fun s ↦ lagrangianGradV L (γ s, deriv γ s) - F s) (Ioo 0 τ) :=
    ((hGv_int.sub hF_int).mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  obtain ⟨p₀, hp₀⟩ :=
    hF_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψ_supp ↦ by
    have hψ_out : ∀ s, s ∉ Ioo 0 τ → ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp h)
    have hψ'_out : ∀ s, s ∉ Ioo 0 τ → deriv ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp (tsupport_deriv_subset h))
    have hψ_c : Continuous ψ := hψ.continuous
    have hψ'_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hpair_int : Integrable
        (fun t ↦ deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t)) volume := by
      have h1 : IntegrableOn (fun t ↦ deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t))
          (Ioc 0 τ) volume :=
        (((hGv_int.sub hF_int).congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_smul
          hψ'_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
      refine ((integrable_indicator_iff measurableSet_Ioc).mpr h1).congr
        (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc 0 τ
      · simp [ht]
      · simp [ht, hψ'_out t fun h ↦ ht (Ioo_subset_Ioc_self h)]
    refine ext_inner_right ℝ fun e ↦ ?_
    rw [inner_zero_left]
    have hweak_zero := first_variation_eq_zero hL hτ hγ hmin hV hv_ae_Ioc hψ hψ_supp e
    have hFe_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪F t, e⟫_ℝ) 0 τ :=
      ((InnerProductSpace.toDual ℝ (𝔼 d) e).lipschitzWith.comp_absolutelyContinuousOnInterval
        hF_ac).congr (fun t _ ↦ by simp [real_inner_comm])
    have hGxe_int : IntegrableOn (fun s ↦ ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume :=
      ((InnerProductSpace.toDual ℝ (𝔼 d) e).integrable_comp hGx_int).congr
        (Eventually.of_forall fun s ↦ by simp [real_inner_comm])
    have hFe_deriv : ∀ᵐ t, t ∈ uIoc 0 τ →
        HasDerivAt (fun s ↦ ⟪F s, e⟫_ℝ) ⟪lagrangianGradX L (γ t, deriv γ t), e⟫_ℝ t := by
      have hloc : LocallyIntegrable (Set.indicator (Ioc 0 τ)
          fun s ↦ ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ) volume :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr hGxe_int).locallyIntegrable
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc,
        show ∀ᵐ t ∂volume, t ≠ τ by simp [ae_iff]] with t ht hne hmem
      rw [uIoc_of_le hτ.le] at hmem
      have ht_Ioo : t ∈ Ioo 0 τ := ⟨hmem.1, hmem.2.lt_of_ne hne⟩
      have hhd := ht 0
      rw [Set.indicator_of_mem hmem] at hhd
      refine hhd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hcomm := (InnerProductSpace.toDual ℝ (𝔼 d) e).intervalIntegral_comp_comm
        (hGx_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hτ.le]; exact Ioo_subset_Icc_self hs)))
      have hsub : Ioc 0 s ⊆ Ioc 0 τ := Ioc_subset_Ioc_right hs.2.le
      rw [intervalIntegral.integral_of_le hs.1.le,
        setIntegral_congr_fun measurableSet_Ioc (fun r hr ↦ Set.indicator_of_mem (hsub hr) _),
        ← intervalIntegral.integral_of_le hs.1.le]
      simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm e] using hcomm.symm
    have hψ_real_ac : AbsolutelyContinuousOnInterval ψ 0 τ :=
      hψ_c.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt)
        (hψ'_c.intervalIntegrable 0 τ)
    have hibp := hψ_real_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hFe_ac
      (Eventually.of_forall fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt) hFe_deriv
    rw [hψ_out τ (by simp), hψ_out 0 (by simp), zero_mul, zero_mul, sub_zero, zero_sub,
      intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le] at hibp
    have hterm1 : IntegrableOn (fun s ↦ ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume :=
      ((hGxe_int.congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_mul
        hψ_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hGve_int : IntegrableOn (fun s ↦ ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume :=
      ((InnerProductSpace.toDual ℝ (𝔼 d) e).integrable_comp hGv_int).congr
        (Eventually.of_forall fun s ↦ by simp [real_inner_comm])
    have hterm2 : IntegrableOn (fun s ↦ deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume :=
      ((hGve_int.congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_mul
        hψ'_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hFe_int : IntegrableOn (fun s ↦ deriv ψ s * ⟪F s, e⟫_ℝ) (Ioc 0 τ) volume :=
      (hψ'_c.continuousOn.mul (hF_cont.inner continuousOn_const)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hIoc_zero : (∫ s in Ioc 0 τ,
        deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s) - F s, e⟫_ℝ) = 0 := by
      rw [integral_add hterm1 hterm2] at hweak_zero
      rw [show (fun s ↦ deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s) - F s, e⟫_ℝ) =
          fun s ↦ deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ - deriv ψ s * ⟪F s, e⟫_ℝ
        from funext fun s ↦ by rw [inner_sub_left, mul_sub], integral_sub hterm2 hFe_int]
      linarith
    have hcomm := (InnerProductSpace.toDual ℝ (𝔼 d) e).integral_comp_comm hpair_int
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ (𝔼 d) e)
      (∫ t, deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t)) = 0
    rw [← hcomm, show (fun t ↦ (InnerProductSpace.toDual ℝ (𝔼 d) e)
        (deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t))) =
        fun t ↦ deriv ψ t * ⟪lagrangianGradV L (γ t, deriv γ t) - F t, e⟫_ℝ from
      funext fun t ↦ by simp [real_inner_comm],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [hψ'_out t fun h ↦ ht (Ioo_subset_Ioc_self h)], hIoc_zero]
  refine ⟨p₀, ?_⟩
  filter_upwards [hp₀] with t ht
  exact eq_add_of_sub_eq ht

/-- Core Tonelli–Weierstrass `C²` regularity, Euler–Lagrange equation, exact energy conservation,
and uniform a priori `C²` bounds for every AC minimizer on `[0, τ]` with `‖y - x‖ ≤ τ * R`. -/
private lemma apriori_c2_and_eulerLagrange (hL : IsTonelliLagrangian L) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 < τ → ∀ {x y : 𝔼 d}, ‖y - x‖ ≤ τ * R →
      ∀ {γ : ℝ → 𝔼 d}, IsAdmissibleActionCurve L τ x y γ →
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y →
        ContDiffOn ℝ 2 γ (Icc 0 τ) ∧
        (∀ t ∈ Icc 0 τ,
          HasDerivWithinAt (fun s ↦ lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s))
            (lagrangianGradX L (γ t, derivWithin γ (Icc 0 τ) t)) (Icc 0 τ) t) ∧
        (∃ E : ℝ, ∀ t ∈ Icc 0 τ, lagrangianEnergy L (γ t, derivWithin γ (Icc 0 τ) t) = E) ∧
        (∀ t ∈ Icc 0 τ, ‖derivWithin γ (Icc 0 τ) t‖ ≤ C ∧
          ‖derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t‖ ≤ C) := by
  have hH := hL.isTonelliHamiltonian_fenchelLagrangian
  obtain ⟨B_R, _, hB_R⟩ := hL.exists_c2_bounds_on_ball hR.le
  obtain ⟨C_lin, hC_lin⟩ := hL.exists_linear_lower_bound 1
  set V₁ : ℝ := max (B_R + C_lin + 1) 1
  have hV₁_pos : 0 < V₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hL.exists_c2_bounds_on_ball hV₁_pos.le
  set E_max : ℝ := B₁ * V₁ + B₁
  obtain ⟨C_H, hC_H⟩ := hH.exists_linear_lower_bound 1
  set P_max : ℝ := max (E_max + C_H) 0
  obtain ⟨B_H, hB_H_nn, hB_H⟩ := hH.exists_c2_bounds_on_ball (le_max_right _ _ : 0 ≤ P_max)
  obtain ⟨B_L, _, hB_L⟩ := hL.exists_c2_bounds_on_ball hB_H_nn
  set A_max : ℝ := B_H * max B_H B_L
  set C : ℝ := max (max B_H A_max) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {τ} hτ {x y} hxy {γ} hγ hmin ↦ ?_⟩
  -- Step 1: average velocity bound via linear segment comparison.
  have hact_ub : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) ≤ τ * B_R := by
    have hseg := hmin.symm ▸ hL.minimalAction_le_integral_of_isAdmissibleActionCurve hτ
      (hL.isAdmissibleActionCurve_segment hτ x y)
    have hvel_le : ‖τ⁻¹ • (y - x)‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
      exact (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hτ.le)).trans_eq (by field_simp [hτ.ne'])
    have hderiv_seg : ∀ t : ℝ, deriv (fun s : ℝ ↦ x + (s / τ) • (y - x)) t = τ⁻¹ • (y - x) :=
      fun t ↦ by
        simpa only [one_div] using
          ((((hasDerivAt_id' t).div_const τ).smul_const (y - x)).const_add x).deriv
    have hconst : (∫ _ in (0 : ℝ)..τ, B_R) = τ * B_R := by simp
    refine hseg.trans (hconst ▸ intervalIntegral.integral_mono_on hτ.le
      (hL.isAdmissibleActionCurve_segment hτ x y).2.2.2 intervalIntegrable_const fun t _ ↦ ?_)
    rw [hderiv_seg t]; exact (le_abs_self _).trans (hB_R _ _ hvel_le).1
  have hnorm_deriv_ii := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).norm
  have havg_vel : (∫ t in (0 : ℝ)..τ, ‖deriv γ t‖) ≤ τ * (B_R + C_lin) := by
    have hlb := intervalIntegral.integral_mono_on hτ.le
      (hnorm_deriv_ii.sub intervalIntegrable_const)
      hγ.2.2.2 fun t _ ↦ by simpa only [one_mul] using hC_lin (γ t) (deriv γ t)
    rw [intervalIntegral.integral_sub hnorm_deriv_ii intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlb
    linarith
  -- Step 2: Erdmann's theorem + low-velocity point bounds energy, momentum, and velocity a.e.
  obtain ⟨c, hc_ae⟩ := hL.exists_ae_lagrangianEnergy_eq_const hτ hγ hmin
  have hex_s0 : ∃ s₀ ∈ Ioo 0 τ, ‖deriv γ s₀‖ ≤ V₁ ∧ lagrangianEnergy L (γ s₀, deriv γ s₀) = c := by
    by_contra hall; push Not at hall
    have hgt_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), V₁ ≤ ‖deriv γ s‖ := by
      have hc_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), lagrangianEnergy L (γ s, deriv γ s) = c := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [hc_Ioc, ae_restrict_of_ae (show ∀ᵐ s ∂volume, s ≠ τ by simp [ae_iff]),
        ae_restrict_mem measurableSet_Ioc] with s hcs hne hsIoc
      by_contra hle; push Not at hle
      exact hall s ⟨hsIoc.1, hsIoc.2.lt_of_ne hne⟩ hle.le hcs
    have hV1_le : τ * V₁ ≤ ∫ t in (0 : ℝ)..τ, ‖deriv γ t‖ := by
      have hconst : (∫ _ in (0 : ℝ)..τ, V₁) = τ * V₁ := by simp
      rw [← hconst, intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le]
      exact integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hnorm_deriv_ii.1 hgt_ae
    have : B_R + C_lin + 1 ≤ V₁ := le_max_left _ _
    nlinarith
  obtain ⟨s₀, _, hs₀_v, hs₀_E⟩ := hex_s0
  have hc_le : c ≤ E_max :=
    hs₀_E ▸ (le_abs_self _).trans (abs_lagrangianEnergy_le hL hB₁_nn hB₁ hs₀_v)
  have hp_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖lagrangianGradV L (γ s, deriv γ s)‖ ≤ P_max := by
    filter_upwards [hc_ae] with s hs
    have hlin := hC_H (γ s) (lagrangianGradV L (γ s, deriv γ s))
    rw [one_mul, fenchelLagrangian_gradV_eq_energy hL, hs] at hlin
    exact (show ‖lagrangianGradV L (γ s, deriv γ s)‖ ≤ E_max + C_H by linarith).trans
      (le_max_left _ _)
  have hv_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖deriv γ s‖ ≤ B_H := by
    filter_upwards [hp_ae] with s hs
    have hinv : legendreMomentum L (γ s, lagrangianGradV L (γ s, deriv γ s)) = deriv γ s := by
      rw [legendreMomentum_apply, lagrangianGradV]
      exact legendreInv_gradient (hL.isLocallyUniformlyConvex_fiber (γ s)) (deriv γ s)
    rw [← hinv]; exact (norm_legendreMomentum_and_fderiv_le hL _).1.trans (hB_H _ _ hs).2.1
  -- Step 3: Du Bois-Reymond bootstrap to `C²` + Euler–Lagrange + energy conservation + `C²` bounds.
  obtain ⟨p₀, hp₀_ae⟩ := exists_const_gradV_eq_add_integral hL hτ hγ hmin hB_H_nn hv_ae
  have hGx_cont : Continuous (lagrangianGradX L) :=
    (funext (lagrangianGradX_eq hL)).symm ▸
      (dualCompInl d).continuous.comp (hL.contDiff.continuous_fderiv (by norm_num))
  have hGx_ii : IntervalIntegrable (fun s ↦ lagrangianGradX L (γ s, deriv γ s)) volume 0 τ := by
    have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
    have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc 0 τ)) :=
      (hγ.1.continuousOn.mono (by
        rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    have hv_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ‖deriv γ s‖ ≤ B_H := by
      rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ⟨IntegrableOn.of_bound measure_Ioc_lt_top
      (hGx_cont.comp_aestronglyMeasurable (hγ_m.prodMk hv_asm)) B_L ?_,
      by simp [Ioc_eq_empty_of_le hτ.le]⟩
    filter_upwards [hv_Ioc] with s hs
    rw [lagrangianGradX_eq hL]; exact (norm_dualCompInl_le _).trans (hB_L _ _ hs).2.1
  let p : ℝ → 𝔼 d := fun t ↦ p₀ + ∫ s in (0 : ℝ)..t, lagrangianGradX L (γ s, deriv γ s)
  let v : ℝ → 𝔼 d := fun t ↦ legendreMomentum L (γ t, p t)
  have hγ_cont : ContinuousOn γ (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ.le] using hγ.1.continuousOn
  have hp_cont : ContinuousOn p (Icc 0 τ) :=
    continuousOn_const.add (by
      simpa only [uIcc_of_le hτ.le] using
        (hGx_ii.absolutelyContinuousOnInterval_intervalIntegral'
          (by rw [uIcc_of_le hτ.le]; exact ⟨le_rfl, hτ.le⟩)).continuousOn)
  have hlm_cd : ContDiff ℝ 1 (legendreMomentum L) :=
    contDiff_legendreMomentum hL.contDiff fun x ↦
      ⟨hL.isLocallyUniformlyConvex_fiber x, hL.isSuperlinear_fiber x⟩
  have hv_cont : ContinuousOn v (Icc 0 τ) :=
    hlm_cd.continuous.comp_continuousOn (hγ_cont.prodMk hp_cont)
  have hp_norm_Icc : ∀ t ∈ Icc 0 τ, ‖p t‖ ≤ P_max :=
    forall_Icc_le_of_continuousOn_of_ae_Ioo_le hτ hp_cont.norm (by
      filter_upwards [hp_ae, hp₀_ae] with s h1 h2; dsimp only [p]; rwa [← h2])
  have hv_norm_Icc : ∀ t ∈ Icc 0 τ, ‖v t‖ ≤ B_H := fun t ht ↦
    (norm_legendreMomentum_and_fderiv_le hL _).1.trans (hB_H _ _ (hp_norm_Icc t ht)).2.1
  have hv_eq_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), deriv γ s = v s := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hp₀_ae] with s hs
    dsimp only [v, p]; rw [← hs, legendreMomentum_apply, lagrangianGradV,
      legendreInv_gradient (hL.isLocallyUniformlyConvex_fiber (γ s))]
  have hγ_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt γ (v t) (Icc 0 τ) t :=
    hasDerivWithinAt_of_eq_add_integral hτ hv_cont fun t ht ↦ by
      have hsub := (hγ.1.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right ht.2)
        ).integral_deriv_eq_sub_of_finiteDimensional
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv_eq_Ioc),
        ← intervalIntegral.integral_of_le ht.1] at hsub
      exact eq_add_of_sub_eq' hsub.symm
  have hγ_dw : ∀ t ∈ Icc 0 τ, derivWithin γ (Icc 0 τ) t = v t := fun t ht ↦
    (hγ_deriv t ht).derivWithin (uniqueDiffOn_Icc hτ t ht)
  have hGx_v_cont : ContinuousOn (fun s ↦ lagrangianGradX L (γ s, v s)) (Icc 0 τ) :=
    hGx_cont.comp_continuousOn (hγ_cont.prodMk hv_cont)
  have hp_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt p (lagrangianGradX L (γ t, v t)) (Icc 0 τ) t :=
    hasDerivWithinAt_of_eq_add_integral hτ hGx_v_cont fun t ht ↦ by
      dsimp only [p]; congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv_eq_Ioc]
        with s hs; rw [hs]
  let a : ℝ → 𝔼 d := fun t ↦
    fderiv ℝ (legendreMomentum L) (γ t, p t) (v t, lagrangianGradX L (γ t, v t))
  have hv_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt v (a t) (Icc 0 τ) t := fun t ht ↦ by
    simpa only [Function.comp_def] using
      (hlm_cd.differentiable (by norm_num) (γ t, p t)).hasFDerivAt.comp_hasDerivWithinAt t
        ((hγ_deriv t ht).prodMk (hp_deriv t ht))
  have hv_dw : ∀ t ∈ Icc 0 τ, derivWithin v (Icc 0 τ) t = a t := fun t ht ↦
    (hv_deriv t ht).derivWithin (uniqueDiffOn_Icc hτ t ht)
  have ha_cont : ContinuousOn a (Icc 0 τ) :=
    ((hlm_cd.continuous_fderiv (by norm_num)).comp_continuousOn (hγ_cont.prodMk hp_cont)).clm_apply
      (hv_cont.prodMk hGx_v_cont)
  have hv_cd1 : ContDiffOn ℝ 1 v (Icc 0 τ) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hτ)]
    exact ⟨fun t ht ↦ (hv_deriv t ht).differentiableWithinAt, ha_cont.congr hv_dw⟩
  have hγ_cd2 : ContDiffOn ℝ 2 γ (Icc 0 τ) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ)]
    exact ⟨fun t ht ↦ (hγ_deriv t ht).differentiableWithinAt, by simp, hv_cd1.congr hγ_dw⟩
  have hpeq : ∀ s ∈ Icc 0 τ, lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s) = p s :=
    fun s hs ↦ by
      rw [hγ_dw s hs, lagrangianGradV]
      exact gradient_legendreInv (hL.isLocallyUniformlyConvex_fiber (γ s))
        (hL.isSuperlinear_fiber (γ s)) (p s)
  have hEL : ∀ t ∈ Icc 0 τ,
      HasDerivWithinAt (fun s ↦ lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s))
        (lagrangianGradX L (γ t, derivWithin γ (Icc 0 τ) t)) (Icc 0 τ) t := fun t ht ↦ by
    rw [hγ_dw t ht]; exact (hp_deriv t ht).congr hpeq (hpeq t ht)
  have hE_cons : ∃ E : ℝ, ∀ t ∈ Icc 0 τ,
      lagrangianEnergy L (γ t, derivWithin γ (Icc 0 τ) t) = E := by
    refine ⟨c, fun t ht ↦ ?_⟩
    have hH_cont : ContinuousOn (fun s ↦ fenchelLagrangian L (γ s, p s)) (Icc 0 τ) :=
      hH.contDiff.continuous.comp_continuousOn (hγ_cont.prodMk hp_cont)
    have hH_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), fenchelLagrangian L (γ s, p s) = c := by
      filter_upwards [hc_ae, hp₀_ae] with s h1 h2
      dsimp only [p]; rw [← h2, fenchelLagrangian_gradV_eq_energy hL, h1]
    have hle : fenchelLagrangian L (γ t, p t) ≤ c :=
      forall_Icc_le_of_continuousOn_of_ae_Ioo_le (C := c) hτ hH_cont
        (by filter_upwards [hH_ae] with s hs; exact hs.le) t ht
    have hge : -fenchelLagrangian L (γ t, p t) ≤ -c :=
      forall_Icc_le_of_continuousOn_of_ae_Ioo_le (C := -c) hτ hH_cont.neg
        (by filter_upwards [hH_ae] with s hs; change -fenchelLagrangian L (γ s, p s) ≤ -c; linarith)
        t ht
    rw [← fenchelLagrangian_gradV_eq_energy hL, hpeq t ht]; linarith
  have hbounds : ∀ t ∈ Icc 0 τ, ‖derivWithin γ (Icc 0 τ) t‖ ≤ C ∧
      ‖derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t‖ ≤ C := fun t ht ↦ by
    have h1 : ‖derivWithin γ (Icc 0 τ) t‖ ≤ B_H := by rw [hγ_dw t ht]; exact hv_norm_Icc t ht
    have h2 : derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t = a t :=
      (derivWithin_congr hγ_dw (hγ_dw t ht)).trans (hv_dw t ht)
    have hGx_le : ‖lagrangianGradX L (γ t, v t)‖ ≤ B_L := by
      rw [lagrangianGradX_eq hL]
      exact (norm_dualCompInl_le _).trans (hB_L _ _ (hv_norm_Icc t ht)).2.1
    have ha_le : ‖a t‖ ≤ A_max :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        ((norm_legendreMomentum_and_fderiv_le hL _).2.trans (hB_H _ _ (hp_norm_Icc t ht)).2.2)
        (by rw [Prod.norm_def]; exact max_le_max (hv_norm_Icc t ht) hGx_le)
        (norm_nonneg _) hB_H_nn)
    exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
      h2.symm ▸ ha_le.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  exact ⟨hγ_cd2, hEL, hE_cons, hbounds⟩

/-- **Tonelli–Weierstrass `C²` regularity**: every absolutely continuous action minimizer of a
periodic `C²` Tonelli Lagrangian on `[0, τ]` (`τ > 0`) is `C²` on `[0, τ]`. -/
theorem IsTonelliLagrangian.contDiffOn_two_of_isMinimizer (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) {x y : 𝔼 d} {γ : ℝ → 𝔼 d}
    (hγ : IsAdmissibleActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y) :
    ContDiffOn ℝ 2 γ (Icc 0 τ) := by
  obtain ⟨_, _, hcore⟩ := apriori_c2_and_eulerLagrange hL (by positivity : 0 < τ⁻¹ * ‖y - x‖ + 1)
  have hxy : ‖y - x‖ ≤ τ * (τ⁻¹ * ‖y - x‖ + 1) := by
    have : τ * (τ⁻¹ * ‖y - x‖ + 1) = ‖y - x‖ + τ := by field_simp [hτ.ne']
    linarith
  exact (hcore hτ hxy hγ hmin).1

/-- **Euler–Lagrange equation and exact energy conservation**: every absolutely continuous action
minimizer of a periodic `C²` Tonelli Lagrangian on `[0, τ]` (`τ > 0`) satisfies the classical
Euler–Lagrange equation on `[0, τ]` (and with two-sided derivatives on `(0, τ)`) and has constant
Lagrangian energy along `[0, τ]`. -/
theorem IsTonelliLagrangian.eulerLagrange_of_isMinimizer (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) {x y : 𝔼 d} {γ : ℝ → 𝔼 d}
    (hγ : IsAdmissibleActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y) :
    (∀ t ∈ Icc 0 τ,
      HasDerivWithinAt (fun s ↦ gradient (fun v ↦ L (γ s, v)) (derivWithin γ (Icc 0 τ) s))
        (gradient (fun q ↦ L (q, derivWithin γ (Icc 0 τ) t)) (γ t)) (Icc 0 τ) t) ∧
    (∀ t ∈ Ioo 0 τ,
      HasDerivAt (fun s ↦ gradient (fun v ↦ L (γ s, v)) (deriv γ s))
        (gradient (fun q ↦ L (q, deriv γ t)) (γ t)) t) ∧
    (∃ E : ℝ, ∀ t ∈ Icc 0 τ, lagrangianEnergy L (γ t, derivWithin γ (Icc 0 τ) t) = E) := by
  obtain ⟨_, _, hcore⟩ := apriori_c2_and_eulerLagrange hL (by positivity : 0 < τ⁻¹ * ‖y - x‖ + 1)
  have hxy : ‖y - x‖ ≤ τ * (τ⁻¹ * ‖y - x‖ + 1) := by
    have : τ * (τ⁻¹ * ‖y - x‖ + 1) = ‖y - x‖ + τ := by field_simp [hτ.ne']
    linarith
  obtain ⟨_, hEL, hE, _⟩ := hcore hτ hxy hγ hmin
  refine ⟨hEL, fun t ht ↦ ?_, hE⟩
  have hnhds : Icc 0 τ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hhd := (hEL t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
  rw [derivWithin_of_mem_nhds hnhds] at hhd
  refine hhd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]; rfl

/-- **A priori `C²` velocity and acceleration bounds**: for every `R > 0`, there exists `C > 0` such
that for every `τ > 0`, `x, y` with `‖y - x‖ ≤ τ * R`, and every absolutely continuous action
minimizer `γ` on `[0, τ]`, `γ` is `C²` on `[0, τ]` and satisfies uniform velocity and acceleration
bounds `≤ C` on `[0, τ]` (and with two-sided derivatives on `(0, τ)`). -/
theorem IsTonelliLagrangian.exists_apriori_c2_bound (hL : IsTonelliLagrangian L)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {τ : ℝ}, 0 < τ → ∀ {x y : 𝔼 d}, ‖y - x‖ ≤ τ * R →
      ∀ {γ : ℝ → 𝔼 d}, IsAdmissibleActionCurve L τ x y γ →
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y →
        ContDiffOn ℝ 2 γ (Icc 0 τ) ∧
        (∀ t ∈ Icc 0 τ, ‖derivWithin γ (Icc 0 τ) t‖ ≤ C ∧
          ‖derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t‖ ≤ C) ∧
        (∀ t ∈ Ioo 0 τ, ‖deriv γ t‖ ≤ C ∧ ‖deriv (deriv γ) t‖ ≤ C) := by
  obtain ⟨C, hC, hcore⟩ := apriori_c2_and_eulerLagrange hL hR
  refine ⟨C, hC, fun {τ} hτ {x y} hxy {γ} hγ hmin ↦ ?_⟩
  obtain ⟨hcd, _, _, hb⟩ := hcore hτ hxy hγ hmin
  refine ⟨hcd, hb, fun t ht ↦ ?_⟩
  have hnhds : Icc 0 τ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h1 : deriv γ t = derivWithin γ (Icc 0 τ) t := (derivWithin_of_mem_nhds hnhds).symm
  have h2 : deriv (deriv γ) t = derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t := by
    rw [← derivWithin_of_mem_nhds hnhds]
    exact Filter.EventuallyEq.derivWithin_eq (by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
      exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm) h1
  rw [h1, h2]; exact hb t (Ioo_subset_Icc_self ht)

/-- **Existence of a `C²` action minimizer**: for every `τ > 0` and endpoints `x, y`, there exists
an admissible `C²` curve on `[0, τ]` attaining `minimalAction L τ x y`. -/
theorem IsTonelliLagrangian.exists_c2_minimizer (hL : IsTonelliLagrangian L)
    {τ : ℝ} (hτ : 0 < τ) (x y : 𝔼 d) :
    ∃ γ : ℝ → 𝔼 d, IsAdmissibleActionCurve L τ x y γ ∧ ContDiffOn ℝ 2 γ (Icc 0 τ) ∧
      (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = minimalAction L τ x y := by
  obtain ⟨γ, hγ, hmin⟩ := hL.exists_isAdmissibleActionCurve_eq_minimalAction hτ x y
  exact ⟨γ, hγ, hL.contDiffOn_two_of_isMinimizer hτ hγ hmin, hmin⟩

/-! ### Admissibility of piecewise-`C¹` curves -/

/-- Every piecewise-`C¹` curve on `[0, τ]` is an admissible action curve for a Tonelli
Lagrangian `L`. -/
theorem isAdmissibleActionCurve_of_isPiecewiseC1On (hL : IsTonelliLagrangian L)
    {τ : ℝ} {γ : ℝ → 𝔼 d} (hγ : TauCeti.IsPiecewiseC1On γ 0 τ) :
    IsAdmissibleActionCurve L τ (γ 0) (γ τ) γ := by
  obtain ⟨P, hP, hd⟩ := hγ.exists_countable_differentiableAt
  exact ⟨hγ.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hP
    (fun s hs ↦ (hd s hs).hasDerivAt) hγ.intervalIntegrable_deriv, rfl, rfl,
    intervalIntegrable_lagrangian_of_isPiecewiseC1On hL.contDiff.continuous hγ⟩

end TonelliRegularity

end Dynamics
