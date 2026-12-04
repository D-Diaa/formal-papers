module

public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.CoerciveTonelli

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Min-Plus Convolution and Erdmann Energy Conservation for Coercive Tonelli Lagrangians

This module establishes the dynamic programming (min-plus convolution) identity and Erdmann's
almost-everywhere energy conservation theorem for coercive `C²` Tonelli Lagrangians
(`Dynamics.IsCoerciveTonelliLagrangian`) on finite-dimensional real inner product spaces `E`
without spatial periodicity, under standard Lean axioms:

- Min-plus convolution (dynamic programming) and attainment for `Dynamics.coerciveMinimalAction`
  (`coerciveMinimalAction_add`, `exists_coerciveMinimalAction_add_eq`).
- Erdmann energy conservation along absolutely continuous action minimizers via bi-Lipschitz
  time reparameterizations (`exists_ae_lagrangianEnergy_eq_const`).

## Main declarations

- `Dynamics.IsCoerciveTonelliLagrangian.coerciveMinimalAction_add`,
  `Dynamics.IsCoerciveTonelliLagrangian.exists_coerciveMinimalAction_add_eq`
- `Dynamics.IsCoerciveTonelliLagrangian.exists_ae_lagrangianEnergy_eq_const`
-/

public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Concatenation and min-plus convolution of `coerciveMinimalAction` -/

section MinPlusConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E × E → ℝ}

private lemma isCoerciveActionCurve_concat {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x z y : E} {γ₁ γ₂ : ℝ → E}
    (hγ₁ : IsCoerciveActionCurve L τ x z γ₁) (hγ₂ : IsCoerciveActionCurve L σ z y γ₂) :
    let γ : ℝ → E := fun t ↦ if t ≤ τ then γ₁ t else γ₂ (t - τ)
    IsCoerciveActionCurve L (τ + σ) x y γ ∧
      (∫ t in (0 : ℝ)..(τ + σ), L (γ t, deriv γ t)) =
        (∫ t in (0 : ℝ)..τ, L (γ₁ t, deriv γ₁ t)) +
          (∫ t in (0 : ℝ)..σ, L (γ₂ t, deriv γ₂ t)) := by
  intro γ
  let v : ℝ → E := fun t ↦ if t ≤ τ then deriv γ₁ t else deriv γ₂ (t - τ)
  have hv1 : IntervalIntegrable v volume 0 τ :=
    hγ₁.1.intervalIntegrable_deriv_of_finiteDimensional.congr_ae <|
      (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le hτ.le] at ht; simp [v, ht.2]
  have hv2_raw : IntervalIntegrable (fun t ↦ deriv γ₂ (t - τ)) volume τ (τ + σ) := by
    simpa only [zero_add, add_comm σ τ] using
      hγ₂.1.intervalIntegrable_deriv_of_finiteDimensional.comp_sub_right τ
  have hv2 : IntervalIntegrable v volume τ (τ + σ) :=
    hv2_raw.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun t ht ↦
      by rw [uIoc_of_le (by linarith)] at ht; simp [v, not_le.mpr ht.1]
  have hγ_int : ∀ t ∈ Icc (0 : ℝ) (τ + σ), γ t = x + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
    by_cases hle : t ≤ τ
    · have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 τ := by
        rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right hle
      rw [intervalIntegral.integral_congr_ae (g := deriv γ₁) (Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le ht.1] at hs; simp [v, hs.2.trans hle]),
        (hγ₁.1.mono hsub).integral_deriv_eq_sub_of_finiteDimensional, hγ₁.2.1]; simp [γ, hle]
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
      ((hv1.trans hv2).absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩))).congr fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht; exact (hγ_int t ht).symm
  have hae1 : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ → L (γ t, deriv γ t) = L (γ₁ t, deriv γ₁ t) := by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff]] with t ht hmem
    rw [uIoc_of_le hτ.le] at hmem; have hlt := lt_of_le_of_ne hmem.2 ht
    have hd : deriv γ t = deriv γ₁ t := Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by simp [γ, le_of_lt hs]
    rw [hd]; simp [γ, hlt.le]
  have hae2 : ∀ᵐ t ∂volume, t ∈ uIoc τ (τ + σ) →
      L (γ t, deriv γ t) = L (γ₂ (t - τ), deriv γ₂ (t - τ)) := by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ τ + σ by simp [ae_iff]] with t ht hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have hd : deriv γ t = deriv γ₂ (t - τ) := by
      have heq : γ =ᶠ[𝓝 t] fun s ↦ γ₂ (s - τ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hmem.1) fun s hs ↦ by simp [γ, not_le.mpr hs]
      rw [heq.deriv_eq, deriv_comp_sub_const]
    rw [hd]; simp [γ, not_le.mpr hmem.1]
  have hL1 : IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume 0 τ :=
    hγ₁.2.2.2.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <| by
      filter_upwards [hae1] with t ht hm; exact (ht hm).symm
  have hL2_raw :
      IntervalIntegrable (fun t ↦ L (γ₂ (t - τ), deriv γ₂ (t - τ))) volume τ (τ + σ) := by
    simpa only [zero_add, add_comm σ τ] using hγ₂.2.2.2.comp_sub_right τ
  have hL2 : IntervalIntegrable (fun t ↦ L (γ t, deriv γ t)) volume τ (τ + σ) :=
    hL2_raw.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <| by
      filter_upwards [hae2] with t ht hm; exact (ht hm).symm
  refine ⟨⟨hγ_ac, by simp [γ, hτ.le, hγ₁.2.1],
    by simp [γ, show ¬ τ + σ ≤ τ by linarith, hγ₂.2.2.1], hL1.trans hL2⟩, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hL1 hL2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_comp_sub_right (fun r ↦ L (γ₂ r, deriv γ₂ r)) τ, sub_self,
    add_sub_cancel_left]

private lemma isCoerciveActionCurve_split {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x y : E} {γ : ℝ → E} (hγ : IsCoerciveActionCurve L (τ + σ) x y γ) :
    IsCoerciveActionCurve L τ x (γ τ) γ ∧
      IsCoerciveActionCurve L σ (γ τ) y (fun t ↦ γ (t + τ)) ∧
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

/-- **Min-plus convolution property** for `Dynamics.coerciveMinimalAction`:
`A_L(τ + σ, x, y) = inf_z (A_L(τ, x, z) + A_L(σ, z, y))` for all `τ, σ > 0`. -/
theorem IsCoerciveTonelliLagrangian.coerciveMinimalAction_add
    (hL : IsCoerciveTonelliLagrangian L) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x y : E) :
    coerciveMinimalAction L (τ + σ) x y =
      ⨅ z : E, (coerciveMinimalAction L τ x z + coerciveMinimalAction L σ z y) := by
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  have hbdd : BddBelow (Set.range fun z : E ↦
      coerciveMinimalAction L τ x z + coerciveMinimalAction L σ z y) :=
    ⟨(τ + σ) * m₀, by rintro _ ⟨z, rfl⟩; linarith [hL.mul_le_coerciveMinimalAction hτ hm₀ x z,
      hL.mul_le_coerciveMinimalAction hσ hm₀ z y]⟩
  refine le_antisymm (le_ciInf fun z ↦ ?_) ?_
  · obtain ⟨γ₁, hγ₁, hmin₁⟩ := hL.exists_isCoerciveActionCurve_eq_coerciveMinimalAction hτ x z
    obtain ⟨γ₂, hγ₂, hmin₂⟩ := hL.exists_isCoerciveActionCurve_eq_coerciveMinimalAction hσ z y
    obtain ⟨hγ, hact⟩ := isCoerciveActionCurve_concat hτ hσ hγ₁ hγ₂
    linarith [hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve (by linarith) hγ]
  · obtain ⟨γ, hγ, hmin⟩ :=
      hL.exists_isCoerciveActionCurve_eq_coerciveMinimalAction (by linarith : 0 < τ + σ) x y
    obtain ⟨hγ1, hγ2, hact⟩ := isCoerciveActionCurve_split hτ hσ hγ
    refine (ciInf_le hbdd (γ τ)).trans ?_
    linarith [hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ hγ1,
      hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hσ hγ2]

/-- **Attainment of min-plus convolution**: for all `τ, σ > 0` and `x, y : E`, there exists
`z : E` with `coerciveMinimalAction L (τ + σ) x y = coerciveMinimalAction L τ x z +
coerciveMinimalAction L σ z y`. -/
theorem IsCoerciveTonelliLagrangian.exists_coerciveMinimalAction_add_eq
    (hL : IsCoerciveTonelliLagrangian L) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x y : E) :
    ∃ z : E, coerciveMinimalAction L (τ + σ) x y =
      coerciveMinimalAction L τ x z + coerciveMinimalAction L σ z y := by
  obtain ⟨γ, hγ, hmin⟩ :=
    hL.exists_isCoerciveActionCurve_eq_coerciveMinimalAction (by linarith : 0 < τ + σ) x y
  obtain ⟨hγ1, hγ2, hact⟩ := isCoerciveActionCurve_split hτ hσ hγ
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  have hbdd : BddBelow (Set.range fun z : E ↦
      coerciveMinimalAction L τ x z + coerciveMinimalAction L σ z y) :=
    ⟨(τ + σ) * m₀, by rintro _ ⟨z, rfl⟩; linarith [hL.mul_le_coerciveMinimalAction hτ hm₀ x z,
      hL.mul_le_coerciveMinimalAction hσ hm₀ z y]⟩
  refine ⟨γ τ, le_antisymm (by
    rw [hL.coerciveMinimalAction_add hτ hσ x y]; exact ciInf_le hbdd (γ τ)) ?_⟩
  linarith [hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ hγ1,
    hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hσ hγ2]

end MinPlusConvolution

/-! ### Erdmann energy conservation along AC minimizers -/

section ReparameterizationHelpers

private lemma eq_zero_of_tendsto_inv_mul_nonneg {f : ℝ → ℝ} {δ L₀ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ ε, |ε| ≤ δ → 0 ≤ f ε)
    (htend : ∀ seq : ℕ → ℝ, (∀ n, |seq n| ≤ δ) → (∀ n, seq n ≠ 0) →
      Tendsto seq atTop (𝓝 0) → Tendsto (fun n ↦ (seq n)⁻¹ * f (seq n)) atTop (𝓝 L₀)) :
    L₀ = 0 := by
  let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_le : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_pos (ha_pos n)]; exact div_le_self hδ.le (by linarith)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero, div_eq_mul_inv, one_div, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hge : 0 ≤ L₀ := ge_of_tendsto (htend a ha_le (fun n ↦ (ha_pos n).ne') ha_lim)
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (ha_pos n).le) (hnonneg _ (ha_le n)))
  have hle : L₀ ≤ 0 := le_of_tendsto (htend (fun n ↦ -a n) (fun n ↦ by rw [abs_neg]; exact ha_le n)
      (fun n ↦ neg_ne_zero.mpr (ha_pos n).ne') (by simpa only [neg_zero] using ha_lim.neg))
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr (ha_pos n).le)) (hnonneg _ (by rw [abs_neg]; exact ha_le n)))
  exact le_antisymm hle hge

private lemma exists_norm_bound_on_Icc {E : Type*} [NormedAddCommGroup E] {γ : ℝ → E} {τ : ℝ}
    (hτ : 0 < τ) (hγ : AbsolutelyContinuousOnInterval γ 0 τ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ R := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (uIcc_of_le hτ.le ▸ hγ.continuousOn)
  exact ⟨max B 0, le_max_right _ _, fun t ht ↦ (hB t ht).trans (le_max_left _ _)⟩

private lemma ac_comp_strictMono_lipschitz {E : Type*} [NormedAddCommGroup E] {φ : ℝ → ℝ}
    {K : ℝ≥0} {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hmono : StrictMono φ) (hLip : LipschitzWith K φ)
    (hγ : AbsolutelyContinuousOnInterval γ (φ a) (φ b)) :
    AbsolutelyContinuousOnInterval (γ ∘ φ) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hγ ⊢
  intro ε hε; obtain ⟨δ, hδ, hδ_ac⟩ := hγ ε hε
  refine ⟨δ / ((K : ℝ) + 1), by positivity, fun P hP hlen ↦ ?_⟩
  let P' : ℕ × (ℕ → ℝ × ℝ) := (P.1, fun i ↦ (φ (P.2 i).1, φ (P.2 i).2))
  have hP' : P' ∈ AbsolutelyContinuousOnInterval.disjWithin (φ a) (φ b) := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have h1 := hP.1 i hi; rw [uIcc_of_le hab] at h1; rw [uIcc_of_le (hmono.monotone hab)]
      exact ⟨⟨hmono.monotone h1.1.1, hmono.monotone h1.1.2⟩,
        ⟨hmono.monotone h1.2.1, hmono.monotone h1.2.2⟩⟩
    · rw [Function.onFun, Set.disjoint_left]
      intro r hr1 hr2; simp only [P', uIoc, mem_Ioc] at hr1 hr2
      rw [← hmono.monotone.map_min, ← hmono.monotone.map_max] at hr1 hr2
      set b₁ := max (P.2 i).1 (P.2 i).2; set b₂ := max (P.2 j).1 (P.2 j).2
      exact Set.disjoint_left.mp (hP.2 hi hj hij)
        ⟨lt_min (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr1.1 hr1.2))
          (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr1.1 hr2.2)), min_le_left b₁ b₂⟩
        ⟨lt_min (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr2.1 hr1.2))
          (hmono.lt_iff_lt.mp (lt_of_lt_of_le hr2.1 hr2.2)), min_le_right b₁ b₂⟩
  have hlen' : (∑ i ∈ Finset.range P'.1, dist (P'.2 i).1 (P'.2 i).2) < δ :=
    calc (∑ i ∈ Finset.range P.1, dist (φ (P.2 i).1) (φ (P.2 i).2))
        ≤ (K : ℝ) * ∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hLip.dist_le_mul _ _
      _ ≤ (K : ℝ) * (δ / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hlen.le K.coe_nonneg
      _ < ((K : ℝ) + 1) * (δ / ((K : ℝ) + 1)) := by gcongr; linarith
      _ = δ := mul_div_cancel₀ δ (by positivity)
  simpa only [P', Function.comp_apply] using hδ_ac P' hP' hlen'

private lemma volume_image_eq_zero_of_lipschitzWith {φ : ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K φ) {s : Set ℝ} (hs : volume s = 0) : volume (φ '' s) = 0 := by
  rw [← MeasureTheory.hausdorffMeasure_real] at hs ⊢
  exact le_antisymm
    ((hLip.hausdorffMeasure_image_le zero_le_one s).trans (by rw [hs, mul_zero])) zero_le

private lemma ae_eq_Ioc_of_subset_Ioo_null_diff {τ : ℝ} {A : Set ℝ}
    (hsub : A ⊆ Ioo 0 τ) (hnull : volume (Ioo 0 τ \ A) = 0) :
    (A : Set ℝ) =ᵐ[volume] Ioc 0 τ := by
  change ∀ᵐ s ∂volume, s ∈ A ↔ s ∈ Ioc 0 τ; rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null hnull (measure_singleton τ))
  by_cases h1 : s ∈ Ioo 0 τ
  · exact Or.inl ⟨h1, fun hA ↦ hs (by simp [hA, h1.1, h1.2.le])⟩
  · by_cases h2 : s ∈ Ioc 0 τ
    · exact Or.inr (eq_of_le_of_not_lt h2.2 fun hlt ↦ h1 ⟨h2.1, hlt⟩)
    · exact False.elim (hs (by simp [h2, show s ∉ A from fun hA ↦ h1 (hsub hA)]))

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
      (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioo 0 τ <;> simp [hs, hψ_supp s])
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
    · have h0 : (∫ r in (0 : ℝ)..u, ψ r) = 0 := by
        rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
            rw [uIcc_of_le h1] at hr; exact hψ_supp r fun h ↦ not_lt.mpr hr.2 h.1,
          intervalIntegral.integral_zero, neg_zero]
      exact ⟨u, by simp [φ, h0]⟩
    · by_cases h2 : τ ≤ u
      · have h0 : (∫ r in τ..u, ψ r) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
            rw [uIcc_of_le h2] at hr; exact hψ_supp r fun h ↦ not_lt.mpr hr.1 h.2,
            intervalIntegral.integral_zero]
        have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := τ) (c := u)
          hψ_int.intervalIntegrable hψ_int.intervalIntegrable
        rw [hψ_zero, h0, add_zero] at hadd; exact ⟨u, by dsimp only [φ]; rw [← hadd]; ring⟩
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
    have hle := hρ_sm.monotone h; have hb := (hφ_bounds (ρ u₁) (ρ u₂) hle).1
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

end ReparameterizationHelpers

section ErdmannEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E × E → ℝ}

private lemma lagrangianEnergy_eq_inner_gradient (L : E × E → ℝ) (q v : E) :
    lagrangianEnergy L (q, v) = ⟪gradient (fun u ↦ L (q, u)) v, v⟫_ℝ - L (q, v) := by
  rw [lagrangianEnergy_apply, inner_gradient_left]

omit [FiniteDimensional ℝ E] in
private lemma abs_lagrangianEnergy_le (hL : IsCoerciveTonelliLagrangian L) {Rx M B : ℝ}
    (hB_nn : 0 ≤ B)
    (hB : ∀ x v : E, ‖x‖ ≤ Rx → ‖v‖ ≤ M →
      |L (x, v)| ≤ B ∧ ‖fderiv ℝ L (x, v)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 L (x, v)‖ ≤ B)
    {q v : E} (hq : ‖q‖ ≤ Rx) (hv : ‖v‖ ≤ M) :
    |lagrangianEnergy L (q, v)| ≤ B * M + B := by
  rw [lagrangianEnergy_apply]
  have hfd : ‖fderiv ℝ (fun u ↦ L (q, u)) v‖ ≤ B := by
    rw [TauCeti.fderiv_slice_right (hL.contDiff.differentiable (by norm_num) (q, v))]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul (hB q v hq hv).2.1
      (ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := E) (F := E))
      (opNorm_nonneg _) hB_nn).trans_eq (mul_one B))
  have h1 : |fderiv ℝ (fun u ↦ L (q, u)) v v| ≤ B * M := by
    rw [← Real.norm_eq_abs]; exact (le_opNorm _ v).trans (mul_le_mul hfd hv (norm_nonneg _) hB_nn)
  exact (abs_sub _ _).trans (add_le_add h1 (hB q v hq hv).1)

omit [FiniteDimensional ℝ E] in
private lemma hasDerivAt_reparam_integrand (hL : IsCoerciveTonelliLagrangian L) (q v : E)
    (a t : ℝ) (hu : 0 < 1 + t * a) :
    HasDerivAt (fun r ↦ (1 + r * a) * L (q, (1 + r * a)⁻¹ • v))
      (-a * lagrangianEnergy L (q, (1 + t * a)⁻¹ • v)) t := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r * a) a t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const a).const_add 1
  have hLq : ContDiff ℝ 2 (fun u : E ↦ L (q, u)) :=
    hL.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcomp := ((hLq.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t
    ((h1.inv hu.ne').smul_const v)
  refine (h1.mul hcomp).congr_deriv ?_
  simp only [lagrangianEnergy_apply, Function.comp_apply, Pi.inv_apply, map_smul, smul_eq_mul]
  field_simp [hu.ne']; ring

private lemma integral_mul_lagrangianEnergy_eq_zero (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ}
    (hτ : 0 < τ) {x y : E} {γ : ℝ → E} (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y)
    {v₀ : ℝ → E} (hv₀_sm : StronglyMeasurable v₀)
    (hv₀_ae : v₀ =ᵐ[volume.restrict (Ioc 0 τ)] deriv γ)
    {Rx M : ℝ} (hRx : ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ Rx) (hM : 0 ≤ M) {ψ : ℝ → ℝ}
    (hψ_m : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ 1)
    (hψ_supp : ∀ s, s ∉ {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ M} → ψ s = 0)
    (hψ_zero : (∫ s in (0 : ℝ)..τ, ψ s) = 0) :
    (∫ s in {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ M}, ψ s * lagrangianEnergy L (γ s, v₀ s)) = 0 := by
  set S := {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ M}
  have hS_m : MeasurableSet S := measurableSet_Ioo.inter
    (measurableSet_le hv₀_sm.norm.measurable measurable_const)
  have hS_sub : S ⊆ Ioc 0 τ := fun r hr ↦ ⟨hr.1.1, hr.1.2.le⟩
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_closedBall Rx (2 * M)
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
    have hγ_m := (hγ_c.mono hT).aestronglyMeasurable (μ := volume) hTm
    have h1_m : Measurable (fun s ↦ 1 + r * ψ s) := measurable_const.add (measurable_const.mul hψ_m)
    exact (h1_m.aestronglyMeasurable.mul (hL.contDiff.continuous.comp_aestronglyMeasurable
      (hγ_m.prodMk (h1_m.inv.aestronglyMeasurable.smul hv₀_sm.aestronglyMeasurable)))).sub
      (hL.contDiff.continuous.comp_aestronglyMeasurable (hγ_m.prodMk hv₀_sm.aestronglyMeasurable))
  have hvar_nonneg : ∀ ε : ℝ, |ε| ≤ 1 / 2 →
      0 ≤ ∫ s in S, ((1 + ε * ψ s) * L (γ s, (1 + ε * ψ s)⁻¹ • v₀ s) - L (γ s, v₀ s)) := by
    intro ε hε
    obtain ⟨hφ_sm, hφ_lip, _, _, hφ_img, hρ_left, hρ_right, hρ_sm, hρ_lip, hρ0, hρτ,
      hφ_deriv⟩ := biLipschitz_time_reparam hτ hψ_m hψ_bdd
      (fun s hs ↦ hψ_supp s fun h ↦ hs h.1) hψ_zero hε
    set φ : ℝ → ℝ := fun s ↦ s + ε * ∫ r in (0 : ℝ)..s, ψ r
    set ρ : ℝ → ℝ := Function.invFun φ; set γ_ε : ℝ → E := γ ∘ ρ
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
    have hD_ae : (D : Set ℝ) =ᵐ[volume] Ioc 0 τ :=
      ae_eq_Ioc_of_subset_Ioo_null_diff Set.sdiff_subset hD_compl_null
    have hφD_ae : (φ '' D : Set ℝ) =ᵐ[volume] Ioc 0 τ :=
      ae_eq_Ioc_of_subset_Ioo_null_diff
        (by rintro _ ⟨s, hs, rfl⟩; exact hφ_img ▸ mem_image_of_mem φ hs.1)
        (measure_mono_null (by
          rintro u ⟨hu, huD⟩; obtain ⟨s, hs, rfl⟩ := hφ_img.symm ▸ hu
          exact ⟨s, ⟨hs, fun hD ↦ huD (mem_image_of_mem φ hD)⟩, rfl⟩)
          (volume_image_eq_zero_of_lipschitzWith hφ_lip hD_compl_null))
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
            have hq := hRx s (Ioo_subset_Icc_self hs.1)
            have hL1 := (hB (γ s) _ hq (hvel2M hε hs)).1
            have hL2 := (hB (γ s) (v₀ s) hq (hs.2.trans (by linarith))).1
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
      hmin.symm ▸ hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ
        ⟨ac_comp_strictMono_lipschitz hτ.le hρ_sm hρ_lip (by rw [hρ0, hρτ]; exact hγ.1),
          by simp [γ_ε, hρ0, hγ.2.1], by simp [γ_ε, hρτ, hγ.2.2.1],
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
            (s := Icc (-1 / 2 : ℝ) (1 / 2)) (f := h) (C := B * (2 * M) + B) (x := 0) (y := seq n)
            (fun r hr ↦ (hhd r hr).hasDerivWithinAt) (fun r hr ↦ by
              have hrb : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
              rw [Real.norm_eq_abs, abs_mul, abs_neg]
              exact (mul_le_mul (hψ_bdd s) (abs_lagrangianEnergy_le hL hB_nn hB
                (hRx s (Ioo_subset_Icc_self hs.1)) (hvel2M hrb hs))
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
absolutely continuous minimizer `γ` of a coercive `C²` Tonelli Lagrangian `L` on `[0, τ]`
(`τ > 0`), the Lagrangian energy `⟪∇_v L(γ s, γ' s), γ' s⟫ - L(γ s, γ' s)` is a.e. constant
on `(0, τ)`. -/
theorem IsCoerciveTonelliLagrangian.exists_ae_lagrangianEnergy_eq_const
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) {x y : E} {γ : ℝ → E}
    (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y) :
    ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Ioo 0 τ),
      ⟪gradient (fun v ↦ L (γ s, v)) (deriv γ s), deriv γ s⟫_ℝ - L (γ s, deriv γ s) = c := by
  obtain ⟨Rx, _, hRx⟩ := exists_norm_bound_on_Icc hτ hγ.1
  have hv_asm := hγ.1.integrableOn_deriv_Ioc.aestronglyMeasurable
  set v₀ := hv_asm.mk (deriv γ)
  have hv₀_sm : StronglyMeasurable v₀ := hv_asm.stronglyMeasurable_mk
  have hv₀_ae : v₀ =ᵐ[volume.restrict (Ioc 0 τ)] deriv γ := hv_asm.ae_eq_mk.symm
  have hγ_c : ContinuousOn γ (Ioc 0 τ) :=
    hγ.1.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hτ.le).symm.subset)
  let S : ℕ → Set ℝ := fun n ↦ {r ∈ Ioo 0 τ | ‖v₀ r‖ ≤ (n : ℝ)}
  have hS_m : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_Ioo.inter
    (measurableSet_le hv₀_sm.norm.measurable measurable_const)
  have hS_union : (⋃ n : ℕ, S n) = Ioo 0 τ := Set.ext fun r ↦
    ⟨by rintro ⟨_, ⟨n, rfl⟩, hr⟩; exact hr.1,
      fun hr ↦ ⟨S ⌈‖v₀ r‖⌉₊, ⟨⌈‖v₀ r‖⌉₊, rfl⟩, ⟨hr, Nat.le_ceil _⟩⟩⟩
  let E₀ : ℝ → ℝ := fun s ↦ lagrangianEnergy L (γ s, v₀ s)
  have hG_c : Continuous (lagrangianEnergy L) := by
    rw [show lagrangianEnergy L = fun xv ↦
        ⟪(fun z ↦ (z.1, gradient (fun v ↦ L (z.1, v)) z.2)) xv |>.2, xv.2⟫_ℝ - L xv from
      funext fun ⟨q, v⟩ ↦ lagrangianEnergy_eq_inner_gradient L q v]
    exact (continuous_inner.comp ((continuous_snd.comp
      (contDiff_fiberGradientMap hL.contDiff).continuous).prodMk continuous_snd)).sub
      hL.contDiff.continuous
  have hE₀_const : ∀ n : ℕ, volume (S n) ≠ 0 →
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (S n), E₀ s = c := by
    intro n hn_pos
    obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_closedBall Rx (n : ℝ)
    set K₀ := B * (n : ℝ) + B; have hS_sub : S n ⊆ Ioo 0 τ := fun _ hr ↦ hr.1
    have hE₀_bdd : ∀ s ∈ S n, |E₀ s| ≤ K₀ := fun s hs ↦
      abs_lagrangianEnergy_le hL hB_nn hB (hRx s (Ioo_subset_Icc_self hs.1)) hs.2
    have hE₀_m : AEStronglyMeasurable E₀ (volume.restrict (S n)) :=
      hG_c.comp_aestronglyMeasurable (((hγ_c.mono (hS_sub.trans Ioo_subset_Ioc_self)
        ).aestronglyMeasurable (hS_m n)).prodMk hv₀_sm.aestronglyMeasurable)
    have hS_fin : volume (S n) ≠ ⊤ := ((measure_mono hS_sub).trans_lt measure_Ioo_lt_top).ne
    have hE₀_int : IntegrableOn E₀ (S n) volume := IntegrableOn.of_bound hS_fin.lt_top hE₀_m K₀
      ((ae_restrict_iff' (hS_m n)).mpr (Eventually.of_forall fun s hs ↦ by
        simpa only [Real.norm_eq_abs] using hE₀_bdd s hs))
    have hvol_pos : 0 < volume.real (S n) := ENNReal.toReal_pos hn_pos hS_fin
    set c := (volume.real (S n))⁻¹ * ∫ s in S n, E₀ s
    have hc_bdd : |c| ≤ K₀ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hvol_pos), inv_mul_le_iff₀ hvol_pos]
      simpa only [Real.norm_eq_abs, mul_comm] using norm_setIntegral_le_of_norm_le_const
        hS_fin.lt_top (fun s hs ↦ show ‖E₀ s‖ ≤ K₀ by
          simpa only [Real.norm_eq_abs] using hE₀_bdd s hs)
    set K := max (2 * K₀) 1; have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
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
    have hstat := integral_mul_lagrangianEnergy_eq_zero hL hτ hγ hmin hv₀_sm hv₀_ae hRx
      (Nat.cast_nonneg n) hψ'_m (fun s ↦ abs_le.mpr
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) hψ'_zero_out (by
        rw [intervalIntegral.integral_of_le hτ.le,
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
            (hS_sub.trans Ioo_subset_Ioc_self) (fun s hs ↦ hψ'_zero_out s hs.2),
          integral_congr_ae hψ'_eq, integral_const_mul, hmean_zero, mul_zero])
    have h2 : (∫ s in S n, (E₀ s - c) * E₀ s) = 0 := by
      have h1 : (∫ s in S n, K⁻¹ * ((E₀ s - c) * E₀ s)) = 0 := by
        rw [← hstat]
        exact integral_congr_ae (by filter_upwards [hψ'_eq] with s hs; rw [hs, mul_assoc])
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
        integral_sub hint1 hint2, h2, integral_const_mul, hmean_zero, mul_zero, sub_zero]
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
  obtain ⟨n₀, hn₀⟩ := hex_n0; obtain ⟨c, hc⟩ := hE₀_const n₀ hn₀
  have hE₀_all : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (S n), E₀ s = c := fun n ↦ by
    by_cases hn : volume (S n) = 0
    · simp [Measure.restrict_eq_zero.mpr hn]
    · set m := max n n₀
      have hsub1 : S n₀ ⊆ S m := fun r hr ↦ ⟨hr.1, hr.2.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
      have hsub2 : S n ⊆ S m := fun r hr ↦ ⟨hr.1, hr.2.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
      obtain ⟨cm, hcm⟩ := hE₀_const m fun h ↦ hn₀ (measure_mono_null hsub1 h)
      have hcm_eq : cm = c := by
        by_contra hne
        exact hn₀ (by simpa [ae_iff] using (show ∀ᵐ s ∂volume.restrict (S n₀), False by
          filter_upwards [hc, ae_restrict_of_ae_restrict_of_subset hsub1 hcm] with s h1 h2
          exact hne (h2.symm.trans h1)))
      exact hcm_eq ▸ ae_restrict_of_ae_restrict_of_subset hsub2 hcm
  have hE₀_Ioo : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), E₀ s = c := by
    rw [← hS_union, ae_restrict_iff' (MeasurableSet.iUnion hS_m)]
    filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' (hS_m n)).mp (hE₀_all n)] with s hs
    rintro ⟨_, ⟨n, rfl⟩, hsn⟩; exact hs n hsn
  refine ⟨c, ?_⟩
  filter_upwards [hE₀_Ioo, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hv₀_ae]
    with s h1 h2
  rw [← lagrangianEnergy_eq_inner_gradient, ← h2]; exact h1

end ErdmannEnergy

end Dynamics
