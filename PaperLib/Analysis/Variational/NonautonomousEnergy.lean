/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.VariationalValueFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Nonautonomous Tonelli Energy Identity and Time-Reparametrization Bounds

Establishes Gronwall growth estimates on time-dependent Tonelli Lagrangians and the
nonautonomous Du Bois-Reymond energy balance identity along any minimal curve of
`Variational.IsNonautonomousTonelliOn L a b`, under standard Lean axioms.

## Main declarations

- `Variational.IsNonautonomousTonelliOn.gronwall_lagrangian_bound`
- `Variational.IsNonautonomousTonelliOn.exists_ae_energy_eq_add_integral`
-/

public section

namespace Variational

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section NonautonomousEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eq_zero_of_tendsto_inv_mul_nonneg' {f : ℝ → ℝ} {δ L₀ : ℝ} (hδ : 0 < δ)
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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_norm_bound_on_Icc' {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc a b, ‖γ t‖ ≤ R := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (uIcc_of_le hab.le ▸ hγ.continuousOn)
  exact ⟨max B 0, le_max_right _ _, fun t ht ↦ (hB t ht).trans (le_max_left _ _)⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma ac_comp_strictMono_lipschitz' {φ : ℝ → ℝ}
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

private lemma volume_image_eq_zero_of_lipschitzWith' {φ : ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K φ) {s : Set ℝ} (hs : volume s = 0) : volume (φ '' s) = 0 := by
  rw [← MeasureTheory.hausdorffMeasure_real] at hs ⊢
  exact le_antisymm
    ((hLip.hausdorffMeasure_image_le zero_le_one s).trans (by rw [hs, mul_zero])) zero_le

private lemma ae_eq_Ioc_of_subset_Ioo_null_diff' {a b : ℝ} {A : Set ℝ}
    (hsub : A ⊆ Ioo a b) (hnull : volume (Ioo a b \ A) = 0) :
    (A : Set ℝ) =ᵐ[volume] Ioc a b := by
  change ∀ᵐ s ∂volume, s ∈ A ↔ s ∈ Ioc a b
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) (measure_union_null hnull (measure_singleton b))
  by_cases h1 : s ∈ Ioo a b
  · exact Or.inl ⟨h1, fun hA ↦ hs (by simp [hA, h1.1, h1.2.le])⟩
  · by_cases h2 : s ∈ Ioc a b
    · exact Or.inr (eq_of_le_of_not_lt h2.2 fun hlt ↦ h1 ⟨h2.1, hlt⟩)
    · exact False.elim (hs (by simp [h2, show s ∉ A from fun hA ↦ h1 (hsub hA)]))

private lemma biLipschitz_time_reparam' {a b : ℝ} (hab : a < b) {ψ : ℝ → ℝ}
    (hψ_m : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ 1)
    (hψ_supp : ∀ s, s ∉ Ioo a b → ψ s = 0)
    (hψ_zero : (∫ s in a..b, ψ s) = 0) {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    let φ : ℝ → ℝ := fun s ↦ s + ε * ∫ r in a..s, ψ r
    let ρ : ℝ → ℝ := Function.invFun φ
    StrictMono φ ∧ LipschitzWith (3 / 2 : ℝ≥0) φ ∧
      φ a = a ∧ φ b = b ∧ φ '' Ioo a b = Ioo a b ∧
      (∀ s, ρ (φ s) = s) ∧ (∀ u, φ (ρ u) = u) ∧
      StrictMono ρ ∧ LipschitzWith 2 ρ ∧ ρ a = a ∧ ρ b = b ∧
      (∀ᵐ s ∂volume, HasDerivAt φ (1 + ε * ψ s) s) := by
  intro φ ρ
  have hψ_int : Integrable ψ volume :=
    ((integrable_indicator_iff (s := Ioo a b) measurableSet_Ioo).mpr
      (IntegrableOn.of_bound measure_Ioo_lt_top hψ_m.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd s))).congr
      (Eventually.of_forall fun s ↦ by by_cases hs : s ∈ Ioo a b <;> simp [hs, hψ_supp s])
  have hφ_bounds : ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      (1 / 2 : ℝ) * (s₂ - s₁) ≤ φ s₂ - φ s₁ ∧ φ s₂ - φ s₁ ≤ (3 / 2 : ℝ) * (s₂ - s₁) := by
    intro s₁ s₂ hle
    have hη : |(∫ r in a..s₂, ψ r) - (∫ r in a..s₁, ψ r)| ≤ s₂ - s₁ := by
      rw [intervalIntegral.integral_interval_sub_left hψ_int.intervalIntegrable
        hψ_int.intervalIntegrable]
      simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := ψ) (a := s₁) (b := s₂) (C := 1)
          fun r _ ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd r
    set Δ := ε * ((∫ r in a..s₂, ψ r) - ∫ r in a..s₁, ψ r)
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
  have hφa : φ a = a := by simp [φ]
  have hφb : φ b = b := by simp [φ, hψ_zero]
  have hφ_surj : Function.Surjective φ := fun u ↦ by
    by_cases h1 : u ≤ a
    · have h0 : (∫ r in a..u, ψ r) = 0 := by
        rw [intervalIntegral.integral_symm,
          intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
            rw [uIcc_of_le h1] at hr; exact hψ_supp r fun h ↦ not_lt.mpr hr.2 h.1,
          intervalIntegral.integral_zero, neg_zero]
      exact ⟨u, by simp [φ, h0]⟩
    · by_cases h2 : b ≤ u
      · have h0 : (∫ r in b..u, ψ r) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
            rw [uIcc_of_le h2] at hr; exact hψ_supp r fun h ↦ not_lt.mpr hr.1 h.2,
            intervalIntegral.integral_zero]
        have hadd := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := u)
          hψ_int.intervalIntegrable hψ_int.intervalIntegrable
        rw [hψ_zero, h0, add_zero] at hadd; exact ⟨u, by dsimp only [φ]; rw [← hadd]; ring⟩
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab.le hφ_lip.continuous.continuousOn
          (show u ∈ Icc (φ a) (φ b) by rw [hφa, hφb]; exact ⟨le_of_not_ge h1, le_of_not_ge h2⟩)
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
  have hφ_img : φ '' Ioo a b = Ioo a b := Set.ext fun u ↦ ⟨by
    rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨hφa ▸ hφ_sm h1, hφb ▸ hφ_sm h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨ρ u, ⟨by rw [← hρ_left a, hφa]; exact hρ_sm h1,
      by rw [← hρ_left b, hφb]; exact hρ_sm h2⟩, hρ_right u⟩⟩
  have hae_deriv : ∀ᵐ s ∂volume, HasDerivAt φ (1 + ε * ψ s) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hψ_int.locallyIntegrable] with s hs
    exact (hasDerivAt_id' s).add ((hs a).const_mul ε)
  exact ⟨hφ_sm, hφ_lip, hφa, hφb, hφ_img, hρ_left, hρ_right, hρ_sm, hρ_lip,
    by simpa only [hφa] using hρ_left a, by simpa only [hφb] using hρ_left b, hae_deriv⟩

private lemma continuous_gradV' {L : ℝ × E × E → ℝ} (hcd : ContDiff ℝ 2 L) :
    Continuous (fun z : ℝ × E × E ↦ gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2) := by
  let in3 : E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  have heq : (fun z : ℝ × E × E ↦ gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2) =
      fun z ↦ (toDual ℝ E).symm (((compL ℝ E (ℝ × E × E) ℝ).flip in3) (fderiv ℝ L z)) := by
    ext ⟨t, q, v⟩; change (toDual ℝ E).symm (fderiv ℝ (fun u ↦ L (t, q, u)) v) = _
    have harg : HasFDerivAt (fun u : E ↦ (t, q, u)) in3 v :=
      ((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))).congr_fderiv
          (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
    have hcomp := (hcd.differentiable (by norm_num) (t, q, v)).hasFDerivAt.comp v harg
    rw [show fderiv ℝ (fun u : E ↦ L (t, q, u)) v =
        fderiv ℝ (L ∘ fun u : E ↦ (t, q, u)) v from rfl, hcomp.fderiv]
    rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
    (((compL ℝ E (ℝ × E × E) ℝ).flip in3).continuous.comp (hcd.continuous_fderiv (by norm_num)))

omit [FiniteDimensional ℝ E] in
/-- **Gronwall growth bound for nonautonomous Tonelli Lagrangians**:
for `K₁ = K * (|m₀| + 1) + 1` and `M_exp = exp (K₁ * (b - a))`, both `L(t, x, v) - m₀ + 1` and
`|∂_t L(t, x, v)|` are controlled across `s, t ∈ [a, b]` by `L(s, x, v) - m₀ + 1`. -/
theorem IsNonautonomousTonelliOn.gronwall_lagrangian_bound {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) {m₀ K : ℝ}
    (hm₀ : ∀ t ∈ Icc a b, ∀ x v : E, m₀ ≤ L (t, x, v))
    (hK : 0 ≤ K) (hbd : ∀ t ∈ Icc a b, ∀ x v : E,
      |deriv (fun s : ℝ ↦ L (s, x, v)) t| ≤ K * (1 + max (L (t, x, v)) 0)) :
    let K₁ : ℝ := K * (|m₀| + 1) + 1
    let M_exp : ℝ := Real.exp (K₁ * (b - a))
    0 < K₁ ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x v : E,
      L (t, x, v) - m₀ + 1 ≤ M_exp * (L (s, x, v) - m₀ + 1) ∧
      |deriv (fun r : ℝ ↦ L (r, x, v)) t| ≤ K₁ * M_exp * (L (s, x, v) - m₀ + 1) := by
  intro K₁ M_exp
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  refine ⟨hK₁, fun s hs t ht x v ↦ ?_⟩
  let u : ℝ → ℝ := fun r ↦ L (r, x, v) - m₀ + 1
  have hu_deriv : ∀ r : ℝ, HasDerivAt u (deriv (fun s' ↦ L (s', x, v)) r) r := fun r ↦ by
    have hd : DifferentiableAt ℝ (fun s' ↦ L (s', x, v)) r :=
      (hL.contDiff.differentiable (by norm_num) (r, x, v)).comp r
        (differentiableAt_id.prodMk (differentiableAt_const (x, v)))
    exact ((hd.hasDerivAt.sub_const m₀).add_const 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hu_ge1 : ∀ r ∈ Icc a b, 1 ≤ u r := fun r hr ↦ by
    dsimp only [u]; linarith [hm₀ r hr x v]
  have hdu_bd : ∀ r ∈ Icc a b, |deriv (fun s' ↦ L (s', x, v)) r| ≤ K₁ * u r := fun r hr ↦ by
    have hu1 := hu_ge1 r hr
    have hmax : 1 + max (L (r, x, v)) 0 ≤ (|m₀| + 1) * u r := by
      have hm_le : m₀ ≤ |m₀| := le_abs_self m₀
      have h0_le : 0 ≤ |m₀| := abs_nonneg m₀
      rcases le_total (L (r, x, v)) 0 with hneg | hpos
      · rw [max_eq_right hneg]
        nlinarith
      · rw [max_eq_left hpos]
        have h1 : L (r, x, v) ≤ u r + m₀ := by dsimp only [u]; linarith
        nlinarith
    have hK_le : K * (1 + max (L (r, x, v)) 0) ≤ K * ((|m₀| + 1) * u r) :=
      mul_le_mul_of_nonneg_left hmax hK
    have h_ex : K * ((|m₀| + 1) * u r) ≤ K₁ * u r := by
      dsimp only [K₁]; nlinarith
    exact (hbd r hr x v).trans (hK_le.trans h_ex)
  have hlog : Real.log (u t) - Real.log (u s) ≤ K₁ * (b - a) := by
    let g : ℝ → ℝ := fun r ↦ Real.log (u r)
    have hg_deriv : ∀ r ∈ Icc a b, HasDerivAt g ((u r)⁻¹ * deriv (fun s' ↦ L (s', x, v)) r) r :=
      fun r hr ↦ (Real.hasDerivAt_log (by linarith [hu_ge1 r hr])).comp r (hu_deriv r)
    have hg_norm : ∀ r ∈ Icc a b, ‖(u r)⁻¹ * deriv (fun s' ↦ L (s', x, v)) r‖ ≤ K₁ := fun r hr ↦ by
      have hu_pos : 0 < u r := by linarith [hu_ge1 r hr]
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hu_pos, ← div_eq_inv_mul,
        div_le_iff₀ hu_pos]
      exact hdu_bd r hr
    rcases le_total s t with hst | hts
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc a b) (f := g)
        (fun r hr ↦ (hg_deriv r hr).hasDerivWithinAt) hg_norm (convex_Icc a b) hs ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hmvt
      exact (le_abs_self (g t - g s)).trans
        (hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hK₁.le))
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc a b) (f := g)
        (fun r hr ↦ (hg_deriv r hr).hasDerivWithinAt) hg_norm (convex_Icc a b) ht hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] at hmvt
      have h1 : g t - g s ≤ |g s - g t| := by rw [abs_sub_comm]; exact le_abs_self _
      exact h1.trans (hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hK₁.le))
  have hut : u t ≤ M_exp * u s := by
    have hus_pos : 0 < u s := by linarith [hu_ge1 s hs]
    have hut_pos : 0 < u t := by linarith [hu_ge1 t ht]
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_sub, Real.exp_log hut_pos, Real.exp_log hus_pos, div_le_iff₀ hus_pos] at hexp
    exact hexp
  refine ⟨hut, ?_⟩
  have hdt := hdu_bd t ht
  exact hdt.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hut hK₁.le)

private lemma abs_nonaut_lagrangianEnergy_le {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) {Rx M B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ t ∈ Icc a b, ∀ x v : E, ‖x‖ ≤ Rx → ‖v‖ ≤ M →
      |L (t, x, v)| ≤ B ∧ ‖fderiv ℝ L (t, x, v)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 L (t, x, v)‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc a b) {q v : E} (hq : ‖q‖ ≤ Rx) (hv : ‖v‖ ≤ M) :
    |⟪gradient (fun u ↦ L (t, q, u)) v, v⟫_ℝ - L (t, q, v)| ≤ B * M + B := by
  let in3 : E →L[ℝ] ℝ × E × E := (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp
    (ContinuousLinearMap.inr ℝ E E)
  have hL_diff := (hL.contDiff.differentiable (by norm_num)) (t, q, v)
  have harg : HasFDerivAt (fun v' : E ↦ (t, q, v')) in3 v :=
    ((hasFDerivAt_const (𝕜 := ℝ) t v).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) q v).prodMk (hasFDerivAt_id v))).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
  have hcomp : HasFDerivAt (fun v' : E ↦ L (t, q, v')) ((fderiv ℝ L (t, q, v)).comp in3) v :=
    hL_diff.hasFDerivAt.comp v harg
  have hfd_norm : ‖fderiv ℝ (fun u ↦ L (t, q, u)) v‖ ≤ B := by
    rw [hcomp.fderiv]
    refine (opNorm_comp_le _ _).trans ?_
    have hin3 : ‖in3‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun δ ↦ by simp [in3, Prod.norm_def]
    exact (mul_le_mul (hB t ht q v hq hv).2.1 hin3 (norm_nonneg in3) hB_nn).trans_eq (mul_one B)
  have h1 : |⟪gradient (fun u ↦ L (t, q, u)) v, v⟫_ℝ| ≤ B * M := by
    rw [inner_gradient_left, ← Real.norm_eq_abs]
    exact (le_opNorm _ v).trans (mul_le_mul hfd_norm hv (norm_nonneg _) hB_nn)
  exact (abs_sub _ _).trans (add_le_add h1 (hB t ht q v hq hv).1)

private lemma hasDerivAt_nonaut_reparam_integrand {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (s : ℝ) (q v : E)
    (ψs g : ℝ) (r : ℝ) (hu : 0 < 1 + r * ψs) :
    HasDerivAt (fun ε ↦ (1 + ε * ψs) * L (s + ε * g, q, (1 + ε * ψs)⁻¹ • v))
      (-ψs * (⟪gradient (fun u ↦ L (s + r * g, q, u)) ((1 + r * ψs)⁻¹ • v),
        (1 + r * ψs)⁻¹ • v⟫_ℝ - L (s + r * g, q, (1 + r * ψs)⁻¹ • v)) +
        (1 + r * ψs) * g *
          deriv (fun τ ↦ L (τ, q, (1 + r * ψs)⁻¹ • v)) (s + r * g)) r := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * ψs) ψs r := by
    simpa only [one_mul] using ((hasDerivAt_id' r).mul_const ψs).const_add 1
  have h2 : HasDerivAt (fun ε : ℝ ↦ s + ε * g) g r := by
    simpa only [one_mul] using ((hasDerivAt_id' r).mul_const g).const_add s
  have h3 : HasDerivAt (fun ε : ℝ ↦ (1 + ε * ψs)⁻¹ • v)
      ((-ψs / (1 + r * ψs) ^ 2) • v) r := by
    have hinv : HasDerivAt (fun ε : ℝ ↦ (1 + ε * ψs)⁻¹) (-ψs / (1 + r * ψs) ^ 2) r := by
      have h0 := h1.inv hu.ne'
      refine h0.congr_deriv ?_
      rw [neg_div, mul_comm r ψs]
    exact hinv.smul_const v
  have hL_diff : DifferentiableAt ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v) :=
    (hL.contDiff.differentiable (by norm_num)) _
  have hL_comp : HasDerivAt (fun ε ↦ L (s + ε * g, q, (1 + ε * ψs)⁻¹ • v))
      (fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v)
        (g, (0 : E), (-ψs / (1 + r * ψs) ^ 2) • v)) r :=
    hL_diff.hasFDerivAt.comp_hasDerivAt r (h2.prodMk ((hasDerivAt_const r q).prodMk h3))
  have hL_dt : fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v) (g, (0 : E), (0 : E)) =
      g * deriv (fun τ ↦ L (τ, q, (1 + r * ψs)⁻¹ • v)) (s + r * g) := by
    have ht_diff : HasDerivAt (fun τ ↦ L (τ, q, (1 + r * ψs)⁻¹ • v))
        (fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v) (1, (0 : E), (0 : E))) (s + r * g) :=
      hL_diff.hasFDerivAt.comp_hasDerivAt (s + r * g)
        ((hasDerivAt_id (s + r * g)).prodMk
          (hasDerivAt_const (s + r * g) (q, (1 + r * ψs)⁻¹ • v)))
    have heq1 : (g, (0 : E), (0 : E)) = g • (1, (0 : E), (0 : E)) := by ext <;> simp
    rw [heq1, map_smul, smul_eq_mul, ht_diff.deriv]
  have hL_dv : fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v)
      ((0 : ℝ), (0 : E), (-ψs / (1 + r * ψs) ^ 2) • v) =
      (-ψs / (1 + r * ψs) ^ 2) *
        ⟪gradient (fun u ↦ L (s + r * g, q, u)) ((1 + r * ψs)⁻¹ • v), v⟫_ℝ := by
    let in3 : E →L[ℝ] ℝ × E × E := (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp
      (ContinuousLinearMap.inr ℝ E E)
    have harg : HasFDerivAt (fun u : E ↦ (s + r * g, q, u)) in3 ((1 + r * ψs)⁻¹ • v) :=
      ((hasFDerivAt_const (𝕜 := ℝ) (s + r * g) _).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) q _).prodMk (hasFDerivAt_id _))).congr_fderiv
          (ContinuousLinearMap.ext fun δ ↦ by simp [in3])
    have hsub : fderiv ℝ (fun u ↦ L (s + r * g, q, u)) ((1 + r * ψs)⁻¹ • v) =
        (fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v)).comp in3 :=
      (hL_diff.hasFDerivAt.comp ((1 + r * ψs)⁻¹ • v) harg).fderiv
    have heqv : ((0 : ℝ), (0 : E), (-ψs / (1 + r * ψs) ^ 2) • v) =
        in3 ((-ψs / (1 + r * ψs) ^ 2) • v) := by simp [in3]
    rw [heqv, ← ContinuousLinearMap.comp_apply, ← hsub, inner_gradient_left, map_smul, smul_eq_mul]
  have hsplit : fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v)
      (g, (0 : E), (-ψs / (1 + r * ψs) ^ 2) • v) =
      fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v) (g, (0 : E), (0 : E)) +
      fderiv ℝ L (s + r * g, q, (1 + r * ψs)⁻¹ • v)
        ((0 : ℝ), (0 : E), (-ψs / (1 + r * ψs) ^ 2) • v) := by
    rw [← map_add]; congr 1; ext <;> simp
  refine (h1.mul hL_comp).congr_deriv ?_
  rw [hsplit, hL_dt, hL_dv, inner_smul_right]
  have hne : 1 + r * ψs ≠ 0 := hu.ne'
  have hne' : 1 + ψs * r ≠ 0 := by linarith
  field_simp [hne, hne']; ring

private lemma nonaut_energy_integral_eq_zero {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} {γ : ℝ → E}
    (hγ : IsNonautonomousActionCurve L a b x y γ)
    (hmin : (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y)
    {v₀ : ℝ → E} (hv₀_sm : StronglyMeasurable v₀)
    (hv₀_ae : v₀ =ᵐ[volume.restrict (Ioc a b)] deriv γ)
    {Rx M : ℝ} (hRx : ∀ t ∈ Icc a b, ‖γ t‖ ≤ Rx) (hM : 0 ≤ M) {ψ : ℝ → ℝ}
    (hψ_m : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ 1)
    (hψ_supp : ∀ s, s ∉ {r ∈ Ioo a b | ‖v₀ r‖ ≤ M} → ψ s = 0)
    (hψ_zero : (∫ s in a..b, ψ s) = 0)
    (hdt_int : IntervalIntegrable (fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s) volume a b) :
    (∫ s in {r ∈ Ioo a b | ‖v₀ r‖ ≤ M},
      ψ s * (⟪gradient (fun u ↦ L (s, γ s, u)) (v₀ s), v₀ s⟫_ℝ - L (s, γ s, v₀ s) +
        ∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, v₀ r)) r)) = 0 := by
  set S := {r ∈ Ioo a b | ‖v₀ r‖ ≤ M}
  have hS_m : MeasurableSet S := measurableSet_Ioo.inter
    (measurableSet_le hv₀_sm.norm.measurable measurable_const)
  have hS_sub : S ⊆ Ioc a b := fun r hr ↦ ⟨hr.1.1, hr.1.2.le⟩
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨K_t, hK_t, hbd_t⟩ := hL.exists_time_deriv_bound
  obtain ⟨hK₁, hgron⟩ := hL.gronwall_lagrangian_bound hm₀ hK_t hbd_t
  set K₁ : ℝ := K_t * (|m₀| + 1) + 1
  set M_exp : ℝ := Real.exp (K₁ * (b - a))
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_closedBall Rx (2 * M)
  have hL_v0_ae : (fun s ↦ L (s, γ s, v₀ s)) =ᵐ[volume.restrict (Ioc a b)]
      fun s ↦ L (s, γ s, deriv γ s) := by filter_upwards [hv₀_ae] with s hs; rw [hs]
  have hL_v0_int : IntegrableOn (fun s ↦ L (s, γ s, v₀ s)) (Ioc a b) volume :=
    hγ.2.2.2.1.congr_fun_ae hL_v0_ae.symm
  have hγ_c : ContinuousOn γ (Ioc a b) :=
    hγ.1.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hab.le).symm.subset)
  have hψ_int : Integrable ψ volume :=
    ((integrable_indicator_iff (s := Ioo a b) measurableSet_Ioo).mpr
      (IntegrableOn.of_bound measure_Ioo_lt_top hψ_m.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd s))).congr
      (Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Ioo a b
        · simp [hs]
        · simp [hs, hψ_supp s fun h' ↦ hs h'.1])
  let g_int : ℝ → ℝ := fun s ↦ ∫ r in a..s, ψ r
  have hg_c : Continuous g_int :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hψ_int.intervalIntegrable) a
  have hg_bdd : ∀ s ∈ Icc a b, |g_int s| ≤ b - a := fun s hs ↦ by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (f := ψ) (a := a) (b := s) (C :=
      1)
      fun r _ ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd r
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hn
    exact hn.trans (sub_le_sub_right hs.2 a)
  have hscale : ∀ {r s : ℝ}, |r| ≤ 1 / 2 → (1 / 2 : ℝ) ≤ 1 + r * ψ s ∧ 1 + r * ψ s ≤ 3 / 2 :=
    fun {r s} hr ↦ by
      have h : |r * ψ s| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_mul hr (hψ_bdd s) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      exact ⟨by linarith [neg_abs_le (r * ψ s)], by linarith [le_abs_self (r * ψ s)]⟩
  have hφ_mem : ∀ {ε s : ℝ}, |ε| ≤ 1 / 2 → s ∈ Icc a b → s + ε * g_int s ∈ Icc a b :=
    fun {ε s} hε hs ↦ by
      obtain ⟨_, _, hφa, hφb, _, _, _, _, _, _, _, _⟩ := biLipschitz_time_reparam' hab hψ_m hψ_bdd
        (fun r hr ↦ hψ_supp r fun h ↦ hr h.1) hψ_zero hε
      have hmono := (biLipschitz_time_reparam' hab hψ_m hψ_bdd
        (fun r hr ↦ hψ_supp r fun h ↦ hr h.1) hψ_zero hε).1.monotone
      exact ⟨hφa ▸ hmono hs.1, hφb ▸ hmono hs.2⟩
  have hvel2M : ∀ {r s : ℝ}, |r| ≤ 1 / 2 → s ∈ S → ‖(1 + r * ψ s)⁻¹ • v₀ s‖ ≤ 2 * M :=
    fun {r s} hr hs ↦ by
      have h12 := (hscale (s := s) hr).1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact mul_le_mul ((inv_le_comm₀ (by linarith) two_pos).mpr (by linarith)) hs.2
        (norm_nonneg _) two_pos.le
  let F_eps : ℝ → ℝ → ℝ := fun ε s ↦
    (1 + ε * ψ s) * L (s + ε * g_int s, γ s, (1 + ε * ψ s)⁻¹ • v₀ s)
  have hmeas_diff : ∀ ε : ℝ, AEStronglyMeasurable (fun s ↦ F_eps ε s - L (s, γ s, v₀ s))
      (volume.restrict (Ioc a b)) := fun ε ↦ by
    have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc a b)) :=
      hγ_c.aestronglyMeasurable measurableSet_Ioc
    have h1_m : Measurable (fun s ↦ 1 + ε * ψ s) := measurable_const.add (measurable_const.mul hψ_m)
    have harg_m : Measurable (fun s ↦ s + ε * g_int s) :=
      measurable_id.add (measurable_const.mul hg_c.measurable)
    have hL1 : AEStronglyMeasurable
        (fun s ↦ L (s + ε * g_int s, γ s, (1 + ε * ψ s)⁻¹ • v₀ s))
        (volume.restrict (Ioc a b)) :=
      hL.contDiff.continuous.comp_aestronglyMeasurable
        (harg_m.aestronglyMeasurable.prodMk
          (hγ_m.prodMk (h1_m.inv.aestronglyMeasurable.smul hv₀_sm.aestronglyMeasurable)))
    have hL0 : AEStronglyMeasurable (fun s ↦ L (s, γ s, v₀ s)) (volume.restrict (Ioc a b)) :=
      hL.contDiff.continuous.comp_aestronglyMeasurable
        (continuous_id.aestronglyMeasurable.prodMk (hγ_m.prodMk hv₀_sm.aestronglyMeasurable))
    exact (h1_m.aestronglyMeasurable.mul hL1).sub hL0
  set C₀ : ℝ := B * (2 * M) + B + (3 / 2 : ℝ) * (b - a) * (K₁ * M_exp * (B + |m₀| + 1))
  set C₁ : ℝ := (b - a) * K₁ * M_exp
  have hbound_dom : ∀ {ε : ℝ} {s : ℝ}, |ε| ≤ 1 / 2 → s ∈ Ioc a b →
      |F_eps ε s - L (s, γ s, v₀ s)| ≤
        |ε| * (C₀ + C₁ * (L (s, γ s, v₀ s) - m₀ + 1)) := by
    intro ε s hε hs
    have hs_Icc := Ioc_subset_Icc_self hs
    by_cases hsS : s ∈ S
    · let h : ℝ → ℝ := fun r ↦ F_eps r s
      have hhd : ∀ r ∈ Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt h
          (-ψ s * (⟪gradient (fun u ↦ L (s + r * g_int s, γ s, u)) ((1 + r * ψ s)⁻¹ • v₀ s),
            (1 + r * ψ s)⁻¹ • v₀ s⟫_ℝ - L (s + r * g_int s, γ s, (1 + r * ψ s)⁻¹ • v₀ s)) +
            (1 + r * ψ s) * g_int s *
              deriv (fun τ ↦ L (τ, γ s, (1 + r * ψ s)⁻¹ • v₀ s)) (s + r * g_int s)) r :=
        fun r hr ↦ hasDerivAt_nonaut_reparam_integrand hL s (γ s) (v₀ s) (ψ s) (g_int s) r
          (by linarith [(hscale (s := s) (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)).1])
      have hC_bd : ∀ r ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖-ψ s * (⟪gradient (fun u ↦ L (s + r * g_int s, γ s, u)) ((1 + r * ψ s)⁻¹ • v₀ s),
            (1 + r * ψ s)⁻¹ • v₀ s⟫_ℝ - L (s + r * g_int s, γ s, (1 + r * ψ s)⁻¹ • v₀ s)) +
            (1 + r * ψ s) * g_int s *
              deriv (fun τ ↦ L (τ, γ s, (1 + r * ψ s)⁻¹ • v₀ s)) (s + r * g_int s)‖ ≤ C₀ :=
        fun r hr ↦ by
          have hrb : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
          have hφ_Icc := hφ_mem hrb hs_Icc
          have hE := abs_nonaut_lagrangianEnergy_le hL hB_nn hB hφ_Icc (hRx s hs_Icc)
            (hvel2M hrb hsS)
          have hgr :=
            (hgron s hs_Icc (s + r * g_int s) hφ_Icc (γ s) ((1 + r * ψ s)⁻¹ • v₀ s)).2
          have hLs : L (s, γ s, (1 + r * ψ s)⁻¹ • v₀ s) - m₀ + 1 ≤ B + |m₀| + 1 := by
            have := (abs_le.mp (hB s hs_Icc (γ s) ((1 + r * ψ s)⁻¹ • v₀ s)
              (hRx s hs_Icc) (hvel2M hrb hsS)).1).2
            linarith [neg_abs_le m₀]
          have h1 : |-ψ s * (⟪gradient (fun u ↦ L (s + r * g_int s, γ s, u))
              ((1 + r * ψ s)⁻¹ • v₀ s), (1 + r * ψ s)⁻¹ • v₀ s⟫_ℝ -
              L (s + r * g_int s, γ s, (1 + r * ψ s)⁻¹ • v₀ s))| ≤ B * (2 * M) + B := by
            rw [abs_mul, abs_neg]
            exact (mul_le_mul (hψ_bdd s) hE (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have h2 : |(1 + r * ψ s) * g_int s *
              deriv (fun τ ↦ L (τ, γ s, (1 + r * ψ s)⁻¹ • v₀ s)) (s + r * g_int s)| ≤
              (3 / 2 : ℝ) * (b - a) * (K₁ * M_exp * (B + |m₀| + 1)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [(hscale (s := s) hrb).1])]
            have hgr_bd : |deriv (fun τ ↦ L (τ, γ s, (1 + r * ψ s)⁻¹ • v₀ s)) (s + r * g_int s)| ≤
                K₁ * M_exp * (B + |m₀| + 1) :=
              hgr.trans (mul_le_mul_of_nonneg_left hLs (by positivity))
            have h12' : (1 + r * ψ s) * |g_int s| ≤ (3 / 2 : ℝ) * (b - a) :=
              mul_le_mul (hscale (s := s) hrb).2 (hg_bdd s hs_Icc) (abs_nonneg _) (by positivity)
            exact mul_le_mul h12' hgr_bd (abs_nonneg _) (by positivity)
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (-1 / 2 : ℝ) (1 / 2)) (f := h) (C := C₀) (x := 0) (y := ε)
        (fun r hr ↦ (hhd r hr).hasDerivWithinAt) hC_bd (convex_Icc _ _)
        ⟨by norm_num, by norm_num⟩ (by have := abs_le.mp hε; exact ⟨by linarith [this.1], this.2⟩)
      have h0 : h 0 = L (s, γ s, v₀ s) := by simp [h, F_eps]
      rw [Real.norm_eq_abs, h0, Real.norm_eq_abs, sub_zero, mul_comm C₀ |ε|] at hmvt
      have hnonneg : 0 ≤ |ε| * (C₁ * (L (s, γ s, v₀ s) - m₀ + 1)) := by
        have hLm : 1 ≤ L (s, γ s, v₀ s) - m₀ + 1 := by linarith [hm₀ s hs_Icc (γ s) (v₀ s)]
        have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
        positivity
      linarith
    · have hψ0 : ψ s = 0 := hψ_supp s hsS
      let h : ℝ → ℝ := fun r ↦ L (s + r * g_int s, γ s, v₀ s)
      have hhd : ∀ r ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt h (g_int s * deriv (fun τ ↦ L (τ, γ s, v₀ s)) (s + r * g_int s)) r :=
        fun r _ ↦ by
          have h2 : HasDerivAt (fun τ ↦ s + τ * g_int s) (g_int s) r := by
            simpa only [one_mul] using ((hasDerivAt_id' r).mul_const (g_int s)).const_add s
          have hL_d := (hL.contDiff.differentiable (by norm_num)) (s + r * g_int s, γ s, v₀ s)
          have hcomp := hL_d.hasFDerivAt.comp_hasDerivAt r
            (h2.prodMk (hasDerivAt_const r (γ s, v₀ s)))
          have ht_d : HasDerivAt (fun τ ↦ L (τ, γ s, v₀ s))
              (fderiv ℝ L (s + r * g_int s, γ s, v₀ s) (1, (0 : E), (0 : E)))
              (s + r * g_int s) :=
            hL_d.hasFDerivAt.comp_hasDerivAt (s + r * g_int s)
              ((hasDerivAt_id (s + r * g_int s)).prodMk (hasDerivAt_const _ (γ s, v₀ s)))
          refine hcomp.congr_deriv ?_
          have heq1 : (g_int s, (0 : E), (0 : E)) = g_int s • (1, (0 : E), (0 : E)) := by
            ext <;> simp
          rw [show (g_int s, (0 : E × E)) = (g_int s, (0 : E), (0 : E)) from rfl,
            heq1, map_smul, smul_eq_mul, ht_d.deriv]
      have hC_bd : ∀ r ∈ Icc (-1 / 2 : ℝ) (1 / 2),
          ‖g_int s * deriv (fun τ ↦ L (τ, γ s, v₀ s)) (s + r * g_int s)‖ ≤
            C₁ * (L (s, γ s, v₀ s) - m₀ + 1) := fun r hr ↦ by
        have hrb : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
        have hφ_Icc := hφ_mem hrb hs_Icc
        have hgr := (hgron s hs_Icc (s + r * g_int s) hφ_Icc (γ s) (v₀ s)).2
        rw [Real.norm_eq_abs, abs_mul]
        calc |g_int s| * |deriv (fun τ ↦ L (τ, γ s, v₀ s)) (s + r * g_int s)|
            ≤ (b - a) * (K₁ * M_exp * (L (s, γ s, v₀ s) - m₀ + 1)) :=
              mul_le_mul (hg_bdd s hs_Icc) hgr (abs_nonneg _) (by positivity)
          _ = C₁ * (L (s, γ s, v₀ s) - m₀ + 1) := by dsimp only [C₁]; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (-1 / 2 : ℝ) (1 / 2)) (f := h) (C := C₁ * (L (s, γ s, v₀ s) - m₀ + 1))
        (x := 0) (y := ε) (fun r hr ↦ (hhd r hr).hasDerivWithinAt) hC_bd (convex_Icc _ _)
        ⟨by norm_num, by norm_num⟩ (by have := abs_le.mp hε; exact ⟨by linarith [this.1], this.2⟩)
      have hFe : F_eps ε s = h ε := by simp [F_eps, h, hψ0]
      have h0 : h 0 = L (s, γ s, v₀ s) := by simp [h]
      rw [Real.norm_eq_abs, h0, Real.norm_eq_abs, sub_zero, ← hFe] at hmvt
      have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
      have hmul_le : C₁ * (L (s, γ s, v₀ s) - m₀ + 1) * |ε| ≤
          |ε| * (C₀ + C₁ * (L (s, γ s, v₀ s) - m₀ + 1)) :=
        calc C₁ * (L (s, γ s, v₀ s) - m₀ + 1) * |ε|
            = |ε| * (C₁ * (L (s, γ s, v₀ s) - m₀ + 1)) := by ring
          _ ≤ |ε| * (C₀ + C₁ * (L (s, γ s, v₀ s) - m₀ + 1)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₀_nn) (abs_nonneg ε)
      exact hmvt.trans hmul_le
  have hvar_nonneg : ∀ ε : ℝ, |ε| ≤ 1 / 2 →
      0 ≤ ∫ s in Ioc a b, (F_eps ε s - L (s, γ s, v₀ s)) := by
    intro ε hε
    obtain ⟨hφ_sm, hφ_lip, hφa, hφb, hφ_img, hρ_left, hρ_right, hρ_sm, hρ_lip, hρa, hρb,
      hφ_deriv⟩ := biLipschitz_time_reparam' hab hψ_m hψ_bdd
      (fun r hr ↦ hψ_supp r fun h ↦ hr h.1) hψ_zero hε
    set φ : ℝ → ℝ := fun s ↦ s + ε * ∫ r in a..s, ψ r
    set ρ : ℝ → ℝ := Function.invFun φ; set γ_ε : ℝ → E := γ ∘ ρ
    have hae_good : ∀ᵐ s ∂volume, s ∈ Ioo a b →
        HasDerivAt γ (v₀ s) s ∧ HasDerivAt φ (1 + ε * ψ s) s := by
      filter_upwards [hγ.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
        (ae_restrict_iff' measurableSet_Ioc).mp hv₀_ae, hφ_deriv] with s hs_d hs_v hs_φ hs_mem
      have hs_u : s ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨hs_mem.1.le, hs_mem.2.le⟩
      exact ⟨(hs_v ⟨hs_mem.1, hs_mem.2.le⟩).symm ▸ (hs_d hs_u).hasDerivAt, hs_φ⟩
    set N := {s ∈ Ioo a b | ¬ (HasDerivAt γ (v₀ s) s ∧ HasDerivAt φ (1 + ε * ψ s) s)}
    have hN_null : volume N = 0 := by
      rw [ae_iff] at hae_good
      exact measure_mono_null (fun s hs ↦ by simpa [N, mem_Ioo, and_assoc] using hs) hae_good
    obtain ⟨N', hNN', hN'_m, hN'_null⟩ := exists_measurable_superset_of_null hN_null
    set D := Ioo a b \ N'
    have hD_m : MeasurableSet D := measurableSet_Ioo.diff hN'_m
    have hD_compl_null : volume (Ioo a b \ D) = 0 :=
      measure_mono_null (fun s ⟨h1, h2⟩ ↦ by by_contra h; exact h2 ⟨h1, h⟩) hN'_null
    have hD_ae : (D : Set ℝ) =ᵐ[volume] Ioc a b :=
      ae_eq_Ioc_of_subset_Ioo_null_diff' Set.sdiff_subset hD_compl_null
    have hφD_ae : (φ '' D : Set ℝ) =ᵐ[volume] Ioc a b :=
      ae_eq_Ioc_of_subset_Ioo_null_diff'
        (by rintro _ ⟨s, hs, rfl⟩; exact hφ_img ▸ mem_image_of_mem φ hs.1)
        (measure_mono_null (by
          rintro u ⟨hu, huD⟩; obtain ⟨s, hs, rfl⟩ := hφ_img.symm ▸ hu
          exact ⟨s, ⟨hs, fun hD ↦ huD (mem_image_of_mem φ hD)⟩, rfl⟩)
          (volume_image_eq_zero_of_lipschitzWith' hφ_lip hD_compl_null))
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
    have hdiff_int_Ioc : IntegrableOn (fun s ↦ F_eps ε s - L (s, γ s, v₀ s)) (Ioc a b) volume := by
      have hdom_i : IntegrableOn (fun s ↦ |ε| * (C₀ + C₁ * (L (s, γ s, v₀ s) - m₀ + 1)))
          (Ioc a b) volume :=
        ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
          (((hL_v0_int.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).add
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul C₁)).const_mul |ε|
      exact hdom_i.mono' (hmeas_diff ε)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
          hbound_dom hε hs))
    have hF_int_Ioc : IntegrableOn (F_eps ε) (Ioc a b) volume :=
      (hdiff_int_Ioc.add hL_v0_int).congr_fun (fun s _ ↦ sub_add_cancel _ _) measurableSet_Ioc
    have hcov_eq : ∀ s ∈ D, |1 + ε * ψ s| • L (φ s, γ_ε (φ s), deriv γ_ε (φ s)) = F_eps ε s :=
      fun s hs ↦ by
        rw [smul_eq_mul, abs_of_nonneg (by linarith [(hscale (s := s) hε).1]), hγ_ε_deriv s hs]
        simp [F_eps, γ_ε, hρ_left s, g_int, φ]
    have hg_int_Ioc : IntegrableOn (fun u ↦ L (u, γ_ε u, deriv γ_ε u)) (Ioc a b) volume :=
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul hD_m
        (fun s hs ↦ (hD_good s hs).2.hasDerivWithinAt) hφ_sm.injective.injOn
        (fun u ↦ L (u, γ_ε u, deriv γ_ε u))).mpr
        ((hF_int_Ioc.congr_set_ae hD_ae).congr_fun (fun s hs ↦ (hcov_eq s hs).symm)
          hD_m)).congr_set_ae hφD_ae.symm
    have hbdd : BddBelow (nonautonomousActionValueSet L a b x y) := by
      refine ⟨(b - a) * m₀, ?_⟩
      rintro _ ⟨η, hη, rfl⟩
      rw [← show (∫ _ in a..b, m₀) = (b - a) * m₀ by simp]
      exact intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hη.2.2.2
        fun s hs ↦ hm₀ s hs (η s) (deriv η s)
    have hact_le : (∫ s in a..b, L (s, γ s, deriv γ s)) ≤
        ∫ u in a..b, L (u, γ_ε u, deriv γ_ε u) :=
      hmin.symm ▸ csInf_le hbdd ⟨γ_ε,
        ⟨ac_comp_strictMono_lipschitz' hab.le hρ_sm hρ_lip (by rw [hρa, hρb]; exact hγ.1),
          by simp [γ_ε, hρa, hγ.2.1], by simp [γ_ε, hρb, hγ.2.2.1],
          ⟨hg_int_Ioc, by simp [Ioc_eq_empty_of_le hab.le]⟩⟩, rfl⟩
    have hact_eq : (∫ u in a..b, L (u, γ_ε u, deriv γ_ε u)) = ∫ s in Ioc a b, F_eps ε s := by
      rw [intervalIntegral.integral_of_le hab.le, setIntegral_congr_set hφD_ae.symm,
        integral_image_eq_integral_abs_deriv_smul hD_m
          (fun s hs ↦ (hD_good s hs).2.hasDerivWithinAt) hφ_sm.injective.injOn,
        setIntegral_congr_fun hD_m hcov_eq, setIntegral_congr_set hD_ae]
    rw [integral_sub hF_int_Ioc hL_v0_int, integral_congr_ae hL_v0_ae,
      ← hact_eq, ← intervalIntegral.integral_of_le hab.le]
    exact sub_nonneg.mpr hact_le
  have hint_zero : (∫ s in Ioc a b,
      (-ψ s * (⟪gradient (fun u ↦ L (s, γ s, u)) (v₀ s), v₀ s⟫_ℝ - L (s, γ s, v₀ s)) +
        g_int s * deriv (fun τ ↦ L (τ, γ s, v₀ s)) s)) = 0 :=
    eq_zero_of_tendsto_inv_mul_nonneg' (δ := 1 / 2) (by norm_num) hvar_nonneg
      fun seq hseq_le hseq_ne hseq_lim ↦ by
        simp_rw [← integral_const_mul]
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ C₀ + C₁ * (L (s, γ s, v₀ s) - m₀ + 1))
          (fun n ↦ aestronglyMeasurable_const.mul (hmeas_diff (seq n)))
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add
            (((hL_v0_int.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).add
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul C₁))
          (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_))
          (Eventually.of_forall fun s ↦ ?_)
        · rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, ← div_eq_inv_mul,
            div_le_iff₀ (abs_pos.mpr (hseq_ne n)), mul_comm _ |seq n|]
          exact hbound_dom (hseq_le n) hs
        · have hd0 := hasDerivAt_nonaut_reparam_integrand hL s (γ s) (v₀ s) (ψ s) (g_int s) 0
            (by norm_num)
          simp only [zero_mul, add_zero, inv_one, one_smul, one_mul] at hd0
          exact ((hasDerivAt_iff_tendsto_slope.mp hd0).comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
            Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (hseq_ne n)⟩)).congr
            fun n ↦ by simp [F_eps, Function.comp_apply, slope_def_field, div_eq_inv_mul]
  let dtL : ℝ → ℝ := fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s
  let J : ℝ → ℝ := fun s ↦ ∫ r in a..s, dtL r
  have hdt_ii : IntervalIntegrable dtL volume a b := hdt_int
  have hJ_ac : AbsolutelyContinuousOnInterval J a b :=
    hdt_ii.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
  have hg_ac : AbsolutelyContinuousOnInterval g_int a b :=
    hψ_int.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)
  have hg_deriv : ∀ᵐ s ∂volume, s ∈ uIoc a b → HasDerivAt g_int (ψ s) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hψ_int.locallyIntegrable] with s hs _
    exact hs a
  have hJ_deriv : ∀ᵐ s ∂volume, s ∈ uIoc a b → HasDerivAt J (dtL s) s := by
    have hloc : LocallyIntegrable (Set.indicator (Ioc a b) dtL) volume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hdt_ii.1).locallyIntegrable
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc,
      show ∀ᵐ s ∂volume, s ≠ b by simp [ae_iff]] with s hs hne hmem
    rw [uIoc_of_le hab.le] at hmem; have hs_Ioo : s ∈ Ioo a b := ⟨hmem.1, hmem.2.lt_of_ne hne⟩
    have hhd := hs a; rw [Set.indicator_of_mem hmem] at hhd
    refine hhd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs_Ioo.1 hs_Ioo.2] with r hr
    rw [intervalIntegral.integral_of_le hr.1.le, setIntegral_congr_fun measurableSet_Ioc
      (fun τ hτ ↦ Set.indicator_of_mem (Ioc_subset_Ioc_right hr.2.le hτ) _),
      ← intervalIntegral.integral_of_le hr.1.le]
  have hibp := hg_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hJ_ac hg_deriv hJ_deriv
  rw [show g_int b = 0 by simp [g_int, hψ_zero], show g_int a = 0 by simp [g_int],
    zero_mul, zero_mul, sub_zero, zero_sub,
    intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le] at hibp
  have hE_c : Continuous (fun z : ℝ × E × E ↦
      ⟪gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2, z.2.2⟫_ℝ - L z) :=
    ((continuous_gradV' hL.contDiff).inner (continuous_snd.comp continuous_snd)).sub
      hL.contDiff.continuous
  let t1 : ℝ → ℝ := fun s ↦
    -ψ s * (⟪gradient (fun u ↦ L (s, γ s, u)) (v₀ s), v₀ s⟫_ℝ - L (s, γ s, v₀ s))
  have ht1_m : AEStronglyMeasurable t1 (volume.restrict (Ioc a b)) :=
    (hψ_m.neg.aestronglyMeasurable).mul (hE_c.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk hv₀_sm.aestronglyMeasurable)))
  have ht1_int : IntegrableOn t1 (Ioc a b) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top ht1_m (B * (2 * M) + B)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]; dsimp only [t1]
        by_cases hsS : s ∈ S
        · rw [abs_mul, abs_neg]
          exact (mul_le_mul (hψ_bdd s) (abs_nonaut_lagrangianEnergy_le hL hB_nn hB
            (Ioc_subset_Icc_self hs) (hRx s (Ioc_subset_Icc_self hs))
            (hsS.2.trans (by linarith))) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · rw [hψ_supp s hsS, neg_zero, zero_mul, abs_zero]; positivity))
  have ht2_int : IntegrableOn (fun s ↦ g_int s * dtL s) (Ioc a b) volume :=
    ((hdt_ii.1.congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_mul hg_c.continuousOn
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have ht3_int : IntegrableOn (fun s ↦ ψ s * J s) (Ioc a b) volume := by
    have hJ_c : ContinuousOn J (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hJ_ac.continuousOn
    obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_c
    have hψJ_m : AEStronglyMeasurable (fun s ↦ ψ s * J s) (volume.restrict (Ioc a b)) :=
      hψ_m.aestronglyMeasurable.mul
        ((hJ_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    exact IntegrableOn.of_bound measure_Ioc_lt_top hψJ_m (max MJ 0)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hψ_bdd s)
          ((hMJ s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
  rw [integral_add ht1_int ht2_int, hibp] at hint_zero
  have hS_eq : (∫ s in S,
      ψ s * (⟪gradient (fun u ↦ L (s, γ s, u)) (v₀ s), v₀ s⟫_ℝ - L (s, γ s, v₀ s) + J s)) =
      -∫ s in Ioc a b, (t1 s - ψ s * J s) := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hS_sub
      (fun s hs ↦ by simp only [hψ_supp s hs.2, zero_mul]), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp only [t1]; ring
  rw [hS_eq, integral_sub ht1_int ht3_int, neg_sub]
  linarith

/-- **Nonautonomous Du Bois-Reymond energy balance identity**:
along any minimal curve `γ` of `IsNonautonomousTonelliOn L a b` (`a < b`), the partial time
derivative `s ↦ ∂_t L(s, γ s, γ' s)` is interval integrable on `[a, b]` and the energy plus
accumulated time-derivative integral is almost everywhere constant on `(a, b)`. -/
theorem IsNonautonomousTonelliOn.exists_ae_energy_eq_add_integral {L : ℝ × E × E → ℝ} {a b : ℝ}
    (hL : IsNonautonomousTonelliOn L a b) (hab : a < b) {x y : E} {γ : ℝ → E}
    (hγ : IsNonautonomousActionCurve L a b x y γ)
    (hmin : (∫ t in a..b, L (t, γ t, deriv γ t)) = nonautonomousMinimalAction L a b x y) :
    IntervalIntegrable (fun s ↦ deriv (fun τ ↦ L (τ, γ s, deriv γ s)) s) volume a b ∧
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Ioo a b),
        ⟪gradient (fun u ↦ L (s, γ s, u)) (deriv γ s), deriv γ s⟫_ℝ - L (s, γ s, deriv γ s) +
          (∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, deriv γ r)) r) = c := by
  obtain ⟨Rx, _, hRx⟩ := exists_norm_bound_on_Icc' hab hγ.1
  obtain ⟨m₀, hm₀⟩ := hL.exists_lower_bound
  obtain ⟨K_t, hK_t, hbd_t⟩ := hL.exists_time_deriv_bound
  obtain ⟨hK₁, hgron⟩ := hL.gronwall_lagrangian_bound hm₀ hK_t hbd_t
  set K₁ : ℝ := K_t * (|m₀| + 1) + 1
  set M_exp : ℝ := Real.exp (K₁ * (b - a))
  have hv_asm := hγ.1.integrableOn_deriv_Ioc.aestronglyMeasurable
  set v₀ := hv_asm.mk (deriv γ)
  have hv₀_sm : StronglyMeasurable v₀ := hv_asm.stronglyMeasurable_mk
  have hv₀_ae : v₀ =ᵐ[volume.restrict (Ioc a b)] deriv γ := hv_asm.ae_eq_mk.symm
  have hγ_c : ContinuousOn γ (Ioc a b) :=
    hγ.1.continuousOn.mono (Ioc_subset_Icc_self.trans (uIcc_of_le hab.le).symm.subset)
  let dtL_fun : ℝ × E × E → ℝ := fun z ↦
    fderiv ℝ L z (1, (0 : E), (0 : E))
  have hdtL_eq : ∀ z : ℝ × E × E, deriv (fun τ ↦ L (τ, z.2.1, z.2.2)) z.1 = dtL_fun z := by
    rintro ⟨t, q, v⟩
    have hhd : HasDerivAt (fun τ ↦ L (τ, q, v)) (dtL_fun (t, q, v)) t :=
      (hL.contDiff.differentiable (by norm_num) (t, q, v)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk ((hasDerivAt_const t q).prodMk (hasDerivAt_const t v)))
    exact hhd.deriv
  have hdtL_c : Continuous dtL_fun :=
    ((hL.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hL_v0_int : IntegrableOn (fun s ↦ L (s, γ s, v₀ s)) (Ioc a b) volume :=
    hγ.2.2.2.1.congr_fun_ae (by filter_upwards [hv₀_ae] with s hs; rw [hs])
  have hdt_v0_m : AEStronglyMeasurable (fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s)
      (volume.restrict (Ioc a b)) := by
    have heq : (fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s) =
        fun s ↦ dtL_fun (s, γ s, v₀ s) := funext fun s ↦ hdtL_eq (s, γ s, v₀ s)
    rw [heq]
    exact hdtL_c.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
      ((hγ_c.aestronglyMeasurable measurableSet_Ioc).prodMk hv₀_sm.aestronglyMeasurable))
  have hdt_v0_int : IntegrableOn (fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s) (Ioc a b) volume := by
    have hdom_i : IntegrableOn
        (fun s ↦ K₁ * M_exp * (L (s, γ s, v₀ s) - m₀ + 1)) (Ioc a b) volume :=
      ((hL_v0_int.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul (K₁ * M_exp)
    exact hdom_i.mono' hdt_v0_m ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (hgron s (Ioc_subset_Icc_self hs) s (Ioc_subset_Icc_self hs) (γ s) (v₀ s)).2))
  have hdt_v0_ii : IntervalIntegrable (fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s) volume a b :=
    ⟨hdt_v0_int, by simp [Ioc_eq_empty_of_le hab.le]⟩
  have hdt_ae : (fun s ↦ deriv (fun τ ↦ L (τ, γ s, v₀ s)) s) =ᵐ[volume.restrict (Ioc a b)]
      fun s ↦ deriv (fun τ ↦ L (τ, γ s, deriv γ s)) s := by
    filter_upwards [hv₀_ae] with s hs; rw [hs]
  have hdt_ii : IntervalIntegrable (fun s ↦ deriv (fun τ ↦ L (τ, γ s, deriv γ s)) s) volume a b :=
    ⟨hdt_v0_int.congr_fun_ae hdt_ae, by simp [Ioc_eq_empty_of_le hab.le]⟩
  let J : ℝ → ℝ := fun s ↦ ∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, v₀ r)) r
  have hJ_c : ContinuousOn J (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      (hdt_v0_ii.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le hab.le]; exact ⟨le_rfl, hab.le⟩)).continuousOn
  obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ_c
  let E₀ : ℝ → ℝ := fun s ↦
    ⟪gradient (fun u ↦ L (s, γ s, u)) (v₀ s), v₀ s⟫_ℝ - L (s, γ s, v₀ s) + J s
  let S : ℕ → Set ℝ := fun n ↦ {r ∈ Ioo a b | ‖v₀ r‖ ≤ (n : ℝ)}
  have hS_m : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_Ioo.inter
    (measurableSet_le hv₀_sm.norm.measurable measurable_const)
  have hS_union : (⋃ n : ℕ, S n) = Ioo a b := Set.ext fun r ↦
    ⟨by rintro ⟨_, ⟨n, rfl⟩, hr⟩; exact hr.1,
      fun hr ↦ ⟨S ⌈‖v₀ r‖⌉₊, ⟨⌈‖v₀ r‖⌉₊, rfl⟩, ⟨hr, Nat.le_ceil _⟩⟩⟩
  have hE_c : Continuous (fun z : ℝ × E × E ↦
      ⟪gradient (fun u ↦ L (z.1, z.2.1, u)) z.2.2, z.2.2⟫_ℝ - L z) :=
    ((continuous_gradV' hL.contDiff).inner (continuous_snd.comp continuous_snd)).sub
      hL.contDiff.continuous
  have hE₀_const : ∀ n : ℕ, volume (S n) ≠ 0 →
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (S n), E₀ s = c := by
    intro n hn_pos
    obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_closedBall Rx (n : ℝ)
    set K₀ := (B * (n : ℝ) + B) + max MJ 0; have hS_sub : S n ⊆ Ioo a b := fun _ hr ↦ hr.1
    have hE₀_bdd : ∀ s ∈ S n, |E₀ s| ≤ K₀ := fun s hs ↦ by
      have hsIcc := Ioo_subset_Icc_self hs.1
      exact (abs_add_le _ _).trans (add_le_add
        (abs_nonaut_lagrangianEnergy_le hL hB_nn hB hsIcc (hRx s hsIcc) hs.2)
        ((hMJ s hsIcc).trans (le_max_left _ _)))
    have hE₀_m : AEStronglyMeasurable E₀ (volume.restrict (S n)) :=
      (hE_c.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
        (((hγ_c.mono (hS_sub.trans Ioo_subset_Ioc_self)).aestronglyMeasurable
          (hS_m n)).prodMk hv₀_sm.aestronglyMeasurable))).add
        ((hJ_c.mono (hS_sub.trans Ioo_subset_Icc_self)).aestronglyMeasurable (hS_m n))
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
    have hstat := nonaut_energy_integral_eq_zero hL hab hγ hmin hv₀_sm hv₀_ae hRx
      (Nat.cast_nonneg n) hψ'_m (fun s ↦ abs_le.mpr
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) hψ'_zero_out (by
        rw [intervalIntegral.integral_of_le hab.le,
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
            (hS_sub.trans Ioo_subset_Ioc_self) (fun s hs ↦ hψ'_zero_out s hs.2),
          integral_congr_ae hψ'_eq, integral_const_mul, hmean_zero, mul_zero]) hdt_v0_ii
    have h2 : (∫ s in S n, (E₀ s - c) * E₀ s) = 0 := by
      have h1 : (∫ s in S n, K⁻¹ * ((E₀ s - c) * E₀ s)) = 0 := by
        rw [← hstat]
        exact integral_congr_ae (by
          filter_upwards [hψ'_eq] with s hs; simp only [E₀, J] at hs ⊢; rw [hs, mul_assoc])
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
    have h0 : volume (Ioo a b) = 0 := hS_union ▸ measure_iUnion_null hall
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
  have hE₀_Ioo : ∀ᵐ s ∂volume.restrict (Ioo a b), E₀ s = c := by
    rw [← hS_union, ae_restrict_iff' (MeasurableSet.iUnion hS_m)]
    filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' (hS_m n)).mp (hE₀_all n)] with s hs
    rintro ⟨_, ⟨n, rfl⟩, hsn⟩; exact hs n hsn
  refine ⟨hdt_ii, c, ?_⟩
  filter_upwards [hE₀_Ioo, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hv₀_ae,
    ae_restrict_mem measurableSet_Ioo] with s h1 h2 hsIoo
  have hJ_eq : J s = ∫ r in a..s, deriv (fun τ ↦ L (τ, γ r, deriv γ r)) r := by
    dsimp only [J]
    rw [intervalIntegral.integral_of_le hsIoo.1.le, intervalIntegral.integral_of_le hsIoo.1.le]
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_right hsIoo.2.le) hdt_ae)
  dsimp only [E₀] at h1
  rw [← h2, ← hJ_eq]; exact h1

end NonautonomousEnergy

end Variational
