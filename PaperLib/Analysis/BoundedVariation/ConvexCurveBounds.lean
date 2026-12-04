/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BoundedVariation.Polygonal.ConvexVariation
public import PaperLib.Analysis.Convex.DifferenceConvex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Closed-Curve Derivative Variation Bounds for Convex and DC Functions

Quantitative derivative total variation bounds along Lipschitz curves and closed Lipschitz curves
for globally convex functions and difference-of-convex (DC) functions on finite-dimensional real
inner product spaces, via inscribed `IntervalSubdivision.piecewiseLinear` approximations.

## Main declarations

* `Convex.eDerivVariationOn_piecewiseLinear_le`: derivative total variation of any inscribed
  polygonal curve `P.piecewiseLinear r` does not exceed `Analysis.eDerivVariationOn r a b`.
* `Convex.eDerivVariationOn_comp_sub_convex_le_of_subgradients`,
  `Convex.eDerivVariationOn_comp_convex_le_of_subgradients`: explicit `4 * (M₁ + M₂)` and `4 * M`
  closed-curve derivative variation bounds in terms of uniform supporting subgradient bounds on
  `convexHull ℝ D`.
* `Convex.eDerivVariationOn_comp_sub_convex_le_of_closed`,
  `Convex.eDerivVariationOn_comp_convex_le_of_closed`: existential closed-curve derivative variation
  bounds on bounded domains `D`.
* `Convex.eDerivVariationOn_comp_convex_bound`: affine-in-variation derivative variation bound
  (non-strict and strict when finite) for a globally convex function along closed Lipschitz curves.
* `Convex.IsDifferenceConvexOn.eDerivVariationOn_comp_bound`,
  `Convex.IsDifferenceConvexOn.derivVariationOn_comp_bound`: extended and real-valued derivative
  variation bounds for difference-of-convex functions on bounded sets.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Convex

/-! ### Inscribed polygonal variation monotonicity and closed-curve bounds -/

section ClosedCurveVariation

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma ae_differentiableAt_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ → E} {a b : ℝ} (hab : a < b)
    (hae : ∀ᵐ t ∂volume, t ∈ Set.uIcc a b → DifferentiableAt ℝ r t) :
    ∀ᵐ θ ∂volume, θ ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ r (a + (b - a) * θ) := by
  let Δ := b - a
  have hΔ : Δ ≠ 0 := (sub_pos.mpr hab).ne'
  let N : Set ℝ := {t | ¬ (t ∈ Set.Icc a b → DifferentiableAt ℝ r t)}
  have hN : volume N = 0 := by
    rw [← ae_iff]
    simpa [Set.uIcc_of_le hab.le] using hae
  let φ : ℝ → ℝ := fun θ ↦ a + Δ * θ
  have hpre : {θ | ¬ (θ ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ r (φ θ))} ⊆ φ ⁻¹' N := by
    intro θ hθ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_imp, N] at hθ ⊢
    exact ⟨⟨by nlinarith [hθ.1.1, sub_pos.mpr hab], by nlinarith [hθ.1.2, sub_pos.mpr hab]⟩, hθ.2⟩
  have hpre_null : volume (φ ⁻¹' N) = 0 := by
    have hpre_eq : φ ⁻¹' N = (Δ * ·) ⁻¹' ((a + ·) ⁻¹' N) := rfl
    rw [hpre_eq, Real.volume_preimage_mul_left hΔ, measure_preimage_add volume a N, hN, mul_zero]
  exact ae_iff.mpr (measure_mono_null hpre hpre_null)

/-- For any strict finite subdivision `P : IntervalSubdivision a b` and any Lipschitz curve
`r : ℝ → E` on `[a, b]` in finite dimensions, the inscribed polygonal interpolant
`P.piecewiseLinear r` satisfies `eDerivVariationOn (P.piecewiseLinear r) a b ≤
eDerivVariationOn r a b`. -/
theorem eDerivVariationOn_piecewiseLinear_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (P : IntervalSubdivision a b) (hstrict : StrictMono P.pts)
    {r : ℝ → E} {K : ℝ≥0} (hr_lip : LipschitzOnWith K r (Set.Icc a b)) :
    Analysis.eDerivVariationOn (P.piecewiseLinear r) a b ≤
      Analysis.eDerivVariationOn r a b := by
  by_cases htop : Analysis.eDerivVariationOn r a b = ⊤
  · rw [htop]; exact le_top
  let u : Fin P.n → E := fun k ↦
    (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
  have hsk : ∀ k : Fin P.n, P.pts k.castSucc < P.pts k.succ :=
    fun k ↦ hstrict Fin.castSucc_lt_succ
  have hac : ∀ k : Fin P.n, AbsolutelyContinuousOnInterval r (P.pts k.castSucc) (P.pts k.succ) := by
    intro k
    have hsub : Set.uIcc (P.pts k.castSucc) (P.pts k.succ) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le (P.pts_castSucc_le_succ k)]
      exact fun t ht ↦
        ⟨(P.pts_mem_Icc k.castSucc).1.trans ht.1, ht.2.trans (P.pts_mem_Icc k.succ).2⟩
    exact (hr_lip.mono hsub).absolutelyContinuousOnInterval
  have hu_int : ∀ k : Fin P.n,
      u k = ∫ θ in (0 : ℝ)..1,
        deriv r (P.pts k.castSucc + (P.pts k.succ - P.pts k.castSucc) * θ) := by
    intro k
    have hΔ : P.pts k.succ - P.pts k.castSucc ≠ 0 := (sub_pos.mpr (hsk k)).ne'
    have hftc := (hac k).integral_deriv_eq_sub_of_finiteDimensional
    rw [intervalIntegral.integral_comp_add_mul (deriv r) hΔ (P.pts k.castSucc)]
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
    rw [hftc]
  have hint_u : ∀ k : Fin P.n,
      IntervalIntegrable (fun θ ↦
        deriv r (P.pts k.castSucc + (P.pts k.succ - P.pts k.castSucc) * θ)) volume 0 1 := by
    intro k
    have hΔ : P.pts k.succ - P.pts k.castSucc ≠ 0 := (sub_pos.mpr (hsk k)).ne'
    have hint1 := (hac k).intervalIntegrable_deriv_of_finiteDimensional
    have hint2 := hint1.comp_add_left (P.pts k.castSucc)
    rw [sub_self] at hint2
    have hint3 := hint2.comp_mul_left (c := P.pts k.succ - P.pts k.castSucc)
    simpa [div_self hΔ, zero_div] using hint3
  have hae_all : ∀ᵐ θ ∂volume, θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ k : Fin P.n,
        DifferentiableAt ℝ r (P.pts k.castSucc + (P.pts k.succ - P.pts k.castSucc) * θ) := by
    have hae_fin : ∀ k : Fin P.n, ∀ᵐ θ ∂volume, θ ∈ Set.Ioo (0 : ℝ) 1 →
        DifferentiableAt ℝ r (P.pts k.castSucc + (P.pts k.succ - P.pts k.castSucc) * θ) :=
      fun k ↦ ae_differentiableAt_comp_affine (hsk k)
        (hac k).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    exact (ae_all_iff.mpr hae_fin).mono fun θ hθ hmem k ↦ hθ k hmem
  let V_r : ℝ := (Analysis.eDerivVariationOn r a b).toReal
  have hVr_eq : ENNReal.ofReal V_r = Analysis.eDerivVariationOn r a b :=
    ENNReal.ofReal_toReal htop
  let F : ℝ → ℝ := fun θ ↦
    ∑ i : Fin (P.n - 1),
      let k₀ : Fin P.n := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩
      let k₁ : Fin P.n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
      ‖deriv r (P.pts k₁.castSucc + (P.pts k₁.succ - P.pts k₁.castSucc) * θ) -
        deriv r (P.pts k₀.castSucc + (P.pts k₀.succ - P.pts k₀.castSucc) * θ)‖
  have hF_int : IntervalIntegrable F volume 0 1 := by
    refine intervalIntegrable_finset_sum Finset.univ _ fun i _ ↦ ?_
    let k₀ : Fin P.n := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩
    let k₁ : Fin P.n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
    exact ((hint_u k₁).sub (hint_u k₀)).norm
  have hF_ae : ∀ᵐ θ ∂volume, θ ∈ Set.Icc (0 : ℝ) 1 → F θ ≤ V_r := by
    have hne0 : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    have hne1 : ∀ᵐ θ ∂volume, θ ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hae_all, hne0, hne1] with θ hθ h0 h1 hIcc
    have hIoo : θ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hIcc.1 (Ne.symm h0), lt_of_le_of_ne hIcc.2 h1⟩
    let τ : ℕ → ℝ := fun k ↦
      if h : k < P.n then
        let kf : Fin P.n := ⟨k, h⟩
        P.pts kf.castSucc + (P.pts kf.succ - P.pts kf.castSucc) * θ
      else b
    have hτ_mono : MonotoneOn τ (Set.Iic (P.n - 1)) := by
      intro i _ j hj_mem hij
      rcases eq_or_lt_of_le hij with rfl | hij_lt
      · exact le_rfl
      · have hj_lt : j < P.n := lt_of_le_of_lt hj_mem (Nat.pred_lt P.hn.ne')
        have hi_lt : i < P.n := hij_lt.trans hj_lt
        let ki : Fin P.n := ⟨i, hi_lt⟩
        let kj : Fin P.n := ⟨j, hj_lt⟩
        have hτi : τ i < P.pts ki.succ := by
          simp only [τ, hi_lt, ↓reduceDIte]
          nlinarith [hsk ki, hIoo.2]
        have hτj : P.pts kj.castSucc < τ j := by
          simp only [τ, hj_lt, ↓reduceDIte]
          nlinarith [hsk kj, hIoo.1]
        have hle_s : P.pts ki.succ ≤ P.pts kj.castSucc :=
          P.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij_lt))
        linarith
    have hτ_mem : ∀ k ≤ P.n - 1, τ k ∈ {t ∈ Set.Ioo a b | DifferentiableAt ℝ r t} := by
      intro k hk
      have hk_lt : k < P.n := lt_of_le_of_lt hk (Nat.pred_lt P.hn.ne')
      let kf : Fin P.n := ⟨k, hk_lt⟩
      have h0k : a ≤ P.pts kf.castSucc := (P.pts_mem_Icc kf.castSucc).1
      have hkT : P.pts kf.succ ≤ b := (P.pts_mem_Icc kf.succ).2
      have hτ_gt : P.pts kf.castSucc < τ k := by
        simp only [τ, hk_lt, ↓reduceDIte]
        nlinarith [hsk kf, hIoo.1]
      have hτ_lt : τ k < P.pts kf.succ := by
        simp only [τ, hk_lt, ↓reduceDIte]
        nlinarith [hsk kf, hIoo.2]
      refine ⟨⟨lt_of_le_of_lt h0k hτ_gt, lt_of_lt_of_le hτ_lt hkT⟩, ?_⟩
      simpa only [τ, hk_lt, ↓reduceDIte] using hθ hIoo kf
    have hsum_enn := eVariationOn.sum_le_of_monotoneOn_Iic (f := deriv r) hτ_mono hτ_mem
    have hsum_eq : (∑ k ∈ Finset.range (P.n - 1), edist (deriv r (τ (k + 1))) (deriv r (τ k))) =
        ENNReal.ofReal (F θ) := by
      rw [← Fin.sum_univ_eq_sum_range, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
      have hi1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
      simp only [τ, hi0, hi1, ↓reduceDIte, edist_dist, dist_eq_norm]
    rw [← Analysis.eDerivVariationOn_def, hsum_eq, ← hVr_eq] at hsum_enn
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsum_enn
  have hF_int_le : ∫ θ in (0 : ℝ)..1, F θ ≤ V_r := by
    have hle := intervalIntegral.integral_mono_ae_restrict zero_le_one hF_int
      intervalIntegrable_const ((ae_restrict_iff' measurableSet_Icc).mpr hF_ae)
    simpa using hle
  have hVP_real :
      ∑ i : Fin (P.n - 1),
        ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
          u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖ ≤ V_r := by
    calc ∑ i : Fin (P.n - 1),
          ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
            u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖
        ≤ ∑ i : Fin (P.n - 1), ∫ θ in (0 : ℝ)..1,
            let k₀ : Fin P.n := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩
            let k₁ : Fin P.n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
            ‖deriv r (P.pts k₁.castSucc + (P.pts k₁.succ - P.pts k₁.castSucc) * θ) -
              deriv r (P.pts k₀.castSucc + (P.pts k₀.succ - P.pts k₀.castSucc) * θ)‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let k₀ : Fin P.n := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩
          let k₁ : Fin P.n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
          dsimp only
          rw [hu_int k₁, hu_int k₀, ← intervalIntegral.integral_sub (hint_u k₁) (hint_u k₀)]
          exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ θ in (0 : ℝ)..1, F θ := by
          refine (intervalIntegral_finset_sum Finset.univ _ fun i _ ↦ ?_).symm
          let k₀ : Fin P.n := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩
          let k₁ : Fin P.n := ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
          exact ((hint_u k₁).sub (hint_u k₀)).norm
      _ ≤ V_r := hF_int_le
  calc Analysis.eDerivVariationOn (P.piecewiseLinear r) a b
      ≤ ∑ i : Fin (P.n - 1),
          edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
            (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩) :=
        P.eDerivVariationOn_piecewiseLinear_le_sum r
    _ = ENNReal.ofReal
          (∑ i : Fin (P.n - 1),
            ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
              u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal V_r := ENNReal.ofReal_le_ofReal hVP_real
    _ = Analysis.eDerivVariationOn r a b := hVr_eq

private lemma exists_subdivision_around_points {n : ℕ} (hn : 0 < n) {T : ℝ}
    {t : ℕ → ℝ} (ht_strict : StrictMonoOn t (Set.Iic n)) (ht_mem : ∀ j ≤ n, t j ∈ Set.Ioo 0 T)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (P : IntervalSubdivision 0 T) (δ : ℝ),
      StrictMono P.pts ∧ 0 < δ ∧ δ < δ₀ ∧
      (∀ j ≤ n, ∃ _ : 3 * j + 3 < P.n + 1,
        P.pts ⟨3 * j + 1, by omega⟩ = t j - δ ∧
        P.pts ⟨3 * j + 2, by omega⟩ = t j ∧
        P.pts ⟨3 * j + 3, by omega⟩ = t j + δ) := by
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  let gap : ℝ := (Finset.range n).inf' hne fun j ↦ t (j + 1) - t j
  have hgap_pos : 0 < gap := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    exact sub_pos.mpr (ht_strict (Nat.le_of_lt hj_lt) (Nat.succ_le_of_lt hj_lt)
      (Nat.lt_succ_self j))
  have hgap_le : ∀ j < n, gap ≤ t (j + 1) - t j := fun j hj ↦
    Finset.inf'_le (fun i ↦ t (i + 1) - t i) (Finset.mem_range.mpr hj)
  have ht0_pos : 0 < t 0 := (ht_mem 0 (Nat.zero_le n)).1
  have hTn_pos : 0 < T - t n := sub_pos.mpr (ht_mem n le_rfl).2
  let δ : ℝ := min (δ₀ / 2) (min (t 0 / 2) (min ((T - t n) / 2) (gap / 3)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    positivity
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_t0 : δ < t 0 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht0_pos)
  have hδ_Tn : δ < T - t n :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _) |>.trans_lt
      (half_lt_self hTn_pos)
  have hδ_gap : ∀ j < n, 2 * δ < t (j + 1) - t j := by
    intro j hj
    have h1 : δ ≤ gap / 3 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : gap ≤ t (j + 1) - t j := hgap_le j hj
    linarith
  let m : ℕ := 3 * (n + 1) + 1
  let s : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if m ≤ k then T
    else if (k - 1) % 3 = 0 then t ((k - 1) / 3) - δ
    else if (k - 1) % 3 = 1 then t ((k - 1) / 3)
    else t ((k - 1) / 3) + δ
  have hs_1 : ∀ j ≤ n, s (3 * j + 1) = t j - δ := by
    intro j hj
    dsimp [s, m]
    have hge : ¬ 3 * (n + 1) + 1 ≤ 3 * j + 1 := by omega
    have hmod0 : (3 * j) % 3 = 0 := by omega
    have hdiv : (3 * j) / 3 = j := by omega
    simp only [↓reduceIte, hge, hmod0, hdiv]
  have hs_2 : ∀ j ≤ n, s (3 * j + 2) = t j := by
    intro j hj
    dsimp [s, m]
    have hge : ¬ 3 * (n + 1) + 1 ≤ 3 * j + 2 := by omega
    have hmod1 : (3 * j + 1) % 3 = 1 := by omega
    have hdiv : (3 * j + 1) / 3 = j := by omega
    simp only [↓reduceIte, hge, hmod1, hdiv]
    rfl
  have hs_3 : ∀ j ≤ n, s (3 * j + 3) = t j + δ := by
    intro j hj
    dsimp [s, m]
    have hdiv : (3 * j + 2) / 3 = j := by omega
    have hge : ¬ 3 * (n + 1) + 1 ≤ 3 * j + 3 := by omega
    have hne0 : ¬ (3 * j + 2) % 3 = 0 := by omega
    have hne1 : ¬ (3 * j + 2) % 3 = 1 := by omega
    simp only [↓reduceIte, hge, hne0, hne1, hdiv]
  have hs_last : s m = T := by
    dsimp [s, m]
    split_ifs <;> first | rfl | omega
  have hs_step : ∀ k < m, s k < s (k + 1) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · have h0 : s 0 = 0 := rfl
      have h1 : s 1 = t 0 - δ := hs_1 0 (Nat.zero_le n)
      linarith
    · rcases eq_or_ne k (3 * n + 3) with rfl | hklast
      · have h1 : s (3 * n + 3) = t n + δ := hs_3 n le_rfl
        have h2 : s (3 * n + 3 + 1) = T := hs_last
        linarith
      · obtain ⟨j, hj, hcases⟩ :
            ∃ j ≤ n, k = 3 * j + 1 ∨ k = 3 * j + 2 ∨ (j < n ∧ k = 3 * j + 3) := by
          refine ⟨(k - 1) / 3, by omega, ?_⟩
          have hrem : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
          rcases hrem with h0 | h1 | h2
          · left; omega
          · right; left; omega
          · right; right; exact ⟨by omega, by omega⟩
        rcases hcases with rfl | rfl | ⟨hjn, rfl⟩
        · rw [hs_1 j hj, hs_2 j hj]; linarith
        · rw [hs_2 j hj, hs_3 j hj]; linarith
        · have h1 : 3 * j + 3 + 1 = 3 * (j + 1) + 1 := by omega
          rw [h1, hs_3 j hj, hs_1 (j + 1) (Nat.succ_le_of_lt hjn)]
          linarith [hδ_gap j hjn]
  let pts : Fin (m + 1) → ℝ := fun k ↦ s k.1
  have hpts_strict : StrictMono pts :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ hs_step k.1 k.2
  let P : IntervalSubdivision 0 T :=
    { n := m
      hn := by omega
      pts := pts
      monotone := hpts_strict.monotone
      pts_zero := rfl
      pts_last := hs_last }
  refine ⟨P, δ, hpts_strict, hδ_pos, hδ_lt, fun j hj ↦ ?_⟩
  have hm : 3 * j + 3 < m + 1 := by omega
  exact ⟨hm, hs_1 j hj, hs_2 j hj, hs_3 j hj⟩

/-- **Explicit closed-curve derivative variation bound for differences of convex functions**: if `f`
agrees on `D` with `g₁ - g₂` for globally convex `g₁, g₂` whose supporting subgradients on
`convexHull ℝ D` are bounded by `M₁` and `M₂` respectively, then for every closed Lipschitz curve
`r : [0, T] → D` (`r 0 = r T`),
`eDerivVariationOn (f ∘ r) 0 T ≤ ENNReal.ofReal (4 * (M₁ + M₂)) * eDerivVariationOn r 0 T`. -/
theorem eDerivVariationOn_comp_sub_convex_le_of_subgradients
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f g₁ g₂ : E → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hg₂ : ConvexOn ℝ Set.univ g₂) (hf_eq : Set.EqOn f (g₁ - g₂) D)
    {M₁ M₂ : ℝ}
    (hsub₁ : ∀ x ∈ convexHull ℝ D, ∃ p : E, ‖p‖ ≤ M₁ ∧ ∀ y : E, g₁ x + inner ℝ (y - x) p ≤ g₁ y)
    (hsub₂ : ∀ x ∈ convexHull ℝ D, ∃ p : E, ‖p‖ ≤ M₂ ∧ ∀ y : E, g₂ x + inner ℝ (y - x) p ≤ g₂ y)
    {T : ℝ} {r : ℝ → E} {K : ℝ≥0}
    (hrD : Set.MapsTo r (Set.Icc 0 T) D) (hclosed : r 0 = r T)
    (hr_lip : LipschitzOnWith K r (Set.Icc 0 T)) :
    Analysis.eDerivVariationOn (f ∘ r) 0 T ≤
      ENNReal.ofReal (4 * (M₁ + M₂)) * Analysis.eDerivVariationOn r 0 T := by
  by_cases htop : Analysis.eDerivVariationOn r 0 T = ⊤
  · rw [Analysis.eDerivVariationOn_def, eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, t, _, ht_mem⟩ ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have ht0 := ht_mem 0 (Nat.zero_le n)
      have hT_pos : 0 < T := ht0.1.1.trans ht0.1.2
      have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
      obtain ⟨p₁, hp₁, _⟩ := hsub₁ (r 0) (subset_convexHull ℝ D (hrD h0T))
      obtain ⟨p₂, hp₂, _⟩ := hsub₂ (r 0) (subset_convexHull ℝ D (hrD h0T))
      have hM₁ : 0 ≤ M₁ := (norm_nonneg p₁).trans hp₁
      have hM₂ : 0 ≤ M₂ := (norm_nonneg p₂).trans hp₂
      by_cases hM0 : M₁ + M₂ = 0
      · have hM10 : M₁ = 0 := by linarith
        have hM20 : M₂ = 0 := by linarith
        have hconst : ∀ x ∈ D, f x = f (r 0) := by
          intro x hx
          obtain ⟨q₁, hq₁, hq₁_sub⟩ := hsub₁ x (subset_convexHull ℝ D hx)
          obtain ⟨q₂, hq₂, hq₂_sub⟩ := hsub₂ x (subset_convexHull ℝ D hx)
          have hq10 : q₁ = 0 := norm_le_zero_iff.mp (hM10 ▸ hq₁)
          have hq20 : q₂ = 0 := norm_le_zero_iff.mp (hM20 ▸ hq₂)
          have h1a : g₁ x ≤ g₁ (r 0) := by simpa [hq10] using hq₁_sub (r 0)
          have h1b : g₁ (r 0) ≤ g₁ x := by
            obtain ⟨p₁', hp₁', hp₁'_sub⟩ := hsub₁ (r 0) (subset_convexHull ℝ D (hrD h0T))
            have hp10'' : p₁' = 0 := norm_le_zero_iff.mp (hM10 ▸ hp₁')
            simpa [hp10''] using hp₁'_sub x
          have h2a : g₂ x ≤ g₂ (r 0) := by simpa [hq20] using hq₂_sub (r 0)
          have h2b : g₂ (r 0) ≤ g₂ x := by
            obtain ⟨p₂', hp₂', hp₂'_sub⟩ := hsub₂ (r 0) (subset_convexHull ℝ D (hrD h0T))
            have hp20'' : p₂' = 0 := norm_le_zero_iff.mp (hM20 ▸ hp₂')
            simpa [hp20''] using hp₂'_sub x
          rw [hf_eq hx, hf_eq (hrD h0T), Pi.sub_apply, Pi.sub_apply]
          linarith
        have hderiv0 : ∀ j ≤ n, deriv (f ∘ r) (t j) = 0 := by
          intro j hj
          have htj := (ht_mem j hj).1
          have hev : f ∘ r =ᶠ[𝓝 (t j)] fun _ ↦ f (r 0) := by
            refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds htj.1 htj.2) fun τ hτ ↦ ?_
            exact hconst (r τ) (hrD ⟨hτ.1.le, hτ.2.le⟩)
          rw [hev.deriv_eq, deriv_const]
        have hzero : ∑ j ∈ Finset.range n,
            edist (deriv (f ∘ r) (t (j + 1))) (deriv (f ∘ r) (t j)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj_lt : j < n := Finset.mem_range.mp hj
            rw [hderiv0 (j + 1) (Nat.succ_le_of_lt hj_lt),
              hderiv0 j (Nat.le_of_lt hj_lt), edist_self]
        rw [hzero]
        exact bot_le
      · have hpos : 0 < ENNReal.ofReal (4 * (M₁ + M₂)) :=
          ENNReal.ofReal_pos.mpr
            (by positivity [lt_of_le_of_ne (add_nonneg hM₁ hM₂) (Ne.symm hM0)])
        rw [htop, ENNReal.mul_top hpos.ne']
        exact le_top
  · let V_r : ℝ := (Analysis.eDerivVariationOn r 0 T).toReal
    have hVr_eq : ENNReal.ofReal V_r = Analysis.eDerivVariationOn r 0 T :=
      ENNReal.ofReal_toReal htop
    rw [Analysis.eDerivVariationOn_def, eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, t, ht_strict, ht_mem⟩ ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hT_pos : 0 < T := (ht_mem 0 (Nat.zero_le n)).1.1.trans (ht_mem 0 (Nat.zero_le n)).1.2
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
    obtain ⟨p₁, hp₁, _⟩ := hsub₁ (r 0) (subset_convexHull ℝ D (hrD h0T))
    obtain ⟨p₂, hp₂, _⟩ := hsub₂ (r 0) (subset_convexHull ℝ D (hrD h0T))
    have hM₁ : 0 ≤ M₁ := (norm_nonneg p₁).trans hp₁
    have hM₂ : 0 ≤ M₂ := (norm_nonneg p₂).trans hp₂
    have hsum_le : ∑ j ∈ Finset.range n,
        ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖ ≤ 4 * (M₁ + M₂) * V_r := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ε' : ℝ := ε / (2 * n)
      have hε' : 0 < ε' := by positivity
      have hδ_each : ∀ j : Fin (n + 1), ∃ δj > 0, ∀ h : ℝ, 0 < h → h < δj →
          ‖h⁻¹ * ((f ∘ r) (t j + h) - (f ∘ r) (t j)) - deriv (f ∘ r) (t j)‖ ≤ ε' ∧
          ‖h⁻¹ * ((f ∘ r) (t j - h) - (f ∘ r) (t j)) - (-deriv (f ∘ r) (t j))‖ ≤ ε' := by
        intro j
        have hd := (ht_mem j (Set.mem_Iic.mpr (Nat.le_of_lt_succ j.2))).2.hasDerivAt
        have hR := Metric.tendsto_nhdsWithin_nhds.mp
          (by simpa [smul_eq_mul] using hd.tendsto_slope_zero_right) ε' hε'
        have hL := Metric.tendsto_nhdsWithin_nhds.mp
          (by simpa [smul_eq_mul] using hd.tendsto_slope_zero_left) ε' hε'
        obtain ⟨δR, hδR, hR'⟩ := hR
        obtain ⟨δL, hδL, hL'⟩ := hL
        refine ⟨min δR δL, lt_min hδR hδL, fun h hh0 hhlt ↦ ⟨?_, ?_⟩⟩
        · have hdist : dist h 0 < δR := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
            exact hhlt.trans_le (min_le_left _ _)
          exact (Real.dist_eq _ _ ▸ hR' hh0 hdist).le
        · have hneg : -h < (0 : ℝ) := neg_lt_zero.mpr hh0
          have hdist : dist (-h) 0 < δL := by
            rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh0]
            exact hhlt.trans_le (min_le_right _ _)
          have h1 := hL' hneg hdist
          rw [Real.dist_eq] at h1
          have heq : (-h)⁻¹ * (f (r (t j + -h)) - f (r (t j))) - deriv (f ∘ r) (t j) =
              -(h⁻¹ * (f (r (t j - h)) - f (r (t j))) - (-deriv (f ∘ r) (t j))) := by
            rw [← sub_eq_add_neg]
            field_simp [hh0.ne']
            ring
          rw [heq, abs_neg, ← Real.norm_eq_abs] at h1
          exact h1.le
      choose δj hδj_pos hδj_bound using hδ_each
      let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
      have hδ₀_pos : 0 < δ₀ :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
      obtain ⟨P, δ, hP_strict, hδ_pos, hδ_lt, hP_cells⟩ :=
        exists_subdivision_around_points hn_pos ht_strict (fun j hj ↦ (ht_mem j hj).1) hδ₀_pos
      have hclosed_P : r (P.pts 0) = r (P.pts (Fin.last P.n)) := by
        rw [P.pts_zero, P.pts_last, hclosed]
      have hr_mem_P : ∀ k : Fin (P.n + 1), r (P.pts k) ∈ convexHull ℝ D := fun k ↦
        subset_convexHull ℝ D (hrD (P.pts_mem_Icc k))
      obtain ⟨v₁, hv₁_closed, hv₁_sub, hAB₁_fin, hcell₁⟩ :=
        cell_variation_bound_of_subgradients hg₁ P hP_strict hsub₁ hclosed_P hr_mem_P
      obtain ⟨v₂, hv₂_closed, hv₂_sub, hAB₂_fin, hcell₂⟩ :=
        cell_variation_bound_of_subgradients hg₂ P hP_strict hsub₂ hclosed_P hr_mem_P
      let u : Fin P.n → E := fun k ↦
        (P.pts k.succ - P.pts k.castSucc)⁻¹ • (r (P.pts k.succ) - r (P.pts k.castSucc))
      let V_P : ℝ := ∑ i : Fin (P.n - 1),
        ‖u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ -
          u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩‖
      have hVP_nonneg : 0 ≤ V_P := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hVP_enn : ENNReal.ofReal V_P ≤ Analysis.eDerivVariationOn r 0 T := by
        have h1 : ENNReal.ofReal V_P ≤ Analysis.eDerivVariationOn (P.piecewiseLinear r) 0 T := by
          have heq : ENNReal.ofReal V_P =
              ∑ i : Fin (P.n - 1),
                edist (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩)
                  (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [edist_dist, dist_eq_norm]
          exact heq ▸ P.sum_edist_velocity_le_eDerivVariationOn hP_strict r
        exact h1.trans (eDerivVariationOn_piecewiseLinear_le P hP_strict hr_lip)
      have hVP_le_Vr : V_P ≤ V_r := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, hVr_eq]
        exact hVP_enn
      let sN : ℕ → ℝ := fun k ↦ if h : k < P.n + 1 then P.pts ⟨k, h⟩ else T
      have hsN_eq : ∀ (k : ℕ) (hk : k < P.n + 1), sN k = P.pts ⟨k, hk⟩ := fun k hk ↦ by
        simp only [sN, hk, ↓reduceDIte]
      have hs_lt_succ : ∀ {k : ℕ} (hk : k < P.n), sN k < sN (k + 1) := fun {k} hk ↦ by
        rw [hsN_eq k (Nat.lt_succ_of_lt hk), hsN_eq (k + 1) (Nat.succ_lt_succ hk)]
        exact hP_strict (Fin.castSucc_lt_succ (i := ⟨k, hk⟩))
      let A₁ : ℕ → ℝ := fun k ↦
        if h : k < P.n then inner ℝ (u ⟨k, h⟩) (v₁ ⟨k, Nat.lt_succ_of_lt h⟩) else 0
      let B₁ : ℕ → ℝ := fun k ↦
        if h : k < P.n then inner ℝ (u ⟨k, h⟩) (v₁ ⟨k + 1, Nat.succ_lt_succ h⟩) else 0
      let A₂ : ℕ → ℝ := fun k ↦
        if h : k < P.n then inner ℝ (u ⟨k, h⟩) (v₂ ⟨k, Nat.lt_succ_of_lt h⟩) else 0
      let B₂ : ℕ → ℝ := fun k ↦
        if h : k < P.n then inner ℝ (u ⟨k, h⟩) (v₂ ⟨k + 1, Nat.succ_lt_succ h⟩) else 0
      have hAB₁ : ∀ k < P.n, A₁ k ≤ B₁ k := fun k hk ↦ by
        simp only [A₁, B₁, hk, ↓reduceDIte]
        exact hAB₁_fin ⟨k, hk⟩
      have hAB₂ : ∀ k < P.n, A₂ k ≤ B₂ k := fun k hk ↦ by
        simp only [A₂, B₂, hk, ↓reduceDIte]
        exact hAB₂_fin ⟨k, hk⟩
      have hcell₁_nat :
          (∑ k ∈ Finset.range P.n, (B₁ k - A₁ k)) +
              ∑ i ∈ Finset.range (P.n - 1), |A₁ (i + 1) - B₁ i| ≤ 3 * M₁ * V_P := by
        have hs1 : ∑ k ∈ Finset.range P.n, (B₁ k - A₁ k) =
            ∑ k : Fin P.n, (inner ℝ (u k) (v₁ k.succ) - inner ℝ (u k) (v₁ k.castSucc)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [A₁, B₁, k.2, ↓reduceDIte]
          rfl
        have hs2 : ∑ i ∈ Finset.range (P.n - 1), |A₁ (i + 1) - B₁ i| =
            ∑ i : Fin (P.n - 1),
              |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (v₁ ⟨i.1 + 1, by omega⟩) -
                inner ℝ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)
                  (v₁ ⟨i.1 + 1, by omega⟩)| := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
          have hi1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
          simp only [A₁, B₁, hi0, hi1, ↓reduceDIte]
        rw [hs1, hs2]
        exact hcell₁
      have hcell₂_nat :
          (∑ k ∈ Finset.range P.n, (B₂ k - A₂ k)) +
              ∑ i ∈ Finset.range (P.n - 1), |A₂ (i + 1) - B₂ i| ≤ 3 * M₂ * V_P := by
        have hs1 : ∑ k ∈ Finset.range P.n, (B₂ k - A₂ k) =
            ∑ k : Fin P.n, (inner ℝ (u k) (v₂ k.succ) - inner ℝ (u k) (v₂ k.castSucc)) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [A₂, B₂, k.2, ↓reduceDIte]
          rfl
        have hs2 : ∑ i ∈ Finset.range (P.n - 1), |A₂ (i + 1) - B₂ i| =
            ∑ i : Fin (P.n - 1),
              |inner ℝ (u ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) (v₂ ⟨i.1 + 1, by omega⟩) -
                inner ℝ (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)⟩)
                  (v₂ ⟨i.1 + 1, by omega⟩)| := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi0 : i.1 < P.n := Nat.lt_of_lt_of_le i.2 (Nat.pred_le P.n)
          have hi1 : i.1 + 1 < P.n := Nat.add_lt_of_lt_sub i.2
          simp only [A₂, B₂, hi0, hi1, ↓reduceDIte]
        rw [hs1, hs2]
        exact hcell₂
      let c : ℕ → ℕ := fun i ↦ if i % 2 = 0 then 3 * (i / 2) + 1 else 3 * (i / 2) + 2
      let q₁ : ℕ → ℝ := fun i ↦
        (g₁ (r (sN (c i + 1))) - g₁ (r (sN (c i)))) / (sN (c i + 1) - sN (c i))
      let q₂ : ℕ → ℝ := fun i ↦
        (g₂ (r (sN (c i + 1))) - g₂ (r (sN (c i)))) / (sN (c i + 1) - sN (c i))
      have hc_lt : ∀ i ≤ 2 * n + 1, c i < P.n := by
        intro i hi
        have hn_m : 3 * n + 3 < P.n + 1 := (hP_cells n le_rfl).1
        dsimp [c]
        split_ifs <;> omega
      have hc_mono : MonotoneOn c (Set.Iic (2 * n + 1)) := by
        intro i _ j _ hij
        dsimp [c]
        have hi2 : i % 2 < 2 := Nat.mod_lt i two_pos
        have hj2 : j % 2 < 2 := Nat.mod_lt j two_pos
        have hidiv : 2 * (i / 2) + i % 2 = i := Nat.div_add_mod i 2
        have hjdiv : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
        split_ifs <;> omega
      have hq₁_mem : ∀ i ≤ 2 * n + 1, A₁ (c i) ≤ q₁ i ∧ q₁ i ≤ B₁ (c i) := by
        intro i hi
        have hci := hc_lt i hi
        let kf : Fin P.n := ⟨c i, hci⟩
        have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg₁ P hP_strict (k := kf)
          (hv₁_sub kf.castSucc) (hv₁_sub kf.succ) le_rfl (hP_strict Fin.castSucc_lt_succ) le_rfl
        have hP0 : P.piecewiseLinear r (P.pts kf.castSucc) = r (P.pts kf.castSucc) :=
          P.piecewiseLinear_pts r kf.castSucc
        have hP1 : P.piecewiseLinear r (P.pts kf.succ) = r (P.pts kf.succ) :=
          P.piecewiseLinear_pts r kf.succ
        dsimp only at hslope
        rw [hP0, hP1] at hslope
        simp only [A₁, B₁, hci, ↓reduceDIte]
        have hs0 : sN (c i) = P.pts kf.castSucc := by
          rw [hsN_eq (c i) (Nat.lt_succ_of_lt hci)]; rfl
        have hs1 : sN (c i + 1) = P.pts kf.succ := by
          rw [hsN_eq (c i + 1) (Nat.succ_lt_succ hci)]; rfl
        dsimp only [q₁, u]
        rw [hs0, hs1]
        exact hslope
      have hq₂_mem : ∀ i ≤ 2 * n + 1, A₂ (c i) ≤ q₂ i ∧ q₂ i ≤ B₂ (c i) := by
        intro i hi
        have hci := hc_lt i hi
        let kf : Fin P.n := ⟨c i, hci⟩
        have hslope := slope_convex_comp_piecewiseLinear_mem_Icc hg₂ P hP_strict (k := kf)
          (hv₂_sub kf.castSucc) (hv₂_sub kf.succ) le_rfl (hP_strict Fin.castSucc_lt_succ) le_rfl
        have hP0 : P.piecewiseLinear r (P.pts kf.castSucc) = r (P.pts kf.castSucc) :=
          P.piecewiseLinear_pts r kf.castSucc
        have hP1 : P.piecewiseLinear r (P.pts kf.succ) = r (P.pts kf.succ) :=
          P.piecewiseLinear_pts r kf.succ
        dsimp only at hslope
        rw [hP0, hP1] at hslope
        simp only [A₂, B₂, hci, ↓reduceDIte]
        have hs0 : sN (c i) = P.pts kf.castSucc := by
          rw [hsN_eq (c i) (Nat.lt_succ_of_lt hci)]; rfl
        have hs1 : sN (c i + 1) = P.pts kf.succ := by
          rw [hsN_eq (c i + 1) (Nat.succ_lt_succ hci)]; rfl
        dsimp only [q₂, u]
        rw [hs0, hs1]
        exact hslope
      have hq_cell : ∀ i < 2 * n + 1, c i = c (i + 1) → q₁ i ≤ q₁ (i + 1) := by
        intro i _ hceq
        exfalso
        dsimp [c] at hceq
        split_ifs at hceq <;> omega
      have hq_cell₂ : ∀ i < 2 * n + 1, c i = c (i + 1) → q₂ i ≤ q₂ (i + 1) := by
        intro i _ hceq
        exfalso
        dsimp [c] at hceq
        split_ifs at hceq <;> omega
      have hsum_q₁ : ∑ i ∈ Finset.range (2 * n + 1), |q₁ (i + 1) - q₁ i| ≤ 3 * M₁ * V_P :=
        (sum_abs_sub_le_of_cell_bounds P.hn hAB₁ (2 * n + 1) hc_mono hc_lt hq₁_mem hq_cell).trans
          hcell₁_nat
      have hsum_q₂ : ∑ i ∈ Finset.range (2 * n + 1), |q₂ (i + 1) - q₂ i| ≤ 3 * M₂ * V_P :=
        (sum_abs_sub_le_of_cell_bounds P.hn hAB₂ (2 * n + 1) hc_mono hc_lt hq₂_mem hq_cell₂).trans
          hcell₂_nat
      have happrox : ∀ j ≤ n,
          |deriv (f ∘ r) (t j) - (q₁ (2 * j) - q₂ (2 * j))| ≤ ε' ∧
          |deriv (f ∘ r) (t j) - (q₁ (2 * j + 1) - q₂ (2 * j + 1))| ≤ ε' := by
        intro j hj
        obtain ⟨hj_lt, hs1_pt, hs2_pt, hs3_pt⟩ := hP_cells j hj
        have hs1 : sN (3 * j + 1) = t j - δ := by
          rw [hsN_eq (3 * j + 1) (by omega)]; exact hs1_pt
        have hs2 : sN (3 * j + 2) = t j := by
          rw [hsN_eq (3 * j + 2) (by omega)]; exact hs2_pt
        have hs3 : sN (3 * j + 3) = t j + δ := by
          rw [hsN_eq (3 * j + 3) hj_lt]; exact hs3_pt
        have hc_even : c (2 * j) = 3 * j + 1 := by
          have he : (2 * j) % 2 = 0 := by omega
          have hd : (2 * j) / 2 = j := by omega
          simp [c, he, hd]
        have hc_odd : c (2 * j + 1) = 3 * j + 2 := by
          have hd : (2 * j + 1) / 2 = j := by omega
          have ho : (2 * j + 1) % 2 = 1 := by omega
          simp [c, ho, hd]
        have hδ_lt_j : δ < δj ⟨j, Nat.lt_succ_of_le hj⟩ :=
          hδ_lt.trans_le (Finset.inf'_le δj (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hj⟩))
        obtain ⟨hR_b, hL_b⟩ := hδj_bound ⟨j, Nat.lt_succ_of_le hj⟩ δ hδ_pos hδ_lt_j
        have hmem_tj : r (t j) ∈ D := hrD ⟨(ht_mem j hj).1.1.le, (ht_mem j hj).1.2.le⟩
        have hmem_minus : r (t j - δ) ∈ D := by
          have hIcc := P.pts_mem_Icc ⟨3 * j + 1, by omega⟩
          rw [hs1_pt] at hIcc
          exact hrD hIcc
        have hmem_plus : r (t j + δ) ∈ D := by
          have hIcc := P.pts_mem_Icc ⟨3 * j + 3, hj_lt⟩
          rw [hs3_pt] at hIcc
          exact hrD hIcc
        have hq_left_eq : q₁ (2 * j) - q₂ (2 * j) =
            -(δ⁻¹ * ((f ∘ r) (t j - δ) - (f ∘ r) (t j))) := by
          dsimp [q₁, q₂]
          rw [hc_even, hs1, hs2]
          have hden : t j - (t j - δ) = δ := by ring
          rw [hden]
          simp only [hf_eq hmem_tj, hf_eq hmem_minus, Pi.sub_apply]
          field_simp [hδ_pos.ne']; ring
        have hq_right_eq : q₁ (2 * j + 1) - q₂ (2 * j + 1) =
            δ⁻¹ * ((f ∘ r) (t j + δ) - (f ∘ r) (t j)) := by
          dsimp [q₁, q₂]
          rw [hc_odd, hs2, hs3]
          have hden : t j + δ - t j = δ := by ring
          rw [hden]
          simp only [hf_eq hmem_plus, hf_eq hmem_tj, Pi.sub_apply]
          field_simp [hδ_pos.ne']; ring
        constructor
        · rw [hq_left_eq, ← Real.norm_eq_abs]
          have heq : deriv (f ∘ r) (t j) - -(δ⁻¹ * ((f ∘ r) (t j - δ) - (f ∘ r) (t j))) =
              δ⁻¹ * ((f ∘ r) (t j - δ) - (f ∘ r) (t j)) - (-deriv (f ∘ r) (t j)) := by ring
          rw [heq]
          exact hL_b
        · rw [hq_right_eq, ← Real.norm_eq_abs, norm_sub_rev]
          exact hR_b
      have hterm : ∀ j < n,
          ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖ ≤
            |q₁ (2 * j + 2) - q₁ (2 * j + 1)| + |q₂ (2 * j + 2) - q₂ (2 * j + 1)| + 2 * ε' := by
        intro j hj
        have ha1 := (happrox (j + 1) (Nat.succ_le_of_lt hj)).1
        have ha2 := (happrox j hj.le).2
        have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
        rw [h2j] at ha1
        rw [Real.norm_eq_abs]
        have h1 : |deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)| ≤
            |(deriv (f ∘ r) (t (j + 1)) - (q₁ (2 * j + 2) - q₂ (2 * j + 2))) +
              ((q₁ (2 * j + 2) - q₁ (2 * j + 1)) - (q₂ (2 * j + 2) - q₂ (2 * j + 1)))| +
            |deriv (f ∘ r) (t j) - (q₁ (2 * j + 1) - q₂ (2 * j + 1))| := by
          have hid : deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j) =
              ((deriv (f ∘ r) (t (j + 1)) - (q₁ (2 * j + 2) - q₂ (2 * j + 2))) +
              ((q₁ (2 * j + 2) - q₁ (2 * j + 1)) - (q₂ (2 * j + 2) - q₂ (2 * j + 1)))) -
              (deriv (f ∘ r) (t j) - (q₁ (2 * j + 1) - q₂ (2 * j + 1))) := by ring
          rw [hid]
          exact abs_sub _ _
        have h2 : |(deriv (f ∘ r) (t (j + 1)) - (q₁ (2 * j + 2) - q₂ (2 * j + 2))) +
              ((q₁ (2 * j + 2) - q₁ (2 * j + 1)) - (q₂ (2 * j + 2) - q₂ (2 * j + 1)))| ≤
            |deriv (f ∘ r) (t (j + 1)) - (q₁ (2 * j + 2) - q₂ (2 * j + 2))| +
            |(q₁ (2 * j + 2) - q₁ (2 * j + 1)) - (q₂ (2 * j + 2) - q₂ (2 * j + 1))| :=
          abs_add_le _ _
        have hq_tri : |(q₁ (2 * j + 2) - q₁ (2 * j + 1)) - (q₂ (2 * j + 2) - q₂ (2 * j + 1))| ≤
            |q₁ (2 * j + 2) - q₁ (2 * j + 1)| + |q₂ (2 * j + 2) - q₂ (2 * j + 1)| :=
          abs_sub _ _
        linarith
      have hodd_sum : ∀ q : ℕ → ℝ,
          ∑ j ∈ Finset.range n, |q (2 * j + 2) - q (2 * j + 1)| ≤
            ∑ i ∈ Finset.range (2 * n + 1), |q (i + 1) - q i| := by
        intro q
        have hinj : ∑ j ∈ Finset.range n, |q (2 * j + 2) - q (2 * j + 1)| =
            ∑ i ∈ (Finset.range n).image (fun j ↦ 2 * j + 1), |q (i + 1) - q i| := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hj_lt : j < n := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hε_eq : ∑ _j ∈ Finset.range n, (2 * ε') = ε := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ε']
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        field_simp [hn_ne]
      calc ∑ j ∈ Finset.range n, ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖
          ≤ ∑ j ∈ Finset.range n,
              (|q₁ (2 * j + 2) - q₁ (2 * j + 1)| + |q₂ (2 * j + 2) - q₂ (2 * j + 1)| + 2 * ε') :=
            Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.mp hj)
        _ = (∑ j ∈ Finset.range n, |q₁ (2 * j + 2) - q₁ (2 * j + 1)|) +
              (∑ j ∈ Finset.range n, |q₂ (2 * j + 2) - q₂ (2 * j + 1)|) +
              ∑ _j ∈ Finset.range n, (2 * ε') := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 3 * M₁ * V_P + 3 * M₂ * V_P + ε := by
            linarith [hodd_sum q₁ |>.trans hsum_q₁, hodd_sum q₂ |>.trans hsum_q₂, hε_eq]
        _ ≤ 4 * (M₁ + M₂) * V_r + ε := by
            have h1 : 3 * M₁ * V_P + 3 * M₂ * V_P = 3 * (M₁ + M₂) * V_P := by ring
            have h2 : 3 * (M₁ + M₂) * V_P ≤ 4 * (M₁ + M₂) * V_P := by
              nlinarith [mul_nonneg (add_nonneg hM₁ hM₂) hVP_nonneg]
            have h3 : 4 * (M₁ + M₂) * V_P ≤ 4 * (M₁ + M₂) * V_r :=
              mul_le_mul_of_nonneg_left hVP_le_Vr (by positivity)
            linarith
    calc ∑ j ∈ Finset.range n, edist (deriv (f ∘ r) (t (j + 1))) (deriv (f ∘ r) (t j))
        = ENNReal.ofReal (∑ j ∈ Finset.range n,
            ‖deriv (f ∘ r) (t (j + 1)) - deriv (f ∘ r) (t j)‖) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [edist_dist, dist_eq_norm]
      _ ≤ ENNReal.ofReal (4 * (M₁ + M₂) * V_r) := ENNReal.ofReal_le_ofReal hsum_le
      _ = ENNReal.ofReal (4 * (M₁ + M₂)) * ENNReal.ofReal V_r :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (4 * (M₁ + M₂)) * Analysis.eDerivVariationOn r 0 T := by rw [hVr_eq]

/-- **Explicit closed-curve derivative variation bound for a single convex function**: if `g` is
globally convex with supporting subgradients on `convexHull ℝ D` bounded by `M`, then for every
closed Lipschitz curve `r : [0, T] → D` (`r 0 = r T`),
`eDerivVariationOn (g ∘ r) 0 T ≤ ENNReal.ofReal (4 * M) * eDerivVariationOn r 0 T`. -/
theorem eDerivVariationOn_comp_convex_le_of_subgradients
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) {M : ℝ}
    (hsub : ∀ x ∈ convexHull ℝ D, ∃ p : E, ‖p‖ ≤ M ∧ ∀ y : E, g x + inner ℝ (y - x) p ≤ g y)
    {T : ℝ} {r : ℝ → E} {K : ℝ≥0}
    (hrD : Set.MapsTo r (Set.Icc 0 T) D) (hclosed : r 0 = r T)
    (hr_lip : LipschitzOnWith K r (Set.Icc 0 T)) :
    Analysis.eDerivVariationOn (g ∘ r) 0 T ≤
      ENNReal.ofReal (4 * M) * Analysis.eDerivVariationOn r 0 T := by
  simpa only [add_zero] using
    eDerivVariationOn_comp_sub_convex_le_of_subgradients (f := g) (M₁ := M) (M₂ := 0)
      hg (convexOn_const (0 : ℝ) convex_univ) (fun _ _ ↦ by simp) hsub
      (fun _ _ ↦ ⟨0, by simp⟩) hrD hclosed hr_lip

/-- Quantitative derivative variation bound for `f ∘ r` along closed Lipschitz curves `r` in a
bounded set `D`, when `f` agrees on `D` with a difference `g₁ - g₂` of two globally convex
functions. -/
theorem eDerivVariationOn_comp_sub_convex_le_of_closed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D)
    {f g₁ g₂ : E → ℝ} (hg₁ : ConvexOn ℝ Set.univ g₁) (hg₂ : ConvexOn ℝ Set.univ g₂)
    (hf_eq : Set.EqOn f (g₁ - g₂) D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
      0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
      LipschitzOnWith K r (Set.Icc 0 T) →
      Analysis.eDerivVariationOn (f ∘ r) 0 T ≤
        ENNReal.ofReal C * Analysis.eDerivVariationOn r 0 T := by
  obtain ⟨M₁, _, hsub₁⟩ := exists_subgradient_norm_le_of_isBounded hD hg₁
  obtain ⟨M₂, _, hsub₂⟩ := exists_subgradient_norm_le_of_isBounded hD hg₂
  refine ⟨4 * (M₁ + M₂), by positivity, fun {T} {r} {K} hT hrD hclosed hr_lip ↦ ?_⟩
  rcases eq_or_lt_of_le hT with rfl | _
  · simp
  · exact eDerivVariationOn_comp_sub_convex_le_of_subgradients
      hg₁ hg₂ hf_eq hsub₁ hsub₂ hrD hclosed hr_lip

/-- Quantitative derivative variation bound for `g ∘ r` along closed Lipschitz curves `r` in a
bounded set `D`, for any globally convex function `g`. -/
theorem eDerivVariationOn_comp_convex_le_of_closed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
      0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
      LipschitzOnWith K r (Set.Icc 0 T) →
      Analysis.eDerivVariationOn (g ∘ r) 0 T ≤
        ENNReal.ofReal C * Analysis.eDerivVariationOn r 0 T :=
  eDerivVariationOn_comp_sub_convex_le_of_closed hD hg (convexOn_const 0 convex_univ)
    (fun _ _ ↦ by simp)

private lemma ennreal_ofReal_mul_le_add_one (C : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal C * x ≤ ENNReal.ofReal (C + 1) * (1 + x) := by
  have h1 : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : x ≤ 1 + x := le_add_self
  gcongr

private lemma ennreal_ofReal_mul_lt_add_one {C : ℝ} (hC : 0 ≤ C) {x : ℝ≥0∞} (hx : x < ⊤) :
    ENNReal.ofReal C * x < ENNReal.ofReal (C + 1) * (1 + x) := by
  have hfin : ENNReal.ofReal C * x < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx
  have hadd_lt : ENNReal.ofReal C * x < ENNReal.ofReal C * x + 1 :=
    ENNReal.lt_add_right hfin.ne one_ne_zero
  have hle : ENNReal.ofReal C * x + 1 ≤ ENNReal.ofReal (C + 1) * (1 + x) := by
    rw [ENNReal.ofReal_add hC zero_le_one, ENNReal.ofReal_one]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C + 1 + x :=
      (le_add_self : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C + 1).trans le_self_add
    calc ENNReal.ofReal C * x + 1
        ≤ ENNReal.ofReal C * x + (ENNReal.ofReal C + 1 + x) :=
          add_le_add le_rfl h1
      _ = (ENNReal.ofReal C + 1) * (1 + x) := by
          rw [add_mul, mul_add, mul_add, mul_one, one_mul, one_mul]
          ac_rfl
  exact hadd_lt.trans_le hle

/-- Affine-in-variation derivative variation bound (both non-strict and strict when
`eDerivVariationOn r 0 T < ⊤`) for a globally convex function `g` along closed Lipschitz curves in
a bounded set `D`. -/
theorem eDerivVariationOn_comp_convex_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
        0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
        LipschitzOnWith K r (Set.Icc 0 T) →
        Analysis.eDerivVariationOn (g ∘ r) 0 T ≤
          ENNReal.ofReal c * (1 + Analysis.eDerivVariationOn r 0 T)) ∧
      (∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
        0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
        LipschitzOnWith K r (Set.Icc 0 T) →
        Analysis.eDerivVariationOn r 0 T < ⊤ →
        Analysis.eDerivVariationOn (g ∘ r) 0 T <
          ENNReal.ofReal c * (1 + Analysis.eDerivVariationOn r 0 T)) := by
  obtain ⟨C, hC, hbound⟩ := eDerivVariationOn_comp_convex_le_of_closed hD hg
  refine ⟨C + 1, by linarith, fun hT hrD hclosed hr_lip ↦ ?_,
    fun hT hrD hclosed hr_lip hr_fin ↦ ?_⟩
  · exact (hbound hT hrD hclosed hr_lip).trans (ennreal_ofReal_mul_le_add_one C _)
  · exact (hbound hT hrD hclosed hr_lip).trans_lt (ennreal_ofReal_mul_lt_add_one hC hr_fin)

/-- **Difference-of-convex derivative variation bound**: for any difference-of-convex function `f`
on a bounded set `D` in a finite-dimensional real inner product space, there exists `c > 0` such
that `eDerivVariationOn (f ∘ r) 0 T ≤ ENNReal.ofReal c * (1 + eDerivVariationOn r 0 T)` (and
strictly `<` whenever `eDerivVariationOn r 0 T < ⊤`) for every closed Lipschitz curve `r` in `D`. -/
theorem IsDifferenceConvexOn.eDerivVariationOn_comp_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) {f : E → ℝ} (hf : IsDifferenceConvexOn D f) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
        0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
        LipschitzOnWith K r (Set.Icc 0 T) →
        Analysis.eDerivVariationOn (f ∘ r) 0 T ≤
          ENNReal.ofReal c * (1 + Analysis.eDerivVariationOn r 0 T)) ∧
      (∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
        0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
        LipschitzOnWith K r (Set.Icc 0 T) →
        Analysis.eDerivVariationOn r 0 T < ⊤ →
        Analysis.eDerivVariationOn (f ∘ r) 0 T <
          ENNReal.ofReal c * (1 + Analysis.eDerivVariationOn r 0 T)) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hf_eq⟩ := hf
  obtain ⟨C, hC, hbound⟩ := eDerivVariationOn_comp_sub_convex_le_of_closed hD hg₁ hg₂ hf_eq
  refine ⟨C + 1, by linarith, fun hT hrD hclosed hr_lip ↦ ?_,
    fun hT hrD hclosed hr_lip hr_fin ↦ ?_⟩
  · exact (hbound hT hrD hclosed hr_lip).trans (ennreal_ofReal_mul_le_add_one C _)
  · exact (hbound hT hrD hclosed hr_lip).trans_lt (ennreal_ofReal_mul_lt_add_one hC hr_fin)

/-- Real-valued finite-variation counterpart of
`Convex.IsDifferenceConvexOn.eDerivVariationOn_comp_bound`. -/
theorem IsDifferenceConvexOn.derivVariationOn_comp_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : Bornology.IsBounded D) {f : E → ℝ} (hf : IsDifferenceConvexOn D f) :
    ∃ c : ℝ, 0 < c ∧ ∀ {T : ℝ} {r : ℝ → E} {K : ℝ≥0},
      0 ≤ T → Set.MapsTo r (Set.Icc 0 T) D → r 0 = r T →
      LipschitzOnWith K r (Set.Icc 0 T) →
      Analysis.eDerivVariationOn r 0 T < ⊤ →
      Analysis.eDerivVariationOn (f ∘ r) 0 T < ⊤ ∧
        Analysis.derivVariationOn (f ∘ r) 0 T < c * (1 + Analysis.derivVariationOn r 0 T) := by
  obtain ⟨c, hc, _, hstrict⟩ := hf.eDerivVariationOn_comp_bound hD
  refine ⟨c, hc, fun {T} {r} {K} hT hrD hclosed hr_lip hr_fin ↦ ?_⟩
  have hlt := hstrict hT hrD hclosed hr_lip hr_fin
  have hmul_fin : ENNReal.ofReal c * (1 + Analysis.eDerivVariationOn r 0 T) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hr_fin⟩)
  have hfr_fin : Analysis.eDerivVariationOn (f ∘ r) 0 T < ⊤ := hlt.trans hmul_fin
  refine ⟨hfr_fin, ?_⟩
  rw [Analysis.derivVariationOn_def, Analysis.derivVariationOn_def]
  have hrhs_eq : ENNReal.ofReal (c * (1 + (Analysis.eDerivVariationOn r 0 T).toReal)) =
      ENNReal.ofReal c * (1 + Analysis.eDerivVariationOn r 0 T) := by
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hr_fin.ne]
  have hpos_rhs : 0 < c * (1 + (Analysis.eDerivVariationOn r 0 T).toReal) := by positivity
  rw [← ENNReal.ofReal_lt_ofReal_iff hpos_rhs, ENNReal.ofReal_toReal hfr_fin.ne, hrhs_eq]
  exact hlt

end ClosedCurveVariation

end Convex
