module

public import PaperLib.Analysis.FractionalSobolev.Discrete.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import TauCeti.Analysis.SumIntegralComparisons

/-!
# Cutoff Approximation and Kernel Lower Bounds on `hℤ`

This module provides foundational truncation and kernel-comparison lemmas for discrete fractional
Sobolev spaces on the uniform grid `hℤ` (`h > 0`).

## Main definitions

* `PaperLib.DiscreteSobolev.cutoffSeq`: symmetric finite-support truncation `|i| ≤ N`.

## Main results

* `PaperLib.DiscreteSobolev.tendsto_discreteLpNorm_sub_cutoffSeq`,
  `PaperLib.DiscreteSobolev.tendsto_discreteWspSeminorm_sub_cutoffSeq`,
  `PaperLib.DiscreteSobolev.tendsto_discreteWspNorm_sub_cutoffSeq`: convergence of symmetric
  cutoffs in `ℓ^q_h` and `W^{θ,p}_h`.
* `PaperLib.DiscreteSobolev.discreteKernel_lower_bound`: for any finite nonempty subset
  `A : Finset ℤ` and `i ∈ A`,
  `∑' j : ℤ, (if j ∈ A then 0 else h / |h * (i - j)| ^ (1 + p * θ))` is at least
  `(2 / (p * θ)) * (3 / 2 : ℝ) ^ (-p * θ) * (|A| * h) ^ (-p * θ)`.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bull. Sci. Math. 136 (2012), 521–573, DOI `10.1016/j.bulsci.2011.12.004`.
* Ó. Ciaurri, L. Roncal, P. R. Stinga, J. L. Torrea, J. L. Varona, *Nonlocal discrete diffusion
  equations and the fractional discrete Laplacian, regularity and applications*, Adv. Math. 330
  (2018), 688–738, DOI `10.1016/j.aim.2018.03.023`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace PaperLib.DiscreteSobolev

private lemma integrableOn_add_rpow_Ioi_zero {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (x + c) ^ a) (Ioi (0 : ℝ)) := by
  simpa [zero_add] using integrableOn_add_rpow_Ioi_of_lt (m := c) (c := 0) ha (by linarith)

private lemma integral_Ioi_add_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), (x + c) ^ a = c ^ (a + 1) / (-(a + 1)) := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + c) ^ (a + 1) / (a + 1)) ((x + c) ^ a) x := by
    intro x hx
    have hpos : x + c ≠ 0 := by linarith [mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + c) ^ (a + 1))
        (1 * (a + 1) * (x + c) ^ (a + 1 - 1)) x :=
      ((hasDerivAt_id x).add_const c).rpow_const (p := a + 1) (Or.inl hpos)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t + c) ^ (a + 1) / (a + 1))
        (1 * (a + 1) * (x + c) ^ (a + 1 - 1) / (a + 1)) x :=
      h1.div_const (a + 1)
    convert h2 using 1
    rw [one_mul, add_sub_cancel_right, mul_comm (a + 1),
      mul_div_cancel_right₀ _ (by linarith : a + 1 ≠ 0)]
  have ht : Tendsto (fun t : ℝ ↦ (t + c) ^ (a + 1) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    apply Tendsto.div_const
    have h0 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(a + 1))).comp
      (tendsto_atTop_add_const_right atTop c tendsto_id)
    simpa only [Function.comp_def, neg_neg, id_eq] using h0
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_add_rpow_Ioi_zero ha hc) ht,
    zero_add, zero_div, zero_sub, ← neg_div, div_neg]
  ring_nf

/-- Symmetric finite-support truncation `(cutoffSeq N f) i = f i` if `|i| ≤ N` and `0` otherwise. -/
@[expose] def cutoffSeq (N : ℕ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  if |i| ≤ (N : ℤ) then f i else 0

@[grind =]
theorem cutoffSeq_apply (N : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    cutoffSeq N f i = if |i| ≤ (N : ℤ) then f i else 0 := rfl

theorem cutoffSeq_of_le (N : ℕ) (f : ℤ → ℝ) {i : ℤ} (hi : |i| ≤ (N : ℤ)) :
    cutoffSeq N f i = f i := ite_eq_left_iff.mpr fun h ↦ absurd hi h

theorem cutoffSeq_of_gt (N : ℕ) (f : ℤ → ℝ) {i : ℤ} (hi : (N : ℤ) < |i|) :
    cutoffSeq N f i = 0 := ite_eq_right_iff.mpr fun h ↦ absurd hi (not_lt.mpr h)

theorem memDiscreteLp_cutoffSeq (h q : ℝ) {N : ℕ} (hq : q ≠ 0) (f : ℤ → ℝ) :
    MemDiscreteLp h q (cutoffSeq N f) :=
  memDiscreteLp_of_finite_support h hq N fun _ hi ↦ cutoffSeq_of_gt N f hi

theorem memDiscreteWsp_cutoffSeq {θ h p : ℝ} (hθ : 0 < θ) (hh : 0 < h) (hp : 0 < p)
    (N : ℕ) (f : ℤ → ℝ) : MemDiscreteWsp θ h p (cutoffSeq N f) :=
  memDiscreteWsp_of_finite_support hθ hh hp N fun _ hi ↦ cutoffSeq_of_gt N f hi

/-- Truncation error `‖f - cutoffSeq N f‖_{ℓ^q_h} → 0` as `N → ∞` for `f ∈ ℓ^q_h(ℤ)`. -/
theorem tendsto_discreteLpNorm_sub_cutoffSeq {h q : ℝ} (hh : 0 ≤ h) (hq : 0 < q)
    {f : ℤ → ℝ} (hf : MemDiscreteLp h q f) :
    Tendsto (fun N : ℕ ↦ discreteLpNorm h q (f - cutoffSeq N f)) atTop (𝓝 0) := by
  have hs : Summable fun i : ℤ ↦ h * |f i| ^ q := (memDiscreteLp_def h q f).mp hf
  have hsum_tend :
      Tendsto (fun N : ℕ ↦ ∑' i : ℤ, h * |f i - cutoffSeq N f i| ^ q) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∑' _i : ℤ, (0 : ℝ) := tsum_zero.symm
    rw [h0_eq]
    refine tendsto_tsum_of_dominated_convergence (G := ℝ)
      (bound := fun i : ℤ ↦ h * |f i| ^ q) hs
      (fun i ↦ ?_) (Filter.Eventually.of_forall fun N i ↦ ?_)
    · have hev : ∀ᶠ N : ℕ in atTop, h * |f i - cutoffSeq N f i| ^ q = 0 := by
        refine eventually_atTop.mpr ⟨i.natAbs, fun N hN ↦ ?_⟩
        have hi : |i| ≤ (N : ℤ) := by
          rw [← Int.natCast_natAbs i]
          exact Int.ofNat_le.mpr hN
        rw [cutoffSeq_of_le N f hi, sub_self, abs_zero, Real.zero_rpow hq.ne', mul_zero]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh (Real.rpow_nonneg (abs_nonneg _) q))]
      by_cases hi : |i| ≤ (N : ℤ)
      · rw [cutoffSeq_of_le N f hi, sub_self, abs_zero, Real.zero_rpow hq.ne', mul_zero]
        exact mul_nonneg hh (Real.rpow_nonneg (abs_nonneg _) q)
      · rw [cutoffSeq_of_gt N f (not_le.mp hi), sub_zero]
  have hnorm_eq : (fun N : ℕ ↦ discreteLpNorm h q (f - cutoffSeq N f)) =
      fun N : ℕ ↦ (∑' i : ℤ, h * |f i - cutoffSeq N f i| ^ q) ^ (1 / q) := by
    ext N
    rw [discreteLpNorm_eq_discreteLpSum_rpow, discreteLpSum_def, ← tsum_mul_left]
    rfl
  rw [hnorm_eq]
  have h0 : (0 : ℝ) = (0 : ℝ) ^ (1 / q) := (Real.zero_rpow (one_div_ne_zero hq.ne')).symm
  rw [h0]
  exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hq.le)).continuousAt.tendsto).comp
    hsum_tend

/-- Truncation error `[f - cutoffSeq N f]_{W^{θ,p}_h} → 0` as `N → ∞` for `f ∈ W^{θ,p}_h(ℤ)`. -/
theorem tendsto_discreteWspSeminorm_sub_cutoffSeq {θ h p : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    (hp : 1 ≤ p) {f : ℤ → ℝ} (hf : MemDiscreteWsp θ h p f) :
    Tendsto (fun N : ℕ ↦ discreteWspSeminorm θ h p (f - cutoffSeq N f)) atTop (𝓝 0) := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  set term : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0 else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
  have hterm_sum : Summable term := ((memDiscreteWsp_def θ h p f).mp hf).2
  set F : ℕ → ℤ × ℤ → ℝ := fun N z ↦
    if z.2 = z.1 then 0
    else h ^ 2 * |(f z.1 - cutoffSeq N f z.1) - (f z.2 - cutoffSeq N f z.2)| ^ p /
      |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
  set G : ℕ → ℤ × ℤ → ℝ := fun N z ↦
    if z.2 = z.1 then 0
    else
      if |z.1| ≤ (N : ℤ) ∧ |z.2| ≤ (N : ℤ) then 0
      else if (N : ℤ) < |z.1| ∧ (N : ℤ) < |z.2| then
        h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
      else if |z.1| ≤ (N : ℤ) then
        h ^ 2 * |f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
      else
        h ^ 2 * |f z.1| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
  have hFG_eq : ∀ N z, F N z = G N z := fun N z ↦ by
    dsimp [F, G]
    by_cases hzz : z.2 = z.1
    · simp [hzz]
    · simp only [hzz, ↓reduceIte]
      by_cases h1 : |z.1| ≤ (N : ℤ) <;> by_cases h2 : |z.2| ≤ (N : ℤ)
      · simp [cutoffSeq_apply, h1, h2, Real.zero_rpow hppos.ne']
      · simp [cutoffSeq_apply, h1, h2]
      · simp [cutoffSeq_apply, h1, h2]
      · have h1gt : (N : ℤ) < |z.1| := not_le.mp h1
        have h2gt : (N : ℤ) < |z.2| := not_le.mp h2
        simp [cutoffSeq_apply, h1, h2, h1gt, h2gt]
  set B₁ : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0 else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
  set B₂ : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0 else h ^ 2 * |f z.1| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
  set B₃ : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0 else h ^ 2 * |f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
  have hB₁_sum : Summable B₁ := hterm_sum
  have hB₂_sum : Summable B₂ := by
    have hker : Summable fun d : ℤ ↦
        if d = 0 then (0 : ℝ) else h / |h * (d : ℝ)| ^ (1 + p * θ) :=
      summable_int_kernel hh (by linarith [mul_pos hppos hθ])
    have hfl2 : Summable fun i : ℤ ↦ h * |f i| ^ p :=
      (memDiscreteLp_def h p f).mp ((memDiscreteWsp_def θ h p f).mp hf).1
    have hprod := (summable_prod_mul_of_nonneg
      (fun i ↦ mul_nonneg hh.le (Real.rpow_nonneg (abs_nonneg _) p))
      (fun d ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg hh.le (Real.rpow_nonneg (abs_nonneg _) _))
      hfl2 hker).1
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun z ↦ (z.1, z.1 - z.2)
        invFun := fun z ↦ (z.1, z.1 - z.2)
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (by ring)
        right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (by ring) }
    rw [← e.summable_iff]
    refine hprod.congr fun z ↦ ?_
    dsimp [B₂, e]
    by_cases hdz : z.2 = 0
    · simp [hdz]
    · have hne : z.1 - z.2 ≠ z.1 := by omega
      simp only [hdz, hne, ↓reduceIte]
      have hcast : ((z.1 : ℝ) - ((z.1 : ℝ) - (z.2 : ℝ))) = (z.2 : ℝ) := by ring
      rw [Int.cast_sub, hcast]
      ring
  have hB₃_sum : Summable B₃ := by
    have hswap := (Equiv.prodComm ℤ ℤ).summable_iff.mpr hB₂_sum
    refine hswap.congr fun z ↦ ?_
    dsimp [B₂, B₃]
    by_cases hz : z.2 = z.1
    · have hz' : z.1 = z.2 := hz.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz' h), ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
    · have hz' : z.1 ≠ z.2 := Ne.symm hz
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
      have hdiff : h * ((z.2 : ℝ) - z.1) = -(h * ((z.1 : ℝ) - z.2)) := by ring
      rw [hdiff, abs_neg]
  set B : ℤ × ℤ → ℝ := fun z ↦ B₁ z + B₂ z + B₃ z
  have hB_sum : Summable B := (hB₁_sum.add hB₂_sum).add hB₃_sum
  have hB₁_nn : ∀ z, 0 ≤ B₁ z := fun z ↦ by
    dsimp [B₁]; split_ifs
    · exact le_rfl
    · positivity
  have hB₂_nn : ∀ z, 0 ≤ B₂ z := fun z ↦ by
    dsimp [B₂]; split_ifs
    · exact le_rfl
    · positivity
  have hB₃_nn : ∀ z, 0 ≤ B₃ z := fun z ↦ by
    dsimp [B₃]; split_ifs
    · exact le_rfl
    · positivity
  have hF_bound : ∀ N z, ‖F N z‖ ≤ B z := fun N z ↦ by
    rw [hFG_eq N z, Real.norm_eq_abs, abs_of_nonneg (by dsimp [G]; split_ifs <;> positivity)]
    dsimp [B, G]
    by_cases hzz : z.2 = z.1
    · simp [hzz, add_nonneg (add_nonneg (hB₁_nn z) (hB₂_nn z)) (hB₃_nn z)]
    · simp only [hzz, ↓reduceIte]
      split_ifs
      · exact add_nonneg (add_nonneg (hB₁_nn z) (hB₂_nn z)) (hB₃_nn z)
      · calc h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
            = B₁ z := by simp [B₁, hzz]
          _ ≤ B₁ z + B₂ z + B₃ z := by linarith [hB₂_nn z, hB₃_nn z]
      · calc h ^ 2 * |f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
            = B₃ z := by simp [B₃, hzz]
          _ ≤ B₁ z + B₂ z + B₃ z := by linarith [hB₁_nn z, hB₂_nn z]
      · calc h ^ 2 * |f z.1| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
            = B₂ z := by simp [B₂, hzz]
          _ ≤ B₁ z + B₂ z + B₃ z := by linarith [hB₁_nn z, hB₃_nn z]
  have hF_tend : ∀ z : ℤ × ℤ, Tendsto (fun N : ℕ ↦ F N z) atTop (𝓝 0) := fun z ↦ by
    have hev : ∀ᶠ N : ℕ in atTop, F N z = 0 := by
      refine eventually_atTop.mpr ⟨max z.1.natAbs z.2.natAbs, fun N hN ↦ ?_⟩
      have hz1 : |z.1| ≤ (N : ℤ) := by
        rw [← Int.natCast_natAbs z.1]
        exact Int.ofNat_le.mpr (le_trans (le_max_left _ _) hN)
      have hz2 : |z.2| ≤ (N : ℤ) := by
        rw [← Int.natCast_natAbs z.2]
        exact Int.ofNat_le.mpr (le_trans (le_max_right _ _) hN)
      rw [hFG_eq N z]
      dsimp [G]
      by_cases hzz : z.2 = z.1
      · simp [hzz]
      · simp [hzz, hz1, hz2]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htsum_tend : Tendsto (fun N : ℕ ↦ ∑' z : ℤ × ℤ, F N z) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∑' _z : ℤ × ℤ, (0 : ℝ) := tsum_zero.symm
    rw [h0_eq]
    exact tendsto_tsum_of_dominated_convergence (G := ℝ) hB_sum hF_tend
      (Filter.Eventually.of_forall hF_bound)
  have hsem_eq : (fun N : ℕ ↦ discreteWspSeminorm θ h p (f - cutoffSeq N f)) =
      fun N : ℕ ↦ (∑' z : ℤ × ℤ, F N z) ^ (1 / p) := by
    ext N
    have hmem_sub : MemDiscreteWsp θ h p (f - cutoffSeq N f) :=
      memDiscreteWsp_sub hp hf (memDiscreteWsp_cutoffSeq hθ hh hppos N f)
    have hpow := discreteWspSeminorm_rpow_eq_tsum_prod hppos hmem_sub
    have hsum_eq :
        (∑' z : ℤ × ℤ, if z.2 = z.1 then 0 else
          h ^ 2 * |(f - cutoffSeq N f) z.1 - (f - cutoffSeq N f) z.2| ^ p /
            |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) = ∑' z : ℤ × ℤ, F N z := by
      refine tsum_congr fun z ↦ ?_
      rfl
    rw [hsum_eq] at hpow
    have hr := congrArg (fun x : ℝ ↦ x ^ (1 / p)) hpow
    rw [← Real.rpow_mul (discreteWspSeminorm_nonneg θ h p _), mul_one_div_cancel hppos.ne',
      Real.rpow_one] at hr
    exact hr
  rw [hsem_eq]
  have h0 : (0 : ℝ) = (0 : ℝ) ^ (1 / p) := (Real.zero_rpow (one_div_ne_zero hppos.ne')).symm
  rw [h0]
  exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hppos.le)).continuousAt.tendsto).comp
    htsum_tend

/-- Truncation error `‖f - cutoffSeq N f‖_{W^{θ,p}_h} → 0` as `N → ∞` for `f ∈ W^{θ,p}_h(ℤ)`. -/
theorem tendsto_discreteWspNorm_sub_cutoffSeq {θ h p : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    (hp : 1 ≤ p) {f : ℤ → ℝ} (hf : MemDiscreteWsp θ h p f) :
    Tendsto (fun N : ℕ ↦ discreteWspNorm θ h p (f - cutoffSeq N f)) atTop (𝓝 0) := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have h1 := tendsto_discreteLpNorm_sub_cutoffSeq hh.le hppos ((memDiscreteWsp_def θ h p f).mp hf).1
  have h2 := tendsto_discreteWspSeminorm_sub_cutoffSeq hθ hh hp hf
  simpa [discreteWspNorm_def] using h1.add h2

/-- **Discrete exterior kernel lower bound**: for any finite nonempty `A : Finset ℤ` and any
`i ∈ A`,
`∑' j : ℤ, (if j ∈ A then 0 else h / |h * (i - j)| ^ (1 + p * θ)) ≥
  (2 / (p * θ)) * (3 / 2 : ℝ) ^ (-p * θ) * (|A| * h) ^ (-p * θ)`. -/
theorem discreteKernel_lower_bound {p θ h : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hh : 0 < h)
    (A : Finset ℤ) (hA : A.Nonempty) {i : ℤ} (hi : i ∈ A) :
    (2 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ)) * ((A.card : ℝ) * h) ^ (-p * θ) ≤
      ∑' j : ℤ, if j ∈ A then (0 : ℝ) else
        h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by
  have hpθ : 0 < p * θ := mul_pos hp hθ
  let K : ℤ → ℝ := fun j ↦
    if j = i then 0 else h / |h * ((i : ℝ) - j)| ^ (1 + p * θ)
  have hK_nn : ∀ j : ℤ, 0 ≤ K j := fun j ↦ by
    dsimp [K]; split_ifs
    · exact le_rfl
    · positivity
  have hK_sum : Summable K := by
    have hker := summable_int_kernel hh (by linarith : 1 < 1 + p * θ)
    have hshift := (Equiv.subLeft i).summable_iff.mpr hker
    refine hshift.congr fun j ↦ ?_
    dsimp [K]
    by_cases hji : j = i
    · simp [hji]
    · have hij : i - j ≠ 0 := by omega
      simp [hji, hij, Int.cast_sub]
  let n : ℕ := A.card
  let ρ : ℕ := n / 2
  have hn_pos : 0 < n := Finset.card_pos.mpr hA
  let S : Finset ℤ := Finset.Icc (i - (ρ : ℤ)) (i + (ρ : ℤ))
  have hS_card : S.card = 2 * ρ + 1 := by
    dsimp [S]
    simp only [Int.card_Icc]
    omega
  let S_diff : Finset ℤ := S \ A
  let B_sub : Finset ℤ := A \ S
  have hB_card : B_sub.card ≤ S_diff.card := by
    have hdisj : Disjoint (A ∩ S) B_sub :=
      disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
    have hA_eq : (A ∩ S).card + B_sub.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj,
        show (A ∩ S) ∪ B_sub = A by ext x; simp only [Finset.mem_union, Finset.mem_inter,
          B_sub, Finset.mem_sdiff]; tauto]
    have hdisj2 : Disjoint (A ∩ S) S_diff := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hS_eq : (A ∩ S).card + S_diff.card = 2 * ρ + 1 := by
      have hu : (A ∩ S) ∪ S_diff = S := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, S_diff, Finset.mem_sdiff]; tauto
      rw [← Finset.card_union_of_disjoint hdisj2, hu, hS_card]
    omega
  have hK_S_vs_A :
      ∑' j : ℤ, (if j ∈ S then (0 : ℝ) else K j) ≤
        ∑' j : ℤ, (if j ∈ A then (0 : ℝ) else K j) := by
    have hsplit_S :
        (∑' j : ℤ, if j ∈ S then (0 : ℝ) else K j) =
          (∑' j : ℤ, if j ∉ A ∧ j ∉ S then K j else 0) + ∑ j ∈ B_sub, K j := by
      have heq : (fun j : ℤ ↦ if j ∈ S then (0 : ℝ) else K j) =
          fun j : ℤ ↦ (if j ∉ A ∧ j ∉ S then K j else 0) + (if j ∈ B_sub then K j else 0) := by
        ext j
        by_cases hjA : j ∈ A <;> by_cases hjS : j ∈ S <;> simp [B_sub, hjA, hjS]
      have h1 : Summable fun j : ℤ ↦ if j ∉ A ∧ j ∉ S then K j else 0 :=
        Summable.of_nonneg_of_le
          (fun j ↦ by
            split_ifs
            · exact hK_nn j
            · exact le_rfl)
          (fun j ↦ by
            split_ifs
            · exact le_rfl
            · exact hK_nn j)
          hK_sum
      have h2 : Summable fun j : ℤ ↦ if j ∈ B_sub then K j else 0 :=
        summable_of_ne_finset_zero (s := B_sub) fun j hj ↦ by simp [hj]
      rw [heq, h1.tsum_add h2]
      congr 1
      rw [tsum_eq_sum (s := B_sub) fun j hj ↦ by simp [hj]]
      refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    have hsplit_A :
        (∑' j : ℤ, if j ∈ A then (0 : ℝ) else K j) =
          (∑' j : ℤ, if j ∉ A ∧ j ∉ S then K j else 0) + ∑ j ∈ S_diff, K j := by
      have heq : (fun j : ℤ ↦ if j ∈ A then (0 : ℝ) else K j) =
          fun j : ℤ ↦ (if j ∉ A ∧ j ∉ S then K j else 0) + (if j ∈ S_diff then K j else 0) := by
        ext j
        by_cases hjA : j ∈ A <;> by_cases hjS : j ∈ S <;> simp [S_diff, hjA, hjS]
      have h1 : Summable fun j : ℤ ↦ if j ∉ A ∧ j ∉ S then K j else 0 :=
        Summable.of_nonneg_of_le
          (fun j ↦ by
            split_ifs
            · exact hK_nn j
            · exact le_rfl)
          (fun j ↦ by
            split_ifs
            · exact le_rfl
            · exact hK_nn j)
          hK_sum
      have h2 : Summable fun j : ℤ ↦ if j ∈ S_diff then K j else 0 :=
        summable_of_ne_finset_zero (s := S_diff) fun j hj ↦ by simp [hj]
      rw [heq, h1.tsum_add h2]
      congr 1
      rw [tsum_eq_sum (s := S_diff) fun j hj ↦ by simp [hj]]
      refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
    rw [hsplit_S, hsplit_A]
    refine add_le_add_right ?_ _
    by_cases hρ0 : ρ = 0
    · have hn1 : n = 1 := by dsimp [ρ] at hρ0; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hn1
      have ha_eq : i = a := by simpa [ha] using hi
      have hS_eq : S = {i} := by dsimp [S]; simp [hρ0]
      have hB_emp : B_sub = ∅ := by
        dsimp [B_sub]; rw [ha, ← ha_eq, hS_eq, Finset.sdiff_self]
      have hS_emp : S_diff = ∅ := by
        dsimp [S_diff]; rw [ha, ← ha_eq, hS_eq, Finset.sdiff_self]
      simp [hB_emp, hS_emp]
    · have hρ_pos : 0 < ρ := Nat.pos_of_ne_zero hρ0
      let C₀ : ℝ := h / (h * (ρ : ℝ)) ^ (1 + p * θ)
      have hB_ub : ∑ j ∈ B_sub, K j ≤ (B_sub.card : ℝ) * C₀ := by
        calc ∑ j ∈ B_sub, K j
            ≤ ∑ _j ∈ B_sub, C₀ := by
              refine Finset.sum_le_sum fun u huB ↦ ?_
              have huS : u ∉ S := (Finset.mem_sdiff.mp huB).2
              have hu_far : (ρ : ℤ) < |i - u| := by
                simp only [S, Finset.mem_Icc, not_and, not_le] at huS
                by_cases hle : i - (ρ : ℤ) ≤ u
                · have hgt := huS hle
                  rw [abs_of_neg (by omega : i - u < 0)]; omega
                · rw [abs_of_nonneg (by omega : 0 ≤ i - u)]; omega
              have hui : u ≠ i := by
                intro hEq; rw [hEq, sub_self, abs_zero] at hu_far; omega
              simp only [K, hui, ↓reduceIte]
              have h_den : h * (ρ : ℝ) ≤ |h * ((i : ℝ) - u)| := by
                rw [abs_mul, abs_of_pos hh]
                have hcast : (ρ : ℝ) ≤ |(i : ℝ) - u| := by exact_mod_cast hu_far.le
                exact mul_le_mul_of_nonneg_left hcast hh.le
              have hpos_den : 0 < h * (ρ : ℝ) := mul_pos hh (Nat.cast_pos.mpr hρ_pos)
              exact div_le_div_of_nonneg_left hh.le (Real.rpow_pos_of_pos hpos_den _)
                (Real.rpow_le_rpow hpos_den.le h_den (by linarith))
          _ = (B_sub.card : ℝ) * C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hS_lb : (S_diff.card : ℝ) * C₀ ≤ ∑ j ∈ S_diff, K j := by
        calc (S_diff.card : ℝ) * C₀
            = ∑ _j ∈ S_diff, C₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ S_diff, K j := by
              refine Finset.sum_le_sum fun u huS_diff ↦ ?_
              have huS : u ∈ S := (Finset.mem_sdiff.mp huS_diff).1
              have huA : u ∉ A := (Finset.mem_sdiff.mp huS_diff).2
              have hui : u ≠ i := fun hEq ↦ huA (hEq ▸ hi)
              simp only [K, hui, ↓reduceIte]
              have hu_close : |i - u| ≤ (ρ : ℤ) := by
                simp only [S, Finset.mem_Icc] at huS
                rw [abs_le]; constructor <;> omega
              have h_den : |h * ((i : ℝ) - u)| ≤ h * (ρ : ℝ) := by
                rw [abs_mul, abs_of_pos hh]
                have hcast : |((i : ℝ) - u)| ≤ (ρ : ℝ) := by exact_mod_cast hu_close
                exact mul_le_mul_of_nonneg_left hcast hh.le
              have hpos_iu : 0 < |h * ((i : ℝ) - u)| :=
                abs_pos.mpr (mul_ne_zero hh.ne' (sub_ne_zero.mpr (by exact_mod_cast hui.symm)))
              exact div_le_div_of_nonneg_left hh.le (Real.rpow_pos_of_pos hpos_iu _)
                (Real.rpow_le_rpow hpos_iu.le h_den (by linarith))
      have hcard_r : (B_sub.card : ℝ) ≤ (S_diff.card : ℝ) := by exact_mod_cast hB_card
      have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
      exact hB_ub.trans ((mul_le_mul_of_nonneg_right hcard_r hC₀_nn).trans hS_lb)
  have hS_tail_eq :
      (∑' j : ℤ, if j ∈ S then (0 : ℝ) else K j) =
        2 * ∑' k : ℕ, h / (h * ((k + 1 + ρ : ℕ) : ℝ)) ^ (1 + p * θ) := by
    have heq_part :
        (fun j : ℤ ↦ if j ∈ S then (0 : ℝ) else K j) =
          fun j : ℤ ↦
            (if i + (ρ : ℤ) < j then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0) +
            (if j < i - (ρ : ℤ) then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0) := by
      ext j
      by_cases hjS : j ∈ S
      · have hj_bounds := Finset.mem_Icc.mp hjS
        have hnot1 : ¬ (i + (ρ : ℤ) < j) := by omega
        have hnot2 : ¬ (j < i - (ρ : ℤ)) := by omega
        simp [hjS, hnot1, hnot2]
      · simp only [S, Finset.mem_Icc, not_and, not_le] at hjS
        by_cases hleft : j < i - (ρ : ℤ)
        · have hnot1 : ¬ (i + (ρ : ℤ) < j) := by omega
          have hji : j ≠ i := by omega
          have hjnotS : j ∉ S := fun hMem ↦ by
            have := (Finset.mem_Icc.mp hMem).1; omega
          simp [hjnotS, hleft, hnot1, K, hji]
        · have hle : i - (ρ : ℤ) ≤ j := not_lt.mp hleft
          have hgt : i + (ρ : ℤ) < j := hjS hle
          have hji : j ≠ i := by omega
          have hjnotS : j ∉ S := fun hMem ↦ by
            have := (Finset.mem_Icc.mp hMem).2; omega
          simp [hjnotS, hleft, hgt, K, hji]
    have hsum_pos : Summable fun j : ℤ ↦
        if i + (ρ : ℤ) < j then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0 := by
      refine Summable.of_nonneg_of_le
        (fun j ↦ by
          split_ifs
          · positivity
          · exact le_rfl)
        (fun j ↦ ?_) hK_sum
      split_ifs with hgt
      · have hji : j ≠ i := by omega
        simp [K, hji]
      · exact hK_nn j
    have hsum_neg : Summable fun j : ℤ ↦
        if j < i - (ρ : ℤ) then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0 := by
      refine Summable.of_nonneg_of_le
        (fun j ↦ by
          split_ifs
          · positivity
          · exact le_rfl)
        (fun j ↦ ?_) hK_sum
      split_ifs with hlt
      · have hji : j ≠ i := by omega
        simp [K, hji]
      · exact hK_nn j
    rw [heq_part, hsum_pos.tsum_add hsum_neg]
    let f_tail : ℕ → ℝ := fun k ↦ h / (h * ((k + 1 + ρ : ℕ) : ℝ)) ^ (1 + p * θ)
    have hpos_eq :
        (∑' j : ℤ, if i + (ρ : ℤ) < j then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0) =
          ∑' k : ℕ, f_tail k := by
      have hinj : Function.Injective (fun k : ℕ ↦ i + (ρ : ℤ) + (k : ℤ) + 1) := by
        intro a b hEq
        have hZ : (a : ℤ) = (b : ℤ) := by linarith
        exact Int.ofNat.inj hZ
      rw [← hinj.tsum_eq (f := fun j : ℤ ↦
          if i + (ρ : ℤ) < j then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0)]
      · refine tsum_congr fun k ↦ ?_
        have hgt : i + (ρ : ℤ) < i + (ρ : ℤ) + (k : ℤ) + 1 := by omega
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot]
        dsimp [f_tail]
        have hsub : |h * ((i : ℝ) - ((i + (ρ : ℤ) + (k : ℤ) + 1 : ℤ) : ℝ))| =
            h * ((k + 1 + ρ : ℕ) : ℝ) := by
          push_cast
          rw [show h * ((i : ℝ) - (i + ρ + k + 1)) = -(h * ((k : ℝ) + 1 + ρ)) by ring,
            abs_neg, abs_of_nonneg (by positivity)]
        rw [hsub]
      · intro j hj
        by_contra hnot
        have hgt : i + (ρ : ℤ) < j := by
          by_contra hle
          exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hle)
        exact hnot ⟨(j - i - (ρ : ℤ) - 1).toNat, by dsimp only; omega⟩
    have hneg_eq :
        (∑' j : ℤ, if j < i - (ρ : ℤ) then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0) =
          ∑' k : ℕ, f_tail k := by
      have hinj : Function.Injective (fun k : ℕ ↦ i - (ρ : ℤ) - (k : ℤ) - 1) := by
        intro a b hEq
        have hZ : (a : ℤ) = (b : ℤ) := by linarith
        exact Int.ofNat.inj hZ
      rw [← hinj.tsum_eq (f := fun j : ℤ ↦
          if j < i - (ρ : ℤ) then h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) else 0)]
      · refine tsum_congr fun k ↦ ?_
        have hlt : i - (ρ : ℤ) - (k : ℤ) - 1 < i - (ρ : ℤ) := by omega
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
        dsimp [f_tail]
        have hsub : |h * ((i : ℝ) - ((i - (ρ : ℤ) - (k : ℤ) - 1 : ℤ) : ℝ))| =
            h * ((k + 1 + ρ : ℕ) : ℝ) := by
          push_cast
          rw [show h * ((i : ℝ) - (i - ρ - k - 1)) = h * ((k : ℝ) + 1 + ρ) by ring,
            abs_of_nonneg (by positivity)]
        rw [hsub]
      · intro j hj
        by_contra hnot
        have hlt : j < i - (ρ : ℤ) := by
          by_contra hge
          exact hj (ite_eq_right_iff.mpr fun h ↦ absurd h hge)
        exact hnot ⟨(i - (ρ : ℤ) - 1 - j).toNat, by dsimp only; omega⟩
    rw [hpos_eq, hneg_eq, two_mul]
  have htail_lb :
      (1 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ)) * ((n : ℝ) * h) ^ (-p * θ) ≤
        ∑' k : ℕ, h / (h * ((k + 1 + ρ : ℕ) : ℝ)) ^ (1 + p * θ) := by
    have hρ1_pos : (0 : ℝ) < ((ρ : ℝ) + 1) * h := mul_pos (by positivity) hh
    let g_int : ℝ → ℝ := fun x ↦ (x + ((ρ : ℝ) + 1) * h) ^ (-(1 + p * θ))
    have hg_anti : AntitoneOn g_int (Ici (0 : ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ici.mp hx]) (by linarith) (by linarith)
    have hg_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g_int x := fun x hx ↦
      Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _
    have hg_int : IntegrableOn g_int (Ioi (0 : ℝ)) :=
      integrableOn_add_rpow_Ioi_zero (by linarith) hρ1_pos
    have hdarb := hg_anti.mul_tsum_le_integral_le_mul_tsum hg_int hg_nonneg hh
    have h_int_val :
        ∫ x in Ioi (0 : ℝ), g_int x = (((ρ : ℝ) + 1) * h) ^ (-p * θ) / (p * θ) := by
      have hv := integral_Ioi_add_rpow_of_lt (a := -(1 + p * θ)) (c := ((ρ : ℝ) + 1) * h)
        (by linarith) hρ1_pos
      rw [hv, show -(1 + p * θ) + 1 = -p * θ by ring, show -(-p * θ) = p * θ by ring]
    have h_sum_eq :
        h * (∑' k : ℕ, g_int (h * (k : ℝ))) =
          ∑' k : ℕ, h / (h * ((k + 1 + ρ : ℕ) : ℝ)) ^ (1 + p * θ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [g_int]
      have hbase : h * (k : ℝ) + ((ρ : ℝ) + 1) * h = h * ((k + 1 + ρ : ℕ) : ℝ) := by
        push_cast; ring
      rw [hbase, Real.rpow_neg (by positivity), div_eq_mul_inv]
    have hρ1_le : ((ρ : ℝ) + 1) * h ≤ (3 / 2 : ℝ) * ((n : ℝ) * h) := by
      have h1 : (ρ + 1 : ℕ) ≤ n := by dsimp [ρ]; omega
      have h1r : ((ρ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
      nlinarith
    have hrpow_lb :
        ((3 / 2 : ℝ) * ((n : ℝ) * h)) ^ (-p * θ) ≤ (((ρ : ℝ) + 1) * h) ^ (-p * θ) :=
      Real.rpow_le_rpow_of_nonpos hρ1_pos hρ1_le (by linarith)
    calc (1 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ)) * ((n : ℝ) * h) ^ (-p * θ)
        = ((3 / 2 : ℝ) * ((n : ℝ) * h)) ^ (-p * θ) / (p * θ) := by
          have hr1 : ((3 / 2 : ℝ) * ((n : ℝ) * h)) ^ (-p * θ) =
              (3 / 2 : ℝ) ^ (-p * θ) * ((n : ℝ) * h) ^ (-p * θ) :=
            Real.mul_rpow (by norm_num) (by positivity)
          rw [hr1]
          ring
      _ ≤ (((ρ : ℝ) + 1) * h) ^ (-p * θ) / (p * θ) :=
          div_le_div_of_nonneg_right hrpow_lb hpθ.le
      _ = ∫ x in Ioi (0 : ℝ), g_int x := h_int_val.symm
      _ ≤ h * ∑' k : ℕ, g_int (h * (k : ℝ)) := hdarb.2
      _ = ∑' k : ℕ, h / (h * ((k + 1 + ρ : ℕ) : ℝ)) ^ (1 + p * θ) := h_sum_eq
  have h_final_bound :
      (2 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ)) * ((A.card : ℝ) * h) ^ (-p * θ) ≤
        ∑' j : ℤ, if j ∈ S then (0 : ℝ) else K j := by
    rw [hS_tail_eq]
    have hmul := mul_le_mul_of_nonneg_left htail_lb zero_le_two
    calc (2 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ)) * ((A.card : ℝ) * h) ^ (-p * θ)
        = 2 * ((1 / (p * θ)) * ((3 / 2 : ℝ) ^ (-p * θ)) * ((n : ℝ) * h) ^ (-p * θ)) := by ring
      _ ≤ 2 * ∑' k : ℕ, h / (h * ((k + 1 + ρ : ℕ) : ℝ)) ^ (1 + p * θ) := hmul
  have hK_eq :
      (∑' j : ℤ, if j ∈ A then (0 : ℝ) else K j) =
        ∑' j : ℤ, if j ∈ A then (0 : ℝ) else h / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by
    refine tsum_congr fun j ↦ ?_
    by_cases hjA : j ∈ A
    · simp [hjA]
    · have hji : j ≠ i := fun hEq ↦ hjA (hEq ▸ hi)
      simp [hjA, K, hji]
  rw [← hK_eq]
  exact h_final_bound.trans hK_S_vs_A

end PaperLib.DiscreteSobolev

