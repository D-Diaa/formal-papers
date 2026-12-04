/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Real-Exponent Power Sums and Positive-Measure Power Gram Determinants

Descartes–Rolle root bounds for real-exponent power combinations on `(0, ∞)` and invertibility of
finite power-moment Gram matrices `G i j = ∫ x in S, x ^ (u i + v j) * w x` with respect to any
nonnegative weight `w` that is strictly positive on an open subinterval `(a, b) ⊆ S`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.RealPowerVandermonde.realPowerSum_card_roots_lt`: any finite set of positive roots of
  an `N`-term real-exponent power sum with pairwise distinct exponents and nonzero coefficients
  has cardinality strictly less than `N`.
* `PaperLib.RealPowerVandermonde.realPowerSum_deriv_ne_zero_of_card_roots_eq`: if an `N`-term
  real-exponent power sum vanishes on `N - 1` points in `(0, ∞)`, those points exhaust all
  positive roots and are simple.
* `PaperLib.RealPowerVandermonde.exists_realPowerSum_mul_nonneg_and_ne_zero`: given a nonzero
  real-exponent power sum `Q` with distinct exponents and another distinct exponent family `u`,
  there exists a nonzero power sum `P` with exponents `u` such that `P x * Q x ≥ 0` on `(0, ∞)`
  and `P x * Q x > 0` away from the finite positive zero set of `Q`.
* `PaperLib.Matrix.realPowerGram_det_ne_zero`: nonsingularity of the real-power Gram matrix
  `G i j = ∫ x in S, x ^ (u i + v j) * w x` for injective real exponents `u, v : Fin N → ℝ` when
  `S ⊆ [0, ∞)` is measurable, contains a nonempty open interval `(a, b)`, `w ≥ 0` on `S`,
  `w > 0` on `(a, b)`, and each entry integrand is integrable on `S`.

## References

* G. Pólya and G. Szegő, *Problems and Theorems in Analysis II*, Classics in Mathematics,
  Springer, 1998, Part V, Chapter 1, Problem 77, ISBN 978-3-540-63686-1,
  doi:10.1007/978-3-642-61905-2.
* M. Gasca and C. A. Micchelli (eds.), *Total Positivity and Its Applications*, Mathematics and
  Its Applications, Vol. 359, Springer, 1996, ISBN 978-0-7923-3924-3,
  doi:10.1007/978-94-015-8674-0.

## Tags

power sum, Descartes rule of signs, Rolle's theorem, generalized Vandermonde, Gram matrix
-/

public section

namespace PaperLib

namespace RealPowerVandermonde

open Filter Finset Set Topology

section Helpers

private lemma hasDerivAt_realPowerSum {N : ℕ} (u c : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ ∑ i : Fin N, c i * t ^ u i)
      (∑ i : Fin N, c i * u i * x ^ (u i - 1)) x := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t ↦ c i * t ^ u i) (c i * (u i * x ^ (u i - 1))) x := fun i _ ↦
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (c i)
  have hsum : (∑ i : Fin N, fun t : ℝ ↦ c i * t ^ u i) = fun t ↦ ∑ i : Fin N, c i * t ^ u i := by
    ext t
    simp [Finset.sum_apply]
  rw [← hsum]
  simpa [mul_assoc] using HasDerivAt.sum h1

private lemma continuousAt_realPowerSum {N : ℕ} (u c : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t ↦ ∑ i : Fin N, c i * t ^ u i) x :=
  (hasDerivAt_realPowerSum u c hx).continuousAt

private lemma realPowerSum_shift_factor {N : ℕ} (u c : Fin N → ℝ) (u₀ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    x ^ (-u₀) * (∑ i : Fin N, c i * x ^ u i) = ∑ i : Fin N, c i * x ^ (u i - u₀) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    x ^ (-u₀) * (c i * x ^ u i) = c i * (x ^ (-u₀) * x ^ u i) := by ring
    _ = c i * x ^ (-u₀ + u i) := by rw [← Real.rpow_add hx]
    _ = c i * x ^ (u i - u₀) := by ring_nf

private lemma realPowerSum_succ_shift {m : ℕ} (u c : Fin (m + 1) → ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (-u 0) * (∑ i : Fin (m + 1), c i * x ^ u i) =
      c 0 + ∑ j : Fin m, c j.succ * x ^ (u j.succ - u 0) := by
  rw [realPowerSum_shift_factor u c (u 0) hx, Fin.sum_univ_succ, sub_self, Real.rpow_zero, mul_one]

private lemma deriv_realPowerSum_succ_shift {m : ℕ} (u c : Fin (m + 1) → ℝ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (fun t ↦ c 0 + ∑ j : Fin m, c j.succ * t ^ (u j.succ - u 0))
      (∑ j : Fin m, (c j.succ * (u j.succ - u 0)) * x ^ (u j.succ - u 0 - 1)) x := by
  simpa using (hasDerivAt_realPowerSum (fun j : Fin m ↦ u j.succ - u 0)
    (fun j : Fin m ↦ c j.succ) hx).const_add (c 0)

private lemma realPowerSum_deriv_injective {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : Function.Injective u) :
    Function.Injective (fun j : Fin m ↦ u j.succ - u 0 - 1) := by
  intro j₁ j₂ h
  have : u j₁.succ = u j₂.succ := by linarith
  exact Fin.succ_injective _ (hu this)

private lemma realPowerSum_deriv_ne_zero {m : ℕ} {u c : Fin (m + 1) → ℝ}
    (hu : Function.Injective u) (hc0 : c 0 ≠ 0) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hroot : ∑ i : Fin (m + 1), c i * x₀ ^ u i = 0) :
    (fun j : Fin m ↦ c j.succ * (u j.succ - u 0)) ≠ 0 := by
  intro hzero
  have hsub : ∀ j : Fin m, c j.succ = 0 := fun j ↦
    (mul_eq_zero.mp (congr_fun hzero j)).resolve_right
      (sub_ne_zero.mpr (hu.ne (Fin.succ_ne_zero j)))
  have hg0 : c 0 + ∑ j : Fin m, c j.succ * x₀ ^ (u j.succ - u 0) = 0 := by
    rw [← realPowerSum_succ_shift u c hx₀, hroot, mul_zero]
  rw [Finset.sum_eq_zero (fun j _ ↦ by rw [hsub j, zero_mul]), add_zero] at hg0
  exact hc0 hg0

private lemma exists_rolle_roots_realPowerSum_shift {m l : ℕ} {u c : Fin (m + 1) → ℝ}
    {emb : Fin (l + 1) ↪o ℝ} (hemb_pos : ∀ k, 0 < emb k)
    (hroot : ∀ k, ∑ i : Fin (m + 1), c i * (emb k) ^ u i = 0) :
    ∃ y : Fin l → ℝ, StrictMono y ∧
      (∀ k, y k ∈ Ioo (emb k.castSucc) (emb k.succ)) ∧
      (∀ k, ∑ j : Fin m, (c j.succ * (u j.succ - u 0)) * (y k) ^ (u j.succ - u 0 - 1) = 0) := by
  let g : ℝ → ℝ := fun t ↦ c 0 + ∑ j : Fin m, c j.succ * t ^ (u j.succ - u 0)
  have hg_zero : ∀ k, g (emb k) = 0 := fun k ↦ by
    dsimp [g]
    rw [← realPowerSum_succ_shift u c (hemb_pos k), hroot k, mul_zero]
  have hrolle : ∀ k : Fin l, ∃ y ∈ Ioo (emb k.castSucc) (emb k.succ),
      ∑ j : Fin m, (c j.succ * (u j.succ - u 0)) * y ^ (u j.succ - u 0 - 1) = 0 := by
    intro k
    have hlt : emb k.castSucc < emb k.succ :=
      emb.lt_iff_lt.mpr (Fin.castSucc_lt_succ (i := k))
    have hcont : ContinuousOn g (Icc (emb k.castSucc) (emb k.succ)) := by
      refine continuousOn_const.add (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
      refine continuousOn_const.mul fun x hx ↦ ?_
      have hxpos : 0 < x := lt_of_lt_of_le (hemb_pos k.castSucc) hx.1
      exact (Real.continuousAt_rpow_const x (u j.succ - u 0)
        (Or.inl hxpos.ne')).continuousWithinAt
    obtain ⟨y, hyIoo, hyderiv⟩ := exists_deriv_eq_zero hlt hcont
      ((hg_zero k.castSucc).trans (hg_zero k.succ).symm)
    refine ⟨y, hyIoo, ?_⟩
    rw [← (deriv_realPowerSum_succ_shift u c (lt_trans (hemb_pos k.castSucc) hyIoo.1)).deriv]
    exact hyderiv
  choose y hyIoo hyroot using hrolle
  have hy_strict : StrictMono y := fun a b hab ↦
    lt_trans (lt_of_lt_of_le (hyIoo a).2 (emb.le_iff_le.mpr (Nat.succ_le_of_lt hab))) (hyIoo b).1
  exact ⟨y, hy_strict, hyIoo, hyroot⟩

private lemma realPowerSum_shift_deriv_eq_zero {m : ℕ} {u c : Fin (m + 1) → ℝ} {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hroot : ∑ i : Fin (m + 1), c i * x₀ ^ u i = 0)
    (hderiv : deriv (fun t ↦ ∑ i : Fin (m + 1), c i * t ^ u i) x₀ = 0) :
    ∑ j : Fin m, (c j.succ * (u j.succ - u 0)) * x₀ ^ (u j.succ - u 0 - 1) = 0 := by
  let g : ℝ → ℝ := fun t ↦ c 0 + ∑ j : Fin m, c j.succ * t ^ (u j.succ - u 0)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (-u 0)) ((-u 0) * x₀ ^ (-u 0 - 1)) x₀ :=
    Real.hasDerivAt_rpow_const (Or.inl hx₀.ne')
  have h2 := hasDerivAt_realPowerSum u c hx₀
  have heq : (fun t ↦ t ^ (-u 0) * ∑ i : Fin (m + 1), c i * t ^ u i) =ᶠ[𝓝 x₀] g := by
    filter_upwards [eventually_gt_nhds hx₀] with t ht
    exact realPowerSum_succ_shift u c ht
  have hd_eq : deriv g x₀ =
      x₀ ^ (-u 0) * deriv (fun t ↦ ∑ i : Fin (m + 1), c i * t ^ u i) x₀ +
        (-u 0) * x₀ ^ (-u 0 - 1) * (∑ i : Fin (m + 1), c i * x₀ ^ u i) := by
    have hmul : HasDerivAt (fun t ↦ t ^ (-u 0) * ∑ i : Fin (m + 1), c i * t ^ u i)
        ((-u 0) * x₀ ^ (-u 0 - 1) * (∑ i : Fin (m + 1), c i * x₀ ^ u i) +
          x₀ ^ (-u 0) * (∑ i : Fin (m + 1), c i * u i * x₀ ^ (u i - 1))) x₀ := h1.mul h2
    rw [← Filter.EventuallyEq.deriv_eq heq, hmul.deriv, h2.deriv]
    ring
  rw [← (deriv_realPowerSum_succ_shift u c hx₀).deriv, hd_eq, hderiv, hroot,
    mul_zero, mul_zero, add_zero]

private lemma mul_sign_eventually_of_deriv_ne_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : HasDerivAt f (deriv f x₀) x₀) (hf0 : f x₀ = 0) (hfd : deriv f x₀ ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f (x₀ - r) * f (x₀ + r) < 0 := by
  have h1 : Tendsto (fun r : ℝ ↦ (f (x₀ + r) - f x₀) / r) (𝓝[>] 0) (𝓝 (deriv f x₀)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using hf.tendsto_slope_zero_right
  have h2 : Tendsto (fun r : ℝ ↦ (f (x₀ - r) - f x₀) / (-r)) (𝓝[>] 0) (𝓝 (deriv f x₀)) := by
    have hneg : Tendsto (fun r : ℝ ↦ -r) (𝓝[>] 0) (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hid.neg
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        change -r < 0
        linarith
    have hcomp := hf.tendsto_slope_zero_left.comp hneg
    rw [Function.comp_def] at hcomp
    simp only [sub_eq_add_neg] at hcomp ⊢
    exact hcomp.congr fun r ↦ by ring
  simp only [hf0, sub_zero] at h1 h2
  have hprod : Tendsto (fun r : ℝ ↦ (f (x₀ - r) / (-r)) * (f (x₀ + r) / r))
      (𝓝[>] 0) (𝓝 (deriv f x₀ * deriv f x₀)) := h2.mul h1
  filter_upwards [hprod.eventually (Ioi_mem_nhds (mul_self_pos.mpr hfd)),
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  have hrew : (f (x₀ - r) / (-r)) * (f (x₀ + r) / r) = -(f (x₀ - r) * f (x₀ + r)) / (r * r) := by
    field_simp [hr0.ne']
  rw [hrew, div_pos_iff] at hr
  rcases hr with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · exfalso
    nlinarith

private lemma same_sign_near_of_ne_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hc : ContinuousAt f x₀) (hne : f x₀ ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < f (x₀ - r) * f (x₀ + r) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ f (x₀ - r) * f (x₀ + r)) 0 := by
    have h1 : ContinuousAt (fun r : ℝ ↦ f (x₀ - r)) 0 :=
      (by simpa [sub_zero] using hc : ContinuousAt f (x₀ - 0)).comp
        (continuousAt_const.sub continuousAt_id)
    have h2 : ContinuousAt (fun r : ℝ ↦ f (x₀ + r)) 0 :=
      (by simpa [add_zero] using hc : ContinuousAt f (x₀ + 0)).comp
        (continuousAt_const.add continuousAt_id)
    exact h1.mul h2
  have h0 : 0 < f (x₀ - 0) * f (x₀ + 0) := by
    simpa using mul_self_pos.mpr hne
  exact (hcont.eventually (Ioi_mem_nhds h0)).filter_mono nhdsWithin_le_nhds

private lemma constant_on_Ioi_of_locally_constant {s : ℝ → ℤ}
    (hloc : ∀ x ∈ Ioi (0 : ℝ), ∀ᶠ y in 𝓝 x, s y = s x) {a b : ℝ}
    (ha : a ∈ Ioi (0 : ℝ)) (hb : b ∈ Ioi (0 : ℝ)) : s b = s a := by
  let U : Set ℝ := {y ∈ Ioi (0 : ℝ) | s y = s a}
  let V : Set ℝ := {y ∈ Ioi (0 : ℝ) | s y ≠ s a}
  have hUopen : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [isOpen_Ioi.mem_nhds hx.1, hloc x hx.1] with y hy1 hy2
    exact ⟨hy1, hy2.trans hx.2⟩
  have hVopen : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [isOpen_Ioi.mem_nhds hx.1, hloc x hx.1] with y hy1 hy2
    exact ⟨hy1, fun h ↦ hx.2 (hy2.symm.trans h)⟩
  have hcover : Ioi (0 : ℝ) ⊆ U ∪ V := fun x hx ↦ by
    by_cases h : s x = s a
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    exact h2 h1
  have hsub := isConnected_Ioi.isPreconnected.subset_left_of_subset_union
    hUopen hVopen hdisj hcover ⟨a, ha, ha, rfl⟩
  exact (hsub hb).2

private lemma continuousOn_uIcc_mul_pos_of_ne_zero {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (uIcc a b)) (hne : ∀ w ∈ uIcc a b, f w ≠ 0) :
    0 < f a * f b := by
  by_contra! hle
  have hlt : f a * f b < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero (hne a left_mem_uIcc) (hne b right_mem_uIcc))
  have h0mem : (0 : ℝ) ∈ uIcc (f a) (f b) := by
    rcases mul_neg_iff.mp hlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Icc_subset_uIcc' ⟨hb.le, ha.le⟩
    · exact Icc_subset_uIcc ⟨ha.le, hb.le⟩
  obtain ⟨w, hw, hfw⟩ := intermediate_value_uIcc hcont h0mem
  exact hne w hw hfw

private lemma exists_isolated_nbhd_in_Ioi {S : Finset ℝ} (hSpos : (↑S : Set ℝ) ⊆ Ioi 0)
    {z : ℝ} (hz : z ∈ S) :
    ∃ δ > 0, δ ≤ z / 2 ∧ ∀ y ∈ Ioo (z - δ) (z + δ), y ≠ z → y ∉ S := by
  obtain ⟨δ₁, hδ₁pos, hδ₁ball⟩ := Metric.isOpen_iff.mp
    (S.erase z).finite_toSet.isClosed.isOpen_compl z (by simp)
  refine ⟨min δ₁ (z / 2), lt_min hδ₁pos (half_pos (hSpos hz)), min_le_right _ _,
    fun y hy hyz hyS ↦ ?_⟩
  have hdist : dist y z < δ₁ := by
    rw [Real.dist_eq, abs_lt]
    have : min δ₁ (z / 2) ≤ δ₁ := min_le_left _ _
    constructor <;> linarith [hy.1, hy.2]
  exact hδ₁ball hdist (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyz, hyS⟩))

private lemma mul_pos_on_punctured_nbhd {f : ℝ → ℝ} {S : Finset ℝ}
    (hcont : ∀ x > 0, ContinuousAt f x) (hne : ∀ x > 0, x ∉ S → f x ≠ 0)
    {z δ : ℝ} (hδpos : 0 < δ) (hδz : δ ≤ z / 2)
    (hiso : ∀ y ∈ Ioo (z - δ) (z + δ), y ≠ z → y ∉ S) :
    (∀ y ∈ Ioo (z - δ) z, 0 < f y * f (z - δ / 2)) ∧
      (∀ y ∈ Ioo z (z + δ), 0 < f y * f (z + δ / 2)) := by
  refine ⟨fun y hy ↦ continuousOn_uIcc_mul_pos_of_ne_zero ?_ ?_,
    fun y hy ↦ continuousOn_uIcc_mul_pos_of_ne_zero ?_ ?_⟩
  · intro w hw
    have hw_gt : z - δ < w := lt_of_lt_of_le (lt_min hy.1 (by linarith)) hw.1
    have hw_pos : 0 < w := by linarith
    exact (hcont w hw_pos).continuousWithinAt
  · intro w hw
    have hw_gt : z - δ < w := lt_of_lt_of_le (lt_min hy.1 (by linarith)) hw.1
    have hw_lt : w < z := lt_of_le_of_lt hw.2 (max_lt hy.2 (by linarith))
    have hw_pos : 0 < w := by linarith
    exact hne w hw_pos (hiso w ⟨hw_gt, by linarith⟩ hw_lt.ne)
  · intro w hw
    have hw_gt : z < w := lt_of_lt_of_le (lt_min hy.1 (by linarith)) hw.1
    have hw_pos : 0 < w := by linarith
    exact (hcont w hw_pos).continuousWithinAt
  · intro w hw
    have hw_gt : z < w := lt_of_lt_of_le (lt_min hy.1 (by linarith)) hw.1
    have hw_lt : w < z + δ := lt_of_le_of_lt hw.2 (max_lt hy.2 (by linarith))
    have hw_pos : 0 < w := by linarith
    exact hne w hw_pos (hiso w ⟨by linarith, hw_lt⟩ hw_gt.ne')

end Helpers

/-- For pairwise distinct real exponents `u : Fin N → ℝ` and nonzero coefficients `c : Fin N → ℝ`,
any finite set of positive roots of `x ↦ ∑ i, c i * x ^ (u i)` has cardinality strictly less
than `N`. -/
theorem realPowerSum_card_roots_lt :
    ∀ {N : ℕ} {u c : Fin N → ℝ}, Function.Injective u → c ≠ 0 →
      ∀ {S : Finset ℝ}, (↑S : Set ℝ) ⊆ Ioi 0 →
        (∀ x ∈ S, ∑ i : Fin N, c i * x ^ u i = 0) → S.card < N
  | 0, _, c, _, hc, _, _, _ => False.elim (hc (funext fun i ↦ Fin.elim0 i))
  | m + 1, u, c, hu, hc, S, hSpos, hSroot => by
    -- Step 1: Drop `i = 0` if `c 0 = 0`; else assume `m + 1 ≤ S.card` and pick `m + 1` roots.
    by_cases hc0 : c 0 = 0
    · have hc' : (fun j : Fin m ↦ c j.succ) ≠ 0 := fun hzero ↦ hc <| funext fun i ↦
        Fin.cases hc0 (fun j ↦ congr_fun hzero j) i
      have hroot' : ∀ x ∈ S, ∑ j : Fin m, c j.succ * x ^ u j.succ = 0 := fun x hx ↦ by
        have h := hSroot x hx
        rwa [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at h
      exact Nat.lt_succ_of_lt
        (realPowerSum_card_roots_lt (hu.comp (Fin.succ_injective m)) hc' hSpos hroot')
    · by_contra! hcard
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
      let emb : Fin (m + 1) ↪o ℝ := T.orderEmbOfFin hTcard
      have hemb_pos : ∀ k : Fin (m + 1), 0 < emb k :=
        fun k ↦ hSpos (hTS (T.orderEmbOfFin_mem hTcard k))
      have hemb_root : ∀ k : Fin (m + 1), ∑ i : Fin (m + 1), c i * (emb k) ^ u i = 0 :=
        fun k ↦ hSroot (emb k) (hTS (T.orderEmbOfFin_mem hTcard k))
      cases m with
      | zero =>
        have h0 := hemb_root 0
        rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
        exact hc0 ((mul_eq_zero.mp h0).resolve_right (Real.rpow_pos_of_pos (hemb_pos 0) _).ne')
      | succ n =>
        -- Step 2: Apply Rolle's theorem to `x ↦ x ^ (-u 0) * ∑ i, c i * x ^ u i` across `emb`.
        obtain ⟨y, hy_strict, hyIoo, hyroot⟩ :=
          exists_rolle_roots_realPowerSum_shift hemb_pos hemb_root
        let c' : Fin (n + 1) → ℝ := fun j ↦ c j.succ * (u j.succ - u 0)
        let u' : Fin (n + 1) → ℝ := fun j ↦ u j.succ - u 0 - 1
        have hu' : Function.Injective u' := realPowerSum_deriv_injective hu
        have hc' : c' ≠ 0 := realPowerSum_deriv_ne_zero hu hc0 (hemb_pos 0) (hemb_root 0)
        -- Step 3: Apply the induction hypothesis to the `n + 1` Rolle roots of `g'`.
        let Y : Finset ℝ := Finset.univ.image y
        have hYcard : Y.card = n + 1 := by
          rw [Finset.card_image_of_injective _ hy_strict.injective, Finset.card_fin]
        have hYpos : (↑Y : Set ℝ) ⊆ Ioi 0 := by
          rintro z hz
          rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
          exact lt_trans (hemb_pos k.castSucc) (hyIoo k).1
        have hYroot : ∀ z ∈ Y, ∑ j : Fin (n + 1), c' j * z ^ u' j = 0 := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
          exact hyroot k
        have hlt := realPowerSum_card_roots_lt hu' hc' hYpos hYroot
        omega

/-- If `u : Fin N → ℝ` is injective, `c : Fin N → ℝ` is nonzero, and
`f x = ∑ i, c i * x ^ (u i)` vanishes on a finite subset `S ⊆ (0, ∞)` of cardinality `N - 1`,
then `f` has no positive roots outside `S` and `deriv f x₀ ≠ 0` at every `x₀ ∈ S`. -/
theorem realPowerSum_deriv_ne_zero_of_card_roots_eq {N : ℕ} {u c : Fin N → ℝ}
    (hu : Function.Injective u) (hc : c ≠ 0) {S : Finset ℝ} (hSpos : (↑S : Set ℝ) ⊆ Ioi 0)
    (hScard : S.card = N - 1) (hSroot : ∀ x ∈ S, ∑ i : Fin N, c i * x ^ u i = 0) :
    (∀ x > 0, (∑ i : Fin N, c i * x ^ u i = 0) → x ∈ S) ∧
      (∀ x₀ ∈ S, deriv (fun t ↦ ∑ i : Fin N, c i * t ^ u i) x₀ ≠ 0) := by
  refine ⟨?_, ?_⟩
  · -- Step 1: Any positive root outside `S` would give `N` positive roots.
    intro x hx hfx
    by_contra hxS
    have hins_pos : (↑(insert x S) : Set ℝ) ⊆ Ioi 0 := by
      rw [Finset.coe_insert]
      exact Set.insert_subset_iff.mpr ⟨hx, hSpos⟩
    have hlt := realPowerSum_card_roots_lt hu hc (S := insert x S) hins_pos fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hfx
      · exact hSroot y hyS
    rw [Finset.card_insert_of_notMem hxS, hScard] at hlt
    cases N <;> simp at hc <;> omega
  · -- Step 2: Reduce to `N = n + 2` with `c 0 ≠ 0` and extract `n` inter-root Rolle zeros.
    intro x₀ hx₀ hderiv0
    cases N with
    | zero => exact hc (funext fun i ↦ Fin.elim0 i)
    | succ m =>
      have hc0 : c 0 ≠ 0 := by
        intro hc0
        have hc' : (fun j : Fin m ↦ c j.succ) ≠ 0 := fun hzero ↦ hc <| funext fun i ↦
          Fin.cases hc0 (fun j ↦ congr_fun hzero j) i
        have hlt := realPowerSum_card_roots_lt (hu.comp (Fin.succ_injective m)) hc' hSpos
          fun x hx ↦ by
            have h := hSroot x hx
            rwa [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at h
        omega
      cases m with
      | zero =>
        rw [Nat.succ_sub_one, Finset.card_eq_zero] at hScard
        subst hScard
        simp at hx₀
      | succ n =>
        have hScard' : S.card = n + 1 := by omega
        let emb : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hScard'
        have hemb_pos : ∀ k : Fin (n + 1), 0 < emb k :=
          fun k ↦ hSpos (S.orderEmbOfFin_mem hScard' k)
        have hemb_root : ∀ k : Fin (n + 1), ∑ i : Fin (n + 2), c i * (emb k) ^ u i = 0 :=
          fun k ↦ hSroot (emb k) (S.orderEmbOfFin_mem hScard' k)
        obtain ⟨y, hy_strict, hyIoo, hyroot⟩ :=
          exists_rolle_roots_realPowerSum_shift hemb_pos hemb_root
        let c' : Fin (n + 1) → ℝ := fun j ↦ c j.succ * (u j.succ - u 0)
        let u' : Fin (n + 1) → ℝ := fun j ↦ u j.succ - u 0 - 1
        have hu' : Function.Injective u' := realPowerSum_deriv_injective hu
        have hc' : c' ≠ 0 := realPowerSum_deriv_ne_zero hu hc0 (hemb_pos 0) (hemb_root 0)
        -- Step 3: Combine `x₀` with the `n` Rolle zeros to get `n + 1` positive roots of `g'`.
        have hy_not_mem_S : ∀ k : Fin n, y k ∉ S := by
          intro k hyS
          have hmem_range : y k ∈ Set.range emb := by
            dsimp [emb]
            rwa [S.range_orderEmbOfFin hScard']
          obtain ⟨idx, hidx⟩ := hmem_range
          have hgt : k.castSucc < idx := emb.lt_iff_lt.mp (hidx ▸ (hyIoo k).1)
          have hlt : idx < k.succ := emb.lt_iff_lt.mp (hidx ▸ (hyIoo k).2)
          rw [Fin.lt_def, Fin.val_castSucc] at hgt
          rw [Fin.lt_def, Fin.val_succ] at hlt
          omega
        have hx₀_root' : ∑ j : Fin (n + 1), c' j * x₀ ^ u' j = 0 :=
          realPowerSum_shift_deriv_eq_zero (hSpos hx₀) (hSroot x₀ hx₀) hderiv0
        let Y : Finset ℝ := insert x₀ (Finset.univ.image y)
        have hx₀_not_img : x₀ ∉ Finset.univ.image y := by
          intro h
          rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
          exact hy_not_mem_S k hx₀
        have hYcard : Y.card = n + 1 := by
          rw [Finset.card_insert_of_notMem hx₀_not_img,
            Finset.card_image_of_injective _ hy_strict.injective, Finset.card_fin]
        have hYpos : (↑Y : Set ℝ) ⊆ Ioi 0 := by
          rintro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hSpos hx₀
          · rcases Finset.mem_image.mp hz' with ⟨k, _, rfl⟩
            exact lt_trans (hemb_pos k.castSucc) (hyIoo k).1
        have hYroot : ∀ z ∈ Y, ∑ j : Fin (n + 1), c' j * z ^ u' j = 0 := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx₀_root'
          · rcases Finset.mem_image.mp hz' with ⟨k, _, rfl⟩
            exact hyroot k
        have hlt := realPowerSum_card_roots_lt hu' hc' hYpos hYroot
        omega

section PairingHelpers

private lemma exists_max_realPowerSum_root_finset {N : ℕ} {v d : Fin N → ℝ}
    (hv : Function.Injective v) (hd : d ≠ 0) :
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Ioi 0 ∧
      (∀ x ∈ S, ∑ j : Fin N, d j * x ^ v j = 0) ∧ S.card ≤ N - 1 ∧
      (∀ x > 0, (∑ j : Fin N, d j * x ^ v j = 0) → x ∈ S) := by
  classical
  let Q : ℝ → ℝ := fun x ↦ ∑ j : Fin N, d j * x ^ v j
  let isRootSet : Finset ℝ → Prop := fun S' ↦ (↑S' : Set ℝ) ⊆ Ioi 0 ∧ ∀ x ∈ S', Q x = 0
  have hex_ub : ∃ M : ℕ, ∀ S' : Finset ℝ, isRootSet S' → S'.card ≤ M :=
    ⟨N - 1, fun _ hS' ↦ Nat.le_sub_one_of_lt (realPowerSum_card_roots_lt hv hd hS'.1 hS'.2)⟩
  let M := Nat.find hex_ub
  have hM_ub : ∀ S' : Finset ℝ, isRootSet S' → S'.card ≤ M := Nat.find_spec hex_ub
  have hM_le : M ≤ N - 1 := Nat.find_min' hex_ub
    fun _ hS' ↦ Nat.le_sub_one_of_lt (realPowerSum_card_roots_lt hv hd hS'.1 hS'.2)
  have hex_max : ∃ S : Finset ℝ, S.card = M ∧ isRootSet S := by
    cases hM : M with
    | zero => exact ⟨∅, Finset.card_empty, by simp [isRootSet]⟩
    | succ m' =>
      have hltM : m' < Nat.find hex_ub := by dsimp [M] at hM; omega
      have hnot := Nat.find_min hex_ub hltM
      push Not at hnot
      obtain ⟨S', hS'root, hS'gt⟩ := hnot
      have hS'le : S'.card ≤ m' + 1 := hM ▸ hM_ub S' hS'root
      exact ⟨S', by omega, hS'root⟩
  obtain ⟨S, hScard, hSpos, hSroot⟩ := hex_max
  refine ⟨S, hSpos, hSroot, hScard ▸ hM_le, fun x hx hQx ↦ ?_⟩
  by_contra hxS
  have hins : isRootSet (insert x S) := by
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset_iff.mpr ⟨hx, hSpos⟩
    · rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hQx
      · exact hSroot y hyS
  have hle := hM_ub (insert x S) hins
  rw [Finset.card_insert_of_notMem hxS, hScard] at hle
  omega

private lemma exists_realPowerSum_simple_roots {N : ℕ} {u : Fin N → ℝ}
    (hu : Function.Injective u) {S : Finset ℝ} (hSpos : (↑S : Set ℝ) ⊆ Ioi 0)
    (hScard : S.card < N) :
    ∃ e : Fin N → ℝ, e ≠ 0 ∧
      (∀ x > 0, (∑ i : Fin N, e i * x ^ u i = 0) ↔ x ∈ S) ∧
      (∀ x₀ ∈ S, deriv (fun t ↦ ∑ i : Fin N, e i * t ^ u i) x₀ ≠ 0) := by
  classical
  set k := S.card
  let embS : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  let idx : Fin (k + 1) ↪ Fin N := ⟨fun r ↦ ⟨r.val, by omega⟩, fun a b h ↦ by
    ext
    exact Fin.mk.inj h⟩
  let A : Matrix (Fin k) (Fin (k + 1)) ℝ := Matrix.of fun s r ↦ (embS s) ^ u (idx r)
  have hker : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  obtain ⟨e₀, he₀ker, he₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let e : Fin N → ℝ := fun i ↦ if h : i.val < k + 1 then e₀ ⟨i.val, h⟩ else 0
  have hidx_val : ∀ r : Fin (k + 1), (idx r).val = r.val := fun _ ↦ rfl
  have he_ne : e ≠ 0 := by
    intro hzero
    apply he₀ne
    ext r
    have h := congr_fun hzero (idx r)
    simp only [e, hidx_val, r.isLt, ↓reduceDIte, Pi.zero_apply] at h
    exact h
  have hP_eq : ∀ x : ℝ,
      (∑ i : Fin N, e i * x ^ u i) = ∑ r : Fin (k + 1), e₀ r * x ^ u (idx r) := by
    intro x
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map idx)) (fun i _ hi ↦ by
      have hnot : ¬ i.val < k + 1 := fun hlt ↦
        hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      simp only [e, hnot, ↓reduceDIte, zero_mul])]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [e, hidx_val, r.isLt, ↓reduceDIte]
  have hP_S : ∀ x ∈ S, ∑ i : Fin N, e i * x ^ u i = 0 := by
    intro x hx
    rw [hP_eq]
    have hmem_range : x ∈ Set.range embS := by
      dsimp [embS]
      rwa [S.range_orderEmbOfFin rfl]
    obtain ⟨idxS, hidxS⟩ := hmem_range
    rw [← hidxS]
    have hrow := congr_fun (LinearMap.mem_ker.mp he₀ker) idxS
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hrow
  have hP_props := realPowerSum_deriv_ne_zero_of_card_roots_eq (hu.comp idx.injective) he₀ne
    hSpos (by simp [k]) fun x hx ↦ by
      simp only [Function.comp_apply, ← hP_eq]
      exact hP_S x hx
  refine ⟨e, he_ne, fun x hx ↦ ⟨fun hPx ↦ ?_, hP_S x⟩, fun x₀ hx₀ hderiv0 ↦ ?_⟩
  · exact hP_props.1 x hx (by simp only [Function.comp_apply, ← hP_eq]; exact hPx)
  · have heq : (fun t ↦ ∑ i : Fin N, e i * t ^ u i) =
        fun t ↦ ∑ r : Fin (k + 1), e₀ r * t ^ u (idx r) := funext hP_eq
    exact hP_props.2 x₀ hx₀ (heq ▸ hderiv0)

end PairingHelpers

/-- Given injective real exponents `u, v : Fin N → ℝ` and nonzero `d : Fin N → ℝ`, there exists a
nonzero `e : Fin N → ℝ` whose power sum `P x = ∑ i, e i * x ^ (u i)` pairs with
`Q x = ∑ j, d j * x ^ (v j)` so that `P x * Q x ≥ 0` on `(0, ∞)` and `P x * Q x > 0` outside the
finite positive root set of `Q`. -/
theorem exists_realPowerSum_mul_nonneg_and_ne_zero {N : ℕ} {u v d : Fin N → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : d ≠ 0) :
    ∃ (e : Fin N → ℝ) (S : Finset ℝ), e ≠ 0 ∧ (↑S : Set ℝ) ⊆ Ioi 0 ∧
      (∀ x > 0, x ∉ S → 0 < (∑ i : Fin N, e i * x ^ u i) * (∑ j : Fin N, d j * x ^ v j)) ∧
      (∀ x > 0, x ∈ S → (∑ i : Fin N, e i * x ^ u i) * (∑ j : Fin N, d j * x ^ v j) = 0) := by
  classical
  let Q : ℝ → ℝ := fun x ↦ ∑ j : Fin N, d j * x ^ v j
  -- Step 1: Collect the finite positive root set `S` of `Q` and its sign-change subset `S_chg`.
  obtain ⟨S, hSpos, hSroot, hSle, hQ_all⟩ := exists_max_realPowerSum_root_finset hv hd
  let S_chg : Finset ℝ := S.filter fun z ↦ ∀ᶠ r in 𝓝[>] (0 : ℝ), Q (z - r) * Q (z + r) < 0
  have hS_chg_sub : S_chg ⊆ S := Finset.filter_subset _ S
  have hS_chg_pos : (↑S_chg : Set ℝ) ⊆ Ioi 0 :=
    Set.Subset.trans (Finset.coe_subset.mpr hS_chg_sub) hSpos
  have hk_lt_N : S_chg.card < N := by
    have hk_le : S_chg.card ≤ N - 1 := le_trans (Finset.card_le_card hS_chg_sub) hSle
    cases N with
    | zero => exact False.elim (hd (funext fun j ↦ Fin.elim0 j))
    | succ n => omega
  -- Step 2: Construct `P` with simple roots precisely at `S_chg`.
  obtain ⟨e, he_ne, hP_iff, hP_deriv⟩ :=
    exists_realPowerSum_simple_roots hu hS_chg_pos hk_lt_N
  let P : ℝ → ℝ := fun x ↦ ∑ i : Fin N, e i * x ^ u i
  have hP_all : ∀ x > 0, P x = 0 → x ∈ S_chg := fun x hx hPx ↦ (hP_iff x hx).mp hPx
  have hP_S : ∀ x ∈ S_chg, P x = 0 := fun x hx ↦ (hP_iff x (hS_chg_pos hx)).mpr hx
  -- Step 3: Verify `Q` keeps the same sign across non-sign-changing roots, so `P * Q` never flips.
  have hQ_not_chg : ∀ z ∈ S, z ∉ S_chg →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < Q (z - r) * Q (z + r) := by
    intro z hz hz_not
    obtain ⟨δ₀, hδ₀pos, hδ₀z, hiso⟩ := exists_isolated_nbhd_in_Ioi hSpos hz
    obtain ⟨hQ_same_left, hQ_same_right⟩ := mul_pos_on_punctured_nbhd
      (fun x hx ↦ continuousAt_realPowerSum v d hx)
      (fun x hx hxS hQ0 ↦ hxS (hQ_all x hx hQ0)) hδ₀pos hδ₀z hiso
    have hne_half : ∀ r ∈ Ioo (0 : ℝ) δ₀, Q (z - r) ≠ 0 ∧ Q (z + r) ≠ 0 := by
      intro r hr
      refine ⟨fun h0 ↦ hiso (z - r) ⟨by linarith [hr.2], by linarith [hr.1, hδ₀pos]⟩
        (by linarith [hr.1]) (hQ_all (z - r) (by linarith [hr.2, hδ₀z]) h0),
        fun h0 ↦ hiso (z + r) ⟨by linarith [hr.1, hδ₀pos], by linarith [hr.2]⟩
          (by linarith [hr.1]) (hQ_all (z + r) (by linarith [hSpos hz, hr.1]) h0)⟩
    have hhalf_mem : δ₀ / 2 ∈ Ioo (0 : ℝ) δ₀ := ⟨half_pos hδ₀pos, half_lt_self hδ₀pos⟩
    have hmid : 0 < Q (z - δ₀ / 2) * Q (z + δ₀ / 2) := by
      by_contra! hle
      have hlt0 : Q (z - δ₀ / 2) * Q (z + δ₀ / 2) < 0 := lt_of_le_of_ne hle
        (mul_ne_zero (hne_half _ hhalf_mem).1 (hne_half _ hhalf_mem).2)
      apply hz_not
      rw [Finset.mem_filter]
      refine ⟨hz, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hδ₀pos] with r hr
      have h1 : 0 < Q (z - r) * Q (z - δ₀ / 2) :=
        hQ_same_left (z - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h2 : 0 < Q (z + r) * Q (z + δ₀ / 2) :=
        hQ_same_right (z + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hsq : 0 < (Q (z - δ₀ / 2)) ^ 2 * (Q (z + δ₀ / 2)) ^ 2 := mul_pos
        (sq_pos_of_ne_zero (hne_half _ hhalf_mem).1) (sq_pos_of_ne_zero (hne_half _ hhalf_mem).2)
      have hmul : (Q (z - r) * Q (z + r)) * ((Q (z - δ₀ / 2)) ^ 2 * (Q (z + δ₀ / 2)) ^ 2) < 0 := by
        have : (Q (z - r) * Q (z + r)) * ((Q (z - δ₀ / 2)) ^ 2 * (Q (z + δ₀ / 2)) ^ 2) =
            (Q (z - r) * Q (z - δ₀ / 2)) * (Q (z + r) * Q (z + δ₀ / 2)) *
              (Q (z - δ₀ / 2) * Q (z + δ₀ / 2)) := by ring
        rw [this]
        exact mul_neg_of_pos_of_neg (mul_pos h1 h2) hlt0
      exact (mul_neg_iff.mp hmul).resolve_left (fun h ↦ by linarith) |>.1
    filter_upwards [Ioo_mem_nhdsGT hδ₀pos] with r hr
    have h1 : 0 < Q (z - r) * Q (z - δ₀ / 2) :=
      hQ_same_left (z - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h2 : 0 < Q (z + r) * Q (z + δ₀ / 2) :=
      hQ_same_right (z + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hsq : 0 < (Q (z - δ₀ / 2)) ^ 2 * (Q (z + δ₀ / 2)) ^ 2 := mul_pos
      (sq_pos_of_ne_zero (hne_half _ hhalf_mem).1) (sq_pos_of_ne_zero (hne_half _ hhalf_mem).2)
    have hmul : 0 < (Q (z - r) * Q (z + r)) * ((Q (z - δ₀ / 2)) ^ 2 * (Q (z + δ₀ / 2)) ^ 2) := by
      have : (Q (z - r) * Q (z + r)) * ((Q (z - δ₀ / 2)) ^ 2 * (Q (z + δ₀ / 2)) ^ 2) =
          (Q (z - r) * Q (z - δ₀ / 2)) * (Q (z + r) * Q (z + δ₀ / 2)) *
            (Q (z - δ₀ / 2) * Q (z + δ₀ / 2)) := by ring
      rw [this]
      exact mul_pos (mul_pos h1 h2) hmid
    exact (mul_pos_iff.mp hmul).resolve_right (fun h ↦ by linarith) |>.1
  have hPQ_same_symm : ∀ z ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < (P (z - r) * Q (z - r)) * (P (z + r) * Q (z + r)) := by
    intro z hz
    by_cases hz_chg : z ∈ S_chg
    · have hQ_neg : ∀ᶠ r in 𝓝[>] (0 : ℝ), Q (z - r) * Q (z + r) < 0 :=
        (Finset.mem_filter.mp hz_chg).2
      have hP_neg : ∀ᶠ r in 𝓝[>] (0 : ℝ), P (z - r) * P (z + r) < 0 := by
        have hPd := hasDerivAt_realPowerSum u e (hSpos hz)
        exact mul_sign_eventually_of_deriv_ne_zero (hPd.deriv ▸ hPd)
          (hP_S z hz_chg) (hP_deriv z hz_chg)
      filter_upwards [hP_neg, hQ_neg] with r hPr hQr
      have : (P (z - r) * Q (z - r)) * (P (z + r) * Q (z + r)) =
          (P (z - r) * P (z + r)) * (Q (z - r) * Q (z + r)) := by ring
      rw [this]
      exact mul_pos_of_neg_of_neg hPr hQr
    · have hQ_pos := hQ_not_chg z hz hz_chg
      have hP_pos := same_sign_near_of_ne_zero (continuousAt_realPowerSum u e (hSpos hz))
        (fun h0 ↦ hz_chg (hP_all z (hSpos hz) h0))
      filter_upwards [hP_pos, hQ_pos] with r hPr hQr
      have : (P (z - r) * Q (z - r)) * (P (z + r) * Q (z + r)) =
          (P (z - r) * P (z + r)) * (Q (z - r) * Q (z + r)) := by ring
      rw [this]
      exact mul_pos hPr hQr
  -- Step 4: Build a locally constant `{±1}` sign function on `(0, ∞)` extending `sign (P * Q)`.
  have hPQ_ne_off : ∀ x > 0, x ∉ S → P x * Q x ≠ 0 := fun x hx hxS ↦
    mul_ne_zero (fun h0 ↦ hxS (hS_chg_sub (hP_all x hx h0))) (fun h0 ↦ hxS (hQ_all x hx h0))
  have hS_step : ∀ z ∈ S, ∃ δ > 0, ∀ y ∈ Ioo (z - δ) (z + δ), y ≠ z →
      y ∉ S ∧ 0 < (P y * Q y) * (P (z + δ / 2) * Q (z + δ / 2)) := by
    intro z hz
    obtain ⟨δ₁, hδ₁pos, _, hiso₁⟩ := exists_isolated_nbhd_in_Ioi hSpos hz
    obtain ⟨δ₂, hδ₂pos, hδ₂sym⟩ :=
      (Metric.nhdsWithin_basis_ball.eventually_iff).mp (hPQ_same_symm z hz)
    let δ := min (min δ₁ δ₂) (z / 2)
    have hδpos : 0 < δ := lt_min (lt_min hδ₁pos hδ₂pos) (half_pos (hSpos hz))
    have hδ_le_δ₁ : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hiso : ∀ y ∈ Ioo (z - δ) (z + δ), y ≠ z → y ∉ S := fun y hy ↦
      hiso₁ y ⟨by linarith [hy.1, hδ_le_δ₁], by linarith [hy.2, hδ_le_δ₁]⟩
    obtain ⟨hPQ_left, hPQ_right⟩ := mul_pos_on_punctured_nbhd
      (fun x hx ↦ (continuousAt_realPowerSum u e hx).mul (continuousAt_realPowerSum v d hx))
      hPQ_ne_off hδpos (min_le_right _ _) hiso
    have hPQ_left' : ∀ y ∈ Ioo (z - δ) z, 0 < (P y * Q y) * (P (z - δ / 2) * Q (z - δ / 2)) :=
      hPQ_left
    have hPQ_right' : ∀ y ∈ Ioo z (z + δ),
        0 < (P y * Q y) * (P (z + δ / 2) * Q (z + δ / 2)) := hPQ_right
    refine ⟨δ, hδpos, fun y hy hyz ↦ ⟨hiso y hy hyz, ?_⟩⟩
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · have hsame_l := hPQ_left' y ⟨hy.1, hlt⟩
      have hsym : 0 < (P (z - δ / 2) * Q (z - δ / 2)) * (P (z + δ / 2) * Q (z + δ / 2)) := by
        refine hδ₂sym ⟨?_, half_pos hδpos⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]
        have : δ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hsq : 0 < (P (z - δ / 2) * Q (z - δ / 2)) ^ 2 := by
        refine sq_pos_of_ne_zero fun h0 ↦ ?_
        rw [h0, mul_zero] at hsame_l
        exact lt_irrefl 0 hsame_l
      have hmul : 0 < ((P y * Q y) * (P (z + δ / 2) * Q (z + δ / 2))) *
          (P (z - δ / 2) * Q (z - δ / 2)) ^ 2 := by
        have : ((P y * Q y) * (P (z + δ / 2) * Q (z + δ / 2))) *
            (P (z - δ / 2) * Q (z - δ / 2)) ^ 2 =
            ((P y * Q y) * (P (z - δ / 2) * Q (z - δ / 2))) *
              ((P (z - δ / 2) * Q (z - δ / 2)) * (P (z + δ / 2) * Q (z + δ / 2))) := by ring
        rw [this]
        exact mul_pos hsame_l hsym
      exact (mul_pos_iff.mp hmul).resolve_right (fun h ↦ by linarith) |>.1
    · exact hPQ_right' y ⟨hgt, hy.2⟩
  let δ_fn : ℝ → ℝ := fun z ↦ if hz : z ∈ S then Classical.choose (hS_step z hz) else 1
  have hδ_spec : ∀ z ∈ S, 0 < δ_fn z ∧
      ∀ y ∈ Ioo (z - δ_fn z) (z + δ_fn z), y ≠ z →
        y ∉ S ∧ 0 < (P y * Q y) * (P (z + δ_fn z / 2) * Q (z + δ_fn z / 2)) := by
    intro z hz
    simp only [δ_fn, hz, ↓reduceDIte]
    exact Classical.choose_spec (hS_step z hz)
  let σ : ℝ → ℤ := fun x ↦
    if x ∈ S then
      if 0 < P (x + δ_fn x / 2) * Q (x + δ_fn x / 2) then 1 else -1
    else
      if 0 < P x * Q x then 1 else -1
  have hσ_loc : ∀ x ∈ Ioi (0 : ℝ), ∀ᶠ y in 𝓝 x, σ y = σ x := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨hδpos, hδy⟩ := hδ_spec x hxS
      filter_upwards [Ioo_mem_nhds (by linarith : x - δ_fn x < x)
        (by linarith : x < x + δ_fn x)] with y hy
      by_cases hyx : y = x
      · subst hyx
        rfl
      · obtain ⟨hy_not_S, hy_same⟩ := hδy y hy hyx
        simp only [σ, hxS, hy_not_S, ↓reduceIte]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          exact h2 (by nlinarith)
        · exfalso
          exact h1 (by nlinarith)
        · rfl
    · have hnotS_nhds : ∀ᶠ y in 𝓝 x, y ∉ S :=
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds hxS
      have hcont : ContinuousAt (fun t ↦ P t * Q t) x :=
        (continuousAt_realPowerSum u e hx).mul (continuousAt_realPowerSum v d hx)
      have hne : P x * Q x ≠ 0 := hPQ_ne_off x hx hxS
      by_cases hpos : 0 < P x * Q x
      · filter_upwards [hnotS_nhds, hcont.eventually (Ioi_mem_nhds hpos)] with y hyS hypos
        simp only [σ, hyS, hxS, hypos, hpos, ↓reduceIte]
      · have hneg : P x * Q x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
        filter_upwards [hnotS_nhds, hcont.eventually (Iio_mem_nhds hneg)] with y hyS hyneg
        have hnoty : ¬ 0 < P y * Q y := not_lt.mpr hyneg.le
        simp only [σ, hyS, hxS, hnoty, hpos, ↓reduceIte]
  -- Step 5: Pick an off-root point `a > 0` and flip `e` to `-e` if `P a * Q a < 0`.
  obtain ⟨a, ha_pos, ha_not_S⟩ : ∃ a > 0, a ∉ S := by
    obtain ⟨M, hM⟩ := S.bddAbove
    exact ⟨max 1 (M + 1), by positivity,
      fun haS ↦ by linarith [hM haS, le_max_right (1 : ℝ) (M + 1)]⟩
  by_cases ha_sign : 0 < P a * Q a
  · refine ⟨e, S, he_ne, hSpos, fun x hx hxS ↦ ?_, fun x _ hxS ↦ ?_⟩
    · have hσ_eq := constant_on_Ioi_of_locally_constant hσ_loc ha_pos hx
      simp only [σ, ha_not_S, hxS, ha_sign, ↓reduceIte] at hσ_eq
      split_ifs at hσ_eq with hpos
      exact hpos
    · rw [hSroot x hxS, mul_zero]
  · refine ⟨-e, S, neg_ne_zero.mpr he_ne, hSpos, fun x hx hxS ↦ ?_, fun x _ hxS ↦ ?_⟩
    · have hσ_eq := constant_on_Ioi_of_locally_constant hσ_loc ha_pos hx
      simp only [σ, ha_not_S, hxS, ha_sign, ↓reduceIte] at hσ_eq
      split_ifs at hσ_eq with hpos
      have hx_neg : P x * Q x < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) (hPQ_ne_off x hx hxS)
      have hnegP : (∑ i : Fin N, (-e) i * x ^ u i) * Q x = -(P x * Q x) := by
        dsimp [P]
        simp [Finset.sum_neg_distrib]
      dsimp [P, Q] at hx_neg hnegP ⊢
      rw [hnegP]
      linarith
    · rw [hSroot x hxS, mul_zero]

end RealPowerVandermonde

namespace Matrix

open Filter MeasureTheory Set

/-- For injective real exponents `u, v : Fin N → ℝ`, a measurable set `S ⊆ [0, ∞)` containing a
nonempty open interval `(a, b)` with `0 ≤ a < b`, and a weight `w : ℝ → ℝ` that is nonnegative on
`S` and strictly positive on `(a, b)` with `x ↦ x ^ (u i + v j) * w x` integrable on `S`, the
real-power Gram matrix `G i j = ∫ x in S, x ^ (u i + v j) * w x` is nonsingular (`G.det ≠ 0`). -/
theorem realPowerGram_det_ne_zero {N : ℕ} {u v : Fin N → ℝ}
    (hu : Function.Injective u) (hv : Function.Injective v)
    {S : Set ℝ} (hSnonneg : S ⊆ Ici 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hsub : Ioo a b ⊆ S) (hSmeas : MeasurableSet S) {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ S, 0 ≤ w x) (hw_pos : ∀ x ∈ Ioo a b, 0 < w x)
    (hint : ∀ i j : Fin N, IntegrableOn (fun x ↦ x ^ (u i + v j) * w x) S volume) :
    (Matrix.of fun i j : Fin N ↦ ∫ x in S, x ^ (u i + v j) * w x).det ≠ 0 := by
  -- Step 1: Assume `det G = 0`, pick a nonzero `d` with `G *ᵥ d = 0`, and pair `Q` with `P`.
  intro hdet
  obtain ⟨d, hd, hmulVec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨e, Z, _, _, hPQ_pos, hPQ_zero⟩ :=
    RealPowerVandermonde.exists_realPowerSum_mul_nonneg_and_ne_zero hu hv hd
  let P : ℝ → ℝ := fun x ↦ ∑ i : Fin N, e i * x ^ u i
  let Q : ℝ → ℝ := fun x ↦ ∑ j : Fin N, d j * x ^ v j
  -- Step 2: Expand `P * Q * w` a.e. on `S` and integrate to `∑ i, e i * (G *ᵥ d) i = 0`.
  have hae_pos : ∀ᵐ x ∂volume.restrict S, 0 < x := by
    have hne0 : ∀ᵐ x ∂volume.restrict S, x ≠ 0 := by
      rw [ae_iff]
      push Not
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le S {0}).trans_eq (measure_singleton (0 : ℝ)))
    filter_upwards [ae_restrict_mem hSmeas, hne0] with x hxS hx0
    exact lt_of_le_of_ne (hSnonneg hxS) (Ne.symm hx0)
  have hae_eq : (fun x ↦ P x * Q x * w x) =ᵐ[volume.restrict S]
      fun x ↦ ∑ i : Fin N, ∑ j : Fin N, (e i * d j) • (x ^ (u i + v j) * w x) := by
    filter_upwards [hae_pos] with x hx
    dsimp [P, Q]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_add hx]
    ring
  have hint_ij : ∀ i j : Fin N,
      IntegrableOn (fun x ↦ (e i * d j) • (x ^ (u i + v j) * w x)) S volume :=
    fun i j ↦ (hint i j).smul (e i * d j)
  have hint_i : ∀ i : Fin N,
      IntegrableOn (fun x ↦ ∑ j : Fin N, (e i * d j) • (x ^ (u i + v j) * w x)) S volume :=
    fun i ↦ integrable_finsetSum (f := fun j x ↦ (e i * d j) • (x ^ (u i + v j) * w x))
      Finset.univ fun j _ ↦ hint_ij i j
  have hint_sum : IntegrableOn
      (fun x ↦ ∑ i : Fin N, ∑ j : Fin N, (e i * d j) • (x ^ (u i + v j) * w x)) S volume :=
    integrable_finsetSum (f := fun i x ↦ ∑ j : Fin N, (e i * d j) • (x ^ (u i + v j) * w x))
      Finset.univ fun i _ ↦ hint_i i
  have hint_prod : IntegrableOn (fun x ↦ P x * Q x * w x) S volume :=
    hint_sum.congr hae_eq.symm
  have hint_zero : ∫ x in S, P x * Q x * w x = 0 := by
    rw [integral_congr_ae hae_eq,
      integral_finsetSum (f := fun i x ↦ ∑ j : Fin N, (e i * d j) • (x ^ (u i + v j) * w x))
        Finset.univ fun i _ ↦ hint_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum (f := fun j x ↦ (e i * d j) • (x ^ (u i + v j) * w x))
      Finset.univ fun j _ ↦ hint_ij i j]
    have hrow : ∑ j : Fin N, d j * ∫ x in S, x ^ (u i + v j) * w x = 0 := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hmulVec i
    calc
      ∑ j : Fin N, ∫ x in S, (e i * d j) • (x ^ (u i + v j) * w x)
        = ∑ j : Fin N, e i * (d j * ∫ x in S, x ^ (u i + v j) * w x) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_smul, smul_eq_mul, mul_assoc]
      _ = e i * ∑ j : Fin N, d j * ∫ x in S, x ^ (u i + v j) * w x := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hrow, mul_zero]
  -- Step 3: Deduce `P * Q * w = 0` a.e. on `S`, hence on `(a, b)`.
  have hae_nonneg : 0 ≤ᵐ[volume.restrict S] fun x ↦ P x * Q x * w x := by
    filter_upwards [ae_restrict_mem hSmeas, hae_pos] with x hxS hxpos
    have hPQ : 0 ≤ P x * Q x := by
      by_cases hxZ : x ∈ Z
      · exact (hPQ_zero x hxpos hxZ).ge
      · exact (hPQ_pos x hxpos hxZ).le
    exact mul_nonneg hPQ (hw_nonneg x hxS)
  have hae_zero_Ioo : (fun x ↦ P x * Q x * w x) =ᵐ[volume.restrict (Ioo a b)] 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
      ((integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_prod).mp hint_zero)
  -- Step 4: Contradict positivity of `volume ((a, b) \ Z)` where `P * Q * w > 0`.
  have hne_open : (Ioo a b \ (↑Z : Set ℝ)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact Set.Ioo_infinite hab (Z.finite_toSet.subset hempty)
  have hmeas_pos : 0 < volume (Ioo a b \ (↑Z : Set ℝ)) :=
    (isOpen_Ioo.sdiff Z.finite_toSet.isClosed).measure_pos volume hne_open
  have hnull : volume (Ioo a b \ (↑Z : Set ℝ)) = 0 := by
    have hsub_null : Ioo a b \ (↑Z : Set ℝ) ⊆ {x ∈ Ioo a b | P x * Q x * w x ≠ 0} := by
      rintro x ⟨hxIoo, hxZ⟩
      refine ⟨hxIoo, mul_ne_zero ?_ (hw_pos x hxIoo).ne'⟩
      exact (hPQ_pos x (lt_of_le_of_lt ha hxIoo.1) hxZ).ne'
    have hae_eq0 : ∀ᵐ x ∂volume.restrict (Ioo a b), P x * Q x * w x = 0 := hae_zero_Ioo
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae_eq0
    have hinter : {x | P x * Q x * w x ≠ 0} ∩ Ioo a b = {x ∈ Ioo a b | P x * Q x * w x ≠ 0} := by
      ext x
      exact and_comm
    rw [hinter] at hae_eq0
    exact measure_mono_null hsub_null hae_eq0
  exact hmeas_pos.ne' hnull

end Matrix

end PaperLib

namespace RealPowerVandermonde
export PaperLib.RealPowerVandermonde (realPowerSum_card_roots_lt
  realPowerSum_deriv_ne_zero_of_card_roots_eq exists_realPowerSum_mul_nonneg_and_ne_zero)
end RealPowerVandermonde

namespace Matrix
export PaperLib.Matrix (realPowerGram_det_ne_zero)
end Matrix
