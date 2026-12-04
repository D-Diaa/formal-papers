/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealLine

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Zero-Extended Dirichlet Sine Modes in `H¹(ℝ)`

This module constructs and analyzes the zero-extended Dirichlet sine modes on bounded real
intervals `[a, b]` (`a < b`) inside `TauCeti.W1p (volume : Measure ℝ) ⊤ 2`
(`namespace TauCeti.W1p`):

1. **Construction** `TauCeti.W1p.dirichletSineW1p`: for each `k : ℕ`, the mode equal to
   `sin (π * (k + 1) * (x - a) / (b - a))` on `[a, b]` and `0` outside, built via
   `TauCeti.W1p.ofRealLineFTC`.
2. **Pointwise and weak-derivative characterization**: exact pointwise evaluation
   `TauCeti.W1p.realLineEval_dirichletSineW1p` and almost-everywhere weak derivative
   `TauCeti.W1p.h1DerivL_dirichletSineW1p_ae`.
3. **Orthogonality and energy identities**: `L²(ℝ)` orthogonality and norm normalization
   `TauCeti.W1p.integral_dirichletSineW1p_mul`, `H¹₀(a, b)` gradient orthogonality and Dirichlet
   energy `TauCeti.W1p.integral_h1DerivL_dirichletSineW1p_mul`, and disjoint-interval orthogonality
   `TauCeti.W1p.integral_dirichletSineW1p_mul_disjoint`.

## Main declarations

* `TauCeti.W1p.dirichletSineW1p`
* `TauCeti.W1p.realLineEval_dirichletSineW1p`
* `TauCeti.W1p.h1DerivL_dirichletSineW1p_ae`
* `TauCeti.W1p.integral_dirichletSineW1p_mul`
* `TauCeti.W1p.integral_h1DerivL_dirichletSineW1p_mul`
* `TauCeti.W1p.integral_dirichletSineW1p_mul_disjoint`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral
open scoped Distributions ENNReal Interval NNReal Real Topology

namespace TauCeti.W1p

local instance instFactOneLeTwoDirichletSine1D : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma ftc_glue_point {f g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b)
    (x₀ : ℝ) (hL : ∀ a b, a ≤ b → b ≤ x₀ → f b - f a = ∫ x in a..b, g x)
    (hR : ∀ a b, x₀ ≤ a → a ≤ b → f b - f a = ∫ x in a..b, g x) :
    ∀ a b, a ≤ b → f b - f a = ∫ x in a..b, g x := by
  intro a b hab
  rcases le_or_gt b x₀ with hbx | hxb
  · exact hL a b hab hbx
  · rcases le_or_gt x₀ a with hxa | hax
    · exact hR a b hxa hab
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hg a x₀) (hg x₀ b),
        ← hL a x₀ hax.le le_rfl, ← hR x₀ b le_rfl hxb.le]
      ring

private def dirichletSineFun (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc a b then Real.sin (Real.pi * (k + 1) * (x - a) / (b - a)) else 0

private def dirichletSineDerivFun (a b : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo a b then
    (Real.pi * (k + 1) / (b - a)) * Real.cos (Real.pi * (k + 1) * (x - a) / (b - a))
  else 0

private lemma dirichletSineFun_eq_zero_of_le_left {a b : ℝ} (hab : a < b) (k : ℕ)
    {x : ℝ} (hx : x ≤ a) : dirichletSineFun a b k x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [dirichletSineFun, hab.le]
  · simp [dirichletSineFun, not_le.mpr hlt]

private lemma dirichletSineFun_eq_zero_of_ge_right {a b : ℝ} (hab : a < b) (k : ℕ)
    {x : ℝ} (hx : b ≤ x) : dirichletSineFun a b k x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · have harg : Real.pi * ((k : ℝ) + 1) * (b - a) / (b - a) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      push_cast; field_simp [hne]
    simp only [dirichletSineFun, right_mem_Icc.mpr hab.le, ↓reduceIte, harg]
    exact Real.sin_nat_mul_pi (k + 1)
  · simp [dirichletSineFun, not_le.mpr hlt]

private lemma continuous_dirichletSineFun {a b : ℝ} (hab : a < b) (k : ℕ) :
    Continuous (dirichletSineFun a b k) := by
  have huniv : (univ : Set ℝ) = (Iic a ∪ Icc a b) ∪ Ici b := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ici, true_iff]
    rcases le_total x a with hxa | hax
    · exact Or.inl (Or.inl hxa)
    · rcases le_total x b with hxb | hbx
      · exact Or.inl (Or.inr ⟨hax, hxb⟩)
      · exact Or.inr hbx
  rw [← continuousOn_univ, huniv]
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Icc)
    ?_ (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  · exact continuousOn_const.congr fun x hx ↦ dirichletSineFun_eq_zero_of_le_left hab k hx
  · exact (by fun_prop : Continuous fun x ↦
      Real.sin (Real.pi * (k + 1) * (x - a) / (b - a))).continuousOn.congr fun x hx ↦ by
        simp [dirichletSineFun, hx]
  · exact continuousOn_const.congr fun x hx ↦ dirichletSineFun_eq_zero_of_ge_right hab k hx

private lemma memLp_dirichletSineFun {a b : ℝ} (hab : a < b) (k : ℕ) :
    MemLp (dirichletSineFun a b k) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq (continuous_dirichletSineFun hab k).aestronglyMeasurable]
  have hint : IntegrableOn (fun x ↦ (Real.sin (Real.pi * (k + 1) * (x - a) / (b - a))) ^ 2)
      (Icc a b) volume := (by fun_prop : Continuous _).integrableOn_Icc
  refine (hint.integrable_indicator measurableSet_Icc).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Icc a b <;> simp [dirichletSineFun, hx]

private lemma integrable_dirichletSineDerivFun (a b : ℝ) (k : ℕ) :
    Integrable (dirichletSineDerivFun a b k) (volume : Measure ℝ) := by
  have hint : IntegrableOn (fun x : ℝ ↦
      (Real.pi * (k + 1) / (b - a)) * Real.cos (Real.pi * (k + 1) * (x - a) / (b - a)))
      (Ioo a b) volume := (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine (hint.integrable_indicator measurableSet_Ioo).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioo a b <;> simp [dirichletSineDerivFun, hx]

private lemma memLp_dirichletSineDerivFun (a b : ℝ) (k : ℕ) :
    MemLp (dirichletSineDerivFun a b k) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq (integrable_dirichletSineDerivFun a b k).aestronglyMeasurable]
  have hint : IntegrableOn (fun x : ℝ ↦
      ((Real.pi * (k + 1) / (b - a)) * Real.cos (Real.pi * (k + 1) * (x - a) / (b - a))) ^ 2)
      (Ioo a b) volume := (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine (hint.integrable_indicator measurableSet_Ioo).congr (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Ioo a b <;> simp [dirichletSineDerivFun, hx]

private lemma ftc_dirichletSineFun {a b : ℝ} (hab : a < b) (k : ℕ) (s t : ℝ) (hst : s ≤ t) :
    dirichletSineFun a b k t - dirichletSineFun a b k s =
      ∫ x in s..t, dirichletSineDerivFun a b k x := by
  have hi : ∀ p q, IntervalIntegrable (dirichletSineDerivFun a b k) volume p q :=
    fun p q ↦ (integrable_dirichletSineDerivFun a b k).intervalIntegrable
  have hleft : ∀ c d, c ≤ d → d ≤ a →
      dirichletSineFun a b k d - dirichletSineFun a b k c =
        ∫ x in c..d, dirichletSineDerivFun a b k x := by
    intro c d hcd hda
    rw [dirichletSineFun_eq_zero_of_le_left hab k hda,
      dirichletSineFun_eq_zero_of_le_left hab k (hcd.trans hda), sub_self]
    refine ((intervalIntegral.integral_congr fun x hx ↦ ?_).trans
      intervalIntegral.integral_zero).symm
    rw [uIcc_of_le hcd] at hx; simp [dirichletSineDerivFun, not_lt.mpr (hx.2.trans hda)]
  have hmid : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      dirichletSineFun a b k d - dirichletSineFun a b k c =
        ∫ x in c..d, dirichletSineDerivFun a b k x := by
    intro c d hac hcd hdb
    have hfc : dirichletSineFun a b k c = Real.sin (Real.pi * (k + 1) * (c - a) / (b - a)) := by
      simp [dirichletSineFun, hac, hcd.trans hdb]
    have hfd : dirichletSineFun a b k d = Real.sin (Real.pi * (k + 1) * (d - a) / (b - a)) := by
      simp [dirichletSineFun, hac.trans hcd, hdb]
    rw [hfc, hfd]
    have hderiv : ∀ x ∈ uIcc c d,
        HasDerivAt (fun y ↦ Real.sin (Real.pi * (k + 1) * (y - a) / (b - a)))
          ((Real.pi * (k + 1) / (b - a)) *
            Real.cos (Real.pi * (k + 1) * (x - a) / (b - a))) x := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.pi * (k + 1) * (y - a) / (b - a))
          (Real.pi * (k + 1) / (b - a)) x := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
          (((hasDerivAt_id' x).sub_const a).const_mul (Real.pi * (k + 1) / (b - a)))
      simpa [mul_comm] using hd1.sin
    rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable c d)).symm]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne c, volume.ae_ne d] with x hxc hxd hx
    rw [uIoc_of_le hcd] at hx
    have hxIoo : x ∈ Ioo a b :=
      ⟨hac.trans_lt hx.1,
        lt_of_le_of_ne (hx.2.trans hdb) (fun h ↦ hxd (le_antisymm hx.2 (h ▸ hdb)))⟩
    simp [dirichletSineDerivFun, hxIoo]
  have hright : ∀ c d, b ≤ c → c ≤ d →
      dirichletSineFun a b k d - dirichletSineFun a b k c =
        ∫ x in c..d, dirichletSineDerivFun a b k x := by
    intro c d hbc hcd
    rw [dirichletSineFun_eq_zero_of_ge_right hab k (hbc.trans hcd),
      dirichletSineFun_eq_zero_of_ge_right hab k hbc, sub_self]
    refine ((intervalIntegral.integral_congr fun x hx ↦ ?_).trans
      intervalIntegral.integral_zero).symm
    rw [uIcc_of_le hcd] at hx; simp [dirichletSineDerivFun, not_lt.mpr (hbc.trans hx.1)]
  refine ftc_glue_point (f := dirichletSineFun a b k) hi b (fun c d hcd hdb ↦ ?_) hright s t hst
  rcases le_or_gt d a with hda | had
  · exact hleft c d hcd hda
  · rcases le_or_gt a c with hac | hca
    · exact hmid c d hac hcd hdb
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi c a) (hi a d),
        ← hleft c a hca.le le_rfl, ← hmid a d le_rfl had.le hdb]
      ring

/-- Zero-extended `k`-th Dirichlet sine mode on `[a, b]` (`a < b`) in `H¹(ℝ)`, equal to
`sin (π * (k + 1) * (x - a) / (b - a))` on `[a, b]` and `0` outside. -/
def dirichletSineW1p (a b : ℝ) (hab : a < b) (k : ℕ) : W1p (volume : Measure ℝ) ⊤ 2 :=
  ofRealLineFTC (continuous_dirichletSineFun hab k) (memLp_dirichletSineFun hab k)
    (memLp_dirichletSineDerivFun a b k) (ftc_dirichletSineFun hab k)

/-- Pointwise evaluation of `dirichletSineW1p` via `realLineEval`. -/
theorem realLineEval_dirichletSineW1p (a b : ℝ) (hab : a < b) (k : ℕ) (x : ℝ) :
    realLineEval (dirichletSineW1p a b hab k) x =
      if x ∈ Set.Icc a b then Real.sin (Real.pi * (k + 1) * (x - a) / (b - a)) else 0 :=
  realLineEval_ofRealLineFTC (continuous_dirichletSineFun hab k) (memLp_dirichletSineFun hab k)
    (memLp_dirichletSineDerivFun a b k) (ftc_dirichletSineFun hab k) x

/-- Almost-everywhere weak derivative of `dirichletSineW1p` on `ℝ`. -/
theorem h1DerivL_dirichletSineW1p_ae (a b : ℝ) (hab : a < b) (k : ℕ) :
    (h1DerivL (dirichletSineW1p a b hab k) : ℝ → ℝ) =ᵐ[volume] fun x ↦
      if x ∈ Set.Ioo a b then
        (Real.pi * (k + 1) / (b - a)) * Real.cos (Real.pi * (k + 1) * (x - a) / (b - a))
      else 0 :=
  h1DerivL_ofRealLineFTC_ae (continuous_dirichletSineFun hab k) (memLp_dirichletSineFun hab k)
    (memLp_dirichletSineDerivFun a b k) (ftc_dirichletSineFun hab k)

private lemma integral_sin_mul_sin_pi (j k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((j + 1) * θ) * Real.sin ((k + 1) * θ) =
      if j = k then Real.pi / 2 else 0 := by
  have htrig : ∀ θ : ℝ, Real.sin ((j + 1) * θ) * Real.sin ((k + 1) * θ) =
      (Real.cos (((j : ℤ) - k : ℤ) * θ) - Real.cos (((j : ℤ) + k + 2 : ℤ) * θ)) / 2 := by
    intro θ
    have hs : (((j : ℤ) - k : ℤ) : ℝ) * θ = ((j : ℝ) + 1) * θ - ((k : ℝ) + 1) * θ := by
      push_cast; ring
    have ha : (((j : ℤ) + k + 2 : ℤ) : ℝ) * θ = ((j : ℝ) + 1) * θ + ((k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hs, ha, Real.cos_sub, Real.cos_add]; ring
  have hcos_int : ∀ m : ℤ, m ≠ 0 → ∫ θ in (0 : ℝ)..Real.pi, Real.cos (m * θ) = 0 := by
    intro m hm
    have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u)
      (Int.cast_ne_zero.mpr hm) (a := (0 : ℝ)) (b := Real.pi)
    rw [mul_zero, _root_.integral_cos, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero] at h
    exact h
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
    hcos_int ((j : ℤ) + k + 2) (by omega), sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((j : ℤ) - k : ℤ) * θ) = 0 :=
      hcos_int ((j : ℤ) - k) (by omega)
    rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]; ring

/-- `L²(ℝ)` inner product and norm normalization of `dirichletSineW1p` modes on `[a, b]`. -/
theorem integral_dirichletSineW1p_mul (a b : ℝ) (hab : a < b) (j k : ℕ) :
    ∫ x : ℝ, realLineEval (dirichletSineW1p a b hab j) x *
        realLineEval (dirichletSineW1p a b hab k) x =
      if j = k then (b - a) / 2 else 0 := by
  simp_rw [realLineEval_dirichletSineW1p]
  have hind : (fun x : ℝ ↦
      (if x ∈ Icc a b then Real.sin (Real.pi * (j + 1) * (x - a) / (b - a)) else 0) *
      (if x ∈ Icc a b then Real.sin (Real.pi * (k + 1) * (x - a) / (b - a)) else 0)) =
      (Icc a b).indicator fun x ↦
        Real.sin (Real.pi * (j + 1) * (x - a) / (b - a)) *
        Real.sin (Real.pi * (k + 1) * (x - a) / (b - a)) := by
    ext x; by_cases hx : x ∈ Icc a b <;> simp [hx]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  let c : ℝ := Real.pi / (b - a)
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun θ : ℝ ↦ Real.sin ((j + 1) * θ) * Real.sin ((k + 1) * θ))
    (a := a) (b := b) (div_ne_zero Real.pi_ne_zero hba) (c * a)
  have hright : c * b - c * a = Real.pi := by simp only [c]; rw [← mul_sub, div_mul_cancel₀ _ hba]
  rw [sub_self, hright] at hsub
  have hcongr : ∫ x in a..b,
      Real.sin (Real.pi * (j + 1) * (x - a) / (b - a)) *
      Real.sin (Real.pi * (k + 1) * (x - a) / (b - a)) =
      ∫ x in a..b,
        Real.sin ((j + 1) * (c * x - c * a)) * Real.sin ((k + 1) * (c * x - c * a)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_; simp only [c]; ring_nf
  rw [hcongr, hsub, smul_eq_mul, inv_div, integral_sin_mul_sin_pi j k]
  split_ifs
  · field_simp [Real.pi_ne_zero]
  · simp

/-- `H¹₀(a, b)` gradient inner product and Dirichlet energy normalization of `dirichletSineW1p`. -/
theorem integral_h1DerivL_dirichletSineW1p_mul (a b : ℝ) (hab : a < b) (j k : ℕ) :
    ∫ x : ℝ, (h1DerivL (dirichletSineW1p a b hab j) : ℝ → ℝ) x *
        (h1DerivL (dirichletSineW1p a b hab k) : ℝ → ℝ) x =
      if j = k then (Real.pi * (k + 1)) ^ 2 / (2 * (b - a)) else 0 := by
  have hae : (fun x : ℝ ↦ (h1DerivL (dirichletSineW1p a b hab j) : ℝ → ℝ) x *
      (h1DerivL (dirichletSineW1p a b hab k) : ℝ → ℝ) x) =ᵐ[volume]
      (Ioo a b).indicator fun x ↦
        ((Real.pi * (j + 1) / (b - a)) * (Real.pi * (k + 1) / (b - a))) *
        (Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a))) := by
    filter_upwards [h1DerivL_dirichletSineW1p_ae a b hab j,
      h1DerivL_dirichletSineW1p_ae a b hab k] with x hj hk
    rw [hj, hk]
    by_cases hx : x ∈ Ioo a b
    · simp only [hx, ↓reduceIte, indicator_of_mem, Nat.cast_add, Nat.cast_one]; ring_nf
    · simp [hx]
  rw [integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const_mul]
  by_cases hjk : j = k
  · subst hjk
    have hsq : ∫ x in a..b,
        Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a)) *
        Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * (x - a) / (b - a)) = (b - a) / 2 := by
      simp_rw [← sq]; exact TauCeti.integral_cos_sq_pos (Nat.succ_pos j)
    rw [hsq]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp only [↓reduceIte]; field_simp [hba]
  · rw [TauCeti.integral_cos_mul_cos_eq_zero (Nat.succ_ne_succ_iff.mpr hjk), mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

/-- Disjointness orthogonality: `dirichletSineW1p` modes supported on `[a₁, b₁]` and `[a₂, b₂]`
with `b₁ ≤ a₂` have zero `L²(ℝ)` inner product and zero `L²(ℝ)` gradient inner product. -/
theorem integral_dirichletSineW1p_mul_disjoint {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hdisj : b₁ ≤ a₂) (j k : ℕ) :
    (∫ x : ℝ, realLineEval (dirichletSineW1p a₁ b₁ hab₁ j) x *
        realLineEval (dirichletSineW1p a₂ b₂ hab₂ k) x = 0) ∧
      (∫ x : ℝ, (h1DerivL (dirichletSineW1p a₁ b₁ hab₁ j) : ℝ → ℝ) x *
        (h1DerivL (dirichletSineW1p a₂ b₂ hab₂ k) : ℝ → ℝ) x = 0) := by
  refine ⟨?_, ?_⟩
  · have hzero : ∀ x : ℝ, realLineEval (dirichletSineW1p a₁ b₁ hab₁ j) x *
        realLineEval (dirichletSineW1p a₂ b₂ hab₂ k) x = 0 := by
      intro x
      simp only [realLineEval_dirichletSineW1p]
      split_ifs with h1 h2
      · have hxb : x = b₁ := le_antisymm h1.2 (hdisj.trans h2.1)
        subst hxb
        have harg : Real.pi * ((j : ℝ) + 1) * (x - a₁) / (x - a₁) =
          ((j + 1 : ℕ) : ℝ) * Real.pi := by
          have hne : x - a₁ ≠ 0 := sub_ne_zero.mpr hab₁.ne'
          push_cast; field_simp [hne]
        rw [harg, Real.sin_nat_mul_pi, zero_mul]
      · simp
      · simp
      · simp
    simp [hzero]
  · have hae : (fun x : ℝ ↦ (h1DerivL (dirichletSineW1p a₁ b₁ hab₁ j) : ℝ → ℝ) x *
        (h1DerivL (dirichletSineW1p a₂ b₂ hab₂ k) : ℝ → ℝ) x) =ᵐ[volume] 0 := by
      filter_upwards [h1DerivL_dirichletSineW1p_ae a₁ b₁ hab₁ j,
        h1DerivL_dirichletSineW1p_ae a₂ b₂ hab₂ k] with x hj hk
      rw [hj, hk, Pi.zero_apply]
      split_ifs with h1 h2
      · exfalso; linarith [h1.2, h2.1]
      · simp
      · simp
      · simp
    rw [integral_congr_ae hae]
    simp

end TauCeti.W1p
