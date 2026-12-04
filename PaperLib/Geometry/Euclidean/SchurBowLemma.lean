/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schur's Bow Lemma and the Circle-Concatenation Exit Bound

This file establishes Schur's bow lemma (chord-length comparison theorem) for piecewise-`C²`
unit-speed curves in an arbitrary real inner product space, together with its circle-concatenation
exit corollaries.

## Main declarations

* `EuclideanGeometry.schur_bow_lemma`: if `γ : ℝ → E` is a `C¹` unit-speed curve on `[0, L]`
  whose velocity `T` is differentiable outside a finite set `S` with `‖T' t‖ ≤ κ t` and
  `0 ≤ κ t`, and `γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)` is the planar comparison curve with velocity
  `(cos (θ t), sin (θ t))`, `θ' = κ`, and total turning `θ L - θ 0 ≤ π`, then
  `‖γ₂ L - γ₂ 0‖ ≤ ‖γ L - γ 0‖`.
* `EuclideanGeometry.exists_norm_gt_of_unitSpeed_curvature_le_sq`: circle-concatenation exit
  theorem showing that a unit-speed `C²` curve on `[0, π / κ]` with curvature `≤ κ` starting at
  `x = γ 0` with `0 ≤ ⟪x, T 0⟫_ℝ` and `(2 / κ) * √(‖x‖ ^ 2 - ⟪x, T 0⟫_ℝ ^ 2) < ‖x‖ ^ 2` attains
  `2 / κ < ‖γ t₀‖` at some `t₀ ∈ [0, π / κ]`.
* `EuclideanGeometry.norm_sq_le_of_norm_le_of_curvature_le`,
  `EuclideanGeometry.exists_norm_gt_one_of_unitSpeed_curvature_le_two`,
  `EuclideanGeometry.norm_sq_le_sqrt_of_norm_le_one_of_curvature_le_two`,
  `EuclideanGeometry.norm_pow_four_add_inner_sq_le_norm_sq`, and
  `EuclideanGeometry.norm_sq_add_inner_sq_div_norm_sq_le_one`: contrapositive and `κ = 2`
  specializations.
-/

public section

open Filter Topology
open scoped Real InnerProductSpace

namespace EuclideanGeometry

/-! ### Section 1: Finite-Exception Mean Value Theorem, Piecewise Gluing, and Planar Helpers -/

section Auxiliary

private lemma image_sub_le_mul_sub_of_hasDerivAt_off_finite_aux
    {f f' : ℝ → ℝ} {C : ℝ} {S : Set ℝ} (hS : S.Finite) :
    ∀ (n : ℕ) {a b : ℝ}, a ≤ b →
      (hS.inter_of_left (Set.Ioo a b)).toFinset.card = n →
      ContinuousOn f (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b \ S, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Ioo a b \ S, f' t ≤ C) →
      f b - f a ≤ C * (b - a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hab hcard hf hf' hle
    set F : Finset ℝ := (hS.inter_of_left (Set.Ioo a b)).toFinset
    by_cases hne : F.Nonempty
    · let m := F.min' hne
      have hm_mem : m ∈ F := F.min'_mem hne
      have hm_Ioo : m ∈ Set.Ioo a b := ((Set.Finite.mem_toFinset _).mp hm_mem).2
      have hleft_empty : (hS.inter_of_left (Set.Ioo a m)).toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        have hxF : x ∈ F :=
          (Set.Finite.mem_toFinset _).mpr ⟨hx.1, hx.2.1, hx.2.2.trans hm_Ioo.2⟩
        exact absurd (F.min'_le x hxF) hx.2.2.not_ge
      have hleft := ih 0 (hcard ▸ Finset.card_pos.mpr hne)
        hm_Ioo.1.le (by rw [hleft_empty, Finset.card_empty])
        (hf.mono (Set.Icc_subset_Icc_right hm_Ioo.2.le))
        (fun t ht ↦ hf' t ⟨⟨ht.1.1, ht.1.2.trans hm_Ioo.2⟩, ht.2⟩)
        (fun t ht ↦ hle t ⟨⟨ht.1.1, ht.1.2.trans hm_Ioo.2⟩, ht.2⟩)
      have hsub : (hS.inter_of_left (Set.Ioo m b)).toFinset ⊂ F := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · rw [Set.Finite.mem_toFinset] at hx ⊢
          exact ⟨hx.1, hm_Ioo.1.trans hx.2.1, hx.2.2⟩
        · have hm_in : m ∈ (hS.inter_of_left (Set.Ioo m b)).toFinset := heq.symm ▸ hm_mem
          rw [Set.Finite.mem_toFinset] at hm_in
          exact lt_irrefl m hm_in.2.1
      have hright_lt : (hS.inter_of_left (Set.Ioo m b)).toFinset.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      have hright := ih _ hright_lt hm_Ioo.2.le rfl
        (hf.mono (Set.Icc_subset_Icc_left hm_Ioo.1.le))
        (fun t ht ↦ hf' t ⟨⟨hm_Ioo.1.trans ht.1.1, ht.1.2⟩, ht.2⟩)
        (fun t ht ↦ hle t ⟨⟨hm_Ioo.1.trans ht.1.1, ht.1.2⟩, ht.2⟩)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hnotS : ∀ t ∈ Set.Ioo a b, t ∉ S := by
        intro t ht htS
        have htF : t ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨htS, ht⟩
        rw [hne] at htF
        exact Finset.notMem_empty t htF
      have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := by
        rw [interior_Icc]
        intro t ht
        exact (hf' t ⟨ht, hnotS t ht⟩).differentiableAt.differentiableWithinAt
      have hbound : ∀ t ∈ interior (Set.Icc a b), deriv f t ≤ C := by
        rw [interior_Icc]
        intro t ht
        rw [(hf' t ⟨ht, hnotS t ht⟩).deriv]
        exact hle t ⟨ht, hnotS t ht⟩
      exact (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hf hdiff hbound
        a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab

private lemma image_sub_le_mul_sub_of_hasDerivAt_off_finite
    {f f' : ℝ → ℝ} {C : ℝ} {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ t ∈ Set.Ioo a b \ S, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Set.Ioo a b \ S, f' t ≤ C) :
    f b - f a ≤ C * (b - a) :=
  image_sub_le_mul_sub_of_hasDerivAt_off_finite_aux hS
    ((hS.inter_of_left _).toFinset.card) hab rfl hf hf' hle

private lemma monotoneOn_of_hasDerivAt_nonneg_off_finite
    {f f' : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite) {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ t ∈ Set.Icc a b \ S, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Set.Icc a b \ S, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  have hsub := image_sub_le_mul_sub_of_hasDerivAt_off_finite (f := fun t ↦ -f t)
    (f' := fun t ↦ -f' t) (C := 0) hS hxy (hf.mono (Set.Icc_subset_Icc hx.1 hy.2)).neg
    (fun t ht ↦ (hf' t ⟨⟨hx.1.trans ht.1.1.le, ht.1.2.le.trans hy.2⟩, ht.2⟩).neg)
    (fun t ht ↦ neg_nonpos.mpr
      (hnonneg t ⟨⟨hx.1.trans ht.1.1.le, ht.1.2.le.trans hy.2⟩, ht.2⟩))
  linarith

private lemma integral_inner_eq_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 ≤ L) {γ T : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 L, HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 L)) (v : E) :
    ∫ t in (0 : ℝ)..L, ⟪T t, v⟫_ℝ = ⟪γ L - γ 0, v⟫_ℝ := by
  have hcont_inner : ContinuousOn (fun t ↦ ⟪γ t, v⟫_ℝ) (Set.Icc 0 L) :=
    fun t ht ↦ ((hγ t ht).continuousAt.inner continuousAt_const).continuousWithinAt
  have hderiv_inner : ∀ t ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ ⟪γ s, v⟫_ℝ) ⟪T t, v⟫_ℝ t := by
    intro t ht
    have hd := (hγ t (Set.Ioo_subset_Icc_self ht)).inner ℝ (hasDerivAt_const t v)
    simpa only [inner_zero_right, zero_add] using hd
  have hint_inner : IntervalIntegrable (fun t ↦ ⟪T t, v⟫_ℝ) MeasureTheory.volume 0 L :=
    (ContinuousOn.inner hT_cont continuousOn_const).intervalIntegrable_of_Icc hL
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hcont_inner hderiv_inner hint_inner,
    inner_sub_left]

private lemma inner_vec2 (a b c d : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[c, d]⟫_ℝ = a * c + b * d := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma inner_with_vec2 (v : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ⟪v, (!₂[a, b] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = v 0 * a + v 1 * b := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma norm_sq_vec2_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma norm_sq_vec2 (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_vec2_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma vec2_eq_smul_add (a b : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      b • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i
  · change a = a * 1 + b * 0
    ring
  · change b = a * 0 + b * 1
    ring

private lemma continuousOn_vec2 {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) s := by
  have hfun : (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ f t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        g t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext t i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (vec2_eq_smul_add (f t) (g t))
  rw [hfun]
  exact (hf.smul continuousOn_const).add (hg.smul continuousOn_const)

private lemma hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] t := by
  have hfun : (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        g s • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext s i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (vec2_eq_smul_add (f s) (g s))
  rw [hfun, vec2_eq_smul_add f' g']
  exact (hf.smul_const _).add (hg.smul_const _)

private lemma hasDerivAt_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {a s : ℝ} (hf : HasDerivAt f v (s - a)) :
    HasDerivAt (fun u ↦ f (u - a)) v s := by
  simpa only [Function.comp_def, one_smul] using hf.scomp s ((hasDerivAt_id' s).sub_const a)

private lemma hasDerivAt_piecewise_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {v : E} {a s : ℝ} (hs : s < a) (hf : HasDerivAt f v s) :
    HasDerivAt (fun t ↦ if t ≤ a then f t else g t) v s := by
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hs] with t ht
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht.le h

private lemma hasDerivAt_piecewise_of_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {v : E} {a s : ℝ} (hs : a < s) (hg : HasDerivAt g v s) :
    HasDerivAt (fun t ↦ if t ≤ a then f t else g t) v s := by
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hs] with t ht
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge

private lemma hasDerivAt_piecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {v : E} {a : ℝ}
    (hfg : f a = g a) (hf : HasDerivAt f v a) (hg : HasDerivAt g v a) :
    HasDerivAt (fun t ↦ if t ≤ a then f t else g t) v a := by
  have hleft : HasDerivWithinAt (fun t ↦ if t ≤ a then f t else g t) v (Set.Iic a) a :=
    hf.hasDerivWithinAt.congr (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h)
      (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
  have hright : HasDerivWithinAt (fun t ↦ if t ≤ a then f t else g t) v (Set.Ici a) a :=
    hg.hasDerivWithinAt.congr
      (fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp only [le_refl, ↓reduceIte, hfg]
        · simp only [hlt.not_ge, ↓reduceIte])
      (by simp only [le_refl, ↓reduceIte, hfg])
  have hunion := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma continuousOn_piecewise {X : Type*} [TopologicalSpace X]
    {f g : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hfg : f b = g b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc b c)) :
    ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Set.Icc a c) := by
  have h1 : ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Set.Icc a b) :=
    hf.congr (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h)
  have h2 : ContinuousOn (fun t ↦ if t ≤ b then f t else g t) (Set.Icc b c) :=
    hg.congr (fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp only [le_refl, ↓reduceIte, hfg]
      · simp only [hlt.not_ge, ↓reduceIte])
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

private lemma norm_sub_smul_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ξ ν : E} (hξ : ‖ξ‖ = 1) (hν : ‖ν‖ = 1) (hξν : ⟪ξ, ν⟫_ℝ = 0)
    (c₁ c₂ : ℝ) :
    ‖c₁ • ξ - c₂ • ν‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ, hν, real_inner_comm ξ ν, hξν]
  ring

private lemma norm_sub_inner_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x ξ : E} (hξ : ‖ξ‖ = 1) :
    ‖x - ⟪x, ξ⟫_ℝ • ξ‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, ξ⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ, real_inner_comm ξ x]
  ring

end Auxiliary

/-! ### Section 2: Schur's Bow Lemma -/

section SchurBow

private lemma inner_deriv_eq_zero_of_norm_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L t : ℝ} {T : ℝ → E} {v : E}
    (ht : t ∈ Set.Ioo 0 L)
    (hT_unit : ∀ s ∈ Set.Icc 0 L, ‖T s‖ = 1)
    (hT_deriv : HasDerivAt T v t) :
    ⟪T t, v⟫_ℝ = 0 := by
  have hsq_eq : (fun s ↦ ⟪T s, T s⟫_ℝ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [real_inner_self_eq_norm_sq, hT_unit s (Set.Ioo_subset_Icc_self hs), one_pow]
  have hd0 : HasDerivAt (fun s ↦ ⟪T s, T s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hsq_eq
  have hd1 := hT_deriv.inner ℝ hT_deriv
  have heq := hd1.unique hd0
  have hcomm : ⟪v, T t⟫_ℝ = ⟪T t, v⟫_ℝ := real_inner_comm (T t) v
  linarith

private lemma abs_inner_le_norm_mul_sqrt_one_sub_inner_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) :
    |⟪w, v⟫_ℝ| ≤ ‖w‖ * √(1 - ⟪u, v⟫_ℝ ^ 2) := by
  set z : E := v - ⟪u, v⟫_ℝ • u
  have hinner_eq : ⟪w, v⟫_ℝ = ⟪w, z⟫_ℝ := by
    simp only [z, inner_sub_right, real_inner_smul_right]
    rw [real_inner_comm u w, huw, mul_zero, sub_zero]
  have hz_sq : ‖z‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
    ring
  have hz_norm : ‖z‖ = √(1 - ⟪u, v⟫_ℝ ^ 2) := by
    rw [← hz_sq, Real.sqrt_sq (norm_nonneg z)]
  rw [hinner_eq, ← hz_norm]
  exact abs_real_inner_le_norm w z

private lemma arccos_inner_le_abs_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {T T' : ℝ → E} {θ κ : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    (hT_cont : ContinuousOn T (Set.Icc 0 L))
    (hT_unit : ∀ t ∈ Set.Icc 0 L, ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 L \ S, HasDerivAt T (T' t) t)
    (hθ_cont : ContinuousOn θ (Set.Icc 0 L))
    (hθ_deriv : ∀ t ∈ Set.Icc 0 L \ S, HasDerivAt θ (κ t) t)
    (hκ_le : ∀ t ∈ Set.Icc 0 L \ S, ‖T' t‖ ≤ κ t)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ Set.Icc 0 L) (hs : s ∈ Set.Icc 0 L) :
    Real.arccos ⟪T s, T s₀⟫_ℝ ≤ |θ s - θ s₀| := by
  have hε_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Real.arccos ((1 - ε) * ⟪T s, T s₀⟫_ℝ) ≤ Real.arccos (1 - ε) + |θ s - θ s₀| := by
    classical
    intro ε hε
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
    have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε.1
    let g : ℝ → ℝ := fun t ↦ Real.arccos ((1 - ε) * ⟪T t, T s₀⟫_ℝ)
    have hg_cont : ContinuousOn g (Set.Icc 0 L) :=
      Real.continuous_arccos.comp_continuousOn
        (continuousOn_const.mul (hT_cont.inner continuousOn_const))
    have hg_deriv : ∀ t ∈ Set.Ioo 0 L \ S,
        ∃ g', HasDerivAt g g' t ∧ |g'| ≤ κ t := by
      intro t ht
      have ht_Icc : t ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self ht.1
      have ht_diff : t ∈ Set.Icc 0 L \ S := ⟨ht_Icc, ht.2⟩
      have hTd := hT_deriv t ht_diff
      have hinner_d : HasDerivAt (fun u ↦ (1 - ε) * ⟪T u, T s₀⟫_ℝ)
          ((1 - ε) * ⟪T' t, T s₀⟫_ℝ) t := by
        have hd := (hTd.inner ℝ (hasDerivAt_const t (T s₀))).const_mul (1 - ε)
        simpa only [inner_zero_right, zero_add] using hd
      have hmem : |(1 - ε) * ⟪T t, T s₀⟫_ℝ| ≤ 1 - ε := by
        rw [abs_mul, abs_of_pos h1ε_pos]
        have hcs : |⟪T t, T s₀⟫_ℝ| ≤ 1 := by
          have h := abs_real_inner_le_norm (T t) (T s₀)
          rwa [hT_unit t ht_Icc, hT_unit s₀ hs₀, mul_one] at h
        nlinarith
      have hne1 : (1 - ε) * ⟪T t, T s₀⟫_ℝ ≠ 1 := by
        intro h
        rw [h, abs_one] at hmem
        linarith
      have hne_neg1 : (1 - ε) * ⟪T t, T s₀⟫_ℝ ≠ -1 := by
        intro h
        have := abs_le.mp hmem
        linarith
      refine ⟨-(1 / √(1 - ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2)) *
          ((1 - ε) * ⟪T' t, T s₀⟫_ℝ), ?_, ?_⟩
      · exact show HasDerivAt (Real.arccos ∘ fun u ↦ (1 - ε) * ⟪T u, T s₀⟫_ℝ) _ t from
          (Real.hasDerivAt_arccos hne_neg1 hne1).comp t hinner_d
      · have horth : ⟪T t, T' t⟫_ℝ = 0 :=
          inner_deriv_eq_zero_of_norm_eq_one ht.1 hT_unit hTd
        have hcs := abs_inner_le_norm_mul_sqrt_one_sub_inner_sq
          (hT_unit t ht_Icc) (hT_unit s₀ hs₀) horth
        have hden_pos : 0 < √(1 - ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2) := by
          rw [Real.sqrt_pos]
          have hsq : ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2 ≤ (1 - ε) ^ 2 := by
            rw [sq_le_sq, abs_of_pos h1ε_pos]
            exact hmem
          nlinarith
        have hnum_le : (1 - ε) * √(1 - ⟪T t, T s₀⟫_ℝ ^ 2) ≤
            √(1 - ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2) := by
          calc (1 - ε) * √(1 - ⟪T t, T s₀⟫_ℝ ^ 2)
              = √((1 - ε) ^ 2) * √(1 - ⟪T t, T s₀⟫_ℝ ^ 2) := by
                rw [Real.sqrt_sq h1ε_pos.le]
            _ = √((1 - ε) ^ 2 * (1 - ⟪T t, T s₀⟫_ℝ ^ 2)) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
            _ ≤ √(1 - ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2) := by
                apply Real.sqrt_le_sqrt
                nlinarith [sq_nonneg ⟪T t, T s₀⟫_ℝ]
        rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hden_pos, one_div,
          abs_mul, abs_of_pos h1ε_pos, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hden_pos]
        calc (1 - ε) * |⟪T' t, T s₀⟫_ℝ|
            ≤ (1 - ε) * (‖T' t‖ * √(1 - ⟪T t, T s₀⟫_ℝ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs h1ε_pos.le
          _ = ‖T' t‖ * ((1 - ε) * √(1 - ⟪T t, T s₀⟫_ℝ ^ 2)) := by ring
          _ ≤ ‖T' t‖ * √(1 - ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hnum_le (norm_nonneg _)
          _ ≤ κ t * √(1 - ((1 - ε) * ⟪T t, T s₀⟫_ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (hκ_le t ht_diff) hden_pos.le
    have hg_s0 : g s₀ = Real.arccos (1 - ε) := by
      simp only [g, real_inner_self_eq_norm_sq, hT_unit s₀ hs₀, one_pow, mul_one]
    rcases le_total s₀ s with hle | hle
    · have hsub := image_sub_le_mul_sub_of_hasDerivAt_off_finite
        (f := fun t ↦ g t - θ t)
        (f' := fun t ↦ if ht : t ∈ Set.Ioo 0 L \ S then
          (Classical.choose (hg_deriv t ht)) - κ t else 0)
        (C := 0) hS hle
        ((hg_cont.sub hθ_cont).mono (Set.Icc_subset_Icc hs₀.1 hs.2))
        (fun t ht ↦ by
          have ht0 : t ∈ Set.Ioo 0 L \ S :=
            ⟨⟨hs₀.1.trans_lt ht.1.1, ht.1.2.trans_le hs.2⟩, ht.2⟩
          simp only [ht0, ↓reduceDIte]
          exact (Classical.choose_spec (hg_deriv t ht0)).1.sub
            (hθ_deriv t ⟨Set.Ioo_subset_Icc_self ht0.1, ht.2⟩))
        (fun t ht ↦ by
          have ht0 : t ∈ Set.Ioo 0 L \ S :=
            ⟨⟨hs₀.1.trans_lt ht.1.1, ht.1.2.trans_le hs.2⟩, ht.2⟩
          simp only [ht0, ↓reduceDIte]
          have habs := (Classical.choose_spec (hg_deriv t ht0)).2
          linarith [le_abs_self (Classical.choose (hg_deriv t ht0))])
      have habs_le : θ s - θ s₀ ≤ |θ s - θ s₀| := le_abs_self _
      linarith [hg_s0]
    · have hsub := image_sub_le_mul_sub_of_hasDerivAt_off_finite
        (f := fun t ↦ -(g t + θ t))
        (f' := fun t ↦ if ht : t ∈ Set.Ioo 0 L \ S then
          -((Classical.choose (hg_deriv t ht)) + κ t) else 0)
        (C := 0) hS hle
        ((hg_cont.add hθ_cont).mono (Set.Icc_subset_Icc hs.1 hs₀.2)).neg
        (fun t ht ↦ by
          have ht0 : t ∈ Set.Ioo 0 L \ S :=
            ⟨⟨hs.1.trans_lt ht.1.1, ht.1.2.trans_le hs₀.2⟩, ht.2⟩
          simp only [ht0, ↓reduceDIte]
          exact ((Classical.choose_spec (hg_deriv t ht0)).1.add
            (hθ_deriv t ⟨Set.Ioo_subset_Icc_self ht0.1, ht.2⟩)).neg)
        (fun t ht ↦ by
          have ht0 : t ∈ Set.Ioo 0 L \ S :=
            ⟨⟨hs.1.trans_lt ht.1.1, ht.1.2.trans_le hs₀.2⟩, ht.2⟩
          simp only [ht0, ↓reduceDIte]
          have habs := (Classical.choose_spec (hg_deriv t ht0)).2
          linarith [neg_le_abs (Classical.choose (hg_deriv t ht0))])
      have habs_le : θ s₀ - θ s ≤ |θ s - θ s₀| := by
        rw [← neg_sub]
        exact neg_le_abs _
      linarith [hg_s0]
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ Real.arccos ((1 - ε) * ⟪T s, T s₀⟫_ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.arccos ⟪T s, T s₀⟫_ℝ)) := by
    refine (Real.continuous_arccos.continuousAt.tendsto).comp ?_
    have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) * ⟪T s, T s₀⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0) * ⟪T s, T s₀⟫_ℝ)) :=
      ((tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds).mul_const _
    simpa only [sub_zero, one_mul] using h1
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ Real.arccos (1 - ε) + |θ s - θ s₀|)
      (𝓝[>] (0 : ℝ)) (𝓝 |θ s - θ s₀|) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.arccos (1 - ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.arccos 1)) := by
      refine Real.continuous_arccos.continuousAt.tendsto.comp ?_
      have hsub : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 0)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      simpa only [sub_zero] using hsub
    rw [Real.arccos_one] at h1
    simpa only [zero_add] using h1.add tendsto_const_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.arccos ((1 - ε) * ⟪T s, T s₀⟫_ℝ) ≤ Real.arccos (1 - ε) + |θ s - θ s₀| := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact hε_bound ε hε
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

/-- **Schur's bow lemma** (chord-length comparison theorem): if `γ : ℝ → E` is a `C¹` unit-speed
curve on `[0, L]` in a real inner product space whose velocity `T` is differentiable outside a
finite set `S` with curvature bound `‖T' t‖ ≤ κ t` and `0 ≤ κ t`, and `γ₂` is a planar comparison
curve with velocity `(cos (θ t), sin (θ t))`, `θ' = κ` outside `S`, and total turning
`θ L - θ 0 ≤ π`, then `‖γ₂ L - γ₂ 0‖ ≤ ‖γ L - γ 0‖`. -/
theorem schur_bow_lemma
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 ≤ L)
    {γ T T' : ℝ → E} {γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {θ κ : ℝ → ℝ}
    {S : Set ℝ} (hS : S.Finite)
    (hγ : ∀ t ∈ Set.Icc 0 L, HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 L))
    (hT_unit : ∀ t ∈ Set.Icc 0 L, ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 L \ S, HasDerivAt T (T' t) t)
    (hγ₂ : ∀ t ∈ Set.Icc 0 L, HasDerivAt γ₂ (!₂[Real.cos (θ t), Real.sin (θ t)]) t)
    (hθ_cont : ContinuousOn θ (Set.Icc 0 L))
    (hθ_deriv : ∀ t ∈ Set.Icc 0 L \ S, HasDerivAt θ (κ t) t)
    (hκ_nonneg : ∀ t ∈ Set.Icc 0 L \ S, 0 ≤ κ t)
    (hκ_le : ∀ t ∈ Set.Icc 0 L \ S, ‖T' t‖ ≤ κ t)
    (hθ_le : θ L - θ 0 ≤ Real.pi) :
    ‖γ₂ L - γ₂ 0‖ ≤ ‖γ L - γ 0‖ := by
  set v : EuclideanSpace ℝ (Fin 2) := γ₂ L - γ₂ 0
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact norm_nonneg _
  have hR_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set T₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[Real.cos (θ t), Real.sin (θ t)]
  have hT₂_cont : ContinuousOn T₂ (Set.Icc 0 L) :=
    continuousOn_vec2 (Real.continuous_cos.comp_continuousOn hθ_cont)
      (Real.continuous_sin.comp_continuousOn hθ_cont)
  have hθ_mono : MonotoneOn θ (Set.Icc 0 L) :=
    monotoneOn_of_hasDerivAt_nonneg_off_finite hS hθ_cont hθ_deriv hκ_nonneg
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  have hL_mem : L ∈ Set.Icc 0 L := ⟨hL, le_rfl⟩
  have hθ_0L : θ 0 ≤ θ L := hθ_mono h0_mem hL_mem hL
  set m : ℝ := (θ 0 + θ L) / 2 with hm_def
  set h : ℝ := (θ L - θ 0) / 2 with hh_def
  have hh_nonneg : 0 ≤ h := by linarith [hh_def]
  have hh_le : h ≤ Real.pi / 2 := by linarith [hh_def]
  set u₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos m, Real.sin m]
  set v₀ : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin m, Real.cos m]
  set A : ℝ := ⟪v, u₀⟫_ℝ
  set B : ℝ := ⟪v, v₀⟫_ℝ
  have hAB_sq : A ^ 2 + B ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec2_eq]
    have hA : A = v 0 * Real.cos m + v 1 * Real.sin m := inner_with_vec2 v _ _
    have hB : B = v 0 * (-Real.sin m) + v 1 * Real.cos m := inner_with_vec2 v _ _
    rw [hA, hB]
    have hsc := Real.sin_sq_add_cos_sq m
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hA_nonneg : 0 ≤ A := by
    rw [show A = ∫ t in (0 : ℝ)..L, ⟪T₂ t, u₀⟫_ℝ from
      (integral_inner_eq_sub hL hγ₂ hT₂_cont u₀).symm]
    refine intervalIntegral.integral_nonneg hL fun t ht ↦ ?_
    have ht_lo : θ 0 ≤ θ t := hθ_mono h0_mem ht ht.1
    have ht_hi : θ t ≤ θ L := hθ_mono ht hL_mem ht.2
    have hinner : ⟪T₂ t, u₀⟫_ℝ = Real.cos (θ t - m) := by
      rw [inner_vec2, Real.cos_sub]
    rw [hinner]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm_def, hh_def], by linarith [hm_def, hh_def]⟩
  have hcone_minus : 0 ≤ A * Real.sin h - B * Real.cos h := by
    set w₁ : EuclideanSpace ℝ (Fin 2) := Real.sin h • u₀ - Real.cos h • v₀
    have hw₁ : A * Real.sin h - B * Real.cos h = ⟪v, w₁⟫_ℝ := by
      simp only [w₁, inner_sub_right, real_inner_smul_right, A, B]
      ring
    rw [hw₁, ← integral_inner_eq_sub hL hγ₂ hT₂_cont w₁]
    refine intervalIntegral.integral_nonneg hL fun t ht ↦ ?_
    have ht_lo : θ 0 ≤ θ t := hθ_mono h0_mem ht ht.1
    have ht_hi : θ t ≤ θ L := hθ_mono ht hL_mem ht.2
    have hinner : ⟪T₂ t, w₁⟫_ℝ = Real.sin (h - (θ t - m)) := by
      simp only [w₁, inner_sub_right, real_inner_smul_right]
      rw [inner_vec2, inner_vec2, Real.sin_sub, Real.cos_sub, Real.sin_sub]
      ring
    rw [hinner]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hm_def, hh_def]) (by linarith [hm_def, hh_def])
  have hcone_plus : 0 ≤ A * Real.sin h + B * Real.cos h := by
    set w₂ : EuclideanSpace ℝ (Fin 2) := Real.sin h • u₀ + Real.cos h • v₀
    have hw₂ : A * Real.sin h + B * Real.cos h = ⟪v, w₂⟫_ℝ := by
      simp only [w₂, inner_add_right, real_inner_smul_right, A, B]
      ring
    rw [hw₂, ← integral_inner_eq_sub hL hγ₂ hT₂_cont w₂]
    refine intervalIntegral.integral_nonneg hL fun t ht ↦ ?_
    have ht_lo : θ 0 ≤ θ t := hθ_mono h0_mem ht ht.1
    have ht_hi : θ t ≤ θ L := hθ_mono ht hL_mem ht.2
    have hinner : ⟪T₂ t, w₂⟫_ℝ = Real.sin (h + (θ t - m)) := by
      simp only [w₂, inner_add_right, real_inner_smul_right]
      rw [inner_vec2, inner_vec2, Real.sin_add, Real.cos_sub, Real.sin_sub]
      ring
    rw [hinner]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hm_def, hh_def]) (by linarith [hm_def, hh_def])
  set δ : ℝ := Real.arcsin (B / ‖v‖)
  have hB_div_le : |B / ‖v‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_le_one hR_pos]
    have hsq : B ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg A]
    exact abs_le_of_sq_le_sq hsq hR_pos.le
  have hsin_δ : Real.sin δ = B / ‖v‖ :=
    Real.sin_arcsin (abs_le.mp hB_div_le).1 (abs_le.mp hB_div_le).2
  have hcos_δ : Real.cos δ = A / ‖v‖ := by
    rw [Real.cos_arcsin]
    have hsq : 1 - (B / ‖v‖) ^ 2 = (A / ‖v‖) ^ 2 := by
      field_simp [hR_pos.ne']
      linarith
    rw [hsq, Real.sqrt_sq (div_nonneg hA_nonneg hR_pos.le)]
  have hδ_le_h : δ ≤ h := by
    by_contra hlt
    push Not at hlt
    have hsin_nonneg : 0 ≤ Real.sin (h - δ) := by
      rw [Real.sin_sub, hcos_δ, hsin_δ]
      have heq : Real.sin h * (A / ‖v‖) - Real.cos h * (B / ‖v‖) =
          (A * Real.sin h - B * Real.cos h) / ‖v‖ := by ring
      rw [heq]
      exact div_nonneg hcone_minus hR_pos.le
    have hδ_le_pi2 : δ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin_pos : 0 < Real.sin (δ - h) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hneg : Real.sin (h - δ) = -Real.sin (δ - h) := by
      rw [← Real.sin_neg, neg_sub]
    linarith
  have hneg_h_le_δ : -h ≤ δ := by
    by_contra hlt
    push Not at hlt
    have hsin_nonneg : 0 ≤ Real.sin (h + δ) := by
      rw [Real.sin_add, hcos_δ, hsin_δ]
      have heq : Real.sin h * (A / ‖v‖) + Real.cos h * (B / ‖v‖) =
          (A * Real.sin h + B * Real.cos h) / ‖v‖ := by ring
      rw [heq]
      exact div_nonneg hcone_plus hR_pos.le
    have hδ_ge_neg_pi2 : -(Real.pi / 2) ≤ δ := Real.neg_pi_div_two_le_arcsin _
    have hsin_pos : 0 < Real.sin (-(h + δ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at hsin_pos
    linarith
  have hmd_mem : m + δ ∈ Set.Icc (θ 0) (θ L) :=
    ⟨by linarith [hm_def, hh_def], by linarith [hm_def, hh_def]⟩
  obtain ⟨s₀, hs₀, hθ_s₀⟩ := intermediate_value_Icc hL hθ_cont hmd_mem
  have hv_inner : ⟪v, T₂ s₀⟫_ℝ = ‖v‖ := by
    have hT₂_s₀ : T₂ s₀ = Real.cos δ • u₀ + Real.sin δ • v₀ := by
      ext i
      fin_cases i
      · change Real.cos (θ s₀) = Real.cos δ * Real.cos m + Real.sin δ * (-Real.sin m)
        rw [hθ_s₀, Real.cos_add]
        ring
      · change Real.sin (θ s₀) = Real.cos δ * Real.sin m + Real.sin δ * Real.cos m
        rw [hθ_s₀, Real.sin_add]
        ring
    rw [hT₂_s₀, inner_add_right, real_inner_smul_right, real_inner_smul_right, hcos_δ, hsin_δ]
    field_simp [hR_pos.ne']
    linarith [hAB_sq]
  have hint_mono :
      ∫ t in (0 : ℝ)..L, ⟪T₂ t, T₂ s₀⟫_ℝ ≤ ∫ t in (0 : ℝ)..L, ⟪T t, T s₀⟫_ℝ := by
    refine intervalIntegral.integral_mono_on hL
      ((hT₂_cont.inner continuousOn_const).intervalIntegrable_of_Icc hL)
      ((hT_cont.inner continuousOn_const).intervalIntegrable_of_Icc hL)
      fun t ht ↦ ?_
    have hinner_T₂ : ⟪T₂ t, T₂ s₀⟫_ℝ = Real.cos |θ t - θ s₀| := by
      rw [Real.cos_abs, Real.cos_sub, inner_vec2]
    have habs_le : |θ t - θ s₀| ≤ Real.pi := by
      have ht_lo : θ 0 ≤ θ t := hθ_mono h0_mem ht ht.1
      have ht_hi : θ t ≤ θ L := hθ_mono ht hL_mem ht.2
      have hs0_lo : θ 0 ≤ θ s₀ := hθ_mono h0_mem hs₀ hs₀.1
      have hs0_hi : θ s₀ ≤ θ L := hθ_mono hs₀ hL_mem hs₀.2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have harccos_le : Real.arccos ⟪T t, T s₀⟫_ℝ ≤ |θ t - θ s₀| :=
      arccos_inner_le_abs_sub hS hT_cont hT_unit hT_deriv hθ_cont hθ_deriv hκ_le hs₀ ht
    have hcs : |⟪T t, T s₀⟫_ℝ| ≤ 1 := by
      have h := abs_real_inner_le_norm (T t) (T s₀)
      rwa [hT_unit t ht, hT_unit s₀ hs₀, mul_one] at h
    rw [hinner_T₂]
    calc Real.cos |θ t - θ s₀|
        ≤ Real.cos (Real.arccos ⟪T t, T s₀⟫_ℝ) :=
          Real.antitoneOn_cos ⟨Real.arccos_nonneg _, harccos_le.trans habs_le⟩
            ⟨abs_nonneg _, habs_le⟩ harccos_le
      _ = ⟪T t, T s₀⟫_ℝ := Real.cos_arccos (abs_le.mp hcs).1 (abs_le.mp hcs).2
  calc ‖γ₂ L - γ₂ 0‖
      = ⟪v, T₂ s₀⟫_ℝ := hv_inner.symm
    _ = ∫ t in (0 : ℝ)..L, ⟪T₂ t, T₂ s₀⟫_ℝ :=
        (integral_inner_eq_sub hL hγ₂ hT₂_cont (T₂ s₀)).symm
    _ ≤ ∫ t in (0 : ℝ)..L, ⟪T t, T s₀⟫_ℝ := hint_mono
    _ = ⟪γ L - γ 0, T s₀⟫_ℝ := integral_inner_eq_sub hL hγ hT_cont (T s₀)
    _ ≤ ‖γ L - γ 0‖ * ‖T s₀‖ := real_inner_le_norm _ _
    _ = ‖γ L - γ 0‖ := by rw [hT_unit s₀ hs₀, mul_one]

end SchurBow

/-! ### Section 3: Circle-Concatenation Exit Bounds -/

section CircleConcatenation

private lemma hasDerivAt_circle_arc {x₀ y₀ R κ a u : ℝ} (hRκ : R * κ = 1) :
    HasDerivAt
      (fun t : ℝ ↦ (!₂[x₀ + R * Real.sin (κ * (t - a)),
        y₀ + R * (1 - Real.cos (κ * (t - a)))] : EuclideanSpace ℝ (Fin 2)))
      !₂[Real.cos (κ * (u - a)), Real.sin (κ * (u - a))] u := by
  have harg : HasDerivAt (fun t : ℝ ↦ κ * (t - a)) κ u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).sub_const a).const_mul κ
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (κ * (t - a)))
      (Real.cos (κ * (u - a)) * κ) u :=
    harg.sin
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (κ * (t - a)))
      (-Real.sin (κ * (u - a)) * κ) u :=
    harg.cos
  have hx_d : HasDerivAt (fun t : ℝ ↦ x₀ + R * Real.sin (κ * (t - a)))
      (Real.cos (κ * (u - a))) u := by
    have h := (hsin.const_mul R).const_add x₀
    have heq : R * (Real.cos (κ * (u - a)) * κ) = Real.cos (κ * (u - a)) := by
      calc R * (Real.cos (κ * (u - a)) * κ) = R * κ * Real.cos (κ * (u - a)) := by ring
        _ = Real.cos (κ * (u - a)) := by rw [hRκ, one_mul]
    rwa [heq] at h
  have hy_d : HasDerivAt (fun t : ℝ ↦ y₀ + R * (1 - Real.cos (κ * (t - a))))
      (Real.sin (κ * (u - a))) u := by
    have h := ((hcos.const_sub 1).const_mul R).const_add y₀
    have heq : R * -(-Real.sin (κ * (u - a)) * κ) = Real.sin (κ * (u - a)) := by
      calc R * -(-Real.sin (κ * (u - a)) * κ) = R * κ * Real.sin (κ * (u - a)) := by ring
        _ = Real.sin (κ * (u - a)) := by rw [hRκ, one_mul]
    rwa [heq] at h
  exact hasDerivAt_vec2 hx_d hy_d

private lemma arc_angle_bounds {a b R x c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hc : 0 < c)
    (hab_sq : a ^ 2 + b ^ 2 = x ^ 2) (hc_sq : c ^ 2 = a ^ 2 + (R - b) ^ 2)
    (hgt_R : 2 * R * b < a ^ 2 + b ^ 2) :
    let β := Real.arcsin (a / x)
    let α₀ := Real.arccos ((b - R) / c)
    0 < β ∧ β < Real.pi / 2 ∧ Real.sin β = a / x ∧ Real.cos β = b / x ∧
    0 < α₀ ∧ α₀ < Real.pi ∧ Real.cos α₀ = (b - R) / c ∧ Real.sin α₀ = a / c ∧
    α₀ < 2 * β := by
  intro β α₀
  have ha_div_pos : 0 < a / x := div_pos ha hx
  have ha_div_lt : a / x < 1 := by
    rw [div_lt_one hx]
    have hsq : a ^ 2 < x ^ 2 := by nlinarith [sq_pos_of_pos hb]
    exact lt_of_pow_lt_pow_left₀ 2 hx.le hsq
  have hsin_β : Real.sin β = a / x := Real.sin_arcsin (by linarith) ha_div_lt.le
  have hcos_β : Real.cos β = b / x := by
    rw [Real.cos_arcsin]
    have hsq : 1 - (a / x) ^ 2 = (b / x) ^ 2 := by
      field_simp [hx.ne']
      linarith [hab_sq]
    rw [hsq, Real.sqrt_sq (div_nonneg hb.le hx.le)]
  have hβ_lt : β < Real.pi / 2 := by
    refine lt_of_le_of_ne (Real.arcsin_le_pi_div_two _) fun h ↦ ?_
    have : Real.sin β = 1 := by rw [h, Real.sin_pi_div_two]
    linarith [hsin_β, ha_div_lt]
  have hβ_pos : 0 < β := by
    by_contra hle
    push Not at hle
    have hge : -(Real.pi / 2) ≤ β := Real.neg_pi_div_two_le_arcsin _
    have hsin_nonneg : 0 ≤ Real.sin (-β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at hsin_nonneg
    linarith [hsin_β, ha_div_pos]
  have hα_arg_abs : |(b - R) / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    have hsq : (b - R) ^ 2 < c ^ 2 := by nlinarith [hc_sq, sq_pos_of_pos ha]
    exact abs_lt_of_sq_lt_sq hsq hc.le
  have hcos_α₀ : Real.cos α₀ = (b - R) / c :=
    Real.cos_arccos (abs_lt.mp hα_arg_abs).1.le (abs_lt.mp hα_arg_abs).2.le
  have hsin_α₀ : Real.sin α₀ = a / c := by
    rw [Real.sin_arccos]
    have hsq : 1 - ((b - R) / c) ^ 2 = (a / c) ^ 2 := by
      field_simp [hc.ne']
      linarith [hc_sq]
    rw [hsq, Real.sqrt_sq (div_nonneg ha.le hc.le)]
  have hα₀_pos : 0 < α₀ := by
    refine lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 ↦ ?_
    have : Real.cos α₀ = 1 := by rw [← h0, Real.cos_zero]
    linarith [hcos_α₀, (abs_lt.mp hα_arg_abs).2]
  have hα₀_lt_pi : α₀ < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi _) fun hpi ↦ ?_
    have : Real.cos α₀ = -1 := by rw [hpi, Real.cos_pi]
    linarith [hcos_α₀, (abs_lt.mp hα_arg_abs).1]
  have hα₀_lt_2β : α₀ < 2 * β := by
    have hsin_pos : 0 < Real.sin (2 * β - α₀) := by
      rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, hsin_β, hcos_β, hcos_α₀, hsin_α₀]
      have heq : 2 * (a / x) * (b / x) * ((b - R) / c) -
          (2 * (b / x) ^ 2 - 1) * (a / c) =
          a * (a ^ 2 + b ^ 2 - 2 * R * b) / (x ^ 2 * c) := by
        field_simp [hx.ne', hc.ne']
        rw [← hab_sq]
        ring
      rw [heq]
      exact div_pos (mul_pos ha (by linarith [hgt_R])) (mul_pos (sq_pos_of_pos hx) hc)
    by_contra hle
    push Not at hle
    have hsin_nonneg : 0 ≤ Real.sin (α₀ - 2 * β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hneg : Real.sin (2 * β - α₀) = -Real.sin (α₀ - 2 * β) := by
      rw [← Real.sin_neg, neg_sub]
    linarith
  exact ⟨hβ_pos, hβ_lt, hsin_β, hcos_β, hα₀_pos, hα₀_lt_pi, hcos_α₀, hsin_α₀, hα₀_lt_2β⟩

private lemma exists_norm_gt_subcase_b_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / κ)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T' t‖ ≤ κ)
    {a : ℝ} (ha : 0 < a) (hx_eq : γ 0 = a • T 0) :
    ∃ t₀ ∈ Set.Icc 0 (Real.pi / κ), 2 / κ < ‖γ t₀‖ := by
  set ξ : E := T 0
  set R : ℝ := 1 / κ with hR_def
  have hR_pos : 0 < R := one_div_pos.mpr hκ
  have hRκ : R * κ = 1 := one_div_mul_cancel hκ.ne'
  set c : EuclideanSpace ℝ (Fin 2) := !₂[a, R]
  have hc_sq : ‖c‖ ^ 2 = a ^ 2 + R ^ 2 := norm_sq_vec2 a R
  have hc_gt_R : R < ‖c‖ := by
    have hsq : R ^ 2 < ‖c‖ ^ 2 := by nlinarith [sq_pos_of_pos ha]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg c) hsq
  have hc_pos : 0 < ‖c‖ := hR_pos.trans hc_gt_R
  set α₀ : ℝ := Real.arccos (-R / ‖c‖)
  have hα_arg_lo : -1 < -R / ‖c‖ := by rw [lt_div_iff₀ hc_pos]; linarith
  have hα_arg_hi : -R / ‖c‖ < 1 := by rw [div_lt_iff₀ hc_pos]; linarith
  have hα₀_nonneg : 0 ≤ α₀ := Real.arccos_nonneg _
  have hα₀_le_pi : α₀ ≤ Real.pi := Real.arccos_le_pi _
  have hcos_α₀ : Real.cos α₀ = -R / ‖c‖ := Real.cos_arccos hα_arg_lo.le hα_arg_hi.le
  have hsin_α₀ : Real.sin α₀ = a / ‖c‖ := by
    rw [Real.sin_arccos]
    have hsq : 1 - (-R / ‖c‖) ^ 2 = (a / ‖c‖) ^ 2 := by
      field_simp [hc_pos.ne']
      linarith [hc_sq]
    rw [hsq, Real.sqrt_sq (div_nonneg ha.le hc_pos.le)]
  have hα₀_pos : 0 < α₀ := by
    refine lt_of_le_of_ne hα₀_nonneg fun h0 ↦ ?_
    have : Real.cos α₀ = 1 := by rw [← h0, Real.cos_zero]
    linarith [hcos_α₀, hα_arg_hi]
  set t₀ : ℝ := α₀ / κ with ht₀_def
  have ht₀_pos : 0 < t₀ := div_pos hα₀_pos hκ
  have ht₀_mem : t₀ ∈ Set.Icc 0 (Real.pi / κ) :=
    ⟨ht₀_pos.le, div_le_div_of_nonneg_right hα₀_le_pi hκ.le⟩
  have hκt₀ : κ * t₀ = α₀ := mul_div_cancel₀ α₀ hκ.ne'
  set L : ℝ := a + t₀ with hL_def
  have hL_nonneg : 0 ≤ L := by linarith [hL_def]
  let Γ : ℝ → E := fun s ↦ if s ≤ a then s • ξ else γ (s - a)
  let T_Γ : ℝ → E := fun s ↦ if s ≤ a then ξ else T (s - a)
  let T_Γ' : ℝ → E := fun s ↦ if s ≤ a then 0 else T' (s - a)
  let θ : ℝ → ℝ := fun s ↦ if s ≤ a then 0 else κ * (s - a)
  let κ_fn : ℝ → ℝ := fun s ↦ if s ≤ a then 0 else κ
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    if s ≤ a then !₂[s, 0]
    else !₂[a + R * Real.sin (κ * (s - a)), 0 + R * (1 - Real.cos (κ * (s - a)))]
  have hΓ_deriv : ∀ s ∈ Set.Icc 0 L, HasDerivAt Γ (T_Γ s) s := by
    intro s hs
    have hleft_d : ∀ u, HasDerivAt (fun t : ℝ ↦ t • ξ) ξ u := fun u ↦ by
      simpa only [one_smul] using (hasDerivAt_id' u).smul_const ξ
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · simp only [T_Γ, hlt.le, ↓reduceIte]
      exact hasDerivAt_piecewise_of_lt hlt (hleft_d s)
    · simp only [T_Γ, le_refl, ↓reduceIte]
      refine hasDerivAt_piecewise (by simp only [sub_self, hx_eq]) (hleft_d s) ?_
      exact hasDerivAt_comp_sub_const (by
        simpa only [sub_self] using hγ 0 ⟨le_rfl, div_nonneg Real.pi_pos.le hκ.le⟩)
    · simp only [T_Γ, hgt.not_ge, ↓reduceIte]
      have hmem : s - a ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.2, hL_def] : s - a ≤ t₀).trans ht₀_mem.2⟩
      exact hasDerivAt_piecewise_of_gt hgt (hasDerivAt_comp_sub_const (hγ (s - a) hmem))
  have hT_Γ_cont : ContinuousOn T_Γ (Set.Icc 0 L) := by
    refine continuousOn_piecewise ha.le (by linarith [hL_def]) (by simp only [sub_self]; rfl)
      continuousOn_const ?_
    refine hT_cont.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦ ?_
    exact ⟨by linarith [hs.1], (by linarith [hs.2, hL_def] : s - a ≤ t₀).trans ht₀_mem.2⟩
  have hT_Γ_unit : ∀ s ∈ Set.Icc 0 L, ‖T_Γ s‖ = 1 := by
    intro s hs
    by_cases hsa : s ≤ a
    · simp only [T_Γ, hsa, ↓reduceIte]
      exact hT_unit 0 ⟨le_rfl, div_nonneg Real.pi_pos.le hκ.le⟩
    · simp only [T_Γ, hsa, ↓reduceIte]
      have hmem : s - a ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.2, hL_def] : s - a ≤ t₀).trans ht₀_mem.2⟩
      exact hT_unit (s - a) hmem
  have hT_Γ_deriv : ∀ s ∈ Set.Icc 0 L \ ({a} : Set ℝ), HasDerivAt T_Γ (T_Γ' s) s := by
    intro s hs
    rcases lt_or_gt_of_ne hs.2 with hlt | hgt
    · simp only [T_Γ', hlt.le, ↓reduceIte]
      exact hasDerivAt_piecewise_of_lt hlt (hasDerivAt_const s ξ)
    · simp only [T_Γ', hgt.not_ge, ↓reduceIte]
      have hmem : s - a ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.1.2, hL_def] : s - a ≤ t₀).trans ht₀_mem.2⟩
      exact hasDerivAt_piecewise_of_gt hgt (hasDerivAt_comp_sub_const (hT_deriv (s - a) hmem))
  have hγ₂_deriv : ∀ s ∈ Set.Icc 0 L,
      HasDerivAt γ₂ (!₂[Real.cos (θ s), Real.sin (θ s)]) s := by
    intro s _
    have hleft_d : ∀ u, HasDerivAt (fun t : ℝ ↦ (!₂[t, 0] : EuclideanSpace ℝ (Fin 2)))
        !₂[1, 0] u := fun u ↦ hasDerivAt_vec2 (hasDerivAt_id' u) (hasDerivAt_const u 0)
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · simp only [θ, hlt.le, ↓reduceIte, Real.cos_zero, Real.sin_zero]
      exact hasDerivAt_piecewise_of_lt hlt (hleft_d s)
    · simp only [θ, le_refl, ↓reduceIte, Real.cos_zero, Real.sin_zero]
      refine hasDerivAt_piecewise ?_ (hleft_d s) ?_
      · simp only [sub_self, mul_zero, Real.sin_zero, add_zero, Real.cos_zero]
      · simpa only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero] using
          hasDerivAt_circle_arc (x₀ := s) (y₀ := 0) (a := s) (u := s) hRκ
    · simp only [θ, hgt.not_ge, ↓reduceIte]
      exact hasDerivAt_piecewise_of_gt hgt (hasDerivAt_circle_arc (x₀ := a) (y₀ := 0) (u := s) hRκ)
  have hθ_cont : ContinuousOn θ (Set.Icc 0 L) :=
    continuousOn_piecewise ha.le (by linarith [hL_def])
      (by simp only [sub_self, mul_zero])
      continuousOn_const
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hθ_deriv : ∀ s ∈ Set.Icc 0 L \ ({a} : Set ℝ), HasDerivAt θ (κ_fn s) s := by
    intro s hs
    rcases lt_or_gt_of_ne hs.2 with hlt | hgt
    · simp only [κ_fn, hlt.le, ↓reduceIte]
      exact hasDerivAt_piecewise_of_lt hlt (hasDerivAt_const s 0)
    · simp only [κ_fn, hgt.not_ge, ↓reduceIte]
      have harg : HasDerivAt (fun t : ℝ ↦ κ * (t - a)) κ s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const a).const_mul κ
      exact hasDerivAt_piecewise_of_gt hgt harg
  have hκ_nonneg : ∀ s ∈ Set.Icc 0 L \ ({a} : Set ℝ), 0 ≤ κ_fn s := by
    intro s _
    by_cases hsa : s ≤ a
    · simp only [κ_fn, hsa, ↓reduceIte, le_refl]
    · simp only [κ_fn, hsa, ↓reduceIte, hκ.le]
  have hκ_le : ∀ s ∈ Set.Icc 0 L \ ({a} : Set ℝ), ‖T_Γ' s‖ ≤ κ_fn s := by
    intro s hs
    by_cases hsa : s ≤ a
    · simp only [T_Γ', κ_fn, hsa, ↓reduceIte, norm_zero, le_refl]
    · simp only [T_Γ', κ_fn, hsa, ↓reduceIte]
      have hmem : s - a ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.1.2, hL_def] : s - a ≤ t₀).trans ht₀_mem.2⟩
      exact hcurv (s - a) hmem
  have hθ_le : θ L - θ 0 ≤ Real.pi := by
    have hθ0 : θ 0 = 0 := ite_eq_left_iff.mpr fun h ↦ absurd ha.le h
    have hθL : θ L = α₀ := by
      simp only [θ, hL_def, show ¬(a + t₀ ≤ a) by linarith, ↓reduceIte, add_sub_cancel_left, hκt₀]
    linarith
  have hbow := schur_bow_lemma hL_nonneg (Set.finite_singleton a)
    hΓ_deriv hT_Γ_cont hT_Γ_unit hT_Γ_deriv hγ₂_deriv hθ_cont hθ_deriv hκ_nonneg hκ_le hθ_le
  have hΓ_end : Γ L - Γ 0 = γ t₀ := by
    have h0 : Γ 0 = 0 := by simp only [Γ, ha.le, ↓reduceIte, zero_smul]
    have hL' : Γ L = γ t₀ := by
      simp only [Γ, hL_def, show ¬(a + t₀ ≤ a) by linarith, ↓reduceIte, add_sub_cancel_left]
    rw [hL', h0, sub_zero]
  have hγ₂_end : γ₂ L - γ₂ 0 = (1 + R / ‖c‖) • c := by
    have h0 : γ₂ 0 = 0 := by
      simp only [γ₂, ha.le, ↓reduceIte]
      ext i
      fin_cases i <;> rfl
    have hL' : γ₂ L = (1 + R / ‖c‖) • c := by
      simp only [γ₂, hL_def, show ¬(a + t₀ ≤ a) by linarith, ↓reduceIte, add_sub_cancel_left, hκt₀,
        hsin_α₀, hcos_α₀]
      ext i
      fin_cases i
      · change a + R * (a / ‖c‖) = (1 + R / ‖c‖) * a
        ring
      · change 0 + R * (1 - -R / ‖c‖) = (1 + R / ‖c‖) * R
        ring
    rw [hL', h0, sub_zero]
  have hnorm_γ₂ : ‖γ₂ L - γ₂ 0‖ = ‖c‖ + R := by
    rw [hγ₂_end, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [hc_pos.ne']
  refine ⟨t₀, ht₀_mem, ?_⟩
  rw [hΓ_end, hnorm_γ₂] at hbow
  have h2R : 2 / κ = 2 * R := by rw [hR_def]; ring
  linarith

private lemma exists_norm_gt_subcase_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / κ)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T' t‖ ≤ κ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha_def : a = ⟪γ 0, T 0⟫_ℝ) (hab_sq : a ^ 2 + b ^ 2 = ‖γ 0‖ ^ 2)
    (hgt : (2 / κ) * b < ‖γ 0‖ ^ 2) :
    ∃ t₀ ∈ Set.Icc 0 (Real.pi / κ), 2 / κ < ‖γ t₀‖ := by
  set x : E := γ 0
  set ξ : E := T 0
  have hξ_unit : ‖ξ‖ = 1 := hT_unit 0 ⟨le_rfl, div_nonneg Real.pi_pos.le hκ.le⟩
  have hx_pos : 0 < ‖x‖ := by
    have hsq : (0 : ℝ) ^ 2 < ‖x‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg x) hsq
  set R : ℝ := 1 / κ with hR_def
  have hR_pos : 0 < R := one_div_pos.mpr hκ
  have hRκ : R * κ = 1 := one_div_mul_cancel hκ.ne'
  have hgt_R : 2 * R * b < a ^ 2 + b ^ 2 := by
    have h2R : 2 / κ = 2 * R := by rw [hR_def]; ring
    rw [h2R] at hgt
    linarith [hgt, hab_sq]
  set ν : E := (1 / b) • (x - a • ξ)
  have hξν : ⟪ξ, ν⟫_ℝ = 0 := by
    simp only [ν, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hξ_unit,
      one_pow, mul_one, real_inner_comm x ξ, ← ha_def, sub_self, mul_zero]
  have hν_unit : ‖ν‖ = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hb), mul_pow]
      have hdiff : ‖x - a • ξ‖ ^ 2 = b ^ 2 := by
        rw [ha_def, norm_sub_inner_smul_sq hξ_unit, ← ha_def]
        linarith [hab_sq]
      rw [hdiff]
      field_simp [hb.ne']
    have h1 := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg ν), Real.sqrt_one] using h1
  have hx_decomp : a • ξ + b • ν = x := by
    simp only [ν, smul_smul, mul_one_div_cancel hb.ne', one_smul, add_sub_cancel]
  set r : ℝ := ‖x‖ ^ 2 / (2 * b) with hr_def
  set κ_σ : ℝ := 2 * b / ‖x‖ ^ 2 with hκσ_def
  have hr_pos : 0 < r := div_pos (sq_pos_of_pos hx_pos) (by linarith)
  have hκσ_pos : 0 < κ_σ := div_pos (by linarith) (sq_pos_of_pos hx_pos)
  have hrκσ : r * κ_σ = 1 := by
    rw [hr_def, hκσ_def]
    field_simp [hx_pos.ne', hb.ne']
  set c : EuclideanSpace ℝ (Fin 2) := !₂[a, R - b]
  have hc_sq : ‖c‖ ^ 2 = a ^ 2 + (R - b) ^ 2 := norm_sq_vec2 a (R - b)
  have hc_gt_R : R < ‖c‖ := by
    have hsq : R ^ 2 < ‖c‖ ^ 2 := by nlinarith [hc_sq, hgt_R]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg c) hsq
  have hc_pos : 0 < ‖c‖ := hR_pos.trans hc_gt_R
  set β : ℝ := Real.arcsin (a / ‖x‖)
  set α₀ : ℝ := Real.arccos ((b - R) / ‖c‖)
  obtain ⟨_, hβ_lt, hsin_β, hcos_β, hα₀_pos, hα₀_lt_pi, hcos_α₀, hsin_α₀, hα₀_lt_2β⟩ :=
    arc_angle_bounds ha hb hx_pos hc_pos hab_sq hc_sq hgt_R
  set φ : ℝ := Real.pi / 2 - β with hφ_def
  have hφ_pos : 0 < φ := by linarith [hφ_def]
  have hcos_φ : Real.cos φ = a / ‖x‖ := by rw [hφ_def, Real.cos_pi_div_two_sub, hsin_β]
  have hsin_φ : Real.sin φ = b / ‖x‖ := by rw [hφ_def, Real.sin_pi_div_two_sub, hcos_β]
  set L_σ : ℝ := 2 * φ * r with hLσ_def
  have hLσ_pos : 0 < L_σ := by positivity
  have hκσLσ : κ_σ * L_σ = 2 * φ := by
    rw [hLσ_def]
    calc κ_σ * (2 * φ * r) = 2 * φ * (r * κ_σ) := by ring
      _ = 2 * φ := by rw [hrκσ, mul_one]
  set t₀ : ℝ := α₀ / κ with ht₀_def
  have ht₀_pos : 0 < t₀ := div_pos hα₀_pos hκ
  have ht₀_mem : t₀ ∈ Set.Icc 0 (Real.pi / κ) :=
    ⟨ht₀_pos.le, div_le_div_of_nonneg_right hα₀_lt_pi.le hκ.le⟩
  have hκt₀ : κ * t₀ = α₀ := mul_div_cancel₀ α₀ hκ.ne'
  set L : ℝ := L_σ + t₀ with hL_def
  have hL_nonneg : 0 ≤ L := by linarith [hL_def]
  let ϑ : ℝ → ℝ := fun s ↦ -2 * φ + κ_σ * s
  let σ₁ : ℝ → ℝ := fun s ↦ r * (Real.sin (ϑ s) + Real.sin (2 * φ))
  let σ₂ : ℝ → ℝ := fun s ↦ r * (Real.cos (2 * φ) - Real.cos (ϑ s))
  let σ_E : ℝ → E := fun s ↦ σ₁ s • ξ - σ₂ s • ν
  have hϑ_0 : ϑ 0 = -2 * φ := by simp only [ϑ, mul_zero, add_zero]
  have hϑ_Lσ : ϑ L_σ = 0 := by simp only [ϑ, hκσLσ]; ring
  have hσ₁_0 : σ₁ 0 = 0 := by simp only [σ₁, hϑ_0, neg_mul, Real.sin_neg, neg_add_cancel, mul_zero]
  have hσ₂_0 : σ₂ 0 = 0 := by simp only [σ₂, hϑ_0, neg_mul, Real.cos_neg, sub_self, mul_zero]
  have hσ₁_Lσ : σ₁ L_σ = a := by
    simp only [σ₁, hϑ_Lσ, Real.sin_zero, zero_add, Real.sin_two_mul, hsin_φ, hcos_φ, hr_def]
    field_simp [hx_pos.ne', hb.ne']
  have hσ₂_Lσ : σ₂ L_σ = -b := by
    simp only [σ₂, hϑ_Lσ, Real.cos_zero, Real.cos_two_mul, hcos_φ, hr_def]
    field_simp [hx_pos.ne', hb.ne']
    rw [← hab_sq]
    ring
  have hϑ_deriv : ∀ u, HasDerivAt ϑ κ_σ u := fun u ↦ by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul κ_σ).const_add (-2 * φ)
  have hσ₁_deriv : ∀ u, HasDerivAt σ₁ (Real.cos (ϑ u)) u := fun u ↦ by
    have hsin : HasDerivAt (fun s ↦ Real.sin (ϑ s)) (Real.cos (ϑ u) * κ_σ) u :=
      (hϑ_deriv u).sin
    have h := (hsin.add_const (Real.sin (2 * φ))).const_mul r
    have heq : r * (Real.cos (ϑ u) * κ_σ) = Real.cos (ϑ u) := by
      calc r * (Real.cos (ϑ u) * κ_σ) = r * κ_σ * Real.cos (ϑ u) := by ring
        _ = Real.cos (ϑ u) := by rw [hrκσ, one_mul]
    rwa [heq] at h
  have hσ₂_deriv : ∀ u, HasDerivAt σ₂ (Real.sin (ϑ u)) u := fun u ↦ by
    have hcos : HasDerivAt (fun s ↦ Real.cos (ϑ s)) (-Real.sin (ϑ u) * κ_σ) u :=
      (hϑ_deriv u).cos
    have h := (hcos.const_sub (Real.cos (2 * φ))).const_mul r
    have heq : r * -(-Real.sin (ϑ u) * κ_σ) = Real.sin (ϑ u) := by
      calc r * -(-Real.sin (ϑ u) * κ_σ) = r * κ_σ * Real.sin (ϑ u) := by ring
        _ = Real.sin (ϑ u) := by rw [hrκσ, one_mul]
    rwa [heq] at h
  let Γ : ℝ → E := fun s ↦ if s ≤ L_σ then σ_E s else γ (s - L_σ)
  let T_Γ : ℝ → E := fun s ↦
    if s ≤ L_σ then Real.cos (ϑ s) • ξ - Real.sin (ϑ s) • ν else T (s - L_σ)
  let T_Γ' : ℝ → E := fun s ↦
    if s ≤ L_σ then (-(κ_σ * Real.sin (ϑ s))) • ξ - (κ_σ * Real.cos (ϑ s)) • ν else T' (s - L_σ)
  let θ : ℝ → ℝ := fun s ↦ if s ≤ L_σ then ϑ s else κ * (s - L_σ)
  let κ_fn : ℝ → ℝ := fun s ↦ if s ≤ L_σ then κ_σ else κ
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    if s ≤ L_σ then !₂[σ₁ s, σ₂ s]
    else !₂[a + R * Real.sin (κ * (s - L_σ)), -b + R * (1 - Real.cos (κ * (s - L_σ)))]
  have hΓ_deriv : ∀ s ∈ Set.Icc 0 L, HasDerivAt Γ (T_Γ s) s := by
    intro s hs
    have hleft_d : ∀ u, HasDerivAt σ_E (Real.cos (ϑ u) • ξ - Real.sin (ϑ u) • ν) u := fun u ↦
      ((hσ₁_deriv u).smul_const ξ).sub ((hσ₂_deriv u).smul_const ν)
    rcases lt_trichotomy s L_σ with hlt | rfl | hgt
    · simp only [T_Γ, hlt.le, ↓reduceIte]
      exact hasDerivAt_piecewise_of_lt hlt (hleft_d s)
    · simp only [T_Γ, le_refl, ↓reduceIte, hϑ_Lσ, Real.cos_zero, Real.sin_zero, one_smul,
        zero_smul, sub_zero]
      refine hasDerivAt_piecewise ?_ ?_ ?_
      · simp only [σ_E, hσ₁_Lσ, hσ₂_Lσ, neg_smul, sub_neg_eq_add, sub_self, hx_decomp]
        rfl
      · simpa only [hϑ_Lσ, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] using
          hleft_d L_σ
      · exact hasDerivAt_comp_sub_const (by
          simpa only [sub_self] using hγ 0 ⟨le_rfl, div_nonneg Real.pi_pos.le hκ.le⟩)
    · simp only [T_Γ, hgt.not_ge, ↓reduceIte]
      have hmem : s - L_σ ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.2, hL_def] : s - L_σ ≤ t₀).trans ht₀_mem.2⟩
      exact hasDerivAt_piecewise_of_gt hgt (hasDerivAt_comp_sub_const (hγ (s - L_σ) hmem))
  have hT_Γ_cont : ContinuousOn T_Γ (Set.Icc 0 L) := by
    have hϑ_cont : Continuous ϑ := continuous_const.add (continuous_const.mul continuous_id)
    have hleft_c : ContinuousOn (fun s ↦ Real.cos (ϑ s) • ξ - Real.sin (ϑ s) • ν)
        (Set.Icc 0 L_σ) :=
      (((Real.continuous_cos.comp hϑ_cont).smul continuous_const).sub
        ((Real.continuous_sin.comp hϑ_cont).smul continuous_const)).continuousOn
    have hright_c : ContinuousOn (fun s ↦ T (s - L_σ)) (Set.Icc L_σ L) :=
      hT_cont.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
        ⟨by linarith [hs.1], (by linarith [hs.2, hL_def] : s - L_σ ≤ t₀).trans ht₀_mem.2⟩
    refine continuousOn_piecewise hLσ_pos.le (by linarith [hL_def]) ?_ hleft_c hright_c
    simp only [hϑ_Lσ, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero, sub_self]
    rfl
  have hT_Γ_unit : ∀ s ∈ Set.Icc 0 L, ‖T_Γ s‖ = 1 := by
    intro s hs
    by_cases hsL : s ≤ L_σ
    · simp only [T_Γ, hsL, ↓reduceIte]
      have hsq : ‖Real.cos (ϑ s) • ξ - Real.sin (ϑ s) • ν‖ ^ 2 = 1 := by
        rw [norm_sub_smul_of_orthonormal hξ_unit hν_unit hξν, Real.cos_sq_add_sin_sq]
      have h1 := congrArg Real.sqrt hsq
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using h1
    · simp only [T_Γ, hsL, ↓reduceIte]
      have hmem : s - L_σ ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.2, hL_def] : s - L_σ ≤ t₀).trans ht₀_mem.2⟩
      exact hT_unit (s - L_σ) hmem
  have hT_Γ_deriv : ∀ s ∈ Set.Icc 0 L \ ({L_σ} : Set ℝ), HasDerivAt T_Γ (T_Γ' s) s := by
    intro s hs
    rcases lt_or_gt_of_ne hs.2 with hlt | hgt
    · simp only [T_Γ', hlt.le, ↓reduceIte]
      have hcos_d : HasDerivAt (fun u ↦ Real.cos (ϑ u)) (-(κ_σ * Real.sin (ϑ s))) s := by
        have h : HasDerivAt (fun u ↦ Real.cos (ϑ u)) (-Real.sin (ϑ s) * κ_σ) s :=
          (hϑ_deriv s).cos
        have heq : -Real.sin (ϑ s) * κ_σ = -(κ_σ * Real.sin (ϑ s)) := by ring
        rwa [heq] at h
      have hsin_d : HasDerivAt (fun u ↦ Real.sin (ϑ u)) (κ_σ * Real.cos (ϑ s)) s := by
        have h : HasDerivAt (fun u ↦ Real.sin (ϑ u)) (Real.cos (ϑ s) * κ_σ) s :=
          (hϑ_deriv s).sin
        have heq : Real.cos (ϑ s) * κ_σ = κ_σ * Real.cos (ϑ s) := by ring
        rwa [heq] at h
      exact hasDerivAt_piecewise_of_lt hlt ((hcos_d.smul_const ξ).sub (hsin_d.smul_const ν))
    · simp only [T_Γ', hgt.not_ge, ↓reduceIte]
      have hmem : s - L_σ ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.1.2, hL_def] : s - L_σ ≤ t₀).trans ht₀_mem.2⟩
      exact hasDerivAt_piecewise_of_gt hgt (hasDerivAt_comp_sub_const (hT_deriv (s - L_σ) hmem))
  have hγ₂_deriv : ∀ s ∈ Set.Icc 0 L,
      HasDerivAt γ₂ (!₂[Real.cos (θ s), Real.sin (θ s)]) s := by
    intro s _
    have hleft_d : ∀ u, HasDerivAt (fun t ↦ (!₂[σ₁ t, σ₂ t] : EuclideanSpace ℝ (Fin 2)))
        !₂[Real.cos (ϑ u), Real.sin (ϑ u)] u := fun u ↦
      hasDerivAt_vec2 (hσ₁_deriv u) (hσ₂_deriv u)
    rcases lt_trichotomy s L_σ with hlt | rfl | hgt
    · simp only [θ, hlt.le, ↓reduceIte]
      exact hasDerivAt_piecewise_of_lt hlt (hleft_d s)
    · simp only [θ, le_refl, ↓reduceIte, hϑ_Lσ, Real.cos_zero, Real.sin_zero]
      refine hasDerivAt_piecewise ?_ ?_ ?_
      · simp only [hσ₁_Lσ, hσ₂_Lσ, sub_self, mul_zero, Real.sin_zero, Real.cos_zero, add_zero]
      · simpa only [hϑ_Lσ, Real.cos_zero, Real.sin_zero] using hleft_d L_σ
      · simpa only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero] using
          hasDerivAt_circle_arc (x₀ := a) (y₀ := -b) (a := L_σ) (u := L_σ) hRκ
    · simp only [θ, hgt.not_ge, ↓reduceIte]
      exact hasDerivAt_piecewise_of_gt hgt
        (hasDerivAt_circle_arc (x₀ := a) (y₀ := -b) (a := L_σ) (u := s) hRκ)
  have hθ_cont : ContinuousOn θ (Set.Icc 0 L) :=
    continuousOn_piecewise hLσ_pos.le (by linarith [hL_def])
      (by simp only [hϑ_Lσ, sub_self, mul_zero])
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hθ_deriv : ∀ s ∈ Set.Icc 0 L \ ({L_σ} : Set ℝ), HasDerivAt θ (κ_fn s) s := by
    intro s hs
    rcases lt_or_gt_of_ne hs.2 with hlt | hgt
    · simp only [κ_fn, hlt.le, ↓reduceIte]
      exact hasDerivAt_piecewise_of_lt hlt (hϑ_deriv s)
    · simp only [κ_fn, hgt.not_ge, ↓reduceIte]
      have harg : HasDerivAt (fun t : ℝ ↦ κ * (t - L_σ)) κ s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const L_σ).const_mul κ
      exact hasDerivAt_piecewise_of_gt hgt harg
  have hκ_nonneg : ∀ s ∈ Set.Icc 0 L \ ({L_σ} : Set ℝ), 0 ≤ κ_fn s := by
    intro s _
    by_cases hsL : s ≤ L_σ
    · simp only [κ_fn, hsL, ↓reduceIte, hκσ_pos.le]
    · simp only [κ_fn, hsL, ↓reduceIte, hκ.le]
  have hκ_le : ∀ s ∈ Set.Icc 0 L \ ({L_σ} : Set ℝ), ‖T_Γ' s‖ ≤ κ_fn s := by
    intro s hs
    by_cases hsL : s ≤ L_σ
    · simp only [T_Γ', κ_fn, hsL, ↓reduceIte]
      have hsq : ‖(-(κ_σ * Real.sin (ϑ s))) • ξ - (κ_σ * Real.cos (ϑ s)) • ν‖ ^ 2 = κ_σ ^ 2 := by
        rw [norm_sub_smul_of_orthonormal hξ_unit hν_unit hξν]
        calc (-(κ_σ * Real.sin (ϑ s))) ^ 2 + (κ_σ * Real.cos (ϑ s)) ^ 2
            = κ_σ ^ 2 * (Real.sin (ϑ s) ^ 2 + Real.cos (ϑ s) ^ 2) := by ring
          _ = κ_σ ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      have h1 := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hκσ_pos.le] at h1
      exact h1.le
    · simp only [T_Γ', κ_fn, hsL, ↓reduceIte]
      have hmem : s - L_σ ∈ Set.Icc 0 (Real.pi / κ) :=
        ⟨by linarith, (by linarith [hs.1.2, hL_def] : s - L_σ ≤ t₀).trans ht₀_mem.2⟩
      exact hcurv (s - L_σ) hmem
  have hθ_le : θ L - θ 0 ≤ Real.pi := by
    have hθ0 : θ 0 = -2 * φ := by
      simp only [θ, hLσ_pos.le, ↓reduceIte, hϑ_0]
    have hθL : θ L = α₀ := by
      simp only [θ, hL_def, show ¬(L_σ + t₀ ≤ L_σ) by linarith, ↓reduceIte, add_sub_cancel_left,
        hκt₀]
    linarith [hφ_def, hα₀_lt_2β]
  have hbow := schur_bow_lemma hL_nonneg (Set.finite_singleton L_σ)
    hΓ_deriv hT_Γ_cont hT_Γ_unit hT_Γ_deriv hγ₂_deriv hθ_cont hθ_deriv hκ_nonneg hκ_le hθ_le
  have hΓ_end : Γ L - Γ 0 = γ t₀ := by
    have h0 : Γ 0 = 0 := by
      simp only [Γ, hLσ_pos.le, ↓reduceIte, σ_E, hσ₁_0, hσ₂_0, zero_smul, sub_zero]
    have hL' : Γ L = γ t₀ := by
      simp only [Γ, hL_def, show ¬(L_σ + t₀ ≤ L_σ) by linarith, ↓reduceIte, add_sub_cancel_left]
    rw [hL', h0, sub_zero]
  have hγ₂_end : γ₂ L - γ₂ 0 = (1 + R / ‖c‖) • c := by
    have h0 : γ₂ 0 = 0 := by
      simp only [γ₂, hLσ_pos.le, ↓reduceIte, hσ₁_0, hσ₂_0]
      ext i
      fin_cases i <;> rfl
    have hL' : γ₂ L = (1 + R / ‖c‖) • c := by
      simp only [γ₂, hL_def, show ¬(L_σ + t₀ ≤ L_σ) by linarith, ↓reduceIte, add_sub_cancel_left,
        hκt₀]
      ext i
      fin_cases i
      · change a + R * Real.sin α₀ = (1 + R / ‖c‖) * a
        rw [show Real.sin α₀ = a / ‖c‖ from hsin_α₀]
        ring
      · change -b + R * (1 - Real.cos α₀) = (1 + R / ‖c‖) * (R - b)
        rw [show Real.cos α₀ = (b - R) / ‖c‖ from hcos_α₀]
        ring
    rw [hL', h0, sub_zero]
  have hnorm_γ₂ : ‖γ₂ L - γ₂ 0‖ = ‖c‖ + R := by
    rw [hγ₂_end, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp [hc_pos.ne']
  refine ⟨t₀, ht₀_mem, ?_⟩
  rw [hΓ_end, hnorm_γ₂] at hbow
  have h2R : 2 / κ = 2 * R := by rw [hR_def]; ring
  linarith

/-- **Circle-concatenation exit bound**: if `γ : ℝ → E` is a unit-speed `C²` curve on `[0, π / κ]`
with curvature `‖T' t‖ ≤ κ`, starting at `γ 0` with `0 ≤ ⟪γ 0, T 0⟫_ℝ` and
`(2 / κ) * √(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2) < ‖γ 0‖ ^ 2`, then there exists `t₀ ∈ [0, π / κ]`
with `2 / κ < ‖γ t₀‖`. -/
theorem exists_norm_gt_of_unitSpeed_curvature_le_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / κ)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T' t‖ ≤ κ)
    (hinner_nonneg : 0 ≤ ⟪γ 0, T 0⟫_ℝ)
    (hgt : (2 / κ) * √(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2) < ‖γ 0‖ ^ 2) :
    ∃ t₀ ∈ Set.Icc 0 (Real.pi / κ), 2 / κ < ‖γ t₀‖ := by
  set a : ℝ := ⟪γ 0, T 0⟫_ℝ with ha_def
  set b : ℝ := √(‖γ 0‖ ^ 2 - a ^ 2) with hb_def
  have hξ_unit : ‖T 0‖ = 1 := hT_unit 0 ⟨le_rfl, div_nonneg Real.pi_pos.le hκ.le⟩
  have ha_sq_le : a ^ 2 ≤ ‖γ 0‖ ^ 2 := by
    have hcs : |a| ≤ ‖γ 0‖ := by
      have h := abs_real_inner_le_norm (γ 0) (T 0)
      rwa [hξ_unit, mul_one] at h
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hab_sq : a ^ 2 + b ^ 2 = ‖γ 0‖ ^ 2 := by
    rw [hb_def, Real.sq_sqrt (sub_nonneg.mpr ha_sq_le)]
    ring
  rcases eq_or_lt_of_le hinner_nonneg with ha0 | ha_pos
  · refine ⟨0, ⟨le_rfl, div_nonneg Real.pi_pos.le hκ.le⟩, ?_⟩
    have hb_eq : b = ‖γ 0‖ := by
      rw [hb_def, ← ha0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        Real.sqrt_sq (norm_nonneg _)]
    have hgt' : (2 / κ) * ‖γ 0‖ < ‖γ 0‖ * ‖γ 0‖ :=
      calc (2 / κ) * ‖γ 0‖ = (2 / κ) * b := by rw [hb_eq]
        _ < ‖γ 0‖ ^ 2 := hgt
        _ = ‖γ 0‖ * ‖γ 0‖ := sq _
    exact lt_of_mul_lt_mul_right hgt' (norm_nonneg _)
  · rcases eq_or_lt_of_le (Real.sqrt_nonneg (‖γ 0‖ ^ 2 - a ^ 2)) with hb0 | hb_pos
    · have hx_eq : γ 0 = a • T 0 := by
        have hnorm_sq : ‖γ 0 - a • T 0‖ ^ 2 = 0 := by
          rw [ha_def, norm_sub_inner_smul_sq hξ_unit, ← ha_def]
          have hb_sq : b ^ 2 = 0 := by rw [hb_def, ← hb0, zero_pow two_ne_zero]
          linarith [hab_sq]
        have hzero : ‖γ 0 - a • T 0‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
        exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
      exact exists_norm_gt_subcase_b_zero hκ hγ hT_cont hT_unit hT_deriv hcurv ha_pos hx_eq
    · exact exists_norm_gt_subcase_pos hκ hγ hT_cont hT_unit hT_deriv hcurv
        ha_pos hb_pos rfl hab_sq hgt

/-- Contrapositive form of `exists_norm_gt_of_unitSpeed_curvature_le_sq`: a unit-speed `C²` curve
on `[0, π / κ]` with curvature `≤ κ`, `0 ≤ ⟪γ 0, T 0⟫_ℝ`, and `‖γ t‖ ≤ 2 / κ` throughout
satisfies `‖γ 0‖ ^ 2 ≤ (2 / κ) * √(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2)`. -/
theorem norm_sq_le_of_norm_le_of_curvature_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} (hκ : 0 < κ) {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / κ)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖T' t‖ ≤ κ)
    (hinner_nonneg : 0 ≤ ⟪γ 0, T 0⟫_ℝ)
    (hbound : ∀ t ∈ Set.Icc 0 (Real.pi / κ), ‖γ t‖ ≤ 2 / κ) :
    ‖γ 0‖ ^ 2 ≤ (2 / κ) * √(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t₀, ht₀, hgt⟩ := exists_norm_gt_of_unitSpeed_curvature_le_sq
    hκ hγ hT_cont hT_unit hT_deriv hcurv hinner_nonneg hlt
  exact hgt.not_ge (hbound t₀ ht₀)

/-- Specialization of `exists_norm_gt_of_unitSpeed_curvature_le_sq` to curvature bound `κ = 2`
(exit from the unit ball). -/
theorem exists_norm_gt_one_of_unitSpeed_curvature_le_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / 2)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T' t‖ ≤ 2)
    (hinner_nonneg : 0 ≤ ⟪γ 0, T 0⟫_ℝ)
    (hgt : √(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2) < ‖γ 0‖ ^ 2) :
    ∃ t₀ ∈ Set.Icc 0 (Real.pi / 2), 1 < ‖γ t₀‖ := by
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have h := exists_norm_gt_of_unitSpeed_curvature_le_sq (κ := 2) (by norm_num)
    hγ hT_cont hT_unit hT_deriv hcurv hinner_nonneg (by rw [h2, one_mul]; exact hgt)
  simpa only [h2] using h

/-- Specialization of `norm_sq_le_of_norm_le_of_curvature_le` to curvature bound `κ = 2` and the
unit ball. -/
theorem norm_sq_le_sqrt_of_norm_le_one_of_curvature_le_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / 2)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T' t‖ ≤ 2)
    (hinner_nonneg : 0 ≤ ⟪γ 0, T 0⟫_ℝ)
    (hbound : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖γ t‖ ≤ 1) :
    ‖γ 0‖ ^ 2 ≤ √(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2) := by
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  have h := norm_sq_le_of_norm_le_of_curvature_le (κ := 2) (by norm_num)
    hγ hT_cont hT_unit hT_deriv hcurv hinner_nonneg (by simpa only [h2] using hbound)
  simpa only [h2, one_mul] using h

/-- Squared unit-ball bound for a unit-speed `C²` curve on `[0, π / 2]` with curvature `≤ 2`:
if `0 ≤ ⟪γ 0, T 0⟫_ℝ` and `‖γ t‖ ≤ 1` on `[0, π / 2]`, then
`‖γ 0‖ ^ 4 + ⟪γ 0, T 0⟫_ℝ ^ 2 ≤ ‖γ 0‖ ^ 2`. -/
theorem norm_pow_four_add_inner_sq_le_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / 2)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T' t‖ ≤ 2)
    (hinner_nonneg : 0 ≤ ⟪γ 0, T 0⟫_ℝ)
    (hbound : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖γ t‖ ≤ 1) :
    ‖γ 0‖ ^ 4 + ⟪γ 0, T 0⟫_ℝ ^ 2 ≤ ‖γ 0‖ ^ 2 := by
  have hle := norm_sq_le_sqrt_of_norm_le_one_of_curvature_le_two
    hγ hT_cont hT_unit hT_deriv hcurv hinner_nonneg hbound
  have hξ_unit : ‖T 0‖ = 1 := hT_unit 0 ⟨le_rfl, by positivity⟩
  have hsub_nonneg : 0 ≤ ‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2 := by
    have hcs : |⟪γ 0, T 0⟫_ℝ| ≤ ‖γ 0‖ := by
      have h := abs_real_inner_le_norm (γ 0) (T 0)
      rwa [hξ_unit, mul_one] at h
    have hsq : ⟪γ 0, T 0⟫_ℝ ^ 2 ≤ ‖γ 0‖ ^ 2 := by
      rw [← sq_abs ⟪γ 0, T 0⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith
  have hsq : (‖γ 0‖ ^ 2) ^ 2 ≤ (√(‖γ 0‖ ^ 2 - ⟪γ 0, T 0⟫_ℝ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hle 2
  rw [Real.sq_sqrt hsub_nonneg] at hsq
  linarith

/-- Normalized unit-ball bound for a unit-speed `C²` curve on `[0, π / 2]` with curvature `≤ 2`
starting at `γ 0 ≠ 0`: if `0 ≤ ⟪γ 0, T 0⟫_ℝ` and `‖γ t‖ ≤ 1` on `[0, π / 2]`, then
`‖γ 0‖ ^ 2 + (⟪γ 0, T 0⟫_ℝ / ‖γ 0‖) ^ 2 ≤ 1`. -/
theorem norm_sq_add_inner_sq_div_norm_sq_le_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ T T' : ℝ → E}
    (hγ : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt γ (T t) t)
    (hT_cont : ContinuousOn T (Set.Icc 0 (Real.pi / 2)))
    (hT_unit : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T t‖ = 1)
    (hT_deriv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt T (T' t) t)
    (hcurv : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖T' t‖ ≤ 2)
    (hinner_nonneg : 0 ≤ ⟪γ 0, T 0⟫_ℝ)
    (hbound : ∀ t ∈ Set.Icc 0 (Real.pi / 2), ‖γ t‖ ≤ 1)
    (hx : γ 0 ≠ 0) :
    ‖γ 0‖ ^ 2 + (⟪γ 0, T 0⟫_ℝ / ‖γ 0‖) ^ 2 ≤ 1 := by
  have h4 := norm_pow_four_add_inner_sq_le_norm_sq
    hγ hT_cont hT_unit hT_deriv hcurv hinner_nonneg hbound
  have hpos : 0 < ‖γ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [div_pow, ← mul_le_mul_iff_left₀ hpos]
  have heq : (‖γ 0‖ ^ 2 + ⟪γ 0, T 0⟫_ℝ ^ 2 / ‖γ 0‖ ^ 2) * ‖γ 0‖ ^ 2 =
      ‖γ 0‖ ^ 4 + ⟪γ 0, T 0⟫_ℝ ^ 2 := by
    field_simp [hpos.ne']
  rw [heq, one_mul]
  exact h4

end CircleConcatenation

end EuclideanGeometry
