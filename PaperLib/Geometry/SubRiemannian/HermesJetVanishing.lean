/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SubRiemannian.WeightedTaylor
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Iterated Coordinate Lie Brackets and Hermes' Weighted Jet Vanishing

This module defines right-associated iterated coordinate Lie brackets
`PaperLib.Geometry.SubRiemannian.coordIteratedBracket` for arbitrary generating families of vector
fields on `Fin n → ℝ`, establishes their coordinate expansion, real-analyticity, and Leibniz
vanishing criterion, proves Hermes' weighted jet vanishing theorem
`PaperLib.Geometry.SubRiemannian.multiPartialDeriv_coordIteratedBracket_eq_zero` for
filtration-adapted commutator frames straightened along nested coordinate subspaces, and deduces the
arbitrary-rank raw Hermes normal-form decomposition
`PaperLib.Geometry.SubRiemannian.hermes_raw_normalForm` near the origin, all formalized under
standard Lean axioms.

## Main definitions

- `PaperLib.Geometry.SubRiemannian.coordIteratedBracket`:
  right-associated iterated coordinate Lie bracket of an arbitrary family of vector fields on
  `Fin n → ℝ`.

## Main results

- `PaperLib.Geometry.SubRiemannian.coordIteratedBracket_nil`,
  `PaperLib.Geometry.SubRiemannian.coordIteratedBracket_cons`:
  simplification equations for empty and nonempty tail words.
- `PaperLib.Geometry.SubRiemannian.lieBracket_coord_eq`:
  coordinate expansion of `VectorField.lieBracket` in terms of `partialDeriv`.
- `PaperLib.Geometry.SubRiemannian.analyticAt_coordIteratedBracket`:
  preservation of real-analyticity under arbitrary right-associated iterated coordinate Lie
  brackets.
- `PaperLib.Geometry.SubRiemannian.multiPartialDeriv_mul_eq_zero_of_forall`:
  Leibniz vanishing criterion for `multiPartialDeriv` of a product of real-analytic germs.
- `PaperLib.Geometry.SubRiemannian.multiPartialDeriv_coordIteratedBracket_eq_zero`:
  Hermes' weighted jet vanishing theorem for filtration-adapted straightened commutator frames.
- `PaperLib.Geometry.SubRiemannian.hermes_raw_normalForm`:
  arbitrary-rank raw Hermes normal-form decomposition with `δ^w`-homogeneous leading polynomials
  vanishing on `{x | ∀ i < Fin.castLE hr k, x i = 0}` and uniform weighted remainder bounds on a
  closed homogeneous cube.

## References

- H. Hermes, *Nilpotent and high-order approximations of vector field systems*, SIAM Rev. **33**
  (1991), no. 2, 238–264, DOI 10.1137/1033050.
- A. Bellaïche, *The tangent space in sub-Riemannian geometry*, in *Sub-Riemannian Geometry*,
  Progr. Math. **144**, Birkhäuser, Basel, 1996, 1–78, DOI 10.1007/978-3-0348-9210-0_1.
- A. Agrachev, D. Barilari, and U. Boscain, *A Comprehensive Introduction to Sub-Riemannian
  Geometry*, Cambridge University Press, Cambridge, 2019, DOI 10.1017/9781108677325.

## Tags

sub-Riemannian geometry, Hermes normal form, iterated Lie brackets, weighted jet vanishing
-/

public section

namespace PaperLib.Geometry.SubRiemannian

section HermesJetVanishing

open Set Filter Manifold
open scoped Topology ContDiff

/-- Right-associated iterated coordinate Lie bracket of a family of vector fields `X` on
`Fin n → ℝ`, indexed by a head letter `a : ι` and a tail word `l : List ι`. -/
@[expose] noncomputable def coordIteratedBracket {n : ℕ} {ι : Type*}
    (X : ι → (Fin n → ℝ) → (Fin n → ℝ)) :
    ι → List ι → (Fin n → ℝ) → (Fin n → ℝ)
  | a, [] => X a
  | a, b :: l => VectorField.lieBracket ℝ (X a) (coordIteratedBracket X b l)

/-- Evaluation of `coordIteratedBracket` on an empty tail word. -/
@[simp] theorem coordIteratedBracket_nil {n : ℕ} {ι : Type*}
    (X : ι → (Fin n → ℝ) → (Fin n → ℝ)) (a : ι) :
    coordIteratedBracket X a [] = X a := rfl

/-- Recursive unfolding of `coordIteratedBracket` on a nonempty tail word. -/
@[simp] theorem coordIteratedBracket_cons {n : ℕ} {ι : Type*}
    (X : ι → (Fin n → ℝ) → (Fin n → ℝ)) (a b : ι) (l : List ι) :
    coordIteratedBracket X a (b :: l) =
      VectorField.lieBracket ℝ (X a) (coordIteratedBracket X b l) := rfl

private lemma analyticAt_vec_iff {n : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} :
    AnalyticAt ℝ V x ↔ ∀ j : Fin n, AnalyticAt ℝ (fun y ↦ V y j) x := by
  refine ⟨fun h j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt
    _).comp h, fun h ↦ ?_⟩
  rw [show V = fun y ↦ ∑ j : Fin n, V y j • Pi.single j (1 : ℝ) from funext fun y ↦ by
    ext k; simp [Pi.single_apply]]
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (h j).smul analyticAt_const

/-- Coordinate expansion of `VectorField.lieBracket ℝ V W x j` in terms of `partialDeriv`. -/
theorem lieBracket_coord_eq {n : ℕ} {V W : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) (j : Fin n) :
    VectorField.lieBracket ℝ V W x j =
      ∑ r : Fin n, (V x r * partialDeriv r (fun y ↦ W y j) x -
        W x r * partialDeriv r (fun y ↦ V y j) x) := by
  have hproj : ∀ {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : DifferentiableAt ℝ F x) (v : Fin n → ℝ),
      (fderiv ℝ F x v) j = ∑ r : Fin n, v r * partialDeriv r (fun y ↦ F y j) x := by
    intro F hF v
    have hcomp : HasFDerivAt (fun y ↦ F y j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp (fderiv ℝ F x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp x
        hF.hasFDerivAt
    have hFj : fderiv ℝ (fun y ↦ F y j) x v = (fderiv ℝ F x v) j := by rw [hcomp.fderiv]; rfl
    rw [← hFj, fderiv_apply_eq_sum_partialDeriv]
  rw [VectorField.lieBracket, Pi.sub_apply, hproj hW (V x), hproj hV (W x),
    Finset.sum_sub_distrib]

private lemma analyticAt_lieBracket {n : ℕ} {V W : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hV : AnalyticAt ℝ V x) (hW : AnalyticAt ℝ W x) :
    AnalyticAt ℝ (VectorField.lieBracket ℝ V W) x := by
  refine analyticAt_vec_iff.mpr fun j ↦ ?_
  have hev : (fun y ↦ VectorField.lieBracket ℝ V W y j) =ᶠ[𝓝 x]
      fun y ↦ ∑ r : Fin n, (V y r * partialDeriv r (fun z ↦ W z j) y -
        W y r * partialDeriv r (fun z ↦ V z j) y) := by
    filter_upwards [hV.eventually_analyticAt, hW.eventually_analyticAt] with y hyV hyW
    exact lieBracket_coord_eq hyV.differentiableAt hyW.differentiableAt j
  refine (Finset.analyticAt_fun_sum Finset.univ fun r _ ↦ ?_).congr hev.symm
  exact (((analyticAt_vec_iff.mp hV) r).fun_mul
    (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hW) j) r)).fun_sub
    (((analyticAt_vec_iff.mp hW) r).fun_mul
      (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hV) j) r))

/-- Real-analyticity of iterated coordinate Lie brackets of real-analytic vector fields. -/
theorem analyticAt_coordIteratedBracket {n : ℕ} {ι : Type*}
    {X : ι → (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hX : ∀ a : ι, AnalyticAt ℝ (X a) x) :
    ∀ (a : ι) (l : List ι), AnalyticAt ℝ (coordIteratedBracket X a l) x
  | a, [] => by rw [coordIteratedBracket_nil]; exact hX a
  | a, b :: l => by
      rw [coordIteratedBracket_cons]
      exact analyticAt_lieBracket (hX a) (analyticAt_coordIteratedBracket hX b l)

private lemma lieBracket_coordIteratedBracket_eventually_sum {n : ℕ} {ι : Type*}
    {G : ι → (Fin n → ℝ) → (Fin n → ℝ)} (hG : ∀ a : ι, AnalyticAt ℝ (G a) 0) :
    ∀ (l₁ : List ι) (a₁ a₂ : ι) (l₂ : List ι),
      ∃ L : List (ℝ × ι × List ι),
        (∀ t ∈ L, t.2.2.length + 1 = (l₁.length + 1) + (l₂.length + 1)) ∧
        VectorField.lieBracket ℝ (coordIteratedBracket G a₁ l₁)
          (coordIteratedBracket G a₂ l₂) =ᶠ[𝓝 0]
          fun x ↦ (L.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum := by
  intro l₁; induction l₁ with
  | nil =>
    intro a₁ a₂ l₂
    refine ⟨[(1, a₁, a₂ :: l₂)], fun t ht ↦ ?_, Eventually.of_forall fun x ↦ ?_⟩
    · simp only [List.mem_singleton] at ht; subst ht; simp only [List.length_cons, List.length_nil]
      omega
    · simp [coordIteratedBracket_cons, coordIteratedBracket_nil]
  | cons b₁ t₁ ih =>
    intro a₁ a₂ l₂
    set U := G a₁
    set W₁ := coordIteratedBracket G b₁ t₁
    set W₂ := coordIteratedBracket G a₂ l₂
    have hU : AnalyticAt ℝ U 0 := hG a₁
    have hW₁ : AnalyticAt ℝ W₁ 0 := analyticAt_coordIteratedBracket hG b₁ t₁
    have hW₂ : AnalyticAt ℝ W₂ 0 := analyticAt_coordIteratedBracket hG a₂ l₂
    rcases ih b₁ a₂ l₂ with ⟨L₁, hL₁len, hL₁eq⟩
    rcases ih b₁ a₁ (a₂ :: l₂) with ⟨L₂, hL₂len, hL₂eq⟩
    let L : List (ℝ × ι × List ι) :=
      L₁.map (fun t ↦ (t.1, a₁, t.2.1 :: t.2.2)) ++ L₂.map (fun t ↦ (-t.1, t.2.1, t.2.2))
    refine ⟨L, fun t ht ↦ ?_, ?_⟩
    · simp only [L, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · have := hL₁len s hs; simp only [List.length_cons] at this ⊢; omega
      · have := hL₂len s hs; simp only [List.length_cons] at this ⊢; omega
    · have hleib : VectorField.lieBracket ℝ (VectorField.lieBracket ℝ U W₁) W₂ =ᶠ[𝓝 0]
          fun x ↦ VectorField.lieBracket ℝ U (VectorField.lieBracket ℝ W₁ W₂) x -
            VectorField.lieBracket ℝ W₁ (VectorField.lieBracket ℝ U W₂) x := by
        filter_upwards [hU.eventually_analyticAt, hW₁.eventually_analyticAt,
          hW₂.eventually_analyticAt] with x hxU hxW₁ hxW₂
        exact eq_sub_of_add_eq (VectorField.leibniz_identity_lieBracket (n := 2) (by simp)
          (hxU.contDiffAt (n := 2)) (hxW₁.contDiffAt (n := 2)) (hxW₂.contDiffAt (n := 2))).symm
      have hbr1 : VectorField.lieBracket ℝ U (VectorField.lieBracket ℝ W₁ W₂) =ᶠ[𝓝 0]
          fun x ↦ (L₁.map fun t ↦
            t.1 • coordIteratedBracket G a₁ (t.2.1 :: t.2.2) x).sum := by
        have hlin : ∀ M : List (ℝ × ι × List ι),
            VectorField.lieBracket ℝ U
              (fun x ↦ (M.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum) =ᶠ[𝓝 0]
            fun x ↦ (M.map fun t ↦
              t.1 • coordIteratedBracket G a₁ (t.2.1 :: t.2.2) x).sum := by
          intro M; induction M with
          | nil =>
            filter_upwards with x
            simp only [List.map_nil, List.sum_nil]
            exact congrFun (VectorField.lieBracket_zero_right (𝕜 := ℝ) (W := U)) x
          | cons hd tl ihm =>
            have hhd : AnalyticAt ℝ
                (fun x ↦ hd.1 • coordIteratedBracket G hd.2.1 hd.2.2 x) 0 :=
              analyticAt_const.fun_smul (analyticAt_coordIteratedBracket hG hd.2.1 hd.2.2)
            have htl : AnalyticAt ℝ
                (fun x ↦ (tl.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum)
                0 := by
              clear ihm; induction tl with
              | nil => simpa using analyticAt_const
              | cons t' tl' iht' =>
                simpa only [List.map_cons, List.sum_cons] using
                  (analyticAt_const.fun_smul
                    (analyticAt_coordIteratedBracket hG t'.2.1 t'.2.2)).fun_add iht'
            filter_upwards [ihm, hhd.eventually_analyticAt, htl.eventually_analyticAt,
              (analyticAt_coordIteratedBracket hG hd.2.1 hd.2.2).eventually_analyticAt] with
              x hxm hhd' htl' hbr'
            simp only [List.map_cons, List.sum_cons]
            rw [show (fun x ↦ hd.1 • coordIteratedBracket G hd.2.1 hd.2.2 x +
                  (tl.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum) =
                (fun x ↦ hd.1 • coordIteratedBracket G hd.2.1 hd.2.2 x) +
                (fun x ↦ (tl.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum)
                from rfl,
              VectorField.lieBracket_add_right hhd'.differentiableAt htl'.differentiableAt, hxm,
              show (fun x ↦ hd.1 • coordIteratedBracket G hd.2.1 hd.2.2 x) =
                hd.1 • coordIteratedBracket G hd.2.1 hd.2.2 from rfl,
              VectorField.lieBracket_const_smul_right hbr'.differentiableAt]; rfl
        exact (EventuallyEq.lieBracket_vectorField (𝕜 := ℝ)
          (EventuallyEq.refl (𝓝 0) U) hL₁eq).trans (hlin L₁)
      have hbr2 : VectorField.lieBracket ℝ W₁ (VectorField.lieBracket ℝ U W₂) =ᶠ[𝓝 0]
          fun x ↦ (L₂.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum := by
        simpa only [coordIteratedBracket_cons] using hL₂eq
      filter_upwards [hleib, hbr1, hbr2] with x hleibx hbr1x hbr2x
      rw [coordIteratedBracket_cons, hleibx, hbr1x, hbr2x]
      have hneg : ∀ M : List (ℝ × ι × List ι),
          (M.map fun t ↦ (-t.1) • coordIteratedBracket G t.2.1 t.2.2 x).sum =
            -(M.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum := fun M ↦ by
        induction M with
        | nil => simp
        | cons hd tl iht =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, iht, neg_smul]; abel
      simp only [L, List.map_append, List.sum_append, List.map_map, Function.comp_def, hneg L₂,
        sub_eq_add_neg]

private lemma analyticAt_list_sum_coord {ι : Type*} {n : ℕ} (j : Fin n) (L : List ι)
    (c : ι → ℝ) (F : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ∀ t ∈ L, AnalyticAt ℝ (F t) 0) :
    AnalyticAt ℝ (fun x ↦ (L.map fun t ↦ c t • F t x).sum j) 0 := by
  induction L with
  | nil => simpa using analyticAt_const
  | cons hd tl ih =>
    have hhd : AnalyticAt ℝ (fun x ↦ c hd * F hd x j) 0 :=
      analyticAt_const.fun_mul ((analyticAt_vec_iff.mp (hF hd (List.mem_cons_self ..))) j)
    have htl := ih fun t ht ↦ hF t (List.mem_cons_of_mem hd ht)
    rw [show (fun x ↦ ((hd :: tl).map fun t ↦ c t • F t x).sum j) =
        fun x ↦ c hd * F hd x j + (tl.map fun t ↦ c t • F t x).sum j from
      funext fun _ ↦ by simp [List.map_cons, List.sum_cons, smul_eq_mul]]
    exact hhd.fun_add htl

private lemma multiPartialDeriv_list_sum_eq_zero {ι : Type*} {n : ℕ} {α : Fin n → ℕ} (j : Fin n)
    (L : List ι) (c : ι → ℝ) (F : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (hL : ∀ t ∈ L, AnalyticAt ℝ (F t) 0 ∧ multiPartialDeriv α (fun x ↦ F t x j) 0 = 0) :
    multiPartialDeriv α (fun x ↦ (L.map fun t ↦ c t • F t x).sum j) 0 = 0 := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Pi.zero_apply]
    by_cases hα : α = 0 <;> [simp [hα]; exact multiPartialDeriv_const 0 hα]
  | cons hd tl ih =>
    have hhd := hL hd (List.mem_cons_self ..)
    have htl := fun t ht ↦ hL t (List.mem_cons_of_mem hd ht)
    have hhdAn : AnalyticAt ℝ (fun x ↦ c hd * F hd x j) 0 :=
      analyticAt_const.fun_mul ((analyticAt_vec_iff.mp hhd.1) j)
    have htlAn : AnalyticAt ℝ (fun x ↦ (tl.map fun t ↦ c t • F t x).sum j) 0 :=
      analyticAt_list_sum_coord j tl c F fun t ht ↦ (htl t ht).1
    rw [show (fun x ↦ ((hd :: tl).map fun t ↦ c t • F t x).sum j) =
          fun x ↦ c hd * F hd x j + (tl.map fun t ↦ c t • F t x).sum j from
          funext fun _ ↦ by simp [List.map_cons, List.sum_cons, smul_eq_mul],
      multiPartialDeriv_add_fun hhdAn htlAn,
      multiPartialDeriv_const_mul (c hd) ((analyticAt_vec_iff.mp hhd.1) j), hhd.2, mul_zero,
      ih htl, add_zero]

/-- Vanishing of `multiPartialDeriv α (f * g)` at `x` when every Leibniz summand has at least one
vanishing factor. -/
theorem multiPartialDeriv_mul_eq_zero_of_forall {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (α : Fin n → ℕ)
    (h : ∀ γ ≤ α, multiPartialDeriv γ f x = 0 ∨ multiPartialDeriv (α - γ) g x = 0) :
    multiPartialDeriv α (fun y ↦ f y * g y) x = 0 := by
  classical
  refine multiPartialDeriv_induction
    (P := fun β ↦ ∀ {f g : (Fin n → ℝ) → ℝ}, AnalyticAt ℝ f x → AnalyticAt ℝ g x →
      (∀ γ ≤ β, multiPartialDeriv γ f x = 0 ∨ multiPartialDeriv (β - γ) g x = 0) →
      multiPartialDeriv β (fun y ↦ f y * g y) x = 0)
    (fun _ _ h0 ↦ by
      have hz : (0 : Fin n → ℕ) - 0 = 0 := funext fun _ ↦ Nat.sub_zero 0
      rcases h0 0 le_rfl with hf0 | hg0
      · rw [multiPartialDeriv_zero] at hf0 ⊢; rw [hf0, zero_mul]
      · rw [hz, multiPartialDeriv_zero] at hg0; rw [multiPartialDeriv_zero, hg0, mul_zero])
    (fun β i ih {f g} hf hg hβ ↦ ?_) α hf hg h
  have heq : partialDeriv i (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv i f y * g y + f y * partialDeriv i g y := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with _ hfy hgy
    exact partialDeriv_mul hfy.differentiableAt hgy.differentiableAt
  rw [← multiPartialDeriv_partialDeriv (hf.fun_mul hg) β i, multiPartialDeriv_congr heq β,
    multiPartialDeriv_add_fun ((analyticAt_partialDeriv hf i).fun_mul hg)
      (hf.fun_mul (analyticAt_partialDeriv hg i)) β]
  have h1 : multiPartialDeriv β (fun y ↦ partialDeriv i f y * g y) x = 0 := by
    refine ih (analyticAt_partialDeriv hf i) hg fun γ hγ ↦ ?_
    have hγ' : γ + Pi.single i 1 ≤ β + Pi.single i 1 := fun j ↦ Nat.add_le_add_right (hγ j) _
    have hsub : β + Pi.single i 1 - (γ + Pi.single i 1) = β - γ := funext fun j ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; omega
    rw [multiPartialDeriv_partialDeriv hf γ i]
    simpa only [hsub] using hβ (γ + Pi.single i 1) hγ'
  have h2 : multiPartialDeriv β (fun y ↦ f y * partialDeriv i g y) x = 0 := by
    refine ih hf (analyticAt_partialDeriv hg i) fun γ hγ ↦ ?_
    have hγ' : γ ≤ β + Pi.single i 1 := fun j ↦ (hγ j).trans (Nat.le_add_right _ _)
    have hsub : β + Pi.single i 1 - γ = β - γ + Pi.single i 1 := funext fun j ↦ by
      have hle : γ j ≤ β j := hγ j; simp only [Pi.add_apply, Pi.sub_apply]; omega
    rw [multiPartialDeriv_partialDeriv hg (β - γ) i, ← hsub]
    exact hβ γ hγ'
  rw [h1, h2, add_zero]

private lemma multiPartialDeriv_mul_of_left_vanish {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (α : Fin n → ℕ)
    (h : ∀ γ ≤ α, γ ≠ 0 → multiPartialDeriv γ f x = 0) :
    multiPartialDeriv α (fun y ↦ f y * g y) x = f x * multiPartialDeriv α g x := by
  have hf' : AnalyticAt ℝ (fun y ↦ f y - f x) x := hf.fun_sub analyticAt_const
  rw [show (fun y ↦ f y * g y) = fun y ↦ f x * g y + (f y - f x) * g y from funext fun _ ↦ by ring,
    multiPartialDeriv_add_fun (analyticAt_const.fun_mul hg) (hf'.fun_mul hg) α,
    multiPartialDeriv_const_mul (f x) hg α]
  have hz : multiPartialDeriv α (fun y ↦ (f y - f x) * g y) x = 0 := by
    refine multiPartialDeriv_mul_eq_zero_of_forall hf' hg α fun γ hγ ↦ Or.inl ?_
    by_cases hγ0 : γ = 0
    · simp [hγ0]
    · rw [multiPartialDeriv_sub_fun hf analyticAt_const γ, h γ hγ hγ0,
        multiPartialDeriv_const (f x) hγ0, sub_zero]
  rw [hz, add_zero]

private lemma multiPartialDeriv_eq_zero_of_subspace_const {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : IsOpen V) (h0V : (0 : Fin n → ℝ) ∈ V) (m : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0) (c : ℝ)
    (hconst : ∀ x ∈ V, (∀ j : Fin n, j < m → x j = 0) → f x = c)
    {α : Fin n → ℕ} (hsupp : ∀ j : Fin n, j < m → α j = 0) (hα : α ≠ 0) :
    multiPartialDeriv α f 0 = 0 := by
  classical
  have hall : ∀ (γ : Fin n → ℕ), (∀ j : Fin n, j < m → γ j = 0) → γ ≠ 0 →
      ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), (∀ j : Fin n, j < m → x j = 0) →
        multiPartialDeriv γ f x = 0 := fun γ ↦
    multiPartialDeriv_induction
      (P := fun β ↦ (∀ j : Fin n, j < m → β j = 0) → β ≠ 0 →
        ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), (∀ j : Fin n, j < m → x j = 0) →
          multiPartialDeriv β f x = 0)
      (fun _ h0 ↦ absurd rfl h0) (fun β i ih hsupp' _ ↦ by
        have him : ¬ i < m := fun hlt ↦ by have := hsupp' i hlt; simp at this
        have hsuppβ : ∀ j : Fin n, j < m → β j = 0 := fun j hj ↦ by
          have := hsupp' j hj; simp only [Pi.add_apply] at this; omega
        by_cases hβ0 : β = 0
        · subst hβ0
          filter_upwards [hV.mem_nhds h0V, hf.eventually_analyticAt,
            multiPartialDeriv_add_single_eventuallyEq hf 0 i] with x hxV hfx hadd hxsub
          rw [hadd, multiPartialDeriv_zero]
          refine partialDeriv_eq_zero_of_nhds_coord_eq hfx.differentiableAt ?_
          filter_upwards [hV.mem_nhds hxV] with y hyV hcoord
          rw [hconst y hyV fun j hj ↦ (hcoord j fun h ↦ him (h ▸ hj)).trans (hxsub j hj),
            hconst x hxV hxsub]
        · filter_upwards [(ih hsuppβ hβ0).eventually_nhds,
            (analyticAt_multiPartialDeriv hf β).eventually_analyticAt,
            multiPartialDeriv_add_single_eventuallyEq hf β i] with x hxnhds hfx hadd hxsub
          rw [hadd]
          refine partialDeriv_eq_zero_of_nhds_coord_eq hfx.differentiableAt ?_
          filter_upwards [hxnhds] with y hy hcoord
          rw [hy fun j hj ↦ (hcoord j fun h ↦ him (h ▸ hj)).trans (hxsub j hj),
            hxnhds.self_of_nhds hxsub]) γ
  exact (hall α hsupp hα).self_of_nhds fun _ _ ↦ rfl

/-- **Hermes' weighted jet vanishing**: for a real-analytic filtration-adapted commutator frame `X`
generated by a real-analytic family `G` with positive nondecreasing weights `w` straightened along
nested coordinate subspaces `{x | ∀ j < m, x j = 0}`, every iterated bracket
`coordIteratedBracket G a l` has vanishing `α`-partial derivative of its `j`-th component at `0`
whenever `weightedDegree w α + (l.length + 1) < w j`. -/
theorem multiPartialDeriv_coordIteratedBracket_eq_zero {n : ℕ} {ι : Type*}
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (h0V : (0 : Fin n → ℝ) ∈ V)
    {X : Fin n → (Fin n → ℝ) → (Fin n → ℝ)} {G : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    {w : Fin n → ℕ}
    (hXan : ∀ m : Fin n, AnalyticOnNhd ℝ (X m) V)
    (hGan : ∀ a : ι, AnalyticAt ℝ (G a) 0)
    (hw1 : ∀ m : Fin n, 1 ≤ w m) (hwmono : Monotone w)
    (hXword : ∀ m : Fin n, ∃ (a : ι) (l : List ι),
      l.length + 1 = w m ∧ X m = coordIteratedBracket G a l)
    (hfil : ∀ (a : ι) (l : List ι),
      coordIteratedBracket G a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin n, w m ≤ l.length + 1 ∧ v = X m 0})
    (hstr : ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ V → (∀ j : Fin n, j < m → x j = 0) →
      X m x = Pi.single m 1)
    (a : ι) (l : List ι) (j : Fin n) (α : Fin n → ℕ)
    (hdeg : weightedDegree w α + (l.length + 1) < w j) :
    multiPartialDeriv α (fun x ↦ coordIteratedBracket G a l x j) 0 = 0 := by
  classical
  suffices ∀ d : ℕ, ∀ (α : Fin n → ℕ), weightedDegree w α = d →
      ∀ (a : ι) (l : List ι) (j : Fin n),
        weightedDegree w α + (l.length + 1) < w j →
        multiPartialDeriv α (fun x ↦ coordIteratedBracket G a l x j) 0 = 0 from
    this (weightedDegree w α) α rfl a l j hdeg
  intro d; induction d using Nat.strong_induction_on with
  | ind d ihd =>
    cases d with
    | zero =>
      intro α hα a l j hdeg
      have hα0 : α = 0 := (weightedDegree_eq_zero_iff hw1 α).mp hα
      subst hα0; rw [multiPartialDeriv_zero]
      have hsub : Submodule.span ℝ {v | ∃ m : Fin n, w m ≤ l.length + 1 ∧ v = X m 0} ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) := by
        refine Submodule.span_le.mpr ?_
        rintro v ⟨m, hwm, rfl⟩
        change X m 0 j = 0; rw [hstr m 0 h0V (fun _ _ ↦ rfl)]
        have hmj : j ≠ m := fun h ↦ by
          subst h; simp only [weightedDegree_zero, zero_add] at hdeg; omega
        simp [hmj]
      exact hsub (hfil a l)
    | succ d' =>
      suffices ∀ (k : ℕ) (α : Fin n → ℕ) (m : Fin n), m.val = k →
          weightedDegree w α = d' + 1 → 0 < α m → (∀ i : Fin n, i < m → α i = 0) →
          ∀ (a : ι) (l : List ι) (j : Fin n),
            weightedDegree w α + (l.length + 1) < w j →
            multiPartialDeriv α (fun x ↦ coordIteratedBracket G a l x j) 0 = 0 by
        intro α hα a l j hdeg
        have hne : ∃ k : ℕ, ∃ hk : k < n, 0 < α ⟨k, hk⟩ := by
          by_contra h; push Not at h
          have h0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (h i.val i.isLt)
          rw [h0, weightedDegree_zero] at hα; omega
        rcases Nat.find_spec hne with ⟨hk0, hpos0⟩
        exact this (Nat.find hne) α ⟨Nat.find hne, hk0⟩ rfl hα hpos0
          (fun i hi ↦ by by_contra h0; exact Nat.find_min hne hi ⟨i.isLt, Nat.pos_of_ne_zero h0⟩)
          a l j hdeg
      intro k; induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro α m hmval hα hαm hmin a l j hdeg
        let β : Fin n → ℕ := Function.update α m (α m - 1)
        have hαeq : α = β + Pi.single m 1 := funext fun i ↦ by
          by_cases hi : i = m
          · subst hi; simp only [β, Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
          · simp [β, hi]
        have hβsupp : ∀ i : Fin n, i < m → β i = 0 := fun i hi ↦ by
          simp [β, ne_of_lt hi, hmin i hi]
        have hβdeg : weightedDegree w β + w m = d' + 1 := by
          rw [← hα, hαeq, weightedDegree_add, weightedDegree_single, one_mul]
        have hβlt : weightedDegree w β < d' + 1 := by have := hw1 m; omega
        rcases hXword m with ⟨am, lm, hlm, hXm⟩
        set XJ := coordIteratedBracket G a l
        have hXman : AnalyticAt ℝ (X m) 0 := hXan m 0 h0V
        have hXJan : AnalyticAt ℝ XJ 0 := analyticAt_coordIteratedBracket hGan a l
        have hbr_zero : multiPartialDeriv β
            (fun x ↦ VectorField.lieBracket ℝ (X m) XJ x j) 0 = 0 := by
          rcases lieBracket_coordIteratedBracket_eventually_sum hGan lm am a l with
            ⟨L, hLlen, hLeq⟩
          have hcomp : (fun x ↦ VectorField.lieBracket ℝ (X m) XJ x j) =ᶠ[𝓝 0]
              fun x ↦ (L.map fun t ↦ t.1 • coordIteratedBracket G t.2.1 t.2.2 x).sum j := by
            rw [hXm]; exact hLeq.mono fun _ hx ↦ congrArg (fun v : Fin n → ℝ ↦ v j) hx
          rw [multiPartialDeriv_congr hcomp β]
          exact multiPartialDeriv_list_sum_eq_zero j L (fun t ↦ t.1)
            (fun t ↦ coordIteratedBracket G t.2.1 t.2.2) fun t ht ↦
              ⟨analyticAt_coordIteratedBracket hGan t.2.1 t.2.2,
                ihd (weightedDegree w β) hβlt β rfl t.2.1 t.2.2 j (by have := hLlen t ht; omega)⟩
        have hexp : (fun x ↦ VectorField.lieBracket ℝ (X m) XJ x j) =ᶠ[𝓝 0]
            fun x ↦ ∑ r : Fin n, (X m x r * partialDeriv r (fun y ↦ XJ y j) x -
              XJ x r * partialDeriv r (fun y ↦ X m y j) x) := by
          filter_upwards [hXman.eventually_analyticAt, hXJan.eventually_analyticAt] with x hx1 hx2
          exact lieBracket_coord_eq hx1.differentiableAt hx2.differentiableAt j
        rw [multiPartialDeriv_congr hexp β,
          multiPartialDeriv_sum_fun Finset.univ _ (fun r _ ↦
            (((analyticAt_vec_iff.mp hXman) r).fun_mul
              (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hXJan) j) r)).fun_sub
            (((analyticAt_vec_iff.mp hXJan) r).fun_mul
              (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hXman) j) r))) β] at hbr_zero
        have hsum_eval : ∀ r : Fin n,
            multiPartialDeriv β (fun x ↦
              X m x r * partialDeriv r (fun y ↦ XJ y j) x -
              XJ x r * partialDeriv r (fun y ↦ X m y j) x) 0 =
            if r = m then multiPartialDeriv α (fun y ↦ XJ y j) 0 else 0 := fun r ↦ by
          rw [multiPartialDeriv_sub_fun
            (((analyticAt_vec_iff.mp hXman) r).fun_mul
              (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hXJan) j) r))
            (((analyticAt_vec_iff.mp hXJan) r).fun_mul
              (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hXman) j) r)) β]
          have hP1 : multiPartialDeriv β
              (fun x ↦ X m x r * partialDeriv r (fun y ↦ XJ y j) x) 0 =
              if r = m then multiPartialDeriv α (fun y ↦ XJ y j) 0 else 0 := by
            rw [multiPartialDeriv_mul_of_left_vanish ((analyticAt_vec_iff.mp hXman) r)
              (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hXJan) j) r) β]
            · rw [hstr m 0 h0V (fun _ _ ↦ rfl), Pi.single_apply]
              split_ifs with hrm
              · subst hrm
                rw [one_mul, multiPartialDeriv_partialDeriv ((analyticAt_vec_iff.mp hXJan) j) β r,
                  ← hαeq]
              · rw [zero_mul]
            · intro γ hγ hγ0
              exact multiPartialDeriv_eq_zero_of_subspace_const hV h0V m
                ((analyticAt_vec_iff.mp hXman) r) (if r = m then 1 else 0)
                (fun x hxV hxsub ↦ by rw [hstr m x hxV hxsub, Pi.single_apply])
                (fun i hi ↦ Nat.eq_zero_of_le_zero ((hγ i).trans_eq (hβsupp i hi))) hγ0
          have hP2 : multiPartialDeriv β
              (fun x ↦ XJ x r * partialDeriv r (fun y ↦ X m y j) x) 0 = 0 := by
            refine multiPartialDeriv_mul_eq_zero_of_forall ((analyticAt_vec_iff.mp hXJan) r)
              (analyticAt_partialDeriv ((analyticAt_vec_iff.mp hXman) j) r) β fun γ hγ ↦ ?_
            rw [multiPartialDeriv_partialDeriv ((analyticAt_vec_iff.mp hXman) j) (β - γ) r]
            by_cases hrm : r < m
            · by_cases hlt : weightedDegree w γ + (l.length + 1) < w r
              · have hγle : weightedDegree w γ ≤ weightedDegree w β := by
                  rw [weightedDegree_def, weightedDegree_def]
                  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (w i) (hγ i)
                exact Or.inl (ihd (weightedDegree w γ) (lt_of_le_of_lt hγle hβlt) γ rfl a l r hlt)
              · right; push Not at hlt
                have hdeg_split : weightedDegree w (β - γ) + weightedDegree w γ =
                    weightedDegree w β := by
                  rw [← weightedDegree_add]; congr 1
                  exact funext fun i ↦ Nat.sub_add_cancel (hγ i)
                have hwr_le : w r ≤ w m := hwmono (le_of_lt hrm)
                have hdeg_new : weightedDegree w (β - γ + Pi.single r 1) + w m < w j := by
                  rw [weightedDegree_add, weightedDegree_single, one_mul]; omega
                have hdeg_le : weightedDegree w (β - γ + Pi.single r 1) ≤ d' + 1 := by
                  rw [weightedDegree_add, weightedDegree_single, one_mul]; omega
                rw [hXm]
                rcases lt_or_eq_of_le hdeg_le with hstrict | heq_d
                · exact ihd _ hstrict _ rfl am lm j (by omega)
                · exact ihk r.val (by omega) (β - γ + Pi.single r 1) r rfl heq_d (by simp)
                    (fun i hi ↦ by simp [ne_of_lt hi, hβsupp i (lt_trans hi hrm)]) am lm j
                    (by omega)
            · right
              exact multiPartialDeriv_eq_zero_of_subspace_const hV h0V m
                ((analyticAt_vec_iff.mp hXman) j) (if j = m then 1 else 0)
                (fun x hxV hxsub ↦ by rw [hstr m x hxV hxsub, Pi.single_apply])
                (fun i hi ↦ by simp [show i ≠ r from fun h ↦ hrm (h ▸ hi), hβsupp i hi])
                (fun h0 ↦ by have := congrFun h0 r; simp at this)
          rw [hP1, hP2, sub_zero]
        rw [Finset.sum_congr rfl fun r _ ↦ hsum_eval r] at hbr_zero
        simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hbr_zero

/-- **Raw Hermes normal form for arbitrary rank**: under the hypotheses of Hermes' weighted jet
vanishing theorem with `r ≤ n` generators `X (Fin.castLE hr k)`, the subtracted components
`ã_{k, j} x = X (Fin.castLE hr k) x j - (if j = Fin.castLE hr k then 1 else 0)` vanish on
`{x ∈ V | ∀ i < Fin.castLE hr k, x i = 0}` and decompose into `p̃_{k, j} + r̃_{k, j}` where
`p̃_{k, j} = 0` when `w j = 1`, `p̃_{k, j}` is `δ^w`-homogeneous of degree `w j - 1` vanishing on
`{x | ∀ i < Fin.castLE hr k, x i = 0}`, and `r̃_{k, j}` satisfies uniform weighted remainder bounds
on a closed homogeneous cube `weightedCube w ρ ⊆ V`. -/
theorem hermes_raw_normalForm {n r : ℕ} (hr : r ≤ n)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (h0V : (0 : Fin n → ℝ) ∈ V)
    {X : Fin n → (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℕ}
    (hXan : ∀ m : Fin n, AnalyticOnNhd ℝ (X m) V)
    (hw1 : ∀ m : Fin n, 1 ≤ w m) (hwmono : Monotone w)
    (hXword : ∀ m : Fin n, ∃ (a : Fin r) (l : List (Fin r)),
      l.length + 1 = w m ∧
      X m = coordIteratedBracket (fun k : Fin r ↦ X (Fin.castLE hr k)) a l)
    (hfil : ∀ (a : Fin r) (l : List (Fin r)),
      coordIteratedBracket (fun k : Fin r ↦ X (Fin.castLE hr k)) a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin n, w m ≤ l.length + 1 ∧ v = X m 0})
    (hstr : ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ V → (∀ j : Fin n, j < m → x j = 0) →
      X m x = Pi.single m 1) :
    let aTilde : Fin r → Fin n → (Fin n → ℝ) → ℝ :=
      fun k j x ↦ X (Fin.castLE hr k) x j - if j = Fin.castLE hr k then 1 else 0
    let pTilde : Fin r → Fin n → (Fin n → ℝ) → ℝ :=
      fun k j ↦ weightedTaylorPoly w (w j - 1) (aTilde k j)
    let rTilde : Fin r → Fin n → (Fin n → ℝ) → ℝ :=
      fun k j x ↦ aTilde k j x - pTilde k j x
    (∀ (k : Fin r) (j : Fin n) (x : Fin n → ℝ),
      x ∈ V → (∀ i : Fin n, i < Fin.castLE hr k → x i = 0) → aTilde k j x = 0) ∧
    (∀ (k : Fin r) (j : Fin n), w j = 1 → pTilde k j = 0) ∧
    (∀ (k : Fin r) (j : Fin n),
      IsWeightedHomogeneous w (w j - 1) (pTilde k j) ∧
      ∀ x : Fin n → ℝ, (∀ i : Fin n, i < Fin.castLE hr k → x i = 0) → pTilde k j x = 0) ∧
    ∃ ρ > 0, weightedCube w ρ ⊆ V ∧ ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ (k : Fin r) (j : Fin n), ∀ x ∈ weightedCube w ρ,
        |rTilde k j x| ≤ C₁ * weightedPseudoNorm w x ^ w j ∧
        ∀ i : Fin n, w i ≤ w j →
          |partialDeriv i (rTilde k j) x| ≤ C₂ * weightedPseudoNorm w x ^ (w j - w i) := by
  classical
  dsimp only
  let G : Fin r → (Fin n → ℝ) → (Fin n → ℝ) := fun k ↦ X (Fin.castLE hr k)
  have hGan : ∀ k : Fin r, AnalyticAt ℝ (G k) 0 := fun k ↦ hXan (Fin.castLE hr k) 0 h0V
  set aTilde : Fin r → Fin n → (Fin n → ℝ) → ℝ :=
    fun k j x ↦ X (Fin.castLE hr k) x j - if j = Fin.castLE hr k then 1 else 0
  set pTilde : Fin r → Fin n → (Fin n → ℝ) → ℝ :=
    fun k j ↦ weightedTaylorPoly w (w j - 1) (aTilde k j)
  set rTilde : Fin r → Fin n → (Fin n → ℝ) → ℝ :=
    fun k j x ↦ aTilde k j x - pTilde k j x
  have ha_zero : ∀ (k : Fin r) (j : Fin n) (x : Fin n → ℝ),
      x ∈ V → (∀ i : Fin n, i < Fin.castLE hr k → x i = 0) → aTilde k j x = 0 := by
    intro k j x hxV hxsub
    have hXk := hstr (Fin.castLE hr k) x hxV hxsub
    simp only [aTilde, hXk, Pi.single_apply, sub_self]
  have ha_an : ∀ (k : Fin r) (j : Fin n), AnalyticAt ℝ (aTilde k j) 0 := fun k j ↦
    ((analyticAt_vec_iff.mp (hGan k)) j).fun_sub analyticAt_const
  have ha_van : ∀ (k : Fin r) (j : Fin n) (α : Fin n → ℕ), weightedDegree w α < w j - 1 →
      multiPartialDeriv α (aTilde k j) 0 = 0 := fun k j α hα ↦ by
    by_cases hα0 : α = 0
    · subst hα0; rw [multiPartialDeriv_zero]; exact ha_zero k j 0 h0V (fun _ _ ↦ rfl)
    · rw [show aTilde k j = fun x ↦ G k x j - (if j = Fin.castLE hr k then 1 else 0) from rfl,
        multiPartialDeriv_sub_fun ((analyticAt_vec_iff.mp (hGan k)) j)
          analyticAt_const α, multiPartialDeriv_const _ hα0, sub_zero]
      have hvan := multiPartialDeriv_coordIteratedBracket_eq_zero hV h0V hXan hGan hw1 hwmono
        hXword hfil hstr k [] j α
        (by simp only [List.length_nil, zero_add]; have := hw1 j; omega)
      simpa only [coordIteratedBracket_nil] using hvan
  have hbounds_kj : ∀ (k : Fin r) (j : Fin n),
      IsWeightedHomogeneous w (w j - 1) (pTilde k j) ∧
      ∃ ρkj > 0, ∃ C₁kj > 0, ∃ C₂kj > 0, ∀ x ∈ weightedCube w ρkj,
        |rTilde k j x| ≤ C₁kj * weightedPseudoNorm w x ^ w j ∧
        ∀ i : Fin n, w i ≤ w j →
          |partialDeriv i (rTilde k j) x| ≤ C₂kj * weightedPseudoNorm w x ^ (w j - w i) :=
    fun k j ↦ by
      have hdecomp := exists_weightedTaylor_remainder_bounds hw1 (w j - 1) (ha_an k j)
        (ha_van k j)
      dsimp only at hdecomp
      have hsucc : w j - 1 + 1 = w j := Nat.sub_add_cancel (hw1 j)
      rcases hdecomp with ⟨hhom, _, _, ρkj, hρkj, C₁kj, hC₁kj, C₂kj, hC₂kj, hbj⟩
      exact ⟨hhom, ρkj, hρkj, C₁kj, hC₁kj, C₂kj, hC₂kj,
        fun x hx ↦ by simpa only [hsucc] using hbj x hx⟩
  have hset0 : multiIndexFinset w 0 = {0} := by
    ext α; rw [mem_multiIndexFinset hw1, weightedDegree_eq_zero_iff hw1, Finset.mem_singleton]
  have hp_w1 : ∀ (k : Fin r) (j : Fin n), w j = 1 → pTilde k j = 0 := fun k j hwj ↦
    funext fun x ↦ by
      simp only [pTilde, hwj, Nat.sub_self, weightedTaylorPoly_def, hset0, Finset.sum_singleton,
        multiPartialDeriv_zero, ha_zero k j 0 h0V (fun _ _ ↦ rfl), zero_div, zero_mul,
        Pi.zero_apply]
  have hp_van0 : ∀ (k : Fin r) (j : Fin n) (x : Fin n → ℝ),
      (∀ i : Fin n, i < Fin.castLE hr k → x i = 0) → pTilde k j x = 0 := by
    intro k j x hxsub
    rcases (hbounds_kj k j).2 with ⟨ρkj, hρkj, C₁kj, _, _, _, hbj⟩
    have hsucc : w j - 1 + 1 = w j := Nat.sub_add_cancel (hw1 j)
    have htend1 := tendsto_weightedDilation_eq_of_remainder_bound hw1 (hbounds_kj k j).1
      (weightedCube_mem_nhds_zero hw1 hρkj)
      (fun y _ ↦ (add_sub_cancel (pTilde k j y) (aTilde k j y)).symm)
      (fun y hy ↦ by simpa only [hsucc] using (hbj y hy).1) x
    have htend2 : Tendsto (fun t : ℝ ↦ t⁻¹ ^ (w j - 1) * aTilde k j (weightedDilation w t x))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [((tendsto_weightedDilation_zero hw1 x).mono_left
        nhdsWithin_le_nhds).eventually (hV.mem_nhds h0V)] with t htV
      rw [ha_zero k j _ htV (fun i hi ↦ by rw [weightedDilation_apply, hxsub i hi, mul_zero]),
        mul_zero]
    exact tendsto_nhds_unique htend1 htend2
  rcases exists_weightedCube_subset hw1 (hV.mem_nhds h0V) with ⟨ρV, hρV, hcubeV⟩
  choose ρkj hρkj C₁kj _ C₂kj _ hbj using fun p : Fin r × Fin n ↦ (hbounds_kj p.1 p.2).2
  let sρ : Finset ℝ := insert ρV (Finset.univ.image ρkj)
  let sC₁ : Finset ℝ := insert 1 (Finset.univ.image C₁kj)
  let sC₂ : Finset ℝ := insert 1 (Finset.univ.image C₂kj)
  let ρ : ℝ := sρ.inf' (Finset.insert_nonempty _ _) id
  let C₁ : ℝ := sC₁.sup' (Finset.insert_nonempty _ _) id
  let C₂ : ℝ := sC₂.sup' (Finset.insert_nonempty _ _) id
  have hρ : 0 < ρ := (Finset.lt_inf'_iff (Finset.insert_nonempty _ _)).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hρV
    · rcases Finset.mem_image.mp hy' with ⟨p, _, rfl⟩; exact hρkj p
  have hρleV : ρ ≤ ρV := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le one_pos (Finset.le_sup' id (Finset.mem_insert_self _ _))
  have hC₂ : 0 < C₂ := lt_of_lt_of_le one_pos (Finset.le_sup' id (Finset.mem_insert_self _ _))
  refine ⟨ha_zero, hp_w1, fun k j ↦ ⟨(hbounds_kj k j).1, hp_van0 k j⟩,
    ρ, hρ, (weightedCube_mono hρleV).trans hcubeV, C₁, hC₁, C₂, hC₂, fun k j x hx ↦ ?_⟩
  have hρlekj : ρ ≤ ρkj (k, j) := Finset.inf'_le id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j))))
  have hC₁le : C₁kj (k, j) ≤ C₁ := Finset.le_sup' id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j))))
  have hC₂le : C₂kj (k, j) ≤ C₂ := Finset.le_sup' id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (k, j))))
  have hxj := hbj (k, j) x (weightedCube_mono hρlekj hx)
  exact ⟨le_trans hxj.1 (mul_le_mul_of_nonneg_right hC₁le
      (pow_nonneg (weightedPseudoNorm_nonneg w x) _)),
    fun i hwi ↦ le_trans (hxj.2 i hwi) (mul_le_mul_of_nonneg_right hC₂le
      (pow_nonneg (weightedPseudoNorm_nonneg w x) _))⟩

-- Non-vacuity witness: rank-3 step-2 frame on `ℝ⁴` with `w = ![1, 1, 1, 2]`.
example :
    ∃ (X : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ)) (w : Fin 4 → ℕ),
      (∀ m : Fin 4, AnalyticOnNhd ℝ (X m) Set.univ) ∧
      (∀ m : Fin 4, 1 ≤ w m) ∧ Monotone w ∧
      (∀ m : Fin 4, ∃ (a : Fin 3) (l : List (Fin 3)),
        l.length + 1 = w m ∧
        X m = coordIteratedBracket (fun k : Fin 3 ↦ X (Fin.castLE (by omega) k)) a l) ∧
      (∀ (a : Fin 3) (l : List (Fin 3)),
        coordIteratedBracket (fun k : Fin 3 ↦ X (Fin.castLE (by omega) k)) a l 0 ∈
          Submodule.span ℝ {v | ∃ m : Fin 4, w m ≤ l.length + 1 ∧ v = X m 0}) ∧
      (∀ (m : Fin 4) (x : Fin 4 → ℝ), x ∈ (Set.univ : Set (Fin 4 → ℝ)) →
        (∀ j : Fin 4, j < m → x j = 0) → X m x = Pi.single m 1) ∧
      multiPartialDeriv 0
        (fun x ↦ coordIteratedBracket (fun k : Fin 3 ↦ X (Fin.castLE (by omega) k)) 2 [] x 3)
        0 = 0 := by
  let X : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := ![
    fun _ ↦ Pi.single 0 1,
    fun _ ↦ Pi.single 1 1,
    fun x ↦ Pi.single 2 1 + x 0 • Pi.single 3 1,
    fun _ ↦ Pi.single 3 1]
  let w : Fin 4 → ℕ := ![1, 1, 1, 2]
  let G : Fin 3 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun k ↦ X (Fin.castLE (by omega) k)
  have hXan : ∀ m : Fin 4, AnalyticOnNhd ℝ (X m) Set.univ := fun m x _ ↦ by
    fin_cases m
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const.fun_add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).analyticAt x).smul
          analyticAt_const)
    · exact analyticAt_const
  have hw1 : ∀ m : Fin 4, 1 ≤ w m := fun m ↦ by fin_cases m <;> decide
  have hwmono : Monotone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [w]
  have hbr02 : VectorField.lieBracket ℝ (G 0) (G 2) = X 3 := funext fun x ↦ by
    let p₀ : (Fin 4 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    have hG2_eq : G 2 = (fun _ : Fin 4 → ℝ ↦ (Pi.single 2 1 : Fin 4 → ℝ)) +
        (fun y : Fin 4 → ℝ ↦ p₀ y • (Pi.single 3 1 : Fin 4 → ℝ)) := by
      funext y; simp [G, X, p₀]
    have hG2d : HasFDerivAt (G 2) (p₀.smulRight (Pi.single 3 1 : Fin 4 → ℝ)) x := by
      rw [hG2_eq]
      simpa only [zero_add] using (hasFDerivAt_const (Pi.single 2 1 : Fin 4 → ℝ) x).add
        (p₀.hasFDerivAt.smul_const (Pi.single 3 1 : Fin 4 → ℝ))
    have hG0d : HasFDerivAt (G 0) (0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) x :=
      hasFDerivAt_const (Pi.single 0 1 : Fin 4 → ℝ) x
    rw [VectorField.lieBracket, hG2d.fderiv, hG0d.fderiv]
    ext k; fin_cases k <;> simp [G, X, p₀]
  have hXword : ∀ m : Fin 4, ∃ (a : Fin 3) (l : List (Fin 3)),
      l.length + 1 = w m ∧ X m = coordIteratedBracket G a l := fun m ↦ by
    fin_cases m
    · exact ⟨0, [], rfl, rfl⟩
    · exact ⟨1, [], rfl, rfl⟩
    · exact ⟨2, [], rfl, rfl⟩
    · exact ⟨0, [2], rfl, hbr02.symm⟩
  have hstr : ∀ (m : Fin 4) (x : Fin 4 → ℝ), x ∈ (Set.univ : Set (Fin 4 → ℝ)) →
      (∀ j : Fin 4, j < m → x j = 0) → X m x = Pi.single m 1 := fun m x _ hx ↦ by
    fin_cases m
    · rfl
    · rfl
    · simp [X, hx 0 (by decide)]
    · rfl
  have hfil : ∀ (a : Fin 3) (l : List (Fin 3)),
      coordIteratedBracket G a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin 4, w m ≤ l.length + 1 ∧ v = X m 0} := by
    intro a l
    cases l with
    | nil =>
      refine Submodule.subset_span ⟨Fin.castLE (by omega) a, ?_, rfl⟩
      fin_cases a <;> decide
    | cons b t =>
      have hX0val : ∀ m : Fin 4, X m 0 = Pi.single m 1 := fun m ↦
        hstr m 0 (Set.mem_univ _) (fun _ _ ↦ rfl)
      have hspan_top : Submodule.span ℝ
          {v | ∃ m : Fin 4, w m ≤ (b :: t).length + 1 ∧ v = X m 0} = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = ∑ m : Fin 4, v m • X m 0 := by
          ext k; simp [hX0val, Pi.single_apply]
        rw [hv]
        exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨m, by fin_cases m <;> simp [w], rfl⟩)
      rw [hspan_top]; trivial
  have hvan := multiPartialDeriv_coordIteratedBracket_eq_zero isOpen_univ (Set.mem_univ 0) hXan
    (fun k ↦ hXan (Fin.castLE (by omega) k) 0 (Set.mem_univ 0)) hw1 hwmono hXword hfil hstr
    2 [] 3 0 (by simp [w])
  have _hraw := hermes_raw_normalForm (by omega : 3 ≤ 4) isOpen_univ (Set.mem_univ 0) hXan
    hw1 hwmono hXword hfil hstr
  exact ⟨X, w, hXan, hw1, hwmono, hXword, hfil, hstr, hvan⟩

end HermesJetVanishing

end PaperLib.Geometry.SubRiemannian
