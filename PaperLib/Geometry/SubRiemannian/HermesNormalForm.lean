/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SubRiemannian.HermesJetVanishing

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Sheared Rank-Two Triangular Normal Form and Leading Polynomial Independence

This module constructs the sheared rank-two triangular normal form
`PaperLib.Geometry.SubRiemannian.hermes_sheared_normalForm` for real-analytic filtration-adapted
commutator frames on `Fin n → ℝ`, establishes `ℝ`-linear independence of the planar leading
homogeneous polynomials `PaperLib.Geometry.SubRiemannian.linearIndependent_hermes_leadingPolys`, and
exhibits the planar Euclidean group proposition
`PaperLib.Geometry.SubRiemannian.se2_raw_vs_sheared` contrasting `cos(x₀) ∂₁ + sin(x₀) ∂₂` with
`∂₁ + tan(x₀) ∂₂`, all unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Geometry.SubRiemannian.hermes_sheared_normalForm`: sheared generator
  `Y₂ = ∂₁ + ∑_{j ≥ 2} a_j ∂_j` preserving `span {X 0, X 1}` with `p_j = p̃_j` and uniform
  remainder bounds on `Manifold.weightedCube w ρ'`.
* `PaperLib.Geometry.SubRiemannian.linearIndependent_hermes_leadingPolys`: `ℝ`-linear independence
  of the `n - 2` leading homogeneous polynomials `p_j` (`j ≥ 2`) when `a_j` depends only on
  `(x 0, x 1)`.
* `PaperLib.Geometry.SubRiemannian.se2_raw_vs_sheared`: `SE(2)` proposition contrasting
  `cos(x₀) ∂₁ + sin(x₀) ∂₂` with `∂₁ + tan(x₀) ∂₂`.

## References

* H. Hermes, *Nilpotent and high-order approximations of vector field systems*, SIAM Rev. **33**
  (1991), no. 2, 238–264, DOI 10.1137/1033050.
* A. Bellaïche, *The tangent space in sub-Riemannian geometry*, in *Sub-Riemannian Geometry*,
  Progr. Math. **144**, Birkhäuser, Basel, 1996, 1–78, DOI 10.1007/978-3-0348-9210-0_1.
* A. A. Agrachev and Yu. L. Sachkov, *Control Theory from the Geometric Viewpoint*, Encyclopaedia
  Math. Sci. **87**, Springer, Berlin, 2004, DOI 10.1007/978-3-662-06404-7.

## Tags

sub-Riemannian geometry, Hermes normal form, nilpotent approximation, iterated Lie brackets,
weighted Taylor polynomial
-/

public section

open Set Filter Manifold
open scoped Topology ContDiff

namespace PaperLib.Geometry.SubRiemannian

section HermesNormalForm

private lemma analyticAt_vec_iff {n : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} :
    AnalyticAt ℝ V x ↔ ∀ j : Fin n, AnalyticAt ℝ (fun y ↦ V y j) x := by
  refine ⟨fun h j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt
    _).comp h, fun h ↦ ?_⟩
  rw [show V = fun y ↦ ∑ j : Fin n, V y j • Pi.single j (1 : ℝ) from funext fun y ↦ by
    ext k; simp [Pi.single_apply]]
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (h j).smul analyticAt_const

private lemma analyticAt_fderiv_apply {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    {V : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hg : AnalyticAt ℝ g x) (hV : AnalyticAt ℝ V x) :
    AnalyticAt ℝ (fun y ↦ fderiv ℝ g y (V y)) x := by
  rw [show (fun y ↦ fderiv ℝ g y (V y)) = fun y ↦ ∑ r : Fin n, V y r * partialDeriv r g y from
    funext fun y ↦ fderiv_apply_eq_sum_partialDeriv g y (V y)]
  exact Finset.analyticAt_fun_sum Finset.univ fun r _ ↦
    ((analyticAt_vec_iff.mp hV) r).fun_mul (analyticAt_partialDeriv hg r)

private lemma one_le_of_weights {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℕ}
    (hw0 : w ⟨0, by omega⟩ = 1) (hw1_val : w ⟨1, by omega⟩ = 1)
    (hwge2 : ∀ m : Fin n, 2 ≤ m.val → 2 ≤ w m) (m : Fin n) : 1 ≤ w m := by
  by_cases h0 : m.val = 0
  · rw [(Fin.ext h0 : m = ⟨0, by omega⟩), hw0]
  · by_cases h1 : m.val = 1
    · rw [(Fin.ext h1 : m = ⟨1, by omega⟩), hw1_val]
    · exact le_trans (by norm_num) (hwge2 m (by omega))

private lemma sum_ge_two_smul_single_apply {n : ℕ} (f : Fin n → ℝ) (k : Fin n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), f j • Pi.single j (1 : ℝ)) k =
      if 2 ≤ k.val then f k else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hk : 2 ≤ k.val
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) h)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      simp [show k ≠ j from fun h ↦ hk (h ▸ (Finset.mem_filter.mp hj).2)]]
    simp [hk]

private lemma sheared_jet_eq {n : ℕ} (hn : 3 ≤ n) {V : Set (Fin n → ℝ)}
    (hV : IsOpen V) (h0V : (0 : Fin n → ℝ) ∈ V)
    {X : Fin n → (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℕ}
    (hXan : ∀ m : Fin n, AnalyticOnNhd ℝ (X m) V) (hw1 : ∀ m : Fin n, 1 ≤ w m)
    (hwge2 : ∀ m : Fin n, 2 ≤ m.val → 2 ≤ w m) (hwmono : Monotone w)
    (hXword : ∀ m : Fin n, ∃ (a : Fin 2) (l : List (Fin 2)),
      l.length + 1 = w m ∧
        X m = coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l)
    (hfil : ∀ (a : Fin 2) (l : List (Fin 2)),
      coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin n, w m ≤ l.length + 1 ∧ v = X m 0})
    (hstr : ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ V → (∀ j : Fin n, j < m → x j = 0) →
      X m x = Pi.single m 1) (j : Fin n) (hj : 2 ≤ j.val) :
    let i₁ : Fin n := ⟨1, by omega⟩
    let aTilde : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ X i₁ x k - if k = i₁ then 1 else 0
    let a : (Fin n → ℝ) → ℝ := fun x ↦ aTilde j x / (1 + aTilde i₁ x)
    (∀ γ : Fin n → ℕ, weightedDegree w γ < w j - 1 → multiPartialDeriv γ (aTilde j) 0 = 0) ∧
    (∀ α : Fin n → ℕ, weightedDegree w α ≤ w j - 1 →
      multiPartialDeriv α a 0 = multiPartialDeriv α (aTilde j) 0) := by
  dsimp only; set i₁ : Fin n := ⟨1, by omega⟩
  set aTilde : Fin n → (Fin n → ℝ) → ℝ := fun k x ↦ X i₁ x k - if k = i₁ then 1 else 0
  set a : (Fin n → ℝ) → ℝ := fun x ↦ aTilde j x / (1 + aTilde i₁ x)
  have haT0 : ∀ k : Fin n, aTilde k 0 = 0 := fun k ↦ by
    simp [aTilde, hstr i₁ 0 h0V (fun _ _ ↦ rfl), Pi.single_apply]
  have haT_an : ∀ k : Fin n, AnalyticAt ℝ (aTilde k) 0 := fun k ↦
    ((analyticAt_vec_iff.mp (hXan i₁ 0 h0V)) k).fun_sub analyticAt_const
  have h1aT_an : AnalyticOnNhd ℝ (fun x ↦ 1 + aTilde i₁ x) V := fun x hx ↦
    analyticAt_const.fun_add (((analyticAt_vec_iff.mp (hXan i₁ x hx)) i₁).fun_sub analyticAt_const)
  have hpos0 : (0 : ℝ) < 1 + aTilde i₁ 0 := by rw [haT0 i₁]; norm_num
  have hUopen : IsOpen (V ∩ {x | 0 < 1 + aTilde i₁ x}) :=
    h1aT_an.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  have haT_van : ∀ γ : Fin n → ℕ, weightedDegree w γ < w j - 1 →
      multiPartialDeriv γ (aTilde j) 0 = 0 := fun γ hγ ↦ by
    by_cases hγ0 : γ = 0
    · subst hγ0; rw [multiPartialDeriv_zero]; exact haT0 j
    · rw [show aTilde j = fun x ↦ X i₁ x j - (if j = i₁ then 1 else 0) from rfl,
        multiPartialDeriv_sub_fun ((analyticAt_vec_iff.mp (hXan i₁ 0 h0V)) j)
          analyticAt_const γ, multiPartialDeriv_const _ hγ0, sub_zero]
      have hvan := multiPartialDeriv_coordIteratedBracket_eq_zero hV h0V hXan
        (fun k ↦ hXan (Fin.castLE (by omega) k) 0 h0V) hw1 hwmono hXword hfil hstr
        1 [] j γ (by simp; have := hwge2 j hj; omega)
      rwa [coordIteratedBracket_nil,
        show Fin.castLE (by omega : 2 ≤ n) 1 = i₁ from rfl] at hvan
  refine ⟨haT_van, fun α hα ↦ ?_⟩
  have hdiff_ev : (fun x ↦ a x - aTilde j x) =ᶠ[𝓝 0]
      fun x ↦ aTilde j x * (-aTilde i₁ x / (1 + aTilde i₁ x)) := by
    filter_upwards [hUopen.mem_nhds ⟨h0V, hpos0⟩] with x hx
    have hpos : 1 + aTilde i₁ x ≠ 0 := hx.2.ne'
    simp only [a]; field_simp [hpos]; ring
  have hg_an : AnalyticAt ℝ (fun x ↦ -aTilde i₁ x / (1 + aTilde i₁ x)) 0 :=
    (haT_an i₁).neg.fun_div (h1aT_an 0 h0V) hpos0.ne'
  have hsub0 : multiPartialDeriv α (fun x ↦ a x - aTilde j x) 0 = 0 := by
    rw [multiPartialDeriv_congr hdiff_ev α]
    refine multiPartialDeriv_mul_eq_zero_of_forall (haT_an j) hg_an α fun γ hγ ↦ ?_
    by_cases hγ_eq : γ = α
    · right; subst hγ_eq
      rw [show γ - γ = (0 : Fin n → ℕ) from funext fun _ ↦ Nat.sub_self _,
        multiPartialDeriv_zero, haT0 i₁, neg_zero, zero_div]
    · left
      have hsub_ne : α - γ ≠ 0 := fun h0 ↦ hγ_eq (funext fun i ↦ by
        have h1 : α i - γ i = 0 := congrFun h0 i
        have h2 : γ i ≤ α i := hγ i
        omega)
      have hpos : 0 < weightedDegree w (α - γ) :=
        Nat.pos_of_ne_zero (mt (weightedDegree_eq_zero_iff hw1 _).mp hsub_ne)
      have hadd : weightedDegree w (α - γ) + weightedDegree w γ = weightedDegree w α := by
        rw [← weightedDegree_add]; exact congrArg _ (funext fun i ↦ Nat.sub_add_cancel (hγ i))
      exact haT_van γ (by omega)
  rw [multiPartialDeriv_sub_fun ((haT_an j).fun_div (h1aT_an 0 h0V) hpos0.ne') (haT_an j) α]
    at hsub0
  linarith

/-- **Sheared rank-two triangular normal form**: on the open neighborhood
`U = {x ∈ V | 0 < 1 + ã₁ x}` of `0`, the sheared vector field
`Y₂ x = (1 + ã₁ x)⁻¹ • (X 1 x - ã₀ x • X 0 x)` equals `∂₁ + ∑_{j ≥ 2} a_j ∂_j` with
`a_j = ã_j / (1 + ã₁)`, preserves the rank-two span `span {X 0 x, Y₂ x} = span {X 0 x, X 1 x}`,
and each `a_j` (`j ≥ 2`) shares the exact same `δ^w`-homogeneous leading polynomial `p_j = p̃_j`
with weighted remainder estimates on a homogeneous cube `weightedCube w ρ' ⊆ U`. -/
theorem hermes_sheared_normalForm {n : ℕ} (hn : 3 ≤ n)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (h0V : (0 : Fin n → ℝ) ∈ V)
    {X : Fin n → (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℕ}
    (hXan : ∀ m : Fin n, AnalyticOnNhd ℝ (X m) V)
    (hw0 : w ⟨0, by omega⟩ = 1) (hw1_val : w ⟨1, by omega⟩ = 1)
    (hwge2 : ∀ m : Fin n, 2 ≤ m.val → 2 ≤ w m) (hwmono : Monotone w)
    (hXword : ∀ m : Fin n, ∃ (a : Fin 2) (l : List (Fin 2)),
      l.length + 1 = w m ∧
        X m = coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l)
    (hfil : ∀ (a : Fin 2) (l : List (Fin 2)),
      coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin n, w m ≤ l.length + 1 ∧ v = X m 0})
    (hstr : ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ V → (∀ j : Fin n, j < m → x j = 0) →
      X m x = Pi.single m 1) :
    let aTilde : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦
      X ⟨1, by omega⟩ x j - if j = ⟨1, by omega⟩ then 1 else 0
    let Y₂ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦
      (1 + aTilde ⟨1, by omega⟩ x)⁻¹ •
        (X ⟨1, by omega⟩ x - aTilde ⟨0, by omega⟩ x • X ⟨0, by omega⟩ x)
    let a : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ aTilde j x / (1 + aTilde ⟨1, by omega⟩ x)
    let p : Fin n → (Fin n → ℝ) → ℝ := fun j ↦ weightedTaylorPoly w (w j - 1) (aTilde j)
    let r : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ a j x - p j x
    let U : Set (Fin n → ℝ) := {x ∈ V | 0 < 1 + aTilde ⟨1, by omega⟩ x}
    IsOpen U ∧ (0 : Fin n → ℝ) ∈ U ∧ U ⊆ V ∧
      (∀ x ∈ U, 0 < 1 + aTilde ⟨1, by omega⟩ x) ∧
      AnalyticOnNhd ℝ Y₂ U ∧
      (∀ x ∈ U, Y₂ x = Pi.single ⟨1, by omega⟩ 1 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), a j x • Pi.single j 1) ∧
      (∀ x ∈ U, Submodule.span ℝ ({X ⟨0, by omega⟩ x, Y₂ x} : Set (Fin n → ℝ)) =
        Submodule.span ℝ ({X ⟨0, by omega⟩ x, X ⟨1, by omega⟩ x} : Set (Fin n → ℝ))) ∧
      (∀ j : Fin n, 2 ≤ j.val →
        weightedTaylorPoly w (w j - 1) (a j) = p j ∧
        IsWeightedHomogeneous w (w j - 1) (p j) ∧
        ∀ x : Fin n → ℝ, x ⟨0, by omega⟩ = 0 → p j x = 0) ∧
      ∃ ρ' > 0, weightedCube w ρ' ⊆ U ∧ ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ j : Fin n, 2 ≤ j.val → ∀ x ∈ weightedCube w ρ',
          |r j x| ≤ C₁ * weightedPseudoNorm w x ^ w j ∧
          ∀ i : Fin n, w i ≤ w j →
            |partialDeriv i (r j) x| ≤ C₂ * weightedPseudoNorm w x ^ (w j - w i) := by
  classical
  dsimp only
  have hw1 : ∀ m : Fin n, 1 ≤ w m := one_le_of_weights hn hw0 hw1_val hwge2
  set i₀ : Fin n := ⟨0, by omega⟩; set i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  set aTilde : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ X i₁ x j - if j = i₁ then 1 else 0
  set Y₂ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦
    (1 + aTilde i₁ x)⁻¹ • (X i₁ x - aTilde i₀ x • X i₀ x)
  set a : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ aTilde j x / (1 + aTilde i₁ x)
  set p : Fin n → (Fin n → ℝ) → ℝ := fun j ↦ weightedTaylorPoly w (w j - 1) (aTilde j)
  set r : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ a j x - p j x
  have hraw := hermes_raw_normalForm (r := 2) (by omega) hV h0V hXan hw1 hwmono hXword hfil hstr
  dsimp only at hraw; rcases hraw with ⟨haT_zero_raw, _, hp_props_raw, _⟩
  have hX0 : ∀ x ∈ V, X i₀ x = Pi.single i₀ 1 := fun x hxV ↦
    hstr i₀ x hxV fun j hj ↦ absurd hj (not_lt.mpr (Nat.zero_le j.val))
  have haT_zero : ∀ j x, x ∈ V → x i₀ = 0 → aTilde j x = 0 := fun j x hxV hx0 ↦
    haT_zero_raw ⟨1, by omega⟩ j x hxV fun i hi ↦
      (Fin.ext (Nat.lt_one_iff.mp hi) : i = i₀) ▸ hx0
  have hp_props : ∀ j : Fin n, IsWeightedHomogeneous w (w j - 1) (p j) ∧
      ∀ x : Fin n → ℝ, x i₀ = 0 → p j x = 0 := fun j ↦
    ⟨(hp_props_raw ⟨1, by omega⟩ j).1, fun x hx0 ↦
      (hp_props_raw ⟨1, by omega⟩ j).2 x fun i hi ↦
        (Fin.ext (Nat.lt_one_iff.mp hi) : i = i₀) ▸ hx0⟩
  -- Step 1: Construct `U` and verify analyticity and triangular coordinate expansion of `Y₂`.
  let U : Set (Fin n → ℝ) := V ∩ {x | 0 < 1 + aTilde i₁ x}
  have h1aT_an : AnalyticOnNhd ℝ (fun x ↦ 1 + aTilde i₁ x) V := fun x hx ↦
    analyticAt_const.fun_add (((analyticAt_vec_iff.mp (hXan i₁ x hx)) i₁).fun_sub analyticAt_const)
  have hUopen : IsOpen U := h1aT_an.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  have h0U : (0 : Fin n → ℝ) ∈ U := ⟨h0V, by
    change 0 < 1 + aTilde i₁ 0; rw [haT_zero i₁ 0 h0V rfl]; norm_num⟩
  have hUsub : U ⊆ V := Set.inter_subset_left
  have hUpos : ∀ x ∈ U, 0 < 1 + aTilde i₁ x := fun _ hx ↦ hx.2
  have hY₂an : AnalyticOnNhd ℝ Y₂ U := fun x hx ↦
    ((h1aT_an x (hUsub hx)).inv (hUpos x hx).ne').fun_smul ((hXan i₁ x (hUsub hx)).fun_sub
      ((((analyticAt_vec_iff.mp (hXan i₁ x (hUsub hx))) i₀).fun_sub analyticAt_const).fun_smul
        (hXan i₀ x (hUsub hx))))
  have hY₂form : ∀ x ∈ U, Y₂ x = Pi.single i₁ 1 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), a j x • Pi.single j 1 := by
    intro x hx; have hpos : 1 + aTilde i₁ x ≠ 0 := (hUpos x hx).ne'
    have h1aT_eq : 1 + aTilde i₁ x = X i₁ x i₁ := by simp [aTilde]
    ext k
    rw [Pi.add_apply, sum_ge_two_smul_single_apply]
    simp only [Y₂, a, hX0 x (hUsub hx), Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk2 : 2 ≤ k.val
    · have hne0 : k ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this; omega
      have hne1 : k ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
      simp [aTilde, hk2, hne0, hne1, div_eq_inv_mul]
    · simp only [hk2, ↓reduceIte, add_zero]
      by_cases hk0 : k.val = 0
      · rw [(Fin.ext hk0 : k = i₀)]; simp [aTilde, hi01]
      · rw [(Fin.ext (by dsimp [i₁]; omega) : k = i₁)]
        simp [Ne.symm hi01, ← h1aT_eq, inv_mul_cancel₀ hpos]
  -- Step 2: Check span preservation for `{X 0, Y₂}` and `{X 0, X 1}`.
  have hspan : ∀ x ∈ U, Submodule.span ℝ ({X i₀ x, Y₂ x} : Set (Fin n → ℝ)) =
      Submodule.span ℝ ({X i₀ x, X i₁ x} : Set (Fin n → ℝ)) := fun x hx ↦ by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro v (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))))
    · rintro v (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [show X i₁ x = (1 + aTilde i₁ x) • Y₂ x + aTilde i₀ x • X i₀ x by
          simp only [Y₂, smul_smul, mul_inv_cancel₀ (hUpos x hx).ne', one_smul, sub_add_cancel]]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  -- Step 3: Transfer raw jet vanishing to `a j` and assemble uniform remainder bounds on a cube.
  have hjet := sheared_jet_eq hn hV h0V hXan hw1 hwge2 hwmono hXword hfil hstr
  have hpoly_eq : ∀ j : Fin n, 2 ≤ j.val → weightedTaylorPoly w (w j - 1) (a j) = p j :=
    fun j hj ↦ funext fun x ↦ by
      dsimp only [p, a, aTilde, i₁]; rw [weightedTaylorPoly_def, weightedTaylorPoly_def]
      exact Finset.sum_congr rfl fun α hα ↦ by
        rw [(hjet j hj).2 α (le_of_eq ((mem_multiIndexFinset hw1).mp hα))]
  have hbounds_j : ∀ j : Fin n, ∃ ρj > 0, ∃ C₁j > 0, ∃ C₂j > 0, 2 ≤ j.val →
      ∀ x ∈ weightedCube w ρj,
        |r j x| ≤ C₁j * weightedPseudoNorm w x ^ w j ∧
        ∀ i : Fin n, w i ≤ w j →
          |partialDeriv i (r j) x| ≤ C₂j * weightedPseudoNorm w x ^ (w j - w i) := fun j ↦ by
    by_cases hj : 2 ≤ j.val
    · have ha_an : AnalyticAt ℝ (a j) 0 :=
        (((analyticAt_vec_iff.mp (hXan i₁ 0 h0V)) j).fun_sub analyticAt_const).fun_div
          (h1aT_an 0 h0V) (hUpos 0 h0U).ne'
      have hdec := exists_weightedTaylor_remainder_bounds hw1 (w j - 1) ha_an fun α hα ↦ by
        rw [(hjet j hj).2 α (le_of_lt hα)]; exact (hjet j hj).1 α hα
      dsimp only at hdec; rcases hdec with ⟨_, _, _, ρj, hρj, C₁j, hC₁j, C₂j, hC₂j, hbj⟩
      have hsucc : w j - 1 + 1 = w j := Nat.sub_add_cancel (hw1 j)
      exact ⟨ρj, hρj, C₁j, hC₁j, C₂j, hC₂j, fun _ x hx ↦ by
        simpa only [r, hpoly_eq j hj, hsucc] using hbj x hx⟩
    · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun h ↦ absurd h hj⟩
  rcases exists_weightedCube_subset hw1 (hUopen.mem_nhds h0U) with ⟨ρU, hρU, hcubeU⟩
  choose ρj hρj C₁j _ C₂j _ hbj using hbounds_j
  let sρ : Finset ℝ := insert ρU (Finset.univ.image ρj)
  let sC₁ : Finset ℝ := insert 1 (Finset.univ.image C₁j)
  let sC₂ : Finset ℝ := insert 1 (Finset.univ.image C₂j)
  have hρ' : 0 < sρ.min' (Finset.insert_nonempty _ _) := (Finset.lt_min'_iff sρ _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hρU
    · rcases Finset.mem_image.mp hy' with ⟨j, _, rfl⟩; exact hρj j
  refine ⟨hUopen, h0U, hUsub, hUpos, hY₂an, hY₂form, hspan,
    fun j hj ↦ ⟨hpoly_eq j hj, (hp_props j).1, (hp_props j).2⟩,
    sρ.min' (Finset.insert_nonempty _ _), hρ',
    (weightedCube_mono (Finset.min'_le sρ ρU (Finset.mem_insert_self _ _))).trans hcubeU,
    sC₁.max' (Finset.insert_nonempty _ _),
    lt_of_lt_of_le one_pos (Finset.le_max' sC₁ 1 (Finset.mem_insert_self _ _)),
    sC₂.max' (Finset.insert_nonempty _ _),
    lt_of_lt_of_le one_pos (Finset.le_max' sC₂ 1 (Finset.mem_insert_self _ _)), fun j hj x hx ↦ ?_⟩
  have hxj := hbj j hj x (weightedCube_mono (Finset.min'_le sρ (ρj j)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) hx)
  exact ⟨hxj.1.trans (mul_le_mul_of_nonneg_right (Finset.le_max' sC₁ (C₁j j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      (pow_nonneg (weightedPseudoNorm_nonneg w x) _)),
    fun i hwi ↦ (hxj.2 i hwi).trans (mul_le_mul_of_nonneg_right (Finset.le_max' sC₂ (C₂j j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      (pow_nonneg (weightedPseudoNorm_nonneg w x) _))⟩

private lemma planar_vertical_partialDeriv_zero {n : ℕ} (hn : 2 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {f : (Fin n → ℝ) → ℝ} (hfan : AnalyticOnNhd ℝ f U)
    (hdep : ∀ x y : Fin n → ℝ, x ∈ U → y ∈ U →
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ → x ⟨1, by omega⟩ = y ⟨1, by omega⟩ → f x = f y)
    {k : Fin n} (hk : 2 ≤ k.val) {x : Fin n → ℝ} (hx : x ∈ U) : partialDeriv k f x = 0 := by
  refine partialDeriv_eq_zero_of_nhds_coord_eq (hfan x hx).differentiableAt ?_
  filter_upwards [hU.mem_nhds hx] with y hy hyc
  exact hdep y x hy hx
    (hyc ⟨0, by omega⟩ fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (hyc ⟨1, by omega⟩ fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)

private lemma planar_multiPartialDeriv {n : ℕ} (hn : 2 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {f : (Fin n → ℝ) → ℝ} (hfan : AnalyticOnNhd ℝ f U)
    (hdep : ∀ x y : Fin n → ℝ, x ∈ U → y ∈ U →
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ → x ⟨1, by omega⟩ = y ⟨1, by omega⟩ → f x = f y)
    (α : Fin n → ℕ) :
    AnalyticOnNhd ℝ (multiPartialDeriv α f) U ∧
    ∀ x y : Fin n → ℝ, x ∈ U → y ∈ U →
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ → x ⟨1, by omega⟩ = y ⟨1, by omega⟩ →
      multiPartialDeriv α f x = multiPartialDeriv α f y := by
  refine ⟨fun z hz ↦ analyticAt_multiPartialDeriv (hfan z hz) α, fun x y hx hy h0 h1 ↦ ?_⟩
  let v : Fin n → ℝ := y - x; have hxy : x + v = y := by ext i; dsimp [v]; ring
  have hev : f =ᶠ[𝓝 x] fun z ↦ f (z + v) := by
    filter_upwards [hU.mem_nhds hx, (continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (hxy.symm ▸ hU.mem_nhds hy)] with z hzU hzvU
    exact hdep z (z + v) hzU hzvU (by dsimp [v]; linarith) (by dsimp [v]; linarith)
  rw [multiPartialDeriv_congr hev α, multiPartialDeriv_add_const, hxy]

private lemma triangular_planar_bracket_formula {n : ℕ} (hn : 3 ≤ n) {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {Y₁ Y₂ : (Fin n → ℝ) → (Fin n → ℝ)} {a : Fin n → (Fin n → ℝ) → ℝ}
    (ha_an : ∀ j : Fin n, AnalyticOnNhd ℝ (a j) U)
    (ha_dep : ∀ j : Fin n, 2 ≤ j.val → ∀ x y : Fin n → ℝ, x ∈ U → y ∈ U →
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ → x ⟨1, by omega⟩ = y ⟨1, by omega⟩ → a j x = a j y)
    (hY₁ : ∀ x ∈ U, Y₁ x = Pi.single ⟨0, by omega⟩ 1)
    (hY₂ : ∀ x ∈ U, Y₂ x = Pi.single ⟨1, by omega⟩ 1 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), a j x • Pi.single j 1) :
    ∀ (q : List (Fin 2)) (c : Fin 2), 1 ≤ q.length →
      ∃ (s : ℝ) (α : Fin n → ℕ), (∀ k : Fin n, 2 ≤ k.val → α k = 0) ∧
        (∑ k, α k = q.length) ∧
        ∀ x ∈ U, coordIteratedBracket (fun c : Fin 2 ↦ if c = 0 then Y₁ else Y₂) c q x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val),
            (s * multiPartialDeriv α (a j) x) • Pi.single j 1 := by
  classical
  set i₀ : Fin n := ⟨0, by omega⟩; set i₁ : Fin n := ⟨1, by omega⟩
  have hY₁an : AnalyticOnNhd ℝ Y₁ U := fun x hx ↦
    analyticAt_const.congr (eventuallyEq_of_mem (hU.mem_nhds hx) hY₁).symm
  have hY₂an : AnalyticOnNhd ℝ Y₂ U := fun x hx ↦
    (analyticAt_const.fun_add (Finset.analyticAt_fun_sum _ fun j _ ↦
      (ha_an j x hx).fun_smul analyticAt_const)).congr
        (eventuallyEq_of_mem (hU.mem_nhds hx) hY₂).symm
  have hsum_coord : ∀ (f : Fin n → ℝ) (k : Fin n),
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), f j • Pi.single j (1 : ℝ)) k =
      if 2 ≤ k.val then f k else 0 := sum_ge_two_smul_single_apply
  have hsupp0 : ∀ k : Fin n, 2 ≤ k.val → (Pi.single i₀ 1 : Fin n → ℕ) k = 0 := fun k hk ↦ by
    simp [show k ≠ i₀ from fun h ↦ by subst h; simp [i₀] at hk]
  intro q; induction q with
  | nil => intro _ h; simp at h
  | cons b t ih =>
    intro c _; cases t with
    | nil =>
      by_cases hcb : c = b
      · subst hcb; refine ⟨0, Pi.single i₀ 1, hsupp0, by simp, fun x _ ↦ ?_⟩
        simp [coordIteratedBracket_cons, coordIteratedBracket_nil]
      · have hbr12 : ∀ x ∈ U, VectorField.lieBracket ℝ Y₁ Y₂ x =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val),
              multiPartialDeriv (Pi.single i₀ 1) (a j) x • Pi.single j 1 := fun x hx ↦ by
          have hY₁eq := eventuallyEq_of_mem (hU.mem_nhds hx) hY₁
          have hY₂eq := eventuallyEq_of_mem (hU.mem_nhds hx) hY₂
          ext k; rw [EventuallyEq.lieBracket_vectorField_eq hY₁eq hY₂eq,
            lieBracket_coord_eq (differentiableAt_const _)
              ((hY₂an x hx).differentiableAt.congr_of_eventuallyEq hY₂eq.symm) k]
          simp only [partialDeriv_const, mul_zero, sub_zero, Pi.single_apply, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsum_coord]
          rw [partialDeriv_congr (g := fun y ↦ (Pi.single i₁ 1 : Fin n → ℝ) k +
                if 2 ≤ k.val then a k y else 0) (Eventually.of_forall fun y ↦ by
                simp only [Pi.add_apply, hsum_coord]),
            partialDeriv_add (differentiableAt_const _) (by
              by_cases hk : 2 ≤ k.val
              · simpa only [hk, ↓reduceIte] using (ha_an k x hx).differentiableAt
              · simpa only [hk, ↓reduceIte] using differentiableAt_const (0 : ℝ)),
            partialDeriv_const, zero_add]
          by_cases hk : 2 ≤ k.val
          · simp only [hk, ↓reduceIte]
            rw [show (Pi.single i₀ 1 : Fin n → ℕ) = 0 + Pi.single i₀ 1 by simp,
              multiPartialDeriv_add_single (ha_an k x hx) 0 i₀, multiPartialDeriv_zero]
          · simp [hk]
        by_cases hc0 : c = 0
        · have hb0 : b ≠ 0 := fun hb ↦ hcb (hc0.trans hb.symm)
          refine ⟨1, Pi.single i₀ 1, hsupp0, by simp, fun x hx ↦ ?_⟩
          simp [coordIteratedBracket_cons, coordIteratedBracket_nil, hc0, hb0, hbr12 x hx]
        · have hb0 : b = 0 := by fin_cases c <;> fin_cases b <;> first | contradiction | rfl
          refine ⟨-1, Pi.single i₀ 1, hsupp0, by simp, fun x hx ↦ ?_⟩
          simp only [coordIteratedBracket_cons, coordIteratedBracket_nil, hc0, hb0, ↓reduceIte]
          rw [VectorField.lieBracket_swap, hbr12 x hx, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_one_mul, neg_smul]
    | cons d' t' =>
      rcases ih b (Nat.succ_pos _) with ⟨s, α, hαsupp, hαsum, hih⟩
      let r_idx : Fin n := if c = 0 then i₀ else i₁
      refine ⟨s, α + Pi.single r_idx 1, fun k hk ↦ ?_, ?_, fun x hx ↦ ?_⟩
      · simp [hαsupp k hk, show k ≠ r_idx from fun h ↦ by
          dsimp [r_idx] at h; split_ifs at h <;> subst h <;> simp [i₀, i₁] at hk]
      · simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib, hαsum]; simp [List.length_cons]
      · have hY_an : ∀ d : Fin 2, AnalyticAt ℝ (if d = 0 then Y₁ else Y₂) x := fun d ↦ by
          split_ifs; exacts [hY₁an x hx, hY₂an x hx]
        have hW_an := analyticAt_coordIteratedBracket hY_an b (d' :: t')
        ext k; rw [coordIteratedBracket_cons,
          lieBracket_coord_eq (hY_an c).differentiableAt hW_an.differentiableAt k, hsum_coord]
        have hT2 : ∀ r : Fin n,
            coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂)
              b (d' :: t') x r *
              partialDeriv r (fun y ↦ (if c = 0 then Y₁ else Y₂) y k) x = 0 := fun r ↦ by
          by_cases hr : 2 ≤ r.val
          · suffices partialDeriv r (fun y ↦ (if c = 0 then Y₁ else Y₂) y k) x = 0 by
              rw [this, mul_zero]
            refine planar_vertical_partialDeriv_zero (by omega) hU
              (fun y hy ↦ (analyticAt_vec_iff.mp (by split_ifs; exacts [hY₁an y hy, hY₂an y hy])) k)
              (fun x' y' hx' hy' h0 h1 ↦ ?_) hr hx
            split_ifs
            · rw [hY₁ x' hx', hY₁ y' hy']
            · rw [hY₂ x' hx', hY₂ y' hy']; simp only [Pi.add_apply, hsum_coord]
              by_cases hk : 2 ≤ k.val
              · simp [hk, ha_dep k hk x' y' hx' hy' h0 h1]
              · simp [hk]
          · rw [hih x hx, hsum_coord]; simp [hr]
        have hWk_ev : (fun y ↦ coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂)
              b (d' :: t') y k) =ᶠ[𝓝 x]
            fun y ↦ if 2 ≤ k.val then s * multiPartialDeriv α (a k) y else 0 :=
          eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ by rw [hih y hy, hsum_coord]
        have hT1 : ∀ r : Fin n, (if c = 0 then Y₁ else Y₂) x r *
            partialDeriv r (fun y ↦ coordIteratedBracket
              (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂) b (d' :: t') y k) x =
            if r = r_idx then
              if 2 ≤ k.val then s * multiPartialDeriv (α + Pi.single r_idx 1) (a k) x else 0
            else 0 := fun r ↦ by
          rw [partialDeriv_congr hWk_ev]
          by_cases hr : 2 ≤ r.val
          · simp only [show r ≠ r_idx from fun h ↦ by
              dsimp [r_idx] at h; split_ifs at h <;> subst h <;> simp [i₀, i₁] at hr, ↓reduceIte]
            suffices partialDeriv r
                (fun y ↦ if 2 ≤ k.val then s * multiPartialDeriv α (a k) y else 0) x = 0 by
              rw [this, mul_zero]
            by_cases hk : 2 ≤ k.val
            · simp only [hk, ↓reduceIte]
              have hpl := planar_multiPartialDeriv (by omega) hU (ha_an k) (ha_dep k hk) α
              rw [partialDeriv_const_mul s (hpl.1 x hx).differentiableAt,
                planar_vertical_partialDeriv_zero (by omega) hU hpl.1 hpl.2 hr hx, mul_zero]
            · simp [hk]
          · have hUr : (if c = 0 then Y₁ else Y₂) x r = if r = r_idx then 1 else 0 := by
              by_cases hc : c = 0
              · simp [r_idx, hc, hY₁ x hx, Pi.single_apply]
              · simp [r_idx, hc, hY₂ x hx, hsum_coord, hr, Pi.single_apply]
            rw [hUr]; by_cases hrr : r = r_idx
            · rw [hrr]; simp only [↓reduceIte, one_mul]
              by_cases hk : 2 ≤ k.val
              · simp only [hk, ↓reduceIte]
                rw [partialDeriv_const_mul s
                    (analyticAt_multiPartialDeriv (ha_an k x hx) α).differentiableAt,
                  ← multiPartialDeriv_add_single (ha_an k x hx) α r_idx]
              · simp [hk]
            · simp [hrr]
        simp only [hT2, sub_zero, hT1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sheared_bracket_in_module {n : ℕ} {X₁ X₂ Y₁ Y₂ : (Fin n → ℝ) → (Fin n → ℝ)}
    {f₀ f₁ : (Fin n → ℝ) → ℝ} (hY₁ : AnalyticAt ℝ Y₁ 0) (hY₂ : AnalyticAt ℝ Y₂ 0)
    (hf₀ : AnalyticAt ℝ f₀ 0) (hf₁ : AnalyticAt ℝ f₁ 0)
    (hX₁ : X₁ = Y₁) (hX₂ : X₂ =ᶠ[𝓝 0] fun x ↦ f₀ x • Y₁ x + f₁ x • Y₂ x) :
    ∀ (l : List (Fin 2)) (c : Fin 2),
      ∃ L : List (((Fin n → ℝ) → ℝ) × Fin 2 × List (Fin 2)),
        (∀ t ∈ L, AnalyticAt ℝ t.1 0 ∧ t.2.2.length ≤ l.length) ∧
        coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then X₁ else X₂) c l =ᶠ[𝓝 0]
          fun x ↦ (L.map fun t ↦
            t.1 x • coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂)
              t.2.1 t.2.2 x).sum := by
  have hX₂an : AnalyticAt ℝ X₂ 0 :=
    ((hf₀.fun_smul hY₁).fun_add (hf₁.fun_smul hY₂)).congr hX₂.symm
  have hY_an : ∀ e : Fin 2, AnalyticAt ℝ (if e = 0 then Y₁ else Y₂) 0 := fun e ↦ by
    split_ifs; exacts [hY₁, hY₂]
  intro l; induction l with
  | nil =>
    intro c; by_cases hc : c = 0
    · refine ⟨[(fun _ ↦ 1, 0, [])], ?_, Eventually.of_forall fun x ↦ ?_⟩
      · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact ⟨analyticAt_const, le_rfl⟩
      · simp [coordIteratedBracket_nil, hc, hX₁]
    · refine ⟨[(f₀, 0, []), (f₁, 1, [])], ?_, ?_⟩
      · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> exact ⟨by assumption, le_rfl⟩
      · filter_upwards [hX₂] with x hx
        simp [coordIteratedBracket_nil, hc, (by decide : (1 : Fin 2) ≠ 0), hx]
  | cons b t ih =>
    intro c; rcases ih b with ⟨M, hM, hMeq⟩
    have hstep : ∀ (g : (Fin n → ℝ) → ℝ) (hg : AnalyticAt ℝ g 0) (d : Fin 2) (q : List (Fin 2)),
        ∃ N : List (((Fin n → ℝ) → ℝ) × Fin 2 × List (Fin 2)),
          (∀ s ∈ N, AnalyticAt ℝ s.1 0 ∧ s.2.2.length ≤ q.length + 1) ∧
          VectorField.lieBracket ℝ (if c = 0 then X₁ else X₂)
            (fun x ↦ g x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q x) =ᶠ[𝓝 0]
            fun x ↦ (N.map fun s ↦ s.1 x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) s.2.1 s.2.2 x).sum := by
      intro g hg d q; have hYdq := analyticAt_coordIteratedBracket hY_an d q
      by_cases hc : c = 0
      · refine ⟨[(fun x ↦ fderiv ℝ g x (Y₁ x), d, q), (g, 0, d :: q)], fun s hs ↦ ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact ⟨analyticAt_fderiv_apply hg hY₁, Nat.le_succ _⟩
          · exact ⟨hg, le_rfl⟩
        · filter_upwards [hg.eventually_analyticAt, hYdq.eventually_analyticAt] with x hgx hYdqx
          simp only [hc, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, coordIteratedBracket_cons]
          rw [hX₁, VectorField.lieBracket_smul_right hgx.differentiableAt hYdqx.differentiableAt]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        refine ⟨[(fun x ↦ fderiv ℝ g x (X₂ x), d, q),
          (fun x ↦ -g x * fderiv ℝ f₀ x
            (coordIteratedBracket (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q x), 0, []),
          (fun x ↦ -g x * fderiv ℝ f₁ x
            (coordIteratedBracket (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q x), 1, []),
          (fun x ↦ g x * f₀ x, 0, d :: q), (fun x ↦ g x * f₁ x, 1, d :: q)], fun s hs ↦ ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl
          · exact ⟨analyticAt_fderiv_apply hg hX₂an, Nat.le_succ _⟩
          · exact ⟨hg.neg.fun_mul (analyticAt_fderiv_apply hf₀ hYdq), Nat.zero_le _⟩
          · exact ⟨hg.neg.fun_mul (analyticAt_fderiv_apply hf₁ hYdq), Nat.zero_le _⟩
          · exact ⟨hg.fun_mul hf₀, le_rfl⟩
          · exact ⟨hg.fun_mul hf₁, le_rfl⟩
        · have hbrX : VectorField.lieBracket ℝ X₂
              (coordIteratedBracket (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q) =ᶠ[𝓝 0]
              fun x ↦ (-fderiv ℝ f₀ x (coordIteratedBracket
                  (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q x)) • Y₁ x +
                f₀ x • coordIteratedBracket
                  (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) 0 (d :: q) x +
                ((-fderiv ℝ f₁ x (coordIteratedBracket
                  (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q x)) • Y₂ x +
                f₁ x • coordIteratedBracket
                  (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) 1 (d :: q) x) := by
            filter_upwards [EventuallyEq.lieBracket_vectorField (𝕜 := ℝ) hX₂
                (EventuallyEq.refl (𝓝 0) (coordIteratedBracket
                  (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) d q)),
              hf₀.eventually_analyticAt, hf₁.eventually_analyticAt,
              hY₁.eventually_analyticAt, hY₂.eventually_analyticAt] with x hx h0x h1x hY1x hY2x
            rw [hx, show (fun x ↦ f₀ x • Y₁ x + f₁ x • Y₂ x) =
                (fun x ↦ f₀ x • Y₁ x) + (fun x ↦ f₁ x • Y₂ x) from rfl,
              VectorField.lieBracket_add_left (h0x.differentiableAt.fun_smul hY1x.differentiableAt)
                (h1x.differentiableAt.fun_smul hY2x.differentiableAt),
              VectorField.lieBracket_smul_left h0x.differentiableAt hY1x.differentiableAt,
              VectorField.lieBracket_smul_left h1x.differentiableAt hY2x.differentiableAt]
            simp only [coordIteratedBracket_cons, ↓reduceIte, h10, neg_smul]
          filter_upwards [hg.eventually_analyticAt, hYdq.eventually_analyticAt, hbrX] with
            x hgx hYdqx hbrx
          simp only [hc, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, coordIteratedBracket_nil, h10]
          rw [VectorField.lieBracket_smul_right hgx.differentiableAt hYdqx.differentiableAt, hbrx]
          simp only [smul_add, smul_neg, neg_mul, neg_smul, smul_smul]; abel
    have hsum_step : ∀ M' : List (((Fin n → ℝ) → ℝ) × Fin 2 × List (Fin 2)),
        (∀ s ∈ M', AnalyticAt ℝ s.1 0 ∧ s.2.2.length ≤ t.length) →
        ∃ L : List (((Fin n → ℝ) → ℝ) × Fin 2 × List (Fin 2)),
          (∀ s ∈ L, AnalyticAt ℝ s.1 0 ∧ s.2.2.length ≤ t.length + 1) ∧
          VectorField.lieBracket ℝ (if c = 0 then X₁ else X₂)
            (fun x ↦ (M'.map fun s ↦ s.1 x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) s.2.1 s.2.2 x).sum) =ᶠ[𝓝 0]
            fun x ↦ (L.map fun s ↦ s.1 x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) s.2.1 s.2.2 x).sum := by
      intro M'; induction M' with
      | nil =>
        exact fun _ ↦ ⟨[], fun _ h ↦ absurd h List.not_mem_nil, Eventually.of_forall fun x ↦ by
          change VectorField.lieBracket ℝ _ 0 x = 0; simp⟩
      | cons hd tl ihtl =>
        intro hM'; have hhd := hM' hd (List.mem_cons_self ..)
        rcases hstep hd.1 hhd.1 hd.2.1 hd.2.2 with ⟨N₁, hN₁, hN₁eq⟩
        rcases ihtl (fun s hs ↦ hM' s (List.mem_cons_of_mem hd hs)) with ⟨N₂, hN₂, hN₂eq⟩
        refine ⟨N₁ ++ N₂, fun s hs ↦ (List.mem_append.mp hs).elim
          (fun h1 ↦ ⟨(hN₁ s h1).1, (hN₁ s h1).2.trans (Nat.add_le_add_right hhd.2 1)⟩)
          (hN₂ s), ?_⟩
        have hhdAn := hhd.1.fun_smul (analyticAt_coordIteratedBracket hY_an hd.2.1 hd.2.2)
        have htlAn : AnalyticAt ℝ
            (fun x ↦ (tl.map fun s ↦ s.1 x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) s.2.1 s.2.2 x).sum) 0 := by
          have htl' := fun s hs ↦ hM' s (List.mem_cons_of_mem hd hs)
          clear ihtl hN₂ hN₂eq hM'; induction tl with
          | nil => simpa using analyticAt_const
          | cons u l ihl =>
            simpa only [List.map_cons, List.sum_cons] using
              ((htl' u (List.mem_cons_self ..)).1.fun_smul
                (analyticAt_coordIteratedBracket hY_an u.2.1 u.2.2)).fun_add
                (ihl fun s hs ↦ htl' s (List.mem_cons_of_mem u hs))
        filter_upwards [hN₁eq, hN₂eq, hhdAn.eventually_analyticAt, htlAn.eventually_analyticAt]
          with x h1x h2x hhd' htl'
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        rw [show (fun x ↦ hd.1 x • coordIteratedBracket
                (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) hd.2.1 hd.2.2 x +
              (tl.map fun s ↦ s.1 x • coordIteratedBracket
                (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) s.2.1 s.2.2 x).sum) =
            (fun x ↦ hd.1 x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) hd.2.1 hd.2.2 x) +
            (fun x ↦ (tl.map fun s ↦ s.1 x • coordIteratedBracket
              (fun e : Fin 2 ↦ if e = 0 then Y₁ else Y₂) s.2.1 s.2.2 x).sum)
            from rfl,
          VectorField.lieBracket_add_right hhd'.differentiableAt htl'.differentiableAt, h1x, h2x]
    rcases hsum_step M hM with ⟨L, hL, hLeq⟩
    refine ⟨L, fun s hs ↦ ⟨(hL s hs).1, by simpa [List.length_cons] using (hL s hs).2⟩, ?_⟩
    rw [coordIteratedBracket_cons]
    exact (EventuallyEq.lieBracket_vectorField (𝕜 := ℝ)
      (EventuallyEq.refl (𝓝 0) _) hMeq).trans hLeq

/-- **Linear independence of planar leading homogeneous polynomials**:
if the sheared coefficients `a_j` (`j ≥ 2`) depend only on the first two coordinates `(x 0, x 1)`
on `V`, then the `n - 2` leading homogeneous polynomials `p_j` (`2 ≤ j.val`) are `ℝ`-linearly
independent as functions `(Fin n → ℝ) → ℝ`. -/
theorem linearIndependent_hermes_leadingPolys {n : ℕ} (hn : 3 ≤ n)
    {V : Set (Fin n → ℝ)} (hV : IsOpen V) (h0V : (0 : Fin n → ℝ) ∈ V)
    {X : Fin n → (Fin n → ℝ) → (Fin n → ℝ)} {w : Fin n → ℕ}
    (hXan : ∀ m : Fin n, AnalyticOnNhd ℝ (X m) V)
    (hw0 : w ⟨0, by omega⟩ = 1) (hw1_val : w ⟨1, by omega⟩ = 1)
    (hwge2 : ∀ m : Fin n, 2 ≤ m.val → 2 ≤ w m) (hwmono : Monotone w)
    (hXword : ∀ m : Fin n, ∃ (a : Fin 2) (l : List (Fin 2)),
      l.length + 1 = w m ∧
        X m = coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l)
    (hfil : ∀ (a : Fin 2) (l : List (Fin 2)),
      coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin n, w m ≤ l.length + 1 ∧ v = X m 0})
    (hstr : ∀ (m : Fin n) (x : Fin n → ℝ), x ∈ V → (∀ j : Fin n, j < m → x j = 0) →
      X m x = Pi.single m 1)
    (hplanar : ∀ j : Fin n, 2 ≤ j.val → ∀ x y : Fin n → ℝ, x ∈ V → y ∈ V →
      X ⟨1, by omega⟩ x ⟨1, by omega⟩ ≠ 0 → X ⟨1, by omega⟩ y ⟨1, by omega⟩ ≠ 0 →
      x ⟨0, by omega⟩ = y ⟨0, by omega⟩ → x ⟨1, by omega⟩ = y ⟨1, by omega⟩ →
      (X ⟨1, by omega⟩ x j) / (X ⟨1, by omega⟩ x ⟨1, by omega⟩) =
        (X ⟨1, by omega⟩ y j) / (X ⟨1, by omega⟩ y ⟨1, by omega⟩)) :
    LinearIndependent ℝ (fun j : {j : Fin n // 2 ≤ j.val} ↦
      weightedTaylorPoly w (w j.val - 1)
        (fun x ↦ X ⟨1, by omega⟩ x j.val - if j.val = ⟨1, by omega⟩ then 1 else 0)) := by
  classical
  have hw1 : ∀ m : Fin n, 1 ≤ w m := one_le_of_weights hn hw0 hw1_val hwge2
  set i₀ : Fin n := ⟨0, by omega⟩; set i₁ : Fin n := ⟨1, by omega⟩
  set aTilde : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ X i₁ x j - if j = i₁ then 1 else 0
  set Y₁ : (Fin n → ℝ) → (Fin n → ℝ) := X i₀
  set Y₂ : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦
    (1 + aTilde i₁ x)⁻¹ • (X i₁ x - aTilde i₀ x • X i₀ x)
  set a : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦ aTilde j x / (1 + aTilde i₁ x)
  set p : Fin n → (Fin n → ℝ) → ℝ := fun j ↦ weightedTaylorPoly w (w j - 1) (aTilde j)
  have hsh := hermes_sheared_normalForm hn hV h0V hXan hw0 hw1_val hwge2 hwmono hXword hfil hstr
  dsimp only at hsh
  set U : Set (Fin n → ℝ) := {x ∈ V | 0 < 1 + aTilde i₁ x}
  rcases hsh with ⟨hUopen, h0U, hUsub, hUpos, hY₂an, hY₂form, _, hpoly_props, _⟩
  have hY₁form : ∀ x ∈ U, Y₁ x = Pi.single i₀ 1 := fun x hx ↦
    hstr i₀ x (hUsub hx) fun k hk ↦ absurd hk (not_lt.mpr (Nat.zero_le k.val))
  have ha_anU : ∀ j : Fin n, AnalyticOnNhd ℝ (a j) U := fun j x hx ↦
    (((analyticAt_vec_iff.mp (hXan i₁ x (hUsub hx))) j).fun_sub analyticAt_const).fun_div
      (analyticAt_const.fun_add
        (((analyticAt_vec_iff.mp (hXan i₁ x (hUsub hx))) i₁).fun_sub analyticAt_const))
      (hUpos x hx).ne'
  have ha_planar : ∀ j : Fin n, 2 ≤ j.val → ∀ x y : Fin n → ℝ, x ∈ U → y ∈ U →
      x i₀ = y i₀ → x i₁ = y i₁ → a j x = a j y := fun j hj x y hx hy h0 h1 ↦ by
    have hne : j ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
    have h1x : 1 + aTilde i₁ x = X i₁ x i₁ := by simp [aTilde]
    have h1y : 1 + aTilde i₁ y = X i₁ y i₁ := by simp [aTilde]
    have hx_ne : X i₁ x i₁ ≠ 0 := h1x ▸ (hUpos x hx).ne'
    have hy_ne : X i₁ y i₁ ≠ 0 := h1y ▸ (hUpos y hy).ne'
    change aTilde j x / (1 + aTilde i₁ x) = aTilde j y / (1 + aTilde i₁ y)
    rw [h1x, h1y]
    simpa only [aTilde, hne, ↓reduceIte, sub_zero] using
      hplanar j hj x y (hUsub hx) (hUsub hy) hx_ne hy_ne h0 h1
  have hY_bracket := triangular_planar_bracket_formula hn hUopen ha_anU ha_planar hY₁form hY₂form
  have hX1_rep : X i₁ =ᶠ[𝓝 0] fun x ↦ aTilde i₀ x • Y₁ x + (1 + aTilde i₁ x) • Y₂ x :=
    eventuallyEq_of_mem (hUopen.mem_nhds h0U) fun x hx ↦ by
      have hne : 1 + aTilde i₁ x ≠ 0 := (hUpos x hx).ne'
      simp only [Y₁, Y₂, smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
  have hX_in_Ymod := sheared_bracket_in_module (hXan i₀ 0 h0V) (hY₂an 0 h0U)
    (((analyticAt_vec_iff.mp (hXan i₁ 0 h0V)) i₀).fun_sub analyticAt_const)
    (analyticAt_const.fun_add
      (((analyticAt_vec_iff.mp (hXan i₁ 0 h0V)) i₁).fun_sub analyticAt_const)) rfl hX1_rep
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hgroup : ∀ w₀ : ℕ, ∀ x : Fin n → ℝ,
      ∑ j ∈ Finset.univ.filter (fun j : {j : Fin n // 2 ≤ j.val} ↦ w j.val = w₀),
        g j * p j.val x = 0 := fun w₀ x ↦ by
    let Q : Polynomial ℝ :=
      ∑ j : {j : Fin n // 2 ≤ j.val}, Polynomial.monomial (w j.val - 1) (g j * p j.val x)
    have hQzero : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ by
        have h0 :
            ∑ j : {j : Fin n // 2 ≤ j.val}, g j * p j.val (weightedDilation w t x) = 0 := by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
            congrFun hg (weightedDilation w t x)
        change Q.IsRoot t; rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
        have hhom : ∀ j : {j : Fin n // 2 ≤ j.val},
            g j * p j.val x * t ^ (w j.val - 1) = g j * p j.val (weightedDilation w t x) :=
          fun j ↦ by dsimp only [p]; rw [(hpoly_props j.val j.prop).2.1 x t ht]; ring
        simpa only [hhom] using h0)
    have hcoeff := congrArg (Polynomial.lcoeff ℝ (w₀ - 1)) hQzero
    rw [map_zero, map_sum] at hcoeff; simp only [Polynomial.lcoeff_apply,
      Polynomial.coeff_monomial_apply] at hcoeff
    by_cases hw₀ : 2 ≤ w₀
    · rw [← hcoeff, Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by
        have := hwge2 j.val j.prop; simp [show w j.val = w₀ ↔ w j.val - 1 = w₀ - 1 by omega]
    · exact Finset.sum_eq_zero fun j hj ↦ by
        have := hwge2 j.val j.prop; have := (Finset.mem_filter.mp hj).2; omega
  intro k; let w₀ : ℕ := w k.val
  let S : Finset {j : Fin n // 2 ≤ j.val} := Finset.univ.filter fun j ↦ w j.val = w₀
  have hωY : ∀ (c : Fin 2) (q : List (Fin 2)), q.length + 1 ≤ w₀ →
      ∑ j ∈ S, g j *
        coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂) c q 0 j.val = 0 := by
    intro c q hqlen; cases q with
    | nil =>
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne0 : j.val ≠ i₀ := fun h ↦ by have := j.prop; rw [h] at this; simp [i₀] at this
      have hne1 : j.val ≠ i₁ := fun h ↦ by have := j.prop; rw [h] at this; simp [i₁] at this
      by_cases hc : c = 0
      · simp [coordIteratedBracket_nil, hc, hY₁form 0 h0U, hne0]
      · simp [coordIteratedBracket_nil, hc, Y₂, aTilde, hstr i₁ 0 h0V fun _ _ ↦ rfl,
          hstr i₀ 0 h0V fun _ _ ↦ rfl, hne0, hne1]
    | cons b t =>
      rcases hY_bracket (b :: t) c (Nat.succ_pos _) with ⟨s, α, hαsupp, hαsum, hYeq⟩
      have hdeg_α : weightedDegree w α = (b :: t).length := by
        rw [← hαsum, weightedDegree_def]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
        by_cases h0 : idx.val = 0; · rw [(Fin.ext h0 : idx = i₀), hw0, mul_one]
        by_cases h1 : idx.val = 1; · rw [(Fin.ext h1 : idx = i₁), hw1_val, mul_one]
        rw [hαsupp idx (by omega), zero_mul]
      have hval : ∀ j ∈ S,
          coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂) c (b :: t) 0 j.val =
            s * multiPartialDeriv α (a j.val) 0 := fun j _ ↦ by
        rw [hYeq 0 h0U, sum_ge_two_smul_single_apply]; simp [j.prop]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hval j hj]]
      rcases lt_or_eq_of_le (by omega : weightedDegree w α ≤ w₀ - 1) with hlt | heq
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hwj : w j.val = w₀ := (Finset.mem_filter.mp hj).2
        have hjet := sheared_jet_eq hn hV h0V hXan hw1 hwge2 hwmono hXword hfil hstr j.val j.prop
        dsimp only at hjet; rw [hjet.2 α (by omega), hjet.1 α (by omega), mul_zero, mul_zero]
      · have hterm : ∀ j ∈ S, g j * (s * multiPartialDeriv α (a j.val) 0) =
            s * multiPartialDeriv α (fun x ↦ g j * p j.val x) 0 := fun j hj ↦ by
          have hwj : w j.val = w₀ := (Finset.mem_filter.mp hj).2
          have hmp : multiPartialDeriv α (p j.val) 0 = multiPartialDeriv α (a j.val) 0 := by
            dsimp only [p, a, aTilde, i₁]
            rw [← (hpoly_props j.val j.prop).1, multiPartialDeriv_weightedTaylorPoly_zero hw1]
            simp [show weightedDegree w α = w j.val - 1 by omega]
          rw [multiPartialDeriv_const_mul (g j) (analyticAt_weightedTaylorPoly w _ _ 0), hmp]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          ← multiPartialDeriv_sum_fun S _ (fun j _ ↦ analyticAt_const.fun_mul
            (analyticAt_weightedTaylorPoly w _ _ 0)) α,
          show (fun x ↦ ∑ j ∈ S, g j * p j.val x) = fun _ ↦ 0 from funext (hgroup w₀),
          multiPartialDeriv_const 0 (fun h0 ↦ by
            rw [h0, weightedDegree_zero] at heq; have := hwge2 k.val k.prop; omega), mul_zero]
  rcases hXword k.val with ⟨ak, lk, hlk, hXk⟩; rcases hX_in_Ymod lk ak with ⟨L, hL, hLeq⟩
  have hG_eq : (fun m : Fin 2 ↦ X (Fin.castLE (by omega) m)) =
      (fun d : Fin 2 ↦ if d = 0 then Y₁ else X i₁) :=
    funext fun d ↦ by fin_cases d <;> rfl
  have hωX : ∑ j ∈ S, g j * X k.val 0 j.val = 0 := by
    rw [congrArg (fun v : Fin n → ℝ ↦ ∑ j ∈ S, g j * v j.val)
      (by rw [hXk, hG_eq]; exact hLeq.self_of_nhds : X k.val 0 =
        (L.map fun t ↦ t.1 0 •
          coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂)
            t.2.1 t.2.2 0).sum)]
    have hLlen : ∀ t ∈ L, t.2.2.length + 1 ≤ w₀ := fun t ht ↦ by have := (hL t ht).2; omega
    clear hL hLeq; induction L with
    | nil => simp
    | cons hd tl ihtl =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      rw [show ∑ j ∈ S, g j * (hd.1 0 *
              coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂)
                hd.2.1 hd.2.2 0 j.val) =
            hd.1 0 * ∑ j ∈ S, g j *
              coordIteratedBracket (fun d : Fin 2 ↦ if d = 0 then Y₁ else Y₂)
                hd.2.1 hd.2.2 0 j.val by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hωY hd.2.1 hd.2.2 (hLlen hd (List.mem_cons_self ..)), mul_zero, zero_add,
        ihtl fun t ht ↦ hLlen t (List.mem_cons_of_mem hd ht)]
  rw [hstr k.val 0 h0V fun _ _ ↦ rfl, Finset.sum_eq_single_of_mem k
    (show k ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
    (fun j _ hjk ↦ by simp [show j.val ≠ k.val from fun h ↦ hjk (Subtype.ext h)])] at hωX
  simpa using hωX

/-- **Raw versus sheared normal form on the planar Euclidean group**:
for the frame `X₁ = ∂₀`, `X₂ = cos(x₀) ∂₁ + sin(x₀) ∂₂`, `X₃ = -sin(x₀) ∂₁ + cos(x₀) ∂₂` on
`Fin 3 → ℝ`, one has `X₃ = [X₁, X₂]`, `X₂ (π/3, 0, 0) 1 = 1 / 2 ≠ 1` (so the raw generator is not
triangular), while the sheared generator `Y₂ = (cos x₀)⁻¹ • X₂` equals `∂₁ + tan(x₀) ∂₂` on
`{|x₀| < π/2}` with weighted leading homogeneous polynomial `p₂ x = x 0` for weights
`w = ![1, 1, 2]`. -/
theorem se2_raw_vs_sheared :
    let X₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ Pi.single 0 1
    let X₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
      Real.cos (x 0) • Pi.single 1 1 + Real.sin (x 0) • Pi.single 2 1
    let X₃ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
      (-Real.sin (x 0)) • Pi.single 1 1 + Real.cos (x 0) • Pi.single 2 1
    let Y₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ (Real.cos (x 0))⁻¹ • X₂ x
    let w : Fin 3 → ℕ := ![1, 1, 2]
    VectorField.lieBracket ℝ X₁ X₂ = X₃ ∧
    (X₂ ![Real.pi / 3, 0, 0] 1 = 1 / 2 ∧ X₂ ![Real.pi / 3, 0, 0] 1 ≠ 1) ∧
    (∀ x : Fin 3 → ℝ, |x 0| < Real.pi / 2 →
      Y₂ x = Pi.single 1 1 + Real.tan (x 0) • Pi.single 2 1) ∧
    weightedTaylorPoly w 1 (fun x : Fin 3 → ℝ ↦ Real.tan (x 0)) = fun x ↦ x 0 := by
  classical
  dsimp only; set X₁ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ ↦ Pi.single 0 1
  set X₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
    Real.cos (x 0) • Pi.single 1 1 + Real.sin (x 0) • Pi.single 2 1
  set X₃ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
    (-Real.sin (x 0)) • Pi.single 1 1 + Real.cos (x 0) • Pi.single 2 1
  set Y₂ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ (Real.cos (x 0))⁻¹ • X₂ x
  set w : Fin 3 → ℕ := ![1, 1, 2]
  let p₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let e₁ : Fin 3 → ℝ := Pi.single 1 1; let e₂ : Fin 3 → ℝ := Pi.single 2 1
  have hbr : VectorField.lieBracket ℝ X₁ X₂ = X₃ := funext fun x ↦ by
    have hcos := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt (f := p₀) x p₀.hasFDerivAt
    have hsin := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt (f := p₀) x p₀.hasFDerivAt
    have hX₂d : HasFDerivAt X₂
        (((-Real.sin (x 0)) • p₀).smulRight e₁ + ((Real.cos (x 0)) • p₀).smulRight e₂) x := by
      change HasFDerivAt ((fun y ↦ Real.cos (y 0) • e₁) + fun y ↦ Real.sin (y 0) • e₂) _ x
      exact (hcos.smul_const e₁).add (hsin.smul_const e₂)
    rw [VectorField.lieBracket, hX₂d.fderiv, (hasFDerivAt_const (Pi.single 0 1) x).fderiv]
    ext k; fin_cases k <;> simp [X₁, X₃, p₀, e₁, e₂]
  have hhalf : X₂ ![Real.pi / 3, 0, 0] 1 = 1 / 2 := by
    simp only [X₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Real.cos_pi_div_three, Pi.single_apply, ↓reduceIte, (by decide : (1 : Fin 3) ≠ 2), mul_one,
      mul_zero, add_zero]
  have hne1 : X₂ ![Real.pi / 3, 0, 0] 1 ≠ 1 := by rw [hhalf]; norm_num
  have hY₂ : ∀ x : Fin 3 → ℝ, |x 0| < Real.pi / 2 →
      Y₂ x = Pi.single 1 1 + Real.tan (x 0) • Pi.single 2 1 := fun x hx ↦ by
    simp only [Y₂, X₂, smul_add, smul_smul,
      inv_mul_cancel₀ (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne', one_smul,
      Real.tan_eq_sin_div_cos, div_eq_inv_mul]
  have hw1 : ∀ i : Fin 3, 1 ≤ w i := fun i ↦ by fin_cases i <;> simp [w]
  let δ₀ : Fin 3 → ℕ := Pi.single 0 1; let δ₁ : Fin 3 → ℕ := Pi.single 1 1
  have hset : multiIndexFinset w 1 = {δ₀, δ₁} := by
    ext α; rw [mem_multiIndexFinset hw1, Finset.mem_insert, Finset.mem_singleton,
      weightedDegree_def, Fin.sum_univ_three]
    simp only [show w 0 = 1 from rfl, show w 1 = 1 from rfl, show w 2 = 2 from rfl, mul_one]
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp [δ₀, δ₁]⟩
    by_cases h0 : α 0 = 1 <;> [left; right] <;> (ext i; fin_cases i <;> simp [δ₀, δ₁] <;> omega)
  have htan_an : AnalyticAt ℝ (fun x : Fin 3 → ℝ ↦ Real.tan (x 0)) 0 := by
    rw [show (fun x : Fin 3 → ℝ ↦ Real.tan (x 0)) = fun x ↦ Real.sin (x 0) / Real.cos (x 0) from
      funext fun x ↦ Real.tan_eq_sin_div_cos (x 0)]
    exact (Real.analyticAt_sin.comp (p₀.analyticAt 0)).fun_div
      (Real.analyticAt_cos.comp (p₀.analyticAt 0)) (by simp)
  have hd_tan : HasDerivAt Real.tan 1 (0 : ℝ) := by
    simpa using Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)
  have htan_d0 := hd_tan.comp_hasFDerivAt (f := p₀) (0 : Fin 3 → ℝ) p₀.hasFDerivAt
  have hpd0 : multiPartialDeriv δ₀ (fun x : Fin 3 → ℝ ↦ Real.tan (x 0)) 0 = 1 := by
    rw [show δ₀ = 0 + Pi.single 0 1 by simp [δ₀], multiPartialDeriv_add_single htan_an 0 0,
      multiPartialDeriv_zero, partialDeriv_def]
    change (fderiv ℝ (Real.tan ∘ p₀) 0) _ = 1; rw [htan_d0.fderiv]; simp [p₀]
  have hpd1 : multiPartialDeriv δ₁ (fun x : Fin 3 → ℝ ↦ Real.tan (x 0)) 0 = 0 := by
    rw [show δ₁ = 0 + Pi.single 1 1 by simp [δ₁], multiPartialDeriv_add_single htan_an 0 1,
      multiPartialDeriv_zero, partialDeriv_def]
    change (fderiv ℝ (Real.tan ∘ p₀) 0) _ = 0; rw [htan_d0.fderiv]; simp [p₀]
  refine ⟨hbr, ⟨hhalf, hne1⟩, hY₂, funext fun x ↦ ?_⟩
  rw [weightedTaylorPoly_def, hset, Finset.sum_pair
    (fun h ↦ by have := congrFun h 0; simp [δ₀, δ₁] at this), hpd0, hpd1]
  simp [coordMonomial_def, Fin.prod_univ_three, δ₀, δ₁, Pi.single_apply]

-- Non-vacuity witness: SE(2) frame satisfies `hermes_sheared_normalForm` and
-- `linearIndependent_hermes_leadingPolys`.
example :
    ∃ (V : Set (Fin 3 → ℝ)) (X : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (w : Fin 3 → ℕ),
      IsOpen V ∧ (0 : Fin 3 → ℝ) ∈ V ∧ (∀ m : Fin 3, AnalyticOnNhd ℝ (X m) V) ∧
      w 0 = 1 ∧ w 1 = 1 ∧ (∀ m : Fin 3, 2 ≤ m.val → 2 ≤ w m) ∧ Monotone w ∧
      (∀ m : Fin 3, ∃ (a : Fin 2) (l : List (Fin 2)),
        l.length + 1 = w m ∧
        X m = coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l) ∧
      (∀ (a : Fin 2) (l : List (Fin 2)),
        coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l 0 ∈
          Submodule.span ℝ {v | ∃ m : Fin 3, w m ≤ l.length + 1 ∧ v = X m 0}) ∧
      (∀ (m : Fin 3) (x : Fin 3 → ℝ), x ∈ V → (∀ j : Fin 3, j < m → x j = 0) →
        X m x = Pi.single m 1) ∧
      LinearIndependent ℝ (fun j : {j : Fin 3 // 2 ≤ j.val} ↦
        weightedTaylorPoly w (w j.val - 1)
          (fun x ↦ X 1 x j.val - if j.val = 1 then 1 else 0)) := by
  let p₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let V : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | |x 0| < Real.pi / 2}
  let X : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := ![
    fun _ ↦ Pi.single 0 1,
    fun x ↦ Real.cos (x 0) • Pi.single 1 1 + Real.sin (x 0) • Pi.single 2 1,
    fun x ↦ (-Real.sin (x 0)) • Pi.single 1 1 + Real.cos (x 0) • Pi.single 2 1]
  let w : Fin 3 → ℕ := ![1, 1, 2]
  have hV : IsOpen V := (continuous_abs.comp p₀.continuous).isOpen_preimage _ isOpen_Iio
  have h0V : (0 : Fin 3 → ℝ) ∈ V := by
    change |(0 : Fin 3 → ℝ) 0| < Real.pi / 2
    simp only [Pi.zero_apply, abs_zero]
    exact div_pos Real.pi_pos zero_lt_two
  have hXan : ∀ m : Fin 3, AnalyticOnNhd ℝ (X m) V := fun m x _ ↦ by
    have hcos : AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ Real.cos (y 0)) x :=
      Real.analyticAt_cos.comp (p₀.analyticAt x)
    have hsin : AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ Real.sin (y 0)) x :=
      Real.analyticAt_sin.comp (p₀.analyticAt x)
    fin_cases m
    · exact analyticAt_const
    · exact (hcos.smul analyticAt_const).fun_add (hsin.smul analyticAt_const)
    · exact (hsin.neg.smul analyticAt_const).fun_add (hcos.smul analyticAt_const)
  have hw0 : w ⟨0, by omega⟩ = 1 := rfl
  have hw1 : w ⟨1, by omega⟩ = 1 := rfl
  have hwge2 : ∀ m : Fin 3, 2 ≤ m.val → 2 ≤ w m := fun m hm ↦ by
    fin_cases m <;> simp at hm; decide
  have hwmono : Monotone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [w]
  have hbr : VectorField.lieBracket ℝ (X 0) (X 1) = X 2 := se2_raw_vs_sheared.1
  have hXword : ∀ m : Fin 3, ∃ (a : Fin 2) (l : List (Fin 2)),
      l.length + 1 = w m ∧
        X m = coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l := fun m ↦ by
    fin_cases m
    · exact ⟨0, [], rfl, rfl⟩
    · exact ⟨1, [], rfl, rfl⟩
    · refine ⟨0, [1], rfl, ?_⟩
      rw [coordIteratedBracket_cons, coordIteratedBracket_nil]; exact hbr.symm
  have hstr : ∀ (m : Fin 3) (x : Fin 3 → ℝ), x ∈ V → (∀ j : Fin 3, j < m → x j = 0) →
      X m x = Pi.single m 1 := fun m x _ hx ↦ by
    fin_cases m
    · rfl
    · simp [X, hx 0 (by decide)]
    · simp [X, hx 0 (by decide)]
  have hfil : ∀ (a : Fin 2) (l : List (Fin 2)),
      coordIteratedBracket (fun k : Fin 2 ↦ X (Fin.castLE (by omega) k)) a l 0 ∈
        Submodule.span ℝ {v | ∃ m : Fin 3, w m ≤ l.length + 1 ∧ v = X m 0} := by
    intro a l
    cases l with
    | nil =>
      refine Submodule.subset_span ⟨Fin.castLE (by omega) a, ?_, rfl⟩
      fin_cases a <;> decide
    | cons b t =>
      have hX0val : ∀ m : Fin 3, X m 0 = Pi.single m 1 := fun m ↦
        hstr m 0 h0V (fun _ _ ↦ rfl)
      have hspan_top : Submodule.span ℝ
          {v | ∃ m : Fin 3, w m ≤ (b :: t).length + 1 ∧ v = X m 0} = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = ∑ m : Fin 3, v m • X m 0 := by
          ext k; simp [hX0val, Pi.single_apply]
        rw [hv]
        exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨m, by fin_cases m <;> simp [w], rfl⟩)
      rw [hspan_top]; trivial
  have hplanar : ∀ j : Fin 3, 2 ≤ j.val → ∀ x y : Fin 3 → ℝ, x ∈ V → y ∈ V →
      X 1 x 1 ≠ 0 → X 1 y 1 ≠ 0 → x 0 = y 0 → x 1 = y 1 →
      X 1 x j / X 1 x 1 = X 1 y j / X 1 y 1 := fun j hj x y _ _ _ _ h0 _ ↦ by
    have hj2 : j = 2 := Fin.ext (by omega)
    subst hj2; simp [X, h0]
  have _hsh := hermes_sheared_normalForm (by omega : 3 ≤ 3) hV h0V hXan hw0 hw1 hwge2 hwmono
    hXword hfil hstr
  have hlin := linearIndependent_hermes_leadingPolys (by omega : 3 ≤ 3) hV h0V hXan hw0 hw1 hwge2
    hwmono hXword hfil hstr hplanar
  exact ⟨V, X, w, hV, h0V, hXan, hw0, hw1, hwge2, hwmono, hXword, hfil, hstr, hlin⟩

end HermesNormalForm

end PaperLib.Geometry.SubRiemannian
