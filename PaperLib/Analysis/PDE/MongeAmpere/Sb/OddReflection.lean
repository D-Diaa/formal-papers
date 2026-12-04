/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Topology.MetricSpace.Holder

/-!
# McShane–Whitney Hölder extension and classical `C²` odd reflection across a hyperplane

This file provides boundary reflection and Hölder extension utilities on `ℝ^{m+1}`:

* `TauCeti.PDE.exists_holderWith_extension`: McShane–Whitney bounded `α`-Hölder extension.
* `TauCeti.PDE.MongeAmpere.reflect0`, `TauCeti.PDE.MongeAmpere.oddReflect`,
  `TauCeti.PDE.holderOnWith_oddReflect`:
  reflection across `{x 0 = 0}` and `2 K`-Hölder odd reflection on convex symmetric sets.
* `TauCeti.PDE.conjBilinear`, `TauCeti.PDE.norm_multilinear2_eq_bilinear`: bilinear conjugation and
  norm equivalence between `iteratedFDeriv ℝ 2` and `fderiv ℝ (fderiv ℝ ·)`.
* `TauCeti.PDE.tangential_deriv_eq_zero_of_eq_zero_on_hyperplane`,
  `TauCeti.PDE.hasFDerivAt_of_hyperplane_compl`, and `TauCeti.PDE.contDiffOn_two_oddReflect`:
  automatic tangential vanishing, removable hyperplane differentiability, and classical `C²` odd
  reflection across `{x 0 = 0}`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ## McShane–Whitney Bounded Hölder Extension -/

section Extension

/-- **McShane–Whitney bounded `α`-Hölder extension** (`0 < α ≤ 1`): any `K`-Hölder function
bounded in absolute value by `M` on a subset `s` extends globally with the same Hölder constant
`K` and uniform bound `M`. -/
theorem exists_holderWith_extension {X : Type*} [PseudoMetricSpace X]
    {α K : ℝ≥0} {M : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    {s : Set X} {g : X → ℝ} (hg : HolderOnWith K α g s) (hgM : ∀ x ∈ s, |g x| ≤ M) :
    ∃ G : X → ℝ, HolderWith K α G ∧ (∀ x, |G x| ≤ M) ∧ ∀ x ∈ s, G x = g x := by
  by_cases hs : s.Nonempty
  · let S : X → Set ℝ := fun y ↦ (fun a : X ↦ g a + (K : ℝ) * dist y a ^ (α : ℝ)) '' s
    let h : X → ℝ := fun y ↦ sInf (S y)
    let G : X → ℝ := fun y ↦ max (-M) (min M (h y))
    have hS_ne : ∀ y : X, (S y).Nonempty := fun y ↦ hs.image _
    have hbdd : ∀ y : X, BddBelow (S y) := fun y ↦
      ⟨-M, by
        rintro _ ⟨a, ha, rfl⟩
        have hga : -M ≤ g a := neg_le_of_abs_le (hgM a ha)
        have hk : 0 ≤ (K : ℝ) * dist y a ^ (α : ℝ) := by positivity
        linarith⟩
    have hh_sub : ∀ x y : X, h x - h y ≤ (K : ℝ) * dist x y ^ (α : ℝ) := fun x y ↦ by
      rw [sub_le_iff_le_add]
      have hle : ∀ a ∈ s, h x ≤ g a + (K : ℝ) * dist y a ^ (α : ℝ) +
          (K : ℝ) * dist x y ^ (α : ℝ) := fun a ha ↦ by
        have h1 : h x ≤ g a + (K : ℝ) * dist x a ^ (α : ℝ) :=
          csInf_le (hbdd x) ⟨a, ha, rfl⟩
        have h2 : dist x a ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) + dist y a ^ (α : ℝ) :=
          (Real.rpow_le_rpow dist_nonneg (dist_triangle x y a) α.coe_nonneg).trans
            (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg α.coe_nonneg
              (by exact_mod_cast hα1))
        have h3 : (K : ℝ) * dist x a ^ (α : ℝ) ≤
            (K : ℝ) * (dist x y ^ (α : ℝ) + dist y a ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        linarith
      have hci : h x - (K : ℝ) * dist x y ^ (α : ℝ) ≤ h y := by
        refine le_csInf (hS_ne y) ?_
        rintro _ ⟨a, ha, rfl⟩
        exact sub_le_iff_le_add.2 (hle a ha)
      linarith
    have hG_lip : ∀ x y : X, |G x - G y| ≤ |h x - h y| := fun x y ↦ by
      have h1 : |max (-M) (min M (h x)) - max (-M) (min M (h y))| ≤
          |min M (h x) - min M (h y)| := by
        rw [max_comm (-M) (min M (h x)), max_comm (-M) (min M (h y))]
        exact abs_max_sub_max_le_abs _ _ (-M)
      have h2 : |min M (h x) - min M (h y)| ≤ |h x - h y| := by
        rw [abs_le]
        constructor <;>
        · rcases le_total M (h x) with hx | hx <;> rcases le_total M (h y) with hy | hy <;>
            simp only [min_eq_left, min_eq_right, hx, hy] <;>
            linarith [le_abs_self (h x - h y), neg_le_abs (h x - h y)]
      exact h1.trans h2
    refine ⟨G, holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_),
      fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Real.dist_eq]
      refine (hG_lip x y).trans (abs_sub_le_iff.2 ⟨hh_sub x y, ?_⟩)
      simpa only [dist_comm] using hh_sub y x
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · have hh_eq : h x = g x := by
        apply le_antisymm
        · have h1 : h x ≤ g x + (K : ℝ) * dist x x ^ (α : ℝ) :=
            csInf_le (hbdd x) ⟨x, hx, rfl⟩
          have h0 : dist x x ^ (α : ℝ) = 0 := by
            rw [dist_self, Real.zero_rpow (by exact_mod_cast hα.ne')]
          rw [h0, mul_zero, add_zero] at h1
          exact h1
        · refine le_csInf (hS_ne x) ?_
          rintro _ ⟨a, ha, rfl⟩
          have hd := hg.dist_le hx ha
          rw [Real.dist_eq] at hd
          linarith [(abs_le.1 hd).2]
      have hgx := abs_le.1 (hgM x hx)
      simp only [G, hh_eq, min_eq_right hgx.2, max_eq_right hgx.1]
  · rw [not_nonempty_iff_eq_empty] at hs
    subst hs
    refine ⟨fun _ ↦ 0, holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ by
        simp only [dist_self]
        positivity),
      fun _ ↦ by simpa using hM, fun _ h ↦ h.elim⟩

end Extension

/-! ## Hyperplane Reflection and Bilinear-Multilinear Norm Equivalence -/

section Reflection

/-- Isometric reflection across `{x 0 = 0}` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
def MongeAmpere.reflect0 (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun x := WithLp.toLp 2 fun i ↦ if i = 0 then -x 0 else x i
  invFun x := WithLp.toLp 2 fun i ↦ if i = 0 then -x 0 else x i
  left_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  right_inv x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  map_add' x y := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
    ring
  map_smul' c x := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0 <;> simp [hi]

open MongeAmpere (reflect0)

@[simp]
theorem MongeAmpere.reflect0_apply_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    reflect0 m x 0 = -x 0 := by
  simp [reflect0]

open MongeAmpere (reflect0_apply_zero)

@[simp]
theorem reflect0_apply_succ (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    reflect0 m x i.succ = x i.succ := by
  simp [reflect0, Fin.succ_ne_zero]

@[simp]
theorem reflect0_reflect0 (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    reflect0 m (reflect0 m x) = x :=
  (reflect0 m).symm_apply_apply x

theorem reflect0_eq_self_of_zero {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x 0 = 0) :
    reflect0 m x = x := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [reflect0_apply_zero, hx]
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact reflect0_apply_succ m x j

theorem reflect0_single_zero (m : ℕ) :
    reflect0 m (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) =
      -EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [reflect0, EuclideanSpace.single]
  · simp [reflect0, hi, EuclideanSpace.single]

theorem reflect0_single_succ (m : ℕ) (j : Fin m) :
    reflect0 m (EuclideanSpace.single j.succ (1 : ℝ)) =
      EuclideanSpace.single j.succ (1 : ℝ) := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [reflect0, EuclideanSpace.single, Fin.succ_ne_zero]
  · simp [reflect0, hi, EuclideanSpace.single]

/-- Odd reflection of a scalar function across `{x 0 = 0}`. -/
def MongeAmpere.oddReflect {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if 0 ≤ x 0 then u x else -u (reflect0 m x)

open MongeAmpere (oddReflect)

theorem oddReflect_of_nonneg {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x 0) :
    oddReflect u x = u x := by simp [oddReflect, hx]

theorem oddReflect_of_neg {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x 0 < 0) :
    oddReflect u x = -u (reflect0 m x) := by simp [oddReflect, not_le.2 hx]

theorem oddReflect_of_nonpos {m : ℕ} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x 0 ≤ 0) (hu0 : x 0 = 0 → u x = 0) :
    oddReflect u x = -u (reflect0 m x) := by
  rcases hx.eq_or_lt with h0 | hlt
  · rw [oddReflect_of_nonneg u h0.ge, reflect0_eq_self_of_zero h0, hu0 h0, neg_zero]
  · exact oddReflect_of_neg u hlt

/-- **Odd reflection preserves Hölder continuity up to a factor of `2`** on any convex
`reflect0`-invariant set `S`, provided `u = 0` on `S ∩ {x 0 = 0}`. -/
theorem holderOnWith_oddReflect {m : ℕ} {α K : ℝ≥0}
    {S : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hS_conv : Convex ℝ S) (hS_sym : ∀ x ∈ S, reflect0 m x ∈ S)
    (hu_hol : HolderOnWith K α u (S ∩ {x | 0 ≤ x 0}))
    (hu_zero : ∀ x ∈ S, x 0 = 0 → u x = 0) :
    HolderOnWith (2 * K) α (oddReflect u) S := by
  have hcross : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ x 0 → y 0 < 0 →
      dist (oddReflect u x) (oddReflect u y) ≤ (2 * K : ℝ≥0) * dist x y ^ (α : ℝ) := by
    intro x hx y hy hx0 hy0
    have hden : 0 < x 0 - y 0 := by linarith
    let t : ℝ := x 0 / (x 0 - y 0)
    have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
    let z : EuclideanSpace ℝ (Fin (m + 1)) := (1 - t) • x + t • y
    have hzS : z ∈ S := hS_conv hx hy (by linarith) ht0 (by ring)
    have hz0 : z 0 = 0 := by
      simp only [z, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden.ne']
      ring
    have hz_mem : z ∈ S ∩ {w | 0 ≤ w 0} := ⟨hzS, hz0.ge⟩
    have hRy_mem : reflect0 m y ∈ S ∩ {w | 0 ≤ w 0} :=
      ⟨hS_sym y hy, by simp only [mem_ofPred_eq, reflect0_apply_zero]; linarith⟩
    have hxz : dist x z ≤ dist x y := by
      have hsub : x - z = t • (x - y) := by
        simp only [z]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg ht1
    have hRyz : dist (reflect0 m y) z ≤ dist x y := by
      have h1 : dist (reflect0 m y) z = dist y z := by
        conv_lhs => rw [← reflect0_eq_self_of_zero hz0]
        exact (reflect0 m).dist_map y z
      have hsub : y - z = (1 - t) • (y - x) := by
        simp only [z]
        module
      rw [h1, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        ← dist_eq_norm, dist_comm]
      exact mul_le_of_le_one_left dist_nonneg (by linarith)
    rw [oddReflect_of_nonneg u hx0, oddReflect_of_neg u hy0, Real.dist_eq, sub_neg_eq_add]
    have h1 := hu_hol.dist_le ⟨hx, hx0⟩ hz_mem
    have h2 := hu_hol.dist_le hRy_mem hz_mem
    rw [Real.dist_eq, hu_zero z hzS hz0, sub_zero] at h1 h2
    calc |u x + u (reflect0 m y)|
        ≤ |u x| + |u (reflect0 m y)| := abs_add_le _ _
      _ ≤ (K : ℝ) * dist x z ^ (α : ℝ) + (K : ℝ) * dist (reflect0 m y) z ^ (α : ℝ) :=
          add_le_add h1 h2
      _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) + (K : ℝ) * dist x y ^ (α : ℝ) := by gcongr
      _ = ((2 * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  by_cases hx0 : 0 ≤ x 0 <;> by_cases hy0 : 0 ≤ y 0
  · rw [oddReflect_of_nonneg u hx0, oddReflect_of_nonneg u hy0]
    have h := hu_hol.dist_le ⟨hx, hx0⟩ ⟨hy, hy0⟩
    have hle : (K : ℝ) ≤ (2 * K : ℝ≥0) := by push_cast; linarith [K.coe_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact hcross x hx y hy hx0 (not_le.1 hy0)
  · rw [dist_comm, dist_comm x y]
    exact hcross y hy x hx hy0 (not_le.1 hx0)
  · rw [oddReflect_of_neg u (not_le.1 hx0), oddReflect_of_neg u (not_le.1 hy0), dist_neg_neg]
    have hRx : reflect0 m x ∈ S ∩ {w | 0 ≤ w 0} :=
      ⟨hS_sym x hx, by simp only [mem_ofPred_eq, reflect0_apply_zero]; linarith [not_le.1 hx0]⟩
    have hRy : reflect0 m y ∈ S ∩ {w | 0 ≤ w 0} :=
      ⟨hS_sym y hy, by simp only [mem_ofPred_eq, reflect0_apply_zero]; linarith [not_le.1 hy0]⟩
    have h := hu_hol.dist_le hRx hRy
    rw [(reflect0 m).dist_map] at h
    have hle : (K : ℝ) ≤ (2 * K : ℝ≥0) := by push_cast; linarith [K.coe_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hle (by positivity))

/-- Continuous linear map conjugating a bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` by a continuous
linear map `L : E →L[ℝ] E`, producing `(a, b) ↦ B (L a) (L b)`. -/
def conjBilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip L)).comp
    ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip L)

@[simp]
theorem conjBilinear_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E) :
    conjBilinear L B a b = B (L a) (L b) := by
  simp [conjBilinear]

theorem norm_conjBilinear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖conjBilinear L B‖ ≤ ‖L‖ ^ 2 * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  rw [conjBilinear_apply]
  calc ‖B (L a) (L b)‖ ≤ ‖B‖ * ‖L a‖ * ‖L b‖ := B.le_opNorm₂ (L a) (L b)
    _ ≤ ‖B‖ * (‖L‖ * ‖a‖) * (‖L‖ * ‖b‖) := by
        gcongr
        · exact L.le_opNorm a
        · exact L.le_opNorm b
    _ = ‖L‖ ^ 2 * ‖B‖ * ‖a‖ * ‖b‖ := by ring

/-- Isometric equality between the operator norm of a `2`-multilinear form `M` and its curried
bilinear form `B`. -/
theorem norm_multilinear2_eq_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E [×2]→L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v : Fin 2 → E, M v = B (v 0) (v 1)) : ‖M‖ = ‖B‖ := by
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    rw [h v, Fin.prod_univ_two, ← mul_assoc]
    exact B.le_opNorm₂ (v 0) (v 1)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    have hm := M.le_opNorm ![a, b]
    simpa [h, Fin.prod_univ_two, mul_assoc] using hm

theorem norm_iteratedFDeriv_two_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ :=
  norm_multilinear2_eq_bilinear _ _ fun v ↦ iteratedFDeriv_two_apply u x v

theorem dist_iteratedFDeriv_two_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : E → ℝ) (x y : E) :
    dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) =
      dist (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y) := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_multilinear2_eq_bilinear _ _ fun v ↦ by
    simp only [sub_apply, iteratedFDeriv_two_apply]

end Reflection

/-! ## Tangential Vanishing and Classical `C²` Odd Reflection -/

section ClassicalOddReflection

open MongeAmpere (reflect0 reflect0_apply_zero oddReflect)

private theorem tangential_deriv_eq_zero_aux {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {g' : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hg_cont : ContinuousOn g (U ∩ {z | 0 ≤ z 0}))
    (hg'_cont : ContinuousOn g' (U ∩ {z | 0 ≤ z 0}))
    (hg_diff : ∀ z ∈ U, 0 < z 0 → HasFDerivAt g (g' z) z)
    (hg_zero : ∀ z ∈ U, z 0 = 0 → g z = 0)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hxU : x ∈ U) (hx0 : x 0 = 0)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hv0 : v 0 = 0) :
    g' x v = 0 := by
  by_contra hne
  set η : ℝ := |g' x v|
  have hη : 0 < η := abs_pos.2 hne
  have hcont_at : ContinuousWithinAt (fun z ↦ g' z v) (U ∩ {z | 0 ≤ z 0}) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp_continuousWithinAt
      (hg'_cont x ⟨hxU, hx0.ge⟩)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU x hxU
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨r₂, hr₂, hr₂_le⟩ := hcont_at (η / 2) (half_pos hη)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  set s : ℝ := r / (4 * (‖v‖ + 1))
  have hs : 0 < s := by positivity
  have hsv_norm : ‖s • v‖ < r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have h1 : ‖v‖ < ‖v‖ + 1 := by linarith
    have h2 : s * ‖v‖ < s * (‖v‖ + 1) := mul_lt_mul_of_pos_left h1 hs
    have h3 : s * (‖v‖ + 1) = r / 4 := by
      dsimp only [s]
      field_simp
    linarith
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  have hbound : ∀ t ∈ Ioo (0 : ℝ) (r / 2),
      |(g (x + t • e0 + s • v) - g (x + t • e0)) / s - g' x v| ≤ η / 2 := fun t ht ↦ by
    let φ : ℝ → ℝ := fun τ ↦ g (x + t • e0 + τ • v)
    have hmem : ∀ τ ∈ Icc (0 : ℝ) s, x + t • e0 + τ • v ∈ ball x r ∧
        0 < (x + t • e0 + τ • v) 0 := fun τ hτ ↦ by
      have hdist : dist (x + t • e0 + τ • v) x < r := by
        rw [dist_eq_norm]
        have hsub : x + t • e0 + τ • v - x = t • e0 + τ • v := by abel
        rw [hsub]
        have hτv : ‖τ • v‖ ≤ ‖s • v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hτ.1, abs_of_pos hs]
          exact mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
        calc ‖t • e0 + τ • v‖ ≤ ‖t • e0‖ + ‖τ • v‖ := norm_add_le _ _
          _ = t + ‖τ • v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, he0_norm, mul_one]
          _ < r / 2 + r / 2 := add_lt_add ht.2 (hτv.trans_lt hsv_norm)
          _ = r := add_halves r
      have hpos0 : 0 < (x + t • e0 + τ • v) 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, hv0, he0_zero]
        linarith [ht.1]
      exact ⟨hdist, hpos0⟩
    have hderiv : ∀ τ ∈ Icc (0 : ℝ) s,
        HasDerivAt φ (g' (x + t • e0 + τ • v) v) τ := fun τ hτ ↦ by
      obtain ⟨hball, hpos0⟩ := hmem τ hτ
      have hUmem : x + t • e0 + τ • v ∈ U :=
        hr₁U (mem_ball.2 ((mem_ball.1 hball).trans_le (min_le_left _ _)))
      have hline : HasDerivAt (fun τ' : ℝ ↦ x + t • e0 + τ' • v) v τ := by
        simpa using ((hasDerivAt_id τ).smul_const v).const_add (x + t • e0)
      simpa only [φ, Function.comp_def] using (hg_diff _ hUmem hpos0).comp_hasDerivAt τ hline
    have hcont_φ : ContinuousOn φ (Icc 0 s) := fun τ hτ ↦
      (hderiv τ hτ).continuousAt.continuousWithinAt
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun τ ↦ g' (x + t • e0 + τ • v) v) hs hcont_φ (fun τ hτ ↦ hderiv τ (Ioo_subset_Icc_self hτ))
    obtain ⟨hball, hpos0⟩ := hmem τ (Ioo_subset_Icc_self hτ)
    have hUmem : x + t • e0 + τ • v ∈ U :=
      hr₁U (mem_ball.2 ((mem_ball.1 hball).trans_le (min_le_left _ _)))
    have hr2 : dist (x + t • e0 + τ • v) x < r₂ :=
      (mem_ball.1 hball).trans_le (min_le_right _ _)
    have hdist_val := hr₂_le ⟨hUmem, hpos0.le⟩ hr2
    rw [Real.dist_eq] at hdist_val
    have hφs : φ s = g (x + t • e0 + s • v) := rfl
    have hφ0 : φ 0 = g (x + t • e0) := by simp [φ]
    rw [sub_zero, hφs, hφ0] at hslope
    rw [← hslope]
    exact hdist_val.le
  -- Pass to the limit `t → 0⁺` using continuity of `g` at `x + s • v` and `x`.
  have hxsv_U : x + s • v ∈ U := by
    refine hr₁U (mem_ball.2 ?_)
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hsv_norm.trans_le (by linarith [min_le_left r₁ r₂])
  have hxsv_0 : (x + s • v) 0 = 0 := by
    simp [hx0, hv0]
  have htend1 : Tendsto (fun t : ℝ ↦ g (x + t • e0 + s • v)) (𝓝[>] 0) (𝓝 (g (x + s • v))) := by
    refine (hg_cont (x + s • v) ⟨hxsv_U, hxsv_0.ge⟩).tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ x + t • e0 + s • v) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with t ht
      refine ⟨hr₁U (mem_ball.2 ?_), ?_⟩
      · rw [dist_eq_norm]
        have hsub : x + t • e0 + s • v - x = t • e0 + s • v := by abel
        rw [hsub]
        calc ‖t • e0 + s • v‖ ≤ ‖t • e0‖ + ‖s • v‖ := norm_add_le _ _
          _ = t + ‖s • v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, he0_norm, mul_one]
          _ < r / 2 + r / 2 := add_lt_add ht.2 hsv_norm
          _ = r := add_halves r
          _ ≤ r₁ := min_le_left _ _
      · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hx0, hv0, he0_zero]
        linarith [ht.1]
  have htend2 : Tendsto (fun t : ℝ ↦ g (x + t • e0)) (𝓝[>] 0) (𝓝 (g x)) := by
    refine (hg_cont x ⟨hxU, hx0.ge⟩).tendsto.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ x + t • e0) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with t ht
      refine ⟨hr₁U (mem_ball.2 ?_), ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht.1, he0_norm, mul_one]
        linarith [ht.2, min_le_left r₁ r₂]
      · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0, he0_zero]
        linarith [ht.1]
  have htend : Tendsto (fun t : ℝ ↦ |(g (x + t • e0 + s • v) - g (x + t • e0)) / s - g' x v|)
      (𝓝[>] 0) (𝓝 |(g (x + s • v) - g x) / s - g' x v|) :=
    (((htend1.sub htend2).div_const s).sub tendsto_const_nhds).abs
  have hle : |(g (x + s • v) - g x) / s - g' x v| ≤ η / 2 :=
    le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hr)) hbound)
  rw [hg_zero (x + s • v) hxsv_U hxsv_0, hg_zero x hxU hx0, sub_self, zero_div, zero_sub,
    abs_neg] at hle
  linarith

/-- If `u` is `C²` on `U ∩ {x 0 > 0}`, its derivatives through order `2` extend continuously to
`U ∩ {x 0 ≥ 0}`, and `u = 0` on `U ∩ {x 0 = 0}`, then every tangential first derivative and every
tangential-tangential second derivative vanishes on `U ∩ {x 0 = 0}`. -/
theorem tangential_deriv_eq_zero_of_eq_zero_on_hyperplane {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {u₂ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hu : ContDiffOn ℝ 2 u (U ∩ {z | 0 < z 0}))
    (hu_cont : ContinuousOn u (U ∩ {z | 0 ≤ z 0}))
    (hu1_cont : ContinuousOn u₁ (U ∩ {z | 0 ≤ z 0}))
    (hu2_cont : ContinuousOn u₂ (U ∩ {z | 0 ≤ z 0}))
    (hu1_eq : ∀ z ∈ U, 0 < z 0 → fderiv ℝ u z = u₁ z)
    (hu2_eq : ∀ z ∈ U, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z)
    (hu_zero : ∀ z ∈ U, z 0 = 0 → u z = 0) :
    (∀ x ∈ U, x 0 = 0 → ∀ v : EuclideanSpace ℝ (Fin (m + 1)), v 0 = 0 → u₁ x v = 0) ∧
    (∀ x ∈ U, x 0 = 0 → ∀ v w : EuclideanSpace ℝ (Fin (m + 1)), v 0 = 0 → w 0 = 0 →
      u₂ x v w = 0) := by
  have hUpos : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0}) :=
    hU.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
  have hdiff1 : ∀ z ∈ U, 0 < z 0 → HasFDerivAt u (u₁ z) z := fun z hzU hz0 ↦ by
    rw [← hu1_eq z hzU hz0]
    exact ((hu.differentiableOn (by norm_num)).differentiableAt
      (hUpos.mem_nhds ⟨hzU, hz0⟩)).hasFDerivAt
  have htang1 : ∀ x ∈ U, x 0 = 0 → ∀ v : EuclideanSpace ℝ (Fin (m + 1)), v 0 = 0 →
      u₁ x v = 0 := fun x hxU hx0 v hv0 ↦
    tangential_deriv_eq_zero_aux hU hu_cont hu1_cont hdiff1 hu_zero hxU hx0 v hv0
  refine ⟨htang1, fun x hxU hx0 v w hv0 hw0 ↦ ?_⟩
  have hg_cont : ContinuousOn (fun z ↦ u₁ z w) (U ∩ {z | 0 ≤ z 0}) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp_continuousOn hu1_cont
  let evW : (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) ℝ) (ContinuousLinearMap.apply ℝ ℝ w)
  have hg'_cont : ContinuousOn (fun z ↦ evW (u₂ z)) (U ∩ {z | 0 ≤ z 0}) :=
    evW.continuous.comp_continuousOn hu2_cont
  have hdiff2 : ∀ z ∈ U, 0 < z 0 → HasFDerivAt (fun y ↦ u₁ y w) (evW (u₂ z)) z :=
    fun z hzU hz0 ↦ by
      have hfd : HasFDerivAt (fderiv ℝ u) (u₂ z) z := by
        rw [← hu2_eq z hzU hz0]
        exact (((hu.fderiv_of_isOpen hUpos (by norm_num)).differentiableOn one_ne_zero)
          |>.differentiableAt (hUpos.mem_nhds ⟨hzU, hz0⟩)).hasFDerivAt
      have hev : u₁ =ᶠ[𝓝 z] fderiv ℝ u := by
        filter_upwards [hUpos.mem_nhds ⟨hzU, hz0⟩] with y hy
        exact (hu1_eq y hy.1 hy.2).symm
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z
        (hfd.congr_of_eventuallyEq hev)
      exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  exact tangential_deriv_eq_zero_aux hU hg_cont hg'_cont hdiff2
    (fun z hzU hz0 ↦ htang1 z hzU hz0 w hw0) hxU hx0 v hv0

/-- Helper: continuity on an open set `U` from continuity on `U ∩ {x 0 ≥ 0}` and `U ∩ {x 0 ≤ 0}`
with agreement on `U ∩ {x 0 = 0}`. -/
private theorem continuousOn_piecewise_hyperplane {m : ℕ} {F : Type*} [TopologicalSpace F]
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {f_pos f_neg : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (h_pos : ContinuousOn f_pos (U ∩ {z | 0 ≤ z 0}))
    (h_neg : ContinuousOn f_neg (U ∩ {z | z 0 ≤ 0}))
    (hagree : ∀ z ∈ U, z 0 = 0 → f_pos z = f_neg z) :
    ContinuousOn (fun z ↦ if 0 ≤ z 0 then f_pos z else f_neg z) U := by
  let g : EuclideanSpace ℝ (Fin (m + 1)) → F := fun z ↦ if 0 ≤ z 0 then f_pos z else f_neg z
  have hg_pos : ContinuousOn g (U ∩ {z | 0 ≤ z 0}) :=
    h_pos.congr fun z hz ↦ by
      have hz2 : 0 ≤ z 0 := hz.2
      simp [g, hz2]
  have hg_neg : ContinuousOn g (U ∩ {z | z 0 ≤ 0}) :=
    h_neg.congr fun z hz ↦ by
      by_cases h0 : 0 ≤ z 0
      · simp only [g, ite_eq_left, h0, hagree z hz.1 (le_antisymm hz.2 h0)]
      · simp [g, h0]
  have hunion : (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ z 0}) ∪
      (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | z 0 ≤ 0}) = U := by
    ext z
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, ← and_or_left, le_total, and_true]
  intro x hx
  have h1 : ContinuousWithinAt g (U ∩ {z | 0 ≤ z 0}) x := by
    by_cases hx0 : 0 ≤ x 0
    · exact hg_pos x ⟨hx, hx0⟩
    · have hnot : x ∉ closure (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ z 0}) := by
        intro hmem
        have hcl : closure (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ z 0}) ⊆
            {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ z 0} :=
          closure_minimal inter_subset_right
            (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
        exact hx0 (hcl hmem)
      exact continuousWithinAt_of_notMem_closure hnot
  have h2 : ContinuousWithinAt g (U ∩ {z | z 0 ≤ 0}) x := by
    by_cases hx0 : x 0 ≤ 0
    · exact hg_neg x ⟨hx, hx0⟩
    · have hnot : x ∉ closure (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | z 0 ≤ 0}) := by
        intro hmem
        have hcl : closure (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | z 0 ≤ 0}) ⊆
            {z : EuclideanSpace ℝ (Fin (m + 1)) | z 0 ≤ 0} :=
          closure_minimal inter_subset_right
            (isClosed_le (EuclideanSpace.proj (0 : Fin (m + 1))).continuous continuous_const)
        exact hx0 (hcl hmem)
      exact continuousWithinAt_of_notMem_closure hnot
  simpa only [hunion] using h1.union h2

/-- **Removable hyperplane differentiability**: if `f` and `f'` are continuous on an open set
`U ⊆ ℝ^{m+1}` and `HasFDerivAt f (f' y) y` holds whenever `y ∈ U` and `y 0 ≠ 0`, then
`HasFDerivAt f (f' x) x` holds at EVERY `x ∈ U` (including on the hyperplane `{x 0 = 0}`). -/
theorem hasFDerivAt_of_hyperplane_compl {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    {f' : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F}
    (hf : ContinuousOn f U) (hf' : ContinuousOn f' U)
    (hdiff : ∀ y ∈ U, y 0 ≠ 0 → HasFDerivAt f (f' y) y)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ U) :
    HasFDerivAt f (f' x) x := by
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_zero : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU x hx
  have hf'_at : ContinuousAt f' x := hf'.continuousAt (hU.mem_nhds hx)
  obtain ⟨r₂, hr₂, hr₂_le⟩ := Metric.continuousAt_iff.1 hf'_at c hc
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrU : ball x r ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hr₁U
  let g : EuclideanSpace ℝ (Fin (m + 1)) → F := fun w ↦ f w - f' x w
  have hg_cont : ContinuousOn g (ball x r) :=
    (hf.mono hrU).sub (f' x).continuous.continuousOn
  have hg_diff : ∀ w ∈ ball x r, w 0 ≠ 0 → ‖fderiv ℝ g w‖ ≤ c ∧ DifferentiableAt ℝ g w :=
    fun w hw hw0 ↦ by
      have hfd : HasFDerivAt g (f' w - f' x) w := (hdiff w (hrU hw) hw0).sub (f' x).hasFDerivAt
      refine ⟨?_, hfd.differentiableAt⟩
      rw [hfd.fderiv, ← dist_eq_norm]
      exact (hr₂_le ((mem_ball.1 hw).trans_le (min_le_right _ _))).le
  have hsame : ∀ sgn : ℝ, |sgn| = 1 → ∀ a ∈ ball x r, ∀ b ∈ ball x r,
      0 ≤ sgn * a 0 → 0 ≤ sgn * b 0 → ‖g b - g a‖ ≤ c * ‖b - a‖ :=
    fun sgn hsgn a ha b hb ha0 hb0 ↦ by
      set ε₀ : ℝ := min (r - dist a x) (r - dist b x)
      have hε₀ : 0 < ε₀ := lt_min (sub_pos.2 (mem_ball.1 ha)) (sub_pos.2 (mem_ball.1 hb))
      have hle_t : ∀ t ∈ Ioo (0 : ℝ) ε₀,
          ‖g (b + (t * sgn) • e0) - g (a + (t * sgn) • e0)‖ ≤ c * ‖b - a‖ := fun t ht ↦ by
        let a' : EuclideanSpace ℝ (Fin (m + 1)) := a + (t * sgn) • e0
        let b' : EuclideanSpace ℝ (Fin (m + 1)) := b + (t * sgn) • e0
        have ha' : a' ∈ ball x r := by
          rw [mem_ball]
          calc dist a' x ≤ dist a' a + dist a x := dist_triangle _ _ _
            _ = t + dist a x := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
                  abs_of_pos ht.1, hsgn, mul_one, he0_norm, mul_one]
            _ < r := by linarith [ht.2, min_le_left (r - dist a x) (r - dist b x)]
        have hb' : b' ∈ ball x r := by
          rw [mem_ball]
          calc dist b' x ≤ dist b' b + dist b x := dist_triangle _ _ _
            _ = t + dist b x := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
                  abs_of_pos ht.1, hsgn, mul_one, he0_norm, mul_one]
            _ < r := by linarith [ht.2, min_le_right (r - dist a x) (r - dist b x)]
        have hseg : ∀ w ∈ segment ℝ a' b', w ∈ ball x r ∧ w 0 ≠ 0 := fun w hw ↦ by
          refine ⟨(convex_ball x r).segment_subset ha' hb' hw, ?_⟩
          obtain ⟨u₁, u₂, hu₁, hu₂, hsum, rfl⟩ := hw
          have hsq : sgn * sgn = 1 := by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hsgn with h1 | h1 <;> simp [h1]
          have hpos : 0 < sgn * (u₁ • a' + u₂ • b') 0 := by
            simp only [a', b', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_zero, mul_one]
            have hlin : sgn * (u₁ * (a 0 + t * sgn) + u₂ * (b 0 + t * sgn)) =
                u₁ * (sgn * a 0) + u₂ * (sgn * b 0) + (u₁ + u₂) * t * (sgn * sgn) := by ring
            rw [hlin, hsum, hsq, one_mul, mul_one]
            have : 0 ≤ u₁ * (sgn * a 0) + u₂ * (sgn * b 0) :=
              add_nonneg (mul_nonneg hu₁ ha0) (mul_nonneg hu₂ hb0)
            linarith [ht.1]
          intro h0
          rw [h0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := segment ℝ a' b') (f := g)
          (fun w hw ↦ (hg_diff w (hseg w hw).1 (hseg w hw).2).2)
          (fun w hw ↦ (hg_diff w (hseg w hw).1 (hseg w hw).2).1)
          (convex_segment a' b') (left_mem_segment ℝ a' b') (right_mem_segment ℝ a' b')
        have hsub' : b' - a' = b - a := by simp only [a', b']; abel
        rwa [hsub'] at hmv
      have ht1 : Tendsto (fun t : ℝ ↦ g (b + (t * sgn) • e0)) (𝓝[>] 0) (𝓝 (g b)) := by
        have hc' : Continuous (fun t : ℝ ↦ b + (t * sgn) • e0) := by fun_prop
        have hc'0 : Tendsto (fun t : ℝ ↦ b + (t * sgn) • e0) (𝓝 0) (𝓝 b) := by
          simpa using hc'.tendsto 0
        have hg_at : ContinuousAt g b := hg_cont.continuousAt (isOpen_ball.mem_nhds hb)
        exact (hg_at.tendsto.comp hc'0).mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t : ℝ ↦ g (a + (t * sgn) • e0)) (𝓝[>] 0) (𝓝 (g a)) := by
        have hc' : Continuous (fun t : ℝ ↦ a + (t * sgn) • e0) := by fun_prop
        have hc'0 : Tendsto (fun t : ℝ ↦ a + (t * sgn) • e0) (𝓝 0) (𝓝 a) := by
          simpa using hc'.tendsto 0
        have hg_at : ContinuousAt g a := hg_cont.continuousAt (isOpen_ball.mem_nhds ha)
        exact (hg_at.tendsto.comp hc'0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto (ht1.sub ht2).norm
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₀) hle_t)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (m + 1))) hr] with h hh
  have hx_mem : x ∈ ball x r := mem_ball_self hr
  have hxh_mem : x + h ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [mem_ball, dist_eq_norm] using hh
  have hgoal : ‖g (x + h) - g x‖ ≤ c * ‖(x + h) - x‖ := by
    by_cases hx0 : 0 ≤ x 0 <;> by_cases hxh0 : 0 ≤ (x + h) 0
    · exact hsame 1 (by simp) x hx_mem (x + h) hxh_mem (by linarith) (by linarith)
    · have hden : 0 < x 0 - (x + h) 0 := by linarith
      have hh0 : h 0 ≠ 0 := by
        intro h0
        simp only [PiLp.add_apply, h0, add_zero, sub_self] at hden
        exact lt_irrefl 0 hden
      let t : ℝ := x 0 / (x 0 - (x + h) 0)
      have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
      let z : EuclideanSpace ℝ (Fin (m + 1)) := (1 - t) • x + t • (x + h)
      have hz_mem : z ∈ ball x r := (convex_ball x r) hx_mem hxh_mem (by linarith) ht0 (by ring)
      have hz0 : z 0 = 0 := by
        simp only [z, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hh0]
        ring
      have h1 := hsame 1 (by simp) x hx_mem z hz_mem (by linarith) (by simp [hz0])
      have h2 := hsame (-1) (by simp) z hz_mem (x + h) hxh_mem (by simp [hz0]) (by linarith)
      have hzx : z - x = t • ((x + h) - x) := by simp only [z]; module
      have hxz' : (x + h) - z = (1 - t) • ((x + h) - x) := by simp only [z]; module
      have hnorm_sum : ‖(x + h) - z‖ + ‖z - x‖ = ‖(x + h) - x‖ := by
        rw [hxz', hzx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        ring
      calc ‖g (x + h) - g x‖ = ‖(g (x + h) - g z) + (g z - g x)‖ := by abel_nf
        _ ≤ ‖g (x + h) - g z‖ + ‖g z - g x‖ := norm_add_le _ _
        _ ≤ c * ‖(x + h) - z‖ + c * ‖z - x‖ := add_le_add h2 h1
        _ = c * (‖(x + h) - z‖ + ‖z - x‖) := by ring
        _ = c * ‖(x + h) - x‖ := by rw [hnorm_sum]
    · have hden : 0 < (x + h) 0 - x 0 := by linarith
      have hh0 : h 0 ≠ 0 := by
        intro h0
        simp only [PiLp.add_apply, h0, add_zero, sub_self] at hden
        exact lt_irrefl 0 hden
      let t : ℝ := (-x 0) / ((x + h) 0 - x 0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
      let z : EuclideanSpace ℝ (Fin (m + 1)) := (1 - t) • x + t • (x + h)
      have hz_mem : z ∈ ball x r := (convex_ball x r) hx_mem hxh_mem (by linarith) ht0 (by ring)
      have hz0 : z 0 = 0 := by
        simp only [z, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hh0]
        ring
      have h1 := hsame (-1) (by simp) x hx_mem z hz_mem (by linarith) (by simp [hz0])
      have h2 := hsame 1 (by simp) z hz_mem (x + h) hxh_mem (by simp [hz0]) (by linarith)
      have hzx : z - x = t • ((x + h) - x) := by simp only [z]; module
      have hxz' : (x + h) - z = (1 - t) • ((x + h) - x) := by simp only [z]; module
      have hnorm_sum : ‖(x + h) - z‖ + ‖z - x‖ = ‖(x + h) - x‖ := by
        rw [hxz', hzx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        ring
      calc ‖g (x + h) - g x‖ = ‖(g (x + h) - g z) + (g z - g x)‖ := by abel_nf
        _ ≤ ‖g (x + h) - g z‖ + ‖g z - g x‖ := norm_add_le _ _
        _ ≤ c * ‖(x + h) - z‖ + c * ‖z - x‖ := add_le_add h2 h1
        _ = c * (‖(x + h) - z‖ + ‖z - x‖) := by ring
        _ = c * ‖(x + h) - x‖ := by rw [hnorm_sum]
    · exact hsame (-1) (by simp) x hx_mem (x + h) hxh_mem (by linarith) (by linarith)
  have heq : f (x + h) - f x - f' x h = g (x + h) - g x := by
    simp only [g, map_add]
    abel
  rw [heq]
  simpa using hgoal

/-- **Classical `C²` odd reflection across `{x 0 = 0}`**: if `u` is `C²` on `U ∩ {x 0 > 0}` with
continuous extensions `(u, u₁, u₂)` to `U ∩ {x 0 ≥ 0}` such that `u = 0` and `u₂ x e₀ e₀ = 0` on
`U ∩ {x 0 = 0}` (where `U` is open and `reflect0`-invariant), then `oddReflect u` is `C²` on the
entire open set `U`, with explicit reflected first and second derivatives and reflected Laplacian.
-/
theorem contDiffOn_two_oddReflect {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    (hU_sym : ∀ x ∈ U, reflect0 m x ∈ U)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {u₂ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hu : ContDiffOn ℝ 2 u (U ∩ {z | 0 < z 0}))
    (hu_cont : ContinuousOn u (U ∩ {z | 0 ≤ z 0}))
    (hu1_cont : ContinuousOn u₁ (U ∩ {z | 0 ≤ z 0}))
    (hu2_cont : ContinuousOn u₂ (U ∩ {z | 0 ≤ z 0}))
    (hu1_eq : ∀ z ∈ U, 0 < z 0 → fderiv ℝ u z = u₁ z)
    (hu2_eq : ∀ z ∈ U, 0 < z 0 → fderiv ℝ (fderiv ℝ u) z = u₂ z)
    (hu_zero : ∀ z ∈ U, z 0 = 0 → u z = 0)
    (hu2_norm_zero : ∀ z ∈ U, z 0 = 0 →
      u₂ z (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0) :
    ContDiffOn ℝ 2 (oddReflect u) U ∧
    (∀ x ∈ U, 0 ≤ x 0 → fderiv ℝ (oddReflect u) x = u₁ x) ∧
    (∀ x ∈ U, 0 ≤ x 0 → fderiv ℝ (fderiv ℝ (oddReflect u)) x = u₂ x) ∧
    (∀ x ∈ U, x 0 < 0 → fderiv ℝ (fderiv ℝ (oddReflect u)) x =
      -conjBilinear (reflect0 m).toContinuousLinearMap (u₂ (reflect0 m x))) ∧
    (∀ x ∈ U, Δ (oddReflect u) x =
      oddReflect (fun z ↦ ∑ i : Fin (m + 1),
        u₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) x) := by
  let R := (reflect0 m).toContinuousLinearMap
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  obtain ⟨htang1, htang2⟩ := tangential_deriv_eq_zero_of_eq_zero_on_hyperplane hU hu
    hu_cont hu1_cont hu2_cont hu1_eq hu2_eq hu_zero
  let f1 : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    fun x ↦ if 0 ≤ x 0 then u₁ x else -((u₁ (reflect0 m x)).comp R)
  let f2 : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    fun x ↦ if 0 ≤ x 0 then u₂ x else -conjBilinear R (u₂ (reflect0 m x))
  have hmaps : MapsTo (reflect0 m) (U ∩ {z | z 0 ≤ 0}) (U ∩ {z | 0 ≤ z 0}) := fun z hz ↦ by
    have hz2 : z 0 ≤ 0 := hz.2
    exact ⟨hU_sym z hz.1, by simp only [mem_ofPred_eq, reflect0_apply_zero]; linarith⟩
  have hf_cont : ContinuousOn (oddReflect u) U :=
    continuousOn_piecewise_hyperplane hu_cont
      ((hu_cont.comp (reflect0 m).continuous.continuousOn hmaps).neg)
      (fun z hzU hz0 ↦ by rw [reflect0_eq_self_of_zero hz0, hu_zero z hzU hz0, neg_zero])
  have hf1_cont : ContinuousOn f1 U := by
    let compR := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin (m + 1))) ℝ).flip R
    refine continuousOn_piecewise_hyperplane hu1_cont
      ((compR.continuous.comp_continuousOn
        (hu1_cont.comp (reflect0 m).continuous.continuousOn hmaps)).neg)
      (fun z hzU hz0 ↦ ?_)
    rw [reflect0_eq_self_of_zero hz0]
    apply ContinuousLinearMap.ext
    intro v
    set vt : EuclideanSpace ℝ (Fin (m + 1)) := v - v 0 • e0
    have hvt0 : vt 0 = 0 := by simp [vt, e0, EuclideanSpace.single]
    have hv_eq : v = v 0 • e0 + vt := by simp [vt]
    have hRv : reflect0 m v = -(v 0 • e0) + vt := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, reflect0_single_zero, smul_neg, reflect0_eq_self_of_zero hvt0]
    simp only [neg_apply, ContinuousLinearMap.comp_apply]
    change u₁ z v = -(u₁ z (reflect0 m v))
    conv_lhs => rw [hv_eq]
    conv_rhs => rw [hRv]
    simp only [map_add, map_neg, map_smul, smul_eq_mul, htang1 z hzU hz0 vt hvt0]
    ring
  have hf2_cont : ContinuousOn f2 U := by
    refine continuousOn_piecewise_hyperplane hu2_cont
      (((conjBilinear R).continuous.comp_continuousOn
        (hu2_cont.comp (reflect0 m).continuous.continuousOn hmaps)).neg)
      (fun z hzU hz0 ↦ ?_)
    rw [reflect0_eq_self_of_zero hz0]
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    set at' : EuclideanSpace ℝ (Fin (m + 1)) := a - a 0 • e0
    set bt' : EuclideanSpace ℝ (Fin (m + 1)) := b - b 0 • e0
    have hat0 : at' 0 = 0 := by simp [at', e0, EuclideanSpace.single]
    have hbt0 : bt' 0 = 0 := by simp [bt', e0, EuclideanSpace.single]
    have ha_eq : a = a 0 • e0 + at' := by simp [at']
    have hb_eq : b = b 0 • e0 + bt' := by simp [bt']
    have hRa : reflect0 m a = -(a 0 • e0) + at' := by
      conv_lhs => rw [ha_eq]
      rw [map_add, map_smul, reflect0_single_zero, smul_neg, reflect0_eq_self_of_zero hat0]
    have hRb : reflect0 m b = -(b 0 • e0) + bt' := by
      conv_lhs => rw [hb_eq]
      rw [map_add, map_smul, reflect0_single_zero, smul_neg, reflect0_eq_self_of_zero hbt0]
    have he0_zero2 : u₂ z e0 e0 = 0 := hu2_norm_zero z hzU hz0
    simp only [neg_apply, conjBilinear_apply]
    change u₂ z a b = -(u₂ z (reflect0 m a) (reflect0 m b))
    conv_lhs => rw [ha_eq, hb_eq]
    conv_rhs => rw [hRa, hRb]
    simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
      he0_zero2, htang2 z hzU hz0 at' bt' hat0 hbt0]
    ring
  have hUpos : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | 0 < z 0}) :=
    hU.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
  have hUneg : IsOpen (U ∩ {z : EuclideanSpace ℝ (Fin (m + 1)) | z 0 < 0}) :=
    hU.inter (isOpen_lt (EuclideanSpace.proj (0 : Fin (m + 1))).continuous continuous_const)
  have hdiff1 : ∀ x ∈ U, x 0 ≠ 0 → HasFDerivAt (oddReflect u) (f1 x) x := fun x hxU hx0 ↦ by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have hRxU : reflect0 m x ∈ U := hU_sym x hxU
      have hRx_pos : 0 < (reflect0 m x) 0 := by rw [reflect0_apply_zero]; linarith
      have hu_d : HasFDerivAt u (u₁ (reflect0 m x)) (reflect0 m x) := by
        rw [← hu1_eq _ hRxU hRx_pos]
        exact ((hu.differentiableOn (by norm_num)).differentiableAt
          (hUpos.mem_nhds ⟨hRxU, hRx_pos⟩)).hasFDerivAt
      have hcomp := (hu_d.comp x R.hasFDerivAt).neg
      have hev : oddReflect u =ᶠ[𝓝 x] fun y ↦ -u (R y) := by
        filter_upwards [hUneg.mem_nhds ⟨hxU, hneg⟩] with y hy
        exact oddReflect_of_neg u hy.2
      rw [show f1 x = -((u₁ (reflect0 m x)).comp R) by simp [f1, not_le.2 hneg]]
      exact hcomp.congr_of_eventuallyEq hev
    · have hu_d : HasFDerivAt u (u₁ x) x := by
        rw [← hu1_eq x hxU hpos]
        exact ((hu.differentiableOn (by norm_num)).differentiableAt
          (hUpos.mem_nhds ⟨hxU, hpos⟩)).hasFDerivAt
      have hev : oddReflect u =ᶠ[𝓝 x] u := by
        filter_upwards [hUpos.mem_nhds ⟨hxU, hpos⟩] with y hy
        exact oddReflect_of_nonneg u hy.2.le
      rw [show f1 x = u₁ x by simp [f1, hpos.le]]
      exact hu_d.congr_of_eventuallyEq hev
  have hdiff2 : ∀ x ∈ U, x 0 ≠ 0 → HasFDerivAt f1 (f2 x) x := fun x hxU hx0 ↦ by
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have hRxU : reflect0 m x ∈ U := hU_sym x hxU
      have hRx_pos : 0 < (reflect0 m x) 0 := by rw [reflect0_apply_zero]; linarith
      have hu1_d : HasFDerivAt u₁ (u₂ (reflect0 m x)) (reflect0 m x) := by
        have hfd : HasFDerivAt (fderiv ℝ u) (u₂ (reflect0 m x)) (reflect0 m x) := by
          rw [← hu2_eq _ hRxU hRx_pos]
          exact (((hu.fderiv_of_isOpen hUpos (by norm_num)).differentiableOn one_ne_zero)
            |>.differentiableAt (hUpos.mem_nhds ⟨hRxU, hRx_pos⟩)).hasFDerivAt
        have hev : u₁ =ᶠ[𝓝 (reflect0 m x)] fderiv ℝ u := by
          filter_upwards [hUpos.mem_nhds ⟨hRxU, hRx_pos⟩] with y hy
          exact (hu1_eq y hy.1 hy.2).symm
        exact hfd.congr_of_eventuallyEq hev
      let compR := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (EuclideanSpace ℝ (Fin (m + 1))) ℝ).flip R
      have hcomp := (compR.hasFDerivAt.comp x (hu1_d.comp x R.hasFDerivAt)).neg
      have hev : f1 =ᶠ[𝓝 x] fun y ↦ -(compR (u₁ (R y))) := by
        filter_upwards [hUneg.mem_nhds ⟨hxU, hneg⟩] with y hy
        have hy2 : y 0 < 0 := hy.2
        simp [f1, compR, R, not_le.2 hy2]
      rw [show f2 x = -conjBilinear R (u₂ (reflect0 m x)) by simp [f2, not_le.2 hneg]]
      refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b
      simp [compR, conjBilinear_apply]
    · have hu1_d : HasFDerivAt u₁ (u₂ x) x := by
        have hfd : HasFDerivAt (fderiv ℝ u) (u₂ x) x := by
          rw [← hu2_eq x hxU hpos]
          exact (((hu.fderiv_of_isOpen hUpos (by norm_num)).differentiableOn one_ne_zero)
            |>.differentiableAt (hUpos.mem_nhds ⟨hxU, hpos⟩)).hasFDerivAt
        have hev : u₁ =ᶠ[𝓝 x] fderiv ℝ u := by
          filter_upwards [hUpos.mem_nhds ⟨hxU, hpos⟩] with y hy
          exact (hu1_eq y hy.1 hy.2).symm
        exact hfd.congr_of_eventuallyEq hev
      have hev : f1 =ᶠ[𝓝 x] u₁ := by
        filter_upwards [hUpos.mem_nhds ⟨hxU, hpos⟩] with y hy
        have hy2 : 0 < y 0 := hy.2
        simp [f1, hy2.le]
      rw [show f2 x = u₂ x by simp [f2, hpos.le]]
      exact hu1_d.congr_of_eventuallyEq hev
  have hfd1_all : ∀ x ∈ U, HasFDerivAt (oddReflect u) (f1 x) x := fun x hxU ↦
    hasFDerivAt_of_hyperplane_compl hU hf_cont hf1_cont hdiff1 hxU
  have hfd2_all : ∀ x ∈ U, HasFDerivAt f1 (f2 x) x := fun x hxU ↦
    hasFDerivAt_of_hyperplane_compl hU hf1_cont hf2_cont hdiff2 hxU
  have hfd1 : ∀ x ∈ U, fderiv ℝ (oddReflect u) x = f1 x := fun x hxU ↦ (hfd1_all x hxU).fderiv
  have hfd2 : ∀ x ∈ U, fderiv ℝ (fderiv ℝ (oddReflect u)) x = f2 x := fun x hxU ↦ by
    have hev : fderiv ℝ (oddReflect u) =ᶠ[𝓝 x] f1 :=
      Filter.eventually_of_mem (hU.mem_nhds hxU) hfd1
    rw [hev.fderiv_eq, (hfd2_all x hxU).fderiv]
  have hcd1 : ContDiffOn ℝ 1 f1 U := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hxU ↦ (hfd2_all x hxU).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.2 (hf2_cont.congr fun x hxU ↦ (hfd2_all x hxU).fderiv)⟩
  have hcd : ContDiffOn ℝ 2 (oddReflect u) U := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hxU ↦ (hfd1_all x hxU).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hcd1.congr hfd1⟩
  refine ⟨hcd, fun x hxU hx0 ↦ by rw [hfd1 x hxU]; simp [f1, hx0],
    fun x hxU hx0 ↦ by rw [hfd2 x hxU]; simp [f2, hx0],
    fun x hxU hx0 ↦ by rw [hfd2 x hxU]; simp [f2, R, not_le.2 hx0],
    fun x hxU ↦ ?_⟩
  have hfd2_at : HasFDerivAt (fderiv ℝ (oddReflect u)) (f2 x) x :=
    (hfd2_all x hxU).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hxU) hfd1)
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
    hfd2_at.differentiableAt]
  have hterm : ∀ i : Fin (m + 1),
      fderiv ℝ (fun y ↦ fderiv ℝ (oddReflect u) y (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) x
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) =
      f2 x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i ↦ by
    have hi := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)).hasFDerivAt.comp x hfd2_at).fderiv
    have hi' := congrArg (fun L ↦ L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ i)) hi
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.basisFun_apply] using hi'
  simp only [hterm]
  by_cases hx0 : 0 ≤ x 0
  · rw [oddReflect_of_nonneg _ hx0]
    simp [f2, hx0]
  · rw [oddReflect_of_neg _ (not_le.1 hx0)]
    have hf2x : f2 x = -conjBilinear R (u₂ (reflect0 m x)) := by simp [f2, hx0]
    simp only [hf2x, neg_apply, conjBilinear_apply, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = 0
    · subst hi
      change u₂ (reflect0 m x) (reflect0 m (EuclideanSpace.single 0 1))
          (reflect0 m (EuclideanSpace.single 0 1)) = _
      rw [reflect0_single_zero, map_neg, map_neg, neg_apply, neg_neg]
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      change u₂ (reflect0 m x) (reflect0 m (EuclideanSpace.single j.succ 1))
          (reflect0 m (EuclideanSpace.single j.succ 1)) = _
      rw [reflect0_single_succ]

end ClassicalOddReflection

end TauCeti.PDE
