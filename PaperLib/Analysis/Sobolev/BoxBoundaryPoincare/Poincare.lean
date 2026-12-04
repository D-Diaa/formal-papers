/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.CubePoincare

import Mathlib.Tactic.Positivity

/-!
# Discrete Box Boundary $L^p$ Poincaré Inequality

This module proves the discrete $L^p$ Poincaré inequality (`1 ≤ p < ∞`) on the boundary
`boxBoundary d N` of the $d$-dimensional integer box `{0, ..., N}^d` (`2 ≤ d`, `1 ≤ N`) with an
explicit computable positive constant `boxBoundaryPoincareConst d p` independent of `N`.

The proof glues the `2 * d` faces `boxFace d N i b` without bottlenecking across `(d - 2)`-ridges:
for any pair of non-opposite faces `F₁ = boxFace d N i b₁` and `F₂ = boxFace d N j b₂` (`i ≠ j`),
each pair `(x, y) ∈ F₁ × F₂` is routed through `w = Function.update y i c₁ ∈ F₁ ∩ F₂` and
`w' = Function.update w j (x j) ∈ F₁`, where `x` and `w'` share the same `j`-coordinate slice
`S(x j) ≅ {0, ..., N}^{d-2}`. Applying `subBox_doubleSum_poincare` on the pairwise disjoint slices
`S(s)` (`s ∈ {0, ..., N}`) preserves the exact scaling `N^p`. Opposite faces (`i = j, b₁ ≠ b₂`)
are linked through a third orthogonal face `boxFace d N k false` (`k ≠ i`, using `2 ≤ d`).

## Main definitions

* `PaperLib.DiscreteBox.boxBoundaryPoincareConst`: explicit positive computable constant
  independent of `N`.

## Main results

* `PaperLib.DiscreteBox.boxBoundaryPoincareConst_pos`: positivity of `boxBoundaryPoincareConst`
  for `1 ≤ d`.
* `PaperLib.DiscreteBox.boxBoundary_poincare_mean`: explicit-mean $L^p$ Poincaré inequality on
  `boxBoundary d N` (`2 ≤ d`, `1 ≤ N`, `1 ≤ p`).
* `PaperLib.DiscreteBox.boxBoundary_poincare_sInf`: infimum-centered $L^p$ Poincaré inequality on
  `boxBoundary d N` (`2 ≤ d`, `1 ≤ N`, `1 ≤ p`).

## References

* Persi Diaconis and Daniel Stroock, *Geometric Bounds for Eigenvalues of Markov Chains*,
  The Annals of Applied Probability (1991), DOI `10.1214/aoap/1177005980`.
* Bogdan Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics
  (2018), DOI `10.4171/188`.
-/

public section

open scoped BigOperators

namespace PaperLib.DiscreteBox

/-! ### Auxiliary inequalities and face-edge inclusions -/

section FaceHelpers

private lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have huni := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private lemma rpow_add_le_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℝ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := rpow_sum_le_card_mul_sum_rpow (Finset.univ : Finset (Fin 2))
    (f := ![a, b]) (fun i _ ↦ by fin_cases i <;> simpa) hp
  simpa [Fin.sum_univ_two] using h

private lemma rpow_add3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {p : ℝ}
    (hp : 1 ≤ p) :
    (a + b + c) ^ p ≤ 3 ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  have h := rpow_sum_le_card_mul_sum_rpow (Finset.univ : Finset (Fin 3))
    (f := ![a, b, c]) (fun i _ ↦ by fin_cases i <;> simpa) hp
  simpa [Fin.sum_univ_three, add_assoc] using h

private lemma subBoxEdges_face_subset_boxTanEdges {d N : ℕ} (i : Fin d) (top : Bool) :
    subBoxEdges d N (Finset.univ.erase i) (fun _ ↦ if top then (N : ℤ) else 0) ⊆
      boxTanEdges d N := by
  intro e he
  rw [mem_subBoxEdges, subBox_erase_eq_boxFace] at he
  exact mem_boxTanEdges.mpr
    ⟨boxFace_subset_boxBoundary d N i top he.1,
     boxFace_subset_boxBoundary d N i top he.2.1, he.2.2⟩

private lemma face_forward_edges_le_boxTanEdges {d N : ℕ} {i k : Fin d} (hki : k ≠ i)
    (b : Bool) {p : ℝ} (u : (Fin d → ℤ) → ℝ) :
    ∑ w ∈ (boxFace d N i b).filter (fun w ↦ w k < (N : ℤ)),
        |edgeDiff u (w, w + Pi.single k (1 : ℤ))| ^ p ≤
      ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  have hk_free : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
  have h1 := Finset.single_le_sum
    (s := Finset.univ.erase i)
    (f := fun l ↦ ∑ w ∈ (subBox d N (Finset.univ.erase i)
        (fun _ ↦ if b then (N : ℤ) else 0)).filter (fun w ↦ w l < (N : ℤ)),
      |edgeDiff u (w, w + Pi.single l (1 : ℤ))| ^ p)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hk_free
  have h2 := (sum_forward_edges_le_subBoxEdges (d := d) (N := N)
    (free := Finset.univ.erase i) (base := fun _ ↦ if b then (N : ℤ) else 0) (p := p) u).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subBoxEdges_face_subset_boxTanEdges i b)
      fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have h3 := h1.trans h2
  rw [subBox_erase_eq_boxFace] at h3
  exact h3

private lemma face_doubleSum_same {d N : ℕ} (i : Fin d) (b : Bool) {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ boxFace d N i b, ∑ y ∈ boxFace d N i b, |u x - u y| ^ p ≤
      (d : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
        ((boxFace d N i b).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  have h := subBox_doubleSum_poincare (d := d) (N := N) (free := Finset.univ.erase i)
    (base := fun _ ↦ if b then (N : ℤ) else 0) hp u
  rw [subBox_erase_eq_boxFace] at h
  have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ (d : ℝ) := by
    have : (Finset.univ.erase i).card ≤ d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    exact Nat.cast_le.mpr this
  have hrpow : ((Finset.univ.erase i).card : ℝ) ^ (p - 1) ≤ (d : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by linarith)
  have hedge :
      ∑ e ∈ subBoxEdges d N (Finset.univ.erase i) (fun _ ↦ if b then (N : ℤ) else 0),
        |edgeDiff u e| ^ p ≤ ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p :=
    Finset.sum_le_sum_of_subset_of_nonneg (subBoxEdges_face_subset_boxTanEdges i b)
      fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hE0 : 0 ≤ ∑ e ∈ subBoxEdges d N (Finset.univ.erase i) (fun _ ↦ if b then (N : ℤ) else 0),
      |edgeDiff u e| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hpos : 0 ≤ ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b).card : ℝ) :=
    mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Nat.cast_nonneg _)
  have hmul1 : ((Finset.univ.erase i).card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
      ((boxFace d N i b).card : ℝ) ≤
      (d : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b).card : ℝ) := by
    calc
      ((Finset.univ.erase i).card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ((boxFace d N i b).card : ℝ)
        = ((Finset.univ.erase i).card : ℝ) ^ (p - 1) *
            (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b).card : ℝ)) := by ring
      _ ≤ (d : ℝ) ^ (p - 1) *
            (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hrpow hpos
      _ = (d : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
            ((boxFace d N i b).card : ℝ) := by ring
  exact h.trans (mul_le_mul hmul1 hedge hE0 (mul_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (add_nonneg (Nat.cast_nonneg N) zero_le_one))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Nat.cast_nonneg _)))

private lemma face_oneDim_line_bound {d N : ℕ} {i j : Fin d} (hij : i ≠ j) (b : Bool)
    (c : ℤ) (hc0 : 0 ≤ c) (hcN : c ≤ (N : ℤ)) {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    ∑ y ∈ boxFace d N j b, |u (Function.update y i c) - u y| ^ p ≤
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  have hi_free : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  let h : (Fin d → ℤ) → ℝ := fun w ↦ |edgeDiff u (w, w + Pi.single i (1 : ℤ))| ^ p
  have h1d : ∀ y ∈ boxFace d N j b, |u (Function.update y i c) - u y| ^ p ≤
      (N : ℝ) ^ (p - 1) * ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), h (Function.update y i t) := by
    intro y hy
    obtain ⟨hy0, hyN⟩ := (mem_boxVerts.mp (mem_boxFace.mp hy).1) i
    have hupd : u (Function.update y i (y i)) = u y := by simp
    rw [← hupd]
    refine (oneDim_telescoping_rpow
      (fun t ↦ u (Function.update y i t)) hy0 hyN hc0 hcN hp).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have : Function.update y i t + Pi.single i (1 : ℤ) = Function.update y i (t + 1) := by
      rw [← update_add_one_eq_add_single]; simp [Function.update_idem]
    dsimp only [h]
    rw [edgeDiff_pair, this]
  have hle : ∑ y ∈ boxFace d N j b, |u (Function.update y i c) - u y| ^ p ≤
      (N : ℝ) ^ (p - 1) * ∑ y ∈ boxFace d N j b, ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        h (Function.update y i t) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy ↦ h1d y hy
  have hup := sum_subBox_update_coord (d := d) (N := N) (free := Finset.univ.erase j)
    (base := fun _ ↦ if b then (N : ℤ) else 0) hi_free h
  rw [subBox_erase_eq_boxFace] at hup
  rw [hup] at hle
  have hcoef_nn : (0 : ℝ) ≤ ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) :=
    mul_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  calc
    ∑ y ∈ boxFace d N j b, |u (Function.update y i c) - u y| ^ p
      ≤ (N : ℝ) ^ (p - 1) * (((N : ℝ) + 1) *
          ∑ w ∈ (boxFace d N j b).filter (fun w ↦ w i < (N : ℤ)), h w) := hle
    _ = ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ∑ w ∈ (boxFace d N j b).filter (fun w ↦ w i < (N : ℤ)), h w := by ring
    _ ≤ ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p :=
        mul_le_mul_of_nonneg_left (face_forward_edges_le_boxTanEdges hij b u) hcoef_nn

private lemma sum_face_update_ridge {d N : ℕ} {i j : Fin d} (hij : i ≠ j) (b₁ b₂ : Bool)
    (g : (Fin d → ℤ) → ℝ) :
    ∑ y ∈ boxFace d N j b₂, g (Function.update y i (if b₁ then (N : ℤ) else 0)) =
      ((N : ℝ) + 1) * ∑ z ∈ boxFace d N i b₁ ∩ boxFace d N j b₂, g z := by
  let c₁ : ℤ := if b₁ then (N : ℤ) else 0
  have hc₁0 : 0 ≤ c₁ := by cases b₁ <;> simp [c₁]
  have hc₁N : c₁ ≤ (N : ℤ) := by cases b₁ <;> simp [c₁]
  have hIcc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
  have hprod : ∑ y ∈ boxFace d N j b₂, g (Function.update y i c₁) =
      ∑ p ∈ Finset.Icc (0 : ℤ) (N : ℤ) ×ˢ (boxFace d N i b₁ ∩ boxFace d N j b₂), g p.2 := by
    refine Finset.sum_bij (fun y _ ↦ (y i, Function.update y i c₁)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy
      rw [Finset.mem_product]
      refine ⟨Finset.mem_Icc.mpr ((mem_boxVerts.mp (mem_boxFace.mp hy).1) i),
        Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · refine mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, by simp [c₁]⟩
        by_cases hki : k = i
        · subst hki; simp [hc₁0, hc₁N]
        · simp [Function.update_of_ne hki, (mem_boxVerts.mp (mem_boxFace.mp hy).1) k]
      · refine mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki; simp [hc₁0, hc₁N]
          · simp [Function.update_of_ne hki, (mem_boxVerts.mp (mem_boxFace.mp hy).1) k]
        · dsimp only; rw [Function.update_of_ne hij.symm]; exact (mem_boxFace.mp hy).2
    · intro y₁ _ y₂ _ heq
      have hi : y₁ i = y₂ i := (Prod.mk.inj heq).1
      have hupd : Function.update y₁ i c₁ = Function.update y₂ i c₁ := (Prod.mk.inj heq).2
      ext k
      by_cases hki : k = i
      · subst hki; exact hi
      · have := congr_fun hupd k; simpa [Function.update_of_ne hki] using this
    · rintro ⟨s, z⟩ hsz
      obtain ⟨hs, hz⟩ := Finset.mem_product.mp hsz
      dsimp only at hs hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      refine ⟨Function.update z i s, ?_, ?_⟩
      · refine mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki; simpa using Finset.mem_Icc.mp hs
          · simp [Function.update_of_ne hki, (mem_boxVerts.mp (mem_boxFace.mp hz2).1) k]
        · rw [Function.update_of_ne hij.symm]; exact (mem_boxFace.mp hz2).2
      · refine Prod.ext (by simp) ?_
        ext k
        by_cases hki : k = i
        · subst hki; simp [c₁, (mem_boxFace.mp hz1).2]
        · simp [Function.update_of_ne hki]
  rw [hprod, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, hIcc, nsmul_eq_mul]
  push_cast; ring

private lemma sum_ridge_Ico_eq_face_filter {d N : ℕ} {i j : Fin d} (hij : i ≠ j)
    (b₁ b₂ : Bool) (h : (Fin d → ℤ) → ℝ) :
    ∑ z ∈ boxFace d N i b₁ ∩ boxFace d N j b₂, ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
        h (Function.update z j t) =
      ∑ w ∈ (boxFace d N i b₁).filter (fun w ↦ w j < (N : ℤ)), h w := by
  let c₂ : ℤ := if b₂ then (N : ℤ) else 0
  have hc₂0 : 0 ≤ c₂ := by cases b₂ <;> simp [c₂]
  have hc₂N : c₂ ≤ (N : ℤ) := by cases b₂ <;> simp [c₂]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ Function.update p.1 j p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨z, t⟩ hzt
    obtain ⟨hz, ht⟩ := Finset.mem_product.mp hzt
    dsimp only at hz ht ⊢
    obtain ⟨hz1, _⟩ := Finset.mem_inter.mp hz
    obtain ⟨ht0, htN⟩ := Finset.mem_Ico.mp ht
    refine Finset.mem_filter.mpr ⟨mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, ?_⟩, by simp; omega⟩
    · by_cases hkj : k = j
      · subst hkj; simp; omega
      · simp [Function.update_of_ne hkj, (mem_boxVerts.mp (mem_boxFace.mp hz1).1) k]
    · rw [Function.update_of_ne hij]; exact (mem_boxFace.mp hz1).2
  · rintro ⟨z₁, t₁⟩ hz₁ ⟨z₂, t₂⟩ hz₂ heq
    dsimp only at heq
    have ht : t₁ = t₂ := by have := congr_fun heq j; simpa using this
    subst ht
    refine Prod.ext ?_ rfl
    ext k
    by_cases hkj : k = j
    · subst hkj
      have h1 := (mem_boxFace.mp (Finset.mem_inter.mp (Finset.mem_product.mp hz₁).1).2).2
      have h2 := (mem_boxFace.mp (Finset.mem_inter.mp (Finset.mem_product.mp hz₂).1).2).2
      exact h1.trans h2.symm
    · have := congr_fun heq k; simpa [Function.update_of_ne hkj] using this
  · intro w hw
    obtain ⟨hw1, hwlt⟩ := Finset.mem_filter.mp hw
    refine ⟨(Function.update w j c₂, w j), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      refine Finset.mem_inter.mpr ⟨mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, ?_⟩,
        mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, by simp [c₂]⟩⟩
      · by_cases hkj : k = j
        · subst hkj; simp [hc₂0, hc₂N]
        · simp [Function.update_of_ne hkj, (mem_boxVerts.mp (mem_boxFace.mp hw1).1) k]
      · rw [Function.update_of_ne hij]; exact (mem_boxFace.mp hw1).2
      · by_cases hkj : k = j
        · subst hkj; simp [hc₂0, hc₂N]
        · simp [Function.update_of_ne hkj, (mem_boxVerts.mp (mem_boxFace.mp hw1).1) k]
    · dsimp only
      exact Finset.mem_Ico.mpr ⟨((mem_boxVerts.mp (mem_boxFace.mp hw1).1) j).1, hwlt⟩
    · dsimp only
      ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj]

private lemma face_nonopp_term2 {d N : ℕ} {i j : Fin d} (hij : i ≠ j)
    (b₁ b₂ : Bool) {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    let c₁ : ℤ := if b₁ then (N : ℤ) else 0
    ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
        |u (Function.update (Function.update y i c₁) j (x j)) -
          u (Function.update y i c₁)| ^ p ≤
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  intro c₁
  let c₂ : ℤ := if b₂ then (N : ℤ) else 0
  have hc₂0 : 0 ≤ c₂ := by cases b₂ <;> simp [c₂]
  have hc₂N : c₂ ≤ (N : ℤ) := by cases b₂ <;> simp [c₂]
  have h1d : ∀ x ∈ boxFace d N i b₁, ∀ y ∈ boxFace d N j b₂,
      |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| ^ p ≤
        (N : ℝ) ^ (p - 1) * ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          |edgeDiff u (Function.update (Function.update y i c₁) j t,
            Function.update (Function.update y i c₁) j t + Pi.single j (1 : ℤ))| ^ p := by
    intro x hx y hy
    obtain ⟨hx0, hxN⟩ := (mem_boxVerts.mp (mem_boxFace.mp hx).1) j
    have hyj : (Function.update y i c₁) j = c₂ := by
      rw [Function.update_of_ne hij.symm, (mem_boxFace.mp hy).2]
    have hupd : u (Function.update (Function.update y i c₁) j c₂) =
        u (Function.update y i c₁) := by rw [← hyj]; simp
    rw [← hupd]
    refine (oneDim_telescoping_rpow (fun t ↦ u (Function.update (Function.update y i c₁) j t))
      hc₂0 hc₂N hx0 hxN hp).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have : Function.update (Function.update y i c₁) j t + Pi.single j (1 : ℤ) =
        Function.update (Function.update y i c₁) j (t + 1) := by
      rw [← update_add_one_eq_add_single]; simp [Function.update_idem]
    rw [edgeDiff_pair, this]
  let h : (Fin d → ℤ) → ℝ := fun w ↦ |edgeDiff u (w, w + Pi.single j (1 : ℤ))| ^ p
  have hstep1 : ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
        |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| ^ p ≤
      ∑ _x ∈ boxFace d N i b₁, (N : ℝ) ^ (p - 1) *
        ∑ y ∈ boxFace d N j b₂, ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ),
          h (Function.update (Function.update y i (if b₁ then (N : ℤ) else 0)) j t) := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy ↦ h1d x hx y hy
  have hswap1 := sum_face_update_ridge (d := d) (N := N) hij b₁ b₂
    (fun z ↦ ∑ t ∈ Finset.Ico (0 : ℤ) (N : ℤ), h (Function.update z j t))
  have hswap2 := sum_ridge_Ico_eq_face_filter (d := d) (N := N) hij b₁ b₂ h
  rw [Finset.sum_const, nsmul_eq_mul, hswap1, hswap2] at hstep1
  have hcoef_nn : (0 : ℝ) ≤ ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) :=
    mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Nat.cast_nonneg _)
  calc
    ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
        |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| ^ p
      ≤ ((boxFace d N i b₁).card : ℝ) * ((N : ℝ) ^ (p - 1) * (((N : ℝ) + 1) *
          ∑ w ∈ (boxFace d N i b₁).filter (fun w ↦ w j < (N : ℤ)), h w)) := hstep1
    _ = ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) *
          ∑ w ∈ (boxFace d N i b₁).filter (fun w ↦ w j < (N : ℤ)), h w := by ring
    _ ≤ ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) *
          ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p :=
        mul_le_mul_of_nonneg_left (face_forward_edges_le_boxTanEdges hij.symm b₁ u) hcoef_nn

private lemma slice_eq_subBox {d N : ℕ} {i j : Fin d} (hij : i ≠ j) (b₁ : Bool)
    {s : ℤ} (hs : s ∈ Finset.Icc (0 : ℤ) (N : ℤ)) :
    (boxFace d N i b₁).filter (fun x ↦ x j = s) =
      subBox d N ((Finset.univ.erase i).erase j)
        (Function.update (fun _ ↦ if b₁ then (N : ℤ) else 0) j s) := by
  obtain ⟨hs0, hsN⟩ := Finset.mem_Icc.mp hs
  let c₁ : ℤ := if b₁ then (N : ℤ) else 0
  have hc₁0 : 0 ≤ c₁ := by cases b₁ <;> simp [c₁]
  have hc₁N : c₁ ≤ (N : ℤ) := by cases b₁ <;> simp [c₁]
  ext x
  rw [Finset.mem_filter, mem_boxFace, mem_boxVerts, mem_subBox]
  constructor
  · rintro ⟨⟨hv, hxi⟩, hxj⟩
    refine ⟨fun k _ ↦ hv k, fun k hk ↦ ?_⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hk
    by_cases hkj : k = j
    · subst hkj; simp [hxj]
    · have hki : k = i := hk hkj
      subst hki; simp [Function.update_of_ne hij, hxi]
  · rintro ⟨hfree, hfix⟩
    have hxj : x j = s := by
      have h := hfix j (by simp)
      simpa using h
    have hxi : x i = c₁ := by
      have h := hfix i (by simp [hij])
      simpa [Function.update_of_ne hij, c₁] using h
    refine ⟨⟨fun k ↦ ?_, hxi⟩, hxj⟩
    by_cases hkj : k = j
    · subst hkj; rw [hxj]; exact ⟨hs0, hsN⟩
    · by_cases hki : k = i
      · subst hki; rw [hxi]; exact ⟨hc₁0, hc₁N⟩
      · exact hfree k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)

private lemma face_slice_sum_y {d N : ℕ} {i j : Fin d} (hij : i ≠ j) (b₁ b₂ : Bool)
    {s : ℤ} (hs : s ∈ Finset.Icc (0 : ℤ) (N : ℤ)) (g : (Fin d → ℤ) → ℝ) :
    let c₁ : ℤ := if b₁ then (N : ℤ) else 0
    ∑ y ∈ boxFace d N j b₂, g (Function.update (Function.update y i c₁) j s) =
      ((N : ℝ) + 1) *
        ∑ z ∈ subBox d N ((Finset.univ.erase i).erase j)
          (Function.update (fun _ ↦ c₁) j s), g z := by
  intro c₁
  let c₂ : ℤ := if b₂ then (N : ℤ) else 0
  have hc₁0 : 0 ≤ c₁ := by cases b₁ <;> simp [c₁]
  have hc₁N : c₁ ≤ (N : ℤ) := by cases b₁ <;> simp [c₁]
  have hc₂0 : 0 ≤ c₂ := by cases b₂ <;> simp [c₂]
  have hc₂N : c₂ ≤ (N : ℤ) := by cases b₂ <;> simp [c₂]
  have hIcc : (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by rw [Int.card_Icc]; omega
  have hslice := slice_eq_subBox (N := N) hij b₁ hs
  have hprod : ∑ y ∈ boxFace d N j b₂, g (Function.update (Function.update y i c₁) j s) =
      ∑ p ∈ Finset.Icc (0 : ℤ) (N : ℤ) ×ˢ
        subBox d N ((Finset.univ.erase i).erase j) (Function.update (fun _ ↦ c₁) j s), g p.2 := by
    refine Finset.sum_bij (fun y _ ↦ (y i, Function.update (Function.update y i c₁) j s))
      ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro y hy
      rw [Finset.mem_product, ← hslice]
      refine ⟨Finset.mem_Icc.mpr ((mem_boxVerts.mp (mem_boxFace.mp hy).1) i),
        Finset.mem_filter.mpr ⟨mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, ?_⟩, by simp⟩⟩
      · by_cases hkj : k = j
        · subst hkj; simpa using Finset.mem_Icc.mp hs
        · by_cases hki : k = i
          · subst hki; simp [Function.update_of_ne hkj, hc₁0, hc₁N]
          · simp [Function.update_of_ne hkj, Function.update_of_ne hki,
              (mem_boxVerts.mp (mem_boxFace.mp hy).1) k]
      · simp [Function.update_of_ne hij, c₁]
    · intro y₁ hy₁ y₂ hy₂ heq
      have hi : y₁ i = y₂ i := (Prod.mk.inj heq).1
      have hz : Function.update (Function.update y₁ i c₁) j s =
          Function.update (Function.update y₂ i c₁) j s := (Prod.mk.inj heq).2
      ext k
      by_cases hki : k = i
      · subst hki; exact hi
      · by_cases hkj : k = j
        · subst hkj; exact (mem_boxFace.mp hy₁).2.trans (mem_boxFace.mp hy₂).2.symm
        · have := congr_fun hz k
          simpa [Function.update_of_ne hkj, Function.update_of_ne hki] using this
    · rintro ⟨t, z⟩ htz
      obtain ⟨ht, hz⟩ := Finset.mem_product.mp htz
      dsimp only at ht hz
      rw [← hslice] at hz
      obtain ⟨hz1, hzj⟩ := Finset.mem_filter.mp hz
      refine ⟨Function.update (Function.update z j c₂) i t, ?_, ?_⟩
      · refine mem_boxFace.mpr ⟨mem_boxVerts.mpr fun k ↦ ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki; simpa using Finset.mem_Icc.mp ht
          · by_cases hkj : k = j
            · subst hkj; simp [Function.update_of_ne hki, hc₂0, hc₂N]
            · simp [Function.update_of_ne hki, Function.update_of_ne hkj,
                (mem_boxVerts.mp (mem_boxFace.mp hz1).1) k]
        · rw [Function.update_of_ne hij.symm]; simp [c₂]
      · refine Prod.ext (by simp) ?_
        ext k
        dsimp only
        by_cases hkj : k = j
        · subst hkj; simp [hzj.symm]
        · by_cases hki : k = i
          · subst hki
            rw [Function.update_of_ne hkj, Function.update_self]
            exact (mem_boxFace.mp hz1).2.symm
          · simp [Function.update_of_ne hkj, Function.update_of_ne hki]
  rw [hprod, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, hIcc, nsmul_eq_mul]
  push_cast; ring

private lemma face_nonopp_term1 {d N : ℕ} {i j : Fin d} (hij : i ≠ j)
    (b₁ b₂ : Bool) {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    let c₁ : ℤ := if b₁ then (N : ℤ) else 0
    ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
        |u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p ≤
      (d : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
        ((boxFace d N i b₁).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  intro c₁
  let free2 : Finset (Fin d) := (Finset.univ.erase i).erase j
  let baseOf : ℤ → Fin d → ℤ := fun s ↦ Function.update (fun _ ↦ c₁) j s
  have hbiU : boxFace d N i b₁ =
      (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion (fun s ↦ subBox d N free2 (baseOf s)) := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · intro hx
      have hs : x j ∈ Finset.Icc (0 : ℤ) (N : ℤ) :=
        Finset.mem_Icc.mpr ((mem_boxVerts.mp (mem_boxFace.mp hx).1) j)
      refine ⟨x j, hs, ?_⟩
      rw [← slice_eq_subBox hij b₁ hs]
      exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    · rintro ⟨s, hs, hxs⟩
      rw [← slice_eq_subBox hij b₁ hs] at hxs
      exact (Finset.mem_filter.mp hxs).1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (0 : ℤ) (N : ℤ) : Set ℤ)
      (fun s ↦ subBox d N free2 (baseOf s)) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    dsimp only at h1 h2
    rw [← slice_eq_subBox hij b₁ hs₁] at h1
    rw [← slice_eq_subBox hij b₁ hs₂] at h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpart_x : ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
        |u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p =
      ∑ s ∈ Finset.Icc (0 : ℤ) (N : ℤ), ∑ x ∈ subBox d N free2 (baseOf s),
        ∑ y ∈ boxFace d N j b₂,
          |u x - u (Function.update (Function.update y i c₁) j s)| ^ p := by
    conv_lhs => rw [hbiU]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun x hxs ↦ ?_
    rw [← slice_eq_subBox hij b₁ hs] at hxs
    rw [(Finset.mem_filter.mp hxs).2]
  have hcard_slice : ∀ s : ℤ,
      ((N : ℝ) + 1) * ((subBox d N free2 (baseOf s)).card : ℝ) = ((boxFace d N i b₁).card : ℝ) := by
    intro s
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hfc : free2.card + 1 = d - 1 := by
      have h1 : free2.card = (Finset.univ.erase i).card - 1 := Finset.card_erase_of_mem hj_in
      have h2 : (Finset.univ.erase i).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hi0 : i.val = 0 := by omega
        have hj0 : j.val = 0 := by omega
        exact hij (Fin.ext (hi0.trans hj0.symm))
      omega
    rw [card_subBox, card_boxFace]
    norm_cast
    rw [← pow_succ', hfc]
  have hfree2_le : (free2.card : ℝ) ^ (p - 1) ≤ (d : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr ((Finset.card_le_univ free2).trans_eq (Fintype.card_fin d))) (by linarith)
  have hedges_disj : Set.PairwiseDisjoint (Finset.Icc (0 : ℤ) (N : ℤ) : Set ℤ)
      (fun s ↦ subBoxEdges d N free2 (baseOf s)) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    dsimp only at h1 h2
    have he1 := (mem_subBoxEdges.mp h1).1
    have he2 := (mem_subBoxEdges.mp h2).1
    rw [← slice_eq_subBox hij b₁ hs₁] at he1
    rw [← slice_eq_subBox hij b₁ hs₂] at he2
    exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hedges_sub : (Finset.Icc (0 : ℤ) (N : ℤ)).biUnion
        (fun s ↦ subBoxEdges d N free2 (baseOf s)) ⊆ boxTanEdges d N := by
    intro e he
    obtain ⟨s, hs, hmem⟩ := Finset.mem_biUnion.mp he
    obtain ⟨h1, h2, hedge⟩ := mem_subBoxEdges.mp hmem
    rw [← slice_eq_subBox hij b₁ hs] at h1 h2
    exact mem_boxTanEdges.mpr
      ⟨boxFace_subset_boxBoundary d N i b₁ (Finset.mem_filter.mp h1).1,
       boxFace_subset_boxBoundary d N i b₁ (Finset.mem_filter.mp h2).1, hedge⟩
  have hedges_sum : ∑ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        ∑ e ∈ subBoxEdges d N free2 (baseOf s), |edgeDiff u e| ^ p ≤
      ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
    rw [← Finset.sum_biUnion hedges_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hedges_sub
      fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hinner_eq : ∀ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
      ∑ x ∈ subBox d N free2 (baseOf s), ∑ y ∈ boxFace d N j b₂,
          |u x - u (Function.update (Function.update y i c₁) j s)| ^ p =
        ((N : ℝ) + 1) * ∑ x ∈ subBox d N free2 (baseOf s), ∑ z ∈ subBox d N free2 (baseOf s),
          |u x - u z| ^ p := by
    intro s hs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦
      face_slice_sum_y hij b₁ b₂ hs (fun z ↦ |u x - u z| ^ p)
  rw [hpart_x, Finset.sum_congr rfl hinner_eq]
  have hle_s : ∑ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        ((N : ℝ) + 1) * ∑ x ∈ subBox d N free2 (baseOf s), ∑ z ∈ subBox d N free2 (baseOf s),
          |u x - u z| ^ p ≤
      ∑ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        ((free2.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ((boxFace d N i b₁).card : ℝ)) *
          ∑ e ∈ subBoxEdges d N free2 (baseOf s), |edgeDiff u e| ^ p := by
    apply Finset.sum_le_sum
    intro s _
    have hp_s := subBox_doubleSum_poincare (d := d) (N := N) (free := free2) (base := baseOf s) hp u
    have hmul := mul_le_mul_of_nonneg_left hp_s (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
    refine hmul.trans_eq ?_
    have hc := hcard_slice s
    calc
      ((N : ℝ) + 1) * ((free2.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ((subBox d N free2 (baseOf s)).card : ℝ) *
          ∑ e ∈ subBoxEdges d N free2 (baseOf s), |edgeDiff u e| ^ p)
        = ((free2.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
            (((N : ℝ) + 1) * ((subBox d N free2 (baseOf s)).card : ℝ))) *
            ∑ e ∈ subBoxEdges d N free2 (baseOf s), |edgeDiff u e| ^ p := by ring
      _ = ((free2.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
            ((boxFace d N i b₁).card : ℝ)) *
            ∑ e ∈ subBoxEdges d N free2 (baseOf s), |edgeDiff u e| ^ p := by rw [hc]
  conv at hle_s => rhs; rw [← Finset.mul_sum]
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc (0 : ℤ) (N : ℤ),
      ∑ e ∈ subBoxEdges d N free2 (baseOf s), |edgeDiff u e| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hpos : 0 ≤ ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) :=
    mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Nat.cast_nonneg _)
  have hcoef : (free2.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
      ((boxFace d N i b₁).card : ℝ) ≤
      (d : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) := by
    calc
      (free2.card : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
          ((boxFace d N i b₁).card : ℝ)
        = (free2.card : ℝ) ^ (p - 1) *
            (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ)) := by ring
      _ ≤ (d : ℝ) ^ (p - 1) *
            (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hfree2_le hpos
      _ = (d : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
            ((boxFace d N i b₁).card : ℝ) := by ring
  exact hle_s.trans (mul_le_mul hcoef hedges_sum hsum_nn (mul_nonneg
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      (add_nonneg (Nat.cast_nonneg N) zero_le_one))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Nat.cast_nonneg _)))

private lemma face_doubleSum_nonopp {d N : ℕ} {i j : Fin d} (hij : i ≠ j)
    (b₁ b₂ : Bool) {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂, |u x - u y| ^ p ≤
      3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
        ((boxFace d N i b₁).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  let c₁ : ℤ := if b₁ then (N : ℤ) else 0
  have hc₁0 : 0 ≤ c₁ := by cases b₁ <;> simp [c₁]
  have hc₁N : c₁ ≤ (N : ℤ) := by cases b₁ <;> simp [c₁]
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsplit : ∀ x y : Fin d → ℤ,
      |u x - u y| ^ p ≤ 3 ^ (p - 1) *
        (|u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p +
         |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| ^ p +
         |u (Function.update y i c₁) - u y| ^ p) := by
    intro x y
    have htri : |u x - u y| ≤
        |u x - u (Function.update (Function.update y i c₁) j (x j))| +
          |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| +
          |u (Function.update y i c₁) - u y| := by
      have := abs_sub_le (u x) (u (Function.update (Function.update y i c₁) j (x j))) (u y)
      have := abs_sub_le (u (Function.update (Function.update y i c₁) j (x j)))
        (u (Function.update y i c₁)) (u y)
      linarith
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
      (rpow_add3_le (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp)
  have hS3 : ∑ _x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
        |u (Function.update y i c₁) - u y| ^ p ≤
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h := face_oneDim_line_bound (d := d) (N := N) hij b₂ c₁ hc₁0 hc₁N hp u
    calc
      ((boxFace d N i b₁).card : ℝ) * ∑ y ∈ boxFace d N j b₂,
          |u (Function.update y i c₁) - u y| ^ p
        ≤ ((boxFace d N i b₁).card : ℝ) *
            (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxFace d N i b₁).card : ℝ) *
            ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by ring
  have hS2 := face_nonopp_term2 (d := d) (N := N) hij b₁ b₂ hp u
  have hS1 := face_nonopp_term1 (d := d) (N := N) hij b₁ b₂ hp u
  have hstep : ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂, |u x - u y| ^ p ≤
      3 ^ (p - 1) *
        ((∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
            |u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p) +
         (∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
            |u (Function.update (Function.update y i c₁) j (x j)) -
              u (Function.update y i c₁)| ^ p) +
         (∑ _x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂,
            |u (Function.update y i c₁) - u y| ^ p)) := by
    have hle : ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂, |u x - u y| ^ p ≤
        ∑ x ∈ boxFace d N i b₁, ∑ y ∈ boxFace d N j b₂, 3 ^ (p - 1) *
          (|u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p +
           |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| ^ p +
           |u (Function.update y i c₁) - u y| ^ p) := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro y _
      exact hsplit x y
    refine hle.trans_eq ?_
    have hmul1 : ∀ x : Fin d → ℤ,
        (∑ y ∈ boxFace d N j b₂, 3 ^ (p - 1) *
          (|u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p +
           |u (Function.update (Function.update y i c₁) j (x j)) - u (Function.update y i c₁)| ^ p +
           |u (Function.update y i c₁) - u y| ^ p)) =
        3 ^ (p - 1) *
          ((∑ y ∈ boxFace d N j b₂,
              |u x - u (Function.update (Function.update y i c₁) j (x j))| ^ p) +
           (∑ y ∈ boxFace d N j b₂,
              |u (Function.update (Function.update y i c₁) j (x j)) -
                u (Function.update y i c₁)| ^ p) +
           (∑ y ∈ boxFace d N j b₂, |u (Function.update y i c₁) - u y| ^ p)) := by
      intro x
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun x _ ↦ hmul1 x, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
  refine hstep.trans ?_
  have hsum_le := add_le_add (add_le_add hS1 hS2) hS3
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
  ring

private lemma face_doubleSum_all {d N : ℕ} (hd : 2 ≤ d) (p₁ p₂ : Fin d × Bool)
    {p : ℝ} (hp : 1 ≤ p) (u : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p ≤
      2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
        ((boxFace d N p₁.1 p₁.2).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
  have _hE : 0 ≤ ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h2ge1 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
  have h3ge1 : (1 : ℝ) ≤ 3 ^ (p - 1) := Real.one_le_rpow (by norm_num) (by linarith)
  by_cases hne : p₁.1 ≠ p₂.1
  · refine (face_doubleSum_nonopp (d := d) (N := N) hne p₁.2 p₂.2 hp u).trans ?_
    have hcoeff : 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) ≤
        2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) := by
      have h1 : 0 ≤ 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) := by positivity
      calc
        3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))
          = 1 * (3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) := (one_mul _).symm
        _ ≤ 2 ^ p * (3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) :=
            mul_le_mul_of_nonneg_right h2ge1 h1
        _ = 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) := by ring
    gcongr
  · push Not at hne
    by_cases hb : p₁.2 = p₂.2
    · have hp_eq : p₁ = p₂ := Prod.ext hne hb
      rw [← hp_eq]
      refine (face_doubleSum_same p₁.1 p₁.2 hp u).trans ?_
      have hcoeff : (d : ℝ) ^ (p - 1) ≤ 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) := by
        have h23 : (1 : ℝ) ≤ 2 ^ p * 3 ^ (p - 1) := one_le_mul_of_one_le_of_one_le h2ge1 h3ge1
        calc
          (d : ℝ) ^ (p - 1) ≤ 1 * (2 + (d : ℝ) ^ (p - 1)) := by linarith
          _ ≤ (2 ^ p * 3 ^ (p - 1)) * (2 + (d : ℝ) ^ (p - 1)) :=
              mul_le_mul_of_nonneg_right h23 (by positivity)
      gcongr
    · obtain ⟨k, hk⟩ : ∃ k : Fin d, k ≠ p₁.1 := by
        by_cases h0 : p₁.1.val = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega⟩
      have hk2 : k ≠ p₂.1 := hne ▸ hk
      have hc13 : (boxFace d N p₁.1 p₁.2).card = (boxFace d N k false).card := by
        rw [card_boxFace, card_boxFace]
      have hc23 : (boxFace d N p₂.1 p₂.2).card = (boxFace d N k false).card := by
        rw [card_boxFace, card_boxFace]
      have hcpos : (0 : ℝ) < ((boxFace d N k false).card : ℝ) := by
        rw [card_boxFace]; positivity
      have hpt : ∀ x y z : Fin d → ℤ,
          |u x - u y| ^ p ≤ 2 ^ (p - 1) * (|u x - u z| ^ p + |u z - u y| ^ p) := fun x y z ↦
        (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le (u x) (u z) (u y)) hp0.le).trans
          (rpow_add_le_two (abs_nonneg _) (abs_nonneg _) hp)
      have havg1 : ((boxFace d N k false).card : ℝ) *
            ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p ≤
          ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, ∑ z ∈ boxFace d N k false,
            2 ^ (p - 1) * (|u x - u z| ^ p + |u z - u y| ^ p) := by
        have hlhs : ((boxFace d N k false).card : ℝ) *
              ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p =
            ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2,
              ∑ _z ∈ boxFace d N k false, |u x - u y| ^ p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hlhs]
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        apply Finset.sum_le_sum; intro z _
        exact hpt x y z
      have havg2 : ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2,
            ∑ z ∈ boxFace d N k false, 2 ^ (p - 1) * (|u x - u z| ^ p + |u z - u y| ^ p) =
          2 ^ (p - 1) * (((boxFace d N p₂.1 p₂.2).card : ℝ) *
              ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ z ∈ boxFace d N k false, |u x - u z| ^ p +
            ((boxFace d N p₁.1 p₁.2).card : ℝ) *
              ∑ z ∈ boxFace d N k false, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u z - u y| ^ p) := by
        have hstep : ∀ x y : Fin d → ℤ,
            ∑ z ∈ boxFace d N k false, 2 ^ (p - 1) * (|u x - u z| ^ p + |u z - u y| ^ p) =
              2 ^ (p - 1) * ((∑ z ∈ boxFace d N k false, |u x - u z| ^ p) +
                ∑ z ∈ boxFace d N k false, |u z - u y| ^ p) := fun x y ↦ by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have hstep2 : ∀ x : Fin d → ℤ,
            ∑ y ∈ boxFace d N p₂.1 p₂.2, 2 ^ (p - 1) *
                ((∑ z ∈ boxFace d N k false, |u x - u z| ^ p) +
                  ∑ z ∈ boxFace d N k false, |u z - u y| ^ p) =
              2 ^ (p - 1) * (((boxFace d N p₂.1 p₂.2).card : ℝ) *
                  (∑ z ∈ boxFace d N k false, |u x - u z| ^ p) +
                ∑ z ∈ boxFace d N k false, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u z - u y| ^ p) := by
          intro x
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_comm]
        rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hstep x y,
          Finset.sum_congr rfl fun x _ ↦ hstep2 x, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have havg := havg1.trans_eq havg2
      have hcancel : ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p ≤
          2 ^ (p - 1) * ((∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ z ∈ boxFace d N k false,
              |u x - u z| ^ p) +
            ∑ z ∈ boxFace d N k false, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u z - u y| ^ p) := by
        rw [hc13, hc23] at havg
        have havg' : ((boxFace d N k false).card : ℝ) *
              ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p ≤
            ((boxFace d N k false).card : ℝ) *
              (2 ^ (p - 1) * ((∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ z ∈ boxFace d N k false,
                  |u x - u z| ^ p) +
                ∑ z ∈ boxFace d N k false, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u z - u y| ^ p)) := by
          linarith
        exact le_of_mul_le_mul_left havg' hcpos
      have h13 := face_doubleSum_nonopp (d := d) (N := N) hk.symm p₁.2 false hp u
      have h32 := face_doubleSum_nonopp (d := d) (N := N) hk2 false p₂.2 hp u
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
        calc
          (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((p - 1) + 1) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = (2 : ℝ) ^ p := by ring_nf
      calc
        ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p
          ≤ 2 ^ (p - 1) *
              ((3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
                  ((boxFace d N p₁.1 p₁.2).card : ℝ) *
                  ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p) +
               (3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
                  ((boxFace d N k false).card : ℝ) *
                  ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p)) :=
            hcancel.trans (mul_le_mul_of_nonneg_left (add_le_add h13 h32) (by positivity))
        _ = (2 ^ (p - 1) * 2) * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) *
              (N : ℝ) ^ (p - 1) * ((boxFace d N p₁.1 p₁.2).card : ℝ) *
              ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
            rw [← hc13]; ring
        _ = 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) *
              (N : ℝ) ^ (p - 1) * ((boxFace d N p₁.1 p₁.2).card : ℝ) *
              ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
            rw [h2p]

end FaceHelpers

/-! ### Main box boundary $L^p$ Poincaré inequalities -/

section MainTheorems

/-- Explicit computable constant (independent of `N`) for the discrete $L^p$ box boundary
Poincaré inequality on `boxBoundary d N`. -/
@[expose] noncomputable def boxBoundaryPoincareConst (d : ℕ) (p : ℝ) : ℝ :=
  (8 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) ^ (1 / p)

lemma boxBoundaryPoincareConst_def (d : ℕ) (p : ℝ) :
    boxBoundaryPoincareConst d p =
      (8 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) ^ (1 / p) :=
  rfl

/-- `boxBoundaryPoincareConst d p` is strictly positive whenever `1 ≤ d`. -/
lemma boxBoundaryPoincareConst_pos {d : ℕ} (hd : 1 ≤ d) {p : ℝ} :
    0 < boxBoundaryPoincareConst d p := by
  rw [boxBoundaryPoincareConst_def]
  have _hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Explicit-mean discrete $L^p$ Poincaré inequality on the box boundary `boxBoundary d N`
(`2 ≤ d`, `1 ≤ N`, `1 ≤ p`), with constant `boxBoundaryPoincareConst d p` independent of `N`. -/
theorem boxBoundary_poincare_mean {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin d → ℤ) → ℝ) :
    let μ : ℝ := ((boxBoundary d N).card : ℝ)⁻¹ * ∑ x ∈ boxBoundary d N, u x
    (1 / (N : ℝ)) * finLpNorm (boxBoundary d N) p (fun x ↦ u x - μ) ≤
      boxBoundaryPoincareConst d p * finLpNorm (boxTanEdges d N) p (edgeDiff u) := by
  intro μ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd1 : 1 ≤ d := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hBne : (boxBoundary d N).Nonempty := boxBoundary_nonempty hd1 N
  have hBpos : (0 : ℝ) < ((boxBoundary d N).card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hE : 0 ≤ ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hcover : ∑ x ∈ boxBoundary d N, ∑ y ∈ boxBoundary d N, |u x - u y| ^ p ≤
      ∑ p₁ : Fin d × Bool, ∑ p₂ : Fin d × Bool,
        ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p := by
    have h1 : ∀ f : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ f z) →
        ∑ z ∈ boxBoundary d N, f z ≤
          ∑ q : Fin d × Bool, ∑ z ∈ boxFace d N q.1 q.2, f z := by
      intro f hf
      rw [boxBoundary_eq_biUnion_boxFace d N]
      exact sum_biUnion_le Finset.univ (fun q : Fin d × Bool ↦ boxFace d N q.1 q.2) hf
    calc
      ∑ x ∈ boxBoundary d N, ∑ y ∈ boxBoundary d N, |u x - u y| ^ p
        ≤ ∑ p₁ : Fin d × Bool, ∑ x ∈ boxFace d N p₁.1 p₁.2,
            ∑ y ∈ boxBoundary d N, |u x - u y| ^ p :=
          h1 (fun x ↦ ∑ y ∈ boxBoundary d N, |u x - u y| ^ p)
            (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      _ ≤ ∑ p₁ : Fin d × Bool, ∑ x ∈ boxFace d N p₁.1 p₁.2,
            ∑ p₂ : Fin d × Bool, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p := by
          apply Finset.sum_le_sum; intro p₁ _
          apply Finset.sum_le_sum; intro x _
          exact h1 (fun y ↦ |u x - u y| ^ p) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      _ = ∑ p₁ : Fin d × Bool, ∑ p₂ : Fin d × Bool,
            ∑ x ∈ boxFace d N p₁.1 p₁.2, ∑ y ∈ boxFace d N p₂.1 p₂.2, |u x - u y| ^ p :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hface_le_B : ∀ q : Fin d × Bool,
      ((boxFace d N q.1 q.2).card : ℝ) ≤ ((boxBoundary d N).card : ℝ) :=
    fun q ↦ Nat.cast_le.mpr (Finset.card_le_card (boxFace_subset_boxBoundary d N q.1 q.2))
  have hds : ∑ x ∈ boxBoundary d N, ∑ y ∈ boxBoundary d N, |u x - u y| ^ p ≤
      (4 * (d : ℝ) ^ 2) * (2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
        ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxBoundary d N).card : ℝ) *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
    calc
      ∑ x ∈ boxBoundary d N, ∑ y ∈ boxBoundary d N, |u x - u y| ^ p
        ≤ ∑ _p₁ : Fin d × Bool, ∑ _p₂ : Fin d × Bool,
            2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) * ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) *
              ((boxBoundary d N).card : ℝ) * ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
          refine hcover.trans ?_
          apply Finset.sum_le_sum; intro p₁ _
          apply Finset.sum_le_sum; intro p₂ _
          refine (face_doubleSum_all hd p₁ p₂ hp u).trans ?_
          have := hface_le_B p₁
          gcongr
      _ = (4 * (d : ℝ) ^ 2) * (2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
            ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxBoundary d N).card : ℝ) *
            ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
  have hNp : ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) ≤ 2 * (N : ℝ) ^ p := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      linarith
    calc
      ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1)
        ≤ (2 * (N : ℝ)) * (N : ℝ) ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hN1 (Real.rpow_nonneg hNpos.le _)
      _ = 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (p - 1)) := by rw [Real.rpow_one]; ring
      _ = 2 * (N : ℝ) ^ p := by rw [← Real.rpow_add hNpos]; ring_nf
  have hpow : ∑ x ∈ boxBoundary d N, |u x - μ| ^ p ≤
      (8 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) * (N : ℝ) ^ p *
        ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
    have hmean := sum_abs_sub_mean_rpow_le (boxBoundary d N) hBne hp u
    have hdiv : ((boxBoundary d N).card : ℝ)⁻¹ * ((4 * (d : ℝ) ^ 2) *
          (2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
          ((N : ℝ) + 1) * (N : ℝ) ^ (p - 1) * ((boxBoundary d N).card : ℝ) *
          ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p) =
        (4 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
          (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1)) *
          ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
      field_simp [hBpos.ne']
    calc
      ∑ x ∈ boxBoundary d N, |u x - μ| ^ p
        ≤ ((boxBoundary d N).card : ℝ)⁻¹ *
            ∑ x ∈ boxBoundary d N, ∑ y ∈ boxBoundary d N, |u x - u y| ^ p := hmean
      _ ≤ (4 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
            (((N : ℝ) + 1) * (N : ℝ) ^ (p - 1)) *
            ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
          rw [← hdiv]
          exact mul_le_mul_of_nonneg_left hds (inv_nonneg.mpr hBpos.le)
      _ ≤ (4 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
            (2 * (N : ℝ) ^ p) * ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by
          gcongr
      _ = (8 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1))) *
            (N : ℝ) ^ p * ∑ e ∈ boxTanEdges d N, |edgeDiff u e| ^ p := by ring
  have hconst_nn : 0 ≤ 8 * (d : ℝ) ^ 2 * 2 ^ p * 3 ^ (p - 1) * (2 + (d : ℝ) ^ (p - 1)) := by
    positivity
  have hnorm : finLpNorm (boxBoundary d N) p (fun x ↦ u x - μ) ≤
      boxBoundaryPoincareConst d p * (N : ℝ) * finLpNorm (boxTanEdges d N) p (edgeDiff u) := by
    have hbase : 0 ≤ ∑ x ∈ boxBoundary d N, |u x - μ| ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hr := Real.rpow_le_rpow hbase hpow (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (mul_nonneg hconst_nn (Real.rpow_nonneg hNpos.le p)) hE,
      Real.mul_rpow hconst_nn (Real.rpow_nonneg hNpos.le p),
      ← Real.rpow_mul hNpos.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hr
    simpa only [finLpNorm_def, boxBoundaryPoincareConst_def, Real.norm_eq_abs] using hr
  calc
    (1 / (N : ℝ)) * finLpNorm (boxBoundary d N) p (fun x ↦ u x - μ)
      ≤ (1 / (N : ℝ)) * (boxBoundaryPoincareConst d p * (N : ℝ) *
          finLpNorm (boxTanEdges d N) p (edgeDiff u)) :=
        mul_le_mul_of_nonneg_left hnorm (one_div_nonneg.mpr hNpos.le)
    _ = boxBoundaryPoincareConst d p * finLpNorm (boxTanEdges d N) p (edgeDiff u) := by
        field_simp [hNpos.ne']

/-- Infimum-centered discrete $L^p$ Poincaré inequality on the box boundary `boxBoundary d N`
(`2 ≤ d`, `1 ≤ N`, `1 ≤ p`), with constant `boxBoundaryPoincareConst d p` independent of `N`. -/
theorem boxBoundary_poincare_sInf {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin d → ℤ) → ℝ) :
    (1 / (N : ℝ)) * sInf { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d N) p (fun x ↦ u x - a) } ≤
      boxBoundaryPoincareConst d p * finLpNorm (boxTanEdges d N) p (edgeDiff u) := by
  let μ : ℝ := ((boxBoundary d N).card : ℝ)⁻¹ * ∑ x ∈ boxBoundary d N, u x
  have hbdd : BddBelow
      { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d N) p (fun x ↦ u x - a) } :=
    ⟨0, by rintro r ⟨a, rfl⟩; exact finLpNorm_nonneg _ _ _⟩
  have hmem : finLpNorm (boxBoundary d N) p (fun x ↦ u x - μ) ∈
      { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d N) p (fun x ↦ u x - a) } :=
    ⟨μ, rfl⟩
  have hle : sInf { r : ℝ | ∃ a : ℝ, r = finLpNorm (boxBoundary d N) p (fun x ↦ u x - a) } ≤
      finLpNorm (boxBoundary d N) p (fun x ↦ u x - μ) :=
    csInf_le hbdd hmem
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
    (boxBoundary_poincare_mean hd hN hp u)

end MainTheorems

end PaperLib.DiscreteBox
