/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.HyperplaneCrossing

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# Discrete Bárány–Matoušek–Pór Subdivision and Convex-Subsequence Extraction

This module proves the discrete Bárány–Matoušek–Pór subdivision / extraction theorem (under
standard Lean axioms) on `EuclideanSpace ℝ (Fin k)`:

* `PaperLib.EuclideanSpace.crossingSubdivisionBound`: explicit factor $M_k$ (`M_0 = 1`, `M_1 = 3`,
  `M_{k + 2} = 4 * M_{k + 1}`).
* `PaperLib.EuclideanSpace.exists_orderTypeHomogeneous_of_hasBoundedHyperplaneCrossings`: for every
  dimension $k \ge 1$ and length $n \ge 1$, every `(≤ k + 1)`-crossing general-position sequence
  `q : Fin n → EuclideanSpace ℝ (Fin k)` contains an order-type homogeneous subsequence of length
  $m \ge 1$ with $n \le M_k \cdot m$.

The inductive step from $d'$ to $d' + 1$ applies a polynomial shear equivalence to make initial
coordinate differences nonzero, restricts to one open half-space by pigeonhole, projects centrally
from the origin via `PaperLib.EuclideanSpace.centralProj_hasBoundedHyperplaneCrossings`, normalizes
simplex orientations with `0`, establishes single-inflection monotonicity of consecutive
$(d' + 2)$-tuples via Lagrange determinant interpolation, and upgrades consecutive orientations to
arbitrary $(d' + 2)$-tuples by strong span induction using a three-term Plücker determinant
identity.

## Main declarations

* `PaperLib.EuclideanSpace.crossingSubdivisionBound`,
  `PaperLib.EuclideanSpace.crossingSubdivisionBound_pos`
* `PaperLib.EuclideanSpace.exists_orderTypeHomogeneous_of_hasBoundedHyperplaneCrossings`
-/

public section

namespace PaperLib.EuclideanSpace

open Finset Matrix

/-- Explicit quantitative factor $M_k$ bounding the convex-subsequence extraction loss for
`(≤ k + 1)`-crossing general-position sequences in `EuclideanSpace ℝ (Fin k)`:
`M_0 = 1`, `M_1 = 3`, and `M_{k + 2} = 4 * M_{k + 1}`. -/
@[expose] def crossingSubdivisionBound : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | k + 2 => 4 * crossingSubdivisionBound (k + 1)

/-- Positivity of `PaperLib.EuclideanSpace.crossingSubdivisionBound`. -/
@[simp]
lemma crossingSubdivisionBound_pos (k : ℕ) : 0 < crossingSubdivisionBound k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k'
    · decide
    · rw [crossingSubdivisionBound]
      exact Nat.mul_pos (by decide) ih

private lemma le_crossingSubdivisionBound (k : ℕ) : k ≤ crossingSubdivisionBound k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k'
    · decide
    · rw [crossingSubdivisionBound]
      have hk : 1 ≤ crossingSubdivisionBound (k' + 1) := crossingSubdivisionBound_pos (k' + 1)
      omega

private abbrev prependZero {k n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin k)) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin k) :=
  Fin.cases 0 y

private lemma succAbove_succ_succ_eq {m : ℕ} (idx : Fin (m + 1)) (t : Fin m) :
    idx.succ.succAbove t.succ = (idx.succAbove t).succ := by
  rcases lt_or_ge t.castSucc idx with hlt | hle
  · have hlt' : t.succ.castSucc < idx.succ := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · have hle' : idx.succ ≤ t.succ.castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hle ⊢; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]

private lemma det_updateRow_univ_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) (α : Fin m → ℝ) (R : Fin m → Fin m → ℝ) :
    (M.updateRow j (∑ t : Fin m, α t • R t)).det =
      ∑ t : Fin m, α t * (M.updateRow j (R t)).det := by
  suffices ∀ s : Finset (Fin m),
      (M.updateRow j (∑ t ∈ s, α t • R t)).det =
        ∑ t ∈ s, α t * (M.updateRow j (R t)).det from this Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero j (by simp)
  | @insert t₀ s ht₀ ih =>
    rw [Finset.sum_insert ht₀, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Finset.sum_insert ht₀, ih]

private noncomputable def shearLinearEquiv (d' : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d' + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d' + 1)) where
  toFun x := WithLp.toLp 2 <|
    Fin.cases (∑ j : Fin (d' + 1), t ^ j.val * x j) (fun j : Fin d' ↦ x j.succ)
  map_add' x y := by
    ext c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · simp [mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' r x := by
    ext c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · simp [Finset.mul_sum, mul_left_comm]
    · simp
  invFun y := WithLp.toLp 2 <|
    Fin.cases (y 0 - ∑ j : Fin d', t ^ (j.val + 1) * y j.succ) (fun j : Fin d' ↦ y j.succ)
  left_inv x := by
    ext c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · simp [Fin.sum_univ_succ]
    · simp
  right_inv y := by
    ext c
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · simp [Fin.sum_univ_succ]
    · simp

private lemma coeff_sum_monomial_fin {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ x : Fin n, Polynomial.monomial x.val (c x)).coeff j.val = c j := by
  have hmap : ∀ s : Finset (Fin n),
      (∑ x ∈ s, Polynomial.monomial x.val (c x)).coeff j.val =
        ∑ x ∈ s, (Polynomial.monomial x.val (c x)).coeff j.val := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, Finset.sum_insert ha, ih]
  rw [hmap Finset.univ, Finset.sum_eq_single j]
  · simp
  · intro x _ hxj
    rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
    exact fun h ↦ absurd (Fin.ext h) hxj
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eval_sum_monomial_fin {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    (∑ x : Fin n, Polynomial.monomial x.val (c x)).eval t = ∑ x : Fin n, t ^ x.val * c x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [Polynomial.eval_monomial, mul_comm]

private lemma exists_shear_coord_zero_ne_zero {d' m : ℕ}
    (w : Fin m → EuclideanSpace ℝ (Fin (d' + 1))) (hw : ∀ i : Fin m, w i ≠ 0) :
    ∃ t : ℝ, ∀ i : Fin m, shearLinearEquiv d' t (w i) 0 ≠ 0 := by
  classical
  let poly (i : Fin m) : Polynomial ℝ :=
    ∑ j : Fin (d' + 1), Polynomial.monomial j.val (w i j)
  have hpoly_ne : ∀ i : Fin m, poly i ≠ 0 := by
    intro i h0
    apply hw i
    ext j
    have hcoeff := congr_arg (fun P : Polynomial ℝ ↦ P.coeff j.val) h0
    rw [coeff_sum_monomial_fin, Polynomial.coeff_zero] at hcoeff
    exact hcoeff
  let S : Finset ℝ := Finset.univ.biUnion fun i : Fin m ↦ (poly i).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
  refine ⟨t, fun i hzero ↦ ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr ?_⟩
  rw [Polynomial.mem_roots (hpoly_ne i), Polynomial.IsRoot.def, eval_sum_monomial_fin]
  exact hzero

private lemma inflection_no_neg_to_pos {d' n₂ : ℕ}
    {y : Fin n₂ → EuclideanSpace ℝ (Fin (d' + 1))}
    (hgp : EuclideanSpace.InGeneralPosition (prependZero y))
    (hcross : HasBoundedHyperplaneCrossings (d' + 2) (prependZero y))
    (hpos0 : ∀ f : Fin (d' + 1) ↪o Fin n₂, 0 < orientationDet (prependZero (y ∘ f)))
    {s : ℕ} (hs : s + (d' + 2) < n₂)
    (hDs_neg : orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + r.val, by omega⟩) < 0) :
    orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩) < 0 := by
  let P : Fin (d' + 1) → EuclideanSpace ℝ (Fin (d' + 1)) := fun r ↦ y ⟨s + 1 + r.val, by omega⟩
  have h0P_pos : 0 < orientationDet (Fin.cases 0 P) := by
    let fP : Fin (d' + 1) ↪o Fin n₂ :=
      OrderEmbedding.ofStrictMono (fun r ↦ ⟨s + 1 + r.val, by omega⟩)
        (fun a b h ↦ by simp only [Fin.mk_lt_mk]; omega)
    exact hpos0 fP
  have hDs_eq : orientationDet (Fin.cases (y ⟨s, by omega⟩) P) =
      orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + r.val, by omega⟩) := by
    congr 1
    funext r
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · simp
    · simp [P, Nat.add_right_comm, Nat.add_assoc]
  have hDs1_ne : orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩) ≠ 0 := by
    let g₁ : Fin (d' + 2) ↪o Fin (n₂ + 1) :=
      OrderEmbedding.ofStrictMono (fun r ↦ Fin.succ ⟨s + 1 + r.val, by omega⟩)
        (fun a b h ↦ Fin.succ_lt_succ_iff.mpr (by simp only [Fin.mk_lt_mk]; omega))
    have hcomp : prependZero y ∘ g₁ =
        fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩ := rfl
    rw [← hcomp]
    exact InGeneralPosition.orientationDet_ne_zero hgp g₁
  by_contra hnot_neg
  have hDs1_pos : 0 < orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩) :=
    lt_of_le_of_ne (not_lt.mp hnot_neg) hDs1_ne.symm
  have hlast_val : orientationDet (Fin.cases (y ⟨s + 1 + (d' + 1), by omega⟩) P) =
      (-1 : ℝ) ^ (d' + 1) *
        orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩) := by
    have hsnoc : Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d' + 1)))
        P (y ⟨s + 1 + (d' + 1), by omega⟩) =
        fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩ := by
      funext r
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl <;> simp [P]
    have hrot := orientationDet_snoc P (y ⟨s + 1 + (d' + 1), by omega⟩)
    rw [hsnoc] at hrot
    have hpm : ((-1 : ℝ) ^ (d' + 1)) * ((-1 : ℝ) ^ (d' + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    calc orientationDet (Fin.cases (y ⟨s + 1 + (d' + 1), by omega⟩) P)
        = ((-1 : ℝ) ^ (d' + 1) * (-1 : ℝ) ^ (d' + 1)) *
            orientationDet (Fin.cases (y ⟨s + 1 + (d' + 1), by omega⟩) P) := by rw [hpm, one_mul]
      _ = (-1 : ℝ) ^ (d' + 1) * ((-1 : ℝ) ^ (d' + 1) *
            orientationDet (Fin.cases (y ⟨s + 1 + (d' + 1), by omega⟩) P)) := by ring
      _ = (-1 : ℝ) ^ (d' + 1) *
            orientationDet (fun r : Fin (d' + 2) ↦ y ⟨s + 1 + r.val, by omega⟩) := by rw [← hrot]
  obtain ⟨a₀, b₀, hl₀⟩ := orientationDet_affine_slot_zero P
  have hl₀_P : ∀ m : Fin (d' + 1), b₀ + ∑ j : Fin (d' + 1), a₀ j * P m j = 0 := by
    intro m
    rw [← hl₀ (P m)]
    exact orientationDet_eq_zero_of_eq (Fin.succ_ne_zero m).symm (by simp)
  have hlag : ∀ m : Fin (d' + 1), ∃ (am : Fin (d' + 1) → ℝ) (bm : ℝ),
      ∀ m' : Fin (d' + 1), bm + ∑ j : Fin (d' + 1), am j * P m' j = if m' = m then 1 else 0 := by
    intro m
    let Qm : Fin (d' + 1) → EuclideanSpace ℝ (Fin (d' + 1)) :=
      Function.update P m (y ⟨s, by omega⟩)
    obtain ⟨am', bm', hQm⟩ := orientationDet_affine_slot_zero Qm
    have hval_m : orientationDet (Fin.cases (P m) Qm) =
        -orientationDet (Fin.cases (y ⟨s, by omega⟩) P) := by
      let σ : Equiv.Perm (Fin (d' + 2)) := Equiv.swap 0 m.succ
      have hcomp : Fin.cases (P m) Qm = (Fin.cases (y ⟨s, by omega⟩) P) ∘ σ := by
        funext r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · simp [σ, Qm]
        · by_cases hrm : r' = m
          · subst hrm; simp [σ, Qm]
          · have hne1 : r'.succ ≠ (0 : Fin (d' + 2)) := Fin.succ_ne_zero r'
            have hne2 : r'.succ ≠ m.succ := Fin.succ_inj.not.mpr hrm
            simp [σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, Qm, hrm]
      rw [hcomp, orientationDet_comp_perm, Equiv.Perm.sign_swap (Fin.succ_ne_zero m).symm]
      simp
    have hval_ne : orientationDet (Fin.cases (P m) Qm) ≠ 0 := by
      rw [hval_m, hDs_eq]
      linarith
    let c_inv : ℝ := (orientationDet (Fin.cases (P m) Qm))⁻¹
    refine ⟨fun j ↦ c_inv * am' j, c_inv * bm', fun m' ↦ ?_⟩
    have hlin : c_inv * bm' + ∑ j : Fin (d' + 1), (c_inv * am' j) * P m' j =
        c_inv * orientationDet (Fin.cases (P m') Qm) := by
      rw [hQm (P m'), mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin]
    by_cases hm' : m' = m
    · subst hm'
      simp [c_inv, inv_mul_cancel₀ hval_ne]
    · have h0 : orientationDet (Fin.cases (P m') Qm) = 0 :=
        orientationDet_eq_zero_of_eq (Fin.succ_ne_zero m').symm (by simp [Qm, hm'])
      simp [hm', h0]
  choose ag bg hlag_eq using hlag
  let gA (j : Fin (d' + 1)) : ℝ := ∑ m : Fin (d' + 1), (-1 : ℝ) ^ (m.val + 2) * ag m j
  let gB : ℝ := ∑ m : Fin (d' + 1), (-1 : ℝ) ^ (m.val + 2) * bg m
  let gVal (x : EuclideanSpace ℝ (Fin (d' + 1))) : ℝ := gB + ∑ j : Fin (d' + 1), gA j * x j
  have hgVal_eq : ∀ x : EuclideanSpace ℝ (Fin (d' + 1)),
      gVal x = ∑ m : Fin (d' + 1), (-1 : ℝ) ^ (m.val + 2) *
        (bg m + ∑ j : Fin (d' + 1), ag m j * x j) := by
    intro x
    have hcomm_sum : ∑ j : Fin (d' + 1), gA j * x j =
        ∑ m : Fin (d' + 1), ∑ j : Fin (d' + 1), (-1 : ℝ) ^ (m.val + 2) * ag m j * x j := by
      dsimp [gA]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    dsimp [gVal, gB]
    rw [hcomm_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hgVal_P : ∀ m' : Fin (d' + 1), gVal (P m') = (-1 : ℝ) ^ (m'.val + 2) := by
    intro m'
    rw [hgVal_eq, Finset.sum_eq_single m']
    · simp [hlag_eq m' m']
    · intro m _ hmm'
      simp [hlag_eq m m', Ne.symm hmm']
    · intro hm'; exact absurd (Finset.mem_univ m') hm'
  let lVal (x : EuclideanSpace ℝ (Fin (d' + 1))) : ℝ := b₀ + ∑ j : Fin (d' + 1), a₀ j * x j
  have hl0_pos : 0 < lVal 0 := by
    change 0 < b₀ + ∑ j : Fin (d' + 1), a₀ j * (0 : EuclideanSpace ℝ (Fin (d' + 1))) j
    rw [← hl₀ 0]
    exact h0P_pos
  have hls_neg : lVal (y ⟨s, by omega⟩) < 0 := by
    dsimp [lVal]; rw [← hl₀, hDs_eq]; exact hDs_neg
  have hllast_pos : 0 < (-1 : ℝ) ^ (d' + 3) * lVal (y ⟨s + 1 + (d' + 1), by omega⟩) := by
    change 0 < (-1 : ℝ) ^ (d' + 3) *
      (b₀ + ∑ j : Fin (d' + 1), a₀ j * y ⟨s + 1 + (d' + 1), by omega⟩ j)
    rw [← hl₀, hlast_val, ← mul_assoc]
    have hpow : (-1 : ℝ) ^ (d' + 3) * (-1 : ℝ) ^ (d' + 1) = 1 := by
      calc (-1 : ℝ) ^ (d' + 3) * (-1 : ℝ) ^ (d' + 1)
          = (-1 : ℝ) ^ (2 * (d' + 2)) := by rw [← pow_add]; congr 1; omega
        _ = ((-1 : ℝ) ^ 2) ^ (d' + 2) := pow_mul (-1) 2 (d' + 2)
        _ = 1 := by norm_num
    rw [hpow, one_mul]
    exact hDs1_pos
  let Bnd : ℝ :=
    1 + |gVal 0| + |gVal (y ⟨s, by omega⟩)| + |gVal (y ⟨s + 1 + (d' + 1), by omega⟩)|
  have hBnd_pos : 0 < Bnd := by
    have h1 := abs_nonneg (gVal 0)
    have h2 := abs_nonneg (gVal (y ⟨s, by omega⟩))
    have h3 := abs_nonneg (gVal (y ⟨s + 1 + (d' + 1), by omega⟩))
    dsimp [Bnd]; linarith
  let minL : ℝ := min (lVal 0) (min (-lVal (y ⟨s, by omega⟩))
    ((-1 : ℝ) ^ (d' + 3) * lVal (y ⟨s + 1 + (d' + 1), by omega⟩)))
  have hminL_pos : 0 < minL := lt_min hl0_pos (lt_min (neg_pos.mpr hls_neg) hllast_pos)
  let ε : ℝ := minL / (2 * Bnd)
  have hε_pos : 0 < ε := by positivity
  have hε_mul : ε * Bnd = minL / 2 := by
    dsimp [ε]; have hBne : Bnd ≠ 0 := hBnd_pos.ne'; field_simp
  let f_fn : Fin (d' + 4) → Fin (n₂ + 1) :=
    Fin.cases 0 (fun t : Fin (d' + 3) ↦ Fin.succ ⟨s + t.val, by omega⟩)
  have hf_mono : StrictMono f_fn := by
    intro r₁ r₂ hlt
    rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨t₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨t₂, rfl⟩
    · exact absurd hlt (lt_irrefl _)
    · exact Fin.succ_pos _
    · exact absurd hlt (not_lt_of_gt (Fin.succ_pos _))
    · exact Fin.succ_lt_succ_iff.mpr
        (by simp only [Fin.mk_lt_mk]; exact Nat.add_lt_add_left (Fin.succ_lt_succ_iff.mp hlt) s)
  let fEmb : Fin (d' + 4) ↪o Fin (n₂ + 1) := OrderEmbedding.ofStrictMono f_fn hf_mono
  refine hcross (fun j ↦ a₀ j + ε * gA j) (b₀ + ε * gB) fEmb fun r ↦ ?_
  have hval_comb : ∀ x : EuclideanSpace ℝ (Fin (d' + 1)),
      (b₀ + ε * gB) + ∑ j : Fin (d' + 1), (a₀ j + ε * gA j) * x j = lVal x + ε * gVal x := by
    intro x
    simp only [lVal, gVal, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    ring_nf
  rw [hval_comb]
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨t, rfl⟩
  · have hfr : prependZero y (fEmb 0) = 0 := rfl
    rw [Fin.val_zero, hfr, pow_zero, one_mul]
    have hle_min : minL ≤ lVal 0 := min_le_left _ _
    have habs : -Bnd ≤ gVal 0 := by
      have := neg_abs_le (gVal 0)
      have := abs_nonneg (gVal (y ⟨s, by omega⟩))
      have := abs_nonneg (gVal (y ⟨s + 1 + (d' + 1), by omega⟩))
      dsimp [Bnd]; linarith
    have hεg : -(minL / 2) ≤ ε * gVal 0 := by
      calc -(minL / 2) = ε * (-Bnd) := by linarith [hε_mul]
        _ ≤ ε * gVal 0 := mul_le_mul_of_nonneg_left habs hε_pos.le
    linarith
  · rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · have hfr : prependZero y (fEmb (0 : Fin (d' + 3)).succ) = y ⟨s, by omega⟩ := by
        change y ⟨s + 0, _⟩ = y ⟨s, _⟩
        congr 1
      rw [Fin.val_succ, Fin.val_zero, zero_add, pow_one, hfr]
      have hle_min : minL ≤ -lVal (y ⟨s, by omega⟩) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have habs : gVal (y ⟨s, by omega⟩) ≤ Bnd := by
        have := le_abs_self (gVal (y ⟨s, by omega⟩))
        have := abs_nonneg (gVal 0)
        have := abs_nonneg (gVal (y ⟨s + 1 + (d' + 1), by omega⟩))
        dsimp [Bnd]; linarith
      have hεg : ε * gVal (y ⟨s, by omega⟩) ≤ minL / 2 := by
        calc ε * gVal (y ⟨s, by omega⟩) ≤ ε * Bnd := mul_le_mul_of_nonneg_left habs hε_pos.le
          _ = minL / 2 := hε_mul
      linarith
    · rcases Fin.eq_castSucc_or_eq_last t' with ⟨m, rfl⟩ | rfl
      · have hfr : prependZero y (fEmb m.castSucc.succ.succ) = P m := by
          change y ⟨s + (m.val + 1), _⟩ = y ⟨s + 1 + m.val, _⟩
          congr 1
          exact Fin.ext (by simp only; omega)
        have hval_r : m.castSucc.succ.succ.val = m.val + 2 := rfl
        rw [hfr, hval_r, show lVal (P m) = 0 from hl₀_P m, zero_add, hgVal_P m]
        have hsq : (-1 : ℝ) ^ (m.val + 2) * (ε * (-1 : ℝ) ^ (m.val + 2)) = ε := by
          calc (-1 : ℝ) ^ (m.val + 2) * (ε * (-1 : ℝ) ^ (m.val + 2))
              = ε * ((-1 : ℝ) ^ 2) ^ (m.val + 2) := by
                rw [← pow_mul, mul_comm 2 (m.val + 2), pow_mul]; ring
            _ = ε := by norm_num
        rw [hsq]
        exact hε_pos
      · have hfr : prependZero y (fEmb (Fin.last (d' + 1)).succ.succ) =
            y ⟨s + 1 + (d' + 1), by omega⟩ := by
          change y ⟨s + ((d' + 1) + 1), _⟩ = y ⟨s + 1 + (d' + 1), _⟩
          congr 1
          exact Fin.ext (by simp only; omega)
        have hval_r : (Fin.last (d' + 1)).succ.succ.val = d' + 3 := rfl
        rw [hfr, hval_r, mul_add]
        have hle_min : minL ≤ (-1 : ℝ) ^ (d' + 3) * lVal (y ⟨s + 1 + (d' + 1), by omega⟩) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have habs : -Bnd ≤ (-1 : ℝ) ^ (d' + 3) * gVal (y ⟨s + 1 + (d' + 1), by omega⟩) := by
          have hnorm : |(-1 : ℝ) ^ (d' + 3) * gVal (y ⟨s + 1 + (d' + 1), by omega⟩)| =
              |gVal (y ⟨s + 1 + (d' + 1), by omega⟩)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have := neg_abs_le ((-1 : ℝ) ^ (d' + 3) * gVal (y ⟨s + 1 + (d' + 1), by omega⟩))
          rw [hnorm] at this
          have := abs_nonneg (gVal 0)
          have := abs_nonneg (gVal (y ⟨s, by omega⟩))
          dsimp [Bnd]; linarith
        have hεg : -(minL / 2) ≤
            (-1 : ℝ) ^ (d' + 3) * (ε * gVal (y ⟨s + 1 + (d' + 1), by omega⟩)) := by
          calc -(minL / 2) = ε * (-Bnd) := by linarith [hε_mul]
            _ ≤ ε * ((-1 : ℝ) ^ (d' + 3) * gVal (y ⟨s + 1 + (d' + 1), by omega⟩)) :=
                mul_le_mul_of_nonneg_left habs hε_pos.le
            _ = (-1 : ℝ) ^ (d' + 3) * (ε * gVal (y ⟨s + 1 + (d' + 1), by omega⟩)) := by ring
        linarith

private lemma plucker_exchange_step {d' n₂ : ℕ}
    {y : Fin n₂ → EuclideanSpace ℝ (Fin (d' + 1))}
    (hpos0 : ∀ f : Fin (d' + 1) ↪o Fin n₂, 0 < orientationDet (prependZero (y ∘ f)))
    (c : Fin (d' + 3) ↪o Fin n₂) (idx : Fin (d' + 1)) (s : ℝ)
    (h_left : 0 < s * orientationDet (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c))
    (h_right : 0 < s * orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c)) :
    0 < s * orientationDet (y ∘ (Fin.succAboveOrderEmb idx.castSucc.succ).trans c) := by
  let qHom (x : EuclideanSpace ℝ (Fin (d' + 1))) : Fin (d' + 2) → ℝ := Fin.cases 1 (fun j ↦ x j)
  let row1 : Fin (d' + 2) := (0 : Fin (d' + 1)).succ
  let mid : Fin (d' + 1) ↪o Fin n₂ :=
    OrderEmbedding.ofStrictMono (fun t ↦ c t.castSucc.succ)
      (fun a b h ↦ c.strictMono (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr h)))
  let B : Fin d' ↪o Fin n₂ := (Fin.succAboveOrderEmb idx).trans mid
  let fA : Fin (d' + 1) ↪o Fin n₂ :=
    OrderEmbedding.ofStrictMono (Fin.cases (c 0) B) (fun a b h ↦ by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd h (lt_irrefl _)
      · exact c.strictMono (Fin.succ_pos _)
      · exact absurd h (not_lt_of_gt (Fin.succ_pos _))
      · exact B.strictMono (Fin.succ_lt_succ_iff.mp h))
  let fB_last : Fin (d' + 1) ↪o Fin n₂ :=
    OrderEmbedding.ofStrictMono (Fin.snoc (α := fun _ ↦ Fin n₂) B (c (Fin.last (d' + 2))))
      (fun a b h ↦ by
        rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc]
          exact B.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)
        · simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact c.strictMono (Fin.lt_def.mpr
            (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega))
        · exact absurd h (not_lt_of_gt (Fin.castSucc_lt_last b'))
        · exact absurd h (lt_irrefl _))
  have hAdet_pos : 0 < orientationDet (prependZero (y ∘ fA)) := hpos0 fA
  have hmid_pos : 0 < orientationDet (prependZero (y ∘ mid)) := hpos0 mid
  have hBlast_pos : 0 < orientationDet (prependZero (y ∘ fB_last)) := hpos0 fB_last
  let A : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℝ := orientationMatrix (prependZero (y ∘ fA))
  have hAdet_eq : A.det = orientationDet (prependZero (y ∘ fA)) := rfl
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (hAdet_eq ▸ hAdet_pos.ne')
  let v_cr : Fin (d' + 2) → ℝ := qHom (y (c idx.castSucc.succ))
  let α : Fin (d' + 2) → ℝ := Matrix.vecMul v_cr A⁻¹
  have hv_cr_sum : v_cr = ∑ m : Fin (d' + 2), α m • (fun col ↦ A m col) := by
    have hmul : Matrix.vecMul α A = v_cr := by
      dsimp [α]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hA_unit, Matrix.vecMul_one]
    ext j
    rw [← hmul]
    simp [Matrix.vecMul, dotProduct]
  let rows0B : Fin (d' + 1) → Fin (d' + 2) → ℝ := Fin.cases (qHom 0) (fun t ↦ qHom (y (B t)))
  let rowsc0B : Fin (d' + 1) → Fin (d' + 2) → ℝ :=
    Fin.cases (qHom (y (c 0))) (fun t ↦ qHom (y (B t)))
  have hA_row : ∀ m : Fin (d' + 2), (fun col ↦ A m col) = Fin.cases (qHom 0) rowsc0B m := by
    intro m
    ext col
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
    · rfl
    · rcases Fin.eq_zero_or_eq_succ m' with rfl | ⟨t, rfl⟩ <;> rfl
  -- 1. Relate α row1 * A.det to orientationDet (prependZero (y ∘ mid))
  have hα1 : α row1 * A.det = (-1 : ℝ) ^ idx.val * orientationDet (prependZero (y ∘ mid)) := by
    have hupd1 : (A.updateRow row1 v_cr).det = α row1 * A.det := by
      rw [hv_cr_sum]
      simpa using Matrix.det_updateRow_sum A row1 α
    have h1_ins : A.updateRow row1 v_cr =
        Matrix.of (row1.insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ) v_cr rows0B) := by
      ext r col
      by_cases hr1 : r = row1
      · rw [hr1]; simp
      · rw [Matrix.updateRow_ne hr1, congr_fun (hA_row r) col, Matrix.of_apply]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · have hs0 : row1.succAbove 0 = 0 := rfl
          conv_rhs => rw [← hs0, Fin.insertNth_apply_succAbove]
          rfl
        · rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨t, rfl⟩
          · exact absurd rfl hr1
          · have hst : row1.succAbove t.succ = t.succ.succ := by
              rw [Fin.succAbove_of_le_castSucc]
              · simp [row1, Fin.le_def]
            conv_rhs => rw [← hst, Fin.insertNth_apply_succAbove]
            rfl
    have hmid_ins : orientationMatrix (prependZero (y ∘ mid)) =
        Matrix.of (idx.succ.insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ) v_cr rows0B) := by
      ext r col
      change qHom (prependZero (y ∘ mid) r) col = _
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hs0 : idx.succ.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt idx.succ 0 (Fin.succ_pos idx)
        conv_rhs => rw [Matrix.of_apply, ← hs0, Fin.insertNth_apply_succAbove]
        rfl
      · by_cases hr' : r' = idx
        · rw [hr']
          conv_rhs => rw [Matrix.of_apply, Fin.insertNth_apply_same]
          rfl
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hr'
          have hst : idx.succ.succAbove t.succ = (idx.succAbove t).succ :=
            succAbove_succ_succ_eq idx t
          conv_rhs => rw [Matrix.of_apply, ← hst, Fin.insertNth_apply_succAbove]
          rfl
    have hd1 := det_insertNth_row row1 v_cr rows0B
    have hd2 := det_insertNth_row idx.succ v_cr rows0B
    have hrow1_val : row1.val = 1 := rfl
    rw [← h1_ins, hupd1, hrow1_val, pow_one] at hd1
    rw [← hmid_ins, ← orientationDet_def, Fin.val_succ] at hd2
    have hbase : (Matrix.of (Fin.cases v_cr rows0B)).det = -(α row1 * A.det) := by linarith
    rw [hbase] at hd2
    have hpm : ((-1 : ℝ) ^ idx.val) * ((-1 : ℝ) ^ idx.val) = 1 := by
      rw [← mul_pow]; norm_num
    calc α row1 * A.det
        = (-1 : ℝ) ^ idx.val * ((-1 : ℝ) ^ (idx.val + 1) * (-(α row1 * A.det))) := by
            rw [pow_succ]; linear_combination - (α row1 * A.det) * hpm
      _ = (-1 : ℝ) ^ idx.val * orientationDet (prependZero (y ∘ mid)) := by rw [← hd2]
  -- 2. Relate α 0 * A.det to Δ_left
  have hα0 : orientationDet (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c) =
      (-1 : ℝ) ^ (idx.val + 1) * (α 0 * A.det) := by
    have hupd0 : (A.updateRow 0 v_cr).det = α 0 * A.det := by
      rw [hv_cr_sum]
      simpa using Matrix.det_updateRow_sum A 0 α
    have h0_eq : A.updateRow 0 v_cr = Matrix.of (Fin.cases v_cr rowsc0B) := by
      ext r col
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · simp
      · rw [Matrix.updateRow_ne (Fin.succ_ne_zero r'), congr_fun (hA_row r'.succ) col]; rfl
    have hleft_ins : orientationMatrix (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c) =
        Matrix.of (idx.succ.insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ) v_cr rowsc0B) := by
      ext r col
      change qHom (y (c ((Fin.last (d' + 2)).succAbove r))) col = _
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hs0 : idx.succ.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt idx.succ 0 (Fin.succ_pos idx)
        conv_rhs => rw [Matrix.of_apply, ← hs0, Fin.insertNth_apply_succAbove]
        rw [congr_fun Fin.succAbove_last 0]; rfl
      · by_cases hr' : r' = idx
        · rw [hr']
          conv_rhs => rw [Matrix.of_apply, Fin.insertNth_apply_same]
          rw [congr_fun Fin.succAbove_last idx.succ]; rfl
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hr'
          have hst : idx.succ.succAbove t.succ = (idx.succAbove t).succ :=
            succAbove_succ_succ_eq idx t
          conv_rhs => rw [Matrix.of_apply, ← hst, Fin.insertNth_apply_succAbove]
          rw [congr_fun Fin.succAbove_last (idx.succAbove t).succ]; rfl
    rw [orientationDet_def, hleft_ins, det_insertNth_row, ← h0_eq, hupd0, Fin.val_succ]
  -- 3. Expand M_last.updateRow row1 v_cr using hv_cr_sum
  let v_last : Fin (d' + 2) → ℝ := qHom (y (c (Fin.last (d' + 2))))
  let M_last : Matrix (Fin (d' + 2)) (Fin (d' + 2)) ℝ := A.updateRow 0 v_last
  have hM_last_row : ∀ m : Fin (d' + 2),
      (fun col ↦ M_last m col) = Fin.cases v_last rowsc0B m := by
    intro m
    ext col
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
    · simp [M_last]
    · simp [M_last, congr_fun (hA_row m'.succ) col]
  have htarget : orientationDet (y ∘ (Fin.succAboveOrderEmb idx.castSucc.succ).trans c) =
      (-1 : ℝ) ^ (d' + 1) * M_last.det := by
    have hMl_eq : M_last = Matrix.of (Fin.cases v_last rowsc0B) := by
      ext r col; rw [congr_fun (hM_last_row r) col]; rfl
    have ht_ins : orientationMatrix (y ∘ (Fin.succAboveOrderEmb idx.castSucc.succ).trans c) =
        Matrix.of ((Fin.last (d' + 1)).insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ)
          v_last rowsc0B) := by
      ext r col
      change qHom (y (c (idx.castSucc.succ.succAbove r))) col = _
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · conv_rhs => rw [Matrix.of_apply, ← congr_fun Fin.succAbove_last r',
          Fin.insertNth_apply_succAbove]
        rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨t, rfl⟩
        · have hc0 : idx.castSucc.succ.succAbove 0 = 0 :=
            Fin.succAbove_of_castSucc_lt _ 0 (Fin.succ_pos _)
          rw [Fin.castSucc_zero, hc0]; rfl
        · have hct : idx.castSucc.succ.succAbove t.succ.castSucc =
              (idx.succAbove t).castSucc.succ := by
            rcases lt_or_ge t.castSucc idx with hlt | hle
            · have h1 : t.succ.castSucc.castSucc < idx.castSucc.succ := by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
              rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ hlt]
              rfl
            · have h1 : idx.castSucc.succ ≤ t.succ.castSucc.castSucc := by
                simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hle ⊢; omega
              rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ hle]
          rw [hct]; rfl
      · conv_rhs => rw [Matrix.of_apply, Fin.insertNth_apply_same]
        have hcl : idx.castSucc.succ.succAbove (Fin.last (d' + 1)) = Fin.last (d' + 2) :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega))
        rw [hcl]
    rw [orientationDet_def, ht_ins, det_insertNth_row, ← hMl_eq, Fin.val_last]
  have hright_det : (M_last.updateRow row1 v_cr).det =
      (-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ (d' + 1) *
        orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c) := by
    let rowsLastB : Fin (d' + 1) → Fin (d' + 2) → ℝ :=
      Fin.cases v_last (fun t ↦ qHom (y (B t)))
    have h1_ins : M_last.updateRow row1 v_cr =
        Matrix.of (row1.insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ) v_cr rowsLastB) := by
      ext r col
      by_cases hr1 : r = row1
      · rw [hr1]; simp
      · rw [Matrix.updateRow_ne hr1, congr_fun (hM_last_row r) col, Matrix.of_apply]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · have hs0 : row1.succAbove 0 = 0 := rfl
          conv_rhs => rw [← hs0, Fin.insertNth_apply_succAbove]
          rfl
        · rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨t, rfl⟩
          · exact absurd rfl hr1
          · have hst : row1.succAbove t.succ = t.succ.succ := by
              rw [Fin.succAbove_of_le_castSucc]
              · simp [row1, Fin.le_def]
            conv_rhs => rw [← hst, Fin.insertNth_apply_succAbove]
            rfl
    have hsnoc_eq : (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c) =
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d' + 1)))
          (y ∘ mid) (y (c (Fin.last (d' + 2)))) := by
      funext r
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; rfl
      · rw [Fin.snoc_last]; rfl
    have hmid_last_ins : orientationMatrix (Fin.cases (y (c (Fin.last (d' + 2)))) (y ∘ mid)) =
        Matrix.of (idx.succ.insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ) v_cr rowsLastB) := by
      ext r col
      change qHom ((Fin.cases (y (c (Fin.last (d' + 2)))) (y ∘ mid) : Fin (d' + 2) → _) r) col = _
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hs0 : idx.succ.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt idx.succ 0 (Fin.succ_pos idx)
        conv_rhs => rw [Matrix.of_apply, ← hs0, Fin.insertNth_apply_succAbove]
        rfl
      · by_cases hr' : r' = idx
        · rw [hr']
          conv_rhs => rw [Matrix.of_apply, Fin.insertNth_apply_same]
          rfl
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hr'
          have hst : idx.succ.succAbove t.succ = (idx.succAbove t).succ :=
            succAbove_succ_succ_eq idx t
          conv_rhs => rw [Matrix.of_apply, ← hst, Fin.insertNth_apply_succAbove]
          rfl
    have hd1 := det_insertNth_row row1 v_cr rowsLastB
    have hd2 := det_insertNth_row idx.succ v_cr rowsLastB
    have hrow1_val : row1.val = 1 := rfl
    rw [← h1_ins, hrow1_val, pow_one] at hd1
    rw [← hmid_last_ins, ← orientationDet_def, Fin.val_succ] at hd2
    have hbase : (Matrix.of (Fin.cases v_cr rowsLastB)).det = -(M_last.updateRow row1 v_cr).det :=
      by linarith [hd1]
    rw [hbase] at hd2
    have hrot := orientationDet_snoc (y ∘ mid) (y (c (Fin.last (d' + 2))))
    rw [← hsnoc_eq] at hrot
    have hpm1 : ((-1 : ℝ) ^ idx.val) * ((-1 : ℝ) ^ idx.val) = 1 := by
      rw [← mul_pow]; norm_num
    have hpm2 : ((-1 : ℝ) ^ (d' + 1)) * ((-1 : ℝ) ^ (d' + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    have hstep1 : (M_last.updateRow row1 v_cr).det =
        (-1 : ℝ) ^ idx.val * orientationDet (Fin.cases (y (c (Fin.last (d' + 2)))) (y ∘ mid)) := by
      calc (M_last.updateRow row1 v_cr).det
          = (-1 : ℝ) ^ idx.val * ((-1 : ℝ) ^ (idx.val + 1) *
              (-(M_last.updateRow row1 v_cr).det)) := by
              rw [pow_succ]; linear_combination -(M_last.updateRow row1 v_cr).det * hpm1
        _ = (-1 : ℝ) ^ idx.val *
              orientationDet (Fin.cases (y (c (Fin.last (d' + 2)))) (y ∘ mid)) := by rw [← hd2]
    calc (M_last.updateRow row1 v_cr).det
        = (-1 : ℝ) ^ idx.val * (((-1 : ℝ) ^ (d' + 1) * (-1 : ℝ) ^ (d' + 1)) *
            orientationDet (Fin.cases (y (c (Fin.last (d' + 2)))) (y ∘ mid))) := by
            rw [hpm2, one_mul, hstep1]
      _ = (-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ (d' + 1) *
            ((-1 : ℝ) ^ (d' + 1) *
              orientationDet (Fin.cases (y (c (Fin.last (d' + 2)))) (y ∘ mid))) := by ring
      _ = (-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ (d' + 1) *
            orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c) := by
            rw [← hrot]
  have hterm0 : (M_last.updateRow row1 (fun col ↦ A 0 col)).det =
      (-1 : ℝ) ^ (d' + 1) * orientationDet (prependZero (y ∘ fB_last)) := by
    have h0_eq : M_last.updateRow row1 (fun col ↦ A 0 col) =
        Matrix.of (Fin.cases v_last rows0B) := by
      ext r col
      by_cases hr1 : r = row1
      · rw [hr1]
        change A 0 col = rows0B 0 col
        rfl
      · rw [Matrix.updateRow_ne hr1, congr_fun (hM_last_row r) col, Matrix.of_apply]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · rfl
        · rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨t, rfl⟩
          · exact absurd rfl hr1
          · rfl
    have hBl_ins : orientationMatrix (prependZero (y ∘ fB_last)) =
        Matrix.of ((Fin.last (d' + 1)).insertNth (α := fun _ ↦ Fin (d' + 2) → ℝ)
          v_last rows0B) := by
      ext r col
      change qHom (prependZero (y ∘ fB_last) r) col = _
      rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
      · conv_rhs => rw [Matrix.of_apply, ← congr_fun Fin.succAbove_last r',
          Fin.insertNth_apply_succAbove]
        rcases Fin.eq_zero_or_eq_succ r' with rfl | ⟨t, rfl⟩
        · rfl
        · have ht : prependZero (y ∘ fB_last) t.succ.castSucc = y (B t) := by
            change y (Fin.snoc (α := fun _ ↦ Fin n₂) B (c (Fin.last (d' + 2))) t.castSucc) = _
            rw [Fin.snoc_castSucc]
          rw [ht]; rfl
      · conv_rhs => rw [Matrix.of_apply, Fin.insertNth_apply_same]
        have hl : prependZero (y ∘ fB_last) (Fin.last (d' + 1)) = y (c (Fin.last (d' + 2))) := by
          change y (Fin.snoc (α := fun _ ↦ Fin n₂) B (c (Fin.last (d' + 2))) (Fin.last d')) = _
          rw [Fin.snoc_last]
        rw [hl]
    have hd := det_insertNth_row (Fin.last (d' + 1)) v_last rows0B
    rw [← hBl_ins, ← orientationDet_def, ← h0_eq, Fin.val_last] at hd
    have hpm : ((-1 : ℝ) ^ (d' + 1)) * ((-1 : ℝ) ^ (d' + 1)) = 1 := by
      rw [← mul_pow]; norm_num
    calc (M_last.updateRow row1 (fun col ↦ A 0 col)).det
        = ((-1 : ℝ) ^ (d' + 1) * (-1 : ℝ) ^ (d' + 1)) *
            (M_last.updateRow row1 (fun col ↦ A 0 col)).det := by rw [hpm, one_mul]
      _ = (-1 : ℝ) ^ (d' + 1) * orientationDet (prependZero (y ∘ fB_last)) := by
            rw [hd]; ring
  have hexp_sum : (M_last.updateRow row1 v_cr).det =
      α 0 * (M_last.updateRow row1 (fun col ↦ A 0 col)).det + α row1 * M_last.det := by
    conv_lhs => rw [hv_cr_sum]
    rw [det_updateRow_univ_sum M_last row1 α (fun m col ↦ A m col),
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1_self : M_last.updateRow row1 (fun col ↦ A row1 col) = M_last := by
      ext r col
      by_cases hr1 : r = row1
      · rw [hr1]; simp [M_last, row1]
      · simp [Matrix.updateRow_ne hr1]
    have hrest : ∑ t : Fin d',
        α t.succ.succ * (M_last.updateRow row1 (fun col ↦ A t.succ.succ col)).det = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne_row1 : t.succ.succ ≠ row1 := by
        intro h; have := Fin.ext_iff.mp h; simp [row1] at this
      have hzero : (M_last.updateRow row1 (fun col ↦ A t.succ.succ col)).det = 0 := by
        apply Matrix.det_zero_of_row_eq hne_row1.symm
        ext col
        simp [M_last, Matrix.updateRow_ne hne_row1]
      rw [hzero, mul_zero]
    rw [h1_self, hrest, add_zero]
  have hpm_idx : ((-1 : ℝ) ^ idx.val) * ((-1 : ℝ) ^ idx.val) = 1 := by
    rw [← mul_pow]; norm_num
  have hpm_d : ((-1 : ℝ) ^ (d' + 1)) * ((-1 : ℝ) ^ (d' + 1)) = 1 := by
    rw [← mul_pow]; norm_num
  have h3term : orientationDet (prependZero (y ∘ mid)) *
      orientationDet (y ∘ (Fin.succAboveOrderEmb idx.castSucc.succ).trans c) =
      orientationDet (prependZero (y ∘ fA)) *
        orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c) +
      orientationDet (prependZero (y ∘ fB_last)) *
        orientationDet (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c) := by
    let Δ_target := orientationDet (y ∘ (Fin.succAboveOrderEmb idx.castSucc.succ).trans c)
    let Δ_left := orientationDet (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c)
    let Δ_right := orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c)
    let Δ_mid := orientationDet (prependZero (y ∘ mid))
    let Δ_Blast := orientationDet (prependZero (y ∘ fB_last))
    have hα0' : α 0 * A.det = -((-1 : ℝ) ^ idx.val * Δ_left) := by
      have h : Δ_left = (-1 : ℝ) ^ (idx.val + 1) * (α 0 * A.det) := hα0
      rw [pow_succ] at h
      calc α 0 * A.det
          = ((-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ idx.val) * (α 0 * A.det) := by rw [hpm_idx, one_mul]
        _ = -((-1 : ℝ) ^ idx.val * ((-1 : ℝ) ^ idx.val * (-1 : ℝ) * (α 0 * A.det))) := by ring
        _ = -((-1 : ℝ) ^ idx.val * Δ_left) := by rw [← h]
    have h1 : (-1 : ℝ) ^ idx.val * Δ_right = α 0 * Δ_Blast + α row1 * Δ_target := by
      have h := hexp_sum
      rw [hright_det, hterm0] at h
      change (-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ (d' + 1) * Δ_right =
        α 0 * ((-1 : ℝ) ^ (d' + 1) * Δ_Blast) + α row1 * M_last.det at h
      have ht : Δ_target = (-1 : ℝ) ^ (d' + 1) * M_last.det := htarget
      calc (-1 : ℝ) ^ idx.val * Δ_right
          = ((-1 : ℝ) ^ (d' + 1) * (-1 : ℝ) ^ (d' + 1)) * ((-1 : ℝ) ^ idx.val * Δ_right) := by
              rw [hpm_d, one_mul]
        _ = (-1 : ℝ) ^ (d' + 1) * ((-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ (d' + 1) * Δ_right) := by ring
        _ = (-1 : ℝ) ^ (d' + 1) *
              (α 0 * ((-1 : ℝ) ^ (d' + 1) * Δ_Blast) + α row1 * M_last.det) := by rw [h]
        _ = ((-1 : ℝ) ^ (d' + 1) * (-1 : ℝ) ^ (d' + 1)) * (α 0 * Δ_Blast) +
              α row1 * ((-1 : ℝ) ^ (d' + 1) * M_last.det) := by ring
        _ = α 0 * Δ_Blast + α row1 * Δ_target := by rw [hpm_d, one_mul, ← ht]
    change Δ_mid * Δ_target = orientationDet (prependZero (y ∘ fA)) * Δ_right + Δ_Blast * Δ_left
    rw [← hAdet_eq]
    have hα1' : α row1 * A.det = (-1 : ℝ) ^ idx.val * Δ_mid := hα1
    have h1_sub : α row1 * Δ_target = (-1 : ℝ) ^ idx.val * Δ_right - α 0 * Δ_Blast := by
      linarith [h1]
    calc Δ_mid * Δ_target
        = ((-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ idx.val) * (Δ_mid * Δ_target) := by
            rw [hpm_idx, one_mul]
      _ = (-1 : ℝ) ^ idx.val * (((-1 : ℝ) ^ idx.val * Δ_mid) * Δ_target) := by ring
      _ = (-1 : ℝ) ^ idx.val * ((α row1 * A.det) * Δ_target) := by rw [← hα1']
      _ = (-1 : ℝ) ^ idx.val * (A.det * ((-1 : ℝ) ^ idx.val * Δ_right - α 0 * Δ_Blast)) := by
            have hcomm : (α row1 * A.det) * Δ_target = A.det * (α row1 * Δ_target) := by ring
            rw [hcomm, h1_sub]
      _ = ((-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ idx.val) * (A.det * Δ_right) -
            (-1 : ℝ) ^ idx.val * ((α 0 * A.det) * Δ_Blast) := by ring
      _ = A.det * Δ_right - (-1 : ℝ) ^ idx.val * ((-((-1 : ℝ) ^ idx.val * Δ_left)) * Δ_Blast) := by
            rw [hpm_idx, one_mul, hα0']
      _ = A.det * Δ_right + ((-1 : ℝ) ^ idx.val * (-1 : ℝ) ^ idx.val) * (Δ_Blast * Δ_left) := by
            ring
      _ = A.det * Δ_right + Δ_Blast * Δ_left := by rw [hpm_idx, one_mul]
  have hmul_s : orientationDet (prependZero (y ∘ mid)) *
      (s * orientationDet (y ∘ (Fin.succAboveOrderEmb idx.castSucc.succ).trans c)) =
      orientationDet (prependZero (y ∘ fA)) *
        (s * orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c)) +
      orientationDet (prependZero (y ∘ fB_last)) *
        (s * orientationDet (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c)) := by
    linear_combination s * h3term
  have hrhs_pos : 0 < orientationDet (prependZero (y ∘ fA)) *
        (s * orientationDet (y ∘ (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c)) +
      orientationDet (prependZero (y ∘ fB_last)) *
        (s * orientationDet (y ∘ (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c)) :=
    add_pos (mul_pos hAdet_pos h_right) (mul_pos hBlast_pos h_left)
  rw [← hmul_s] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hmid_pos.le

private lemma span_induction_homogeneous {d' n₂ : ℕ}
    {y : Fin n₂ → EuclideanSpace ℝ (Fin (d' + 1))}
    (hpos0 : ∀ f : Fin (d' + 1) ↪o Fin n₂, 0 < orientationDet (prependZero (y ∘ f)))
    (s : ℝ)
    (hconsec : ∀ (a : ℕ) (ha : a + (d' + 1) < n₂),
      0 < s * orientationDet (fun r : Fin (d' + 2) ↦ y ⟨a + r.val, by omega⟩)) :
    ∀ f : Fin (d' + 2) ↪o Fin n₂, 0 < s * orientationDet (y ∘ f) := by
  suffices ∀ (span : ℕ) (f : Fin (d' + 2) ↪o Fin n₂),
      (f (Fin.last (d' + 1))).val - (f 0).val = span → 0 < s * orientationDet (y ∘ f) from
    fun f ↦ this _ f rfl
  intro span
  induction span using Nat.strong_induction_on with
  | ind span ih =>
    intro f hspan
    have hstep_le : ∀ r : Fin (d' + 2), (f 0).val + r.val ≤ (f r).val := by
      intro r
      induction r using Fin.induction with
      | zero => exact le_rfl
      | succ r' ihr =>
        have hlt : (f r'.castSucc).val < (f r'.succ).val :=
          f.strictMono (Fin.castSucc_lt_succ (i := r'))
        simp only [Fin.val_castSucc] at ihr
        simp only [Fin.val_succ]
        omega
    have hmin_span : d' + 1 ≤ span := by
      have hlast := hstep_le (Fin.last (d' + 1))
      simp only [Fin.val_last] at hlast
      omega
    rcases Nat.eq_or_lt_of_le hmin_span with heq_span | hgt_span
    · have h_eq_all : ∀ r : Fin (d' + 2), (f r).val = (f 0).val + r.val := by
        intro r
        have h1 := hstep_le r
        have h2 : (f r).val + ((d' + 1) - r.val) ≤ (f (Fin.last (d' + 1))).val := by
          suffices ∀ (t : ℕ) (ht : r.val + t ≤ d' + 1),
              (f r).val + t ≤ (f ⟨r.val + t, by omega⟩).val by
            have := this ((d' + 1) - r.val) (by omega)
            have hidx : (⟨r.val + (d' + 1 - r.val), by omega⟩ : Fin (d' + 2)) =
                Fin.last (d' + 1) := Fin.ext (by simp; omega)
            rwa [hidx] at this
          intro t
          induction t with
          | zero => intro _; simp
          | succ t iht =>
            intro ht
            have prev := iht (by omega)
            have hlt : (f ⟨r.val + t, by omega⟩).val < (f ⟨r.val + (t + 1), by omega⟩).val :=
              f.strictMono (by simp only [Fin.mk_lt_mk]; omega)
            omega
        omega
      have hf_consec : y ∘ f = fun r : Fin (d' + 2) ↦
          y ⟨(f 0).val + r.val, by have := (f (Fin.last (d' + 1))).isLt; omega⟩ := by
        funext r
        change y (f r) = y ⟨(f 0).val + r.val, _⟩
        congr 1
        exact Fin.ext (h_eq_all r)
      rw [hf_consec]
      exact hconsec (f 0).val (by have := (f (Fin.last (d' + 1))).isLt; omega)
    · classical
      let img : Finset (Fin n₂) := Finset.univ.map f.toEmbedding
      let box : Finset (Fin n₂) := Finset.Icc (f 0) (f (Fin.last (d' + 1)))
      have himg_sub : img ⊆ box := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨r, -, rfl⟩
        exact Finset.mem_Icc.mpr ⟨f.monotone (Fin.zero_le r), f.monotone (Fin.le_last r)⟩
      have hbox_card : box.card = span + 1 := by
        rw [Fin.card_Icc]
        have := f.monotone (Fin.zero_le (Fin.last (d' + 1)))
        rw [Fin.le_def] at this
        omega
      have himg_card : img.card = d' + 2 := by simp [img]
      have hsdiff_ne : (box \ img).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset himg_sub, hbox_card, himg_card]
        omega
      obtain ⟨m, hm_sdiff⟩ := hsdiff_ne
      obtain ⟨hm_box, hm_not_img⟩ := Finset.mem_sdiff.mp hm_sdiff
      have hm_ne_0 : m ≠ f 0 := fun h ↦
        hm_not_img (Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, h.symm⟩)
      have hm_ne_last : m ≠ f (Fin.last (d' + 1)) := fun h ↦
        hm_not_img (Finset.mem_map.mpr ⟨Fin.last (d' + 1), Finset.mem_univ _, h.symm⟩)
      have hf0_lt_m : f 0 < m := lt_of_le_of_ne (Finset.mem_Icc.mp hm_box).1 hm_ne_0.symm
      have hm_lt_flast : m < f (Fin.last (d' + 1)) :=
        lt_of_le_of_ne (Finset.mem_Icc.mp hm_box).2 hm_ne_last
      let L_set : Finset (Fin (d' + 2)) := Finset.univ.filter (fun r ↦ f r < m)
      have hL_ne : L_set.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hf0_lt_m⟩⟩
      let r_max : Fin (d' + 2) := L_set.max' hL_ne
      have hr_max_mem : r_max ∈ L_set := Finset.max'_mem L_set hL_ne
      have hfr_lt_m : f r_max < m := (Finset.mem_filter.mp hr_max_mem).2
      have hr_ne_last : r_max ≠ Fin.last (d' + 1) := fun h ↦
        not_lt_of_gt hm_lt_flast (h ▸ hfr_lt_m)
      let idx : Fin (d' + 1) := r_max.castPred hr_ne_last
      have hidx_cs : idx.castSucc = r_max := Fin.castSucc_castPred r_max hr_ne_last
      have hm_lt_fsucc : m < f idx.succ := by
        have hnot_mem : idx.succ ∉ L_set := fun hmem ↦ by
          have hle : idx.succ ≤ r_max := Finset.le_max' L_set idx.succ hmem
          rw [← hidx_cs] at hle
          exact not_lt_of_ge hle (Fin.castSucc_lt_succ (i := idx))
        have hge : m ≤ f idx.succ := not_lt.mp fun hlt ↦
          hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        exact lt_of_le_of_ne hge fun h ↦
          hm_not_img (Finset.mem_map.mpr ⟨idx.succ, Finset.mem_univ _, h.symm⟩)
      let pos_ins : Fin (d' + 3) := idx.castSucc.succ
      let c_fn : Fin (d' + 3) → Fin n₂ :=
        pos_ins.insertNth (α := fun _ ↦ Fin n₂) m f
      have hc_mono : StrictMono c_fn := by
        refine Fin.strictMono_iff_lt_succ.mpr fun t ↦ ?_
        by_cases ht1 : t.succ = pos_ins
        · have ht_cs : t.castSucc = pos_ins.succAbove idx.castSucc := by
            have hlt : idx.castSucc.castSucc < pos_ins := by
              simp only [pos_ins, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
            exact Fin.ext (by
              have := Fin.ext_iff.mp ht1
              simp only [pos_ins, Fin.val_succ, Fin.val_castSucc] at this ⊢
              omega)
          change c_fn t.castSucc < c_fn t.succ
          rw [ht1, ht_cs]
          simp only [c_fn, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rwa [hidx_cs]
        · by_cases ht0 : t.castSucc = pos_ins
          · have ht_s : t.succ = pos_ins.succAbove idx.succ := by
              have hle : pos_ins ≤ idx.succ.castSucc := by
                simp only [pos_ins, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hle]
              exact Fin.ext (by
                have := Fin.ext_iff.mp ht0
                simp only [pos_ins, Fin.val_succ, Fin.val_castSucc] at this ⊢
                omega)
            change c_fn t.castSucc < c_fn t.succ
            rw [ht0, ht_s]
            simp only [c_fn, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            exact hm_lt_fsucc
          · rcases lt_or_gt_of_ne ht0 with hlt | hgt
            · have hlt_val : t.val < idx.val + 1 := by
                have := Fin.lt_def.mp hlt
                simp only [pos_ins, Fin.val_succ, Fin.val_castSucc] at this
                exact this
              have hlt_s : t.succ < pos_ins :=
                lt_of_le_of_ne (Fin.le_def.mpr (by
                  simp only [pos_ins, Fin.val_succ, Fin.val_castSucc]; omega)) ht1
              let u0 : Fin (d' + 2) := ⟨t.val, by omega⟩
              let u1 : Fin (d' + 2) :=
                ⟨t.val + 1, by omega⟩
              have hu0 : pos_ins.succAbove u0 = t.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ hlt
              have hu1 : pos_ins.succAbove u1 = t.succ :=
                Fin.succAbove_of_castSucc_lt _ _ hlt_s
              change c_fn t.castSucc < c_fn t.succ
              rw [← hu0, ← hu1]
              simp only [c_fn, Fin.insertNth_apply_succAbove]
              exact f.strictMono (by simp only [Fin.mk_lt_mk, u0, u1]; omega)
            · have hgt_val : idx.val + 1 < t.val := by
                have := Fin.lt_def.mp hgt
                simp only [pos_ins, Fin.val_succ, Fin.val_castSucc] at this ⊢
                exact this
              let u0 : Fin (d' + 2) := ⟨t.val - 1, by omega⟩
              let u1 : Fin (d' + 2) := ⟨t.val, t.isLt⟩
              have hu0 : pos_ins.succAbove u0 = t.castSucc := by
                rw [Fin.succAbove_of_le_castSucc pos_ins u0 (Fin.le_def.mpr (by
                  change idx.val + 1 ≤ t.val - 1; omega))]
                exact Fin.ext (by change (t.val - 1) + 1 = t.val; omega)
              have hu1 : pos_ins.succAbove u1 = t.succ :=
                Fin.succAbove_of_le_castSucc pos_ins u1 (Fin.le_def.mpr (by
                  change idx.val + 1 ≤ t.val; omega))
              change c_fn t.castSucc < c_fn t.succ
              rw [← hu0, ← hu1]
              simp only [c_fn, Fin.insertNth_apply_succAbove]
              exact f.strictMono (by simp only [Fin.mk_lt_mk, u0, u1]; omega)
      let c : Fin (d' + 3) ↪o Fin n₂ := OrderEmbedding.ofStrictMono c_fn hc_mono
      have hc_mid : (Fin.succAboveOrderEmb pos_ins).trans c = f :=
        RelEmbedding.ext fun r ↦ by
          change c_fn (pos_ins.succAbove r) = f r
          simp [c_fn]
      have hc0 : c 0 = f 0 := by
        change c_fn 0 = f 0
        have hs0 : pos_ins.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt pos_ins 0 (Fin.succ_pos _)
        rw [← hs0]; simp [c_fn]
      have hclast : c (Fin.last (d' + 2)) = f (Fin.last (d' + 1)) := by
        change c_fn (Fin.last (d' + 2)) = f (Fin.last (d' + 1))
        have hsl : pos_ins.succAbove (Fin.last (d' + 1)) = Fin.last (d' + 2) := by
          rw [Fin.succAbove_of_le_castSucc]
          · rfl
          · simp only [Fin.le_def, pos_ins, Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega
        rw [← hsl]; simp [c_fn]
      let f_left : Fin (d' + 2) ↪o Fin n₂ := (Fin.succAboveOrderEmb (Fin.last (d' + 2))).trans c
      let f_right : Fin (d' + 2) ↪o Fin n₂ := (Fin.succAboveOrderEmb (0 : Fin (d' + 3))).trans c
      have hspan_left : (f_left (Fin.last (d' + 1))).val - (f_left 0).val < span := by
        have hfl0 : f_left 0 = c 0 := by
          change c ((Fin.last (d' + 2)).succAbove 0) = c 0
          rw [congr_fun Fin.succAbove_last 0, Fin.castSucc_zero]
        have hfll : f_left (Fin.last (d' + 1)) < c (Fin.last (d' + 2)) := by
          change c ((Fin.last (d' + 2)).succAbove (Fin.last (d' + 1))) < c (Fin.last (d' + 2))
          rw [congr_fun Fin.succAbove_last (Fin.last (d' + 1))]
          exact c.strictMono (Fin.castSucc_lt_last _)
        rw [hfl0, hc0]
        rw [hclast, Fin.lt_def] at hfll
        have hle0 : (f 0).val ≤ (f_left (Fin.last (d' + 1))).val := by
          have := f_left.monotone (Fin.zero_le (Fin.last (d' + 1)))
          rwa [hfl0, hc0, Fin.le_def] at this
        omega
      have hspan_right : (f_right (Fin.last (d' + 1))).val - (f_right 0).val < span := by
        have hfrl : f_right (Fin.last (d' + 1)) = c (Fin.last (d' + 2)) := rfl
        have hfr0 : c 0 < f_right 0 := c.strictMono (Fin.succ_pos 0)
        rw [hfrl, hclast]
        rw [hc0, Fin.lt_def] at hfr0
        omega
      have h_left := ih _ hspan_left f_left rfl
      have h_right := ih _ hspan_right f_right rfl
      have hexch := plucker_exchange_step hpos0 c idx s h_left h_right
      rwa [hc_mid] at hexch

private lemma reflectCoordZero_linearEquiv (k : ℕ) :
    ∃ L : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ x : EuclideanSpace ℝ (Fin k), L x = reflectCoordZero x := by
  refine ⟨{
    toFun := reflectCoordZero
    map_add' := fun x y ↦ by
      ext j; simp only [reflectCoordZero_apply, WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> ring
    map_smul' := fun r x ↦ by
      ext j; simp only [reflectCoordZero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      split_ifs <;> ring
    invFun := reflectCoordZero
    left_inv := fun x ↦ by
      ext j; simp only [reflectCoordZero_apply]; split_ifs <;> ring
    right_inv := fun x ↦ by
      ext j; simp only [reflectCoordZero_apply]; split_ifs <;> ring
  }, fun _ ↦ rfl⟩

/-- **Discrete Bárány–Matoušek–Pór Subdivision / Extraction Theorem**: for every dimension `k ≥ 1`
and length `n ≥ 1`, any general-position sequence `q : Fin n → EuclideanSpace ℝ (Fin k)` satisfying
`HasBoundedHyperplaneCrossings (k + 1) q` (`(≤ k + 1)`-crossing) contains an order-type homogeneous
subsequence of length `m ≥ 1` with `n ≤ crossingSubdivisionBound k * m`. -/
theorem exists_orderTypeHomogeneous_of_hasBoundedHyperplaneCrossings {k : ℕ} (hk : 1 ≤ k) :
    ∀ {n : ℕ} (_ : 1 ≤ n) {q : Fin n → EuclideanSpace ℝ (Fin k)},
      EuclideanSpace.InGeneralPosition q → HasBoundedHyperplaneCrossings (k + 1) q →
      ∃ (m : ℕ) (g : Fin m ↪o Fin n),
        1 ≤ m ∧ n ≤ crossingSubdivisionBound k * m ∧ IsOrderTypeHomogeneous (q ∘ g) := by
  rcases k with _ | d
  · omega
  clear hk
  induction d with
  | zero =>
    intro n hn q hq_gp hq_cross
    simpa [crossingSubdivisionBound] using exists_orderTypeHomogeneous_fin_one hn hq_gp hq_cross
  | succ d ih =>
    let d' : ℕ := d + 1
    change ∀ {n : ℕ}, 1 ≤ n → ∀ {q : Fin n → EuclideanSpace ℝ (Fin (d' + 1))},
      EuclideanSpace.InGeneralPosition q → HasBoundedHyperplaneCrossings (d' + 2) q →
      ∃ (m : ℕ) (g : Fin m ↪o Fin n),
        1 ≤ m ∧ n ≤ (4 * crossingSubdivisionBound d') * m ∧ IsOrderTypeHomogeneous (q ∘ g)
    intro n hn q hq_gp hq_cross
    by_cases hn_small : n ≤ 4 * crossingSubdivisionBound d'
    · let g : Fin 1 ↪o Fin n :=
        OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, by omega⟩) (fun a b h ↦ absurd h (by omega))
      exact ⟨1, g, le_rfl, by omega, isOrderTypeHomogeneous_of_le (by omega) _⟩
    · push Not at hn_small
      obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, by omega⟩
      have hw_ne : ∀ i : Fin n', q i.succ - q 0 ≠ 0 := fun i h0 ↦
        Fin.succ_ne_zero i ((hq_gp.injective (by omega)) (sub_eq_zero.mp h0))
      obtain ⟨t, ht⟩ := exists_shear_coord_zero_ne_zero (fun i : Fin n' ↦ q i.succ - q 0) hw_ne
      let S_equiv : EuclideanSpace ℝ (Fin (d' + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d' + 1)) :=
        (AffineEquiv.vaddConst ℝ (-q 0)).trans (shearLinearEquiv d' t).toAffineEquiv
      let q₁ : Fin (n' + 1) → EuclideanSpace ℝ (Fin (d' + 1)) := S_equiv ∘ q
      have hq₁_eq : ∀ i, q₁ i = shearLinearEquiv d' t (q i - q 0) := fun i ↦ by
        simp [q₁, S_equiv, sub_eq_add_neg]
      have hq₁_0 : q₁ 0 = 0 := by simp [hq₁_eq]
      have hq₁_nz : ∀ i : Fin n', q₁ i.succ 0 ≠ 0 := fun i ↦ by rw [hq₁_eq]; exact ht i
      have hq₁_gp : EuclideanSpace.InGeneralPosition q₁ := by
        intro s hs
        exact S_equiv.affineIndependent_iff.mpr (hq_gp s hs)
      have hq₁_cross : HasBoundedHyperplaneCrossings (d' + 2) q₁ := by
        have hlin : q₁ = fun i ↦ -(shearLinearEquiv d' t (q 0)) +
            (shearLinearEquiv d' t).toLinearMap (q i) := by
          funext i
          rw [hq₁_eq, map_sub, sub_eq_add_neg]
          exact add_comm _ _
        rw [hlin]
        exact hasBoundedHyperplaneCrossings_comp_affineMap hq_cross _ _
      classical
      let S_pos : Finset (Fin n') := Finset.univ.filter (fun i ↦ 0 < q₁ i.succ 0)
      let S_neg : Finset (Fin n') := Finset.univ.filter (fun i ↦ q₁ i.succ 0 < 0)
      have hunion : S_pos ∪ S_neg = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          S_pos, S_neg]
        exact lt_or_gt_of_ne (hq₁_nz i).symm
      have hcard_sum : n' ≤ S_pos.card + S_neg.card := by
        have := Finset.card_union_le S_pos S_neg
        rw [hunion, Finset.card_fin] at this
        exact this
      obtain ⟨reflL, hreflL⟩ := reflectCoordZero_linearEquiv (d' + 1)
      have hhalf : ∃ (n₁ : ℕ) (emb₁ : Fin n₁ ↪o Fin n')
          (T_equiv : EuclideanSpace ℝ (Fin (d' + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d' + 1))),
          n' ≤ 2 * n₁ ∧ (T_equiv ∘ q) 0 = 0 ∧
          (∀ j : Fin n₁, 0 < (T_equiv ∘ q) (emb₁ j).succ 0) ∧
          EuclideanSpace.InGeneralPosition (T_equiv ∘ q) ∧
          HasBoundedHyperplaneCrossings (d' + 2) (T_equiv ∘ q) := by
        by_cases hcmp : S_neg.card ≤ S_pos.card
        · refine ⟨S_pos.card, S_pos.orderEmbOfFin rfl, S_equiv, by omega, hq₁_0, fun j ↦ ?_,
            hq₁_gp, hq₁_cross⟩
          exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_pos rfl j)).2
        · let T_eq := S_equiv.trans reflL.toAffineEquiv
          have hT_apply : ∀ x, T_eq x = reflectCoordZero (S_equiv x) := fun x ↦ hreflL (S_equiv x)
          refine ⟨S_neg.card, S_neg.orderEmbOfFin rfl, T_eq, by omega, ?_, fun j ↦ ?_, ?_, ?_⟩
          · change T_eq (q 0) = 0
            rw [hT_apply, show S_equiv (q 0) = q₁ 0 from rfl, hq₁_0]
            ext c; simp
          · have hj := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_neg rfl j)).2
            change 0 < T_eq (q (S_neg.orderEmbOfFin rfl j).succ) 0
            rw [hT_apply]
            simp only [reflectCoordZero_apply, Fin.val_zero, ↓reduceIte]
            exact neg_pos.mpr hj
          · intro s hs
            exact T_eq.affineIndependent_iff.mpr (hq_gp s hs)
          · have hcomp_T : T_eq ∘ q = fun i ↦ (0 : EuclideanSpace ℝ (Fin (d' + 1))) +
                reflL.toLinearMap (q₁ i) := by
              funext i; rw [Function.comp_apply, hT_apply, zero_add, ← hreflL]; rfl
            rw [hcomp_T]
            exact hasBoundedHyperplaneCrossings_comp_affineMap hq₁_cross _ _
      obtain ⟨n₁, emb₁, T_equiv, hn₁_ge, hTq0, hTq_pos, hTq_gp, hTq_cross⟩ := hhalf
      have hn₁_gt_d : d' + 1 ≤ n₁ := by
        have hle_d := le_crossingSubdivisionBound d'
        have hpos_d := crossingSubdivisionBound_pos d'
        omega
      let emb₁_lift : Fin (n₁ + 1) ↪o Fin (n' + 1) :=
        OrderEmbedding.ofStrictMono (Fin.cases 0 (fun j ↦ (emb₁ j).succ)) (fun a b h ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact absurd h (lt_irrefl _)
          · exact Fin.succ_pos _
          · exact absurd h (not_lt_of_gt (Fin.succ_pos _))
          · exact Fin.succ_lt_succ_iff.mpr (emb₁.strictMono (Fin.succ_lt_succ_iff.mp h)))
      let p : Fin (n₁ + 1) → EuclideanSpace ℝ (Fin (d' + 1)) := (T_equiv ∘ q) ∘ emb₁_lift
      have hp0 : p 0 = 0 := hTq0
      have hp_pos : ∀ i : Fin n₁, 0 < p i.succ 0 := hTq_pos
      have hp_gp : EuclideanSpace.InGeneralPosition p := hTq_gp.comp_injective emb₁_lift.injective
      have hp_cross : HasBoundedHyperplaneCrossings (d' + 2) p :=
        hTq_cross.comp_orderEmb emb₁_lift
      let ψ : Fin n₁ → EuclideanSpace ℝ (Fin d') :=
        fun i ↦ WithLp.toLp 2 fun j : Fin d' ↦ p i.succ j.succ / p i.succ 0
      have hψ_gp : EuclideanSpace.InGeneralPosition ψ := by
        rw [inGeneralPosition_iff_orientationDet_ne_zero hn₁_gt_d]
        intro f h0
        have hdet := centralProj_orientationDet hp_pos f
        dsimp only at hdet
        rw [h0, mul_zero] at hdet
        let f_lift : Fin (d' + 2) ↪o Fin (n₁ + 1) :=
          OrderEmbedding.ofStrictMono (Fin.cases 0 (fun r ↦ (f r).succ)) (fun a b h ↦ by
            rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
              rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
            · exact absurd h (lt_irrefl _)
            · exact Fin.succ_pos _
            · exact absurd h (not_lt_of_gt (Fin.succ_pos _))
            · exact Fin.succ_lt_succ_iff.mpr (f.strictMono (Fin.succ_lt_succ_iff.mp h)))
        have hcomp_p : p ∘ f_lift = Fin.cases 0 (fun r ↦ p (f r).succ) := by
          funext r
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
          · exact hp0
          · rfl
        rw [← hcomp_p] at hdet
        exact InGeneralPosition.orientationDet_ne_zero hp_gp f_lift hdet
      have hψ_cross : HasBoundedHyperplaneCrossings (d' + 1) ψ :=
        centralProj_hasBoundedHyperplaneCrossings hp0 hp_pos hp_cross
      obtain ⟨n₂, emb₂, hn₂_pos, hn₂_ge, hψ_oth⟩ := ih (by omega : 1 ≤ n₁) hψ_gp hψ_cross
      change n₁ ≤ crossingSubdivisionBound d' * n₂ at hn₂_ge
      have hMd_pos : 1 ≤ crossingSubdivisionBound d' := crossingSubdivisionBound_pos d'
      let y₀ : Fin n₂ → EuclideanSpace ℝ (Fin (d' + 1)) := fun i ↦ p (emb₂ i).succ
      let emb₂_lift : Fin (n₂ + 1) ↪o Fin (n₁ + 1) :=
        OrderEmbedding.ofStrictMono (Fin.cases 0 (fun i ↦ (emb₂ i).succ)) (fun a b h ↦ by
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact absurd h (lt_irrefl _)
          · exact Fin.succ_pos _
          · exact absurd h (not_lt_of_gt (Fin.succ_pos _))
          · exact Fin.succ_lt_succ_iff.mpr (emb₂.strictMono (Fin.succ_lt_succ_iff.mp h)))
      have hy₀_eq : prependZero y₀ = p ∘ emb₂_lift := by
        funext r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · exact hp0.symm
        · rfl
      have hy₀_gp : EuclideanSpace.InGeneralPosition (prependZero y₀) := by
        rw [hy₀_eq]; exact hp_gp.comp_injective emb₂_lift.injective
      have hy₀_cross : HasBoundedHyperplaneCrossings (d' + 2) (prependZero y₀) := by
        rw [hy₀_eq]; exact hp_cross.comp_orderEmb emb₂_lift
      have hy₀_norm : ∃ (U_equiv : EuclideanSpace ℝ (Fin (d' + 1)) ≃ᵃ[ℝ]
            EuclideanSpace ℝ (Fin (d' + 1))),
          U_equiv 0 = 0 ∧
          ∀ f : Fin (d' + 1) ↪o Fin n₂,
            0 < orientationDet (prependZero ((U_equiv ∘ y₀) ∘ f)) := by
        rcases hψ_oth with hψ_pos | hψ_neg
        · refine ⟨AffineEquiv.refl ℝ _, rfl, fun f ↦ ?_⟩
          have hdet := centralProj_orientationDet hp_pos (fun r ↦ emb₂ (f r))
          dsimp only at hdet
          have hprod : 0 < ∏ r : Fin (d' + 1), p (emb₂ (f r)).succ 0 :=
            Finset.prod_pos fun r _ ↦ hp_pos (emb₂ (f r))
          have hpos_ψ : 0 < orientationDet ((ψ ∘ emb₂) ∘ f) := hψ_pos f
          change 0 < orientationDet (Fin.cases 0 (fun r ↦ p (emb₂ (f r)).succ))
          rw [hdet]
          exact mul_pos hprod hpos_ψ
        · refine ⟨reflL.toAffineEquiv, map_zero reflL, fun f ↦ ?_⟩
          have hdet := centralProj_orientationDet hp_pos (fun r ↦ emb₂ (f r))
          dsimp only at hdet
          have hprod : 0 < ∏ r : Fin (d' + 1), p (emb₂ (f r)).succ 0 :=
            Finset.prod_pos fun r _ ↦ hp_pos (emb₂ (f r))
          have hneg_ψ : orientationDet ((ψ ∘ emb₂) ∘ f) < 0 := hψ_neg f
          have hrefl_comp : prependZero ((reflL.toAffineEquiv ∘ y₀) ∘ f) =
              reflectCoordZero ∘ Fin.cases 0 (fun r ↦ p (emb₂ (f r)).succ) := by
            funext r
            rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
            · ext c; simp
            · exact hreflL _
          rw [hrefl_comp, orientationDet_reflectCoordZero (by omega), hdet]
          exact neg_pos.mpr (mul_neg_of_pos_of_neg hprod hneg_ψ)
      obtain ⟨U_equiv, hU0, hy_pos0⟩ := hy₀_norm
      let y : Fin n₂ → EuclideanSpace ℝ (Fin (d' + 1)) := U_equiv ∘ y₀
      have hUy_eq : prependZero y = U_equiv ∘ prependZero y₀ := by
        funext r
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
        · exact hU0.symm
        · rfl
      have hy_gp : EuclideanSpace.InGeneralPosition (prependZero y) := by
        rw [hUy_eq]; intro s hs; exact U_equiv.affineIndependent_iff.mpr (hy₀_gp s hs)
      have hy_cross : HasBoundedHyperplaneCrossings (d' + 2) (prependZero y) := by
        have hlin : prependZero y = fun r ↦ U_equiv 0 +
            U_equiv.linear.toLinearMap (prependZero y₀ r) := by
          funext r
          rw [hUy_eq, Function.comp_apply]
          have hmap : U_equiv (prependZero y₀ r) =
              U_equiv.linear (prependZero y₀ r -ᵥ 0) +ᵥ U_equiv 0 := by
            simpa using U_equiv.toAffineMap.map_vadd 0 (prependZero y₀ r -ᵥ 0)
          rw [hmap]; simp [add_comm]
        rw [hlin]
        exact hasBoundedHyperplaneCrossings_comp_affineMap hy₀_cross _ _
      let full_emb : Fin n₂ ↪o Fin (n' + 1) :=
        (OrderEmbedding.ofStrictMono (fun i : Fin n₂ ↦ (emb₂ i).succ)
          (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr (emb₂.strictMono h))).trans emb₁_lift
      let Full_equiv := T_equiv.trans U_equiv
      have hy_pull : y = Full_equiv ∘ (q ∘ full_emb) := rfl
      have hn₂_bound : n' + 1 ≤ (4 * crossingSubdivisionBound d') * n₂ := by
        have hmul4 : (4 * crossingSubdivisionBound d') * n₂ =
            4 * (crossingSubdivisionBound d' * n₂) := Nat.mul_assoc 4 _ _
        omega
      by_cases hn₂_small : n₂ ≤ d' + 1
      · have hy_oth : IsOrderTypeHomogeneous y := isOrderTypeHomogeneous_of_le hn₂_small y
        rw [hy_pull, isOrderTypeHomogeneous_comp_affineEquiv_iff Full_equiv (q ∘ full_emb)]
          at hy_oth
        exact ⟨n₂, full_emb, hn₂_pos, hn₂_bound, hy_oth⟩
      · push Not at hn₂_small
        let D_consec (a : ℕ) (ha : a + (d' + 1) < n₂) : ℝ :=
          orientationDet (fun r : Fin (d' + 2) ↦ y ⟨a + r.val, by omega⟩)
        have hD_ne : ∀ (a : ℕ) (ha : a + (d' + 1) < n₂), D_consec a ha ≠ 0 := by
          intro a ha
          let g_a : Fin (d' + 2) ↪o Fin (n₂ + 1) :=
            OrderEmbedding.ofStrictMono (fun r ↦ Fin.succ ⟨a + r.val, by omega⟩)
              (fun x z h ↦ Fin.succ_lt_succ_iff.mpr (by simp only [Fin.mk_lt_mk]; omega))
          have hc : prependZero y ∘ g_a = fun r : Fin (d' + 2) ↦ y ⟨a + r.val, by omega⟩ := rfl
          dsimp [D_consec]
          rw [← hc]
          exact InGeneralPosition.orientationDet_ne_zero hy_gp g_a
        have hD_mono : ∀ (a b : ℕ) (ha : a + (d' + 1) < n₂) (hb : b + (d' + 1) < n₂),
            a ≤ b → D_consec a ha < 0 → D_consec b hb < 0 := by
          intro a b ha hb hab
          revert hb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab
          induction t with
          | zero => intro _hb h; exact h
          | succ t iht =>
            intro hb hneg_a
            have ht_lt : (a + t) + (d' + 1) < n₂ := by omega
            have hneg_t := iht ht_lt hneg_a
            exact inflection_no_neg_to_pos hy_gp hy_cross hy_pos0 (s := a + t) (by omega) hneg_t
        let NegSet : Finset ℕ := (Finset.range (n₂ - (d' + 1))).filter (fun a ↦
          if ha : a + (d' + 1) < n₂ then D_consec a ha < 0 else False)
        by_cases hNeg_emp : NegSet = ∅
        · have hall_pos : ∀ (a : ℕ) (ha : a + (d' + 1) < n₂),
              0 < 1 * D_consec a ha := by
            intro a ha
            rw [one_mul]
            have hnot_neg : ¬ D_consec a ha < 0 := by
              intro hneg
              have hmem : a ∈ NegSet := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_range.mpr (by omega), by simp [ha, hneg]⟩
              rw [hNeg_emp] at hmem
              exact Finset.notMem_empty a hmem
            exact lt_of_le_of_ne (not_lt.mp hnot_neg) (hD_ne a ha).symm
          have hy_pos : IsPositivelyOriented y := fun f ↦ by
            simpa using span_induction_homogeneous hy_pos0 1 hall_pos f
          have hy_oth : IsOrderTypeHomogeneous y := hy_pos.isOrderTypeHomogeneous
          rw [hy_pull, isOrderTypeHomogeneous_comp_affineEquiv_iff Full_equiv (q ∘ full_emb)]
            at hy_oth
          exact ⟨n₂, full_emb, hn₂_pos, hn₂_bound, hy_oth⟩
        · have hNeg_ne : NegSet.Nonempty := Finset.nonempty_iff_ne_empty.mpr hNeg_emp
          set a₀ : ℕ := NegSet.min' hNeg_ne
          have ha₀_mem : a₀ ∈ NegSet := Finset.min'_mem NegSet hNeg_ne
          have ha₀_lt : a₀ + (d' + 1) < n₂ := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp ha₀_mem).1; omega
          have ha₀_neg : D_consec a₀ ha₀_lt < 0 := by
            have h2 := (Finset.mem_filter.mp ha₀_mem).2
            simpa [ha₀_lt] using h2
          by_cases hpiece : n₂ - a₀ ≤ a₀ + (d' + 1)
          · set m₁ : ℕ := a₀ + (d' + 1)
            let sub₁ : Fin m₁ ↪o Fin n₂ :=
              OrderEmbedding.ofStrictMono (fun r ↦ ⟨r.val, by omega⟩)
                (fun _ _ h ↦ by simp only [Fin.mk_lt_mk]; exact h)
            have hpos0_sub₁ : ∀ f : Fin (d' + 1) ↪o Fin m₁,
                0 < orientationDet (prependZero ((y ∘ sub₁) ∘ f)) :=
              fun f ↦ hy_pos0 (f.trans sub₁)
            have hconsec_sub₁ : ∀ (a : ℕ) (ha : a + (d' + 1) < m₁),
                0 < 1 *
                  orientationDet (fun r : Fin (d' + 2) ↦ (y ∘ sub₁) ⟨a + r.val, by omega⟩) := by
              intro a ha
              rw [one_mul]
              have ha_lt_a₀ : a < a₀ := by omega
              have ha_lt_n₂ : a + (d' + 1) < n₂ := by omega
              have hnot_neg : ¬ D_consec a ha_lt_n₂ < 0 := by
                intro hneg
                have hmem : a ∈ NegSet := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), by simp [ha_lt_n₂, hneg]⟩
                exact not_le_of_gt ha_lt_a₀ (Finset.min'_le NegSet a hmem)
              exact lt_of_le_of_ne (not_lt.mp hnot_neg) (hD_ne a ha_lt_n₂).symm
            have hsub₁_pos : IsPositivelyOriented (y ∘ sub₁) := fun f ↦ by
              simpa using span_induction_homogeneous hpos0_sub₁ 1 hconsec_sub₁ f
            have hsub₁_oth : IsOrderTypeHomogeneous (y ∘ sub₁) := hsub₁_pos.isOrderTypeHomogeneous
            have hpull1 : y ∘ sub₁ = Full_equiv ∘ (q ∘ (sub₁.trans full_emb)) := rfl
            rw [hpull1, isOrderTypeHomogeneous_comp_affineEquiv_iff Full_equiv _] at hsub₁_oth
            have hm₁_bound : n' + 1 ≤ (4 * crossingSubdivisionBound d') * m₁ := by
              have h2m : n₂ + 1 ≤ 2 * m₁ := by omega
              have hmul := Nat.mul_le_mul_left (2 * crossingSubdivisionBound d') h2m
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hmul
              have hrew1 : 2 * crossingSubdivisionBound d' * n₂ =
                  2 * (crossingSubdivisionBound d' * n₂) := Nat.mul_assoc 2 _ _
              have hrew2 : 2 * crossingSubdivisionBound d' * 2 * m₁ =
                  (4 * crossingSubdivisionBound d') * m₁ := by ring
              rw [hrew1, hrew2] at hmul
              omega
            exact ⟨m₁, sub₁.trans full_emb, by omega, hm₁_bound, hsub₁_oth⟩
          · set m₂ : ℕ := n₂ - a₀
            let sub₂ : Fin m₂ ↪o Fin n₂ :=
              OrderEmbedding.ofStrictMono (fun r ↦ ⟨a₀ + r.val, by omega⟩)
                (fun _ _ h ↦ by simp only [Fin.mk_lt_mk]; omega)
            have hpos0_sub₂ : ∀ f : Fin (d' + 1) ↪o Fin m₂,
                0 < orientationDet (prependZero ((y ∘ sub₂) ∘ f)) :=
              fun f ↦ hy_pos0 (f.trans sub₂)
            have hconsec_sub₂ : ∀ (a : ℕ) (ha : a + (d' + 1) < m₂),
                0 < (-1 : ℝ) *
                  orientationDet (fun r : Fin (d' + 2) ↦ (y ∘ sub₂) ⟨a + r.val, by omega⟩) := by
              intro a ha
              have ha_lt_n₂ : (a₀ + a) + (d' + 1) < n₂ := by omega
              have hneg := hD_mono a₀ (a₀ + a) ha₀_lt ha_lt_n₂ (by omega) ha₀_neg
              have heq_tup : (fun r : Fin (d' + 2) ↦ (y ∘ sub₂) ⟨a + r.val, by omega⟩) =
                  fun r : Fin (d' + 2) ↦ y ⟨(a₀ + a) + r.val, by omega⟩ := by
                funext r
                change y (sub₂ ⟨a + r.val, _⟩) = y ⟨(a₀ + a) + r.val, _⟩
                congr 1
                exact Fin.ext (by change a₀ + (a + r.val) = (a₀ + a) + r.val; omega)
              rw [heq_tup]
              dsimp [D_consec] at hneg
              linarith
            have hsub₂_neg : IsNegativelyOriented (y ∘ sub₂) := fun f ↦ by
              have h := span_induction_homogeneous hpos0_sub₂ (-1) hconsec_sub₂ f
              linarith
            have hsub₂_oth : IsOrderTypeHomogeneous (y ∘ sub₂) := hsub₂_neg.isOrderTypeHomogeneous
            have hpull2 : y ∘ sub₂ = Full_equiv ∘ (q ∘ (sub₂.trans full_emb)) := rfl
            rw [hpull2, isOrderTypeHomogeneous_comp_affineEquiv_iff Full_equiv _] at hsub₂_oth
            have hm₂_bound : n' + 1 ≤ (4 * crossingSubdivisionBound d') * m₂ := by
              have h2m : n₂ + 1 ≤ 2 * m₂ := by omega
              have hmul := Nat.mul_le_mul_left (2 * crossingSubdivisionBound d') h2m
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hmul
              have hrew1 : 2 * crossingSubdivisionBound d' * n₂ =
                  2 * (crossingSubdivisionBound d' * n₂) := Nat.mul_assoc 2 _ _
              have hrew2 : 2 * crossingSubdivisionBound d' * 2 * m₂ =
                  (4 * crossingSubdivisionBound d') * m₂ := by ring
              rw [hrew1, hrew2] at hmul
              omega
            exact ⟨m₂, sub₂.trans full_emb, by omega, hm₂_bound, hsub₂_oth⟩

end PaperLib.EuclideanSpace
