/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Bialgebra
public import PaperLib.Algebra.QuantumGroup.Yangian.Laurent
public import PaperLib.Algebra.QuantumGroup.Yangian.RootSystem

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Positive-Weight Raising Filtration, All-Mode Coproduct Induction, and Tensor Primitivity

This file builds the standard Lean axioms positive-weight filtration and coproduct induction engine
for
`Yangian A d`:
* raising words `Yangian.posWord` and positive-weight `ℂ`-subspaces `Yangian.posWeightSpan`, closed
  under multiplication (`Yangian.mul_mem_posWeightSpan`),
* the right non-simple raising tensor subspace `Yangian.nonSimpleRightPosSpan`,
* the induction `Yangian.comul_xPos_sub_mem_nonSimpleRightPosSpan` deducing the coproduct formula
  for `xPos A d i r` in **all** modes `r : ℕ` modulo `nonSimpleRightPosSpan A d i` solely from the
  degree-`(0, 1)` formulas on `xPos A d i 0`, `hGen A d i 0`, and `hGen A d i 1`,
* standard Lean axioms tensor-product primitivity `Yangian.isPrimitiveVector_tmul_of_bialgebra`
  (yielding
  `weightMul` weights and hence Drinfeld-polynomial multiplicativity),
* the sharpness counterexample (under standard Lean axioms)
  `Yangian.not_exists_drinfeld_comul_zero_cartan` refuting
  the existence of Drinfeld's coproduct when `A.IsFiniteCartan` (`A i i = 2`) is omitted, even when
  `∀ i, d i ≠ 0` and `∀ i j, d i * A i j = d j * A j i` hold.

## Main declarations

* `Yangian.posWord`, `Yangian.posWeightSpan`, `Yangian.mul_mem_posWeightSpan`: raising generator
  words and multiplicative `ℕ`-root-cone grading on `subZero A d * Y^+`.
* `Yangian.nonSimpleRightPosSpan`, `Yangian.comul_xPos_sub_mem_nonSimpleRightPosSpan`: right
  non-simple raising tensor remainder subspace and all-mode raising coproduct formula.
* `Yangian.tensorPairAction_xPos_eq_zero_of_comul`,
  `Yangian.tensorPairAction_hGen_eq_weightMul_of_comul`,
  `Yangian.isPrimitiveVector_tmul_of_bialgebra`: standard Lean axioms tensor-product primitivity of
  pure
  tensors `v ⊗ w`.
* `Yangian.not_exists_drinfeld_comul_zero_cartan`: sharpness counterexample (under standard Lean
  axioms) on `A = 0`,
  `d = 1` via the Weyl-algebra representation on `Polynomial ℂ`.
-/

public section

namespace Yangian

open Matrix
open scoped TensorProduct

/-! ### Raising Words and Positive-Weight Subspaces -/

section PosWeightSpan

/-- Product `X⁺_{i₁, r₁} ⋯ X⁺_{i_m, r_m}` of raising generators indexed by `w : List (ι × ℕ)`. -/
def posWord {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) : List (ι × ℕ) → Yangian A d
  | [] => 1
  | (i, r) :: rest => xPos A d i r * posWord A d rest

theorem posWord_def {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (w : List (ι × ℕ)) :
    posWord A d w = w.foldr (fun p acc ↦ xPos A d p.1 p.2 * acc) 1 := by
  induction w with
  | nil => rfl
  | cons p rest ih => simp [posWord, ih]

@[simp] theorem posWord_nil {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    posWord A d [] = 1 := by rfl

@[simp] theorem posWord_cons {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (i : ι) (r : ℕ) (rest : List (ι × ℕ)) :
    posWord A d ((i, r) :: rest) = xPos A d i r * posWord A d rest := by rfl

theorem posWord_singleton {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (r : ℕ) :
    posWord A d [(i, r)] = xPos A d i r := by simp

theorem posWord_append {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (w₁ w₂ : List (ι × ℕ)) :
    posWord A d (w₁ ++ w₂) = posWord A d w₁ * posWord A d w₂ := by
  induction w₁ with
  | nil => simp
  | cons p rest ih => rw [List.cons_append, posWord_cons, posWord_cons, ih, mul_assoc]

private theorem vermaPosLeftIdeal_smul_eq_zero {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ}
    {W : Type*} [AddCommGroup W] [Module (Yangian A d) W]
    {u : Yangian A d} (hu : u ∈ vermaPosLeftIdeal A d)
    {w : W} (hw : ∀ j s, xPos A d j s • w = 0) : u • w = 0 := by
  rw [vermaPosLeftIdeal_def] at hu
  refine Submodule.span_induction (p := fun y _ ↦ y • w = 0)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_smul, hx, hy, add_zero])
    (fun z y _ hy ↦ by change (z * y) • w = 0; rw [mul_smul, hy, smul_zero]) hu
  rintro _ ⟨j, s, rfl⟩
  exact hw j s

private theorem posWord_mem_vermaPosLeftIdeal_of_ne_nil {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) :
    ∀ {w : List (ι × ℕ)}, w ≠ [] → posWord A d w ∈ vermaPosLeftIdeal A d
  | [], h => (h rfl).elim
  | [(j, s)], _ => by simpa using xPos_mem_vermaPosLeftIdeal A d j s
  | (j, s) :: p :: rest, _ => by
    rw [posWord_cons]
    exact (vermaPosLeftIdeal A d).smul_mem (xPos A d j s)
      (posWord_mem_vermaPosLeftIdeal_of_ne_nil A d (List.cons_ne_nil p rest))

private theorem posWord_cons_cons_mul_xNeg_mem_vermaPosLeftIdeal {ι : Type*}
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    ∀ (k : ι) (r : ℕ) {rest : List (ι × ℕ)}, rest ≠ [] →
      posWord A d ((k, r) :: rest) * xNeg A d i 0 ∈ vermaPosLeftIdeal A d
  | _, _, [], h => (h rfl).elim
  | k, r, [(m, s)], _ => by
    classical
    rw [posWord_cons, posWord_singleton, mul_assoc]
    by_cases hmi : m = i
    · subst hmi
      have hef : xPos A d m s * xNeg A d m 0 = xNeg A d m 0 * xPos A d m s + hGen A d m s :=
        eq_add_of_sub_eq' (by simpa using xPos_comm_xNeg_same (A := A) (d := d) m s 0)
      rw [hef, mul_add, ← mul_assoc]
      exact (vermaPosLeftIdeal A d).add_mem
        ((vermaPosLeftIdeal A d).smul_mem (xPos A d k r * xNeg A d m 0)
          (xPos_mem_vermaPosLeftIdeal A d m s))
        (xPos_mul_hGen_mem_vermaPosLeftIdeal A d k m s r)
    · have hef : xPos A d m s * xNeg A d i 0 = xNeg A d i 0 * xPos A d m s :=
        sub_eq_zero.mp (xPos_comm_xNeg_ne (A := A) (d := d) hmi s 0)
      rw [hef, ← mul_assoc]
      exact (vermaPosLeftIdeal A d).smul_mem (xPos A d k r * xNeg A d i 0)
        (xPos_mem_vermaPosLeftIdeal A d m s)
  | k, r, (m, s) :: p :: rest, _ => by
    rw [posWord_cons, mul_assoc]
    exact (vermaPosLeftIdeal A d).smul_mem (xPos A d k r)
      (posWord_cons_cons_mul_xNeg_mem_vermaPosLeftIdeal A d i m s (List.cons_ne_nil p rest))

private theorem posWord_mul_xNeg_mem_vermaPosLeftIdeal {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) {w : List (ι × ℕ)}
    (h0 : listWeight (w.map Prod.fst) ≠ 0)
    (h1 : listWeight (w.map Prod.fst) ≠ Finsupp.single i 1) :
    posWord A d w * xNeg A d i 0 ∈ vermaPosLeftIdeal A d := by
  match w with
  | [] => simp at h0
  | [(k, r)] =>
    have hki : k ≠ i := fun h ↦ h1 (by subst h; simp)
    rw [posWord_singleton, sub_eq_zero.mp (xPos_comm_xNeg_ne (A := A) (d := d) hki r 0)]
    exact (vermaPosLeftIdeal A d).smul_mem (xNeg A d i 0) (xPos_mem_vermaPosLeftIdeal A d k r)
  | (k, r) :: p :: rest =>
    exact posWord_cons_cons_mul_xNeg_mem_vermaPosLeftIdeal A d i k r (List.cons_ne_nil p rest)

/-- `ℂ`-subspace of `Yangian A d` spanned by products `b * posWord A d w` with `b ∈ subZero A d`
and `listWeight (w.map Prod.fst) = ξ`. -/
def posWeightSpan {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℤ) (d : ι → ℂ) (ξ : ι →₀ ℕ) :
    Submodule ℂ (Yangian A d) :=
  Submodule.span ℂ
    {z | ∃ b ∈ subZero A d, ∃ w : List (ι × ℕ),
      listWeight (w.map Prod.fst) = ξ ∧ z = b * posWord A d w}

theorem posWeightSpan_def {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (ξ : ι →₀ ℕ) :
    posWeightSpan A d ξ = Submodule.span ℂ
      {z | ∃ b ∈ subZero A d, ∃ w : List (ι × ℕ),
        listWeight (w.map Prod.fst) = ξ ∧ z = b * posWord A d w} := by rfl

theorem mem_posWeightSpan_zero_of_mem_subZero {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {b : Yangian A d} (hb : b ∈ subZero A d) :
    b ∈ posWeightSpan A d 0 :=
  Submodule.subset_span ⟨b, hb, [], by simp, by simp⟩

theorem xPos_mem_posWeightSpan {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (r : ℕ) :
    xPos A d i r ∈ posWeightSpan A d (Finsupp.single i 1) :=
  Submodule.subset_span ⟨1, (subZero A d).one_mem, [(i, r)], by simp, by simp⟩

private theorem subZero_mul_mem_posWeightSpan {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {b : Yangian A d} (hb : b ∈ subZero A d)
    {ξ : ι →₀ ℕ} {u : Yangian A d} (hu : u ∈ posWeightSpan A d ξ) :
    b * u ∈ posWeightSpan A d ξ := by
  refine Submodule.span_induction (p := fun y _ ↦ b * y ∈ posWeightSpan A d ξ)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact (posWeightSpan A d ξ).add_mem hx hy)
    (fun c y _ hy ↦ by rw [mul_smul_comm]; exact (posWeightSpan A d ξ).smul_mem c hy) hu
  rintro _ ⟨b', hb', w, hw, rfl⟩
  exact Submodule.subset_span ⟨b * b', (subZero A d).mul_mem hb hb', w, hw, (mul_assoc _ _ _).symm⟩

private theorem mul_posWord_mem_posWeightSpan {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {ξ : ι →₀ ℕ} {u : Yangian A d}
    (hu : u ∈ posWeightSpan A d ξ) (w₂ : List (ι × ℕ)) :
    u * posWord A d w₂ ∈ posWeightSpan A d (ξ + listWeight (w₂.map Prod.fst)) := by
  refine Submodule.span_induction
    (p := fun y _ ↦ y * posWord A d w₂ ∈ posWeightSpan A d (ξ + listWeight (w₂.map Prod.fst)))
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun c y _ hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy) hu
  rintro _ ⟨b, hb, w₁, rfl, rfl⟩
  refine Submodule.subset_span ⟨b, hb, w₁ ++ w₂, ?_, ?_⟩
  · rw [List.map_append, listWeight_append]
  · rw [mul_assoc, posWord_append]

private theorem xPos_mul_hGen_mem_posWeightSpan {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i j : ι) (s : ℕ) :
    ∀ r : ℕ, xPos A d i r * hGen A d j s ∈ posWeightSpan A d (Finsupp.single i 1) := by
  induction s with
  | zero =>
    intro r
    have hrel := hGen_zero_comm_xPos (A := A) (d := d) j i r
    have heq : xPos A d i r * hGen A d j 0 =
        hGen A d j 0 * xPos A d i r - (d j * (A j i : ℂ)) • xPos A d i r := by
      rw [← hrel]; abel
    rw [heq]
    exact (posWeightSpan A d _).sub_mem
      (subZero_mul_mem_posWeightSpan (hGen_mem_subZero j 0) (xPos_mem_posWeightSpan A d i r))
      ((posWeightSpan A d _).smul_mem _ (xPos_mem_posWeightSpan A d i r))
  | succ s ih =>
    intro r
    have hrel := hGen_succ_comm_xPos (A := A) (d := d) j i s r
    let α : ℂ := (1 / 2 : ℂ) * d j * (A j i : ℂ)
    have heq : xPos A d i r * hGen A d j (s + 1) =
        hGen A d j (s + 1) * xPos A d i r -
          hGen A d j s * xPos A d i (r + 1) +
          xPos A d i (r + 1) * hGen A d j s -
          α • (hGen A d j s * xPos A d i r) -
          α • (xPos A d i r * hGen A d j s) := by
      have hrel' : (hGen A d j (s + 1) * xPos A d i r - xPos A d i r * hGen A d j (s + 1)) -
          (hGen A d j s * xPos A d i (r + 1) - xPos A d i (r + 1) * hGen A d j s) =
          α • (hGen A d j s * xPos A d i r) + α • (xPos A d i r * hGen A d j s) := by
        simpa [α, smul_add] using hrel
      calc xPos A d i r * hGen A d j (s + 1)
          = hGen A d j (s + 1) * xPos A d i r - hGen A d j s * xPos A d i (r + 1) +
              xPos A d i (r + 1) * hGen A d j s -
              ((hGen A d j (s + 1) * xPos A d i r - xPos A d i r * hGen A d j (s + 1)) -
                (hGen A d j s * xPos A d i (r + 1) - xPos A d i (r + 1) * hGen A d j s)) := by abel
        _ = _ := by rw [hrel']; abel
    rw [heq]
    have h1 := subZero_mul_mem_posWeightSpan (hGen_mem_subZero j (s + 1))
      (xPos_mem_posWeightSpan A d i r)
    have h2 := subZero_mul_mem_posWeightSpan (hGen_mem_subZero j s)
      (xPos_mem_posWeightSpan A d i (r + 1))
    have h4 := (posWeightSpan A d _).smul_mem α
      (subZero_mul_mem_posWeightSpan (hGen_mem_subZero j s) (xPos_mem_posWeightSpan A d i r))
    have h5 := (posWeightSpan A d _).smul_mem α (ih r)
    exact (posWeightSpan A d _).sub_mem
      ((posWeightSpan A d _).sub_mem
        ((posWeightSpan A d _).add_mem
          ((posWeightSpan A d _).sub_mem h1 h2) (ih (r + 1))) h4) h5

private theorem listWeight_eq_single_one_imp {ι : Type*} [DecidableEq ι]
    {w : List (ι × ℕ)} {i : ι} (hw : listWeight (w.map Prod.fst) = Finsupp.single i 1) :
    ∃ r : ℕ, w = [(i, r)] := by
  match w with
  | [] =>
    have h0 := DFunLike.congr_fun hw i
    simp at h0
  | [(k, r)] =>
    by_cases hki : k = i
    · exact ⟨r, by subst hki; rfl⟩
    · exfalso
      have h0 := DFunLike.congr_fun hw i
      simp [hki] at h0
  | (k₁, r₁) :: (k₂, r₂) :: rest =>
    exfalso
    by_cases hk1 : k₁ = i
    · subst k₁
      by_cases hk2 : k₂ = i
      · subst k₂
        have h0 := DFunLike.congr_fun hw i
        simp only [List.map_cons, listWeight_cons, Finsupp.add_apply,
          Finsupp.single_eq_same] at h0
        omega
      · have h0 := DFunLike.congr_fun hw k₂
        simp only [List.map_cons, listWeight_cons, Finsupp.add_apply,
          Finsupp.single_apply, Ne.symm hk2, ↓reduceIte] at h0
        omega
    · have h0 := DFunLike.congr_fun hw k₁
      simp only [List.map_cons, listWeight_cons, Finsupp.add_apply,
        Finsupp.single_apply, Ne.symm hk1, ↓reduceIte] at h0
      omega

private theorem posWeightSpan_single_mul_subZero {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} (i : ι) {b : Yangian A d} (hb : b ∈ subZero A d) :
    ∀ {u : Yangian A d}, u ∈ posWeightSpan A d (Finsupp.single i 1) →
      u * b ∈ posWeightSpan A d (Finsupp.single i 1) := by
  rw [subZero_def] at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, s, rfl⟩ := hx
    intro u hu
    refine Submodule.span_induction
      (p := fun y _ ↦ y * hGen A d j s ∈ posWeightSpan A d (Finsupp.single i 1))
      ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
      (fun c y _ hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy) hu
    rintro _ ⟨b', hb', w, hw, rfl⟩
    obtain ⟨r, rfl⟩ := listWeight_eq_single_one_imp hw
    rw [posWord_singleton, mul_assoc]
    exact subZero_mul_mem_posWeightSpan hb' (xPos_mul_hGen_mem_posWeightSpan A d i j s r)
  | algebraMap c =>
    intro u hu
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact (posWeightSpan A d _).smul_mem c hu
  | add x z _ _ ihx ihz =>
    intro u hu
    rw [mul_add]
    exact (posWeightSpan A d _).add_mem (ihx hu) (ihz hu)
  | mul x z _ _ ihx ihz =>
    intro u hu
    rw [← mul_assoc]
    exact ihz (ihx hu)

private theorem xPos_mul_mem_posWeightSpan {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} (i : ι) (r : ℕ)
    {ξ : ι →₀ ℕ} {u : Yangian A d} (hu : u ∈ posWeightSpan A d ξ) :
    xPos A d i r * u ∈ posWeightSpan A d (Finsupp.single i 1 + ξ) := by
  refine Submodule.span_induction
    (p := fun y _ ↦ xPos A d i r * y ∈ posWeightSpan A d (Finsupp.single i 1 + ξ))
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
    (fun c y _ hy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy) hu
  rintro _ ⟨b, hb, w, rfl, rfl⟩
  rw [← mul_assoc]
  exact mul_posWord_mem_posWeightSpan
    (posWeightSpan_single_mul_subZero i hb (xPos_mem_posWeightSpan A d i r)) w

/-- Multiplication in `Yangian A d` respects the positive-weight grading `posWeightSpan A d`. -/
theorem mul_mem_posWeightSpan {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {ξ₁ ξ₂ : ι →₀ ℕ} {u₁ u₂ : Yangian A d}
    (hu₁ : u₁ ∈ posWeightSpan A d ξ₁) (hu₂ : u₂ ∈ posWeightSpan A d ξ₂) :
    u₁ * u₂ ∈ posWeightSpan A d (ξ₁ + ξ₂) := by
  have hword : ∀ w : List (ι × ℕ),
      posWord A d w * u₂ ∈ posWeightSpan A d (listWeight (w.map Prod.fst) + ξ₂) := by
    intro w
    induction w with
    | nil => simpa using hu₂
    | cons p rest ih =>
      rw [posWord_cons, List.map_cons, listWeight_cons, add_assoc, mul_assoc]
      exact xPos_mul_mem_posWeightSpan p.1 p.2 ih
  refine Submodule.span_induction
    (p := fun y _ ↦ y * u₂ ∈ posWeightSpan A d (ξ₁ + ξ₂))
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun c y _ hy ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy) hu₁
  rintro _ ⟨b, hb, w, rfl, rfl⟩
  rw [mul_assoc]
  exact subZero_mul_mem_posWeightSpan hb (hword w)

private theorem posWeightSpan_mem_vermaPosLeftIdeal {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {ξ : ι →₀ ℕ} (hξ : ξ ≠ 0)
    {z : Yangian A d} (hz : z ∈ posWeightSpan A d ξ) :
    z ∈ vermaPosLeftIdeal A d := by
  refine Submodule.span_induction
    (p := fun y _ ↦ y ∈ vermaPosLeftIdeal A d)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ (vermaPosLeftIdeal A d).add_mem hx hy)
    (fun c y _ hy ↦ by
      rw [← algebraMap_smul (Yangian A d) c]
      exact (vermaPosLeftIdeal A d).smul_mem _ hy) hz
  rintro _ ⟨b, _, w, rfl, rfl⟩
  have hw_ne : w ≠ [] := fun hw0 ↦ hξ (by simp [hw0])
  exact (vermaPosLeftIdeal A d).smul_mem b (posWord_mem_vermaPosLeftIdeal_of_ne_nil A d hw_ne)

private theorem posWeightSpan_mul_xNeg_mem_vermaPosLeftIdeal {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι} {ξ : ι →₀ ℕ}
    (h0 : ξ ≠ 0) (h1 : ξ ≠ Finsupp.single i 1)
    {z : Yangian A d} (hz : z ∈ posWeightSpan A d ξ) :
    z * xNeg A d i 0 ∈ vermaPosLeftIdeal A d := by
  refine Submodule.span_induction
    (p := fun y _ ↦ y * xNeg A d i 0 ∈ vermaPosLeftIdeal A d)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact (vermaPosLeftIdeal A d).add_mem hx hy)
    (fun c y _ hy ↦ by
      rw [smul_mul_assoc, ← algebraMap_smul (Yangian A d) c]
      exact (vermaPosLeftIdeal A d).smul_mem _ hy) hz
  rintro _ ⟨b, _, w, rfl, rfl⟩
  rw [mul_assoc]
  exact (vermaPosLeftIdeal A d).smul_mem b (posWord_mul_xNeg_mem_vermaPosLeftIdeal A d i h0 h1)

end PosWeightSpan

/-! ### Non-Simple Right Raising Tensor Subspace and All-Mode Coproduct Induction -/

section ComulInduction

/-- `ℂ`-subspace of `Yangian A d ⊗[ℂ] Yangian A d` spanned by pure tensors `y ⊗ₜ[ℂ] z` whose
right factor lies in `posWeightSpan A d ξ` for some `ξ ∉ {0, Finsupp.single i 1}`. -/
def nonSimpleRightPosSpan {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    Submodule ℂ (Yangian A d ⊗[ℂ] Yangian A d) :=
  Submodule.span ℂ
    {t | ∃ (y z : Yangian A d) (ξ : ι →₀ ℕ),
      ξ ≠ 0 ∧ ξ ≠ Finsupp.single i 1 ∧ z ∈ posWeightSpan A d ξ ∧ t = y ⊗ₜ[ℂ] z}

theorem nonSimpleRightPosSpan_def {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    nonSimpleRightPosSpan A d i = Submodule.span ℂ
      {t | ∃ (y z : Yangian A d) (ξ : ι →₀ ℕ),
        ξ ≠ 0 ∧ ξ ≠ Finsupp.single i 1 ∧ z ∈ posWeightSpan A d ξ ∧ t = y ⊗ₜ[ℂ] z} := by rfl

private theorem add_ne_zero_and_ne_single_of_right {ι : Type*}
    {i : ι} {ξ : ι →₀ ℕ} (h0 : ξ ≠ 0) (h1 : ξ ≠ Finsupp.single i 1) (ξ' : ι →₀ ℕ) :
    ξ' + ξ ≠ 0 ∧ ξ' + ξ ≠ Finsupp.single i 1 := by
  classical
  constructor
  · intro h
    apply h0
    ext j
    have hj := DFunLike.congr_fun h j
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hj ⊢
    omega
  · intro h
    have hj_ne : ∀ j ≠ i, ξ j = 0 := fun j hji ↦ by
      have hj := DFunLike.congr_fun h j
      simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm hji, ↓reduceIte] at hj
      omega
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    rcases (by omega : ξ i = 0 ∨ ξ i = 1) with hi0 | hi1
    · apply h0
      ext j
      by_cases hji : j = i
      · subst hji; exact hi0
      · exact hj_ne j hji
    · apply h1
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi1]
      · simp [hj_ne j hji, Ne.symm hji]

private theorem tmul_posWeight_mul_mem_nonSimple {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι} (u : Yangian A d)
    {ξ' : ι →₀ ℕ} {z' : Yangian A d} (hz' : z' ∈ posWeightSpan A d ξ')
    {t : Yangian A d ⊗[ℂ] Yangian A d} (ht : t ∈ nonSimpleRightPosSpan A d i) :
    (u ⊗ₜ[ℂ] z') * t ∈ nonSimpleRightPosSpan A d i := by
  refine Submodule.span_induction
    (p := fun x _ ↦ (u ⊗ₜ[ℂ] z') * x ∈ nonSimpleRightPosSpan A d i)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) ht
  rintro _ ⟨y, z, ξ, h0, h1, hz, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  obtain ⟨ha0, ha1⟩ := add_ne_zero_and_ne_single_of_right h0 h1 ξ'
  exact Submodule.subset_span ⟨u * y, z' * z, ξ' + ξ, ha0, ha1,
    mul_mem_posWeightSpan hz' hz, rfl⟩

private theorem mul_tmul_posWeight_mem_nonSimple {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    {t : Yangian A d ⊗[ℂ] Yangian A d} (ht : t ∈ nonSimpleRightPosSpan A d i)
    (u : Yangian A d) {ξ' : ι →₀ ℕ} {z' : Yangian A d} (hz' : z' ∈ posWeightSpan A d ξ') :
    t * (u ⊗ₜ[ℂ] z') ∈ nonSimpleRightPosSpan A d i := by
  refine Submodule.span_induction
    (p := fun x _ ↦ x * (u ⊗ₜ[ℂ] z') ∈ nonSimpleRightPosSpan A d i)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) ht
  rintro _ ⟨y, z, ξ, h0, h1, hz, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  obtain ⟨ha0, ha1⟩ := add_ne_zero_and_ne_single_of_right h0 h1 ξ'
  rw [add_comm] at ha0 ha1
  exact Submodule.subset_span ⟨y * u, z * z', ξ + ξ', ha0, ha1,
    mul_mem_posWeightSpan hz hz', rfl⟩

private theorem mul_mem_nonSimpleRightPosSpan {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    {t₁ t₂ : Yangian A d ⊗[ℂ] Yangian A d}
    (ht₁ : t₁ ∈ nonSimpleRightPosSpan A d i) (ht₂ : t₂ ∈ nonSimpleRightPosSpan A d i) :
    t₁ * t₂ ∈ nonSimpleRightPosSpan A d i := by
  refine Submodule.span_induction
    (p := fun x _ ↦ x * t₂ ∈ nonSimpleRightPosSpan A d i)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) ht₁
  rintro _ ⟨y, z, ξ, _, _, hz, rfl⟩
  exact tmul_posWeight_mul_mem_nonSimple y hz ht₂

private theorem tmul_xPos_mul_tmul_xPos_mem_nonSimple {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (u₁ u₂ : Yangian A d) (s₁ s₂ : ℕ) :
    (u₁ ⊗ₜ[ℂ] xPos A d i s₁) * (u₂ ⊗ₜ[ℂ] xPos A d i s₂) ∈ nonSimpleRightPosSpan A d i := by
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  let ξ₂ : ι →₀ ℕ := Finsupp.single i 1 + Finsupp.single i 1
  have h0 : ξ₂ ≠ 0 := fun h ↦ by
    have hi := DFunLike.congr_fun h i
    simp [ξ₂] at hi
  have h1 : ξ₂ ≠ Finsupp.single i 1 := fun h ↦ by
    have hi := DFunLike.congr_fun h i
    simp [ξ₂] at hi
  exact Submodule.subset_span ⟨u₁ * u₂, xPos A d i s₁ * xPos A d i s₂, ξ₂, h0, h1,
    mul_mem_posWeightSpan (xPos_mem_posWeightSpan A d i s₁) (xPos_mem_posWeightSpan A d i s₂), rfl⟩

private noncomputable def comulH0Main {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    Yangian A d ⊗[ℂ] Yangian A d :=
  hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0

private noncomputable def comulH1Main {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    Yangian A d ⊗[ℂ] Yangian A d :=
  hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
    (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)

private noncomputable def comulStepOp {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    (Yangian A d ⊗[ℂ] Yangian A d) →ₗ[ℂ] (Yangian A d ⊗[ℂ] Yangian A d) where
  toFun z := (comulH1Main A d i * z - z * comulH1Main A d i) -
    d i • (comulH0Main A d i * z + z * comulH0Main A d i)
  map_add' x y := by simp only [mul_add, add_mul, smul_add]; abel
  map_smul' c x := by
    simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
    module

private theorem xPos_succ_step_of_diag_two {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    (hAii : A i i = 2) (s : ℕ) :
    (2 * d i) • xPos A d i (s + 1) =
      (hGen A d i 1 * xPos A d i s - xPos A d i s * hGen A d i 1) -
        d i • (hGen A d i 0 * xPos A d i s + xPos A d i s * hGen A d i 0) := by
  have hp1 := hGen_succ_comm_xPos (A := A) (d := d) i i 0 s
  have hp0 := hGen_zero_comm_xPos (A := A) (d := d) i i (s + 1)
  rw [hp0, hAii, Int.cast_ofNat] at hp1
  have hc1 : d i * (2 : ℂ) = 2 * d i := mul_comm _ _
  have hc2 : (1 / 2 : ℂ) * d i * (2 : ℂ) = d i := by ring
  rw [hc1, hc2] at hp1
  calc (2 * d i) • xPos A d i (s + 1)
      = (hGen A d i 1 * xPos A d i s - xPos A d i s * hGen A d i 1) -
          ((hGen A d i (0 + 1) * xPos A d i s - xPos A d i s * hGen A d i (0 + 1)) -
            (2 * d i) • xPos A d i (s + 1)) := by abel
    _ = _ := by rw [hp1]

private theorem comulStepOp_tmul_one {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    (hAii : A i i = 2) (r : ℕ) :
    comulStepOp A d i (xPos A d i r ⊗ₜ[ℂ] 1) =
      (2 * d i) • (xPos A d i (r + 1) ⊗ₜ[ℂ] 1 + hGen A d i r ⊗ₜ[ℂ] xPos A d i 0) := by
  let a₁ : Yangian A d ⊗[ℂ] Yangian A d := hGen A d i 1 ⊗ₜ[ℂ] 1
  let a₂ : Yangian A d ⊗[ℂ] Yangian A d := 1 ⊗ₜ[ℂ] hGen A d i 1
  let a₃ : Yangian A d ⊗[ℂ] Yangian A d := hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0
  let a₄ : Yangian A d ⊗[ℂ] Yangian A d := xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0
  let b₁ : Yangian A d ⊗[ℂ] Yangian A d := hGen A d i 0 ⊗ₜ[ℂ] 1
  let b₂ : Yangian A d ⊗[ℂ] Yangian A d := 1 ⊗ₜ[ℂ] hGen A d i 0
  let z : Yangian A d ⊗[ℂ] Yangian A d := xPos A d i r ⊗ₜ[ℂ] 1
  have hdecomp : comulStepOp A d i z =
      ((a₁ * z - z * a₁) - d i • (b₁ * z + z * b₁)) +
        ((a₂ * z - z * a₂) - d i • (b₂ * z + z * b₂)) +
        (a₃ * z - z * a₃) - (2 * d i) • (a₄ * z - z * a₄) := by
    change ((a₁ + a₂ + a₃ - (2 * d i) • a₄) * z - z * (a₁ + a₂ + a₃ - (2 * d i) • a₄)) -
        d i • ((b₁ + b₂) * z + z * (b₁ + b₂)) = _
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  have hp_a1b1 : (a₁ * z - z * a₁) - d i • (b₁ * z + z * b₁) =
      (2 * d i) • (xPos A d i (r + 1) ⊗ₜ[ℂ] 1) := by
    dsimp only [a₁, b₁, z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.sub_tmul,
      ← TensorProduct.add_tmul]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.sub_tmul,
      xPos_succ_step_of_diag_two hAii r]
  have hp_a2 : a₂ * z - z * a₂ = 0 := by
    dsimp only [a₂, z]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hp_a3b2 : a₃ * z - z * a₃ - d i • (b₂ * z + z * b₂) = 0 := by
    dsimp only [a₃, b₂, z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.sub_tmul]
    have hh0_xPos : hGen A d i 0 * xPos A d i r - xPos A d i r * hGen A d i 0 =
        (2 * d i) • xPos A d i r := by
      have hp0 := hGen_zero_comm_xPos (A := A) (d := d) i i r
      rwa [hAii, Int.cast_ofNat, mul_comm (d i) 2] at hp0
    rw [hh0_xPos, ← TensorProduct.smul_tmul']
    module
  have hp_a4 : a₄ * z - z * a₄ = -(hGen A d i r ⊗ₜ[ℂ] xPos A d i 0) := by
    dsimp only [a₄, z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.sub_tmul]
    have hr := xPos_comm_xNeg_same (A := A) (d := d) i r 0
    rw [Nat.add_zero] at hr
    have hneg : xNeg A d i 0 * xPos A d i r - xPos A d i r * xNeg A d i 0 = -hGen A d i r := by
      rw [← hr]; abel
    rw [hneg, TensorProduct.neg_tmul]
  rw [hdecomp, hp_a1b1, hp_a2, zero_sub, hp_a4, smul_neg, sub_neg_eq_add]
  have hRearrange : (2 * d i) • (xPos A d i (r + 1) ⊗ₜ[ℂ] (1 : Yangian A d)) +
        -(d i • (b₂ * z + z * b₂)) + (a₃ * z - z * a₃) +
        (2 * d i) • (hGen A d i r ⊗ₜ[ℂ] xPos A d i 0) =
      (2 * d i) • (xPos A d i (r + 1) ⊗ₜ[ℂ] 1 + hGen A d i r ⊗ₜ[ℂ] xPos A d i 0) +
        (a₃ * z - z * a₃ - d i • (b₂ * z + z * b₂)) := by
    module
  rw [hRearrange, hp_a3b2, add_zero]

private theorem comulStepOp_cartan_tmul_sub_mem {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι} (hAii : A i i = 2)
    (c : Yangian A d) (s : ℕ)
    (hc0 : hGen A d i 0 * c = c * hGen A d i 0)
    (hc1 : hGen A d i 1 * c = c * hGen A d i 1) :
    comulStepOp A d i (c ⊗ₜ[ℂ] xPos A d i s) -
      (2 * d i) • (c ⊗ₜ[ℂ] xPos A d i (s + 1)) ∈ nonSimpleRightPosSpan A d i := by
  let a₁ : Yangian A d ⊗[ℂ] Yangian A d := hGen A d i 1 ⊗ₜ[ℂ] 1
  let a₂ : Yangian A d ⊗[ℂ] Yangian A d := 1 ⊗ₜ[ℂ] hGen A d i 1
  let a₃ : Yangian A d ⊗[ℂ] Yangian A d := hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0
  let a₄ : Yangian A d ⊗[ℂ] Yangian A d := xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0
  let b₁ : Yangian A d ⊗[ℂ] Yangian A d := hGen A d i 0 ⊗ₜ[ℂ] 1
  let b₂ : Yangian A d ⊗[ℂ] Yangian A d := 1 ⊗ₜ[ℂ] hGen A d i 0
  let z : Yangian A d ⊗[ℂ] Yangian A d := c ⊗ₜ[ℂ] xPos A d i s
  have hdecomp : comulStepOp A d i z =
      ((a₁ * z - z * a₁) - d i • (b₁ * z + z * b₁)) +
        ((a₂ * z - z * a₂) - d i • (b₂ * z + z * b₂)) +
        (a₃ * z - z * a₃) - (2 * d i) • (a₄ * z - z * a₄) := by
    change ((a₁ + a₂ + a₃ - (2 * d i) • a₄) * z - z * (a₁ + a₂ + a₃ - (2 * d i) • a₄)) -
        d i • ((b₁ + b₂) * z + z * (b₁ + b₂)) = _
    simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  have hp_a1 : a₁ * z - z * a₁ = 0 := by
    dsimp only [a₁, z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hc1, sub_self]
  have hp_a2b2 : (a₂ * z - z * a₂) - d i • (b₂ * z + z * b₂) =
      (2 * d i) • (c ⊗ₜ[ℂ] xPos A d i (s + 1)) := by
    dsimp only [a₂, b₂, z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← TensorProduct.tmul_sub,
      ← TensorProduct.tmul_add, ← TensorProduct.tmul_smul]
    rw [xPos_succ_step_of_diag_two hAii s]
  have hp_a3b1 : a₃ * z - z * a₃ - d i • (b₁ * z + z * b₁) = 0 := by
    dsimp only [a₃, b₁, z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hc0,
      ← TensorProduct.tmul_sub]
    have hh0_xPos : hGen A d i 0 * xPos A d i s - xPos A d i s * hGen A d i 0 =
        (2 * d i) • xPos A d i s := by
      have hp0 := hGen_zero_comm_xPos (A := A) (d := d) i i s
      rwa [hAii, Int.cast_ofNat, mul_comm (d i) 2] at hp0
    rw [hh0_xPos, TensorProduct.tmul_smul]
    module
  have heq : comulStepOp A d i z - (2 * d i) • (c ⊗ₜ[ℂ] xPos A d i (s + 1)) =
      (a₃ * z - z * a₃ - d i • (b₁ * z + z * b₁)) - (2 * d i) • (a₄ * z - z * a₄) := by
    rw [hdecomp, hp_a1, zero_sub, hp_a2b2]
    abel
  rw [heq, hp_a3b1, zero_sub, ← neg_smul]
  exact (nonSimpleRightPosSpan A d i).smul_mem _ ((nonSimpleRightPosSpan A d i).sub_mem
    (tmul_xPos_mul_tmul_xPos_mem_nonSimple A d i _ _ 0 s)
    (tmul_xPos_mul_tmul_xPos_mem_nonSimple A d i _ _ s 0))

/-- Standard Lean axioms induction from Drinfeld's degree-`(0, 1)` coproduct values to all raising
  modes
`xPos A d i r`: for any `ℂ`-algebra homomorphism `Δ` satisfying the standard formulas on
`xPos A d i 0`, `hGen A d i 0`, and `hGen A d i 1` modulo `nonSimpleRightPosSpan A d i` (with
`A i i = 2` and `d i ≠ 0`), `Δ (xPos A d i r)` equals
`xPos i r ⊗ 1 + 1 ⊗ xPos i r + ∑_{k < r} hGen i k ⊗ xPos i (r - 1 - k)` modulo
`nonSimpleRightPosSpan A d i` for every `r : ℕ`. -/
theorem comul_xPos_sub_mem_nonSimpleRightPosSpan {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    (hAii : A i i = 2) (hdi : d i ≠ 0)
    (Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d)
    (hxp0 : Δ (xPos A d i 0) = xPos A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i 0)
    (hh0 : Δ (hGen A d i 0) = hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0)
    (hh1 : Δ (hGen A d i 1) -
      (hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
        (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)) ∈ nonSimpleRightPosSpan A d i) :
    ∀ r : ℕ,
      Δ (xPos A d i r) -
        (xPos A d i r ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i r +
          ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k)) ∈
        nonSimpleRightPosSpan A d i := by
  let N := nonSimpleRightPosSpan A d i
  let H0 := comulH0Main A d i
  let H1 := comulH1Main A d i
  have h1_0 : (1 : Yangian A d) ∈ posWeightSpan A d 0 :=
    mem_posWeightSpan_zero_of_mem_subZero (subZero A d).one_mem
  have hh0_0 : hGen A d i 0 ∈ posWeightSpan A d 0 :=
    mem_posWeightSpan_zero_of_mem_subZero (hGen_mem_subZero i 0)
  have hh1_0 : hGen A d i 1 ∈ posWeightSpan A d 0 :=
    mem_posWeightSpan_zero_of_mem_subZero (hGen_mem_subZero i 1)
  have hxp_s : ∀ s, xPos A d i s ∈ posWeightSpan A d (Finsupp.single i 1) :=
    xPos_mem_posWeightSpan A d i
  have hH0_mem : ∀ t ∈ N, H0 * t ∈ N ∧ t * H0 ∈ N := fun t ht ↦
    ⟨by dsimp only [H0, comulH0Main]; rw [add_mul]
        exact N.add_mem (tmul_posWeight_mul_mem_nonSimple _ h1_0 ht)
          (tmul_posWeight_mul_mem_nonSimple _ hh0_0 ht),
     by dsimp only [H0, comulH0Main]; rw [mul_add]
        exact N.add_mem (mul_tmul_posWeight_mem_nonSimple ht _ h1_0)
          (mul_tmul_posWeight_mem_nonSimple ht _ hh0_0)⟩
  have hH1_mem : ∀ t ∈ N, H1 * t ∈ N ∧ t * H1 ∈ N := fun t ht ↦
    ⟨by dsimp only [H1, comulH1Main]; rw [sub_mul, add_mul, add_mul, smul_mul_assoc]
        exact N.sub_mem (N.add_mem (N.add_mem (tmul_posWeight_mul_mem_nonSimple _ h1_0 ht)
          (tmul_posWeight_mul_mem_nonSimple _ hh1_0 ht))
          (tmul_posWeight_mul_mem_nonSimple _ hh0_0 ht))
          (N.smul_mem _ (tmul_posWeight_mul_mem_nonSimple _ (hxp_s 0) ht)),
     by dsimp only [H1, comulH1Main]; rw [mul_sub, mul_add, mul_add, mul_smul_comm]
        exact N.sub_mem (N.add_mem (N.add_mem (mul_tmul_posWeight_mem_nonSimple ht _ h1_0)
          (mul_tmul_posWeight_mem_nonSimple ht _ hh1_0))
          (mul_tmul_posWeight_mem_nonSimple ht _ hh0_0))
          (N.smul_mem _ (mul_tmul_posWeight_mem_nonSimple ht _ (hxp_s 0)))⟩
  intro r
  induction r with
  | zero => simp [hxp0]
  | succ r ih =>
    let Er : Yangian A d ⊗[ℂ] Yangian A d :=
      xPos A d i r ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i r +
        ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k)
    let Er1 : Yangian A d ⊗[ℂ] Yangian A d :=
      xPos A d i (r + 1) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i (r + 1) +
        ∑ k ∈ Finset.range (r + 1), hGen A d i k ⊗ₜ[ℂ] xPos A d i ((r + 1) - 1 - k)
    have hEr_mem : ∀ t ∈ N, Er * t ∈ N ∧ t * Er ∈ N := fun t ht ↦
      ⟨by dsimp only [Er]; rw [add_mul, add_mul, Finset.sum_mul]
          exact N.add_mem (N.add_mem (tmul_posWeight_mul_mem_nonSimple _ h1_0 ht)
            (tmul_posWeight_mul_mem_nonSimple _ (hxp_s r) ht))
            (N.sum_mem fun k _ ↦ tmul_posWeight_mul_mem_nonSimple _ (hxp_s _) ht),
       by dsimp only [Er]; rw [mul_add, mul_add, Finset.mul_sum]
          exact N.add_mem (N.add_mem (mul_tmul_posWeight_mem_nonSimple ht _ h1_0)
            (mul_tmul_posWeight_mem_nonSimple ht _ (hxp_s r)))
            (N.sum_mem fun k _ ↦ mul_tmul_posWeight_mem_nonSimple ht _ (hxp_s _))⟩
    have hΔ_step : (2 * d i) • Δ (xPos A d i (r + 1)) =
        (Δ (hGen A d i 1) * Δ (xPos A d i r) - Δ (xPos A d i r) * Δ (hGen A d i 1)) -
          d i • (H0 * Δ (xPos A d i r) + Δ (xPos A d i r) * H0) := by
      have hmap := congr_arg Δ (xPos_succ_step_of_diag_two hAii r)
      simpa only [map_smul, map_sub, map_add, map_mul, hh0, H0, comulH0Main] using hmap
    let remH := Δ (hGen A d i 1) - H1
    let remE := Δ (xPos A d i r) - Er
    have hremH : remH ∈ N := hh1
    have hremE : remE ∈ N := ih
    have hdiff_stepOp : (2 * d i) • Δ (xPos A d i (r + 1)) - comulStepOp A d i Er ∈ N := by
      have hexp : (2 * d i) • Δ (xPos A d i (r + 1)) - comulStepOp A d i Er =
          (H1 * remE - remE * H1) - d i • (H0 * remE + remE * H0) +
            (remH * Er - Er * remH) + (remH * remE - remE * remH) := by
        rw [hΔ_step, (add_sub_cancel H1 (Δ (hGen A d i 1))).symm,
          (add_sub_cancel Er (Δ (xPos A d i r))).symm]
        change ((H1 + remH) * (Er + remE) - (Er + remE) * (H1 + remH)) -
            d i • (H0 * (Er + remE) + (Er + remE) * H0) -
            ((H1 * Er - Er * H1) - d i • (H0 * Er + Er * H0)) = _
        simp only [add_mul, mul_add, smul_add]
        abel
      rw [hexp]
      exact N.add_mem
        (N.add_mem
          (N.sub_mem (N.sub_mem (hH1_mem remE hremE).1 (hH1_mem remE hremE).2)
            (N.smul_mem _ (N.add_mem (hH0_mem remE hremE).1 (hH0_mem remE hremE).2)))
          (N.sub_mem (hEr_mem remH hremH).2 (hEr_mem remH hremH).1))
        (N.sub_mem (mul_mem_nonSimpleRightPosSpan hremH hremE)
          (mul_mem_nonSimpleRightPosSpan hremE hremH))
    have hmain_stepOp : comulStepOp A d i Er - (2 * d i) • Er1 ∈ N := by
      have hEr1_split : Er1 =
          (xPos A d i (r + 1) ⊗ₜ[ℂ] 1 + hGen A d i r ⊗ₜ[ℂ] xPos A d i 0) +
            1 ⊗ₜ[ℂ] xPos A d i (r + 1) +
            ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k + 1) := by
        dsimp only [Er1]
        rw [Finset.sum_range_succ]
        have hsum_idx : (∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r + 1 - 1 - k)) =
            ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k + 1) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk' := Finset.mem_range.mp hk
            rw [show r + 1 - 1 - k = r - 1 - k + 1 by omega]
        rw [hsum_idx, show r + 1 - 1 - r = 0 by omega]
        abel
      have hdiff_sum : comulStepOp A d i Er - (2 * d i) • Er1 =
          (comulStepOp A d i (1 ⊗ₜ[ℂ] xPos A d i r) -
              (2 * d i) • (1 ⊗ₜ[ℂ] xPos A d i (r + 1))) +
            ∑ k ∈ Finset.range r,
              (comulStepOp A d i (hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k)) -
                (2 * d i) • (hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k + 1))) := by
        dsimp only [Er]
        rw [map_add, map_add, map_sum, comulStepOp_tmul_one hAii r, hEr1_split,
          smul_add, smul_add, Finset.smul_sum, Finset.sum_sub_distrib]
        module
      rw [hdiff_sum]
      exact N.add_mem
        (comulStepOp_cartan_tmul_sub_mem hAii 1 r (by simp) (by simp))
        (N.sum_mem fun k _ ↦ comulStepOp_cartan_tmul_sub_mem hAii (hGen A d i k) (r - 1 - k)
          (hGen_mul_hGen i i 0 k) (hGen_mul_hGen i i 1 k))
    have hsmul_mem : (2 * d i) • (Δ (xPos A d i (r + 1)) - Er1) ∈ N := by
      have heq : (2 * d i) • (Δ (xPos A d i (r + 1)) - Er1) =
          ((2 * d i) • Δ (xPos A d i (r + 1)) - comulStepOp A d i Er) +
            (comulStepOp A d i Er - (2 * d i) • Er1) := by
        rw [smul_sub]; abel
      rw [heq]
      exact N.add_mem hdiff_stepOp hmain_stepOp
    have hinv := N.smul_mem (2 * d i)⁻¹ hsmul_mem
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hdi), one_smul] at hinv

end ComulInduction

/-! ### Tensor-Product Primitivity (under standard Lean axioms)-/

section TensorPrimitivity

private theorem tensorPairAction_nonSimple_eq_zero {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {t : Yangian A d ⊗[ℂ] Yangian A d} (ht : t ∈ nonSimpleRightPosSpan A d i)
    (v : V) {w : W} (hw : ∀ j s, xPos A d j s • w = 0) :
    TauCeti.BialgebraModule.tensorPairAction ℂ V W t (v ⊗ₜ[ℂ] w) = 0 := by
  refine Submodule.span_induction
    (p := fun x _ ↦ TauCeti.BialgebraModule.tensorPairAction ℂ V W x (v ⊗ₜ[ℂ] w) = 0)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) ht
  rintro _ ⟨y, z, ξ, h0, _, hz, rfl⟩
  rw [TauCeti.BialgebraModule.tensorPairAction_tmul,
    vermaPosLeftIdeal_smul_eq_zero (posWeightSpan_mem_vermaPosLeftIdeal h0 hz) hw,
    TensorProduct.tmul_zero]

private theorem tensorPairAction_nonSimple_mul_xNeg_eq_zero {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ} {i : ι}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {t : Yangian A d ⊗[ℂ] Yangian A d} (ht : t ∈ nonSimpleRightPosSpan A d i)
    (v : V) {w : W} (hw : ∀ j s, xPos A d j s • w = 0) :
    TauCeti.BialgebraModule.tensorPairAction ℂ V W
      (t * (xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0)) (v ⊗ₜ[ℂ] w) = 0 := by
  refine Submodule.span_induction
    (p := fun x _ ↦ TauCeti.BialgebraModule.tensorPairAction ℂ V W
      (x * (xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0)) (v ⊗ₜ[ℂ] w) = 0)
    ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [add_mul, map_add, LinearMap.add_apply, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, hx, smul_zero]) ht
  rintro _ ⟨y, z, ξ, h0, h1, hz, rfl⟩
  rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, map_add, LinearMap.add_apply,
    TauCeti.BialgebraModule.tensorPairAction_tmul,
    TauCeti.BialgebraModule.tensorPairAction_tmul,
    vermaPosLeftIdeal_smul_eq_zero (posWeightSpan_mem_vermaPosLeftIdeal h0 hz) hw,
    vermaPosLeftIdeal_smul_eq_zero (posWeightSpan_mul_xNeg_mem_vermaPosLeftIdeal h0 h1 hz) hw,
    TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]

/-- Raising generators act as `0` on `v ⊗ₜ[ℂ] w` under any `ℂ`-algebra homomorphism `Δ` satisfying
Drinfeld's degree-`(0, 1)` coproduct formulas. -/
theorem tensorPairAction_xPos_eq_zero_of_comul {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hdiag : ∀ i, A i i = 2) (hd : ∀ i, d i ≠ 0)
    (Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d)
    (hxp0 : ∀ i, Δ (xPos A d i 0) = xPos A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i 0)
    (hh0 : ∀ i, Δ (hGen A d i 0) = hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0)
    (hh1 : ∀ i, Δ (hGen A d i 1) -
      (hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
        (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)) ∈ nonSimpleRightPosSpan A d i)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {v : V} {w : W}
    (hv_pos : ∀ j s, xPos A d j s • v = 0)
    (hw_pos : ∀ j s, xPos A d j s • w = 0)
    (i : ι) (r : ℕ) :
    TauCeti.BialgebraModule.tensorPairAction ℂ V W (Δ (xPos A d i r)) (v ⊗ₜ[ℂ] w) = 0 := by
  let Er := xPos A d i r ⊗ₜ[ℂ] (1 : Yangian A d) + 1 ⊗ₜ[ℂ] xPos A d i r +
    ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k)
  have hrem := comul_xPos_sub_mem_nonSimpleRightPosSpan (hdiag i) (hd i) Δ (hxp0 i) (hh0 i)
    (hh1 i) r
  have hsplit : Δ (xPos A d i r) = Er + (Δ (xPos A d i r) - Er) :=
    (add_sub_cancel Er _).symm
  rw [hsplit, map_add, LinearMap.add_apply,
    tensorPairAction_nonSimple_eq_zero hrem v hw_pos, add_zero]
  dsimp only [Er]
  rw [map_add, map_add, map_sum, LinearMap.add_apply, LinearMap.add_apply,
    TauCeti.BialgebraModule.tensorPairAction_tmul,
    TauCeti.BialgebraModule.tensorPairAction_tmul,
    hv_pos i r, hw_pos i r, one_smul, one_smul,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [TauCeti.BialgebraModule.tensorPairAction_tmul, hw_pos i _, TensorProduct.tmul_zero]

/-- Cartan generators act by `weightMul (μV i) (μW i) r` on `v ⊗ₜ[ℂ] w` for primitive vectors `v`
and `w` under any `ℂ`-algebra homomorphism `Δ` satisfying Drinfeld's degree-`(0, 1)` formulas. -/
theorem tensorPairAction_hGen_eq_weightMul_of_comul {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hdiag : ∀ i, A i i = 2) (hd : ∀ i, d i ≠ 0)
    (Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d)
    (hxp0 : ∀ i, Δ (xPos A d i 0) = xPos A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i 0)
    (hxn0 : ∀ i, Δ (xNeg A d i 0) = xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0)
    (hh0 : ∀ i, Δ (hGen A d i 0) = hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0)
    (hh1 : ∀ i, Δ (hGen A d i 1) -
      (hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
        (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)) ∈ nonSimpleRightPosSpan A d i)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {μV μW : ι → ℕ → ℂ} {v : V} {w : W}
    (hv : IsPrimitiveVector A d μV v) (hw : IsPrimitiveVector A d μW w)
    (i : ι) (r : ℕ) :
    TauCeti.BialgebraModule.tensorPairAction ℂ V W (Δ (hGen A d i r)) (v ⊗ₜ[ℂ] w) =
      weightMul (μV i) (μW i) r • (v ⊗ₜ[ℂ] w) := by
  obtain ⟨_, hv_h, hv_pos⟩ := (isPrimitiveVector_iff A d).mp hv
  obtain ⟨_, hw_h, hw_pos⟩ := (isPrimitiveVector_iff A d).mp hw
  have hxp_act := tensorPairAction_xPos_eq_zero_of_comul hdiag hd Δ hxp0 hh0 hh1 hv_pos hw_pos i r
  have hh_eq : hGen A d i r = xPos A d i r * xNeg A d i 0 - xNeg A d i 0 * xPos A d i r := by
    simpa using (xPos_comm_xNeg_same (A := A) (d := d) i r 0).symm
  rw [hh_eq, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, hxp_act, map_zero, sub_zero, ← mul_apply_eq_comp,
    ← map_mul]
  let Er := xPos A d i r ⊗ₜ[ℂ] (1 : Yangian A d) + 1 ⊗ₜ[ℂ] xPos A d i r +
    ∑ k ∈ Finset.range r, hGen A d i k ⊗ₜ[ℂ] xPos A d i (r - 1 - k)
  have hrem := comul_xPos_sub_mem_nonSimpleRightPosSpan (hdiag i) (hd i) Δ (hxp0 i) (hh0 i)
    (hh1 i) r
  have hsplit : Δ (xPos A d i r) = Er + (Δ (xPos A d i r) - Er) :=
    (add_sub_cancel Er _).symm
  rw [hsplit, hxn0 i, add_mul, map_add, LinearMap.add_apply,
    tensorPairAction_nonSimple_mul_xNeg_eq_zero hrem v hw_pos, add_zero,
    map_mul, mul_apply_eq_comp]
  have hxn_act : TauCeti.BialgebraModule.tensorPairAction ℂ V W
      (xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0) (v ⊗ₜ[ℂ] w) =
      (xNeg A d i 0 • v) ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] (xNeg A d i 0 • w) := by
    rw [map_add, LinearMap.add_apply, TauCeti.BialgebraModule.tensorPairAction_tmul,
      TauCeti.BialgebraModule.tensorPairAction_tmul, one_smul, one_smul]
  have hef_v : ∀ s, xPos A d i s • (xNeg A d i 0 • v) = μV i s • v := fun s ↦ by
    have hef : xPos A d i s * xNeg A d i 0 = xNeg A d i 0 * xPos A d i s + hGen A d i s :=
      eq_add_of_sub_eq' (by simpa using xPos_comm_xNeg_same (A := A) (d := d) i s 0)
    rw [← mul_smul, hef, add_smul, mul_smul, hv_pos i s, smul_zero, zero_add, hv_h i s]
  have hef_w : ∀ s, xPos A d i s • (xNeg A d i 0 • w) = μW i s • w := fun s ↦ by
    have hef : xPos A d i s * xNeg A d i 0 = xNeg A d i 0 * xPos A d i s + hGen A d i s :=
      eq_add_of_sub_eq' (by simpa using xPos_comm_xNeg_same (A := A) (d := d) i s 0)
    rw [← mul_smul, hef, add_smul, mul_smul, hw_pos i s, smul_zero, zero_add, hw_h i s]
  rw [hxn_act, map_add]
  dsimp only [Er]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
    TauCeti.BialgebraModule.tensorPairAction_tmul,
    one_smul, hef_v, hef_w, hv_pos, hw_pos, hv_h,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  simp only [← TensorProduct.smul_tmul']
  rw [Finset.sum_eq_zero (fun _ _ ↦ rfl), add_zero, ← Finset.sum_smul, weightMul_def,
    add_smul, add_smul, add_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Standard Lean axioms tensor-product primitivity for `Bialgebra.ofAlgHom Δ (counit A d) ...`: the
  pure tensor
`tmul ℂ (Yangian A d) v w` of primitive vectors of weights `μV` and `μW` is a primitive vector of
weight `fun i ↦ weightMul (μV i) (μW i)` in `TauCeti.BialgebraModule.Tensor ℂ (Yangian A d) V W`. -/
theorem isPrimitiveVector_tmul_of_bialgebra {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hdiag : ∀ i, A i i = 2) (hd : ∀ i, d i ≠ 0)
    (Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d)
    (hcoassoc :
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ (Yangian A d) (Yangian A d) (Yangian A d)).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (.id ℂ (Yangian A d))).comp Δ) =
        (Algebra.TensorProduct.map (.id ℂ (Yangian A d)) Δ).comp Δ)
    (hr : (Algebra.TensorProduct.map (counit A d) (.id ℂ (Yangian A d))).comp Δ =
      (Algebra.TensorProduct.lid ℂ (Yangian A d)).symm)
    (hl : (Algebra.TensorProduct.map (.id ℂ (Yangian A d)) (counit A d)).comp Δ =
      (Algebra.TensorProduct.rid ℂ ℂ (Yangian A d)).symm)
    (hxp0 : ∀ i, Δ (xPos A d i 0) = xPos A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d i 0)
    (hxn0 : ∀ i, Δ (xNeg A d i 0) = xNeg A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xNeg A d i 0)
    (hh0 : ∀ i, Δ (hGen A d i 0) = hGen A d i 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 0)
    (hh1 : ∀ i, Δ (hGen A d i 1) -
      (hGen A d i 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d i 1 + hGen A d i 0 ⊗ₜ[ℂ] hGen A d i 0 -
        (2 * d i) • (xNeg A d i 0 ⊗ₜ[ℂ] xPos A d i 0)) ∈ nonSimpleRightPosSpan A d i)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
    [IsScalarTower ℂ (Yangian A d) V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian A d) W]
    [IsScalarTower ℂ (Yangian A d) W]
    {μV μW : ι → ℕ → ℂ} {v : V} {w : W}
    (hv : IsPrimitiveVector A d μV v) (hw : IsPrimitiveVector A d μW w) :
    let _ : Bialgebra ℂ (Yangian A d) := Bialgebra.ofAlgHom Δ (counit A d) hcoassoc hr hl
    IsPrimitiveVector A d (fun i ↦ weightMul (μV i) (μW i))
      (TauCeti.BialgebraModule.tmul ℂ (Yangian A d) v w) := by
  let _ : Bialgebra ℂ (Yangian A d) := Bialgebra.ofAlgHom Δ (counit A d) hcoassoc hr hl
  obtain ⟨hv_ne, _, hv_pos⟩ := (isPrimitiveVector_iff A d).mp hv
  obtain ⟨hw_ne, _, hw_pos⟩ := (isPrimitiveVector_iff A d).mp hw
  rw [isPrimitiveVector_iff]
  refine ⟨bialgebraModule_tmul_ne_zero hv_ne hw_ne, fun i r ↦ ?_, fun i r ↦ ?_⟩
  · apply (TauCeti.BialgebraModule.tensorEquiv ℂ (Yangian A d) V W).injective
    rw [TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply,
      TauCeti.BialgebraModule.tensorEquiv_tmul, map_smul,
      TauCeti.BialgebraModule.tensorEquiv_tmul]
    exact tensorPairAction_hGen_eq_weightMul_of_comul hdiag hd Δ hxp0 hxn0 hh0 hh1 hv hw i r
  · apply (TauCeti.BialgebraModule.tensorEquiv ℂ (Yangian A d) V W).injective
    rw [TauCeti.BialgebraModule.tensorEquiv_smul, TauCeti.BialgebraModule.tensorAction_apply,
      TauCeti.BialgebraModule.tensorEquiv_tmul, map_zero]
    exact tensorPairAction_xPos_eq_zero_of_comul hdiag hd Δ hxp0 hh0 hh1 hv_pos hw_pos i r

end TensorPrimitivity

/-! ### Sharpness Counterexample (under standard Lean axioms) When `A.IsFiniteCartan` Is Omitted -/

section SharpnessCounterexample

private noncomputable def zeroCartanWeylHom :
    Yangian (0 : Matrix (Fin 1) (Fin 1) ℤ) (fun _ ↦ 1) →ₐ[ℂ] Module.End ℂ (Polynomial ℂ) :=
  lift (A := 0) (d := fun _ ↦ 1)
    (fun _ r ↦ if r = 0 then Polynomial.derivative else 0)
    (fun _ r ↦ if r = 0 then LinearMap.mulLeft ℂ Polynomial.X else 0)
    (fun _ r ↦ if r = 0 then 1 else 0)
    (fun _ _ r s ↦ by by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr, hs])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun _ r s ↦ by
      by_cases hr : r = 0
      · subst hr
        by_cases hs : s = 0
        · subst hs
          simp only [↓reduceIte]
          refine LinearMap.ext fun p ↦ ?_
          simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
            one_apply_eq_self, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
          ring
        · simp [hs]
      · simp [Nat.add_eq_zero_iff, hr])
    (fun {_ _} hi _ _ ↦ (hi (Subsingleton.elim _ _)).elim)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp)
    (fun {_ _} hi _ _ ↦ (hi (Subsingleton.elim _ _)).elim)
    (fun {_ _} hi _ _ ↦ (hi (Subsingleton.elim _ _)).elim)

@[simp]
private theorem zeroCartanWeylHom_xPos (i : Fin 1) (r : ℕ) :
    zeroCartanWeylHom (xPos 0 (fun _ ↦ 1) i r) =
      if r = 0 then Polynomial.derivative else 0 := lift_xPos ..

@[simp]
private theorem zeroCartanWeylHom_xNeg (i : Fin 1) (r : ℕ) :
    zeroCartanWeylHom (xNeg 0 (fun _ ↦ 1) i r) =
      if r = 0 then LinearMap.mulLeft ℂ Polynomial.X else 0 := lift_xNeg ..

@[simp]
private theorem zeroCartanWeylHom_hGen (i : Fin 1) (r : ℕ) :
    zeroCartanWeylHom (hGen 0 (fun _ ↦ 1) i r) =
      if r = 0 then 1 else 0 := lift_hGen ..

private theorem listWeight_fin1_apply (L : List (Fin 1)) :
    listWeight L 0 = L.length := by
  induction L with
  | nil => simp
  | cons i rest ih =>
    rw [Subsingleton.elim i 0, listWeight_cons, Finsupp.add_apply, Finsupp.single_eq_same,
      List.length_cons, ih, add_comm]

private theorem zeroCartanWeylHom_posWord_deg_le_one :
    ∀ (w : List (Fin 1 × ℕ)) {p : Polynomial ℂ},
      (∀ n ≥ 2, p.coeff n = 0) →
      ∀ n ≥ 2, (zeroCartanWeylHom (posWord 0 (fun _ ↦ 1) w) p).coeff n = 0
  | [], _, hp, n, hn => by simpa using hp n hn
  | (i, r) :: rest, p, hp, n, hn => by
    have hrest := zeroCartanWeylHom_posWord_deg_le_one rest hp
    rw [posWord_cons, map_mul, mul_apply_eq_comp, zeroCartanWeylHom_xPos]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte, Polynomial.coeff_derivative,
        hrest (n + 1) (by omega), zero_mul]
    · simp [hr]

private theorem zeroCartanWeylHom_posWord_eq_zero_of_two_le_length :
    ∀ {w : List (Fin 1 × ℕ)}, 2 ≤ w.length →
      ∀ {p : Polynomial ℂ}, (∀ n ≥ 2, p.coeff n = 0) →
      zeroCartanWeylHom (posWord 0 (fun _ ↦ 1) w) p = 0
  | [], hw, _, _ => by simp at hw
  | [_], hw, _, _ => by simp at hw
  | (i₁, r₁) :: (i₂, r₂) :: rest, _, p, hp => by
    let q₁ := zeroCartanWeylHom (posWord 0 (fun _ ↦ 1) rest) p
    have hq₁ : ∀ n ≥ 2, q₁.coeff n = 0 := zeroCartanWeylHom_posWord_deg_le_one rest hp
    let q₂ := zeroCartanWeylHom (xPos 0 (fun _ ↦ 1) i₂ r₂) q₁
    have hq₂ : ∀ n ≥ 1, q₂.coeff n = 0 := fun n hn ↦ by
      dsimp only [q₂]
      rw [zeroCartanWeylHom_xPos]
      by_cases hr₂ : r₂ = 0
      · simp only [hr₂, ↓reduceIte, Polynomial.coeff_derivative,
          hq₁ (n + 1) (by omega), zero_mul]
      · simp [hr₂]
    rw [posWord_cons, posWord_cons, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    change zeroCartanWeylHom (xPos 0 (fun _ ↦ 1) i₁ r₁) q₂ = 0
    rw [zeroCartanWeylHom_xPos]
    by_cases hr₁ : r₁ = 0
    · simp only [hr₁, ↓reduceIte]
      ext n
      rw [Polynomial.coeff_derivative, hq₂ (n + 1) (by omega), zero_mul, Polynomial.coeff_zero]
    · simp [hr₁]

/-- Sharpness counterexample (under standard Lean axioms) for `drinfeld_yangian_comul`: on
`A = 0 : Matrix (Fin 1) (Fin 1) ℤ` and `d = fun _ ↦ 1` (where `∀ i, d i ≠ 0` and
`∀ i j, d i * A i j = d j * A j i` hold, and only `A.IsFiniteCartan` fails because
`A 0 0 = 0 ≠ 2`), there exists **no** `ℂ`-algebra homomorphism
`Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d` satisfying Drinfeld's degree-`(0, 1)` formulas
for `xPos A d 0 0` and `hGen A d 0 1`. -/
theorem not_exists_drinfeld_comul_zero_cartan :
    let A : Matrix (Fin 1) (Fin 1) ℤ := 0
    let d : Fin 1 → ℂ := fun _ ↦ 1
    (∀ i, d i ≠ 0) ∧
    (∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) ∧
    ¬ ∃ Δ : Yangian A d →ₐ[ℂ] Yangian A d ⊗[ℂ] Yangian A d,
      Δ (xPos A d 0 0) = xPos A d 0 0 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] xPos A d 0 0 ∧
      Δ (hGen A d 0 1) -
        (hGen A d 0 1 ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] hGen A d 0 1 + hGen A d 0 0 ⊗ₜ[ℂ] hGen A d 0 0 -
          (2 * d 0) • (xNeg A d 0 0 ⊗ₜ[ℂ] xPos A d 0 0)) ∈ nonSimpleRightPosSpan A d 0 := by
  intro A d
  refine ⟨fun _ ↦ one_ne_zero, fun _ _ ↦ rfl, ?_⟩
  rintro ⟨Δ, hxp0, hh1⟩
  let _ : Module (Yangian A d) (Polynomial ℂ) :=
    Module.compHom (Polynomial ℂ) zeroCartanWeylHom.toRingHom
  have _ : IsScalarTower ℂ (Yangian A d) (Polynomial ℂ) :=
    ⟨fun c y p ↦ by
      change zeroCartanWeylHom (c • y) p = c • zeroCartanWeylHom y p
      rw [map_smul, LinearMap.smul_apply]⟩
  let act : Yangian A d ⊗[ℂ] Yangian A d →ₐ[ℂ]
      Module.End ℂ (Polynomial ℂ ⊗[ℂ] Polynomial ℂ) :=
    TauCeti.BialgebraModule.tensorPairAction ℂ (Polynomial ℂ) (Polynomial ℂ)
  have hsmul_eq : ∀ (y : Yangian A d) (p : Polynomial ℂ), y • p = zeroCartanWeylHom y p :=
    fun _ _ ↦ rfl
  have hpos_kill : ∀ {ξ : Fin 1 →₀ ℕ}, ξ ≠ 0 → ξ ≠ Finsupp.single 0 1 →
      ∀ {z : Yangian A d}, z ∈ posWeightSpan A d ξ →
      ∀ {p : Polynomial ℂ}, (∀ n ≥ 2, p.coeff n = 0) → z • p = 0 := by
    intro ξ h0 h1 z hz p hp
    have hξ2 : 2 ≤ ξ 0 := by
      by_contra hlt
      rcases (by omega : ξ 0 = 0 ∨ ξ 0 = 1) with hc0 | hc1
      · exact h0 (Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0]; exact hc0)
      · exact h1 (Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0]; simp [hc1])
    refine Submodule.span_induction (p := fun y _ ↦ y • p = 0)
      ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [add_smul, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [smul_assoc, hx, smul_zero]) hz
    rintro _ ⟨b, _, w, rfl, rfl⟩
    have hlen : 2 ≤ w.length := by
      have hw0 := listWeight_fin1_apply (w.map Prod.fst)
      rw [List.length_map] at hw0
      omega
    rw [mul_smul, hsmul_eq (posWord A d w),
      zeroCartanWeylHom_posWord_eq_zero_of_two_le_length hlen hp, smul_zero]
  have hrem_kill : ∀ (u p : Polynomial ℂ), (∀ n ≥ 2, p.coeff n = 0) →
      act (Δ (hGen A d 0 1) - comulH1Main A d 0) (u ⊗ₜ[ℂ] p) = 0 := fun u p hp ↦ by
    refine Submodule.span_induction
      (p := fun x _ ↦ act x (u ⊗ₜ[ℂ] p) = 0)
      ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) hh1
    rintro _ ⟨y, z, ξ, h0, h1, hz, rfl⟩
    dsimp only [act]
    rw [TauCeti.BialgebraModule.tensorPairAction_tmul, hpos_kill h0 h1 hz hp,
      TensorProduct.tmul_zero]
  have hcomm0 : hGen A d 0 1 * xPos A d 0 0 - xPos A d 0 0 * hGen A d 0 1 = 0 := by
    have hp1 := hGen_succ_comm_xPos (A := A) (d := d) 0 0 0 0
    have hp0 := hGen_zero_comm_xPos (A := A) (d := d) 0 0 1
    have hA00 : A 0 0 = 0 := rfl
    rw [hA00, Int.cast_zero, mul_zero, zero_smul] at hp0
    rw [hp0, hA00, Int.cast_zero, mul_zero, zero_smul, sub_zero] at hp1
    exact hp1
  have hdeg1 : ∀ n ≥ 2, (1 : Polynomial ℂ).coeff n = 0 := fun n hn ↦ by
    simp [Polynomial.coeff_one, show n ≠ 0 by omega]
  have hdegX : ∀ n ≥ 2, (Polynomial.X : Polynomial ℂ).coeff n = 0 := fun n hn ↦ by
    simp [Polynomial.coeff_X, show 1 ≠ n by omega]
  have hE_1X : act (Δ (xPos A d 0 0)) (1 ⊗ₜ[ℂ] Polynomial.X) = 1 ⊗ₜ[ℂ] 1 := by
    rw [hxp0, map_add, LinearMap.add_apply]
    dsimp only [act, A, d]
    rw [TauCeti.BialgebraModule.tensorPairAction_tmul,
      TauCeti.BialgebraModule.tensorPairAction_tmul,
      one_smul, one_smul, hsmul_eq, hsmul_eq]
    simp
  let rem := Δ (hGen A d 0 1) - comulH1Main A d 0
  have hΔH1 : Δ (hGen A d 0 1) = comulH1Main A d 0 + rem := (add_sub_cancel _ _).symm
  have hcomm_act :
      act (comulH1Main A d 0) (1 ⊗ₜ[ℂ] 1) -
        act (Δ (xPos A d 0 0)) (act (comulH1Main A d 0) (1 ⊗ₜ[ℂ] Polynomial.X)) = 0 := by
    have hz : act (Δ (hGen A d 0 1 * xPos A d 0 0 - xPos A d 0 0 * hGen A d 0 1))
        (1 ⊗ₜ[ℂ] Polynomial.X) = 0 := by
      rw [hcomm0, map_zero, map_zero, LinearMap.zero_apply]
    rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
      LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hE_1X, hΔH1, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hrem_kill 1 1 hdeg1, hrem_kill 1 Polynomial.X hdegX, add_zero, add_zero] at hz
    exact hz
  have hH1_11 : act (comulH1Main A d 0) (1 ⊗ₜ[ℂ] 1) = 1 ⊗ₜ[ℂ] 1 := by
    dsimp only [comulH1Main, act, A, d]
    simp [hsmul_eq, one_apply_eq_self]
  have hH1_1X : act (comulH1Main A d 0) (1 ⊗ₜ[ℂ] Polynomial.X) =
      1 ⊗ₜ[ℂ] Polynomial.X - (2 : ℂ) • (Polynomial.X ⊗ₜ[ℂ] 1) := by
    dsimp only [comulH1Main, act, A, d]
    simp [hsmul_eq, one_apply_eq_self, LinearMap.mulLeft_apply]
  have hE_X1 : act (Δ (xPos A d 0 0)) (Polynomial.X ⊗ₜ[ℂ] 1) = 1 ⊗ₜ[ℂ] 1 := by
    rw [hxp0, map_add, LinearMap.add_apply]
    dsimp only [act, A, d]
    rw [TauCeti.BialgebraModule.tensorPairAction_tmul,
      TauCeti.BialgebraModule.tensorPairAction_tmul,
      one_smul, one_smul, hsmul_eq, hsmul_eq]
    simp
  rw [hH1_11, hH1_1X, map_sub, map_smul, hE_1X, hE_X1] at hcomm_act
  have h2_11 : (2 : ℂ) • ((1 : Polynomial ℂ) ⊗ₜ[ℂ] (1 : Polynomial ℂ)) = 0 := by
    calc (2 : ℂ) • ((1 : Polynomial ℂ) ⊗ₜ[ℂ] (1 : Polynomial ℂ))
        = (1 ⊗ₜ[ℂ] 1) - (1 ⊗ₜ[ℂ] 1 - (2 : ℂ) • (1 ⊗ₜ[ℂ] 1)) := by module
      _ = 0 := hcomm_act
  have hmul := congr_arg (Polynomial.constantCoeff ∘ LinearMap.mul' ℂ (Polynomial ℂ)) h2_11
  simp at hmul

end SharpnessCounterexample

end Yangian
