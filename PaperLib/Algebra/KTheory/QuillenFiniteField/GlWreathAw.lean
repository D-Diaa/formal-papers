/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlWreathSlice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.Monoidal.Summand
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential

/-!
# Alexander–Whitney Splitting on `NormBar` and Base Projection Chain Maps

This module proves the two foundational chain-level lemmas for cup products on `P_D` and `P_B`:

1. **Tensor-Complex Differentials & Alexander–Whitney Splitting (`normBarAW_comm`)**:
   Explicit formulas for tensor-product chain differentials on summands and the Alexander–Whitney
   front/back boundary identity on `NormBar k G`.
2. **Base Projection Chain Maps (`normBarPowProjChainMap`, `normBarPowProjChainMap_aug`)**:
   Augmentation-preserving equivariant chain maps `P_B ⟶ res_{pr_i}(P_G)` computing the
   coordinate pullbacks `pr_i^* : H^*(G; k) ⟶ H^*(ZMod ℓ → G; k)`.

## References

* K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. **87**, Springer, 1982, Ch. V.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped BigOperators TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Generic Tensor-Complex Differentials and Alexander–Whitney Splitting on `NormBar` -/

section TensorDiffAndAW

variable {k G : Type} [CommRing k] [Group G]

theorem tensorObj_d_ι_tmul_zero_left (K : ChainComplex (Rep k G) ℕ) (q : ℕ)
    (x : K.X 0) (y : K.X (q + 1)) :
    ((HomologicalComplex.tensorObj K K).d (q + 1) q).hom
        ((ιTensorObj K K 0 (q + 1) (q + 1) (zero_add _)).hom (x ⊗ₜ[k] y)) =
      (ιTensorObj K K 0 q q (zero_add _)).hom (x ⊗ₜ[k] (K.d (q + 1) q).hom y) := by
  have h1 := congrArg (fun φ ↦ φ.hom (x ⊗ₜ[k] y))
    (show ιTensorObj K K 0 (q + 1) (q + 1) (zero_add _) ≫
        (HomologicalComplex.tensorObj K K).d (q + 1) q =
      (K.X 0 ◁ K.d (q + 1) q) ≫ ιTensorObj K K 0 q q (zero_add _) by
      rw [mapBifunctor.d_eq, Preadditive.comp_add,
        ChainComplex.ιTensorObj_D₁_zero, zero_add, ChainComplex.ιTensorObj_D₂_succ,
        pow_zero, one_zsmul])
  simpa [Rep.hom_comp, Rep.hom_whiskerLeft, TensorProduct.map_tmul] using h1

theorem tensorObj_d_ι_tmul_succ_zero (K : ChainComplex (Rep k G) ℕ) (p : ℕ)
    (x : K.X (p + 1)) (y : K.X 0) :
    ((HomologicalComplex.tensorObj K K).d (p + 1) p).hom
        ((ιTensorObj K K (p + 1) 0 (p + 1) (add_zero _)).hom (x ⊗ₜ[k] y)) =
      (ιTensorObj K K p 0 p (add_zero _)).hom ((K.d (p + 1) p).hom x ⊗ₜ[k] y) := by
  have h1 := congrArg (fun φ ↦ φ.hom (x ⊗ₜ[k] y))
    (show ιTensorObj K K (p + 1) 0 (p + 1) (add_zero _) ≫
        (HomologicalComplex.tensorObj K K).d (p + 1) p =
      (K.d (p + 1) p ▷ K.X 0) ≫ ιTensorObj K K p 0 p (add_zero _) by
      rw [mapBifunctor.d_eq, Preadditive.comp_add,
        ChainComplex.ιTensorObj_D₂_zero, add_zero, ChainComplex.ιTensorObj_D₁_succ])
  simpa [Rep.hom_comp, Rep.hom_whiskerRight, TensorProduct.map_tmul] using h1

theorem tensorObj_d_ι_tmul_succ_succ (K : ChainComplex (Rep k G) ℕ) (p q n : ℕ)
    (h : p + 1 + (q + 1) = n + 1) (x : K.X (p + 1)) (y : K.X (q + 1)) :
    ((HomologicalComplex.tensorObj K K).d (n + 1) n).hom
        ((ιTensorObj K K (p + 1) (q + 1) (n + 1) h).hom (x ⊗ₜ[k] y)) =
      (ιTensorObj K K p (q + 1) n (by omega)).hom ((K.d (p + 1) p).hom x ⊗ₜ[k] y) +
        ((-1 : ℤ) ^ (p + 1)) •
          (ιTensorObj K K (p + 1) q n (by omega)).hom (x ⊗ₜ[k] (K.d (q + 1) q).hom y) := by
  have h1 := congrArg (fun φ ↦ φ.hom (x ⊗ₜ[k] y))
    (show ιTensorObj K K (p + 1) (q + 1) (n + 1) h ≫
        (HomologicalComplex.tensorObj K K).d (n + 1) n =
      (K.d (p + 1) p ▷ K.X (q + 1)) ≫ ιTensorObj K K p (q + 1) n (by omega) +
        ((-1 : ℤ) ^ (p + 1)) •
          ((K.X (p + 1) ◁ K.d (q + 1) q) ≫ ιTensorObj K K (p + 1) q n (by omega)) by
      rw [mapBifunctor.d_eq, Preadditive.comp_add,
        ChainComplex.ιTensorObj_D₁_succ, ChainComplex.ιTensorObj_D₂_succ])
  change ((HomologicalComplex.tensorObj K K).d (n + 1) n).hom
      ((ιTensorObj K K (p + 1) (q + 1) (n + 1) h).hom (x ⊗ₜ[k] y)) =
    ((K.d (p + 1) p ▷ K.X (q + 1)) ≫ ιTensorObj K K p (q + 1) n (by omega)).hom (x ⊗ₜ[k] y) +
      ((-1 : ℤ) ^ (p + 1)) •
        ((K.X (p + 1) ◁ K.d (q + 1) q) ≫ ιTensorObj K K (p + 1) q n (by omega)).hom
          (x ⊗ₜ[k] y) at h1
  simpa [Rep.hom_comp, Rep.hom_whiskerLeft, Rep.hom_whiskerRight,
    TensorProduct.map_tmul] using h1

/-- Front `p`-simplex `(x_0, …, x_p)` of a non-degenerate `n`-tuple `x`. -/
@[expose] def frontNonDeg {n : ℕ} (p : Fin (n + 1)) (x : NonDegTuple G n) : NonDegTuple G p.val :=
  ⟨fun j ↦ x.1 ⟨j.val, by have := p.isLt; have := j.isLt; omega⟩, fun i h ↦
    x.2 ⟨i.val, by have := p.isLt; have := i.isLt; omega⟩ h⟩

/-- Back `(n - p)`-simplex `(x_p, …, x_n)` of a non-degenerate `n`-tuple `x`. -/
@[expose]
def backNonDeg {n : ℕ} (p : Fin (n + 1)) (x : NonDegTuple G n) : NonDegTuple G (n - p.val) :=
  ⟨fun j ↦ x.1 ⟨p.val + j.val, by have := p.isLt; have := j.isLt; omega⟩, fun i h ↦
    x.2 ⟨p.val + i.val, by have := p.isLt; have := i.isLt; omega⟩
      (by simpa [Nat.add_assoc] using h)⟩

@[simp] theorem frontNonDeg_mulLeft {n : ℕ} (g : G) (p : Fin (n + 1)) (x : NonDegTuple G n) :
    frontNonDeg p (x.mulLeft g) = (frontNonDeg p x).mulLeft g := rfl

@[simp] theorem backNonDeg_mulLeft {n : ℕ} (g : G) (p : Fin (n + 1)) (x : NonDegTuple G n) :
    backNonDeg p (x.mulLeft g) = (backNonDeg p x).mulLeft g := rfl

omit [Group G] in
/-- Purely algebraic Alexander–Whitney boundary identity for `NormBar k G`: for any bilinear
collection of maps `B p q : NonDegTuple G p → NonDegTuple G q → M` into a `k`-module `M`,
applying `B` to the front/back split of `∂ x` equals applying `B` to `(∂ front) ⊗ back +
(-1)^p front ⊗ (∂ back)`! -/
theorem normBarAW_comm {M : Type} [AddCommGroup M] [Module k M] (n : ℕ)
    (x : NonDegTuple G (n + 1))
    (B : ∀ (p q : ℕ), p + q = n → NonDegTuple G p → NonDegTuple G q → M) :
    ((NormBar k G).diff n x).sum (fun y c ↦ c • ∑ p : Fin (n + 1),
        B p.val (n - p.val) (by have := p.isLt; omega) (frontNonDeg p y) (backNonDeg p y)) =
    ∑ p : Fin (n + 2),
      ((if hp : 0 < p.val then
        ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
          fun y c ↦ c • B (p.val - 1) (n + 1 - p.val) (by have := p.isLt; omega) y (backNonDeg p x)
      else 0) +
      (if hq : 0 < n + 1 - p.val then
        ((-1 : ℤ) ^ p.val) •
          ((NormBar k G).diff (n + 1 - p.val - 1)
            ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
            fun z c ↦ c • B p.val (n + 1 - p.val - 1) (by have := p.isLt; omega)
              (frontNonDeg p x) z
      else 0)) := by
  classical
  -- Extend `B` to possibly degenerate tuples by sending degenerate pairs to `0`
  let Bext (p q : ℕ) (hpq : p + q = n) (u : Fin (p + 1) → G) (v : Fin (q + 1) → G) : M :=
    if hu : IsNonDeg u then if hv : IsNonDeg v then B p q hpq ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  let backSucc (p : Fin (n + 1)) : NonDegTuple G (n - p.val) :=
    (by simp only [Fin.val_succ]; have := p.isLt; omega : n + 1 - p.succ.val = n - p.val) ▸
      backNonDeg p.succ x
  let backCast (p : Fin (n + 1)) : NonDegTuple G (n - p.val + 1) :=
    (by simp only [Fin.val_castSucc]; have := p.isLt; omega :
      n + 1 - p.castSucc.val = n - p.val + 1) ▸ backNonDeg p.castSucc x
  have hcast_nd : ∀ (m₁ m₂ : ℕ) (h12 : m₁ = m₂) (w : NonDegTuple G m₁) (s : Fin (m₂ + 1)),
      (h12 ▸ w : NonDegTuple G m₂).1 s = w.1 ⟨s.val, by omega⟩ := by
    rintro _ _ rfl _ _; rfl
  have hLHS : ((NormBar k G).diff n x).sum (fun y c ↦ c • ∑ p : Fin (n + 1),
        B p.val (n - p.val) (by have := p.isLt; omega) (frontNonDeg p y) (backNonDeg p y)) =
      ∑ j : Fin (n + 2), ∑ p : Fin (n + 1),
        ((-1 : ℤ) ^ j.val) •
          if hnd : IsNonDeg (x.1 ∘ j.succAbove) then
            B p.val (n - p.val) (by have := p.isLt; omega)
              (frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
              (backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
          else 0 := by
    have hlin : ∀ u : NonDegTuple G n →₀ k,
        u.sum (fun y c ↦ c • ∑ p : Fin (n + 1),
          B p.val (n - p.val) (by have := p.isLt; omega) (frontNonDeg p y) (backNonDeg p y)) =
        (Finsupp.linearCombination k fun y ↦ ∑ p : Fin (n + 1),
          B p.val (n - p.val) (by have := p.isLt; omega) (frontNonDeg p y) (backNonDeg p y)) u :=
      fun _ ↦ rfl
    rw [hlin]
    change (Finsupp.linearCombination k _) (∑ j : Fin (n + 2), ((-1 : ℤ) ^ j.val) •
      if h : IsNonDeg (x.1 ∘ j.succAbove) then
        Finsupp.single (⟨x.1 ∘ j.succAbove, h⟩ : NonDegTuple G n) (1 : k) else 0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]
    by_cases hnd : IsNonDeg (x.1 ∘ j.succAbove)
    · rw [dite_eq_left hnd, Finsupp.linearCombination_single, one_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [dite_eq_left hnd]
    · rw [dite_eq_right hnd, map_zero, smul_zero]
      symm; refine Finset.sum_eq_zero fun p _ ↦ by rw [dite_eq_right hnd, smul_zero]
  rw [hLHS]
  -- Split LHS double sum into `j.val ≤ p.val` (front faces) and `p.val < j.val` (back faces)
  have hsplit_L : (∑ j : Fin (n + 2), ∑ p : Fin (n + 1),
        ((-1 : ℤ) ^ j.val) •
          if hnd : IsNonDeg (x.1 ∘ j.succAbove) then
            B p.val (n - p.val) (by have := p.isLt; omega)
              (frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
              (backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
          else 0) =
      (∑ p : Fin (n + 1), ∑ j : Fin (p.val + 1),
        ((-1 : ℤ) ^ j.val) •
          Bext p.val (n - p.val) (by have := p.isLt; omega)
            ((frontNonDeg p.succ x).1 ∘ j.castSucc.succAbove) (backSucc p).1) +
      (∑ p : Fin (n + 1), ∑ l : Fin (n - p.val + 1),
        ((-1 : ℤ) ^ (p.val + l.val + 1)) •
          Bext p.val (n - p.val) (by have := p.isLt; omega)
            (frontNonDeg p.castSucc x).1 ((backCast p).1 ∘ l.succ.succAbove)) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpart : (∑ j : Fin (n + 2),
          ((-1 : ℤ) ^ j.val) •
            if hnd : IsNonDeg (x.1 ∘ j.succAbove) then
              B p.val (n - p.val) (by have := p.isLt; omega)
                (frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
                (backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
            else 0) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ j.val ≤ p.val),
          ((-1 : ℤ) ^ j.val) •
            if hnd : IsNonDeg (x.1 ∘ j.succAbove) then
              B p.val (n - p.val) (by have := p.isLt; omega)
                (frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
                (backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
            else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ ¬ j.val ≤ p.val),
          ((-1 : ℤ) ^ j.val) •
            if hnd : IsNonDeg (x.1 ∘ j.succAbove) then
              B p.val (n - p.val) (by have := p.isLt; omega)
                (frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
                (backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩)
            else 0) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hpart]
    congr 1
    · refine Finset.sum_bij
        (fun j hj ↦ (⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (p.val + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
        (fun j _ ↦ ⟨⟨j.val, by have := j.isLt; have := p.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.isLt⟩,
          Fin.ext rfl⟩)
        fun j hj ↦ ?_
      have hle : j.val ≤ p.val := (Finset.mem_filter.mp hj).2
      congr 1
      have hf_eq : (fun t : Fin (p.val + 1) ↦
          (x.1 ∘ j.succAbove) ⟨t.val, by have := p.isLt; have := t.isLt; omega⟩) =
          (frontNonDeg p.succ x).1 ∘ (⟨j.val, by omega⟩ : Fin (p.val + 1)).castSucc.succAbove := by
        funext t
        exact congrArg x.1 (Fin.ext (by
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;>
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at * <;> omega))
      have hb_eq : (fun t : Fin (n - p.val + 1) ↦
          (x.1 ∘ j.succAbove) ⟨p.val + t.val, by have := p.isLt; have := t.isLt; omega⟩) =
          (backSucc p).1 := by
        funext t
        dsimp only [backSucc]
        rw [hcast_nd]
        exact congrArg x.1 (Fin.ext (by
          simp only [Fin.succAbove]
          rw [ite_eq_right (by rw [Fin.lt_def]; simp; omega)]; simp; omega))
      have hnd_iff : IsNonDeg (x.1 ∘ j.succAbove) ↔
          IsNonDeg ((frontNonDeg p.succ x).1 ∘
            (⟨j.val, by omega⟩ : Fin (p.val + 1)).castSucc.succAbove) := by
        constructor
        · intro h; rw [← hf_eq]
          exact fun i heq ↦ h ⟨i.val, by have := p.isLt; have := i.isLt; omega⟩ heq
        · intro h i heq
          by_cases hil : i.val < p.val
          · have h1 := h ⟨i.val, hil⟩
            rw [← hf_eq] at h1; exact h1 heq
          · have hjlt : j.val < i.val + 1 := by omega
            have h1 : j.succAbove i.castSucc = i.castSucc.succ := by
              apply Fin.ext; simp only [Fin.succAbove]
              rw [ite_eq_right (by rw [Fin.lt_def]; simp; omega)]
            have h2 : j.succAbove i.succ = i.succ.succ := by
              apply Fin.ext; simp only [Fin.succAbove]
              rw [ite_eq_right (by rw [Fin.lt_def]; simp; omega)]
            change x.1 (j.succAbove i.castSucc) = x.1 (j.succAbove i.succ) at heq
            rw [h1, h2] at heq
            exact x.2 i.succ heq
      dsimp only [Bext]
      have hnd_b : IsNonDeg (backSucc p).1 := (backSucc p).2
      by_cases hnd : IsNonDeg (x.1 ∘ j.succAbove)
      · rw [dite_eq_left hnd, dite_eq_left (hnd_iff.mp hnd), dite_eq_left hnd_b]
        have hf_sub : frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩ =
            ⟨(frontNonDeg p.succ x).1 ∘ (⟨j.val, by omega⟩ : Fin (p.val + 1)).castSucc.succAbove,
              hnd_iff.mp hnd⟩ := Subtype.ext hf_eq
        have hb_sub : backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩ = backSucc p :=
          Subtype.ext hb_eq
        rw [hf_sub, hb_sub]
      · rw [dite_eq_right hnd, dite_eq_right (mt hnd_iff.mpr hnd)]
    · refine Finset.sum_bij
        (fun j hj ↦ (⟨j.val - p.val - 1, by
          have := j.isLt; have := p.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩ :
          Fin (n - p.val + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val heq; simp only at hv; omega))
        (fun l _ ↦ ⟨⟨p.val + l.val + 1, by have := l.isLt; have := p.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Fin.ext (by simp; omega)⟩)
        fun j hj ↦ ?_
      have hgt : p.val < j.val := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hexp : j.val = p.val + (j.val - p.val - 1) + 1 := by omega
      rw [← hexp]; congr 1
      have hf_eq : (fun t : Fin (p.val + 1) ↦
          (x.1 ∘ j.succAbove) ⟨t.val, by have := p.isLt; have := t.isLt; omega⟩) =
          (frontNonDeg p.castSucc x).1 := by
        funext t
        exact congrArg x.1 (Fin.ext (by
          simp only [Fin.succAbove]
          rw [ite_eq_left (by rw [Fin.lt_def]; simp; omega)]; rfl))
      have hb_eq : (fun t : Fin (n - p.val + 1) ↦
          (x.1 ∘ j.succAbove) ⟨p.val + t.val, by have := p.isLt; have := t.isLt; omega⟩) =
          (backCast p).1 ∘
            (⟨j.val - p.val - 1, by have := j.isLt; have := p.isLt; omega⟩ :
              Fin (n - p.val + 1)).succ.succAbove := by
        funext t
        dsimp only [Function.comp_apply, backCast]
        rw [hcast_nd]
        exact congrArg x.1 (Fin.ext (by
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;>
            simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at * <;> omega))
      have hnd_iff : IsNonDeg (x.1 ∘ j.succAbove) ↔
          IsNonDeg ((backCast p).1 ∘
            (⟨j.val - p.val - 1, by have := j.isLt; have := p.isLt; omega⟩ :
              Fin (n - p.val + 1)).succ.succAbove) := by
        constructor
        · intro h; rw [← hb_eq]
          exact fun i heq ↦
            h ⟨p.val + i.val, by have := p.isLt; have := i.isLt; omega⟩
              (by simpa [Nat.add_assoc] using heq)
        · intro h i heq
          by_cases hil : i.val < p.val
          · have h1 : j.succAbove i.castSucc = i.castSucc.castSucc := by
              apply Fin.ext; simp only [Fin.succAbove]
              rw [ite_eq_left (by rw [Fin.lt_def]; simp; omega)]
            have h2 : j.succAbove i.succ = i.succ.castSucc := by
              apply Fin.ext; simp only [Fin.succAbove]
              rw [ite_eq_left (by rw [Fin.lt_def]; simp; omega)]
            change x.1 (j.succAbove i.castSucc) = x.1 (j.succAbove i.succ) at heq
            rw [h1, h2] at heq; exact x.2 i.castSucc heq
          · have h1 := h ⟨i.val - p.val, by have := i.isLt; omega⟩
            rw [← hb_eq] at h1
            have hi_eq : p.val + (i.val - p.val) = i.val := by omega
            have hi_eq' : p.val + (i.val - p.val + 1) = i.val + 1 := by omega
            apply h1
            change x.1 (j.succAbove ⟨p.val + (i.val - p.val), _⟩) =
              x.1 (j.succAbove ⟨p.val + (i.val - p.val + 1), _⟩)
            have ha : (⟨p.val + (i.val - p.val), by have := i.isLt; omega⟩ :
                Fin (n + 1)) = i.castSucc := Fin.ext hi_eq
            have hb : (⟨p.val + (i.val - p.val + 1), by have := i.isLt; omega⟩ :
                Fin (n + 1)) = i.succ := Fin.ext hi_eq'
            rw [ha, hb]; exact heq
      dsimp only [Bext]
      have hnd_f : IsNonDeg (frontNonDeg p.castSucc x).1 := (frontNonDeg p.castSucc x).2
      rw [dite_eq_left hnd_f]
      by_cases hnd : IsNonDeg (x.1 ∘ j.succAbove)
      · rw [dite_eq_left hnd, dite_eq_left (hnd_iff.mp hnd)]
        have hf_sub : frontNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩ = frontNonDeg p.castSucc x :=
          Subtype.ext hf_eq
        have hb_sub : backNonDeg p ⟨x.1 ∘ j.succAbove, hnd⟩ =
            ⟨(backCast p).1 ∘
              (⟨j.val - p.val - 1, by have := j.isLt; have := p.isLt; omega⟩ :
                Fin (n - p.val + 1)).succ.succAbove,
              hnd_iff.mp hnd⟩ := Subtype.ext hb_eq
        rw [hf_sub, hb_sub]; rfl
      · rw [dite_eq_right hnd, dite_eq_right (mt hnd_iff.mpr hnd)]
  rw [hsplit_L]
  -- Expand RHS into front part + back part and cancel the telescoping middle terms!
  rw [Finset.sum_add_distrib]
  -- Front part: drop `p = 0`, split `j : Fin (p + 2)` into `j.castSucc` (main) and `Fin.last` (Mid)
  let Mid (p : Fin (n + 1)) : M :=
    ((-1 : ℤ) ^ (p.val + 1)) •
      B p.val (n - p.val) (by have := p.isLt; omega)
        (frontNonDeg p.castSucc x) (backSucc p)
  have hR_front : (∑ p : Fin (n + 2),
        if hp : 0 < p.val then
          ((NormBar k G).diff (p.val - 1) ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p x)).sum
            fun y c ↦ c • B (p.val - 1) (n + 1 - p.val) (by have := p.isLt; omega)
              y (backNonDeg p x)
        else 0) =
      (∑ p : Fin (n + 1), ∑ j : Fin (p.val + 1),
        ((-1 : ℤ) ^ j.val) •
          Bext p.val (n - p.val) (by have := p.isLt; omega)
            ((frontNonDeg p.succ x).1 ∘ j.castSucc.succAbove) (backSucc p).1) +
      ∑ p : Fin (n + 1), Mid p := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp : 0 < p.succ.val := by simp
    rw [dite_eq_left hp]
    have hback_rw : ∀ (q : ℕ) (hq : q = n - p.val) (b : NonDegTuple G q)
        (y : NonDegTuple G p.val),
        B p.val q (by omega) y b = B p.val (n - p.val) (by have := p.isLt; omega) y (hq ▸ b) := by
      rintro _ rfl _ _; rfl
    have hsum_eq : (((NormBar k G).diff (p.succ.val - 1)
          ((Nat.sub_add_cancel hp).symm ▸ frontNonDeg p.succ x)).sum
          fun y c ↦ c • B (p.succ.val - 1) (n + 1 - p.succ.val)
            (by have := p.succ.isLt; omega) y (backNonDeg p.succ x)) =
        ((NormBar k G).diff p.val (frontNonDeg p.succ x)).sum
          fun y c ↦ c • B p.val (n - p.val) (by have := p.isLt; omega) y (backSucc p) := by
      refine Finsupp.sum_congr fun y _ ↦ congrArg (_ • ·) ?_
      exact hback_rw (n + 1 - p.succ.val) (by simp only [Fin.val_succ]; have := p.isLt; omega)
        (backNonDeg p.succ x) y
    rw [hsum_eq]
    have hlin : ∀ u : NonDegTuple G p.val →₀ k,
        u.sum (fun y c ↦ c • B p.val (n - p.val) (by have := p.isLt; omega) y (backSucc p)) =
        (Finsupp.linearCombination k fun y ↦
          B p.val (n - p.val) (by have := p.isLt; omega) y (backSucc p)) u :=
      fun _ ↦ rfl
    rw [hlin]
    change (Finsupp.linearCombination k _) (∑ j : Fin (p.val + 2), ((-1 : ℤ) ^ j.val) •
      if h : IsNonDeg ((frontNonDeg p.succ x).1 ∘ j.succAbove) then
        Finsupp.single (⟨(frontNonDeg p.succ x).1 ∘ j.succAbove, h⟩ : NonDegTuple G p.val) (1 : k)
      else 0) = _
    rw [map_sum, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul]; congr 1
      dsimp only [Bext]
      have hnd_b : IsNonDeg (backSucc p).1 := (backSucc p).2
      by_cases h : IsNonDeg ((frontNonDeg p.succ x).1 ∘ j.castSucc.succAbove)
      · rw [dite_eq_left h, dite_eq_left h, dite_eq_left hnd_b, Finsupp.linearCombination_single,
          one_smul]
      · rw [dite_eq_right h, dite_eq_right h, map_zero]
    · rw [map_zsmul]
      have hlast : (frontNonDeg p.succ x).1 ∘ (Fin.last (p.val + 1)).succAbove =
          (frontNonDeg p.castSucc x).1 := by
        funext t; exact congrArg x.1 (Fin.ext (by simp [Fin.succAbove_last]))
      have hnd_l : IsNonDeg ((frontNonDeg p.succ x).1 ∘ (Fin.last (p.val + 1)).succAbove) := by
        rw [hlast]; exact (frontNonDeg p.castSucc x).2
      rw [dite_eq_left hnd_l, Finsupp.linearCombination_single, one_smul]
      dsimp only [Mid]; congr 1
      have hsub : (⟨(frontNonDeg p.succ x).1 ∘ (Fin.last (p.val + 1)).succAbove, hnd_l⟩ :
          NonDegTuple G p.val) = frontNonDeg p.castSucc x := Subtype.ext hlast
      rw [hsub]
  -- Back part: drop `p = Fin.last (n + 1)`, split `l` into `0` (`-Mid`) and `l.succ` (main)
  have hR_back : (∑ p : Fin (n + 2),
        if hq : 0 < n + 1 - p.val then
          ((-1 : ℤ) ^ p.val) •
            ((NormBar k G).diff (n + 1 - p.val - 1)
              ((Nat.sub_add_cancel hq).symm ▸ backNonDeg p x)).sum
              fun z c ↦ c • B p.val (n + 1 - p.val - 1) (by have := p.isLt; omega)
                (frontNonDeg p x) z
        else 0) =
      (∑ p : Fin (n + 1), -Mid p) +
      ∑ p : Fin (n + 1), ∑ l : Fin (n - p.val + 1),
        ((-1 : ℤ) ^ (p.val + l.val + 1)) •
          Bext p.val (n - p.val) (by have := p.isLt; omega)
            (frontNonDeg p.castSucc x).1 ((backCast p).1 ∘ l.succ.succAbove) := by
    rw [Fin.sum_univ_castSucc]
    have hlast0 : ¬ 0 < n + 1 - (Fin.last (n + 1)).val := by simp
    rw [dite_eq_right hlast0, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hq : 0 < n + 1 - p.castSucc.val := by simp only [Fin.val_castSucc]; have := p.isLt; omega
    rw [dite_eq_left hq]
    have hstep : ∀ (q : ℕ) (hq : p.val + q = n) (b : NonDegTuple G (q + 1)),
        ((-1 : ℤ) ^ p.val) •
          ((NormBar k G).diff q b).sum (fun z c ↦ c • B p.val q hq
            (frontNonDeg p.castSucc x) z) =
        ((-1 : ℤ) ^ p.val) •
          B p.val q hq (frontNonDeg p.castSucc x)
            ⟨b.1 ∘ (0 : Fin (q + 2)).succAbove, fun i ↦ b.2 i.succ⟩ +
        ∑ l : Fin (q + 1), ((-1 : ℤ) ^ (p.val + l.val + 1)) •
          Bext p.val q hq (frontNonDeg p.castSucc x).1 (b.1 ∘ l.succ.succAbove) := by
      intro q hq b
      have hlin : ∀ u : NonDegTuple G q →₀ k,
          u.sum (fun z c ↦ c • B p.val q hq (frontNonDeg p.castSucc x) z) =
          (Finsupp.linearCombination k fun z ↦
            B p.val q hq (frontNonDeg p.castSucc x) z) u :=
        fun _ ↦ rfl
      rw [hlin]
      change ((-1 : ℤ) ^ p.val) • (Finsupp.linearCombination k _)
        (∑ l : Fin (q + 2), ((-1 : ℤ) ^ l.val) •
          if h : IsNonDeg (b.1 ∘ l.succAbove) then
            Finsupp.single (⟨b.1 ∘ l.succAbove, h⟩ : NonDegTuple G q) (1 : k) else 0) = _
      rw [map_sum, Fin.sum_univ_succ, smul_add]
      congr 1
      · rw [map_zsmul, Fin.val_zero, pow_zero, one_zsmul]
        have hnd0 : IsNonDeg (b.1 ∘ (0 : Fin (q + 2)).succAbove) := fun i ↦ b.2 i.succ
        rw [dite_eq_left hnd0, Finsupp.linearCombination_single, one_smul]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_zsmul, ← mul_zsmul, ← pow_add,
          show p.val + l.succ.val = p.val + l.val + 1 by simp; omega]
        congr 1
        dsimp only [Bext]
        rw [dite_eq_left (frontNonDeg p.castSucc x).2]
        by_cases h : IsNonDeg (b.1 ∘ l.succ.succAbove)
        · rw [dite_eq_left h, dite_eq_left h, Finsupp.linearCombination_single, one_smul]; rfl
        · rw [dite_eq_right h, dite_eq_right h, map_zero]
    have hcast : ∀ (q : ℕ) (hq1 : n + 1 - p.castSucc.val = q + 1) (hq2 : n - p.val = q),
        ((-1 : ℤ) ^ p.val) •
          ((NormBar k G).diff q (hq1 ▸ backNonDeg p.castSucc x)).sum
            (fun z c ↦ c • B p.val q (by omega) (frontNonDeg p.castSucc x) z) =
        -Mid p + ∑ l : Fin (n - p.val + 1),
          ((-1 : ℤ) ^ (p.val + l.val + 1)) •
            Bext p.val (n - p.val) (by have := p.isLt; omega)
              (frontNonDeg p.castSucc x).1 ((backCast p).1 ∘ l.succ.succAbove) := by
      rintro _ hq1 rfl
      rw [hstep (n - p.val) (by have := p.isLt; omega) (hq1 ▸ backNonDeg p.castSucc x)]
      congr 1
      dsimp only [Mid]
      rw [pow_succ, mul_neg_one, neg_zsmul, neg_neg]
      congr 2
      apply Subtype.ext; funext t
      dsimp only [backSucc]
      change (hq1 ▸ backNonDeg p.castSucc x : NonDegTuple G (n - p.val + 1)).1 t.succ = _
      rw [hcast_nd _ _ hq1, hcast_nd]
      exact congrArg x.1 (Fin.ext (by simp; omega))
    exact hcast (n + 1 - p.castSucc.val - 1) (by omega)
      (by simp only [Fin.val_castSucc]; have := p.isLt; omega)
  rw [hR_front, hR_back, Finset.sum_neg_distrib]
  abel

end TensorDiffAndAW

/-! ### 2. Base Projection Chain Maps `P_B ⟶ res_{pr_i}(P_G)` -/

section BasePowCup

variable (k : Type) [CommRing k]

/-- Basis-element value of the coordinate projection `((NormBar k G).pow ℓ)_n → (NormBar k G)_n`. -/
abbrev normBarPowProjBase (G : Type) (ℓ : ℕ) [NeZero ℓ] (i : ZMod ℓ) (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ n) : NonDegTuple G n →₀ k :=
  if h : ∀ j : ZMod ℓ, j ≠ i → (x.val j).1 = 0 then
    Finsupp.single ((by
      have hsum := x.sum_deg
      rw [Finset.sum_eq_single i (fun j _ hj ↦ h j hj)
        (fun h' ↦ absurd (Finset.mem_univ _) h')] at hsum
      exact hsum : (x.val i).1 = n) ▸ (x.val i).2) (1 : k)
  else 0

/-- Underlying `k`-linear coordinate projection `((NormBar k G).pow ℓ)_n →ₗ (NormBar k G)_n`. -/
abbrev normBarPowProjLin (G : Type) (ℓ : ℕ) [NeZero ℓ] (i : ZMod ℓ) (n : ℕ) :
    (PowCell (NonDegTuple G) ℓ n →₀ k) →ₗ[k] (NonDegTuple G n →₀ k) :=
  Finsupp.linearCombination k (normBarPowProjBase k G ℓ i n)

theorem normBarPowProjBase_eq (G : Type) (ℓ : ℕ) [NeZero ℓ] (i : ZMod ℓ) (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ n) :
    normBarPowProjBase k G ℓ i n x =
      if h : ∀ j : ZMod ℓ, j ≠ i → (x.val j).1 = 0 then
        Finsupp.single ((by
          have hsum := x.sum_deg
          rw [Finset.sum_eq_single i (fun j _ hj ↦ h j hj)
            (fun h' ↦ absurd (Finset.mem_univ _) h')] at hsum
          exact hsum : (x.val i).1 = n) ▸ (x.val i).2) (1 : k)
      else 0 := rfl

theorem normBarPowProjLin_single (G : Type) (ℓ : ℕ) [NeZero ℓ] (i : ZMod ℓ) (n : ℕ)
    (x : PowCell (NonDegTuple G) ℓ n) (c : k) :
    normBarPowProjLin k G ℓ i n (Finsupp.single x c) = c • normBarPowProjBase k G ℓ i n x :=
  Finsupp.linearCombination_single k c x

/-- Augmentation-preserving chain map `P_B ⟶ res_{pr_i}(P_G)` computing coordinate projection
`pr_i^* : H^*(G; k) ⟶ H^*(ZMod ℓ → G; k)`. -/
@[expose] def normBarPowProjChainMap (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (i : ZMod ℓ) :
    (normBarPowResolution k G ℓ).complex ⟶
      ((Rep.resFunctor (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i)).mapHomologicalComplex _).obj
        (normBarResolution k G).complex where
  f n := Rep.ofHom
    ⟨normBarPowProjLin k G ℓ i n,
      fun b ↦ Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by
        change normBarPowProjLin k G ℓ i n (powMulBaseLin k G ℓ b n (Finsupp.single x 1)) =
          (normBarMulLeftHom k G (b i)).toLin n (normBarPowProjLin k G ℓ i n (Finsupp.single x 1))
        rw [powMulBaseLin_single, normBarPowProjLin, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul]
        unfold normBarPowProjBase
        by_cases h : ∀ j : ZMod ℓ, j ≠ i → (x.val j).1 = 0
        · have h' : ∀ j : ZMod ℓ, j ≠ i → ((x.mulBase b).val j).1 = 0 := h
          rw [dite_eq_left h', dite_eq_left h, BasisHom.toLin_single, one_smul]
          congr 1
          have hcast : ∀ (m : ℕ) (hm : m = n) (y : NonDegTuple G m),
              (hm ▸ y.mulLeft (b i) : NonDegTuple G n) = (hm ▸ y).mulLeft (b i) := by
            rintro _ rfl _; rfl
          exact hcast _ _ (x.val i).2
        · have h' : ¬ ∀ j : ZMod ℓ, j ≠ i → ((x.mulBase b).val j).1 = 0 := h
          rw [dite_eq_right h', dite_eq_right h, map_zero]⟩
  comm' m n hmn := by
    obtain rfl : n + 1 = m := hmn
    rw [Functor.mapHomologicalComplex_obj_d, normBarPowResolution_d, normBarResolution_d]
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    symm
    change normBarPowProjLin k G ℓ i n (((NormBar k G).pow ℓ).diffLin n (Finsupp.single x 1)) =
      (NormBar k G).diffLin n (normBarPowProjLin k G ℓ i (n + 1) (Finsupp.single x 1))
    rw [BasisComplex.diffLin_single, one_smul, normBarPowProjLin,
      Finsupp.linearCombination_single, one_smul]
    change (Finsupp.linearCombination k _) (BasisComplex.powDiff (NormBar k G) ℓ n x) = _
    simp_rw [BasisComplex.powDiff_eq]
    rw [map_sum]
    by_cases h : ∀ j : ZMod ℓ, j ≠ i → (x.val j).1 = 0
    · unfold normBarPowProjBase; rw [dite_eq_left h, BasisComplex.diffLin_single, one_smul]
      have hdeg_i : (x.val i).1 = n + 1 := by
        have hsum := x.sum_deg
        rw [Finset.sum_eq_single i (fun j _ hj ↦ h j hj)
          (fun h' ↦ absurd (Finset.mem_univ _) h')] at hsum
        exact hsum
      rw [Finset.sum_eq_single i]
      · have hpre : prefixDegSum x.deg i = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hlt
            · exact h j (fun heq ↦ by subst heq; omega)
            · rfl
        rw [dite_eq_left (by omega : 0 < (x.val i).1), map_zsmul, hpre, pow_zero, one_zsmul,
          linearCombination_powReplace]
        have hstep : ∀ (d : ℕ) (hd : d = n + 1) (hpos : 0 < d) (y : NonDegTuple G d),
            ((NormBar k G).diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ y)).sum (fun z c ↦ c •
              Finsupp.single ((by omega : d - 1 = n) ▸ z) (1 : k)) =
            (NormBar k G).diff n (hd ▸ y) := by
          rintro _ rfl _ y
          rw [Finsupp.sum]
          have h1 : ∀ z ∈ ((NormBar k G).diff n y).support,
              ((NormBar k G).diff n y) z • Finsupp.single z (1 : k) =
                Finsupp.single z (((NormBar k G).diff n y) z) := fun z _ ↦ by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          change (∑ z ∈ ((NormBar k G).diff n y).support,
            ((NormBar k G).diff n y) z • Finsupp.single z (1 : k)) = _
          rw [Finset.sum_congr rfl h1]
          exact Finsupp.sum_single ((NormBar k G).diff n y)
        rw [← hstep (x.val i).1 hdeg_i (by omega) (x.val i).2]
        refine Finsupp.sum_congr fun z c ↦ ?_
        congr 1
        have hsum_upd : ∑ j : ZMod ℓ,
            (Function.update x.val i ⟨(x.val i).1 - 1, z⟩ j).1 = n := by
          have h1 := sum_update_deg_sub_one x i (by omega)
          have heq : (∑ j : ZMod ℓ, (Function.update x.val i ⟨(x.val i).1 - 1, z⟩ j).1) =
              ∑ j : ZMod ℓ, Function.update x.deg i ((x.val i).1 - 1) j :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj, PowCell.deg_apply]
          exact heq.trans h1
        have hall : ∀ j : ZMod ℓ, j ≠ i →
            ((x.update i ⟨(x.val i).1 - 1, z⟩ hsum_upd).val j).1 = 0 :=
          fun j hj ↦ by simp [PowCell.update_val, hj, h j hj]
        rw [dite_eq_left hall]
        congr 1
        have hu : (x.update i ⟨(x.val i).1 - 1, z⟩ hsum_upd).val i = ⟨(x.val i).1 - 1, z⟩ :=
          Function.update_self i _ x.val
        have hc : ∀ (p₁ p₂ : (r : ℕ) × NonDegTuple G r), p₁ = p₂ →
            ∀ (h1 : p₁.1 = n) (h2 : p₂.1 = n), (h1 ▸ p₁.2 : NonDegTuple G n) = h2 ▸ p₂.2 := by
          rintro _ _ rfl _ _; rfl
        exact hc _ _ hu _ (by change (x.val i).1 - 1 = n; omega)
      · intro j _ hji
        have hj0 : ¬ 0 < (x.val j).1 := by rw [h j hji]; exact lt_irrefl 0
        rw [dite_eq_right hj0, map_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · unfold normBarPowProjBase; rw [dite_eq_right h, map_zero]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : 0 < (x.val r).1
      · rw [dite_eq_left hr, map_zsmul, linearCombination_powReplace]
        have hsum_upd : ∀ z : NonDegTuple G ((x.val r).1 - 1),
            ∑ j : ZMod ℓ, (Function.update x.val r ⟨(x.val r).1 - 1, z⟩ j).1 = n := fun z ↦ by
          have h1 := sum_update_deg_sub_one x r hr
          have heq : (∑ j : ZMod ℓ, (Function.update x.val r ⟨(x.val r).1 - 1, z⟩ j).1) =
              ∑ j : ZMod ℓ, Function.update x.deg r ((x.val r).1 - 1) j :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : j = r
              · subst hj; simp
              · simp [hj, PowCell.deg_apply]
          exact heq.trans h1
        suffices hz : ((NormBar k G).diff ((x.val r).1 - 1)
            ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum
            (fun z c ↦ c • normBarPowProjBase k G ℓ i n
              (x.update r ⟨(x.val r).1 - 1, z⟩ (hsum_upd z))) = 0 by rw [hz, smul_zero]
        by_cases hcond : r ≠ i ∧ (x.val r).1 = 1 ∧ ∀ j : ZMod ℓ, j ≠ i → j ≠ r → (x.val j).1 = 0
        · rcases hcond with ⟨hri, hr1, hrest⟩
          have hdeg_i : (x.val i).1 = n := by
            have hsum := x.sum_deg
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase _ _
                (Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩)] at hsum
            have h0 : ∑ j ∈ (Finset.univ.erase r).erase i, (x.val j).1 = 0 :=
              Finset.sum_eq_zero fun j hj ↦ hrest j (Finset.ne_of_mem_erase hj)
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
            rw [h0, add_zero, hr1] at hsum; omega
          have hconst : ∀ z : NonDegTuple G ((x.val r).1 - 1),
              normBarPowProjBase k G ℓ i n (x.update r ⟨(x.val r).1 - 1, z⟩ (hsum_upd z)) =
              Finsupp.single (hdeg_i ▸ (x.val i).2) (1 : k) := fun z ↦ by
            unfold normBarPowProjBase
            have hall : ∀ j : ZMod ℓ, j ≠ i →
                ((x.update r ⟨(x.val r).1 - 1, z⟩ (hsum_upd z)).val j).1 = 0 := by
              intro j hj
              by_cases hjr : j = r
              · subst hjr; simp [PowCell.update_val, hr1]
              · simp [PowCell.update_val, hjr, hrest j hj hjr]
            rw [dite_eq_left hall]; congr 1
            have hu : (x.update r ⟨(x.val r).1 - 1, z⟩ (hsum_upd z)).val i = x.val i :=
              Function.update_of_ne hri.symm _ _
            have hc : ∀ (p₁ p₂ : (d : ℕ) × NonDegTuple G d), p₁ = p₂ →
                ∀ (h1 : p₁.1 = n) (h2 : p₂.1 = n), (h1 ▸ p₁.2 : NonDegTuple G n) = h2 ▸ p₂.2 := by
              rintro _ _ rfl _ _; rfl
            exact hc _ _ hu _ hdeg_i
          simp_rw [hconst, Finsupp.sum]
          have hpull : (∑ z ∈ ((NormBar k G).diff ((x.val r).1 - 1)
                ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).support,
              ((NormBar k G).diff ((x.val r).1 - 1)
                ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)) z •
                Finsupp.single (hdeg_i ▸ (x.val i).2) (1 : k)) =
            (((NormBar k G).diff ((x.val r).1 - 1)
              ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum fun _z c ↦ c * (1 : k)) •
              Finsupp.single (hdeg_i ▸ (x.val i).2) (1 : k) := by
            rw [Finsupp.sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun z _ ↦ by rw [mul_one]
          rw [hpull]
          have hzero : ((NormBar k G).diff ((x.val r).1 - 1)
              ((Nat.sub_add_cancel hr).symm ▸ (x.val r).2)).sum (fun _ c ↦ c * (1 : k)) = 0 := by
            have hstep : ∀ (d : ℕ) (_hd : d = 1) (hpos : 0 < d) (y : NonDegTuple G d),
                ((NormBar k G).diff (d - 1) ((Nat.sub_add_cancel hpos).symm ▸ y)).sum
                  (fun _ c ↦ c * (1 : k)) = 0 := by
              rintro _ rfl _ y; exact (normBarContraction k G).aug_diff y
            exact hstep (x.val r).1 hr1 hr (x.val r).2
          rw [hzero, zero_smul]
        · rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          unfold normBarPowProjBase
          have hnot : ¬ ∀ j : ZMod ℓ, j ≠ i →
              ((x.update r ⟨(x.val r).1 - 1, z⟩ (hsum_upd z)).val j).1 = 0 := by
            intro hall; apply hcond
            by_cases hri : r = i
            · exfalso; apply h; intro j hj
              have := hall j hj
              simpa [PowCell.update_val, show j ≠ r from hri ▸ hj] using this
            · refine ⟨hri, ?_, fun j hj hjr ↦ ?_⟩
              · have := hall r hri; simp [PowCell.update_val] at this; omega
              · have := hall j hj; simpa [PowCell.update_val, hjr] using this
          rw [dite_eq_right hnot, smul_zero]
      · rw [dite_eq_right hr, map_zero]

theorem normBarPowProjChainMap_aug (G : Type) [Group G] (ℓ : ℕ) [NeZero ℓ] (i : ZMod ℓ) :
    (normBarPowProjChainMap k G ℓ i).f 0 ≫
        (Rep.resFunctor (Pi.evalMonoidHom (fun _ : ZMod ℓ ↦ G) i)).map
          ((normBarResolution k G).π.f 0) =
      (normBarPowResolution k G ℓ).π.f 0 := by
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  have h0 : ∀ j : ZMod ℓ, (x.val j).1 = 0 := fun j ↦
    Finset.sum_eq_zero_iff.mp x.sum_deg j (Finset.mem_univ j)
  change (normBarContraction k G).augLin (normBarPowProjLin k G ℓ i 0 (Finsupp.single x 1)) =
    ((normBarContraction k G).pow ℓ).augLin (Finsupp.single x 1)
  rw [normBarPowProjLin, Finsupp.linearCombination_single, one_smul]
  unfold normBarPowProjBase
  rw [dite_eq_left (fun j _ ↦ h0 j), BasisContraction.augLin_single, BasisContraction.augLin_single]
  simp


end BasePowCup

end PaperLib.Algebra.KTheory.QuillenFiniteField
