/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Koszul Signs and Graded Tensor-Slot Operators

This module defines the Koszul permutation sign `PaperLib.GroupTheory.Cohomology.koszulSign` on
degree tuples, together with graded slot operators `slotOp`, signed slot operators `signSlotOp`,
pure tensor embeddings `pureTensor`, and sequential prefix compositions `compOps` on finitely
supported functions `(Fin m → α) →₀ R`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.Cohomology.koszulSign`: Koszul sign of a permutation `π : Perm (Fin m)`
  acting on a degree vector `d : Fin m → ℕ`.
* `PaperLib.GroupTheory.Cohomology.totalDeg`: total degree of a tuple `σ : Fin m → α`.
* `PaperLib.GroupTheory.Cohomology.slotOp`: unsigned `R`-linear slot operator on
  `(Fin m → α) →₀ R`.
* `PaperLib.GroupTheory.Cohomology.prefixSign`, `PaperLib.GroupTheory.Cohomology.signSlotOp`:
  Koszul-signed slot operator incorporating `(-1) ^ (∑ a < k, deg (σ a))`.
* `PaperLib.GroupTheory.Cohomology.pureTensor`: external tensor product of `m` elements of `α →₀ R`
  into `(Fin m → α) →₀ R`.
* `PaperLib.GroupTheory.Cohomology.compOps`: prefix composition of slot operators on slots `< k`.

## Main results

* `PaperLib.GroupTheory.Cohomology.koszulSign_sq`,
  `PaperLib.GroupTheory.Cohomology.koszulSign_mul`,
  `PaperLib.GroupTheory.Cohomology.koszulSign_update_sub_one`: cocycle and boundary identities
  for the Koszul sign.
* `PaperLib.GroupTheory.Cohomology.signSlotOp_comp_self`,
  `PaperLib.GroupTheory.Cohomology.signSlotOp_anticomm`,
  `PaperLib.GroupTheory.Cohomology.compOps_comm_signSlotOp`: graded commutation and
  anticommutation identities for tensor-complex differentials and homotopies.

## References

* J.-P. Serre, *Cohomologie des groupes discrets*, in *Prospects in Mathematics*, Annals of
  Mathematics Studies 70, Princeton University Press, 1971, pp. 77–169,
  DOI `10.1007/bfb0058710`.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, DOI `10.1007/978-1-4684-9327-6`.
-/

public section

namespace PaperLib.GroupTheory.Cohomology

universe u v

open LinearMap (comp_apply comp_assoc)
open Finsupp (single linearCombination mapDomain)
open Function (update)

section KoszulSign

/-- Koszul sign of a permutation `π : Equiv.Perm (Fin m)` acting on a degree vector
`d : Fin m → ℕ`. -/
def koszulSign {m : ℕ} (π : Equiv.Perm (Fin m)) (d : Fin m → ℕ) : ℤ :=
  ∏ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2 ∧ π q.2 < π q.1),
    (-1 : ℤ) ^ (d q.1 * d q.2)

private theorem neg_one_sq (k : ℕ) : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
  rw [← mul_pow]; norm_num

/-- Squaring a Koszul sign yields `1`. -/
theorem koszulSign_sq {m : ℕ} (π : Equiv.Perm (Fin m)) (d : Fin m → ℕ) :
    koszulSign π d * koszulSign π d = 1 := by
  dsimp only [koszulSign]; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ ↦ neg_one_sq _

/-- The Koszul sign of the identity permutation is `1`. -/
theorem koszulSign_one {m : ℕ} (d : Fin m → ℕ) :
    koszulSign (1 : Equiv.Perm (Fin m)) d = 1 :=
  Finset.prod_eq_one fun _ hq ↦ absurd (lt_trans (Finset.mem_filter.mp hq).2.1
    (Finset.mem_filter.mp hq).2.2) (lt_irrefl _)

/-- If all degrees vanish, then every Koszul sign equals `1`. -/
theorem koszulSign_zero {m : ℕ} (π : Equiv.Perm (Fin m)) (d : Fin m → ℕ)
    (hd : ∀ j, d j = 0) : koszulSign π d = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by simp [hd]

/-- Multiplicative cocycle law for `koszulSign` under permutation composition. -/
theorem koszulSign_mul {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) (d : Fin m → ℕ) :
    koszulSign (π₁ * π₂) d = koszulSign π₁ (fun j ↦ d (π₂⁻¹ j)) * koszulSign π₂ d := by
  let s (a b : Fin m) : ℤ := (-1 : ℤ) ^ (d a * d b)
  have hsplit : koszulSign π₁ (fun j ↦ d (π₂⁻¹ j)) =
      (∏ q : Fin m × Fin m, if q.1 < q.2 ∧ π₂ q.1 < π₂ q.2 ∧ π₁ (π₂ q.2) < π₁ (π₂ q.1)
        then s q.1 q.2 else 1) *
      (∏ q : Fin m × Fin m, if q.1 < q.2 ∧ π₂ q.2 < π₂ q.1 ∧ π₁ (π₂ q.1) < π₁ (π₂ q.2)
        then s q.1 q.2 else 1) := by
    rw [koszulSign, Finset.prod_filter]
    have h1 : ∏ q : Fin m × Fin m,
        (if q.1 < q.2 ∧ π₁ q.2 < π₁ q.1 then s (π₂⁻¹ q.1) (π₂⁻¹ q.2) else 1) =
        ∏ q : Fin m × Fin m,
          ((if π₂⁻¹ q.1 < π₂⁻¹ q.2 ∧ q.1 < q.2 ∧ π₁ q.2 < π₁ q.1 then
              s (π₂⁻¹ q.1) (π₂⁻¹ q.2) else 1) *
           (if π₂⁻¹ q.2 < π₂⁻¹ q.1 ∧ q.1 < q.2 ∧ π₁ q.2 < π₁ q.1 then
              s (π₂⁻¹ q.1) (π₂⁻¹ q.2) else 1)) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      by_cases hlt : q.1 < q.2
      · rcases lt_trichotomy (π₂.symm q.1) (π₂.symm q.2) with h | h | h
        · simp [hlt, h, not_lt.mpr h.le]
        · exact absurd (π₂.symm.injective h) hlt.ne
        · simp [hlt, h, not_lt.mpr h.le]
      · simp [hlt]
    rw [h1, Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·)
      ((Equiv.prod_comp (Equiv.prodCongr π₂ π₂) _).symm.trans
        (Finset.prod_congr rfl fun _ _ ↦ by simp))
      ((Equiv.prod_comp ((Equiv.prodComm _ _).trans (Equiv.prodCongr π₂ π₂)) _).symm.trans
        (Finset.prod_congr rfl fun _ _ ↦ by simp [s, mul_comm]))
  rw [koszulSign, Finset.prod_filter, hsplit, koszulSign, Finset.prod_filter,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  by_cases hlt : q.1 < q.2
  · rcases lt_trichotomy (π₂ q.1) (π₂ q.2) with h2 | h2 | h2
    · simp [hlt, h2, not_lt.mpr h2.le, s]
    · exact absurd (π₂.injective h2) hlt.ne
    · rcases lt_trichotomy (π₁ (π₂ q.1)) (π₁ (π₂ q.2)) with h1 | h1 | h1
      · simp [hlt, h2, not_lt.mpr h2.le, h1, not_lt.mpr h1.le, s, neg_one_sq]
      · exact absurd (π₂.injective (π₁.injective h1)) hlt.ne
      · simp [hlt, h2, not_lt.mpr h2.le, h1, not_lt.mpr h1.le, s]
  · simp [hlt]

/-- Equivariance identity relating a Koszul sign and prefix sign when decreasing one degree by
`1`. -/
theorem koszulSign_update_sub_one {m : ℕ} (π : Equiv.Perm (Fin m)) (d : Fin m → ℕ)
    (k : Fin m) (hk : 0 < d k) :
    koszulSign π (update d k (d k - 1)) * (-1 : ℤ) ^ (∑ a ∈ Finset.univ.filter (· < k), d a) =
      koszulSign π d * (-1 : ℤ) ^ (∑ b ∈ Finset.univ.filter (· < π k), d (π⁻¹ b)) := by
  let d' := update d k (d k - 1)
  let sA : ℤ := (-1 : ℤ) ^ (∑ a ∈ Finset.univ.filter (· < k), d a)
  let sB : ℤ := (-1 : ℤ) ^ (∑ b ∈ Finset.univ.filter (· < π k), d (π⁻¹ b))
  suffices hprod : (koszulSign π d * koszulSign π d') * sA * sB = 1 by
    have h1 := koszulSign_sq π d
    have h2 := neg_one_sq (∑ b ∈ Finset.univ.filter (· < π k), d (π⁻¹ b))
    linear_combination koszulSign π d * sB * hprod - koszulSign π d' * sA * h1 -
      koszulSign π d ^ 2 * koszulSign π d' * sA * h2
  have hodd (n : ℕ) : (-1 : ℤ) ^ (n * d k) * (-1 : ℤ) ^ (n * (d k - 1)) = (-1 : ℤ) ^ n := by
    rw [← pow_add, ← mul_add, show d k + (d k - 1) = 1 + 2 * (d k - 1) by omega,
      show n * (1 + 2 * (d k - 1)) = n + 2 * (n * (d k - 1)) by ring, pow_add, pow_mul]; norm_num
  have hkk : koszulSign π d * koszulSign π d' =
      (∏ a : Fin m, if a < k ∧ π k < π a then (-1 : ℤ) ^ d a else 1) *
      (∏ b : Fin m, if k < b ∧ π b < π k then (-1 : ℤ) ^ d b else 1) := by
    rw [koszulSign, Finset.prod_filter, koszulSign, Finset.prod_filter, ← Finset.prod_mul_distrib]
    have hterm : ∀ q : Fin m × Fin m,
        (if q.1 < q.2 ∧ π q.2 < π q.1 then (-1 : ℤ) ^ (d q.1 * d q.2) else 1) *
        (if q.1 < q.2 ∧ π q.2 < π q.1 then (-1 : ℤ) ^ (d' q.1 * d' q.2) else 1) =
          (if q.2 = k then (if q.1 < k ∧ π k < π q.1 then (-1 : ℤ) ^ d q.1 else 1) else 1) *
          (if q.1 = k then (if k < q.2 ∧ π q.2 < π k then (-1 : ℤ) ^ d q.2 else 1) else 1) := by
      rintro ⟨a, b⟩
      by_cases hbk : b = k
      · subst hbk; by_cases hak : a = b
        · subst hak; simp
        · simp [hak, d', hodd]; split_ifs <;> simp
      · by_cases hak : a = k
        · subst hak; simp [hbk, d', mul_comm (d a), mul_comm (d a - 1), hodd]; split_ifs <;> simp
        · simp [hak, hbk, d']; split_ifs <;> simp [neg_one_sq]
    simp_rw [hterm, Finset.prod_mul_distrib, Fintype.prod_prod_type]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp) (by simp)
  have hleft : sA = ∏ x : Fin m, if x < k then (-1 : ℤ) ^ d x else 1 := by
    dsimp only [sA]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, ← Finset.prod_pow_eq_pow_sum]
  have hright : sB = ∏ x : Fin m, if π x < π k then (-1 : ℤ) ^ d x else 1 := by
    dsimp only [sB]; rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
    exact (Equiv.prod_comp π _).symm.trans (Finset.prod_congr rfl fun _ _ ↦ by simp)
  rw [hkk, hleft, hright, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun x _ ↦ ?_
  rcases lt_trichotomy x k with hlt | rfl | hgt
  · rcases lt_trichotomy (π x) (π k) with hπ | hπ | hπ
    · simp [hlt, hπ, not_lt.mpr hlt.le, not_lt.mpr hπ.le, neg_one_sq]
    · exact absurd (π.injective hπ) hlt.ne
    · simp [hlt, hπ, not_lt.mpr hlt.le, not_lt.mpr hπ.le, neg_one_sq]
  · simp
  · rcases lt_trichotomy (π x) (π k) with hπ | hπ | hπ
    · simp [hgt, hπ, not_lt.mpr hgt.le, neg_one_sq]
    · exact absurd (π.injective hπ) hgt.ne'
    · simp [hgt, hπ, not_lt.mpr hgt.le, not_lt.mpr hπ.le]

end KoszulSign

section Slots

private theorem lhom_ext_one {R α M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f g : (α →₀ R) →ₗ[R] M} (h : ∀ x, f (single x 1) = g (single x 1)) : f = g :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext fun a ↦ by
    simp only [comp_apply, Finsupp.lsingle_apply]
    rw [show single x a = a • single x 1 by simp [Finsupp.smul_single], map_smul, map_smul, h]

private theorem mapDomain_fsum {R α β ι : Type*} [AddCommMonoid R] (f : α → β) (s : Finset ι)
    (g : ι → α →₀ R) : (∑ i ∈ s, g i).mapDomain f = ∑ i ∈ s, (g i).mapDomain f :=
  map_sum (Finsupp.mapDomain.addMonoidHom f) g s

private theorem mapDomain_fsub {R α β : Type*} [AddCommGroup R] (f : α → β)
    (g₁ g₂ : α →₀ R) : (g₁ - g₂).mapDomain f = g₁.mapDomain f - g₂.mapDomain f :=
  map_sub (Finsupp.mapDomain.addMonoidHom f) g₁ g₂

variable {R : Type u} [CommRing R] {α : Type v} {m : ℕ}

/-- Total degree of a tuple `σ : Fin m → α` with respect to `deg : α → ℕ`. -/
@[expose] def totalDeg (deg : α → ℕ) (σ : Fin m → α) : ℕ :=
  ∑ j : Fin m, deg (σ j)

/-- Sum formula for `totalDeg`. -/
theorem totalDeg_eq_sum (deg : α → ℕ) (σ : Fin m → α) :
    totalDeg deg σ = ∑ j : Fin m, deg (σ j) := rfl

/-- Updating slot `k` shifts `totalDeg` by the difference in degrees. -/
theorem totalDeg_update (deg : α → ℕ) (σ : Fin m → α) (k : Fin m) (c : α) :
    totalDeg deg (update σ k c) + deg (σ k) = totalDeg deg σ + deg c := by
  simp only [totalDeg]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
    Finset.sum_congr rfl fun _ hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  omega

/-- Unsigned `R`-linear operator applying `T : (α →₀ R) →ₗ[R] (α →₀ R)` to slot `k`. -/
noncomputable def slotOp (k : Fin m) (T : (α →₀ R) →ₗ[R] (α →₀ R)) :
    ((Fin m → α) →₀ R) →ₗ[R] ((Fin m → α) →₀ R) :=
  linearCombination R fun σ ↦ (T (single (σ k) 1)).mapDomain (update σ k)

/-- Action of `slotOp` on a single basis tuple. -/
theorem slotOp_single (k : Fin m) (T : (α →₀ R) →ₗ[R] (α →₀ R))
    (σ : Fin m → α) (a : R) :
    slotOp k T (single σ a) = a • (T (single (σ k) 1)).mapDomain (update σ k) := by
  simp [slotOp, Finsupp.linearCombination_single]

/-- Composition of unsigned slot operators on the same slot. -/
theorem slotOp_comp (k : Fin m) (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)) :
    slotOp k (T₁.comp T₂) = (slotOp k T₁).comp (slotOp k T₂) := lhom_ext_one fun σ ↦ by
  simp only [comp_apply, slotOp_single, one_smul]
  generalize T₂ (single (σ k) 1) = f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add, map_add, h₁, h₂]
  | single c b =>
    rw [Finsupp.mapDomain_single, slotOp_single,
      show single c b = b • single c 1 by simp [Finsupp.smul_single],
      map_smul, Finsupp.mapDomain_smul, Function.update_self,
      show update (update σ k c) k = update σ k from
        funext fun d ↦ funext fun j ↦ by by_cases hj : j = k <;> simp [hj]]

/-- Additivity of `slotOp` in the operator argument. -/
theorem slotOp_add (k : Fin m) (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)) :
    slotOp k (T₁ + T₂) = slotOp k T₁ + slotOp k T₂ :=
  lhom_ext_one fun _ ↦ by simp [slotOp_single, Finsupp.mapDomain_add]

/-- Subtractivity of `slotOp` in the operator argument. -/
theorem slotOp_sub (k : Fin m) (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)) :
    slotOp k (T₁ - T₂) = slotOp k T₁ - slotOp k T₂ :=
  lhom_ext_one fun _ ↦ by simp [slotOp_single, mapDomain_fsub]

/-- `slotOp` of the zero map is zero. -/
@[simp]
theorem slotOp_zero (k : Fin m) :
    slotOp (R := R) (α := α) (m := m) k 0 = 0 :=
  lhom_ext_one fun _ ↦ by simp [slotOp_single]

/-- `slotOp` of the identity map is the identity map. -/
@[simp]
theorem slotOp_id (k : Fin m) :
    slotOp (R := R) (α := α) (m := m) k LinearMap.id = LinearMap.id :=
  lhom_ext_one fun _ ↦ by simp [slotOp_single, Finsupp.mapDomain_single, Function.update_eq_self]

/-- Unsigned slot operators in distinct slots commute. -/
theorem slotOp_comm {j k : Fin m} (hjk : j ≠ k) (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)) :
    (slotOp j T₁).comp (slotOp k T₂) = (slotOp k T₂).comp (slotOp j T₁) := by
  have hupd {u v : Fin m} (huv : u ≠ v) (T : (α →₀ R) →ₗ[R] (α →₀ R))
      (σ : Fin m → α) (w : α →₀ R) :
      slotOp u T (w.mapDomain (update σ v)) =
        w.sum fun c b ↦ b • (T (single (σ u) 1)).mapDomain (update (update σ v c) u) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ =>
      rw [Finsupp.mapDomain_add, map_add, h₁, h₂,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
    | single c b =>
      rw [Finsupp.mapDomain_single, slotOp_single, Finsupp.sum_single_index (by simp),
        Function.update_of_ne huv]
  refine lhom_ext_one fun σ ↦ ?_
  simp only [comp_apply, slotOp_single, one_smul]; rw [hupd hjk, hupd hjk.symm]
  generalize T₁ (single (σ j) 1) = f₁; generalize T₂ (single (σ k) 1) = f₂
  induction f₂ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul]), h₁, h₂]
    simp_rw [Finsupp.mapDomain_add, smul_add]; exact Finsupp.sum_add.symm
  | single c₂ b₂ =>
    rw [Finsupp.sum_single_index (by simp)]
    induction f₁ using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ =>
      rw [Finsupp.mapDomain_add, smul_add,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul]), h₁, h₂]
    | single c₁ b₁ =>
      rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp),
        Finsupp.mapDomain_single, Function.update_comm hjk.symm, Finsupp.smul_single,
        Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm b₂ b₁]

/-- Koszul prefix sign `(-1) ^ (∑ a < k, deg (σ a))` at slot `k`. -/
@[expose] def prefixSign (deg : α → ℕ) (k : Fin m) (σ : Fin m → α) : ℤ :=
  (-1 : ℤ) ^ (∑ a ∈ Finset.univ.filter (· < k), deg (σ a))

/-- Koszul-signed `R`-linear slot operator at slot `k`. -/
noncomputable def signSlotOp (deg : α → ℕ) (k : Fin m) (T : (α →₀ R) →ₗ[R] (α →₀ R)) :
    ((Fin m → α) →₀ R) →ₗ[R] ((Fin m → α) →₀ R) :=
  linearCombination R fun σ ↦ prefixSign deg k σ • (T (single (σ k) 1)).mapDomain (update σ k)

/-- Action of `signSlotOp` on a single basis tuple. -/
theorem signSlotOp_single (deg : α → ℕ) (k : Fin m) (T : (α →₀ R) →ₗ[R] (α →₀ R))
    (σ : Fin m → α) (a : R) :
    signSlotOp deg k T (single σ a) =
      (prefixSign deg k σ • a) • (T (single (σ k) 1)).mapDomain (update σ k) := by
  rw [signSlotOp, Finsupp.linearCombination_single, smul_assoc, smul_comm a]

/-- Updating slot `k` with `j ≤ k` leaves `prefixSign` at `j` unchanged. -/
theorem signSlotOp_upd_le (deg : α → ℕ) {j k : Fin m} (hjk : j ≤ k)
    (T : (α →₀ R) →ₗ[R] (α →₀ R)) (σ : Fin m → α) (f : α →₀ R) :
    signSlotOp deg j T (f.mapDomain (update σ k)) =
      prefixSign deg j σ • slotOp j T (f.mapDomain (update σ k)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, map_add, smul_add, h₁, h₂]
  | single c b =>
    rw [Finsupp.mapDomain_single, signSlotOp_single, slotOp_single, smul_assoc,
      show prefixSign deg j (update σ k c) = prefixSign deg j σ by
        dsimp only [prefixSign]; congr 1
        refine Finset.sum_congr rfl fun _ hi ↦ ?_
        rw [Function.update_of_ne (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hjk).ne],
      smul_comm (prefixSign deg j σ) b]

/-- Updating slot `k < j` by degree `±1` negates `prefixSign` at `j`. -/
theorem signSlotOp_upd_lt (deg : α → ℕ) {k j : Fin m} (hkj : k < j)
    (T : (α →₀ R) →ₗ[R] (α →₀ R)) (σ : Fin m → α) (f : α →₀ R)
    (hdeg : ∀ c' ∈ f.support, deg c' = deg (σ k) + 1 ∨ deg c' + 1 = deg (σ k)) :
    signSlotOp deg j T (f.mapDomain (update σ k)) =
      (-prefixSign deg j σ) • slotOp j T (f.mapDomain (update σ k)) := by
  classical
  have hsum : f = ∑ c' ∈ f.support, single c' (f c') := (Finsupp.sum_single f).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [mapDomain_fsum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  rw [Finsupp.mapDomain_single, signSlotOp_single, slotOp_single, smul_assoc,
    show prefixSign deg j (update σ k c') = -prefixSign deg j σ by
      dsimp only [prefixSign]
      have hk : k ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩
      rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ _ hk, Function.update_self,
        Finset.sum_congr rfl fun _ hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
      rcases hdeg c' hc' with h | h
      · rw [h, add_right_comm, pow_succ, mul_neg_one]
      · rw [← h, add_right_comm, pow_succ, mul_neg_one, neg_neg],
    smul_comm (-prefixSign deg j σ) (f c')]

/-- Signed slot operators on the same slot compose as the unsigned slot operator of the
composition. -/
theorem signSlotOp_comp_self (deg : α → ℕ) (k : Fin m)
    (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)) :
    (signSlotOp deg k T₁).comp (signSlotOp deg k T₂) = slotOp k (T₁.comp T₂) :=
  lhom_ext_one fun σ ↦ by
    simp only [comp_apply, signSlotOp_single, smul_assoc, one_smul, map_zsmul]
    rw [signSlotOp_upd_le deg le_rfl, ← one_smul R (mapDomain (update σ k) (T₂ (single (σ k) 1))),
      ← slotOp_single (a := 1) k T₂ σ, ← comp_apply, ← slotOp_comp, ← mul_smul,
      show prefixSign deg k σ * prefixSign deg k σ = 1 by
        dsimp only [prefixSign]; rw [← pow_add, ← two_mul, pow_mul]; norm_num,
      one_smul]

/-- A signed slot operator commutes with a degree-preserving unsigned slot operator in a distinct
slot. -/
theorem signSlotOp_comp_slotOp_of_ne (deg : α → ℕ) {j k : Fin m} (hjk : j ≠ k)
    (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R))
    (hT₂ : ∀ c c', c' ∈ (T₂ (single c 1)).support → deg c' = deg c) :
    (signSlotOp deg j T₁).comp (slotOp k T₂) = (slotOp k T₂).comp (signSlotOp deg j T₁) := by
  classical
  refine lhom_ext_one fun σ ↦ ?_
  simp only [comp_apply, slotOp_single, signSlotOp_single, smul_assoc, one_smul]
  have hsum : T₂ (single (σ k) 1) =
      ∑ c' ∈ (T₂ (single (σ k) 1)).support, single c' (T₂ (single (σ k) 1) c') :=
    (Finsupp.sum_single _).symm
  have hdeg : ∀ c' ∈ (T₂ (single (σ k) 1)).support,
      prefixSign deg j (update σ k c') = prefixSign deg j σ := fun c' hc' ↦ by
    dsimp only [prefixSign]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = k
    · subst ha; rw [Function.update_self]; exact hT₂ (σ a) c' hc'
    · rw [Function.update_of_ne ha]
  have h1 : signSlotOp deg j T₁ ((T₂ (single (σ k) 1)).mapDomain (update σ k)) =
      prefixSign deg j σ • slotOp j T₁ ((T₂ (single (σ k) 1)).mapDomain (update σ k)) := by
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [mapDomain_fsum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    rw [Finsupp.mapDomain_single, signSlotOp_single, slotOp_single, hdeg c' hc',
      smul_assoc, smul_comm (prefixSign deg j σ)]
  rw [h1, ← one_smul R (mapDomain (update σ k) (T₂ (single (σ k) 1))),
    ← slotOp_single (a := 1) k T₂ σ, ← comp_apply, slotOp_comm hjk, comp_apply, slotOp_single,
    one_smul, map_zsmul]

/-- Anticommutation between a signed slot operator and a degree-`±1` signed slot operator in an
earlier slot. -/
theorem signSlotOp_anticomm (deg : α → ℕ) (T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R))
    (hT₂_deg : ∀ c c', c' ∈ (T₂ (single c 1)).support →
      deg c' = deg c + 1 ∨ deg c' + 1 = deg c)
    {k j : Fin m} (hkj : k < j) :
    (signSlotOp deg j T₁).comp (signSlotOp deg k T₂) +
      (signSlotOp deg k T₂).comp (signSlotOp deg j T₁) = 0 :=
  lhom_ext_one fun σ ↦ by
    simp only [LinearMap.add_apply, comp_apply, LinearMap.zero_apply, signSlotOp_single,
      smul_assoc, one_smul, map_zsmul]
    rw [signSlotOp_upd_lt deg hkj T₁ σ _ (fun c' hc' ↦ hT₂_deg (σ k) c' hc'),
      signSlotOp_upd_le deg hkj.le]
    have h2 : slotOp j T₁ ((T₂ (single (σ k) 1)).mapDomain (update σ k)) =
        slotOp k T₂ ((T₁ (single (σ j) 1)).mapDomain (update σ j)) := by
      simpa [slotOp_single] using LinearMap.congr_fun (slotOp_comm hkj.ne' T₁ T₂) (single σ 1)
    rw [h2, ← mul_smul, ← mul_smul, mul_neg, mul_comm (prefixSign deg k σ), neg_smul,
      neg_add_cancel]

/-- Composition of a signed slot operator and a slot operator on the same slot vanishes when
`T₁ ∘ T₂ = 0`. -/
theorem signSlotOp_comp_slotOp_zero (deg : α → ℕ) (k : Fin m)
    {T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)} (h0 : T₁.comp T₂ = 0) :
    (signSlotOp deg k T₁).comp (slotOp k T₂) = 0 :=
  lhom_ext_one fun σ ↦ by
    simp only [comp_apply, slotOp_single, one_smul, LinearMap.zero_apply]
    rw [signSlotOp_upd_le deg le_rfl,
      ← one_smul R (mapDomain (update σ k) (T₂ (single (σ k) 1))),
      ← slotOp_single (a := 1) k T₂ σ, ← comp_apply, ← slotOp_comp, h0, slotOp_zero,
      LinearMap.zero_apply, smul_zero]

/-- Composition of an unsigned slot operator and a signed slot operator on the same slot vanishes
when `T₁ ∘ T₂ = 0`. -/
theorem slotOp_comp_signSlotOp_zero (deg : α → ℕ) (k : Fin m)
    {T₁ T₂ : (α →₀ R) →ₗ[R] (α →₀ R)} (h0 : T₁.comp T₂ = 0) :
    (slotOp k T₁).comp (signSlotOp deg k T₂) = 0 :=
  lhom_ext_one fun σ ↦ by
    simp only [comp_apply, signSlotOp_single, smul_assoc, one_smul, map_zsmul,
      LinearMap.zero_apply]
    rw [← one_smul R (mapDomain (update σ k) (T₂ (single (σ k) 1))),
      ← slotOp_single (a := 1) k T₂ σ, ← comp_apply, ← slotOp_comp, h0, slotOp_zero,
      LinearMap.zero_apply, smul_zero]

/-- External tensor product of `m` elements of `α →₀ R` in `(Fin m → α) →₀ R`. -/
@[expose] noncomputable def pureTensor (f : Fin m → α →₀ R) : (Fin m → α) →₀ R :=
  let _ : DecidableEq (Fin m → α) := Classical.decEq _
  let _ : DecidableEq α := Classical.decEq _
  Finsupp.onFinset (Fintype.piFinset fun j ↦ (f j).support)
    (fun σ ↦ ∏ j : Fin m, f j (σ j)) fun σ hσ ↦ by
      rw [Fintype.mem_piFinset]; intro j; rw [Finsupp.mem_support_iff]
      intro hz; apply hσ; exact Finset.prod_eq_zero (Finset.mem_univ j) hz

/-- Evaluation formula for `pureTensor`. -/
@[simp]
theorem pureTensor_apply (f : Fin m → α →₀ R) (σ : Fin m → α) :
    pureTensor f σ = ∏ j : Fin m, f j (σ j) := rfl

/-- Every coordinate of a tuple in the support of `pureTensor f` lies in `(f j).support`. -/
theorem mem_support_pureTensor {f : Fin m → α →₀ R} {σ : Fin m → α}
    (hσ : σ ∈ (pureTensor f).support) (j : Fin m) : σ j ∈ (f j).support := by
  rw [Finsupp.mem_support_iff] at hσ ⊢
  rw [pureTensor_apply] at hσ
  exact fun hj ↦ hσ (Finset.prod_eq_zero (Finset.mem_univ j) hj)

/-- `pureTensor` of singletons is a singleton with the product of coefficients. -/
theorem pureTensor_single (σ : Fin m → α) (a : Fin m → R) :
    pureTensor (fun j ↦ single (σ j) (a j)) = single σ (∏ j : Fin m, a j) := by
  classical
  ext τ
  by_cases h : τ = σ
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := by
      by_contra hall; push Not at hall; exact h (funext fun j ↦ (hall j).symm)
    rw [pureTensor_apply, Finsupp.single_eq_of_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Finsupp.single_eq_of_ne hj.symm])

/-- Expansion of `pureTensor f` as a finite sum over its support. -/
theorem pureTensor_eq_sum (f : Fin m → α →₀ R) :
    pureTensor f =
      ∑ σ ∈ Fintype.piFinset (fun j ↦ (f j).support), single σ (∏ j : Fin m, f j (σ j)) := by
  classical
  ext ρ
  rw [pureTensor_apply, ← Finsupp.applyAddHom_apply (M := R) ρ, map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  by_cases hρ : ρ ∈ Fintype.piFinset (fun j ↦ (f j).support)
  · rw [Finset.sum_eq_single ρ (fun σ _ hne ↦ by simp [hne]) (fun h ↦ absurd hρ h)]
    simp
  · rw [Finset.sum_eq_zero (fun σ hσ ↦ by
      simp [show σ ≠ ρ from fun heq ↦ hρ (heq ▸ hσ)])]
    rw [Fintype.mem_piFinset] at hρ; push Not at hρ
    obtain ⟨j, hj⟩ := hρ; rw [Finsupp.notMem_support_iff] at hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- Scalar multilinearity in slot `k` of `pureTensor`. -/
theorem pureTensor_update_smul (f : Fin m → α →₀ R) (k : Fin m) (c : R) (u : α →₀ R) :
    pureTensor (update f k (c • u)) = c • pureTensor (update f k u) := by
  ext τ; simp only [pureTensor_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
    Function.update_self, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Action of `slotOp k T` on a pure tensor. -/
theorem slotOp_pureTensor (k : Fin m) (T : (α →₀ R) →ₗ[R] (α →₀ R)) (f : Fin m → α →₀ R) :
    slotOp k T (pureTensor f) = pureTensor (update f k (T (f k))) := by
  classical
  ext τ
  rw [pureTensor_eq_sum, map_sum, ← Finsupp.applyAddHom_apply (M := R) τ, map_sum]
  simp only [Finsupp.applyAddHom_apply, slotOp_single, Finsupp.smul_apply, smul_eq_mul,
    pureTensor_apply]
  have hterm (σ : Fin m → α) :
      ((T (single (σ k) 1)).mapDomain (update σ k)) τ =
        if ∀ j, j ≠ k → σ j = τ j then T (single (σ k) 1) (τ k) else 0 := by
    generalize T (single (σ k) 1) = g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, Finsupp.add_apply, h₁, h₂]
      split_ifs <;> simp
    | single c b =>
      rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
      by_cases h₁ : update σ k c = τ
      · have h₂ : ∀ j, j ≠ k → σ j = τ j := fun j hj ↦ by rw [← h₁, Function.update_of_ne hj]
        have h₃ : c = τ k := by rw [← h₁, Function.update_self]
        simp only [h₁, ↓reduceIte]; simp only [h₃, ↓reduceIte]
        exact (ite_eq_left_of_eq_true _ _ (eq_true h₂)).symm
      · by_cases h₂ : ∀ j, j ≠ k → σ j = τ j
        · have h₃ : c ≠ τ k := fun hck ↦ h₁ <| funext fun j ↦ by
            by_cases hj : j = k
            · subst hj; simp [hck]
            · rw [Function.update_of_ne hj, h₂ j hj]
          simp [h₁, h₃]
        · simp [h₁, h₂]
  simp_rw [hterm]
  let S := Fintype.piFinset (fun j ↦ (f j).support)
  have hprod_erase (c₀ : α) :
      ∏ j : Fin m, f j (update τ k c₀ j) =
        f k c₀ * ∏ j ∈ Finset.univ.erase k, f j (τ j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (update τ k c₀ j)) (Finset.mem_univ k),
      Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  by_cases hother : ∀ j, j ≠ k → τ j ∈ (f j).support
  · have hsum_filt :
        ∑ σ ∈ S, (∏ j : Fin m, f j (σ j)) *
          (if ∀ j, j ≠ k → σ j = τ j then T (single (σ k) 1) (τ k) else 0) =
        ∑ c₀ ∈ (f k).support,
          (f k c₀ * ∏ j ∈ Finset.univ.erase k, f j (τ j)) * T (single c₀ 1) (τ k) := by
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun σ _ ↦ σ k)
        (fun σ hσ ↦ by
          rw [Finset.mem_filter] at hσ; dsimp only [S] at hσ
          rw [Fintype.mem_piFinset] at hσ; exact hσ.1 k)
        (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun j ↦ by
          by_cases hj : j = k
          · subst hj; exact heq
          · rw [Finset.mem_filter] at h₁ h₂; exact (h₁.2 j hj).trans (h₂.2 j hj).symm)
        (fun c₀ hc₀ ↦ ⟨update τ k c₀, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ by
          by_cases hj : j = k
          · subst hj; simpa using hc₀
          · rw [Function.update_of_ne hj]; exact hother j hj,
          fun j hj ↦ by rw [Function.update_of_ne hj]⟩, by simp⟩)
        (fun σ hσ ↦ by
          rw [Finset.mem_filter] at hσ
          have hσeq : σ = update τ k (σ k) := funext fun j ↦ by
            by_cases hj : j = k
            · subst hj; simp
            · rw [Function.update_of_ne hj]; exact hσ.2 j hj
          conv_lhs => rw [hσeq, hprod_erase]
          simp)
    rw [hsum_filt]
    simp_rw [mul_right_comm _ (∏ j ∈ Finset.univ.erase k, f j (τ j)), ← Finset.sum_mul]
    have hTf : T (f k) (τ k) = ∑ c₀ ∈ (f k).support, (f k c₀) * T (single c₀ 1) (τ k) := by
      conv_lhs =>
        rw [← Finsupp.sum_single (f k), Finsupp.sum, map_sum,
          ← Finsupp.applyAddHom_apply (M := R) (τ k), map_sum]
      simp_rw [Finsupp.applyAddHom_apply, show ∀ c₀, single c₀ (f k c₀) = (f k c₀) • single c₀ 1 by
        intro c₀; simp [Finsupp.smul_single], map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [← hTf, ← Finset.mul_prod_erase Finset.univ (fun j ↦ (update f k (T (f k))) j (τ j))
      (Finset.mem_univ k), Function.update_self]
    congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · push Not at hother; obtain ⟨j, hjk, hj_not⟩ := hother
    rw [Finsupp.notMem_support_iff] at hj_not
    have hlhs : ∑ σ ∈ S, (∏ l : Fin m, f l (σ l)) *
        (if ∀ l, l ≠ k → σ l = τ l then T (single (σ k) 1) (τ k) else 0) = 0 :=
      Finset.sum_eq_zero fun σ hσ ↦ by
        split_ifs with hall
        · have := hσ; dsimp only [S] at this; rw [Fintype.mem_piFinset] at this
          exact absurd (hall j hjk ▸ this j) (Finsupp.notMem_support_iff.mpr hj_not)
        · simp
    rw [hlhs, Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [Function.update_of_ne hjk]; exact hj_not)]

/-- Prefix composition of `slotOp ⟨0, _⟩ (T ⟨0, _⟩), ..., slotOp ⟨k - 1, _⟩ (T ⟨k - 1, _⟩)`. -/
@[expose] noncomputable def compOps (T : Fin m → (α →₀ R) →ₗ[R] (α →₀ R)) :
    ℕ → ((Fin m → α) →₀ R) →ₗ[R] ((Fin m → α) →₀ R)
  | 0 => LinearMap.id
  | k + 1 => if hk : k < m then (slotOp ⟨k, hk⟩ (T ⟨k, hk⟩)).comp (compOps T k) else compOps T k

/-- Base case `compOps T 0 = LinearMap.id`. -/
@[simp]
theorem compOps_zero (T : Fin m → (α →₀ R) →ₗ[R] (α →₀ R)) :
    compOps T 0 = LinearMap.id := rfl

/-- Step formula for `compOps T (k + 1)` when `k < m`. -/
theorem compOps_succ_of_lt (T : Fin m → (α →₀ R) →ₗ[R] (α →₀ R)) {k : ℕ} (hk : k < m) :
    compOps T (k + 1) = (slotOp ⟨k, hk⟩ (T ⟨k, hk⟩)).comp (compOps T k) := by
  dsimp only [compOps]; simp only [hk, ↓reduceDIte]

/-- Step formula for `compOps T (k + 1)` when `m ≤ k`. -/
theorem compOps_succ_of_le (T : Fin m → (α →₀ R) →ₗ[R] (α →₀ R)) {k : ℕ} (hk : m ≤ k) :
    compOps T (k + 1) = compOps T k := by
  dsimp only [compOps]; simp only [Nat.not_lt_of_ge hk, ↓reduceDIte]

/-- Action of `compOps T k` on a pure tensor. -/
theorem compOps_pureTensor (T : Fin m → (α →₀ R) →ₗ[R] (α →₀ R))
    (k : ℕ) (f : Fin m → α →₀ R) :
    compOps T k (pureTensor f) = pureTensor (fun j ↦ if j.val < k then T j (f j) else f j) := by
  induction k with
  | zero => simp [compOps]
  | succ k ih =>
    dsimp only [compOps]; split_ifs with hk
    · rw [comp_apply, ih, slotOp_pureTensor]
      congr 1; funext j; by_cases hj : j = ⟨k, hk⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
        simp [show j.val < k + 1 ↔ j.val < k by omega]
    · rw [ih]; congr 1; funext j
      simp [show j.val < k + 1 ↔ j.val < k by have := j.isLt; omega]

/-- Commutation of `compOps` with a slot operator whose base map commutes with every `T j`. -/
theorem compOps_comm_slotOp (T : Fin m → (α →₀ R) →ₗ[R] (α →₀ R))
    (S : (α →₀ R) →ₗ[R] (α →₀ R))
    (hcomm : ∀ j, (T j).comp S = S.comp (T j)) (k : ℕ) (l : Fin m) :
    (compOps T k).comp (slotOp l S) = (slotOp l S).comp (compOps T k) := by
  induction k with
  | zero => simp [compOps]
  | succ k ih =>
    dsimp only [compOps]; split_ifs with hk
    · rw [comp_assoc, ih, ← comp_assoc, ← comp_assoc]; congr 1
      by_cases hlk : (⟨k, hk⟩ : Fin m) = l
      · subst hlk; rw [← slotOp_comp, ← slotOp_comp, hcomm]
      · exact slotOp_comm hlk _ _
    · exact ih

/-- Idempotent absorption into a constant `compOps`. -/
theorem compOps_const_idem (P_op : (α →₀ R) →ₗ[R] (α →₀ R))
    (hP : P_op.comp P_op = P_op) (k : Fin m) (n : ℕ) (hkn : k.val < n) :
    (slotOp k P_op).comp (compOps (fun _ ↦ P_op) n) = compOps (fun _ ↦ P_op) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [compOps]; split_ifs with hn
    · by_cases hkn_eq : k.val = n
      · have hk_eq : k = ⟨n, hn⟩ := Fin.ext hkn_eq
        subst hk_eq
        rw [← comp_assoc, ← slotOp_comp, hP]
      · rw [← comp_assoc, slotOp_comm (fun h ↦ hkn_eq (congrArg Fin.val h)), comp_assoc,
          ih (by omega)]
    · exact ih (by omega)

/-- Commutation of a degree-preserving constant `compOps` with a signed slot operator. -/
theorem compOps_comm_signSlotOp (deg : α → ℕ) (P_op S : (α →₀ R) →ₗ[R] (α →₀ R))
    (hP_deg : ∀ c c', c' ∈ (P_op (single c 1)).support → deg c' = deg c)
    (hcomm : P_op.comp S = S.comp P_op) (k : ℕ) (l : Fin m) :
    (compOps (fun _ ↦ P_op) k).comp (signSlotOp deg l S) =
      (signSlotOp deg l S).comp (compOps (fun _ ↦ P_op) k) := by
  induction k with
  | zero => simp [compOps]
  | succ k ih =>
    dsimp only [compOps]; split_ifs with hk
    · rw [comp_assoc, ih, ← comp_assoc, ← comp_assoc]; congr 1
      by_cases hlk : (⟨k, hk⟩ : Fin m) = l
      · subst hlk
        refine lhom_ext_one fun σ ↦ ?_
        simp only [comp_apply, slotOp_single, signSlotOp_single, smul_assoc, one_smul]
        have hlhs : slotOp ⟨k, hk⟩ P_op
            (prefixSign deg ⟨k, hk⟩ σ • (S (single (σ ⟨k, hk⟩) 1)).mapDomain
              (update σ ⟨k, hk⟩)) =
            prefixSign deg ⟨k, hk⟩ σ •
              ((P_op.comp S) (single (σ ⟨k, hk⟩) 1)).mapDomain (update σ ⟨k, hk⟩) := by
          rw [map_zsmul]
          have heq := LinearMap.congr_fun (slotOp_comp ⟨k, hk⟩ P_op S) (single σ 1)
          simp only [comp_apply, slotOp_single, one_smul] at heq
          rw [← heq]; rfl
        have hrhs : signSlotOp deg ⟨k, hk⟩ S ((P_op (single (σ ⟨k, hk⟩) 1)).mapDomain
            (update σ ⟨k, hk⟩)) =
            prefixSign deg ⟨k, hk⟩ σ •
              ((S.comp P_op) (single (σ ⟨k, hk⟩) 1)).mapDomain (update σ ⟨k, hk⟩) := by
          rw [signSlotOp_upd_le deg le_rfl]
          have heq := LinearMap.congr_fun (slotOp_comp ⟨k, hk⟩ S P_op) (single σ 1)
          simp only [comp_apply, slotOp_single, one_smul] at heq
          rw [← heq]; rfl
        rw [hlhs, hrhs, hcomm]
      · exact (signSlotOp_comp_slotOp_of_ne deg (Ne.symm hlk) S P_op hP_deg).symm
    · exact ih

/-- Commutation of a degree-preserving prefix `compOps` (on indices `< k ≤ l`) with a signed
slot operator at slot `l`. -/
theorem compOps_comm_signSlotOp_of_le (deg : α → ℕ) (P_op S : (α →₀ R) →ₗ[R] (α →₀ R))
    (hP_deg : ∀ c c', c' ∈ (P_op (single c 1)).support → deg c' = deg c)
    {k : ℕ} {l : Fin m} (hkl : k ≤ l.val) :
    (compOps (fun _ ↦ P_op) k).comp (signSlotOp deg l S) =
      (signSlotOp deg l S).comp (compOps (fun _ ↦ P_op) k) := by
  induction k with
  | zero => simp [compOps]
  | succ k ih =>
    dsimp only [compOps]; split_ifs with hk
    · rw [comp_assoc, ih (by omega), ← comp_assoc, ← comp_assoc]; congr 1
      have hlk : l ≠ (⟨k, hk⟩ : Fin m) := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      exact (signSlotOp_comp_slotOp_of_ne deg hlk S P_op hP_deg).symm
    · exact ih (by omega)

end Slots

end PaperLib.GroupTheory.Cohomology
