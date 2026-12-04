/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import Mathlib.Algebra.Central.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.SimpleRing.Defs

import PaperLib.RingTheory.ArtinWedderburn.DensitySemisimple.JacobsonWedderburn
import PaperLib.RingTheory.SimpleRing.Primitive
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Opposites
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.CentralSimple.TensorProduct

/-!
# Capelli Identities and Central Simple Algebras of Bounded Dimension

This module defines the Capelli polynomials `capelliFreePoly R m` of degree `2 * m + 1` in the free
associative algebra, establishes their multilinearity, alternating symmetry, and evaluation
properties (`capelliEval`), proves exact vanishing criteria for matrix and endomorphism algebras
(`capelli_matrix_vanishes_iff`, `capelli_end_vanishes_iff`), and proves the Capelli
characterization of central simple algebras of bounded dimension over a field
(`capelliPolynomial_vanishes_iff_boundedDim`).

All results are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PolynomialIdentity.capelliFreePoly`: the `(m + 1)`-st Capelli polynomial of
  degree `2 * m + 1` in `FreeAlgebra R (Fin (m + 1) ⊕ Fin m)`.
* `PaperLib.RingTheory.PolynomialIdentity.capelliEval`: evaluation of the `(m + 1)`-st Capelli
  polynomial on alternating and interleaving tuples in a ring `A`.

## Main results

* `PaperLib.RingTheory.PolynomialIdentity.lift_capelliFreePoly`,
  `PaperLib.RingTheory.PolynomialIdentity.hasUnitWordCoeff_capelliFreePoly`,
  `PaperLib.RingTheory.PolynomialIdentity.satisfiesPoly_capelliFreePoly_iff`: lifting, unit-word
  coefficient, and polynomial-identity satisfaction characterization for `capelliFreePoly`.
* `PaperLib.RingTheory.PolynomialIdentity.capelliEval_perm`,
  `PaperLib.RingTheory.PolynomialIdentity.capelliEval_swap`,
  `PaperLib.RingTheory.PolynomialIdentity.capelliEval_eq_zero_of_eq`,
  `PaperLib.RingTheory.PolynomialIdentity.capelliEval_update_add`,
  `PaperLib.RingTheory.PolynomialIdentity.capelliEval_update_smul`: alternating symmetry and
  coordinatewise multilinearity of `capelliEval`.
* `PaperLib.RingTheory.PolynomialIdentity.capelli_eq_zero_of_finrank_le`: every algebra of
  dimension at most `m` over a field satisfies the `(m + 1)`-st Capelli identity.
* `PaperLib.RingTheory.PolynomialIdentity.capelli_matrix_vanishes_iff`: `Matrix (Fin n) (Fin n) R`
  over a nontrivial commutative ring `R` satisfies `capelliFreePoly R m` iff `n ^ 2 ≤ m`.
* `PaperLib.RingTheory.PolynomialIdentity.capelli_end_vanishes_iff`: `Module.End F V` satisfies
  `capelliFreePoly F m` iff `Module.Finite F V` and `(Module.finrank F V) ^ 2 ≤ m`.
* `PaperLib.RingTheory.PolynomialIdentity.capelliPolynomial_vanishes_iff_boundedDim`: a central
  simple algebra `A` over a field `F` satisfies `capelliFreePoly F m` iff `Module.Finite F A` and
  `Module.finrank F A ≤ m`.

## References

* V. Drensky, *Free Algebras and PI-Algebras*, Springer, Singapore, 2000.
* A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, Mathematical Surveys
  and Monographs **122**, Amer. Math. Soc., Providence, RI, 2005, doi:10.1090/surv/122.
* Yu. P. Razmyslov, *Trace identities of full matrix algebras over a field of characteristic zero*,
  Math. USSR-Izv. **8** (1974), no. 4, 727--760, doi:10.1070/im1974v008n04abeh002126.
* L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics **84**,
  Academic Press, New York, 1980, doi:10.1016/s0079-8169(08)x6032-5.

## Tags

PI-algebra, Capelli polynomial, matrix algebra, endomorphism ring, central simple algebra
-/

public section

namespace PaperLib.RingTheory.PolynomialIdentity

open scoped TensorProduct

/-! ### 1. Tensor multilinearity and list product helpers -/

private theorem multilinear_tensor_eq_zero_of_pure
    {F L A N ι : Type*} [CommSemiring F] [AddCommMonoid L] [Module F L]
    [AddCommMonoid A] [Module F A] [AddCommMonoid N] [Finite ι] [DecidableEq ι]
    (Φ : (ι → L ⊗[F] A) → N)
    (hadd : ∀ (v : ι → L ⊗[F] A) (i : ι) (x y : L ⊗[F] A),
      Φ (Function.update v i (x + y)) = Φ (Function.update v i x) + Φ (Function.update v i y))
    (hpure : ∀ (l : ι → L) (a : ι → A), Φ (fun i ↦ l i ⊗ₜ[F] a i) = 0)
    (v : ι → L ⊗[F] A) : Φ v = 0 := by
  classical
  let instFin : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (S : Finset ι) (w : ι → L ⊗[F] A),
      (∀ i ∉ S, ∃ l a, w i = l ⊗ₜ[F] a) → Φ w = 0 from
    h Finset.univ v fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro w hw; choose l a hla using fun i ↦ hw i (Finset.notMem_empty i)
    rw [show w = fun i ↦ l i ⊗ₜ[F] a i from funext hla]; exact hpure l a
  | @insert x S _ ih =>
    intro w hw
    have htail : ∀ t : L ⊗[F] A, Φ (Function.update w x t) = 0 := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul l₀ a₀ =>
        refine ih _ fun i hi ↦ ?_
        by_cases hix : i = x
        · subst hix; exact ⟨l₀, a₀, by simp⟩
        · simpa [Function.update_of_ne hix] using
            hw i fun hm ↦ hi ((Finset.mem_insert.mp hm).resolve_left hix)
      | add t₁ t₂ ht₁ ht₂ => rw [hadd, ht₁, ht₂, add_zero]
    simpa using htail (w x)

private theorem list_prod_map_update_add {ι A : Type*} [DecidableEq ι] [Semiring A]
    (v : ι → A) (k : ι) (x y : A) :
    ∀ {l : List ι}, l.Nodup → k ∈ l →
      (l.map (Function.update v k (x + y))).prod =
        (l.map (Function.update v k x)).prod + (l.map (Function.update v k y)).prod
  | [], _, hk => absurd hk List.not_mem_nil
  | a :: as, hnd, hk => by
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    by_cases hak : a = k
    · subst hak
      have hcongr : ∀ z : A, as.map (Function.update v a z) = as.map v := fun z ↦
        List.map_congr_left fun b hb ↦ Function.update_of_ne (ne_of_mem_of_not_mem hb ha_not) z v
      simp only [List.map_cons, List.prod_cons, Function.update_self, hcongr, add_mul]
    · have ih := list_prod_map_update_add v k x y has_nd
        ((List.mem_cons.mp hk).resolve_left (Ne.symm hak))
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hak, ih, mul_add]

private theorem list_prod_tmul_map {F L A ι : Type*} [CommSemiring F] [Semiring L]
    [Algebra F L] [Semiring A] [Algebra F A] (l : ι → L) (a : ι → A) :
    ∀ xs : List ι,
      (xs.map fun i ↦ l i ⊗ₜ[F] a i).prod = (xs.map l).prod ⊗ₜ[F] (xs.map a).prod
  | [] => by simp [Algebra.TensorProduct.one_def]
  | x :: xs => by
    simp only [List.map_cons, List.prod_cons, list_prod_tmul_map l a xs,
      Algebra.TensorProduct.tmul_mul_tmul]

/-! ### 2. Capelli polynomials and basic symmetries -/

section Capelli

private def capelliList {α : Type*} : (m : ℕ) → (Fin (m + 1) → α) → (Fin m → α) → List α
  | 0, x, _ => [x 0]
  | m + 1, x, y => x 0 :: y 0 :: capelliList m (x ∘ Fin.succ) (y ∘ Fin.succ)

private theorem capelliList_prod_eq {α : Type*} [Monoid α] :
    ∀ (m : ℕ) (x : Fin (m + 1) → α) (y : Fin m → α), (capelliList m x y).prod =
      (List.ofFn fun i : Fin m ↦ x i.castSucc * y i).prod * x (Fin.last m)
  | 0, x, _ => by simp [capelliList]
  | m + 1, x, y => by
    simp only [capelliList, List.prod_cons, capelliList_prod_eq m, List.ofFn_succ,
      Fin.castSucc_zero, mul_assoc]; rfl

private theorem capelliList_map {α β : Type*} (f : α → β) :
    ∀ (m : ℕ) (x : Fin (m + 1) → α) (y : Fin m → α),
      (capelliList m x y).map f = capelliList m (f ∘ x) (f ∘ y)
  | 0, _, _ => rfl
  | m + 1, x, y => by simp [capelliList, capelliList_map f m]; rfl

private theorem capelliList_inj {α : Type*} :
    ∀ {m : ℕ} {x₁ x₂ : Fin (m + 1) → α} {y₁ y₂ : Fin m → α},
      capelliList m x₁ y₁ = capelliList m x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂
  | 0, _, _, _, _, h => by
    simp only [capelliList, List.cons.injEq, and_true] at h
    exact ⟨funext fun i ↦ by rw [Fin.eq_zero i, h], funext fun i ↦ Fin.elim0 i⟩
  | m + 1, _, _, _, _, h => by
    simp only [capelliList, List.cons.injEq] at h; obtain ⟨hx, hy, htail⟩ := h
    obtain ⟨hxt, hyt⟩ := capelliList_inj htail
    exact ⟨funext (Fin.cases hx (congrFun hxt)), funext (Fin.cases hy (congrFun hyt))⟩

private theorem capelliList_nodup {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    (capelliList m (Sum.inl ∘ σ) Sum.inr).Nodup := by
  have hin : ∀ (k : ℕ) (a : Fin (k + 1) → Fin (m + 1)) (b : Fin k → Fin m) z,
      z ∈ capelliList k (Sum.inl ∘ a) (Sum.inr ∘ b) →
        (∃ i, z = Sum.inl (a i)) ∨ (∃ j, z = Sum.inr (b j)) := by
    intro k; induction k with
    | zero =>
      intro a b z hz; simp only [capelliList, List.mem_singleton] at hz; exact Or.inl ⟨0, hz⟩
    | succ k ih =>
      intro a b z hz; simp only [capelliList, List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · rcases ih (a ∘ Fin.succ) (b ∘ Fin.succ) z hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
        exacts [Or.inl ⟨i.succ, rfl⟩, Or.inr ⟨j.succ, rfl⟩]
  suffices h : ∀ (k : ℕ) (x : Fin (k + 1) → Fin (m + 1)) (y : Fin k → Fin m),
      Function.Injective x → Function.Injective y →
      (capelliList k (Sum.inl ∘ x) (Sum.inr ∘ y)).Nodup from
    h m σ id σ.injective Function.injective_id
  intro k; induction k with
  | zero => intro x _ _ _; simp [capelliList]
  | succ k ih =>
    intro x y hx hy
    have hnd := ih (x ∘ Fin.succ) (y ∘ Fin.succ)
      (hx.comp (Fin.succ_injective _)) (hy.comp (Fin.succ_injective _))
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
    · intro hz; rcases List.mem_cons.mp hz with h0 | hz
      · cases h0
      · rcases hin k (x ∘ Fin.succ) (y ∘ Fin.succ) _ hz with ⟨i, hi⟩ | ⟨j, hj⟩
        · exact (Fin.succ_ne_zero i).symm (hx (Sum.inl.inj hi))
        · cases hj
    · intro hz; rcases hin k (x ∘ Fin.succ) (y ∘ Fin.succ) _ hz with ⟨i, hi⟩ | ⟨j, hj⟩
      · cases hi
      · exact (Fin.succ_ne_zero j).symm (hy (Sum.inr.inj hj))

private theorem capelliList_mem {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (m + 1) ⊕ Fin m) : u ∈ capelliList m (Sum.inl ∘ σ) Sum.inr := by
  suffices h : ∀ (j : ℕ) (x : Fin (j + 1) → Fin (m + 1)) (y : Fin j → Fin m),
      (∀ i : Fin (j + 1), Sum.inl (x i) ∈ capelliList j (Sum.inl ∘ x) (Sum.inr ∘ y)) ∧
      (∀ i : Fin j, Sum.inr (y i) ∈ capelliList j (Sum.inl ∘ x) (Sum.inr ∘ y)) by
    rcases u with k | j
    · exact σ.apply_symm_apply k ▸ (h m σ id).1 (σ.symm k)
    · exact (h m σ id).2 j
  intro j; induction j with
  | zero => intro x _; exact ⟨fun i ↦ by simp [capelliList, Fin.eq_zero i], fun i ↦ Fin.elim0 i⟩
  | succ j ih =>
    intro x y; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((ih _ _).1 i')),
      List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((ih _ _).2 i'))]

private theorem capelliList_snoc {α : Type*} :
    ∀ (k : ℕ) (a : Fin (k + 1) → α) (b : Fin k → α) (u v : α),
      capelliList k a b ++ [v, u] = capelliList (k + 1) (Fin.snoc a u) (Fin.snoc b v)
  | 0, a, b, u, v => by
    simp only [capelliList, List.cons_append, List.nil_append]
    rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last,
      Function.comp_apply, Fin.succ_last, Fin.snoc_last]
  | k + 1, a, b, u, v => by
    have hcases : ∀ {n : ℕ} (f : Fin (n + 1) → α) (w : α),
        Fin.cases (motive := fun _ ↦ α) (f 0) (Fin.snoc (α := fun _ ↦ α) (f ∘ Fin.succ) w) =
          Fin.snoc (α := fun _ ↦ α) f w := fun {n} f w ↦ funext fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change Fin.cases (motive := fun _ ↦ α) (f 0)
            (Fin.snoc (α := fun _ ↦ α) (f ∘ Fin.succ) w) (Fin.last n).succ =
          Fin.snoc (α := fun _ ↦ α) f w (Fin.last (n + 1))
        rw [Fin.cases_succ, Fin.snoc_last, Fin.snoc_last]
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [Fin.castSucc_zero, Fin.cases_zero,
            show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
        · rw [← Fin.succ_castSucc, Fin.cases_succ, Fin.snoc_castSucc, Function.comp_apply,
            Fin.succ_castSucc, Fin.snoc_castSucc]
    change a 0 :: b 0 :: (capelliList k (a ∘ Fin.succ) (b ∘ Fin.succ) ++ [v, u]) = _
    rw [capelliList_snoc k (a ∘ Fin.succ) (b ∘ Fin.succ) u v]
    change capelliList (k + 2) (Fin.cases (a 0) (Fin.snoc (a ∘ Fin.succ) u))
      (Fin.cases (b 0) (Fin.snoc (b ∘ Fin.succ) v)) =
      capelliList (k + 2) (Fin.snoc a u) (Fin.snoc b v)
    rw [hcases a u, hcases b v]

private theorem capelliList_reverse {α : Type*} :
    ∀ (m : ℕ) (x : Fin (m + 1) → α) (y : Fin m → α),
      (capelliList m x y).reverse = capelliList m (x ∘ Fin.rev) (y ∘ Fin.rev)
  | 0, _, _ => rfl
  | m + 1, x, y => by
    have ih := capelliList_reverse m (x ∘ Fin.succ) (y ∘ Fin.succ)
    simp only [capelliList, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [ih, capelliList_snoc m ((x ∘ Fin.succ) ∘ Fin.rev) ((y ∘ Fin.succ) ∘ Fin.rev) (x 0) (y 0)]
    change capelliList (m + 1) _ _ = capelliList (m + 1) (x ∘ Fin.rev) (y ∘ Fin.rev)
    refine congrArg₂ (capelliList (m + 1)) (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · by_cases hi : i.1 < m + 1
      · rw [show i = (⟨i.1, hi⟩ : Fin (m + 1)).castSucc from rfl,
          Fin.snoc_castSucc (α := fun _ ↦ α)]
        exact congrArg x (Fin.ext (by simp [Fin.val_rev]; omega))
      · rw [show i = Fin.last (m + 1) from Fin.ext (by dsimp [Fin.last]; omega), Fin.snoc_last,
          Function.comp_apply, Fin.rev_last]
    · by_cases hj : j.1 < m
      · rw [show j = (⟨j.1, hj⟩ : Fin m).castSucc from rfl,
          Fin.snoc_castSucc (α := fun _ ↦ α)]
        exact congrArg y (Fin.ext (by simp [Fin.val_rev]; omega))
      · rw [show j = Fin.last m from Fin.ext (by dsimp [Fin.last]; omega), Fin.snoc_last,
          Function.comp_apply, Fin.rev_last]

/-- The Capelli polynomial $C_{m+1}(x_0, \dots, x_m; y_0, \dots, y_{m-1})$ of degree
`2 * m + 1`. -/
noncomputable def capelliFreePoly (R : Type*) [CommRing R] (m : ℕ) :
    FreeAlgebra R (Fin (m + 1) ⊕ Fin m) :=
  ∑ σ : Equiv.Perm (Fin (m + 1)),
    (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn fun i : Fin m ↦
        FreeAlgebra.ι R (Sum.inl (σ i.castSucc)) * FreeAlgebra.ι R (Sum.inr i)).prod *
          FreeAlgebra.ι R (Sum.inl (σ (Fin.last m))))

/-- Definitional formula for `capelliFreePoly`. -/
theorem capelliFreePoly_def (R : Type*) [CommRing R] (m : ℕ) :
    capelliFreePoly R m =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          ((List.ofFn fun i : Fin m ↦
            FreeAlgebra.ι R (Sum.inl (σ i.castSucc)) * FreeAlgebra.ι R (Sum.inr i)).prod *
              FreeAlgebra.ι R (Sum.inl (σ (Fin.last m)))) := by unfold capelliFreePoly; rfl

/-- At `m = 0`, `capelliFreePoly R 0` simplifies to `FreeAlgebra.ι R (Sum.inl 0)`. -/
@[simp]
theorem capelliFreePoly_zero (R : Type*) [CommRing R] :
    capelliFreePoly R 0 = FreeAlgebra.ι R (Sum.inl 0) := by
  rw [capelliFreePoly_def, Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin 1))
    (Finset.mem_univ _) fun σ _ hσ ↦ absurd (Subsingleton.elim σ 1) hσ]
  simp [Fin.last]

/-- Evaluation of the Capelli polynomial $C_{m+1}$ in a ring `A`. -/
def capelliEval {A : Type*} [Ring A] (m : ℕ)
    (x : Fin (m + 1) → A) (y : Fin m → A) : A :=
  ∑ σ : Equiv.Perm (Fin (m + 1)),
    (Equiv.Perm.sign σ : ℤ) •
      ((List.ofFn fun i : Fin m ↦ x (σ i.castSucc) * y i).prod * x (σ (Fin.last m)))

/-- Definitional formula for `capelliEval`. -/
theorem capelliEval_def {A : Type*} [Ring A] (m : ℕ)
    (x : Fin (m + 1) → A) (y : Fin m → A) :
    capelliEval m x y =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℤ) •
          ((List.ofFn fun i : Fin m ↦ x (σ i.castSucc) * y i).prod *
            x (σ (Fin.last m))) := by unfold capelliEval; rfl

/-- At `m = 0`, `capelliEval 0 x y` simplifies to `x 0`. -/
@[simp]
theorem capelliEval_zero {A : Type*} [Ring A]
    (x : Fin 1 → A) (y : Fin 0 → A) :
    capelliEval 0 x y = x 0 := by
  rw [capelliEval_def, Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin 1))
    (Finset.mem_univ _) fun σ _ hσ ↦ absurd (Subsingleton.elim σ 1) hσ]
  simp [Fin.last]

private theorem capelliEval_eq_sum_capelliList {A : Type*} [Ring A]
    (m : ℕ) (x : Fin (m + 1) → A) (y : Fin m → A) :
    capelliEval m x y =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℤ) • (capelliList m (x ∘ σ) y).prod := by
  rw [capelliEval_def]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [capelliList_prod_eq]; rfl

/-- Lifting `capelliFreePoly R m` to `A` along `v` computes `capelliEval`. -/
@[simp]
theorem lift_capelliFreePoly {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (m : ℕ)
    (v : Fin (m + 1) ⊕ Fin m → A) :
    FreeAlgebra.lift R v (capelliFreePoly R m) =
      capelliEval m (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  rw [capelliFreePoly_def, capelliEval_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_zsmul, map_mul, map_list_prod, List.map_ofFn]; congr 1; simp [Function.comp_def]

/-- `capelliFreePoly R m` has a unit word coefficient (at the identity word). -/
theorem hasUnitWordCoeff_capelliFreePoly (R : Type*) [CommRing R] (m : ℕ) :
    (capelliFreePoly R m).HasUnitWordCoeff := by
  classical
  refine FreeAlgebra.hasUnitWordCoeff_iff.mpr
    ⟨FreeMonoid.ofList (capelliList m (Sum.inl ∘ (1 : Equiv.Perm (Fin (m + 1)))) Sum.inr), ?_⟩
  rw [capelliFreePoly_def]
  have hword : ∀ σ : Equiv.Perm (Fin (m + 1)), ((List.ofFn fun i : Fin m ↦
      FreeAlgebra.ι R (Sum.inl (σ i.castSucc)) * FreeAlgebra.ι R (Sum.inr i)).prod *
        FreeAlgebra.ι R (Sum.inl (σ (Fin.last m)))) =
      ((capelliList m (Sum.inl ∘ σ) Sum.inr).map (FreeAlgebra.ι R)).prod :=
    fun σ ↦ by rw [capelliList_map, capelliList_prod_eq]; rfl
  simp_rw [hword, FreeAlgebra.wordCoeff_sum, ← Int.cast_smul_eq_zsmul R,
    FreeAlgebra.wordCoeff_smul, FreeAlgebra.wordCoeff_list_prod_map_ι]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
  · simp
  · intro σ _ hσ
    have hne : capelliList m (Sum.inl ∘ (1 : Equiv.Perm (Fin (m + 1)))) Sum.inr ≠
        capelliList m (Sum.inl ∘ σ) Sum.inr := fun h ↦ hσ <| by
      have h1 := (capelliList_inj h).1
      ext i; exact Fin.val_eq_of_eq (Sum.inl.inj (congrFun h1 i).symm)
    change (Equiv.Perm.sign σ : R) •
      (if capelliList m (Sum.inl ∘ (1 : Equiv.Perm (Fin (m + 1)))) Sum.inr =
          capelliList m (Sum.inl ∘ σ) Sum.inr then (1 : R) else 0) = 0
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- Permuting the `x`-arguments in `capelliEval` scales by `Equiv.Perm.sign τ`. -/
theorem capelliEval_perm {A : Type*} [Ring A] {m : ℕ}
    (τ : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → A) (y : Fin m → A) :
    capelliEval m (x ∘ τ) y = (Equiv.Perm.sign τ : ℤ) • capelliEval m x y := by
  rw [capelliEval_eq_sum_capelliList, capelliEval_eq_sum_capelliList, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  change (Equiv.Perm.sign σ : ℤ) • (capelliList m ((x ∘ τ) ∘ σ) y).prod =
    (Equiv.Perm.sign τ : ℤ) •
      ((Equiv.Perm.sign (τ * σ) : ℤ) • (capelliList m (x ∘ ⇑(τ * σ)) y).prod)
  rw [Equiv.Perm.sign_mul, Units.val_mul, ← mul_smul, ← mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_mul]; rfl

/-- Swapping two distinct `x`-arguments in `capelliEval` negates the result. -/
theorem capelliEval_swap {A : Type*} [Ring A] {m : ℕ}
    {i j : Fin (m + 1)} (hij : i ≠ j) (x : Fin (m + 1) → A) (y : Fin m → A) :
    capelliEval m (x ∘ Equiv.swap i j) y = - capelliEval m x y := by
  rw [capelliEval_perm, Equiv.Perm.sign_swap hij]; simp

/-- `capelliEval` vanishes whenever two distinct `x`-arguments are equal. -/
theorem capelliEval_eq_zero_of_eq {A : Type*} [Ring A] {m : ℕ}
    {x : Fin (m + 1) → A} {i j : Fin (m + 1)} (hij : i ≠ j) (hxy : x i = x j)
    (y : Fin m → A) : capelliEval m x y = 0 := by
  rw [capelliEval_eq_sum_capelliList]
  let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i j
  refine Finset.sum_involution (fun σ _ ↦ τ * σ) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro σ _
    have hcomp : x ∘ (τ * σ) = x ∘ σ := by
      ext k; dsimp [τ]
      rcases eq_or_ne (σ k) i with h1 | h1
      · rw [h1, Equiv.swap_apply_left, hxy]
      · rcases eq_or_ne (σ k) j with h2 | h2
        · rw [h2, Equiv.swap_apply_right, hxy]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hcomp, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, Units.val_mul]; simp [neg_smul]
  · intro σ _ _ h; have h1 : τ = 1 := mul_right_cancel (b := σ) (h.trans (one_mul σ).symm)
    exact hij (by simpa [τ] using (congrFun (congrArg DFunLike.coe h1) i).symm)
  · intro σ _; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

private theorem capelliList_update_inl {α : Type*} {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (x : Fin (m + 1) → α) (y : Fin m → α) (k : Fin (m + 1)) (z : α) :
    capelliList m ((Function.update x k z) ∘ σ) y =
      (capelliList m (Sum.inl ∘ σ) Sum.inr).map
        (Function.update (Sum.elim x y) (Sum.inl k) z) := by
  rw [capelliList_map]
  refine congrArg₂ (capelliList m) (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · simp only [Function.comp_apply, Function.update_apply, Sum.inl.injEq, Sum.elim_inl]
  · simp only [Function.comp_apply, Function.update_apply, reduceCtorEq, ↓reduceIte, Sum.elim_inr]

/-- Additivity of `capelliEval` in each `x`-coordinate. -/
theorem capelliEval_update_add {A : Type*} [Ring A] {m : ℕ}
    (x : Fin (m + 1) → A) (k : Fin (m + 1)) (a b : A) (y : Fin m → A) :
    capelliEval m (Function.update x k (a + b)) y =
      capelliEval m (Function.update x k a) y +
        capelliEval m (Function.update x k b) y := by
  classical
  rw [capelliEval_eq_sum_capelliList, capelliEval_eq_sum_capelliList,
    capelliEval_eq_sum_capelliList, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp_rw [capelliList_update_inl]
  rw [list_prod_map_update_add (Sum.elim x y) (Sum.inl k) a b
    (capelliList_nodup σ) (capelliList_mem σ _), smul_add]

/-- `R`-homogeneity of `capelliEval` in each `x`-coordinate. -/
theorem capelliEval_update_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {m : ℕ}
    (x : Fin (m + 1) → A) (k : Fin (m + 1)) (r : R) (a : A) (y : Fin m → A) :
    capelliEval m (Function.update x k (r • a)) y =
      r • capelliEval m (Function.update x k a) y := by
  classical
  rw [capelliEval_eq_sum_capelliList, capelliEval_eq_sum_capelliList, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [smul_comm]; congr 1
  have hmul : ∀ {l : List (Fin (m + 1) ⊕ Fin m)} (v : Fin (m + 1) ⊕ Fin m → A)
      (u : Fin (m + 1) ⊕ Fin m), u ∈ l → l.Nodup →
      (l.map (Function.update v u (r • a))).prod = r • (l.map (Function.update v u a)).prod := by
    intro l v u hu hnd; induction l with
    | nil => exact absurd hu List.not_mem_nil
    | cons h t ih =>
      obtain ⟨hh_not, ht_nd⟩ := List.nodup_cons.mp hnd
      by_cases huh : h = u
      · subst huh
        have hc : ∀ z : A, t.map (Function.update v h z) = t.map v := fun z ↦
          List.map_congr_left fun b hb ↦ by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem hb hh_not)]
        simp only [List.map_cons, List.prod_cons, Function.update_self, hc, smul_mul_assoc]
      · simp only [List.map_cons, List.prod_cons, Function.update_of_ne huh,
          ih ((List.mem_cons.mp hu).resolve_left (Ne.symm huh)) ht_nd, mul_smul_comm]
  simp_rw [capelliList_update_inl]
  exact hmul (Sum.elim x y) (Sum.inl k) (capelliList_mem σ _) (capelliList_nodup σ)

/-- Characterization of `Algebra.SatisfiesPoly R A (capelliFreePoly R m)` via `capelliEval`. -/
theorem satisfiesPoly_capelliFreePoly_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (m : ℕ) :
    Algebra.SatisfiesPoly R A (capelliFreePoly R m) ↔
      ∀ (x : Fin (m + 1) → A) (y : Fin m → A), capelliEval m x y = 0 := by
  rw [Algebra.satisfiesPoly_iff]; constructor
  · intro h x y; simpa [Function.comp_def] using h (Sum.elim x y)
  · intro h v; rw [lift_capelliFreePoly]; exact h (v ∘ Sum.inl) (v ∘ Sum.inr)

/-! ### 3. Vanishing on finite-dimensional, matrix, and endomorphism algebras -/

private theorem capelli_eq_zero_of_basis {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Fintype ι] (b : Module.Basis ι R A) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    Algebra.SatisfiesPoly R A (capelliFreePoly R m) := by
  classical
  rw [satisfiesPoly_capelliFreePoly_iff]; intro x y
  let Φ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ A) A :=
    MultilinearMap.mk' (fun w ↦ capelliEval m w y)
      (fun w k a c ↦ capelliEval_update_add w k a c y)
      (fun w k r a ↦ capelliEval_update_smul w k r a y)
  have hx_repr : x = fun k ↦ ∑ i : ι, b.repr (x k) i • b i := funext fun k ↦ (b.sum_repr (x k)).symm
  change Φ x = 0
  rw [hx_repr, Φ.map_sum_finset (fun k i ↦ b.repr (x k) i • b i) (fun _ ↦ Finset.univ)]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  rw [Φ.map_smul_univ (fun k ↦ b.repr (x k) (f k)) (fun k ↦ b (f k))]
  obtain ⟨i, j, hij, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin]; omega)
  rw [show Φ (fun k ↦ b (f k)) = capelliEval m (fun k ↦ b (f k)) y from rfl,
    capelliEval_eq_zero_of_eq hij (congrArg b hfeq) y, smul_zero]

/-- **Capelli identity on finite-dimensional algebras**: if `Module.finrank F A ≤ m`, then
`A` satisfies `capelliFreePoly F m`. -/
theorem capelli_eq_zero_of_finrank_le
    {F A : Type*} [Field F] [Ring A] [Algebra F A] [Module.Finite F A]
    {m : ℕ} (hfin : Module.finrank F A ≤ m) :
    Algebra.SatisfiesPoly F A (capelliFreePoly F m) :=
  capelli_eq_zero_of_basis (Module.finBasis F A) (by simpa using hfin)

private theorem capelliList_matrix_single {R : Type*} [CommRing R] {n : ℕ} :
    ∀ (m : ℕ) (x : Fin (m + 1) → Fin n × Fin n) (y : Fin m → Fin n × Fin n),
      (capelliList m (fun k ↦ Matrix.single (x k).1 (x k).2 (1 : R))
        (fun j ↦ Matrix.single (y j).1 (y j).2 (1 : R))).prod =
      if (∀ j : Fin m, (x j.castSucc).2 = (y j).1 ∧ (y j).2 = (x j.succ).1) then
        Matrix.single (x 0).1 (x (Fin.last m)).2 (1 : R)
      else 0
  | 0, x, _ => by simp [capelliList]
  | m + 1, x, y => by
    have ih := capelliList_matrix_single (R := R) m (x ∘ Fin.succ) (y ∘ Fin.succ)
    change Matrix.single (x 0).1 (x 0).2 (1 : R) * (Matrix.single (y 0).1 (y 0).2 (1 : R) *
      (capelliList m (fun k ↦ Matrix.single ((x ∘ Fin.succ) k).1 ((x ∘ Fin.succ) k).2 (1 : R))
        (fun j ↦ Matrix.single ((y ∘ Fin.succ) j).1 ((y ∘ Fin.succ) j).2 (1 : R))).prod) = _
    by_cases h0 : (x 0).2 = (y 0).1
    · rw [← mul_assoc, h0, Matrix.single_mul_single_same, one_mul, ih]
      split_ifs with htail hall₁ hall₂
      · dsimp only [Function.comp_apply]
        rw [← (hall₁ 0).2, Matrix.single_mul_single_same, one_mul, Fin.succ_last]
      · by_cases h1 : (y 0).2 = (x (Fin.succ 0)).1
        · exfalso; refine hall₁ fun j ↦ ?_
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact ⟨h0, h1⟩
          · have hj := htail j'; dsimp only [Function.comp_apply] at hj
            rw [← Fin.succ_castSucc]; exact hj
        · dsimp only [Function.comp_apply]
          exact Matrix.single_mul_single_of_ne (1 : R) (x 0).1 (y 0).2 (x (Fin.succ 0)).1 h1 (1 : R)
      · exfalso; refine htail fun j ↦ ?_
        dsimp only [Function.comp_apply]; rw [Fin.succ_castSucc]; exact hall₂ j.succ
      · rw [mul_zero]
    · rw [← mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h0, zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (h 0).1 h0).symm

/-- **Capelli vanishing on matrix rings**: `Matrix (Fin n) (Fin n) R` satisfies
`capelliFreePoly R m` iff `n ^ 2 ≤ m`. -/
theorem capelli_matrix_vanishes_iff
    (R : Type*) [CommRing R] [Nontrivial R] (n m : ℕ) :
    Algebra.SatisfiesPoly R (Matrix (Fin n) (Fin n) R) (capelliFreePoly R m) ↔ n ^ 2 ≤ m := by
  constructor
  · intro hsat; by_contra hlt
    have hm : m + 1 ≤ n ^ 2 := Nat.lt_of_not_ge hlt
    let e : Fin (m + 1) → Fin n × Fin n := fun k ↦
      finProdFinEquiv.symm ⟨k.1, by rw [← sq]; exact Nat.lt_of_lt_of_le k.2 hm⟩
    have he_inj : Function.Injective e := fun a b hab ↦
      Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (finProdFinEquiv.symm.injective hab))
    let x : Fin (m + 1) → Matrix (Fin n) (Fin n) R := fun k ↦ Matrix.single (e k).1 (e k).2 1
    let y : Fin m → Matrix (Fin n) (Fin n) R := fun j ↦
      Matrix.single (e j.castSucc).2 (e j.succ).1 1
    have hval := (satisfiesPoly_capelliFreePoly_iff m).mp hsat x y
    rw [capelliEval_eq_sum_capelliList] at hval
    have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)), σ ≠ 1 →
        (capelliList m (x ∘ σ) y).prod = 0 := fun σ hσ ↦ by
      have hsingle := capelliList_matrix_single (R := R) m (e ∘ σ)
        (fun j ↦ ((e j.castSucc).2, (e j.succ).1))
      dsimp only [Function.comp_apply] at hsingle
      change (capelliList m (fun k ↦ Matrix.single (e (σ k)).1 (e (σ k)).2 (1 : R))
        (fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 (1 : R))).prod = 0
      rw [hsingle]; split_ifs with hc
      · exfalso; apply hσ; refine Equiv.ext fun k ↦ ?_; change σ k = k
        have hfix_mid : ∀ (k : Fin (m + 1)), 0 < k.1 → k.1 < m → σ k = k := fun k hk0 hkm ↦ by
          have h1 := (hc ⟨k.1, hkm⟩).1; have h2 := (hc ⟨k.1 - 1, by omega⟩).2
          rw [show (⟨k.1 - 1, by omega⟩ : Fin m).succ = k from Fin.ext (by dsimp; omega)] at h2
          exact he_inj (Prod.ext h2.symm h1)
        have h0_or : σ 0 = 0 ∨ σ 0 = Fin.last m := by
          by_contra hno; push Not at hno
          have hpos : 0 < (σ 0).1 := Nat.pos_of_ne_zero fun h ↦ hno.1 (Fin.ext h)
          have hltm : (σ 0).1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ 0).2)
            fun h ↦ hno.2 (Fin.ext h)
          exact Fin.ne_of_lt hpos (σ.injective (hfix_mid (σ 0) hpos hltm).symm)
        rcases h0_or with h0 | h0
        · by_cases hk0 : k.1 = 0
          · rw [show k = 0 from Fin.ext hk0, h0]
          · by_cases hkm : k.1 = m
            · have hk_last : k = Fin.last m := Fin.ext hkm
              by_contra hne
              have hltm : (σ (Fin.last m)).1 < m := Nat.lt_of_le_of_ne
                (Nat.le_of_lt_succ (σ _).2) fun h ↦ hne (hk_last ▸ Fin.ext h)
              by_cases hz : (σ (Fin.last m)).1 = 0
              · have h0m := congrArg Fin.val (σ.injective (h0.trans (Fin.ext hz).symm))
                simp only [Fin.val_last, Fin.val_zero] at h0m; omega
              · have h0m := congrArg Fin.val (σ.injective
                  (hfix_mid (σ (Fin.last m)) (Nat.pos_of_ne_zero hz) hltm).symm)
                simp only [Fin.val_last] at h0m; omega
            · exact hfix_mid k (Nat.pos_of_ne_zero hk0) (by omega)
        · have hm_pos : 1 ≤ m := by
            by_contra hm0; have hm0' : m = 0 := by omega
            subst hm0'; exact hσ (Equiv.ext fun i ↦ (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm)
          have hlast0 : σ (Fin.last m) = 0 := by
            by_contra hne; have hpos : 0 < (σ (Fin.last m)).1 :=
              Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
            by_cases hlm : (σ (Fin.last m)).1 = m
            · have h0m := congrArg Fin.val
                (σ.injective (h0.trans (Fin.ext (by rw [Fin.val_last]; exact hlm)).symm))
              simp only [Fin.val_zero, Fin.val_last] at h0m; omega
            · have h0m := congrArg Fin.val
                (σ.injective (hfix_mid (σ (Fin.last m)) hpos (by omega)).symm)
              simp only [Fin.val_last] at h0m; omega
          have hf1 := (hc ⟨0, hm_pos⟩).1; have hf2 := (hc ⟨m - 1, by omega⟩).2
          have hsnd : (e (Fin.last m)).2 = (e 0).2 := by simpa [h0] using hf1
          rw [show (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m from
            Fin.ext (by dsimp; omega), hlast0] at hf2
          have h0m := congrArg Fin.val (he_inj (Prod.ext hf2 hsnd))
          simp only [Fin.val_last, Fin.val_zero] at h0m; omega
      · rfl
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))
      (fun σ _ hσ ↦ by rw [hterm σ hσ, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ 1) h)] at hval
    have hone : (capelliList m (x ∘ (1 : Equiv.Perm (Fin (m + 1)))) y).prod =
        Matrix.single (e 0).1 (e (Fin.last m)).2 (1 : R) := by
      have hsingle := capelliList_matrix_single (R := R) m e
        (fun j ↦ ((e j.castSucc).2, (e j.succ).1))
      dsimp only at hsingle
      change (capelliList m (fun k ↦ Matrix.single (e k).1 (e k).2 (1 : R))
        (fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 (1 : R))).prod = _
      rw [hsingle]; simp
    rw [Equiv.Perm.sign_one, Units.val_one, one_zsmul, hone] at hval
    have h10 := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M (e 0).1 (e (Fin.last m)).2) hval
    simp at h10
  · intro hle
    exact capelli_eq_zero_of_basis (Matrix.stdBasis R (Fin n) (Fin n)) (by simpa [sq] using hle)

private theorem finite_and_finrank_le_of_not_exists_linearIndependent
    {D M : Type*} [DivisionRing D] [AddCommGroup M] [Module D M] {m : ℕ}
    (hno : ¬ ∃ v : Fin (m + 1) → M, LinearIndependent D v) :
    Module.Finite D M ∧ Module.finrank D M ≤ m := by
  have hrank : Module.rank D M < ((m + 1 : ℕ) : Cardinal) := by
    by_contra hge; exact hno (exists_linearIndependent_of_le_rank (not_lt.mp hge))
  have hfin : Module.Finite D M :=
    Module.rank_lt_aleph0_iff.mp (lt_trans hrank (Cardinal.natCast_lt_aleph0 (n := m + 1)))
  refine ⟨hfin, ?_⟩
  rw [← Module.finrank_eq_rank] at hrank; exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hrank)

/-- **Capelli vanishing on endomorphism rings**: `Module.End F V` satisfies `capelliFreePoly F m`
iff `V` is finite-dimensional and `Module.finrank F V ^ 2 ≤ m`. -/
theorem capelli_end_vanishes_iff
    (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (m : ℕ) :
    Algebra.SatisfiesPoly F (Module.End F V) (capelliFreePoly F m) ↔
      Module.Finite F V ∧ Module.finrank F V ^ 2 ≤ m := by
  constructor
  · intro hsat
    have hfin : Module.Finite F V := by
      by_contra hinf
      obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (show ((m + 1 : ℕ) : Cardinal) ≤
        Module.rank F V from by
          by_contra hlt; exact hinf (Module.rank_lt_aleph0_iff.mp
            (lt_trans (not_le.mp hlt) (Cardinal.natCast_lt_aleph0 (n := m + 1)))))
      let W := Submodule.span F (Set.range v)
      have hv_basis : Module.Basis (Fin (m + 1)) F W := Module.Basis.span hv
      obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
      let proj := W.projectionOnto W' hcompl
      let ιEnd : Module.End F W → Module.End F V := fun T ↦ W.subtype.comp (T.comp proj)
      have hproj : ∀ w : W, proj (w : V) = w := Submodule.projectionOnto_apply_left hcompl
      have hι_mul : ∀ T₁ T₂, ιEnd (T₁ * T₂) = ιEnd T₁ * ιEnd T₂ := fun T₁ T₂ ↦ LinearMap.ext
        fun x ↦ by change (T₁ (T₂ (proj x)) : V) = T₁ (proj ((T₂ (proj x) : W) : V)); rw [hproj]
      have hι_inj : Function.Injective ιEnd := fun T₁ T₂ h ↦ by
        ext ⟨w, hw⟩; have hw_eq := congrArg (fun f : Module.End F V ↦ f w) h
        change (T₁ (proj ((⟨w, hw⟩ : W) : V)) : V) = (T₂ (proj ((⟨w, hw⟩ : W) : V)) : V) at hw_eq
        rw [hproj] at hw_eq; exact hw_eq
      have hι_prod : ∀ l : List (Module.End F W), l ≠ [] → ιEnd l.prod = (l.map ιEnd).prod :=
        List.rec (fun h ↦ absurd rfl h) fun T ts ih _ ↦ by
          cases ts with
          | nil => simp
          | cons T' Ts =>
            rw [List.prod_cons, List.map_cons, List.prod_cons, hι_mul]
            congr 1; exact ih (List.cons_ne_nil T' Ts)
      have hW_sat : Algebra.SatisfiesPoly F (Module.End F W) (capelliFreePoly F m) := by
        rw [satisfiesPoly_capelliFreePoly_iff]; intro x y; apply hι_inj
        have hzero := (satisfiesPoly_capelliFreePoly_iff m).mp hsat (ιEnd ∘ x) (ιEnd ∘ y)
        rw [capelliEval_eq_sum_capelliList] at hzero ⊢
        let fAdd : Module.End F W →+ Module.End F V :=
          { toFun := ιEnd
            map_zero' := by ext u; simp [ιEnd]
            map_add' := fun T₁ T₂ ↦ by ext u; simp [ιEnd] }
        have hzsmul : ∀ (z : ℤ) T, ιEnd (z • T) = z • ιEnd T := fun z T ↦ by ext u; simp [ιEnd]
        have hne_nil : ∀ σ : Equiv.Perm (Fin (m + 1)), capelliList m (x ∘ σ) y ≠ [] :=
          fun σ ↦ by cases m <;> simp [capelliList]
        change fAdd _ = 0; rw [map_sum]
        refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hzero
        change ιEnd ((Equiv.Perm.sign σ : ℤ) • (capelliList m (x ∘ σ) y).prod) = _
        rw [hzsmul, hι_prod _ (hne_nil σ)]; congr 2; rw [capelliList_map]; rfl
      have hm_sat := (AlgEquiv.satisfiesPoly_iff (LinearMap.toMatrixAlgEquiv hv_basis)).mp hW_sat
      have hle := (capelli_matrix_vanishes_iff F (m + 1) m).mp hm_sat
      nlinarith
    refine ⟨hfin, ?_⟩
    let b := Module.finBasis F V
    have hmat := (AlgEquiv.satisfiesPoly_iff (LinearMap.toMatrixAlgEquiv b)).mp hsat
    exact (capelli_matrix_vanishes_iff F (Module.finrank F V) m).mp hmat
  · rintro ⟨hfin, hle⟩
    have instFinEnd : Module.Finite F (Module.End F V) := Module.Finite.linearMap F F V V
    exact capelli_eq_zero_of_finrank_le (by rw [Module.finrank_linearMap F F V V, ← sq]; exact hle)

/-! ### 4. Central simple algebras of bounded dimension -/

@[instance_reducible]
private noncomputable def schurEndDivisionRing (R M : Type*) [Ring R] [AddCommGroup M]
    [Module R M] [IsSimpleModule R M] : DivisionRing (Module.End R M) :=
  @DivisionRing.ofIsUnitOrEqZero (Module.End R M)
    (@Module.End.instNontrivial _ _ _ _ _ (IsSimpleModule.nontrivial R M))
    inferInstance fun f ↦ (em (f = 0)).elim Or.inr fun h ↦
      Or.inl (RingTheory.ArtinCleanPI.schur_endomorphism_isUnit_of_ne_zero h)

private theorem capelli_mulOpposite {F A : Type*} [Field F] [Ring A] [Algebra F A] {m : ℕ}
    (hsat : Algebra.SatisfiesPoly F A (capelliFreePoly F m)) :
    Algebra.SatisfiesPoly F Aᵐᵒᵖ (capelliFreePoly F m) := by
  rw [satisfiesPoly_capelliFreePoly_iff] at hsat ⊢
  intro x y; rw [capelliEval_eq_sum_capelliList]
  have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)), (capelliList m (x ∘ σ) y).prod =
      MulOpposite.op (capelliList m (MulOpposite.unop ∘ x ∘ σ ∘ Fin.revPerm)
        (MulOpposite.unop ∘ y ∘ Fin.rev)).prod := fun σ ↦ MulOpposite.unop_injective <| by
    rw [MulOpposite.unop_op, MulOpposite.unop_list_prod, ← List.map_reverse,
      capelliList_reverse, capelliList_map]; rfl
  simp_rw [hterm, ← MulOpposite.op_smul, ← Finset.op_sum]
  rw [show (∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) •
    (capelliList m (MulOpposite.unop ∘ x ∘ ⇑σ ∘ ⇑Fin.revPerm)
      (MulOpposite.unop ∘ y ∘ Fin.rev)).prod) =
    (Equiv.Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) • capelliEval m
      (MulOpposite.unop ∘ x) (MulOpposite.unop ∘ y ∘ Fin.rev) from by
    rw [capelliEval_eq_sum_capelliList, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun σ ↦ ?_
    change (Equiv.Perm.sign σ : ℤ) •
        (capelliList m (MulOpposite.unop ∘ x ∘ ⇑σ ∘ ⇑Fin.revPerm)
          (MulOpposite.unop ∘ y ∘ Fin.rev)).prod =
      (Equiv.Perm.sign (Fin.revPerm (n := m + 1)) : ℤ) •
        ((Equiv.Perm.sign (σ * Fin.revPerm) : ℤ) •
          (capelliList m ((MulOpposite.unop ∘ x) ∘
            ⇑(σ * (Fin.revPerm : Equiv.Perm (Fin (m + 1)))))
            (MulOpposite.unop ∘ y ∘ Fin.rev)).prod)
    rw [Equiv.Perm.sign_mul, Units.val_mul, mul_comm (Equiv.Perm.sign σ : ℤ), ← mul_smul,
      ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]; rfl]
  rw [hsat, smul_zero, MulOpposite.op_zero]

private theorem capelli_baseChange {F L A : Type*} [Field F] [CommRing L] [Algebra F L]
    [Ring A] [Algebra F A] {m : ℕ} (hsat : Algebra.SatisfiesPoly F A (capelliFreePoly F m)) :
    Algebra.SatisfiesPoly L (L ⊗[F] A) (capelliFreePoly L m) := by
  classical
  rw [satisfiesPoly_capelliFreePoly_iff] at hsat ⊢; intro x y
  let Φ : (Fin (m + 1) ⊕ Fin m → L ⊗[F] A) → L ⊗[F] A := fun v ↦
    capelliEval m (v ∘ Sum.inl) (v ∘ Sum.inr)
  change Φ (Sum.elim x y) = 0
  refine multilinear_tensor_eq_zero_of_pure (F := F) (L := L) (A := A) Φ ?_ ?_ (Sum.elim x y)
  · intro v u a b; dsimp only [Φ]
    rw [capelliEval_eq_sum_capelliList, capelliEval_eq_sum_capelliList,
      capelliEval_eq_sum_capelliList, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hup : ∀ z : L ⊗[F] A,
        (capelliList m ((Function.update v u z ∘ Sum.inl) ∘ σ)
          (Function.update v u z ∘ Sum.inr)).prod =
        ((capelliList m (Sum.inl ∘ σ) Sum.inr).map (Function.update v u z)).prod :=
      fun z ↦ by rw [capelliList_map]; rfl
    rw [hup (a + b), hup a, hup b,
      list_prod_map_update_add v u a b (capelliList_nodup σ) (capelliList_mem σ u), smul_add]
  · intro l a; dsimp only [Φ]; rw [capelliEval_eq_sum_capelliList]
    have hl_prod : ∀ σ : Equiv.Perm (Fin (m + 1)),
        (capelliList m (l ∘ Sum.inl ∘ σ) (l ∘ Sum.inr)).prod =
          (∏ i : Fin (m + 1), l (Sum.inl i)) * (∏ j : Fin m, l (Sum.inr j)) := fun σ ↦ by
      rw [capelliList_prod_eq, List.prod_ofFn, Finset.prod_mul_distrib, mul_right_comm]
      dsimp only [Function.comp_apply]
      congr 1; rw [← Fin.prod_univ_castSucc (fun i ↦ l (Sum.inl (σ i)))]
      exact Equiv.prod_comp σ (fun i ↦ l (Sum.inl i))
    have hterm : ∀ σ : Equiv.Perm (Fin (m + 1)),
        (Equiv.Perm.sign σ : ℤ) • (capelliList m (((fun i ↦ l i ⊗ₜ[F] a i) ∘ Sum.inl) ∘ σ)
          ((fun i ↦ l i ⊗ₜ[F] a i) ∘ Sum.inr)).prod =
        ((∏ i : Fin (m + 1), l (Sum.inl i)) * (∏ j : Fin m, l (Sum.inr j))) ⊗ₜ[F]
          ((Equiv.Perm.sign σ : ℤ) • (capelliList m ((a ∘ Sum.inl) ∘ σ) (a ∘ Sum.inr)).prod) :=
      fun σ ↦ by
        have htm := list_prod_tmul_map (F := F) l a (capelliList m (Sum.inl ∘ σ) Sum.inr)
        rw [capelliList_map, capelliList_map, capelliList_map] at htm
        rw [show ((fun i ↦ l i ⊗ₜ[F] a i) ∘ Sum.inl) ∘ σ =
          (fun i ↦ l i ⊗ₜ[F] a i) ∘ Sum.inl ∘ σ from rfl, htm, hl_prod σ,
          ← TensorProduct.tmul_smul]; rfl
    simp_rw [hterm, ← TensorProduct.tmul_sum]
    have hzero : (∑ σ : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign σ : ℤ) •
        (capelliList m ((a ∘ Sum.inl) ∘ σ) (a ∘ Sum.inr)).prod) = 0 := by
      rw [← capelliEval_eq_sum_capelliList]; exact hsat (a ∘ Sum.inl) (a ∘ Sum.inr)
    rw [hzero, TensorProduct.tmul_zero]

private theorem jacobsonDensity_finrank_le_of_capelli
    {F R M : Type*} [Field F] [Ring R] [Algebra F R]
    [AddCommGroup M] [Module R M] [IsSimpleModule R M] {m : ℕ}
    (hsat : Algebra.SatisfiesPoly F R (capelliFreePoly F m)) :
    Module.Finite (Module.End R M) M ∧ Module.finrank (Module.End R M) M ≤ m := by
  classical
  let instDivEnd : DivisionRing (Module.End R M) := schurEndDivisionRing R M
  refine finite_and_finrank_le_of_not_exists_linearIndependent ?_
  rintro ⟨v, hv⟩
  let x : Fin (m + 1) → R := fun k ↦
    (RingTheory.ArtinCleanPI.jacobsonDensity_finiteTuple_exists hv
      (fun j ↦ if j = k then v k else 0)).choose
  have hx : ∀ (k j : Fin (m + 1)), x k • v j = if j = k then v k else 0 := fun k j ↦
    (RingTheory.ArtinCleanPI.jacobsonDensity_finiteTuple_exists hv
      (fun j ↦ if j = k then v k else 0)).choose_spec j
  let y : Fin m → R := fun j ↦
    (RingTheory.ArtinCleanPI.jacobsonDensity_finiteTuple_exists hv
      (fun i ↦ if i = j.succ then v j.castSucc else 0)).choose
  have hy : ∀ (j : Fin m) (i : Fin (m + 1)),
      y j • v i = if i = j.succ then v j.castSucc else 0 := fun j i ↦
    (RingTheory.ArtinCleanPI.jacobsonDensity_finiteTuple_exists hv
      (fun i ↦ if i = j.succ then v j.castSucc else 0)).choose_spec i
  have hgen : ∀ (a : ℕ) (ha : a ≤ m) (σ : Equiv.Perm (Fin (m + 1))),
      ((List.ofFn fun i : Fin a ↦ x (σ ⟨i.1, by omega⟩) * y ⟨i.1, by omega⟩).prod *
        x (σ ⟨a, Nat.lt_succ_of_le ha⟩)) • v ⟨a, Nat.lt_succ_of_le ha⟩ =
      if (∀ i : Fin (a + 1), σ ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩) then v 0 else 0 := by
    intro a; induction a with
    | zero =>
      intro _ σ; simp only [List.ofFn_zero, List.prod_nil, one_mul, hx]
      change (if (0 : Fin (m + 1)) = σ 0 then v (σ 0) else 0) =
        if (∀ i : Fin 1, σ ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩) then v 0 else 0
      by_cases h0 : σ 0 = 0
      · rw [h0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr fun hn ↦
          absurd (fun i ↦ by
            have hi0 : (⟨i.1, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by
              have hi : i.1 < 1 := i.2; simp only [Fin.val_zero]; omega)
            rw [hi0, h0]) hn]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm h0,
          ite_eq_right_iff.mpr fun h ↦ absurd (h 0) h0]
    | succ a ih =>
      intro ha σ
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        mul_assoc, mul_assoc, mul_smul, mul_smul, mul_smul]
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [hx]
      by_cases hsa : σ ⟨a + 1, Nat.lt_succ_of_le ha⟩ = ⟨a + 1, Nat.lt_succ_of_le ha⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsa.symm h), hsa, hy]
        have hidx : ((⟨a, Nat.lt_of_succ_le ha⟩ : Fin m).succ : Fin (m + 1)) =
            ⟨a + 1, Nat.lt_succ_of_le ha⟩ := rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hidx.symm h), ← mul_smul]
        convert ih (Nat.le_of_succ_le ha) σ using 2
        · rfl
        · constructor
          · exact fun hall i ↦ hall i.castSucc
          · intro hall i; by_cases hi : i.1 = a + 1
            · exact Fin.ext (by
                rw [show i = Fin.last (a + 1) from Fin.ext hi]; exact congrArg Fin.val hsa)
            · exact hall ⟨i.1, by omega⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hsa), smul_zero, smul_zero, smul_zero,
          ite_eq_right_iff.mpr fun hall ↦ absurd (hall (Fin.last (a + 1))) hsa]
  have hval := (satisfiesPoly_capelliFreePoly_iff m).mp hsat x y
  rw [capelliEval_def] at hval
  have h0 := congrArg (· • v (Fin.last m)) hval
  rw [zero_smul, Finset.sum_smul] at h0
  have hsum : ∑ σ : Equiv.Perm (Fin (m + 1)),
      ((Equiv.Perm.sign σ : ℤ) • ((List.ofFn fun i : Fin m ↦
        x (σ i.castSucc) * y i).prod * x (σ (Fin.last m)))) • v (Fin.last m) = v 0 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul]
      have h1 := hgen m le_rfl 1
      have h1' : (if ∀ i : Fin (m + 1), (1 : Equiv.Perm (Fin (m + 1))) ⟨i.1, i.2⟩ = ⟨i.1, i.2⟩
          then v 0 else 0) = v 0 := ite_eq_left_iff.mpr fun hn ↦ absurd (fun _ ↦ rfl) hn
      rw [h1'] at h1
      convert h1; simp
    · intro σ _ hσ
      have hterm := hgen m le_rfl σ
      have hnot : ¬ ∀ i : Fin (m + 1), σ ⟨i.1, i.2⟩ = ⟨i.1, i.2⟩ :=
        fun hall ↦ hσ (Equiv.ext fun i ↦ by simpa using hall i)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hterm
      change ((Equiv.Perm.sign σ : ℤ) • ((List.ofFn fun i : Fin m ↦
        x (σ ⟨i.1, by omega⟩) * y ⟨i.1, by omega⟩).prod *
          x (σ ⟨m, Nat.lt_succ_of_le le_rfl⟩))) • v ⟨m, Nat.lt_succ_of_le le_rfl⟩ = 0
      rw [zsmul_eq_mul, mul_smul, hterm, smul_zero]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  exact hv.ne_zero 0 (hsum.symm.trans h0)

private theorem divisionRing_finite_of_maxCommSubfield
    {F L D : Type*} [Field F] [Field L] [Algebra F L] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] (ι : L →ₐ[F] D)
    (hι_cent : ∀ c : D, (∀ l : L, ι l * c = c * ι l) → c ∈ Set.range ι)
    {m : ℕ} (hsat : Algebra.SatisfiesPoly F D (capelliFreePoly F m)) :
    Module.Finite F D ∧ ∃ d : ℕ, 1 ≤ d ∧ Module.finrank F D = d ^ 2 ∧
      Nonempty (L ⊗[F] Dᵐᵒᵖ ≃ₐ[L] Matrix (Fin d) (Fin d) L) := by
  classical
  have instSimpL : IsSimpleRing L := DivisionRing.isSimpleRing L
  have instSimpLD : IsSimpleRing (L ⊗[F] Dᵐᵒᵖ) :=
    IsSimpleRing.tensorProduct_of_isCentral_right F L Dᵐᵒᵖ
  let fL : L →ₐ[F] Module.End F D :=
    { toFun := fun l ↦ LinearMap.mulLeft F (ι l), map_one' := by ext x; simp
      map_mul' := fun a b ↦ by ext x; simp, map_zero' := by ext x; simp
      map_add' := fun a b ↦ by ext x; simp [add_mul]
      commutes' := fun r ↦ by ext x; simp [Algebra.smul_def, ι.commutes] }
  let fD : Dᵐᵒᵖ →ₐ[F] Module.End F D :=
    { toFun := fun a ↦ LinearMap.mulRight F a.unop, map_one' := by ext x; simp
      map_mul' := fun a b ↦ by ext x; simp [mul_assoc], map_zero' := by ext x; simp
      map_add' := fun a b ↦ by ext x; simp [mul_add]
      commutes' := fun r ↦ by ext x; simp [Algebra.smul_def, Algebra.commutes] }
  let ψ : L ⊗[F] Dᵐᵒᵖ →ₐ[F] Module.End F D :=
    Algebra.TensorProduct.lift fL fD fun l a ↦ LinearMap.ext fun x ↦ by simp [fL, fD, mul_assoc]
  have hψ_tmul : ∀ (l : L) (a : Dᵐᵒᵖ), ψ (l ⊗ₜ[F] a) = fL l * fD a :=
    Algebra.TensorProduct.lift_tmul fL fD _
  let instModLD : Module (L ⊗[F] Dᵐᵒᵖ) D := Module.compHom D ψ.toRingHom
  have hsmul : ∀ (l : L) (a d : D), (l ⊗ₜ[F] MulOpposite.op a) • d = ι l * d * a :=
    fun l a d ↦ by
      change (ψ (l ⊗ₜ[F] MulOpposite.op a)) d = ι l * d * a
      rw [hψ_tmul]; simp [fL, fD, mul_assoc]
  have instFaithLD : FaithfulSMul (L ⊗[F] Dᵐᵒᵖ) D :=
    ⟨fun h ↦ RingHom.injective ψ.toRingHom (by ext x; exact h x)⟩
  have instNontrivSub : Nontrivial (Submodule (L ⊗[F] Dᵐᵒᵖ) D) := ⟨⟨⊥, ⊤, fun h ↦
    one_ne_zero (α := D) (by simpa using (Submodule.ext_iff.mp h (1 : D)).mpr Submodule.mem_top)⟩⟩
  have instSimpOrd : IsSimpleOrder (Submodule (L ⊗[F] Dᵐᵒᵖ) D) := IsSimpleOrder.mk fun S ↦ by
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · refine Or.inr (eq_top_iff.mpr fun y _ ↦ ?_)
      obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact (show ((1 : L) ⊗ₜ[F] MulOpposite.op (x⁻¹ * y)) • x = y by
        rw [hsmul, map_one, one_mul, mul_inv_cancel_left₀ hx0]) ▸ S.smul_mem _ hxS
  have instSimpMod : IsSimpleModule (L ⊗[F] Dᵐᵒᵖ) D := IsSimpleModule.mk
  obtain ⟨hfinE, _⟩ := jacobsonDensity_finrank_le_of_capelli (R := L ⊗[F] Dᵐᵒᵖ) (M := D)
    (capelli_baseChange (capelli_mulOpposite hsat))
  let _ : DivisionRing (Module.End (L ⊗[F] Dᵐᵒᵖ) D) :=
    schurEndDivisionRing (L ⊗[F] Dᵐᵒᵖ) D
  let instModL : Module L D := Module.compHom D ι.toRingHom
  have hL_smul : ∀ (l : L) (d : D), l • d = ι l * d := fun _ _ ↦ rfl
  have hEnd_eq : ∀ φ : Module.End (L ⊗[F] Dᵐᵒᵖ) D, ∃ l : L, ∀ d : D, φ d = ι l * d := fun φ ↦ by
    have hcomm : ∀ l : L, ι l * φ 1 = φ 1 * ι l := fun l ↦ by
      have h1 := φ.map_smul (l ⊗ₜ[F] (1 : Dᵐᵒᵖ)) 1
      have h2 := φ.map_smul (1 ⊗ₜ[F] MulOpposite.op (ι l)) 1
      change φ (l ⊗ₜ[F] MulOpposite.op (1 : D) • (1 : D)) =
        (l ⊗ₜ[F] MulOpposite.op (1 : D)) • φ 1 at h1
      rw [hsmul, hsmul, mul_one, mul_one, mul_one] at h1
      rw [hsmul, hsmul, map_one, one_mul, one_mul, one_mul] at h2; exact h1.symm.trans h2
    obtain ⟨l, hl⟩ := hι_cent (φ 1) hcomm; refine ⟨l, fun d ↦ ?_⟩
    have h3 := φ.map_smul (1 ⊗ₜ[F] MulOpposite.op d) 1
    rw [hsmul, hsmul, map_one, one_mul, one_mul, one_mul] at h3; rw [hl]; exact h3
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfinE
  have hfinL_D : Module.Finite L D := Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun d _ ↦ by
    have hd : d ∈ Submodule.span (Module.End (L ⊗[F] Dᵐᵒᵖ) D) (s : Set D) :=
      hs ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hd; obtain ⟨f, _, rfl⟩ := hd
    refine Submodule.sum_mem _ fun u hu ↦ ?_; obtain ⟨l, hl⟩ := hEnd_eq (f u)
    change (f u) u ∈ Submodule.span L (s : Set D)
    rw [hl u, ← hL_smul]; exact Submodule.smul_mem _ l (Submodule.subset_span hu)⟩
  let Φ : (L ⊗[F] Dᵐᵒᵖ) →ₗ[L] (↥s → D) :=
    { toFun := fun z u ↦ z • u.1, map_add' := fun z₁ z₂ ↦ funext fun u ↦ add_smul z₁ z₂ u.1
      map_smul' := fun l z ↦ funext fun u ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul l' a =>
          simp only [RingHom.id_apply, Pi.smul_apply]
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          have ha : a = MulOpposite.op a.unop := (MulOpposite.op_unop a).symm
          rw [ha, hsmul, hsmul, map_mul, hL_smul]; simp only [mul_assoc]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [RingHom.id_apply, Pi.smul_apply, smul_add, add_smul] at hz₁ hz₂ ⊢
          rw [hz₁, hz₂] }
  have hΦ_inj : Function.Injective Φ := fun z₁ z₂ h ↦ by
    apply (inferInstance : FaithfulSMul (L ⊗[F] Dᵐᵒᵖ) D).eq_of_smul_eq_smul; intro d
    have hd : d ∈ Submodule.span (Module.End (L ⊗[F] Dᵐᵒᵖ) D) (s : Set D) :=
      hs ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hd; obtain ⟨f, _, rfl⟩ := hd
    simp only [Finset.smul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    have h1 := (f u).map_smul z₁ u; have h2 := (f u).map_smul z₂ u
    change z₁ • ((f u) u) = z₂ • ((f u) u)
    rw [← h1, ← h2, show z₁ • u = z₂ • u from congrFun h ⟨u, hu⟩]
  have instFinLD : Module.Finite L (L ⊗[F] Dᵐᵒᵖ) := Module.Finite.of_injective Φ hΦ_inj
  let bF := Module.Basis.ofVectorSpace F Dᵐᵒᵖ
  have instFinIdx : Finite (Module.Basis.ofVectorSpaceIndex F Dᵐᵒᵖ) :=
    (bF.baseChange L).linearIndependent.finite
  have instFinDop : Module.Finite F Dᵐᵒᵖ := Module.Finite.of_basis bF
  have instFinD : Module.Finite F D := Module.Finite.equiv (MulOpposite.opLinearEquiv F).symm
  let d : ℕ := Module.finrank L D
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let bL : Module.Basis (Fin d) L D := Module.finBasis L D
  let _ : IsScalarTower F L D := IsScalarTower.mk fun r l d ↦ by
    simp only [hL_smul, Algebra.smul_def, map_mul, ι.commutes, mul_assoc]
  let fL_L : L →ₐ[F] Module.End L D := (Algebra.ofId L (Module.End L D)).restrictScalars F
  let fD_L : Dᵐᵒᵖ →ₐ[F] Module.End L D :=
    { toFun := fun a ↦
        { toFun := fun x ↦ x * a.unop
          map_add' := fun _ _ ↦ add_mul _ _ _
          map_smul' := fun l x ↦ by change (ι l * x) * a.unop = ι l * (x * a.unop); rw [mul_assoc] }
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun a b ↦ by ext x; simp [mul_add]
      commutes' := fun r ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, MulOpposite.algebraMap_apply,
          MulOpposite.unop_op, Module.algebraMap_end_apply, Algebra.smul_def, Algebra.commutes] }
  let ψ_L₀ : L ⊗[F] Dᵐᵒᵖ →ₐ[F] Module.End L D :=
    Algebra.TensorProduct.lift fL_L fD_L fun l a ↦ LinearMap.ext fun x ↦ by
      simp [fL_L, fD_L, hL_smul, mul_assoc]
  have hψ_L_tmul : ∀ (l : L) (a : Dᵐᵒᵖ), ψ_L₀ (l ⊗ₜ[F] a) = fL_L l * fD_L a :=
    Algebra.TensorProduct.lift_tmul fL_L fD_L _
  let ψ_L : L ⊗[F] Dᵐᵒᵖ →ₐ[L] Module.End L D :=
    { ψ_L₀ with
      commutes' := fun l ↦ by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        ext x
        change ψ_L₀ (l ⊗ₜ[F] 1) x = l • x
        rw [hψ_L_tmul]; simp [fL_L, fD_L] }
  have hψ_smul : ∀ (z : L ⊗[F] Dᵐᵒᵖ) (x : D), ψ_L z x = z • x := fun z x ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul l a =>
      have ha : a = MulOpposite.op a.unop := (MulOpposite.op_unop a).symm
      rw [ha]; change (ψ_L₀ (l ⊗ₜ[F] MulOpposite.op a.unop)) x = (l ⊗ₜ[F] MulOpposite.op a.unop) • x
      rw [hψ_L_tmul, hsmul]
      simp [fL_L, fD_L, hL_smul, mul_assoc]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, add_smul, hz₁, hz₂]
  have hψ_inj : Function.Injective ψ_L := by
    have : Nontrivial (Module.End L D) := Module.End.instNontrivial
    exact RingHom.injective ψ_L.toRingHom
  have hli : LinearIndependent (Module.End (L ⊗[F] Dᵐᵒᵖ) D) (bL : Fin d → D) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    choose l hl using fun j ↦ hEnd_eq (c j)
    have hsum : (∑ j : Fin d, l j • bL j) = 0 := by
      convert hc using 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; exact (hl j (bL j)).symm
    have hlj := (Fintype.linearIndependent_iff.mp bL.linearIndependent l hsum) i
    ext x; rw [hl i x, hlj, map_zero, zero_mul]; rfl
  have hψ_surj : Function.Surjective ψ_L := fun T ↦ by
    obtain ⟨z, hz⟩ :=
      RingTheory.ArtinCleanPI.jacobsonDensity_finiteTuple_exists hli (fun i ↦ T (bL i))
    exact ⟨z, bL.ext fun i ↦ by rw [hψ_smul, hz i]⟩
  let eLD : L ⊗[F] Dᵐᵒᵖ ≃ₐ[L] Matrix (Fin d) (Fin d) L :=
    (AlgEquiv.ofBijective ψ_L ⟨hψ_inj, hψ_surj⟩).trans (LinearMap.toMatrixAlgEquiv bL)
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex F Dᵐᵒᵖ) := Fintype.ofFinite _
  have hfin_D : Module.finrank F D = d ^ 2 := by
    rw [(MulOpposite.opLinearEquiv F : D ≃ₗ[F] Dᵐᵒᵖ).finrank_eq,
      Module.finrank_eq_card_basis bF, ← Module.finrank_eq_card_basis (bF.baseChange L),
      eLD.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, ← sq]
  exact ⟨instFinD, d, hd_pos, hfin_D, ⟨eLD⟩⟩

private theorem divisionRing_finite_and_split_of_central_capelli.{u₁, u₂}
    {F : Type u₁} {D : Type u₂} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
    {m : ℕ} (hsat : Algebra.SatisfiesPoly F D (capelliFreePoly F m)) :
    Module.Finite F D ∧ ∃ (L : Type u₂) (_ : Field L) (_ : Algebra F L) (d : ℕ),
      1 ≤ d ∧ Module.finrank F D = d ^ 2 ∧
      Nonempty (L ⊗[F] Dᵐᵒᵖ ≃ₐ[L] Matrix (Fin d) (Fin d) L) := by
  classical
  let S_comm : Set (Subfield D) :=
    { K | (∀ a ∈ K, ∀ b ∈ K, a * b = b * a) ∧ ∀ r : F, algebraMap F D r ∈ K }
  have hbot : (algebraMap F D).fieldRange ∈ S_comm := by
    refine ⟨fun a ha b hb ↦ ?_, fun r ↦ RingHom.mem_fieldRange.mpr ⟨r, rfl⟩⟩
    obtain ⟨ra, rfl⟩ := RingHom.mem_fieldRange.mp ha
    obtain ⟨rb, rfl⟩ := RingHom.mem_fieldRange.mp hb
    rw [← map_mul, mul_comm, map_mul]
  let instNonemptyS : Nonempty ↥S_comm := ⟨⟨(algebraMap F D).fieldRange, hbot⟩⟩
  have hchain : ∀ c : Set ↥S_comm, IsChain (· ≤ ·) c → c.Nonempty → BddAbove c := by
    rintro c hc ⟨K₀, hK₀⟩
    let U : Set D := ⋃ K ∈ c, ((K.1 : Subfield D) : Set D)
    have hU_mem : ∀ x ∈ U, ∃ K ∈ c, x ∈ K.1 := fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨K, hKc, hxK⟩; exact ⟨K, hKc, hxK⟩
    let K_ub : Subfield D :=
      { carrier := U, zero_mem' := Set.mem_iUnion₂.mpr ⟨K₀, hK₀, K₀.1.zero_mem⟩
        one_mem' := Set.mem_iUnion₂.mpr ⟨K₀, hK₀, K₀.1.one_mem⟩
        add_mem' := fun {x y} hx hy ↦ by
          obtain ⟨Kx, hKxc, hxK⟩ := hU_mem x hx; obtain ⟨Ky, hKyc, hyK⟩ := hU_mem y hy
          rcases hc.total hKxc hKyc with hxy | hyx
          · exact Set.mem_iUnion₂.mpr ⟨Ky, hKyc, Ky.1.add_mem (hxy hxK) hyK⟩
          · exact Set.mem_iUnion₂.mpr ⟨Kx, hKxc, Kx.1.add_mem hxK (hyx hyK)⟩
        neg_mem' := fun {x} hx ↦ by
          obtain ⟨Kx, hKxc, hxK⟩ := hU_mem x hx
          exact Set.mem_iUnion₂.mpr ⟨Kx, hKxc, Kx.1.neg_mem hxK⟩
        mul_mem' := fun {x y} hx hy ↦ by
          obtain ⟨Kx, hKxc, hxK⟩ := hU_mem x hx; obtain ⟨Ky, hKyc, hyK⟩ := hU_mem y hy
          rcases hc.total hKxc hKyc with hxy | hyx
          · exact Set.mem_iUnion₂.mpr ⟨Ky, hKyc, Ky.1.mul_mem (hxy hxK) hyK⟩
          · exact Set.mem_iUnion₂.mpr ⟨Kx, hKxc, Kx.1.mul_mem hxK (hyx hyK)⟩
        inv_mem' := fun {x} hx ↦ by
          obtain ⟨Kx, hKxc, hxK⟩ := hU_mem x hx
          exact Set.mem_iUnion₂.mpr ⟨Kx, hKxc, Kx.1.inv_mem hxK⟩ }
    have hK_ub : K_ub ∈ S_comm := by
      refine ⟨fun x hx y hy ↦ ?_, fun r ↦ Set.mem_iUnion₂.mpr ⟨K₀, hK₀, K₀.2.2 r⟩⟩
      obtain ⟨Kx, hKxc, hxK⟩ := hU_mem x hx; obtain ⟨Ky, hKyc, hyK⟩ := hU_mem y hy
      rcases hc.total hKxc hKyc with hxy | hyx
      · exact Ky.2.1 x (hxy hxK) y hyK
      · exact Kx.2.1 x hxK y (hyx hyK)
    exact ⟨⟨K_ub, hK_ub⟩, fun K hKc x hx ↦ Set.mem_iUnion₂.mpr ⟨K, hKc, hx⟩⟩
  obtain ⟨⟨L, hL_comm, hL_alg⟩, hL_max⟩ := zorn_le_nonempty hchain
  let centralizerSubfield : Set D → Subfield D := fun t ↦
    { toSubring := Subring.centralizer t
      inv_mem' := fun {x} hx ↦ Subring.mem_centralizer_iff.mpr fun g hg ↦ by
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hgx := Subring.mem_centralizer_iff.mp hx g hg
          calc g * x⁻¹ = x⁻¹ * (x * g) * x⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
            _ = x⁻¹ * (g * x) * x⁻¹ := by rw [hgx]
            _ = x⁻¹ * g := by
              rw [mul_assoc x⁻¹ (g * x) x⁻¹, mul_assoc g x x⁻¹, mul_inv_cancel₀ hx0, mul_one] }
  have hL_cent : ∀ c : D, (∀ x ∈ L, x * c = c * x) → c ∈ L := fun c hc ↦ by
    let s : Set D := insert c (L : Set D)
    have hs_comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
      rintro a (rfl | ha) b (rfl | hb)
      exacts [rfl, (hc b hb).symm, hc a ha, hL_comm a ha b hb]
    let K := Subfield.closure s
    have hK_le1 : K ≤ centralizerSubfield s := Subfield.closure_le.mpr fun a ha ↦
      Subring.mem_centralizer_iff.mpr fun b hb ↦ hs_comm b hb a ha
    have hK_le2 : K ≤ centralizerSubfield (K : Set D) := Subfield.closure_le.mpr fun a ha ↦
      Subring.mem_centralizer_iff.mpr fun b hb ↦
        (Subring.mem_centralizer_iff.mp (hK_le1 hb) a ha).symm
    have hK_comm : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := fun a ha b hb ↦
      Subring.mem_centralizer_iff.mp (hK_le2 hb) a ha
    have hK_alg : ∀ r : F, algebraMap F D r ∈ K := fun r ↦
      Subfield.subset_closure (Set.mem_insert_of_mem _ (hL_alg r))
    have hLK : L ≤ K := fun x hx ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ hx)
    have hKL : (⟨K, hK_comm, hK_alg⟩ : ↥S_comm) ≤ ⟨L, hL_comm, hL_alg⟩ := hL_max hLK
    exact hKL (Subfield.subset_closure (Set.mem_insert _ _))
  let instDivL : DivisionRing L := inferInstance
  let instFieldL : Field L :=
    { instDivL with mul_comm := fun a b ↦ Subtype.ext (hL_comm a.1 a.2 b.1 b.2) }
  let φF : F →+* L :=
    { toFun := fun r ↦ ⟨algebraMap F D r, hL_alg r⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  let instAlgL : Algebra F L := RingHom.toAlgebra φF
  let ι : L →ₐ[F] D :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ by rw [RingHom.algebraMap_toAlgebra]; rfl }
  obtain ⟨instFinD, d, hd_pos, hfin_D, heLD⟩ :=
    @divisionRing_finite_of_maxCommSubfield F L D _ instFieldL instAlgL _ _ _ ι
      (fun c hc ↦ let hc' := hL_cent c (fun x hx ↦ hc ⟨x, hx⟩); ⟨⟨c, hc'⟩, rfl⟩) m hsat
  exact ⟨instFinD, L, instFieldL, instAlgL, d, hd_pos, hfin_D, heLD⟩

private def matOpAlgEquiv (F D : Type*) [CommRing F] [Ring D] [Algebra F D] (n : ℕ) :
    (Matrix (Fin n) (Fin n) D)ᵐᵒᵖ ≃ₐ[F] Matrix (Fin n) (Fin n) Dᵐᵒᵖ where
  toFun M := Matrix.of fun i j ↦ MulOpposite.op (M.unop j i)
  invFun M := MulOpposite.op (Matrix.of fun i j ↦ (M j i).unop)
  left_inv M := MulOpposite.unop_injective (by ext i j; rfl)
  right_inv M := by ext i j; rfl
  map_mul' M₁ M₂ := by
    ext i j
    simp only [MulOpposite.unop_mul, Matrix.of_apply, Matrix.mul_apply, Finset.op_sum,
      MulOpposite.op_mul]
  map_add' M₁ M₂ := by ext i j; simp
  commutes' r := by
    ext i j
    change MulOpposite.op ((algebraMap F (Matrix (Fin n) (Fin n) D) r) j i) =
      (algebraMap F (Matrix (Fin n) (Fin n) Dᵐᵒᵖ) r) i j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [Algebra.smul_def, MulOpposite.algebraMap_apply]
    · simp [hij, Ne.symm hij]

private theorem matrix_sum_single {n : ℕ} {A : Type*} [AddCommMonoid A]
    (M : Matrix (Fin n) (Fin n) A) :
    (∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (M i j)) = M := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · rw [Matrix.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def tensorMatAlgEquiv (F L R : Type*) [CommRing F] [CommRing L]
    [Algebra F L] [Ring R] [Algebra F R] (n : ℕ) :
    L ⊗[F] Matrix (Fin n) (Fin n) R ≃ₐ[L] Matrix (Fin n) (Fin n) (L ⊗[F] R) := by
  let bil : L →ₗ[F] Matrix (Fin n) (Fin n) R →ₗ[F] Matrix (Fin n) (Fin n) (L ⊗[F] R) :=
    { toFun := fun l ↦
        { toFun := fun M ↦ M.map fun r ↦ l ⊗ₜ[F] r
          map_add' := fun M₁ M₂ ↦ by ext i j; simp [TensorProduct.tmul_add]
          map_smul' := fun c M ↦ by
            ext i j; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
      map_add' := fun l₁ l₂ ↦ LinearMap.ext fun M ↦ by ext i j; simp [TensorProduct.add_tmul]
      map_smul' := fun c l ↦ LinearMap.ext fun M ↦ by ext i j; simp [TensorProduct.smul_tmul'] }
  let toF : L ⊗[F] Matrix (Fin n) (Fin n) R →ₗ[F] Matrix (Fin n) (Fin n) (L ⊗[F] R) :=
    TensorProduct.lift bil
  have htoF_tmul : ∀ (l : L) (M : Matrix (Fin n) (Fin n) R),
      toF (l ⊗ₜ[F] M) = M.map fun r ↦ l ⊗ₜ[F] r := fun l M ↦ rfl
  let invF : Matrix (Fin n) (Fin n) (L ⊗[F] R) → L ⊗[F] Matrix (Fin n) (Fin n) R :=
    fun M ↦ ∑ i : Fin n, ∑ j : Fin n,
      TensorProduct.map LinearMap.id (Matrix.singleLinearMap F i j) (M i j)
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul l M =>
          dsimp only [invF]
          have hterm : ∀ i j : Fin n,
              TensorProduct.map LinearMap.id (Matrix.singleLinearMap F i j)
                (toF (l ⊗ₜ[F] M) i j) = l ⊗ₜ[F] Matrix.single i j (M i j) := fun i j ↦ by
            rw [htoF_tmul, Matrix.map_apply, TensorProduct.map_tmul]; rfl
          simp_rw [hterm, ← TensorProduct.tmul_sum]
          exact congrArg (l ⊗ₜ[F] ·) (matrix_sum_single M)
        | add z₁ z₂ hz₁ hz₂ =>
          have hadd : ∀ M₁ M₂, invF (M₁ + M₂) = invF M₁ + invF M₂ := fun M₁ M₂ ↦ by
            simp only [invF, Matrix.add_apply, map_add, Finset.sum_add_distrib]
          rw [map_add, hadd, hz₁, hz₂]
      right_inv := fun M ↦ by
        dsimp only [invF]
        have hlin : ∀ (i j : Fin n) (u : L ⊗[F] R),
            toF (TensorProduct.map LinearMap.id (Matrix.singleLinearMap F i j) u) =
              Matrix.single i j u := fun i j u ↦ by
          induction u using TensorProduct.inductionOn with
          | tmul l r =>
            rw [TensorProduct.map_tmul]; ext a b
            simp only [LinearMap.id_coe, id_eq, Matrix.singleLinearMap_apply, htoF_tmul,
              Matrix.map_apply, Matrix.single_apply]
            split_ifs <;> simp
          | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, Matrix.single_add]
        simp_rw [map_sum, hlin]
        exact matrix_sum_single M
      map_mul' := fun z₁ z₂ ↦ by
        induction z₁ using TensorProduct.inductionOn generalizing z₂ with
        | tmul l₁ M₁ =>
          induction z₂ using TensorProduct.inductionOn with
          | tmul l₂ M₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, htoF_tmul, htoF_tmul, htoF_tmul]
            ext i j
            simp only [Matrix.map_apply, Matrix.mul_apply, TensorProduct.tmul_sum,
              Algebra.TensorProduct.tmul_mul_tmul]
          | add a b ha hb => simp only [mul_add, map_add, ha, hb]
        | add a b ha hb => simp only [add_mul, map_add, ha, hb]
      map_add' := toF.map_add'
      commutes' := fun l ↦ by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          htoF_tmul]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
            TensorProduct.smul_tmul']
        · simp [hij, Algebra.algebraMap_eq_smul_one] }

private theorem finite_and_finrank_le_of_simple_central_capelli
    {F A M : Type*} [Field F] [Ring A] [Algebra F A] [IsSimpleRing A] [Algebra.IsCentral F A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M] [FaithfulSMul A M]
    {m : ℕ} (hsat : Algebra.SatisfiesPoly F A (capelliFreePoly F m)) :
    Module.Finite F A ∧ Module.finrank F A ≤ m := by
  classical
  obtain ⟨hfinM, _⟩ := jacobsonDensity_finrank_le_of_capelli (F := F) (R := A) (M := M) hsat
  obtain ⟨eR⟩ := RingTheory.ArtinCleanPI.jacobsonDensity_matrixEquiv_of_finrank A M rfl
  let instDivEnd : DivisionRing (Module.End A M) := schurEndDivisionRing A M
  have instNontrivM : Nontrivial M := IsSimpleModule.nontrivial A M
  have instNeZeroFinrank : NeZero (Module.finrank (Module.End A M) M) := ⟨Module.finrank_pos.ne'⟩
  have instArtMat : IsArtinianRing (Matrix (Fin (Module.finrank (Module.End A M) M))
      (Fin (Module.finrank (Module.End A M) M)) (Module.End A M)ᵐᵒᵖ) :=
    (RingTheory.ArtinCleanPI.matrix_divisionRing_isSimple_isArtinian _ _).2
  have instArtA : IsArtinianRing A := eR.symm.isArtinianRing
  obtain ⟨n, hn, D, _, _, ⟨eA⟩⟩ :=
    RingTheory.ArtinCleanPI.artinWedderburn_simpleArtinian_algEquiv F A
  have instCentMat : Algebra.IsCentral F (Matrix (Fin n) (Fin n) D) :=
    Algebra.IsCentral.of_algEquiv F A _ eA
  have hcentD : Algebra.IsCentral F D := by
    refine Algebra.IsCentral.mk fun z hz ↦ ?_
    have hsc : Matrix.scalarAlgHom (Fin n) F z ∈
        Subalgebra.center F (Matrix (Fin n) (Fin n) D) := by
      rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map]; exact Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩
    rw [Algebra.IsCentral.center_eq_bot F (Matrix (Fin n) (Fin n) D)] at hsc
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hsc
    have hr0 := congrArg (fun M : Matrix (Fin n) (Fin n) D ↦ M ⟨0, hn.pos⟩ ⟨0, hn.pos⟩) hr
    simp only [Matrix.scalarAlgHom_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Algebra.algebraMap_eq_smul_one] at hr0
    exact Algebra.mem_bot.mpr ⟨r, by simpa [Algebra.smul_def] using hr0⟩
  have hD_sat : Algebra.SatisfiesPoly F D (capelliFreePoly F m) := by
    have hmat_sat := (AlgEquiv.satisfiesPoly_iff eA).mp hsat
    refine Algebra.SatisfiesPoly.of_injective (Matrix.scalarAlgHom (Fin n) F) ?_ hmat_sat
    intro a b hab
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) D ↦ M ⟨0, hn.pos⟩ ⟨0, hn.pos⟩) hab
    simpa [Matrix.scalarAlgHom_apply, Matrix.scalar_apply] using h0
  obtain ⟨instFinD, L, instFieldL, instAlgL, d, _, hfin_D, ⟨eLD⟩⟩ :=
    divisionRing_finite_and_split_of_central_capelli hD_sat
  have instFinA : Module.Finite F A := Module.Finite.equiv eA.symm.toLinearEquiv
  refine ⟨instFinA, ?_⟩
  let eL_A : L ⊗[F] Aᵐᵒᵖ ≃ₐ[L] Matrix (Fin (n * d)) (Fin (n * d)) L :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
      (eA.op.trans (matOpAlgEquiv F D n))).trans
      ((tensorMatAlgEquiv F L Dᵐᵒᵖ n).trans
        ((AlgEquiv.mapMatrix eLD).trans
          ((Matrix.compAlgEquiv (Fin n) (Fin d) L L).trans
            (Matrix.reindexAlgEquiv L L finProdFinEquiv))))
  have hL_sat : Algebra.SatisfiesPoly L (Matrix (Fin (n * d)) (Fin (n * d)) L)
      (capelliFreePoly L m) :=
    (AlgEquiv.satisfiesPoly_iff eL_A).mp (capelli_baseChange (capelli_mulOpposite hsat))
  have hnd_le : (n * d) ^ 2 ≤ m := (capelli_matrix_vanishes_iff L (n * d) m).mp hL_sat
  have hfin_A : Module.finrank F A = (n * d) ^ 2 := by
    rw [eA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, hfin_D,
      ← sq, ← mul_pow]
  exact hfin_A ▸ hnd_le

/-- **Capelli characterization of central simple algebras of bounded dimension**:
for any central simple algebra `A` over a field `F`, `A` satisfies `capelliFreePoly F m` iff
`Module.Finite F A` and `Module.finrank F A ≤ m`. -/
theorem capelliPolynomial_vanishes_iff_boundedDim
    (F A : Type*) [Field F] [Ring A] [Algebra F A] [IsSimpleRing A] [Algebra.IsCentral F A]
    (m : ℕ) :
    Algebra.SatisfiesPoly F A (capelliFreePoly F m) ↔
      Module.Finite F A ∧ Module.finrank F A ≤ m := by
  constructor
  · intro hsat
    obtain ⟨M, instG, instM, hsimp, hfaith⟩ :=
      (isLeftPrimitiveRing_iff (R := A)).mp (IsSimpleRing.instIsLeftPrimitiveRing A)
    exact @finite_and_finrank_le_of_simple_central_capelli F A M _ _ _ _ _ instG instM hsimp
      hfaith m hsat
  · rintro ⟨_, hle⟩; exact capelli_eq_zero_of_finrank_le hle

-- Positive and negative Capelli witness on `2 × 2` rational matrices: `C_5` holds and
-- `C_4` fails.
example :
    Algebra.SatisfiesPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ) (capelliFreePoly ℚ 4) ∧
      ¬ Algebra.SatisfiesPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ) (capelliFreePoly ℚ 3) :=
  ⟨(capelli_matrix_vanishes_iff ℚ 2 4).mpr (by norm_num),
   fun h ↦ by have h3 := (capelli_matrix_vanishes_iff ℚ 2 3).mp h; norm_num at h3⟩

end Capelli

end PaperLib.RingTheory.PolynomialIdentity
