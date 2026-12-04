module

public import PaperLib.RepresentationTheory.Quiver.RegularSimple

import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Quiver.EulerForm

/-!
# `τ`-Periodicity of Regular Simples and Rank Bound on Non-Homogeneous Orbits

Over an algebraically closed field `k` and a finite Euclidean quiver `Q`, this module establishes
that every regular simple module is `τ`-periodic and proves Ringel's rank bound on disjoint
non-homogeneous regular orbits:

1. **Periodicity (`exists_pos_iso_iterate_arTransObj_of_isRegularSimple`,
   `regularSimplePeriod`)**:
   Any regular simple `S` admits a minimal positive integer `r = regularSimplePeriod hS ≥ 1` with
   `(arTransObj k)^[r] S.obj ≅ S.obj`.
2. **Tits-form rank bound (`sum_regularSimplePeriod_sub_one_le_card_sub_two`)**:
   Any finite family `S` of pairwise `τ`-orbit-disjoint regular simples satisfies
   `∑ i, (regularSimplePeriod (hS i) - 1) ≤ Fintype.card Q - 2`, proved by constructing a
   block-diagonal `A_{rᵢ - 1}` positive-definite Tits quadratic form orthogonal to the radical
   vector `euclideanRadical Q` inside the kernel of `euclideanDefect Q`.
3. **Finite coverage (`exists_finite_nonhomogeneous_regularSimple_orbits`)**:
   There exist finitely many pairwise `τ`-orbit-disjoint non-homogeneous regular simples
   (`2 ≤ regularSimplePeriod`) covering every non-homogeneous regular simple up to `τ`-iteration
   and isomorphism.

## Main definitions

* `PaperLib.RepresentationTheory.Quiver.regularSimplePeriod`.

## Main results

* `PaperLib.RepresentationTheory.Quiver.exists_pos_iso_iterate_arTransObj_of_isRegularSimple`,
  `PaperLib.RepresentationTheory.Quiver.sum_regularSimplePeriod_sub_one_le_card_sub_two`,
  `PaperLib.RepresentationTheory.Quiver.exists_finite_nonhomogeneous_regularSimple_orbits`.

## References

* C. M. Ringel, *Tame Algebras and Integral Quadratic Forms*, Lecture Notes in Math. **1099**,
  Springer (1984), §3.6.
* D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative Algebras*,
  Vol. 2: *Tubes and Concealed Algebras of Euclidean Type*, LMS Student Texts **71**,
  Cambridge Univ. Press (2007), Ch. XII–XIII.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open _root_.RepresentationTheory.Quiver
open Function (iterate_succ_apply iterate_succ_apply' iterate_add_apply iterate_zero_apply)
open scoped BigOperators ModuleCat

namespace PaperLib.RepresentationTheory.Quiver

universe u v w

local instance instFinDimFullSubObjRegTrans {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : FiniteDimensional k M.obj :=
  (ModuleCat.finDimProp_iff k Λ _).mp M.2

private lemma fm_ext {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    {M N : (ModuleCat.finDimProp k Λ).FullSubcategory} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g :=
  (ModuleCat.finDimProp k Λ).hom_ext h

private lemma finMod_isZero_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) : IsZero M ↔ IsZero M.obj :=
  (IsZero.iff_id_eq_zero M).trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero M.obj).mpr (congrArg (·.hom) h),
     fun h ↦ fm_ext ((IsZero.iff_id_eq_zero M.obj).mp h)⟩

private lemma finMod_indec_iff {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (M : (ModuleCat.finDimProp k Λ).FullSubcategory) :
    Indecomposable M ↔ Indecomposable M.obj := by
  simp only [indecomposable_iff_idempotent_eq_zero_or_id, finMod_isZero_iff]
  exact and_congr_right fun _ ↦ ⟨fun h e he ↦
    (h ((ModuleCat.finDimProp k Λ).homMk e) (fm_ext he)).imp
      (congrArg InducedCategory.Hom.hom) (congrArg InducedCategory.Hom.hom),
    fun h e he ↦ (h e.hom (congrArg (·.hom) he)).imp fm_ext fm_ext⟩

/-! ### 1. `τ`-Periodicity and Tits-Form Rank Bound -/

section PeriodicityAndRankBound

private noncomputable def iterateRegTau {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (t : ℕ) (S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) :
    (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
  ⟨(arTransObj k)^[t] S.obj, (ModuleCat.finDimProp_iff k _ _).mpr
    (finiteDimensional_iterate_arTransObj k t S.obj)⟩

private lemma iterateRegTau_isRegularSimple {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) (t : ℕ) :
    isRegularSimple k (pathAlgebra k Q) (iterateRegTau.{u, v, w} t S) := by
  induction t with
  | zero => exact hS
  | succ t ih =>
    have h1 := isRegularSimple_arTransObj.{u, v, w} ih
    refine h1.of_iso ((ModuleCat.finDimProp k (pathAlgebra k Q)).isoMk (eqToIso ?_))
    change arTransObj k ((arTransObj k)^[t] S.obj) = (arTransObj k)^[t + 1] S.obj
    exact (iterate_succ_apply' (arTransObj k) t S.obj).symm

private lemma iterateRegTau_step_iso {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    (S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory) (t : ℕ) :
    arTransObj k (iterateRegTau.{u, v, w} t S).obj =
      (iterateRegTau.{u, v, w} (t + 1) S).obj := by
  change arTransObj k ((arTransObj k)^[t] S.obj) = (arTransObj k)^[t + 1] S.obj
  exact (iterate_succ_apply' (arTransObj k) t S.obj).symm

private lemma nonempty_iso_iterateRegTau_add_cancel {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S T : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) (hT : isRegularSimple k (pathAlgebra k Q) T)
      (t : ℕ)
    (he : Nonempty ((iterateRegTau.{u, v, w} t S).obj ≅ (iterateRegTau.{u, v, w} t T).obj)) :
    Nonempty (S.obj ≅ T.obj) := by
  induction t with
  | zero => exact he
  | succ t ih =>
    apply ih
    have hiS := ((finMod_indec_iff _).mp (iterateRegTau_isRegularSimple.{u, v,
      w} hS t).indecomposable)
    have hiT := ((finMod_indec_iff _).mp (iterateRegTau_isRegularSimple.{u, v,
      w} hT t).indecomposable)
    have hnPS : ¬ Projective (iterateRegTau.{u, v, w} t S).obj := fun hP ↦
      ((isRegularIndec_iff k _ _).mp
        (iterateRegTau_isRegularSimple.{u, v, w} hS t).isRegularIndec).2.1
          ((isPreprojectiveIndec_iff k _ _).mpr
            ⟨(iterateRegTau_isRegularSimple.{u, v, w} hS t).indecomposable, 0, hP⟩)
    have hnPT : ¬ Projective (iterateRegTau.{u, v, w} t T).obj := fun hP ↦
      ((isRegularIndec_iff k _ _).mp
        (iterateRegTau_isRegularSimple.{u, v, w} hT t).isRegularIndec).2.1
          ((isPreprojectiveIndec_iff k _ _).mpr
            ⟨(iterateRegTau_isRegularSimple.{u, v, w} hT t).indecomposable, 0, hP⟩)
    obtain ⟨e⟩ := he
    have : FiniteDimensional k (iterateRegTau.{u, v, w} (t + 1) S).obj := inferInstance
    have : FiniteDimensional k (iterateRegTau.{u, v, w} (t + 1) T).obj := inferInstance
    obtain ⟨einv⟩ := nonempty_iso_arInvTransObj_of_iso k e
    obtain ⟨eS⟩ := nonempty_iso_arInvTransObj_arTransObj k
      (iterateRegTau.{u, v, w} t S).obj hiS hnPS
    obtain ⟨eT⟩ := nonempty_iso_arInvTransObj_arTransObj k
      (iterateRegTau.{u, v, w} t T).obj hiT hnPT
    exact ⟨eS.symm ≪≫ eqToIso (by rw [iterateRegTau_step_iso]) ≪≫ einv ≪≫
      eqToIso (by rw [iterateRegTau_step_iso]) ≪≫ eT⟩

private lemma nonempty_iso_iterateRegTau_step {k : Type (max u v w)} [Field k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S T : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (_hS : isRegularSimple k (pathAlgebra k Q) S) (_hT : isRegularSimple k (pathAlgebra k Q) T)
    (t : ℕ) (he : Nonempty (S.obj ≅ T.obj)) :
    Nonempty ((iterateRegTau.{u, v, w} t S).obj ≅ (iterateRegTau.{u, v, w} t T).obj) := by
  induction t with
  | zero => exact he
  | succ t ih =>
    obtain ⟨e⟩ := ih
    have : FiniteDimensional k (iterateRegTau.{u, v, w} t S).obj := inferInstance
    have : FiniteDimensional k (iterateRegTau.{u, v, w} t T).obj := inferInstance
    obtain ⟨e1⟩ := nonempty_iso_arTransObj_of_iso k e
    exact ⟨eqToIso (iterateRegTau_step_iso S t).symm ≪≫ e1 ≪≫
      eqToIso (iterateRegTau_step_iso T t)⟩

private lemma two_mul_titsForm_chain_eq_sum_sq :
    ∀ (m : ℕ) (y : Fin m → ℤ),
      2 * (∑ a : Fin m, y a * y a -
        ∑ a : Fin m, ∑ b : Fin m, (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * (y a * y b)) =
        ∑ a : Fin m, (if (a : ℕ) = 0 then y a ^ 2 else 0) +
        ∑ a : Fin m, (if h : (a : ℕ) + 1 < m then (y a - y ⟨a + 1, h⟩) ^ 2 else 0) +
        ∑ a : Fin m, (if (a : ℕ) + 1 = m then y a ^ 2 else 0) := by
  intro m; induction m with
  | zero => intro y; simp
  | succ m ih =>
    intro y
    rcases m with _ | m'
    · simp; ring
    · let y' : Fin (m' + 1) → ℤ := fun a ↦ y a.castSucc
      have ih' := ih y'
      have hs1 : ∑ a : Fin (m' + 2), y a * y a =
          (∑ a : Fin (m' + 1), y' a * y' a) + y (Fin.last (m' + 1)) * y (Fin.last (m' + 1)) :=
        Fin.sum_univ_castSucc _
      have hcross :
          ∑ a : Fin (m' + 2), ∑ b : Fin (m' + 2),
            (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * (y a * y b) =
          (∑ a : Fin (m' + 1), ∑ b : Fin (m' + 1),
            (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * (y' a * y' b)) +
            y ⟨m', by omega⟩ * y (Fin.last (m' + 1)) := by
        rw [Fin.sum_univ_castSucc]
        have hlast0 :
            ∑ b : Fin (m' + 2),
              (if (b : ℕ) = (Fin.last (m' + 1) : ℕ) + 1 then (1 : ℤ) else 0) *
                (y (Fin.last (m' + 1)) * y b) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            have hb : (b : ℕ) < m' + 2 := b.isLt
            simp [Fin.val_last, show (b : ℕ) ≠ m' + 1 + 1 by omega]
        rw [hlast0, add_zero]
        have hsplit (a : Fin (m' + 1)) :
            ∑ b : Fin (m' + 2),
              (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * (y a.castSucc * y b) =
            (∑ b : Fin (m' + 1),
              (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * (y' a * y' b)) +
              (if (a : ℕ) = m' then y a.castSucc * y (Fin.last (m' + 1)) else 0) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Fin.val_castSucc]
          by_cases ha : (a : ℕ) = m'
          · rw [ite_eq_left (by omega), ite_eq_left ha, one_mul]
          · rw [ite_eq_right (by omega), ite_eq_right ha, zero_mul]
        simp_rw [Fin.val_castSucc, hsplit]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single ⟨m', by omega⟩]
        · simp
        · intro a _ hne; exact ite_eq_right fun heq ↦ hne (Fin.ext heq)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hr1 : ∑ a : Fin (m' + 2), (if (a : ℕ) = 0 then y a ^ 2 else 0) =
          ∑ a : Fin (m' + 1), (if (a : ℕ) = 0 then y' a ^ 2 else 0) := by
        rw [Fin.sum_univ_castSucc]; simp [y']
      have hr2 :
          ∑ a : Fin (m' + 2), (if h : (a : ℕ) + 1 < m' + 2 then (y a - y ⟨a + 1, h⟩) ^ 2 else 0) =
          (∑ a : Fin (m' + 1),
            (if h : (a : ℕ) + 1 < m' + 1 then (y' a - y' ⟨a + 1, h⟩) ^ 2 else 0)) +
            (y ⟨m', by omega⟩ - y (Fin.last (m' + 1))) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (if h : (Fin.last (m' + 1) : ℕ) + 1 < m' + 2 then
            (y (Fin.last (m' + 1)) - y ⟨_, h⟩) ^ 2 else 0) = 0 :=
          dite_eq_right (by simp)
        rw [hlast, add_zero, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have heq_lt (a : Fin m') :
            (if h : (a.castSucc.castSucc : ℕ) + 1 < m' + 2 then
              (y a.castSucc.castSucc - y ⟨_, h⟩) ^ 2 else 0) =
            (if h : (a.castSucc : ℕ) + 1 < m' + 1 then
              (y' a.castSucc - y' ⟨_, h⟩) ^ 2 else 0) := by
          have ha : (a : ℕ) < m' := a.isLt
          rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
            dite_eq_left (by simp only [Fin.val_castSucc]; omega)]
          rfl
        simp_rw [heq_lt]
        have hm'2 :
            (if h : ((Fin.last m' : Fin (m' + 1)).castSucc : ℕ) + 1 < m' + 2 then
              (y (Fin.last m').castSucc - y ⟨_, h⟩) ^ 2 else 0) =
            (y ⟨m', by omega⟩ - y (Fin.last (m' + 1))) ^ 2 := by
          rw [dite_eq_left (by simp)]
          congr 2
        have hm'3 :
            (if h : (Fin.last m' : Fin (m' + 1)).1 + 1 < m' + 1 then
              (y' (Fin.last m') - y' ⟨_, h⟩) ^ 2 else 0) = 0 :=
          dite_eq_right (by simp)
        rw [hm'2, hm'3, add_zero]
      have hr3 : ∑ a : Fin (m' + 2), (if (a : ℕ) + 1 = m' + 2 then y a ^ 2 else 0) =
          y (Fin.last (m' + 1)) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hs0 : (∑ a : Fin (m' + 1),
            if (a.castSucc : ℕ) + 1 = m' + 2 then y a.castSucc ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            have ha : (a : ℕ) < m' + 1 := a.isLt
            exact ite_eq_right (by simp only [Fin.val_castSucc]; omega)
        rw [hs0, zero_add, ite_eq_left (by simp)]
      have hr3' : ∑ a : Fin (m' + 1), (if (a : ℕ) + 1 = m' + 1 then y' a ^ 2 else 0) =
          y ⟨m', by omega⟩ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        have hs0 : (∑ a : Fin m',
            if (a.castSucc : ℕ) + 1 = m' + 1 then y' a.castSucc ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by
            have ha : (a : ℕ) < m' := a.isLt
            exact ite_eq_right (by simp only [Fin.val_castSucc]; omega)
        rw [hs0, zero_add, ite_eq_left (by simp)]
        rfl
      rw [hs1, hcross, hr1, hr2, hr3]
      rw [hr3'] at ih'
      linarith

private lemma chain_coeffs_zero_of_sum_sq_eq_zero {m : ℕ} {y : Fin m → ℤ}
    (hy : ∑ a : Fin m, (if (a : ℕ) = 0 then y a ^ 2 else 0) +
      ∑ a : Fin m, (if h : (a : ℕ) + 1 < m then (y a - y ⟨a + 1, h⟩) ^ 2 else 0) +
      ∑ a : Fin m, (if (a : ℕ) + 1 = m then y a ^ 2 else 0) = 0) :
    ∀ a : Fin m, y a = 0 := by
  have h1_nn : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      (0 : ℤ) ≤ if (a : ℕ) = 0 then y a ^ 2 else 0 := fun a _ ↦ by split_ifs <;> positivity
  have h2_nn : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      (0 : ℤ) ≤ if h : (a : ℕ) + 1 < m then (y a - y ⟨a + 1, h⟩) ^ 2 else 0 := fun a _ ↦ by
    split_ifs <;> positivity
  have h3_nn : ∀ a ∈ (Finset.univ : Finset (Fin m)),
      (0 : ℤ) ≤ if (a : ℕ) + 1 = m then y a ^ 2 else 0 := fun a _ ↦ by split_ifs <;> positivity
  have hs1 : 0 ≤ ∑ a : Fin m, (if (a : ℕ) = 0 then y a ^ 2 else 0) := Finset.sum_nonneg h1_nn
  have hs2 : 0 ≤ ∑ a : Fin m, (if h : (a : ℕ) + 1 < m then (y a - y ⟨a + 1, h⟩) ^ 2 else 0) :=
    Finset.sum_nonneg h2_nn
  have hs3 : 0 ≤ ∑ a : Fin m, (if (a : ℕ) + 1 = m then y a ^ 2 else 0) := Finset.sum_nonneg h3_nn
  have hz1 : ∑ a : Fin m, (if (a : ℕ) = 0 then y a ^ 2 else 0) = 0 := by omega
  have hz2 : ∑ a : Fin m, (if h : (a : ℕ) + 1 < m then (y a - y ⟨a + 1, h⟩) ^ 2 else 0) = 0 := by
    omega
  have ha_nat : ∀ k : ℕ, ∀ hk : k < m, y ⟨k, hk⟩ = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro hk
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg h1_nn).mp hz1 ⟨0, hk⟩ (Finset.mem_univ _)
      rw [ite_eq_left rfl] at h0
      exact sq_eq_zero_iff.mp h0
    | succ k ihk =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hstep :=
        (Finset.sum_eq_zero_iff_of_nonneg h2_nn).mp hz2 ⟨k, hk'⟩ (Finset.mem_univ _)
      rw [dite_eq_left hk] at hstep
      have hdiff : y ⟨k, hk'⟩ - y ⟨k + 1, hk⟩ = 0 := sq_eq_zero_iff.mp hstep
      have hprev := ihk hk'
      omega
  intro a
  exact ha_nat a.1 a.2

private lemma linearIndependent_radical_and_regularSimples {k : Type (max u v w)} [Field k]
    [IsAlgClosed k] {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {n : ℕ} (m : Fin n → ℕ)
    (S : (α : Fin n) → Fin (m α) → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (hS : ∀ α a, isRegularSimple k (pathAlgebra k Q) (S α a))
    (hStep : ∀ (α : Fin n) (a : Fin (m α)) (ha : (a : ℕ) + 1 < m α),
      Nonempty (arTransObj k (S α a).obj ≅ (S α ⟨a + 1, ha⟩).obj))
    (hDisj : ∀ (α : Fin n) (a : Fin (m α)) (β : Fin n) (b : Fin (m β)),
      (α, (a : ℕ)) ≠ (β, (b : ℕ)) → ¬ Nonempty ((S α a).obj ≅ (S β b).obj))
    (hNoWrap : ∀ (α : Fin n) (a : Fin (m α)) (β : Fin n) (b : Fin (m β)),
      Nonempty (arTransObj k (S α a).obj ≅ (S β b).obj) →
      α = β ∧ (b : ℕ) = (a : ℕ) + 1) :
    1 + ∑ α : Fin n, m α ≤ Fintype.card Q - 1 := by
  classical
  let ι := Unit ⊕ Σ α : Fin n, Fin (m α)
  let vZ : ι → (Q → ℤ) := Sum.elim (fun _ ↦ euclideanRadical Q)
    (fun p ↦ intDimVector.{u, v, w} k Q (S p.1 p.2).obj)
  let vQ : ι → (Q → ℚ) := fun x q ↦ (vZ x q : ℚ)
  have heul_pair (α : Fin n) (a : Fin (m α)) (β : Fin n) (b : Fin (m β)) :
      TauCeti.eulerForm Q (intDimVector.{u, v, w} k Q (S α a).obj)
        (intDimVector.{u, v, w} k Q (S β b).obj) =
      if α = β ∧ (b : ℕ) = (a : ℕ) then 1
      else if α = β ∧ (b : ℕ) = (a : ℕ) + 1 then -1
      else 0 := by
    rw [eulerForm_intDimVector_eq_finrank_hom_sub_finrank_ext_one.{u, v, w}]
    by_cases hsame : α = β ∧ (b : ℕ) = (a : ℕ)
    · rcases hsame with ⟨rfl, hba⟩
      have hab : a = b := Fin.ext hba.symm
      subst hab
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hhom1 := finrank_hom_isRegularSimple_eq_one_of_iso.{u, v, w} (hS α a) (hS α a)
        ⟨Iso.refl _⟩
      have hnot : ¬ Nonempty (arTransObj k (S α a).obj ≅ (S α a).obj) := fun h ↦ by
        have hw := hNoWrap α a α a h
        omega
      have : Subsingleton (Ext.{max u v w} (S α a).obj (S α a).obj 1) :=
        subsingleton_ext_one_isRegularSimple_of_not_iso.{u, v, w} (hS α a) (hS α a) hnot
      rw [hhom1, Module.finrank_zero_of_subsingleton]; omega
    · rw [ite_eq_right hsame]
      have hsub_hom : Subsingleton ((S α a).obj ⟶ (S β b).obj) :=
        subsingleton_hom_of_isRegularSimple_of_not_iso.{u, v, w} (hS α a) (hS β b)
          (hDisj α a β b fun h ↦ hsame ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩)
      rw [Module.finrank_zero_of_subsingleton]
      by_cases hsucc : α = β ∧ (b : ℕ) = (a : ℕ) + 1
      · rcases hsucc with ⟨rfl, hba⟩
        rw [ite_eq_left ⟨rfl, hba⟩]
        have ha1 : (a : ℕ) + 1 < m α := hba ▸ b.isLt
        have hba_fin : b = ⟨a + 1, ha1⟩ := Fin.ext hba
        rw [hba_fin]
        rw [finrank_ext_one_isRegularSimple_eq_one.{u, v, w} (hS α a) (hS α ⟨a + 1, ha1⟩)
          (hStep α a ha1)]
        norm_num
      · rw [ite_eq_right hsucc]
        have hnot_ext : ¬ Nonempty (arTransObj k (S α a).obj ≅ (S β b).obj) := fun h ↦
          hsucc (hNoWrap α a β b h)
        have : Subsingleton (Ext.{max u v w} (S α a).obj (S β b).obj 1) :=
          subsingleton_ext_one_isRegularSimple_of_not_iso.{u, v, w} (hS α a) (hS β b) hnot_ext
        rw [Module.finrank_zero_of_subsingleton]; norm_num
  have hlin : LinearIndependent ℚ vQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ x : ι, (c x).den
    have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ (c x).pos
    let y : ι → ℤ := fun x ↦ ((D : ℚ) * c x).num
    have hy_eq (x : ι) : ((y x : ℤ) : ℚ) = (D : ℚ) * c x := by
      have hdvd : (c x).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ x)
      obtain ⟨q, hq⟩ := hdvd
      have hmul : (D : ℚ) * c x = (((q : ℤ) * (c x).num : ℤ) : ℚ) := by
        rw [hq, Nat.cast_mul, mul_assoc]
        have hden : ((c x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c x).pos.ne'
        conv_lhs => rhs; rhs; rw [← Rat.num_div_den (c x)]
        field_simp
        push_cast; ring
      dsimp only [y]; rw [hmul, Rat.num_intCast]
    have hsumZ : ∑ x : ι, y x • vZ x = 0 := by
      funext q
      have hq : (∑ x : ι, (y x • vZ x) q : ℚ) = 0 := by
        have hc_q := congrFun hc q
        rw [Pi.zero_apply] at hc_q
        have hscaled := congrArg ((D : ℚ) * ·) hc_q
        rw [mul_zero, Finset.sum_apply, Finset.mul_sum] at hscaled
        simp only [Pi.smul_apply, smul_eq_mul] at hscaled ⊢
        push_cast
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hscaled
        rw [hy_eq x, mul_assoc]
      exact Int.cast_injective (α := ℚ) (by simpa using hq)
    let w : Q → ℤ := ∑ p : Σ α : Fin n, Fin (m α), y (.inr p) • vZ (.inr p)
    have hw_rad : w = -(y (.inl ()) • euclideanRadical Q) := by
      have hsplit := Fintype.sum_sum_type (fun x : ι ↦ y x • vZ x)
      rw [hsplit] at hsumZ
      change (∑ u : Unit, y (.inl u) • vZ (.inl u)) + w = 0 at hsumZ
      rw [Fintype.sum_unique] at hsumZ
      exact eq_neg_of_add_eq_zero_right hsumZ
    have htits_w0 : TauCeti.titsForm Q w = 0 := by
      rw [hw_rad, QuadraticMap.map_neg, QuadraticMap.map_smul, titsForm_euclideanRadical, smul_zero]
    have htits_w_expand : TauCeti.titsForm Q w =
        ∑ α : Fin n, (∑ a : Fin (m α), y (.inr ⟨α, a⟩) * y (.inr ⟨α, a⟩) -
          ∑ a : Fin (m α), ∑ b : Fin (m α),
            (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) *
              (y (.inr ⟨α, a⟩) * y (.inr ⟨α, b⟩))) := by
      rw [TauCeti.titsForm_def]
      dsimp only [w]
      conv_lhs => arg 1; rw [map_sum]
      rw [LinearMap.sum_apply]
      simp_rw [LinearMap.map_smul₂, smul_eq_mul,
        map_sum, map_smul, smul_eq_mul, Fintype.sum_sigma, vZ, Sum.elim_inr]
      have hinner (α : Fin n) (a : Fin (m α)) :
          (∑ β : Fin n, ∑ b : Fin (m β), y (.inr ⟨β, b⟩) *
            TauCeti.eulerForm Q (intDimVector.{u, v, w} k Q (S α a).obj)
              (intDimVector.{u, v, w} k Q (S β b).obj)) =
          y (.inr ⟨α, a⟩) - ∑ b : Fin (m α),
            (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * y (.inr ⟨α, b⟩) := by
        simp_rw [heul_pair]
        rw [Finset.sum_eq_single α]
        · have hs1 : ∑ b : Fin (m α), y (.inr ⟨α, b⟩) *
              (if α = α ∧ (b : ℕ) = (a : ℕ) then (1 : ℤ)
                else if α = α ∧ (b : ℕ) = (a : ℕ) + 1 then -1 else 0) =
              ∑ b : Fin (m α),
                ((if (b : ℕ) = (a : ℕ) then y (.inr ⟨α, b⟩) else 0) -
                  (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) * y (.inr ⟨α, b⟩)) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hba : (b : ℕ) = (a : ℕ)
            · simp [hba]
            · by_cases hba1 : (b : ℕ) = (a : ℕ) + 1
              · simp [hba1]
              · simp [hba, hba1]
          rw [hs1, Finset.sum_sub_distrib, Finset.sum_eq_single a]
          · simp
          · intro b _ hne
            exact ite_eq_right (fun heq ↦ hne (Fin.ext heq))
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro β _ hne
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp [hne.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hinner, mul_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have h2 : (0 : ℤ) = ∑ α : Fin n,
        (∑ a : Fin (m α), (if (a : ℕ) = 0 then y (.inr ⟨α, a⟩) ^ 2 else 0) +
         ∑ a : Fin (m α), (if h : (a : ℕ) + 1 < m α then
           (y (.inr ⟨α, a⟩) - y (.inr ⟨α, ⟨a + 1, h⟩⟩)) ^ 2 else 0) +
         ∑ a : Fin (m α), (if (a : ℕ) + 1 = m α then y (.inr ⟨α, a⟩) ^ 2 else 0)) := by
      calc (0 : ℤ) = 2 * TauCeti.titsForm Q w := by rw [htits_w0, mul_zero]
        _ = ∑ α : Fin n, 2 * (∑ a : Fin (m α), y (.inr ⟨α, a⟩) * y (.inr ⟨α, a⟩) -
              ∑ a : Fin (m α), ∑ b : Fin (m α),
                (if (b : ℕ) = (a : ℕ) + 1 then (1 : ℤ) else 0) *
                  (y (.inr ⟨α, a⟩) * y (.inr ⟨α, b⟩))) := by
            rw [htits_w_expand, Finset.mul_sum]
        _ = _ := Finset.sum_congr rfl fun α _ ↦
            two_mul_titsForm_chain_eq_sum_sq (m α) (fun a ↦ y (.inr ⟨α, a⟩))
    have hterm_nn : ∀ α ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤
        ∑ a : Fin (m α), (if (a : ℕ) = 0 then y (.inr ⟨α, a⟩) ^ 2 else 0) +
        ∑ a : Fin (m α), (if h : (a : ℕ) + 1 < m α then
          (y (.inr ⟨α, a⟩) - y (.inr ⟨α, ⟨a + 1, h⟩⟩)) ^ 2 else 0) +
        ∑ a : Fin (m α), (if (a : ℕ) + 1 = m α then y (.inr ⟨α, a⟩) ^ 2 else 0) :=
      fun α _ ↦ by
        have h1 : 0 ≤ ∑ a : Fin (m α), (if (a : ℕ) = 0 then y (.inr ⟨α, a⟩) ^ 2 else 0) :=
          Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
        have h2' : 0 ≤ ∑ a : Fin (m α), (if h : (a : ℕ) + 1 < m α then
            (y (.inr ⟨α, a⟩) - y (.inr ⟨α, ⟨a + 1, h⟩⟩)) ^ 2 else 0) :=
          Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
        have h3 : 0 ≤ ∑ a : Fin (m α), (if (a : ℕ) + 1 = m α then y (.inr ⟨α, a⟩) ^ 2 else 0) :=
          Finset.sum_nonneg fun a _ ↦ by split_ifs <;> positivity
        omega
    have hy_inr : ∀ α (a : Fin (m α)), y (.inr ⟨α, a⟩) = 0 := fun α a ↦
      chain_coeffs_zero_of_sum_sq_eq_zero
        ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h2.symm α (Finset.mem_univ α)) a
    have hw0 : w = 0 := Finset.sum_eq_zero fun p _ ↦ by rw [hy_inr p.1 p.2, zero_smul]
    have hy_inl : y (.inl ()) = 0 := by
      have h0 := congrFun (hw0.symm.trans hw_rad) (euclideanBaseVertex Q)
      simpa [euclideanRadical_baseVertex] using h0
    intro x
    have hyx : y x = 0 := by
      rcases x with u | ⟨α, a⟩
      · cases u; exact hy_inl
      · exact hy_inr α a
    have hDx : (D : ℚ) * c x = 0 := by rw [← hy_eq x, hyx, Int.cast_zero]
    exact (mul_eq_zero.mp hDx).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  let defectℚ : (Q → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f ↦ ∑ i : Q, ∑ j : Q, (euclideanRadical Q i : ℚ) *
        (if i = j then (1 : ℚ) else 0) * f j -
        ∑ i : Q, ∑ j : Q, (euclideanRadical Q i : ℚ) * (Fintype.card (i ⟶ j) : ℚ) * f j
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∀ i j : Q, (euclideanRadical Q i : ℚ) * (if i = j then (1 : ℚ) else 0) *
            (r * f j) = r * ((euclideanRadical Q i : ℚ) * (if i = j then (1 : ℚ) else 0) * f j) :=
          fun _ _ ↦ by ring
        have h2 : ∀ i j : Q, (euclideanRadical Q i : ℚ) * (Fintype.card (i ⟶ j) : ℚ) *
            (r * f j) = r * ((euclideanRadical Q i : ℚ) * (Fintype.card (i ⟶ j) : ℚ) * f j) :=
          fun _ _ ↦ by ring
        simp_rw [h1, h2, ← Finset.mul_sum]; ring }
  have hdefℚ_eq (d : Q → ℤ) : defectℚ (fun q ↦ (d q : ℚ)) = (euclideanDefect Q d : ℚ) := by
    rw [euclideanDefect_def, TauCeti.eulerForm_eq_sum_card]
    dsimp only [defectℚ, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij; simp [hij.symm]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hv_mem (x : ι) : vQ x ∈ LinearMap.ker defectℚ := by
    rw [LinearMap.mem_ker, hdefℚ_eq]
    rcases x with u | ⟨α, a⟩
    · simp [vZ, euclideanDefect_radical]
    · simp [vZ, defect_eq_zero_of_regularClass.{u, v, w} (hS α a).regularClass]
  let i₀ := euclideanBaseVertex Q
  let P₀ := indecProjModule (ULift.{max u v w} ℚ) Q i₀
  let v₀ : Q → ℚ := fun q ↦ (intDimVector.{u, v, w} (ULift.{max u v w} ℚ) Q P₀ q : ℚ)
  have hv₀_ne0 : defectℚ v₀ ≠ 0 := by
    dsimp only [v₀]
    rw [hdefℚ_eq, euclideanDefect_intDimVector_indecProjModule.{u, v, w},
      euclideanRadical_baseVertex]
    norm_num
  have hrange_top : LinearMap.range defectℚ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      have hpos : 0 < Module.finrank ℚ (LinearMap.range defectℚ) := by
        refine Module.finrank_pos_iff.mpr ⟨⟨defectℚ v₀, v₀, rfl⟩, 0, fun h0 ↦ hv₀_ne0 ?_⟩
        exact congrArg Subtype.val h0
      have hle : Module.finrank ℚ (LinearMap.range defectℚ) ≤ 1 :=
        (Submodule.finrank_le (LinearMap.range defectℚ)).trans_eq (Module.finrank_self ℚ)
      rw [Module.finrank_self]
      omega)
  have hker_dim : Module.finrank ℚ (LinearMap.ker defectℚ) + 1 = Fintype.card Q := by
    have hrn := defectℚ.finrank_range_add_finrank_ker
    rw [hrange_top, finrank_top, Module.finrank_self, Module.finrank_pi] at hrn
    omega
  let vKer : ι → LinearMap.ker defectℚ := fun x ↦ ⟨vQ x, hv_mem x⟩
  have hlin_ker : LinearIndependent ℚ vKer :=
    hlin.of_comp (LinearMap.ker defectℚ).subtype
  have hcard_le : Fintype.card ι ≤ Module.finrank ℚ (LinearMap.ker defectℚ) :=
    hlin_ker.fintype_card_le_finrank
  have hcard_eq : Fintype.card ι = 1 + ∑ α : Fin n, m α := by
    dsimp only [ι]; rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]; simp
  omega

/-- Over an algebraically closed field `k`, every regular simple module is `τ`-periodic:
there exists `r ≥ 1` such that `(arTransObj k)^[r] S.obj ≅ S.obj`. -/
theorem exists_pos_iso_iterate_arTransObj_of_isRegularSimple {k : Type (max u v w)} [Field k]
    [IsAlgClosed k] {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) :
    ∃ r : ℕ, 0 < r ∧ Nonempty ((arTransObj k)^[r] S.obj ≅ S.obj) := by
  by_contra hno
  push Not at hno
  have hdisj : ∀ a b : ℕ, a ≠ b →
      ¬ Nonempty ((iterateRegTau.{u, v, w} a S).obj ≅ (iterateRegTau.{u, v, w} b S).obj) := by
    have hlt_aux : ∀ a b : ℕ, a < b →
        ¬ Nonempty ((iterateRegTau.{u, v, w} a S).obj ≅
          (iterateRegTau.{u, v, w} b S).obj) := by
      intro a b hlt ⟨e⟩
      have hdiff : 0 < b - a := Nat.sub_pos_of_lt hlt
      have he' : Nonempty ((iterateRegTau.{u, v, w} a S).obj ≅
          (iterateRegTau.{u, v, w} a (iterateRegTau.{u, v, w} (b - a) S)).obj) := by
        refine ⟨e ≪≫ eqToIso ?_⟩
        change (arTransObj k)^[b] S.obj = (arTransObj k)^[a] ((arTransObj k)^[b - a] S.obj)
        rw [← iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      obtain ⟨ec⟩ := nonempty_iso_iterateRegTau_add_cancel.{u, v, w} hS
        (iterateRegTau_isRegularSimple.{u, v, w} hS (b - a)) a he'
      exact (hno (b - a) hdiff).false ec.symm
    intro a b hab ⟨e⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hlt_aux a b hlt ⟨e⟩
    · exact hab rfl
    · exact hlt_aux b a hgt ⟨e.symm⟩
  let m : Fin 1 → ℕ := fun _ ↦ Fintype.card Q
  let Sfam : (α : Fin 1) → Fin (m α) → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    fun _ a ↦ iterateRegTau.{u, v, w} a S
  have hle := linearIndependent_radical_and_regularSimples.{u, v, w} m Sfam
    (fun _ a ↦ iterateRegTau_isRegularSimple.{u, v, w} hS a)
    (fun _ a ha ↦ ⟨eqToIso (iterateRegTau_step_iso S a)⟩)
    (fun α a β b hne ↦ hdisj a b (fun h ↦ hne (Prod.ext (Subsingleton.elim α β) h)))
    (fun α a β b ⟨e⟩ ↦ by
      refine ⟨Subsingleton.elim α β, ?_⟩
      have he' : Nonempty ((iterateRegTau.{u, v, w} (a + 1) S).obj ≅
          (iterateRegTau.{u, v, w} b S).obj) :=
        ⟨eqToIso (iterateRegTau_step_iso S a).symm ≪≫ e⟩
      by_contra hne
      exact hdisj (a + 1) b (fun heq ↦ hne heq.symm) he')
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, m] at hle
  have hcard_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨euclideanBaseVertex Q⟩
  omega

/-- The minimal positive `τ`-period of a regular simple module over an algebraically closed field
`k`. -/
noncomputable def regularSimplePeriod {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (exists_pos_iso_iterate_arTransObj_of_isRegularSimple.{u, v, w} hS)

/-- The minimal `τ`-period `regularSimplePeriod` is strictly positive. -/
theorem regularSimplePeriod_pos {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) :
    0 < regularSimplePeriod.{u, v, w} hS := by
  dsimp only [regularSimplePeriod]
  exact (@Nat.find_spec _ (Classical.decPred _)
    (exists_pos_iso_iterate_arTransObj_of_isRegularSimple.{u, v, w} hS)).1

/-- Periodicity isomorphism at `r = regularSimplePeriod hS`:
`(arTransObj k)^[r] S.obj ≅ S.obj`. -/
theorem nonempty_iso_iterate_regularSimplePeriod {k : Type (max u v w)} [Field k] [IsAlgClosed k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) :
    Nonempty ((arTransObj k)^[regularSimplePeriod.{u, v, w} hS] S.obj ≅ S.obj) := by
  dsimp only [regularSimplePeriod]
  exact (@Nat.find_spec _ (Classical.decPred _)
    (exists_pos_iso_iterate_arTransObj_of_isRegularSimple.{u, v, w} hS)).2

/-- Minimality of `regularSimplePeriod hS`: no `0 < t < r` satisfies `(arTransObj k)^[t] S.obj ≅
S.obj`. -/
theorem not_nonempty_iso_iterate_lt_regularSimplePeriod {k : Type (max u v w)} [Field k]
    [IsAlgClosed k] {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) {t : ℕ} (ht0 : 0 < t)
    (ht : t < regularSimplePeriod.{u, v, w} hS) :
    ¬ Nonempty ((arTransObj k)^[t] S.obj ≅ S.obj) := by
  dsimp only [regularSimplePeriod] at ht
  exact fun h ↦ @Nat.find_min _ (Classical.decPred _)
    (exists_pos_iso_iterate_arTransObj_of_isRegularSimple.{u, v, w} hS) t ht ⟨ht0, h⟩

/-- Any two `τ`-iterates of `S` within `[0, regularSimplePeriod hS)` are isomorphic iff their
indices agree. -/
theorem iterate_arTransObj_iso_iff_lt_period {k : Type (max u v w)} [Field k] [IsAlgClosed k]
    {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) {a b : ℕ}
    (ha : a < regularSimplePeriod.{u, v, w} hS) (hb : b < regularSimplePeriod.{u, v, w} hS) :
    Nonempty ((arTransObj k)^[a] S.obj ≅ (arTransObj k)^[b] S.obj) ↔ a = b := by
  have hlt_aux : ∀ x y : ℕ, x < y → y < regularSimplePeriod.{u, v, w} hS →
      ¬ Nonempty ((arTransObj k)^[x] S.obj ≅ (arTransObj k)^[y] S.obj) := by
    intro x y hxy hy ⟨e⟩
    have he' : Nonempty ((iterateRegTau.{u, v, w} x S).obj ≅
        (iterateRegTau.{u, v, w} x (iterateRegTau.{u, v, w} (y - x) S)).obj) := by
      refine ⟨e ≪≫ eqToIso ?_⟩
      change (arTransObj k)^[y] S.obj = (arTransObj k)^[x] ((arTransObj k)^[y - x] S.obj)
      rw [← iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hxy)]
    obtain ⟨ec⟩ := nonempty_iso_iterateRegTau_add_cancel.{u, v, w} hS
      (iterateRegTau_isRegularSimple.{u, v, w} hS (y - x)) x he'
    exact not_nonempty_iso_iterate_lt_regularSimplePeriod.{u, v, w} hS
      (Nat.sub_pos_of_lt hxy) (by omega) ⟨ec.symm⟩
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Iso.refl _⟩⟩
  by_contra hne
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt_aux a b hlt hb ⟨e⟩
  · exact hne rfl
  · exact hlt_aux b a hgt ha ⟨e.symm⟩

private lemma mod_iterateRegTau_iso {k : Type (max u v w)} [Field k] [IsAlgClosed k] {Q : Type v}
    [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [IsEuclideanQuiver Q]
    {S : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
    (hS : isRegularSimple k (pathAlgebra k Q) S) (t : ℕ) :
    Nonempty ((iterateRegTau.{u, v, w} t S).obj ≅
      (iterateRegTau.{u, v, w} (t % regularSimplePeriod.{u, v, w} hS) S).obj) := by
  let r := regularSimplePeriod.{u, v, w} hS
  have hmul : ∀ q : ℕ, Nonempty ((iterateRegTau.{u, v, w} (q * r) S).obj ≅ S.obj) := fun q ↦ by
    induction q with
    | zero => rw [Nat.zero_mul]; exact ⟨Iso.refl _⟩
    | succ q ih =>
      obtain ⟨e0⟩ := nonempty_iso_iterate_regularSimplePeriod.{u, v, w} hS
      obtain ⟨eqr⟩ := ih
      obtain ⟨eh⟩ := nonempty_iso_iterateRegTau_step.{u, v, w}
        (iterateRegTau_isRegularSimple.{u, v, w} hS (q * r)) hS r ⟨eqr⟩
      refine ⟨eqToIso ?_ ≪≫ eh ≪≫ e0⟩
      change (arTransObj k)^[(q + 1) * r] S.obj = (arTransObj k)^[r] ((arTransObj k)^[q * r] S.obj)
      rw [Nat.succ_mul, add_comm (q * r) r, iterate_add_apply]
  obtain ⟨eqr⟩ := hmul (t / r)
  obtain ⟨es⟩ := nonempty_iso_iterateRegTau_step.{u, v, w}
    (iterateRegTau_isRegularSimple.{u, v, w} hS (t / r * r)) hS (t % r) ⟨eqr⟩
  refine ⟨eqToIso ?_ ≪≫ es⟩
  change (arTransObj k)^[t] S.obj = (arTransObj k)^[t % r] ((arTransObj k)^[t / r * r] S.obj)
  rw [← iterate_add_apply, add_comm (t % r), Nat.mul_comm (t / r) r, Nat.div_add_mod t r]

/-- **Ringel's rank bound on non-homogeneous regular tubes**: for any finite family `S` of
pairwise `τ`-orbit-disjoint regular simples, `∑ i, (regularSimplePeriod (hS i) - 1) ≤
Fintype.card Q - 2`. -/
theorem sum_regularSimplePeriod_sub_one_le_card_sub_two {k : Type (max u v w)} [Field k]
    [IsAlgClosed k] {Q : Type v} [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] {n : ℕ}
    (S : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
    (hS : ∀ i, isRegularSimple k (pathAlgebra k Q) (S i))
    (hDisj : ∀ i j, i ≠ j → ∀ t : ℕ,
      ¬ Nonempty ((arTransObj k)^[t] (S i).obj ≅ (S j).obj)) :
    ∑ i : Fin n, (regularSimplePeriod.{u, v, w} (hS i) - 1) ≤ Fintype.card Q - 2 := by
  let m : Fin n → ℕ := fun i ↦ regularSimplePeriod.{u, v, w} (hS i) - 1
  let Sfam : (α : Fin n) → Fin (m α) → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    fun α a ↦ iterateRegTau.{u, v, w} a (S α)
  have hSfam : ∀ α a, isRegularSimple k (pathAlgebra k Q) (Sfam α a) := fun α a ↦
    iterateRegTau_isRegularSimple.{u, v, w} (hS α) a
  have hStep : ∀ (α : Fin n) (a : Fin (m α)) (ha : (a : ℕ) + 1 < m α),
      Nonempty (arTransObj k (Sfam α a).obj ≅ (Sfam α ⟨a + 1, ha⟩).obj) := fun α a ha ↦
    ⟨eqToIso (iterateRegTau_step_iso (S α) a)⟩
  have hOrbitDisj : ∀ (α : Fin n) (a : Fin (m α)) (β : Fin n) (b : Fin (m β)),
      (α, (a : ℕ)) ≠ (β, (b : ℕ)) → ¬ Nonempty ((Sfam α a).obj ≅ (Sfam β b).obj) := by
    have hle_aux : ∀ (α : Fin n) (a : Fin (m α)) (β : Fin n) (b : Fin (m β)),
        α ≠ β → (a : ℕ) ≤ b → ¬ Nonempty ((Sfam α a).obj ≅ (Sfam β b).obj) := by
      intro α a β b hαβ hle ⟨e⟩
      have hsub : Nonempty ((iterateRegTau.{u, v, w} a (S α)).obj ≅
          (iterateRegTau.{u, v, w} a (iterateRegTau.{u, v, w} (b - a) (S β))).obj) := by
        refine ⟨e ≪≫ eqToIso ?_⟩
        change (arTransObj k)^[b] (S β).obj = (arTransObj k)^[a] ((arTransObj k)^[b - a] (S β).obj)
        rw [← iterate_add_apply, Nat.add_sub_cancel' hle]
      obtain ⟨ec⟩ := nonempty_iso_iterateRegTau_add_cancel.{u, v, w} (hS α)
        (iterateRegTau_isRegularSimple.{u, v, w} (hS β) (b - a)) a hsub
      exact hDisj β α (Ne.symm hαβ) (b - a) ⟨ec.symm⟩
    intro α a β b hne ⟨e⟩
    by_cases hαβ : α = β
    · subst hαβ
      have hab : (a : ℕ) ≠ b := fun h ↦ hne (congrArg (α, ·) h)
      have ha : (a : ℕ) < regularSimplePeriod.{u, v, w} (hS α) :=
        Nat.lt_of_lt_of_le a.2 (Nat.sub_le _ _)
      have hb : (b : ℕ) < regularSimplePeriod.{u, v, w} (hS α) :=
        Nat.lt_of_lt_of_le b.2 (Nat.sub_le _ _)
      exact hab ((iterate_arTransObj_iso_iff_lt_period.{u, v, w} (hS α) ha hb).mp ⟨e⟩)
    · rcases le_total (a : ℕ) b with hle | hle
      · exact hle_aux α a β b hαβ hle ⟨e⟩
      · exact hle_aux β b α a (Ne.symm hαβ) hle ⟨e.symm⟩
  have hNoWrap : ∀ (α : Fin n) (a : Fin (m α)) (β : Fin n) (b : Fin (m β)),
      Nonempty (arTransObj k (Sfam α a).obj ≅ (Sfam β b).obj) →
      α = β ∧ (b : ℕ) = (a : ℕ) + 1 := by
    intro α a β b ⟨e⟩
    have he' : Nonempty ((iterateRegTau.{u, v, w} (a + 1) (S α)).obj ≅ (Sfam β b).obj) :=
      ⟨eqToIso (iterateRegTau_step_iso (S α) a).symm ≪≫ e⟩
    by_cases hαβ : α = β
    · subst hαβ
      have ha_pos : 0 < regularSimplePeriod.{u, v, w} (hS α) :=
        regularSimplePeriod_pos.{u, v, w} (hS α)
      have ha_lt : (a : ℕ) < regularSimplePeriod.{u, v, w} (hS α) - 1 := a.isLt
      have ha1 : (a : ℕ) + 1 < regularSimplePeriod.{u, v, w} (hS α) := by omega
      have hb : (b : ℕ) < regularSimplePeriod.{u, v, w} (hS α) :=
        Nat.lt_of_lt_of_le b.2 (Nat.sub_le _ _)
      exact ⟨rfl, ((iterate_arTransObj_iso_iff_lt_period.{u, v, w} (hS α) ha1 hb).mp he').symm⟩
    · exfalso
      rcases he' with ⟨e'⟩
      by_cases hle : (a : ℕ) + 1 ≤ b
      · have hsub : Nonempty ((iterateRegTau.{u, v, w} (a + 1) (S α)).obj ≅
            (iterateRegTau.{u, v, w} (a + 1) (iterateRegTau.{u, v, w} (b - (a +
              1)) (S β))).obj) := by
          refine ⟨e' ≪≫ eqToIso ?_⟩
          change (arTransObj k)^[b] (S β).obj =
            (arTransObj k)^[a + 1] ((arTransObj k)^[b - (a + 1)] (S β).obj)
          rw [← iterate_add_apply, Nat.add_sub_cancel' hle]
        obtain ⟨ec⟩ := nonempty_iso_iterateRegTau_add_cancel.{u, v, w} (hS α)
          (iterateRegTau_isRegularSimple.{u, v, w} (hS β) (b - (a + 1))) (a + 1) hsub
        exact hDisj β α (Ne.symm hαβ) (b - (a + 1)) ⟨ec.symm⟩
      · have hlt : (b : ℕ) ≤ (a : ℕ) + 1 := Nat.le_of_not_ge hle
        have hsub : Nonempty ((iterateRegTau.{u, v, w} b
            (iterateRegTau.{u, v, w} (a + 1 - b) (S α))).obj ≅
            (iterateRegTau.{u, v, w} b (S β)).obj) := by
          refine ⟨eqToIso ?_ ≪≫ e'⟩
          change (arTransObj k)^[b] ((arTransObj k)^[a + 1 - b] (S α).obj) =
            (arTransObj k)^[a + 1] (S α).obj
          rw [← iterate_add_apply, Nat.add_sub_cancel' hlt]
        obtain ⟨ec⟩ := nonempty_iso_iterateRegTau_add_cancel.{u, v, w}
          (iterateRegTau_isRegularSimple.{u, v, w} (hS α) (a + 1 - b)) (hS β) b hsub
        exact hDisj α β hαβ (a + 1 - b) ⟨ec⟩
  have hle := linearIndependent_radical_and_regularSimples.{u, v, w} m Sfam hSfam hStep
    hOrbitDisj hNoWrap
  change 1 + ∑ i : Fin n, (regularSimplePeriod.{u, v, w} (hS i) - 1) ≤ Fintype.card Q - 1 at hle
  omega

/-- Over an algebraically closed field `k`, there exist finitely many pairwise `τ`-orbit-disjoint
non-homogeneous regular simples (`2 ≤ regularSimplePeriod`) covering every non-homogeneous regular
simple up to `τ`-iteration and isomorphism. -/
theorem exists_finite_nonhomogeneous_regularSimple_orbits (k : Type (max u v w)) [Field k]
    [IsAlgClosed k] (Q : Type v) [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [IsEuclideanQuiver Q] :
    ∃ (n : ℕ) (S : Fin n → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
      (hS : ∀ i, isRegularSimple k (pathAlgebra k Q) (S i)),
      (∀ i, 2 ≤ regularSimplePeriod.{u, v, w} (hS i)) ∧
      (∀ i j, i ≠ j → ∀ t : ℕ, ¬ Nonempty ((arTransObj k)^[t] (S i).obj ≅ (S j).obj)) ∧
      ∀ ⦃T : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory⦄
        (hT : isRegularSimple k (pathAlgebra k Q) T), 2 ≤ regularSimplePeriod.{u, v, w} hT →
        ∃ (i : Fin n) (t : ℕ), Nonempty ((arTransObj k)^[t] (S i).obj ≅ T.obj) := by
  classical
  let HasFam (m : ℕ) : Prop :=
    ∃ (S : Fin m → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory)
      (hS : ∀ i, isRegularSimple k (pathAlgebra k Q) (S i)),
      (∀ i, 2 ≤ regularSimplePeriod.{u, v, w} (hS i)) ∧
      ∀ i j, i ≠ j → ∀ t : ℕ, ¬ Nonempty ((arTransObj k)^[t] (S i).obj ≅ (S j).obj)
  have hBound : ∀ m, HasFam m → m ≤ Fintype.card Q := by
    rintro m ⟨S, hS, hge2, hdisj⟩
    have hsum := sum_regularSimplePeriod_sub_one_le_card_sub_two.{u, v, w} S hS hdisj
    have hle : m ≤ ∑ i : Fin m, (regularSimplePeriod.{u, v, w} (hS i) - 1) := by
      have : ∀ i : Fin m, 1 ≤ regularSimplePeriod.{u, v, w} (hS i) - 1 := fun i ↦ by
        have := hge2 i; omega
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ this i
    omega
  let s := (Finset.range (Fintype.card Q + 1)).filter HasFam
  have hs0 : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  have hs_ne : s.Nonempty := ⟨0, hs0⟩
  let n := s.max' hs_ne
  have hn_mem : n ∈ s := Finset.max'_mem s hs_ne
  obtain ⟨S, hS, hge2, hdisj⟩ := (Finset.mem_filter.mp hn_mem).2
  refine ⟨n, S, hS, hge2, hdisj, fun T hT hT2 ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hnone' : ∀ (i : Fin n) (t : ℕ), ¬ Nonempty ((arTransObj k)^[t] T.obj ≅ (S i).obj) := by
    intro i t ⟨e⟩
    let rT := regularSimplePeriod.{u, v, w} hT
    have hrT := regularSimplePeriod_pos.{u, v, w} hT
    let tm := t % rT
    have htm_lt : tm < rT := Nat.mod_lt t hrT
    obtain ⟨em⟩ := mod_iterateRegTau_iso.{u, v, w} hT t
    have hstep1 : Nonempty ((arTransObj k)^[rT - tm] (S i).obj ≅
        (arTransObj k)^[rT - tm] ((iterateRegTau.{u, v, w} tm T).obj)) := by
      obtain ⟨es⟩ := nonempty_iso_iterateRegTau_step.{u, v, w} (hS i)
        (iterateRegTau_isRegularSimple.{u, v, w} hT tm) (rT - tm) ⟨e.symm ≪≫ em⟩
      exact ⟨es⟩
    obtain ⟨erT⟩ := nonempty_iso_iterate_regularSimplePeriod.{u, v, w} hT
    have hcyc : (arTransObj k)^[rT - tm] ((iterateRegTau.{u, v, w} tm T).obj) =
        (arTransObj k)^[rT] T.obj := by
      change (arTransObj k)^[rT - tm] ((arTransObj k)^[tm] T.obj) = (arTransObj k)^[rT] T.obj
      rw [← iterate_add_apply, Nat.sub_add_cancel (le_of_lt htm_lt)]
    exact (hnone i (rT - tm)).false (hstep1.some ≪≫ eqToIso hcyc ≪≫ erT)
  let S' : Fin (n + 1) → (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory :=
    Fin.snoc S T
  have hS' : ∀ i : Fin (n + 1), isRegularSimple k (pathAlgebra k Q) (S' i) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa [S', Fin.snoc_last] using hT
    | cast j => simpa [S', Fin.snoc_castSucc] using hS j
  have hper_eq : ∀ {A B : (ModuleCat.finDimProp k (pathAlgebra k Q)).FullSubcategory}
      (hA : isRegularSimple k (pathAlgebra k Q) A) (hB : isRegularSimple k (pathAlgebra k Q) B),
      A = B → regularSimplePeriod.{u, v, w} hA = regularSimplePeriod.{u, v, w} hB := by
    rintro A _ hA hB rfl; rfl
  have hge2' : ∀ i, 2 ≤ regularSimplePeriod.{u, v, w} (hS' i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [hper_eq (hS' (Fin.last n)) hT (by simp [S'])]
      exact hT2
    | cast j =>
      rw [hper_eq (hS' j.castSucc) (hS j) (by simp [S'])]
      exact hge2 j
  have hdisj' : ∀ i j, i ≠ j →
    ∀ t : ℕ, ¬ Nonempty ((arTransObj k)^[t] (S' i).obj ≅ (S' j).obj) := by
    intro i j hij t
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j' => simpa [S'] using hnone' j' t
    | cast i' =>
      induction j using Fin.lastCases with
      | last => simpa [S'] using hnone i' t
      | cast j' =>
        have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
        simpa [S'] using hdisj i' j' hne t
  have hfam1 : HasFam (n + 1) := ⟨S', hS', hge2', hdisj'⟩
  have hbound1 := hBound (n + 1) hfam1
  have hn1_mem : n + 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfam1⟩
  have hle1 : n + 1 ≤ n := Finset.le_max' s (n + 1) hn1_mem
  omega

end PeriodicityAndRankBound

end PaperLib.RepresentationTheory.Quiver
