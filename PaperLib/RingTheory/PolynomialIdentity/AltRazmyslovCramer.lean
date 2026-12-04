/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PolynomialIdentity.RazmyslovCentral
public import TauCeti.Algebra.CentralSimple.Degree

import PaperLib.RingTheory.PolynomialIdentity.PosnerOrder
import Mathlib.Algebra.Central.Matrix
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.CentralSimple.Wedderburn

/-!
# Alternating Razmyslov Central Polynomials and the Cramer Identity

This module constructs the $n^2$-alternating multilinear Razmyslov central polynomial obtained by
substituting the $n^2$-th Capelli polynomial into the distinguished linear slot of Razmyslov's
central polynomial, proves its centrality, lower-rank vanishing, and nonvanishing on matrix rings,
central simple algebras, and prime $\mathrm{PI}$-rings, and establishes the $(n^2+1)$-alternating
Cramer identity on every ring satisfying all multilinear integer identities of $M_n(\mathbb{Z})$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `AltRazmyslovRestVar`, `AltRazmyslovVar`, `altRazmyslovCentralPoly`, `altRazmyslovEval`,
  `altRazmyslovCenterIdeal`, `SatisfiesMatrixMultilinearIdentities`

## Main results

* `mapRingHom_altRazmyslovCentralPoly`, `lift_altRazmyslovCentralPoly`, `map_altRazmyslovEval`,
  `isMultilinearOn_altRazmyslovCentralPoly`, `altRazmyslovEval_perm`,
  `altRazmyslovEval_eq_zero_of_eq`, `altRazmyslovEval_update_add`,
  `altRazmyslovEval_update_center_mul`, `altRazmyslovEval_update_smul`
* `altRazmyslovEval_mem_center_matrix`, `exists_altRazmyslovEval_eq_smul_one`,
  `satisfiesPoly_altRazmyslovCentralPoly_matrix_of_lt`,
  `isCentralPoly_altRazmyslovCentralPoly_matrix`, `satisfiesPoly_altRazmyslovCentralPoly_of_deg_lt`,
  `isCentralPoly_altRazmyslovCentralPoly_of_isSimpleRing`,
  `altRazmyslovCenterIdeal_le_razmyslovCenterIdeal`, `altRazmyslovCenterIdeal_ne_bot_of_isPrimeRing`
* `satisfiesMatrixMultilinearIdentities_of_isPrimeRing`,
  `satisfiesMatrixMultilinearIdentities_baseChange`,
  `satisfiesMatrixMultilinearIdentities_of_surjective`,
  `satisfiesPoly_of_satisfiesMatrixMultilinearIdentities`,
  `satisfiesPoly_capelli_of_satisfiesMatrixMultilinearIdentities`,
  `razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities`,
  `altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities`,
  `altRazmyslov_cramer_matrix`, `altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities`

## References

* M. Artin, *On Azumaya algebras and finite dimensional representations of rings*, J. Algebra 11
  (1969), 532–563. DOI: `10.1016/0021-8693(69)90091-x`.
* Yu. P. Razmyslov, *On a problem of Kaplansky*, Math. USSR-Izv. 7 (1973), 479–496.
  DOI: `10.1070/im1973v007n03abeh001952`.
* L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics, vol. 84,
  Academic Press, New York, 1980, Chapter 1, §1.4.
  DOI: `10.1016/s0079-8169(08)x6032-5`.
* A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra 89 (1984),
  375–396, §3. DOI: `10.1016/0021-8693(84)90224-2`.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001, §13.7.
  DOI: `10.1090/gsm/030`.
-/

public section

open scoped TensorProduct

namespace PaperLib.RingTheory.PolynomialIdentity

/-! ### 1. The `n ^ 2`-Alternating Multilinear Razmyslov Central Polynomial -/

section AltRazmyslovDef

/-- The non-distinguished variable alphabet of `RazmyslovVar n`. -/
abbrev AltRazmyslovRestVar (n : ℕ) : Type :=
  (Fin (n ^ 2 - 1) × Bool) ⊕ Fin (n ^ 2 - 1)

/-- The finite variable alphabet for the `n ^ 2`-alternating multilinear Razmyslov central
polynomial: `n ^ 2` alternating slots, `n ^ 2 - 1` Capelli inner slots, and the remaining
Razmyslov variables. -/
abbrev AltRazmyslovVar (n : ℕ) : Type :=
  (Fin (n ^ 2) ⊕ Fin (n ^ 2 - 1)) ⊕ AltRazmyslovRestVar n

private lemma sq_sub_one_add_one {n : ℕ} (hn : n ≠ 0) : n ^ 2 - 1 + 1 = n ^ 2 :=
  Nat.sub_add_cancel (Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn))

private def capelliInlMap {n : ℕ} (hn : n ≠ 0) :
    Fin (n ^ 2 - 1 + 1) ⊕ Fin (n ^ 2 - 1) → AltRazmyslovVar n
  | Sum.inl k => Sum.inl (Sum.inl (finCongr (sq_sub_one_add_one hn) k))
  | Sum.inr j => Sum.inl (Sum.inr j)

private lemma capelliInlMap_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (capelliInlMap hn) := fun a b hab ↦ by
  cases a with
  | inl i => cases b with
    | inl j => exact congrArg Sum.inl ((finCongr (sq_sub_one_add_one hn)).injective
      (Sum.inl.inj (Sum.inl.inj hab)))
    | inr _ => simp [capelliInlMap] at hab
  | inr i => cases b with
    | inl _ => simp [capelliInlMap] at hab
    | inr j => exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj hab))

private noncomputable def altRazmyslovSubst (R : Type*) [CommRing R] {n : ℕ} (hn : n ≠ 0) :
    RazmyslovVar n → FreeAlgebra R (AltRazmyslovVar n)
  | none => FreeAlgebra.rename (capelliInlMap hn) (capelliFreePoly R (n ^ 2 - 1))
  | some r => FreeAlgebra.ι R (Sum.inr r)

/-- The `n ^ 2`-alternating multilinear Razmyslov central polynomial obtained by substituting
`capelliFreePoly R (n ^ 2 - 1)` into the distinguished linear slot of `razmyslovCentralPoly R n`
(and `0` for `n = 0`). -/
noncomputable def altRazmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra R (AltRazmyslovVar n) :=
  if hn : n = 0 then 0
  else FreeAlgebra.lift R (altRazmyslovSubst R hn) (razmyslovCentralPoly R n)

/-- At `n = 0`, `altRazmyslovCentralPoly R 0 = 0`. -/
@[simp]
theorem altRazmyslovCentralPoly_zero (R : Type*) [CommRing R] :
    altRazmyslovCentralPoly R 0 = 0 := by simp [altRazmyslovCentralPoly]

/-- Direct evaluation of the `n ^ 2`-alternating multilinear Razmyslov central polynomial in a
ring `A`. -/
noncomputable def altRazmyslovEval {A : Type*} [Ring A] (n : ℕ)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) : A :=
  if hn : n = 0 then 0
  else FreeAlgebra.lift ℤ
    (Option.elim' (capelliEval (n ^ 2 - 1) (x ∘ finCongr (sq_sub_one_add_one hn)) y) w)
    (razmyslovCentralPoly ℤ n)

/-- Definitional expansion of `altRazmyslovEval` for `n ≠ 0`. -/
theorem altRazmyslovEval_def {A : Type*} [Ring A] {n : ℕ} (hn : n ≠ 0)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n x y w = FreeAlgebra.lift ℤ
      (Option.elim'
        (capelliEval (n ^ 2 - 1)
          (x ∘ finCongr (Nat.sub_add_cancel (Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn)))) y) w)
      (razmyslovCentralPoly ℤ n) := by
  simp [altRazmyslovEval, hn]

/-- At `n = 0`, `altRazmyslovEval 0 x y w = 0`. -/
@[simp]
theorem altRazmyslovEval_zero {A : Type*} [Ring A]
    (x : Fin 0 → A) (y : Fin 0 → A) (w : AltRazmyslovRestVar 0 → A) :
    altRazmyslovEval 0 x y w = 0 := by simp [altRazmyslovEval]

private lemma mapRingHom_capelliFreePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) : FreeAlgebra.mapRingHom φ (capelliFreePoly R m) = capelliFreePoly S m := by
  simp only [capelliFreePoly_def, map_sum, map_zsmul, map_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 2
  · rw [map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by
      simp [map_mul, FreeAlgebra.mapRingHom_ι]))
  · exact FreeAlgebra.mapRingHom_ι φ _

private lemma mapRingHom_rename {R S X Y : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (e : X → Y) (f : FreeAlgebra R X) :
    FreeAlgebra.mapRingHom φ (FreeAlgebra.rename e f) =
      FreeAlgebra.rename e (FreeAlgebra.mapRingHom φ f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [FreeAlgebra.mapRingHom_algebraMap]
  | grade1 x => simp [FreeAlgebra.mapRingHom_ι]
  | add _ _ iha ihb => simp [map_add, iha, ihb]
  | mul _ _ iha ihb => simp [map_mul, iha, ihb]

private lemma mapRingHom_lift {R S X Y : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (v : X → FreeAlgebra R Y) (f : FreeAlgebra R X) :
    FreeAlgebra.mapRingHom φ (FreeAlgebra.lift R v f) =
      FreeAlgebra.lift S (fun x ↦ FreeAlgebra.mapRingHom φ (v x))
        (FreeAlgebra.mapRingHom φ f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [FreeAlgebra.mapRingHom_algebraMap]
  | grade1 x => simp [FreeAlgebra.mapRingHom_ι]
  | add _ _ iha ihb => simp [map_add, iha, ihb]
  | mul _ _ iha ihb => simp [map_mul, iha, ihb]

/-- `altRazmyslovCentralPoly` is compatible with coefficient base-ring change. -/
theorem mapRingHom_altRazmyslovCentralPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) :
    FreeAlgebra.mapRingHom φ (altRazmyslovCentralPoly R n) = altRazmyslovCentralPoly S n := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [altRazmyslovCentralPoly, hn, ↓reduceDIte]
    rw [mapRingHom_lift, mapRingHom_razmyslovCentralPoly]
    have hsub : (fun x ↦ FreeAlgebra.mapRingHom φ (altRazmyslovSubst R hn x)) =
        altRazmyslovSubst S hn := funext fun x ↦ by
      cases x with
      | none => simp [altRazmyslovSubst, mapRingHom_rename, mapRingHom_capelliFreePoly]
      | some r => simp [altRazmyslovSubst, FreeAlgebra.mapRingHom_ι]
    rw [hsub]

private lemma lift_mapRingHom_algebraMap {R S A X : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (v : X → A) (f : FreeAlgebra R X) :
    FreeAlgebra.lift S v (FreeAlgebra.mapRingHom (algebraMap R S) f) = FreeAlgebra.lift R v f := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    simp only [FreeAlgebra.mapRingHom_algebraMap, AlgHom.commutes]
    exact (IsScalarTower.algebraMap_apply R S A r).symm
  | grade1 _ => simp
  | add _ _ iha ihb => simp [map_add, iha, ihb]
  | mul _ _ iha ihb => simp [map_mul, iha, ihb]

private lemma lift_mapRingHom_int {R A X : Type*} [CommRing R] [Ring A] [Algebra R A]
    (v : X → A) (f : FreeAlgebra ℤ X) :
    FreeAlgebra.lift R v (FreeAlgebra.mapRingHom (Int.castRingHom R) f) =
      FreeAlgebra.lift ℤ v f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [eq_intCast]
  | grade1 _ => simp
  | add _ _ iha ihb => simp [map_add, iha, ihb]
  | mul _ _ iha ihb => simp [map_mul, iha, ihb]

private lemma ringHom_map_lift_int {A B X : Type*} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (v : X → A) (f : FreeAlgebra ℤ X) :
    φ (FreeAlgebra.lift ℤ v f) = FreeAlgebra.lift ℤ (φ ∘ v) f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 _ => simp
  | add _ _ iha ihb => simp [map_add, iha, ihb]
  | mul _ _ iha ihb => simp [map_mul, iha, ihb]

/-- Lifting `altRazmyslovCentralPoly R n` along `v` computes `altRazmyslovEval`. -/
@[simp]
theorem lift_altRazmyslovCentralPoly {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (n : ℕ)
    (v : AltRazmyslovVar n → A) :
    FreeAlgebra.lift R v (altRazmyslovCentralPoly R n) =
      altRazmyslovEval n (fun i ↦ v (Sum.inl (Sum.inl i))) (fun j ↦ v (Sum.inl (Sum.inr j)))
        (fun r ↦ v (Sum.inr r)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [← mapRingHom_altRazmyslovCentralPoly (Int.castRingHom R) n, lift_mapRingHom_int]
    simp only [altRazmyslovCentralPoly, altRazmyslovEval, hn, ↓reduceDIte, ← AlgHom.comp_apply]
    have hcomp : (FreeAlgebra.lift ℤ v).comp (FreeAlgebra.lift ℤ (altRazmyslovSubst ℤ hn)) =
        FreeAlgebra.lift ℤ
          (Option.elim' (capelliEval (n ^ 2 - 1)
              ((fun i ↦ v (Sum.inl (Sum.inl i))) ∘ finCongr (sq_sub_one_add_one hn))
              (fun j ↦ v (Sum.inl (Sum.inr j))))
            (fun r ↦ v (Sum.inr r))) := by
      apply FreeAlgebra.hom_ext; ext x; cases x with
      | none =>
        simp [altRazmyslovSubst, FreeAlgebra.lift_rename_apply, lift_capelliFreePoly]; rfl
      | some r => simp [altRazmyslovSubst]
    rw [hcomp]

/-- Mapping `altRazmyslovEval` along any ring homomorphism commutes with evaluation. -/
theorem map_altRazmyslovEval {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (n : ℕ)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    φ (altRazmyslovEval n x y w) = altRazmyslovEval n (φ ∘ x) (φ ∘ y) (φ ∘ w) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hcap : φ (capelliEval (n ^ 2 - 1) (x ∘ finCongr (sq_sub_one_add_one hn)) y) =
        capelliEval (n ^ 2 - 1) ((φ ∘ x) ∘ finCongr (sq_sub_one_add_one hn)) (φ ∘ y) := by
      have h1 := ringHom_map_lift_int φ (Sum.elim (x ∘ finCongr (sq_sub_one_add_one hn)) y)
        (capelliFreePoly ℤ (n ^ 2 - 1))
      simpa [lift_capelliFreePoly, Function.comp_def] using h1
    simp only [altRazmyslovEval, hn, ↓reduceDIte]
    rw [ringHom_map_lift_int]
    have hf : φ ∘ Option.elim'
        (capelliEval (n ^ 2 - 1) (x ∘ finCongr (sq_sub_one_add_one hn)) y) w =
        Option.elim' (capelliEval (n ^ 2 - 1) ((φ ∘ x) ∘ finCongr (sq_sub_one_add_one hn)) (φ ∘ y))
          (φ ∘ w) := funext fun t ↦ by cases t with | none => simp [hcap] | some r => rfl
    rw [hf]

private lemma freeAlgebra_eq_sum_wordCoeff {R X : Type*} [CommSemiring R] (f : FreeAlgebra R X) :
    f = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι R)).prod := by
  let _ : DecidableEq X := Classical.decEq X
  refine FreeAlgebra.ext fun u ↦ ?_; rw [FreeAlgebra.wordCoeff_sum]
  by_cases hm : u ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  · rw [Finset.sum_eq_single u (fun w _ hwu ↦ by
      simp [show u.toList ≠ w.toList from fun h ↦ hwu (FreeMonoid.ext h).symm])
      (fun h ↦ absurd hm h)]; simp
  · rw [show FreeAlgebra.wordCoeff f u = 0 by simpa [FreeAlgebra.wordCoeff_def] using hm]; symm
    exact Finset.sum_eq_zero fun w hw ↦ by
      simp [show u.toList ≠ w.toList from fun h ↦ hm ((FreeMonoid.ext h) ▸ hw)]

private lemma exists_split_of_varDegree_eq_one {Y : Type*} (w : FreeMonoid (Option Y))
    (hw : FreeMonoid.varDegree (none : Option Y) w = 1) :
    ∃ u v : List (Option Y), w.toList = u ++ none :: v ∧ none ∉ u ∧ none ∉ v := by
  let _ : DecidableEq (Option Y) := Classical.decEq (Option Y)
  rw [FreeMonoid.varDegree_def] at hw
  suffices ∀ l : List (Option Y), l.count (none : Option Y) = 1 →
      ∃ u v : List (Option Y), l = u ++ none :: v ∧ none ∉ u ∧ none ∉ v from this w.toList hw
  intro l; induction l with
  | nil => simp
  | cons a t ih =>
    intro h; cases a with
    | none =>
      rw [List.count_cons_self] at h
      exact ⟨[], t, rfl, by simp, List.count_eq_zero.mp (by omega)⟩
    | some y =>
      rw [List.count_cons_of_ne (by simp)] at h
      obtain ⟨u, v, rfl, hu, hv⟩ := ih h
      exact ⟨some y :: u, v, rfl, by simp [hu], hv⟩

private lemma lift_list_prod_map_ι {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (v : X → A) (l : List X) :
    FreeAlgebra.lift R v ((l.map (FreeAlgebra.ι R)).prod) = (l.map v).prod := by
  induction l with | nil => simp | cons _ _ ih => simp [map_mul, ih]

private lemma list_map_option_elim_eq_of_notMem {Y A : Type*} (X Z : A) (v : Y → A)
    {l : List (Option Y)} (hl : none ∉ l) : l.map (Option.elim' X v) = l.map (Option.elim' Z v) :=
  List.map_congr_left fun a ha ↦ by cases a with | none => exact absurd ha hl | some _ => rfl

private lemma lift_option_elim_add_of_isLinearIn {R Y A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y))
    (X₁ X₂ : A) (v : Y → A) :
    FreeAlgebra.lift R (Option.elim' (X₁ + X₂) v) f =
      FreeAlgebra.lift R (Option.elim' X₁ v) f + FreeAlgebra.lift R (Option.elim' X₂ v) f := by
  conv_lhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  conv_rhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨u, v', hwl, hu, hv'⟩ := exists_split_of_varDegree_eq_one w
    (hf w (by simpa [FreeAlgebra.wordCoeff_def] using hw))
  rw [map_smul, map_smul, map_smul, ← smul_add, lift_list_prod_map_ι, lift_list_prod_map_ι,
    lift_list_prod_map_ι, hwl]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, Option.elim'_none]
  rw [list_map_option_elim_eq_of_notMem (X₁ + X₂) X₁ v hu,
    list_map_option_elim_eq_of_notMem (X₁ + X₂) X₁ v hv',
    list_map_option_elim_eq_of_notMem X₂ X₁ v hu,
    list_map_option_elim_eq_of_notMem X₂ X₁ v hv']
  congr 1; simp [mul_add, add_mul]

private lemma lift_option_elim_center_mul_of_isLinearIn {R Y A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y))
    {c : A} (hc : c ∈ Subring.center A) (X : A) (v : Y → A) :
    FreeAlgebra.lift R (Option.elim' (c * X) v) f =
      c * FreeAlgebra.lift R (Option.elim' X v) f := by
  conv_lhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  conv_rhs => rw [freeAlgebra_eq_sum_wordCoeff f]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨u, v', hwl, hu, hv'⟩ := exists_split_of_varDegree_eq_one w
    (hf w (by simpa [FreeAlgebra.wordCoeff_def] using hw))
  rw [map_smul, map_smul, lift_list_prod_map_ι, lift_list_prod_map_ι, hwl]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, Option.elim'_none]
  rw [list_map_option_elim_eq_of_notMem (c * X) X v hu,
    list_map_option_elim_eq_of_notMem (c * X) X v hv', mul_smul_comm]
  congr 1
  set U := (u.map (Option.elim' X v)).prod; set V := (v'.map (Option.elim' X v)).prod
  calc U * (c * X * V) = (U * c) * (X * V) := by simp [mul_assoc]
    _ = (c * U) * (X * V) := by rw [Subring.mem_center_iff.mp hc U]
    _ = c * (U * (X * V)) := by simp [mul_assoc]

private lemma lift_option_elim_smul_of_isLinearIn {R Y A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y))
    (c : R) (X : A) (v : Y → A) :
    FreeAlgebra.lift R (Option.elim' (c • X) v) f =
      c • FreeAlgebra.lift R (Option.elim' X v) f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact lift_option_elim_center_mul_of_isLinearIn hf
    (Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes c a).symm) X v

private lemma lift_option_elim_finset_sum_of_isLinearIn {R Y A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] {f : FreeAlgebra R (Option Y)} (hf : f.IsLinearIn (none : Option Y))
    (s : Finset ι) (g : ι → A) (v : Y → A) :
    FreeAlgebra.lift R (Option.elim' (∑ i ∈ s, g i) v) f =
      ∑ i ∈ s, FreeAlgebra.lift R (Option.elim' (g i) v) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (lift_option_elim_center_mul_of_isLinearIn hf (Subring.zero_mem _) (0 : A) v).trans
      (zero_mul _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lift_option_elim_add_of_isLinearIn hf, ih]

private lemma isLinearIn_razmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    (razmyslovCentralPoly R n).IsLinearIn (none : RazmyslovVar n) := by
  rw [razmyslovCentralPoly_def]
  exact isLinearIn_razmyslovTransform (razmyslovPrePoly R n)

/-- Permuting the `x`-arguments in `altRazmyslovEval` scales by `Equiv.Perm.sign τ`. -/
theorem altRazmyslovEval_perm {A : Type*} [Ring A] {n : ℕ}
    (τ : Equiv.Perm (Fin (n ^ 2))) (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A)
    (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n (x ∘ τ) y w = (Equiv.Perm.sign τ : ℤ) • altRazmyslovEval n x y w := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [altRazmyslovEval, hn, ↓reduceDIte]
    let e := finCongr (sq_sub_one_add_one hn)
    let τ' : Equiv.Perm (Fin (n ^ 2 - 1 + 1)) := e.trans (τ.trans e.symm)
    have hcomp : (x ∘ τ) ∘ e = (x ∘ e) ∘ τ' := by funext k; simp [τ', Function.comp_def]
    have hsign : Equiv.Perm.sign τ' = Equiv.Perm.sign τ := by simp [τ']
    rw [hcomp, capelliEval_perm, hsign]
    exact lift_option_elim_smul_of_isLinearIn (R := ℤ) (isLinearIn_razmyslovCentralPoly ℤ n) _ _ _

/-- `altRazmyslovEval` vanishes whenever two distinct `x`-arguments are equal. -/
theorem altRazmyslovEval_eq_zero_of_eq {A : Type*} [Ring A] {n : ℕ}
    {x : Fin (n ^ 2) → A} {i j : Fin (n ^ 2)} (hij : i ≠ j) (hxy : x i = x j)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n x y w = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [altRazmyslovEval, hn, ↓reduceDIte]
    let e := finCongr (sq_sub_one_add_one hn)
    have hcap : capelliEval (n ^ 2 - 1) (x ∘ e) y = 0 :=
      capelliEval_eq_zero_of_eq (i := e.symm i) (j := e.symm j)
        (fun h ↦ hij (e.symm.injective h)) (by simpa [Function.comp_def] using hxy) y
    rw [hcap]
    simpa using lift_option_elim_smul_of_isLinearIn (R := ℤ)
      (isLinearIn_razmyslovCentralPoly ℤ n) (0 : ℤ) (0 : A) w

/-- Additivity of `altRazmyslovEval` in each `x`-coordinate. -/
theorem altRazmyslovEval_update_add {A : Type*} [Ring A] {n : ℕ}
    (x : Fin (n ^ 2) → A) (i : Fin (n ^ 2)) (a b : A)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n (Function.update x i (a + b)) y w =
      altRazmyslovEval n (Function.update x i a) y w +
        altRazmyslovEval n (Function.update x i b) y w := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [altRazmyslovEval, hn, ↓reduceDIte]
    let e := finCongr (sq_sub_one_add_one hn)
    have hupd : ∀ u : A, Function.update x i u ∘ e = Function.update (x ∘ e) (e.symm i) u :=
      fun u ↦ by
        funext k; by_cases hk : k = e.symm i
        · subst hk; simp
        · simp [hk, show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]
    rw [hupd, hupd, hupd, capelliEval_update_add,
      lift_option_elim_add_of_isLinearIn (isLinearIn_razmyslovCentralPoly ℤ n)]

/-- Central-element homogeneity of `altRazmyslovEval` in each `x`-coordinate. -/
theorem altRazmyslovEval_update_center_mul {A : Type*} [Ring A] {n : ℕ}
    (x : Fin (n ^ 2) → A) (i : Fin (n ^ 2)) {c : A} (hc : c ∈ Subring.center A) (a : A)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n (Function.update x i (c * a)) y w =
      c * altRazmyslovEval n (Function.update x i a) y w := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [altRazmyslovEval, hn, ↓reduceDIte]
    let e := finCongr (sq_sub_one_add_one hn)
    have hupd : ∀ u : A, Function.update x i u ∘ e = Function.update (x ∘ e) (e.symm i) u :=
      fun u ↦ by
        funext k; by_cases hk : k = e.symm i
        · subst hk; simp
        · simp [hk, show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]
    have hsmul : capelliEval (n ^ 2 - 1) (Function.update (x ∘ e) (e.symm i) (c * a)) y =
        c * capelliEval (n ^ 2 - 1) (Function.update (x ∘ e) (e.symm i) a) y :=
      capelliEval_update_smul (R := Subring.center A) (x ∘ e) (e.symm i) ⟨c, hc⟩ a y
    rw [hupd, hupd, hsmul,
      lift_option_elim_center_mul_of_isLinearIn (isLinearIn_razmyslovCentralPoly ℤ n) hc]

/-- Scalar homogeneity of `altRazmyslovEval` in each `x`-coordinate. -/
theorem altRazmyslovEval_update_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (x : Fin (n ^ 2) → A) (i : Fin (n ^ 2)) (r : R) (a : A)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n (Function.update x i (r • a)) y w =
      r • altRazmyslovEval n (Function.update x i a) y w := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact altRazmyslovEval_update_center_mul x i
    (Subring.mem_center_iff.mpr fun z ↦ (Algebra.commutes r z).symm) a y w

private lemma nodup_of_forall_mem_of_length_eq {α : Type*} [Fintype α]
    {L : List α} (hmem : ∀ t : α, t ∈ L) (hlen : L.length = Fintype.card α) : L.Nodup := by
  classical
  have hfs : L.toFinset = Finset.univ := by ext t; simp [hmem t]
  have hdedup_len : L.dedup.length = L.length := by
    rw [← List.card_toFinset, hfs, Finset.card_univ, hlen]
  exact (List.Sublist.eq_of_length (List.dedup_sublist L) hdedup_len) ▸ List.nodup_dedup L

private lemma isMultilinearOn_capelliFreePoly (R : Type*) [CommRing R] (m : ℕ) :
    FreeAlgebra.IsMultilinearOn Finset.univ (capelliFreePoly R m) := by
  let _ : DecidableEq (Fin (m + 1) ⊕ Fin m) := Classical.decEq _
  intro w hw
  have hflat : ∀ (r : ℕ) (f g : Fin r → Fin (m + 1) ⊕ Fin m),
      ((List.ofFn fun i : Fin r ↦ [f i, g i]).flatten.map (FreeAlgebra.ι R)).prod =
        (List.ofFn fun i : Fin r ↦ FreeAlgebra.ι R (f i) * FreeAlgebra.ι R (g i)).prod := by
    intro r; induction r with
    | zero => intro _ _; simp
    | succ r ih =>
      intro f g
      rw [List.ofFn_succ, List.flatten_cons, List.map_append, List.prod_append,
        List.ofFn_succ, List.prod_cons]
      have htail := ih (f ∘ Fin.succ) (g ∘ Fin.succ)
      simp only [Function.comp_apply] at htail
      rw [htail]; simp [mul_assoc]
  have hprod : ∀ σ : Equiv.Perm (Fin (m + 1)),
      (List.ofFn fun i : Fin m ↦
        FreeAlgebra.ι R (Sum.inl (σ i.castSucc)) * FreeAlgebra.ι R (Sum.inr i)).prod *
        FreeAlgebra.ι R (Sum.inl (σ (Fin.last m))) =
      ((FreeMonoid.ofList ((List.ofFn fun i : Fin m ↦
        [Sum.inl (σ i.castSucc), Sum.inr i]).flatten ++ [Sum.inl (σ (Fin.last m))])).toList.map
          (FreeAlgebra.ι R)).prod := fun σ ↦ by
    change _ = (((List.ofFn fun i : Fin m ↦
      [Sum.inl (σ i.castSucc), Sum.inr i]).flatten ++ [Sum.inl (σ (Fin.last m))]).map
        (FreeAlgebra.ι R)).prod
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]; congr 1
    exact (hflat m (fun i ↦ Sum.inl (σ i.castSucc)) (fun i ↦ Sum.inr i)).symm
  have hex : ∃ σ : Equiv.Perm (Fin (m + 1)),
      w = FreeMonoid.ofList ((List.ofFn fun i : Fin m ↦
        [Sum.inl (σ i.castSucc), Sum.inr i]).flatten ++ [Sum.inl (σ (Fin.last m))]) := by
    by_contra hno; push Not at hno; apply hw
    rw [capelliFreePoly_def, FreeAlgebra.wordCoeff_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul R, FreeAlgebra.wordCoeff_smul, hprod σ]
    have hne := hno σ
    generalize FreeMonoid.ofList ((List.ofFn fun i : Fin m ↦
      [Sum.inl (σ i.castSucc), Sum.inr i]).flatten ++ [Sum.inl (σ (Fin.last m))]) = l at hne ⊢
    simp [show w.toList ≠ l.toList from fun h ↦ hne (FreeMonoid.ext h)]
  obtain ⟨σ, rfl⟩ := hex
  set L := (List.ofFn fun i : Fin m ↦
    [Sum.inl (σ i.castSucc), Sum.inr i]).flatten ++ [Sum.inl (σ (Fin.last m))]
  have hlen : L.length = Fintype.card (Fin (m + 1) ⊕ Fin m) := by
    have hf : ∀ (r : ℕ) (f g : Fin r → Fin (m + 1) ⊕ Fin m),
        (List.ofFn fun i : Fin r ↦ [f i, g i]).flatten.length = 2 * r := by
      intro r; induction r with | zero => intro _ _; simp | succ r ih => intro f g; simp [ih]; omega
    simp only [L, List.length_append, List.length_singleton, hf, Fintype.card_sum, Fintype.card_fin]
    omega
  have hmem : ∀ t : Fin (m + 1) ⊕ Fin m, t ∈ L := fun t ↦ by
    cases t with
    | inl a =>
      obtain ⟨k, rfl⟩ : ∃ k, σ k = a := ⟨σ.symm a, by simp⟩
      refine Fin.lastCases (by simp [L]) (fun i ↦ ?_) k
      simp only [L, List.mem_append, List.mem_flatten, List.mem_ofFn]
      exact Or.inl ⟨[Sum.inl (σ i.castSucc), Sum.inr i], ⟨i, rfl⟩, by simp⟩
    | inr j =>
      simp only [L, List.mem_append, List.mem_flatten, List.mem_ofFn]
      exact Or.inl ⟨[Sum.inl (σ j.castSucc), Sum.inr j], ⟨j, rfl⟩, by simp⟩
  exact ⟨nodup_of_forall_mem_of_length_eq hmem hlen,
    fun t ↦ ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ hmem t⟩⟩

/-- `altRazmyslovCentralPoly R n` is multilinear on `Finset.univ : Finset (AltRazmyslovVar n)`. -/
theorem isMultilinearOn_altRazmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra.IsMultilinearOn Finset.univ (altRazmyslovCentralPoly R n) := by
  let _ : DecidableEq (AltRazmyslovVar n) := Classical.decEq _
  by_cases hn : n = 0
  · subst hn; intro w hw; simp at hw
  · simp only [altRazmyslovCentralPoly, hn, ↓reduceDIte]
    have hg := isMultilinearOn_razmyslovCentralPoly R n
    have hcap := isMultilinearOn_capelliFreePoly R (n ^ 2 - 1)
    rw [freeAlgebra_eq_sum_wordCoeff (razmyslovCentralPoly R n), map_sum]
    intro w hw
    have hex : ∃ u ∈
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (razmyslovCentralPoly R n)).coeff.support,
        FreeAlgebra.wordCoeff (FreeAlgebra.lift R (altRazmyslovSubst R hn)
          (FreeAlgebra.wordCoeff (razmyslovCentralPoly R n) u •
            (u.toList.map (FreeAlgebra.ι R)).prod)) w ≠ 0 := by
      by_contra hno; push Not at hno; apply hw
      rw [FreeAlgebra.wordCoeff_sum]; exact Finset.sum_eq_zero fun u hu ↦ by simpa using hno u hu
    obtain ⟨u, hu_supp, hu_ne⟩ := hex
    have hu_nz : FreeAlgebra.wordCoeff (razmyslovCentralPoly R n) u ≠ 0 := by
      simpa [FreeAlgebra.wordCoeff_def] using hu_supp
    obtain ⟨hu_nd, hu_mem⟩ := hg u hu_nz
    obtain ⟨u₁, u₂, hul, hu₁, hu₂⟩ := exists_split_of_varDegree_eq_one u
      (isLinearIn_razmyslovCentralPoly R n u hu_nz)
    have hmap_some : ∀ l : List (RazmyslovVar n), none ∉ l →
        ∃ l' : List (AltRazmyslovRestVar n), l = l'.map some ∧
          FreeAlgebra.lift R (altRazmyslovSubst R hn) ((l.map (FreeAlgebra.ι R)).prod) =
            ((l'.map Sum.inr).map (FreeAlgebra.ι R)).prod := fun l ↦ by
      induction l with
      | nil => intro _; exact ⟨[], rfl, by simp⟩
      | cons a t ih =>
        intro hl; cases a with
        | none => exact absurd (by simp) hl
        | some r =>
          obtain ⟨t', rfl, ht'⟩ := ih fun h ↦ hl (by simp [h])
          refine ⟨r :: t', rfl, ?_⟩
          simp only [List.map_cons, List.prod_cons, map_mul, FreeAlgebra.lift_ι_apply,
            altRazmyslovSubst]; rw [ht']
    obtain ⟨r₁, hr₁, hprod₁⟩ := hmap_some u₁ hu₁
    obtain ⟨r₂, hr₂, hprod₂⟩ := hmap_some u₂ hu₂
    have hterm : FreeAlgebra.lift R (altRazmyslovSubst R hn)
        ((u.toList.map (FreeAlgebra.ι R)).prod) =
        ((r₁.map Sum.inr).map (FreeAlgebra.ι R)).prod *
          FreeAlgebra.rename (capelliInlMap hn) (capelliFreePoly R (n ^ 2 - 1)) *
          ((r₂.map Sum.inr).map (FreeAlgebra.ι R)).prod := by
      rw [hul, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        map_mul, map_mul, hprod₁, hprod₂, FreeAlgebra.lift_ι_apply, altRazmyslovSubst, mul_assoc]
    rw [map_smul, hterm, freeAlgebra_eq_sum_wordCoeff (capelliFreePoly R (n ^ 2 - 1)), map_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.smul_sum] at hu_ne
    have hexv : ∃ v ∈
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (capelliFreePoly R (n ^ 2 - 1))).coeff.support,
        w = FreeMonoid.ofList ((r₁.map Sum.inr) ++ (v.toList.map (capelliInlMap hn)) ++
          (r₂.map Sum.inr)) := by
      by_contra hno; push Not at hno; apply hu_ne
      rw [FreeAlgebra.wordCoeff_sum]; refine Finset.sum_eq_zero fun v hv ↦ ?_
      let l := FreeMonoid.ofList ((r₁.map Sum.inr) ++ (v.toList.map (capelliInlMap hn)) ++
        (r₂.map Sum.inr))
      have hren : FreeAlgebra.rename (capelliInlMap hn)
          (FreeAlgebra.wordCoeff (capelliFreePoly R (n ^ 2 - 1)) v •
            (v.toList.map (FreeAlgebra.ι R)).prod) =
          FreeAlgebra.wordCoeff (capelliFreePoly R (n ^ 2 - 1)) v •
            ((v.toList.map (capelliInlMap hn)).map (FreeAlgebra.ι R)).prod := by
        rw [map_smul]; congr 1
        induction v.toList with | nil => simp | cons _ _ ih => simp [map_mul, ih]
      have hterm_eq : FreeAlgebra.wordCoeff (razmyslovCentralPoly R n) u •
          (((r₁.map Sum.inr).map (FreeAlgebra.ι R)).prod *
            FreeAlgebra.rename (capelliInlMap hn)
              (FreeAlgebra.wordCoeff (capelliFreePoly R (n ^ 2 - 1)) v •
                (v.toList.map (FreeAlgebra.ι R)).prod) *
            ((r₂.map Sum.inr).map (FreeAlgebra.ι R)).prod) =
          (FreeAlgebra.wordCoeff (razmyslovCentralPoly R n) u *
            FreeAlgebra.wordCoeff (capelliFreePoly R (n ^ 2 - 1)) v) •
            (l.toList.map (FreeAlgebra.ι R)).prod := by
        rw [hren, mul_smul_comm, smul_mul_assoc, smul_smul]; congr 1
        change _ = (((r₁.map Sum.inr) ++ (v.toList.map (capelliInlMap hn)) ++
          (r₂.map Sum.inr)).map (FreeAlgebra.ι R)).prod
        rw [← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append]
      rw [hterm_eq]
      simp [show w.toList ≠ l.toList from fun h ↦ hno v hv (FreeMonoid.ext h)]
    obtain ⟨v, hv_supp, rfl⟩ := hexv
    obtain ⟨hv_nd, hv_mem⟩ := hcap v (by simpa [FreeAlgebra.wordCoeff_def] using hv_supp)
    have hr12_nd : (r₁ ++ r₂).Nodup := by
      rw [hul, hr₁, hr₂] at hu_nd
      have hsub : (r₁.map some ++ r₂.map some).Nodup := by
        have ⟨h1, h2, hd⟩ := List.nodup_append.mp hu_nd
        exact List.nodup_append.mpr ⟨h1, (List.nodup_cons.mp h2).2,
          fun x hx y hy ↦ hd x hx y (List.mem_cons_of_mem _ hy)⟩
      rw [← List.map_append] at hsub; exact hsub.of_map some
    have hnd : (r₁.map Sum.inr ++ v.toList.map (capelliInlMap hn) ++ r₂.map Sum.inr).Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨(List.nodup_append.mp hr12_nd).1.map Sum.inr_injective,
          hv_nd.map (capelliInlMap_injective hn), fun a ha b hb ↦ ?_⟩,
        (List.nodup_append.mp hr12_nd).2.1.map Sum.inr_injective, fun a ha b hb ↦ ?_⟩
      · rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
        cases k <;> simp [capelliInlMap]
      · rcases List.mem_map.mp hb with ⟨r, hr, rfl⟩
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_map.mp ha1 with ⟨r', hr', rfl⟩
          intro h; exact (List.nodup_append.mp hr12_nd).2.2 r' hr' r hr (Sum.inr.inj h)
        · rcases List.mem_map.mp ha2 with ⟨k, _, rfl⟩; cases k <;> simp [capelliInlMap]
    refine ⟨hnd, fun t ↦ ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ ?_⟩⟩
    cases t with
    | inl ab =>
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      cases ab with
      | inl i =>
        exact List.mem_map.mpr ⟨Sum.inl ((finCongr (sq_sub_one_add_one hn)).symm i),
          (hv_mem _).mpr (Finset.mem_univ _), by simp [capelliInlMap]⟩
      | inr j => exact List.mem_map.mpr ⟨Sum.inr j, (hv_mem _).mpr (Finset.mem_univ _), rfl⟩
    | inr r =>
      have hr : some r ∈ u.toList := (hu_mem (some r)).mpr (Finset.mem_univ _)
      rw [hul, hr₁, hr₂] at hr
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, List.mem_map,
        Option.some.injEq] at hr
      rcases hr with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr'))
      · exact List.mem_append_right _ (List.mem_map_of_mem hr')

/-- The constant term of `altRazmyslovCentralPoly R n` is `0`. -/
@[simp]
theorem wordCoeff_one_altRazmyslovCentralPoly (R : Type*) [CommRing R] (n : ℕ) :
    FreeAlgebra.wordCoeff (altRazmyslovCentralPoly R n) 1 = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · by_contra hne
    have hmem := (isMultilinearOn_altRazmyslovCentralPoly R n 1 hne).2
      (Sum.inl (Sum.inl ⟨0, Nat.one_le_pow 2 n (Nat.pos_of_ne_zero hn)⟩))
    simp at hmem

/-- **Centrality on matrix rings**: every evaluation of `altRazmyslovEval n` on
`Matrix (Fin n) (Fin n) R` lies in `Subalgebra.center R (Matrix (Fin n) (Fin n) R)`. -/
theorem altRazmyslovEval_mem_center_matrix {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n ^ 2) → Matrix (Fin n) (Fin n) R) (y : Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R)
    (w : AltRazmyslovRestVar n → Matrix (Fin n) (Fin n) R) :
    altRazmyslovEval n x y w ∈ Subalgebra.center R (Matrix (Fin n) (Fin n) R) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h := razmyslovCentralPoly_eval_mem_center (R := R) (n := n)
      (Option.elim' (capelliEval (n ^ 2 - 1) (x ∘ finCongr (sq_sub_one_add_one hn)) y) w)
    rw [← mapRingHom_razmyslovCentralPoly (Int.castRingHom R) n, lift_mapRingHom_int] at h
    simpa [altRazmyslovEval, hn] using h

/-- Every evaluation of `altRazmyslovEval n` on `Matrix (Fin n) (Fin n) R` is scalar. -/
theorem exists_altRazmyslovEval_eq_smul_one {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin (n ^ 2) → Matrix (Fin n) (Fin n) R) (y : Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R)
    (w : AltRazmyslovRestVar n → Matrix (Fin n) (Fin n) R) :
    ∃ c : R, altRazmyslovEval n x y w = c • 1 := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, by simp⟩
  · obtain ⟨c, hc⟩ := exists_razmyslovCentralPoly_eval_eq_smul_one (R := R) (n := n)
      (Option.elim' (capelliEval (n ^ 2 - 1) (x ∘ finCongr (sq_sub_one_add_one hn)) y) w)
    rw [← mapRingHom_razmyslovCentralPoly (Int.castRingHom R) n, lift_mapRingHom_int] at hc
    exact ⟨c, by simpa [altRazmyslovEval, hn] using hc⟩

/-- **Lower-rank vanishing on matrix rings**: `Matrix (Fin k) (Fin k) R` satisfies
`altRazmyslovCentralPoly R n` for every `k < n`. -/
theorem satisfiesPoly_altRazmyslovCentralPoly_matrix_of_lt (R : Type*) [CommRing R]
    {k n : ℕ} (hkn : k < n) :
    Algebra.SatisfiesPoly R (Matrix (Fin k) (Fin k) R) (altRazmyslovCentralPoly R n) := by
  intro v; have hn : n ≠ 0 := by omega
  rw [lift_altRazmyslovCentralPoly, altRazmyslovEval]; simp only [hn, ↓reduceDIte]
  rw [← lift_mapRingHom_int (R := R), mapRingHom_razmyslovCentralPoly]
  exact satisfiesPoly_razmyslovCentralPoly_matrix_of_lt R hkn _

private lemma capelliList_matrix_single_prod {R : Type*} [CommRing R] {n : ℕ} :
    ∀ (m : ℕ) (x : Fin (m + 1) → Fin n × Fin n) (y : Fin m → Fin n × Fin n),
      (List.ofFn fun i : Fin m ↦
        Matrix.single (x i.castSucc).1 (x i.castSucc).2 (1 : R) *
          Matrix.single (y i).1 (y i).2 1).prod *
        Matrix.single (x (Fin.last m)).1 (x (Fin.last m)).2 1 =
      if (∀ j : Fin m, (x j.castSucc).2 = (y j).1 ∧ (y j).2 = (x j.succ).1) then
        Matrix.single (x 0).1 (x (Fin.last m)).2 (1 : R)
      else 0
  | 0, x, y => by simp
  | m + 1, x, y => by
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, mul_assoc]
    have ih := capelliList_matrix_single_prod (R := R) m (x ∘ Fin.succ) (y ∘ Fin.succ)
    have hsplit : (∀ j : Fin (m + 1), (x j.castSucc).2 = (y j).1 ∧ (y j).2 = (x j.succ).1) ↔
        ((x 0).2 = (y 0).1 ∧ (y 0).2 = (x (Fin.succ 0)).1) ∧
          (∀ j : Fin m, ((x ∘ Fin.succ) j.castSucc).2 = ((y ∘ Fin.succ) j).1 ∧
            ((y ∘ Fin.succ) j).2 = ((x ∘ Fin.succ) j.succ).1) :=
      ⟨fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩, fun ⟨h0, hs⟩ j ↦ Fin.cases h0 hs j⟩
    change Matrix.single (x 0).1 (x 0).2 (1 : R) * (Matrix.single (y 0).1 (y 0).2 1 * _) = _
    by_cases h1 : (x 0).2 = (y 0).1
    · rw [← mul_assoc (Matrix.single (x 0).1 (x 0).2 (1 : R)), h1,
        Matrix.single_mul_single_same, one_mul]
      change Matrix.single (x 0).1 (y 0).2 (1 : R) *
          ((List.ofFn fun i : Fin m ↦ Matrix.single ((x ∘ Fin.succ) i.castSucc).1
              ((x ∘ Fin.succ) i.castSucc).2 (1 : R) *
              Matrix.single ((y ∘ Fin.succ) i).1 ((y ∘ Fin.succ) i).2 1).prod *
            Matrix.single ((x ∘ Fin.succ) (Fin.last m)).1
              ((x ∘ Fin.succ) (Fin.last m)).2 1) = _
      rw [ih]
      split_ifs with htail hfull
      · by_cases h2 : (y 0).2 = (x (Fin.succ 0)).1
        · dsimp only [Function.comp_apply]
          rw [h2, Matrix.single_mul_single_same, one_mul]; rfl
        · exfalso; exact h2 (hsplit.mp hfull).1.2
      · by_cases h2 : (y 0).2 = (x (Fin.succ 0)).1
        · exfalso; exact hfull (hsplit.mpr ⟨⟨h1, h2⟩, htail⟩)
        · dsimp only [Function.comp_apply]
          rw [Matrix.single_mul_single_of_ne _ _ _ _ h2]
      · exfalso; exact htail (hsplit.mp ‹_›).2
      · simp
    · rw [← mul_assoc (Matrix.single (x 0).1 (x 0).2 (1 : R)),
        Matrix.single_mul_single_of_ne _ _ _ _ h1, zero_mul]
      have hfalse : ¬ (∀ j : Fin (m + 1), (x j.castSucc).2 = (y j).1 ∧ (y j).2 = (x j.succ).1) :=
        fun hfull ↦ h1 (hsplit.mp hfull).1.1
      simp [hfalse]

private lemma exists_capelliEval_eq_single (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (a b : Fin n) :
    ∃ (x : Fin (n ^ 2 - 1 + 1) → Matrix (Fin n) (Fin n) R)
      (y : Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R),
      capelliEval (n ^ 2 - 1) x y = Matrix.single a b 1 := by
  classical
  let m := n ^ 2 - 1
  have hm : m + 1 = n ^ 2 := Nat.sub_add_cancel (Nat.one_le_pow 2 n hn)
  let e₀ : Fin (m + 1) ≃ Fin n × Fin n :=
    (finCongr hm).trans ((finCongr (sq n)).trans finProdFinEquiv.symm)
  by_cases hm0 : m = 0
  · have hn1 : n = 1 := by nlinarith
    subst hn1; cases Subsingleton.elim a 0; cases Subsingleton.elim b 0
    exact ⟨fun _ ↦ Matrix.single 0 0 1, Fin.elim0, by simp⟩
  · have hlast_ne : (0 : Fin (m + 1)) ≠ Fin.last m :=
      fun h ↦ hm0 (by simpa [Fin.ext_iff] using h.symm)
    let p₀ : Fin n × Fin n := (a, a)
    let p₁ : Fin n × Fin n := if a = b then (⟨(a.1 + 1) % n, Nat.mod_lt _ hn⟩, b) else (b, b)
    have hp_ne : p₀ ≠ p₁ := by
      by_cases hab : a = b
      · subst hab
        have hn2 : 2 ≤ n := by
          by_contra h; have hn1 : n = 1 := by omega
          exact hm0 (by simp [m, hn1])
        simp only [p₀, p₁, ↓reduceIte, ne_eq, Prod.mk.injEq, Fin.ext_iff, and_true]
        intro heq; rcases (show a.1 + 1 < n ∨ a.1 + 1 = n by omega) with h | h
        · rw [Nat.mod_eq_of_lt h] at heq; omega
        · rw [h, Nat.mod_self] at heq; omega
      · simp [p₀, p₁, hab]
    let e₁ : Fin (m + 1) ≃ Fin n × Fin n := (Equiv.swap 0 (e₀.symm p₀)).trans e₀
    have he₁0 : e₁ 0 = p₀ := by simp [e₁]
    let i₁ : Fin (m + 1) := e₁.symm p₁
    have hi₁0 : i₁ ≠ 0 := fun h ↦ hp_ne (by rw [← he₁0, ← h]; simp [i₁])
    let e : Fin (m + 1) ≃ Fin n × Fin n := (Equiv.swap (Fin.last m) i₁).trans e₁
    have he0 : e 0 = p₀ := by simp [e, Equiv.swap_apply_of_ne_of_ne hlast_ne hi₁0.symm, he₁0]
    have helast : e (Fin.last m) = p₁ := by simp [e, i₁]
    refine ⟨fun k ↦ Matrix.single (e k).1 (e k).2 1,
      fun j ↦ Matrix.single (e j.castSucc).2 (e j.succ).1 1, ?_⟩
    rw [capelliEval_def, Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq]
      have h1 := capelliList_matrix_single_prod (R := R) m (fun k ↦ e k)
        (fun j ↦ ((e j.castSucc).2, (e j.succ).1))
      dsimp only at h1; rw [h1]; simp [he0, helast, p₀, p₁]; split_ifs <;> simp [*]
    · intro σ _ hσ1
      have hσ := capelliList_matrix_single_prod (R := R) m (fun k ↦ e (σ k))
        (fun j ↦ ((e j.castSucc).2, (e j.succ).1))
      dsimp only at hσ; rw [hσ]
      have hfalse : ¬ (∀ j : Fin m, (e (σ j.castSucc)).2 = (e j.castSucc).2 ∧
          (e j.succ).1 = (e (σ j.succ)).1) := fun hall ↦ hσ1 <| by
        have hmid : ∀ k : Fin (m + 1), k ≠ 0 → k ≠ Fin.last m → σ k = k := fun k hk0 hkm ↦ by
          have hk_lt : k.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h ↦ hkm (Fin.ext h))
          have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
          have hc := (hall ⟨k.1, hk_lt⟩).1; have hr := (hall ⟨k.1 - 1, by omega⟩).2
          rw [show (⟨k.1, hk_lt⟩ : Fin m).castSucc = k from Fin.ext rfl] at hc
          rw [show (⟨k.1 - 1, by omega⟩ : Fin m).succ = k from Fin.ext (by simp; omega)] at hr
          exact e.injective (Prod.ext hr.symm hc)
        have h0_mem : σ 0 = 0 ∨ σ 0 = Fin.last m := by
          by_contra h; push Not at h; exact h.1 (σ.injective (hmid (σ 0) h.1 h.2))
        rcases h0_mem with h0 | h0
        · have hlast : σ (Fin.last m) = Fin.last m := by
            by_contra hne; exact hne (σ.injective (hmid (σ (Fin.last m))
              (fun h ↦ hlast_ne.symm (σ.injective (h.trans h0.symm))) hne))
          ext t; by_cases ht0 : t = 0
          · subst ht0; exact congrArg Fin.val h0
          · by_cases htm : t = Fin.last m
            · subst htm; exact congrArg Fin.val hlast
            · exact congrArg Fin.val (hmid t ht0 htm)
        · have hlast : σ (Fin.last m) = 0 := by
            by_contra hne0
            exact (fun h ↦ hlast_ne (σ.injective (h0.trans h.symm)))
              (σ.injective (hmid (σ (Fin.last m)) hne0
                (fun h ↦ hlast_ne (σ.injective (h0.trans h.symm)))))
          have hcol := (hall ⟨0, Nat.pos_of_ne_zero hm0⟩).1
          rw [show (⟨0, Nat.pos_of_ne_zero hm0⟩ : Fin m).castSucc = 0 from Fin.ext rfl, h0] at hcol
          have hrow := (hall ⟨m - 1, by omega⟩).2
          rw [show (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m from Fin.ext (by simp; omega),
            hlast] at hrow
          exact absurd (Prod.ext hrow.symm hcol.symm) (by rw [he0, helast]; exact hp_ne)
      simp [hfalse]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma matrix_eq_sum_single {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M = ∑ p : Fin n × Fin n, M p.1 p.2 • Matrix.single p.1 p.2 (1 : R) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    have hne : ¬ (p.1 = i ∧ p.2 = j) := fun h ↦ hp (Prod.ext h.1 h.2)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Alternating Razmyslov central polynomial theorem for matrix rings**: over any nontrivial
commutative ring `R` and `n ≥ 1`, `altRazmyslovCentralPoly R n` is a central polynomial for
`Matrix (Fin n) (Fin n) R`. -/
theorem isCentralPoly_altRazmyslovCentralPoly_matrix (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    Algebra.IsCentralPoly R (Matrix (Fin n) (Fin n) R) (altRazmyslovCentralPoly R n) := by
  have hn0 : n ≠ 0 := by omega
  refine ⟨wordCoeff_one_altRazmyslovCentralPoly R n, fun v ↦ ?_, fun hsat ↦ ?_⟩
  · rw [lift_altRazmyslovCentralPoly]; exact altRazmyslovEval_mem_center_matrix _ _ _
  · refine (isCentralPoly_razmyslovCentralPoly_matrix R hn).2.2 fun v ↦ ?_
    have hv_eq : v = Option.elim' (v none) (v ∘ some) := by ext x; cases x <;> rfl
    rw [hv_eq, matrix_eq_sum_single (v none),
      lift_option_elim_finset_sum_of_isLinearIn (isLinearIn_razmyslovCentralPoly R n)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [lift_option_elim_smul_of_isLinearIn (isLinearIn_razmyslovCentralPoly R n)]
    obtain ⟨x', y', hcap⟩ := exists_capelliEval_eq_single R hn p.1 p.2
    let x₀ : Fin (n ^ 2) → Matrix (Fin n) (Fin n) R := x' ∘ (finCongr (sq_sub_one_add_one hn0)).symm
    let v' : AltRazmyslovVar n → Matrix (Fin n) (Fin n) R :=
      Sum.elim (Sum.elim x₀ y') (v ∘ some)
    have hv' : altRazmyslovEval n x₀ y' (v ∘ some) = 0 := by
      have h0 := hsat v'; rw [lift_altRazmyslovCentralPoly] at h0; exact h0
    have hlift : FreeAlgebra.lift R (Option.elim' (Matrix.single p.1 p.2 (1 : R)) (v ∘ some))
        (razmyslovCentralPoly R n) = altRazmyslovEval n x₀ y' (v ∘ some) := by
      rw [← mapRingHom_razmyslovCentralPoly (Int.castRingHom R) n, lift_mapRingHom_int,
        altRazmyslovEval]
      simp only [hn0, ↓reduceDIte]
      have hcomp : x₀ ∘ finCongr (sq_sub_one_add_one hn0) = x' := by funext k; simp [x₀]
      rw [hcomp, hcap]
    rw [hlift, hv', smul_zero]

private lemma rename_equivFin_eq_multilinearPoly {R X : Type*} [CommSemiring R] [Fintype X]
    {f : FreeAlgebra R X} (hf : FreeAlgebra.IsMultilinearOn Finset.univ f) :
    let e := Fintype.equivFin X
    FreeAlgebra.rename e f =
      FreeAlgebra.multilinearPoly R fun σ : Equiv.Perm (Fin (Fintype.card X)) ↦
        FreeAlgebra.wordCoeff f (FreeMonoid.ofList (List.ofFn (e.symm ∘ σ))) := by
  classical intro e; refine FreeAlgebra.ext fun w ↦ ?_
  by_cases hσ : ∃ σ : Equiv.Perm (Fin (Fintype.card X)), w = FreeMonoid.ofList (List.ofFn σ)
  · obtain ⟨σ, rfl⟩ := hσ; rw [FreeAlgebra.wordCoeff_multilinearPoly_ofFn]
    have hmap : FreeMonoid.ofList (List.ofFn (σ : Fin (Fintype.card X) → Fin (Fintype.card X))) =
        FreeMonoid.map e (FreeMonoid.ofList (List.ofFn (e.symm ∘ σ))) :=
      FreeMonoid.ext (by simp [List.map_ofFn, Function.comp_def])
    rw [hmap, FreeAlgebra.wordCoeff_rename_of_injective e.injective]
  · push Not at hσ; rw [FreeAlgebra.wordCoeff_multilinearPoly_eq_zero_of_forall_ne R _ hσ]
    rw [show w = FreeMonoid.map e (FreeMonoid.map e.symm w) from FreeMonoid.ext (by simp),
      FreeAlgebra.wordCoeff_rename_of_injective e.injective]
    by_contra hne; obtain ⟨hnd, hmem⟩ := hf _ hne
    have hnd_w : w.toList.Nodup := by simpa using hnd.map e.injective
    have hmem_w : ∀ i : Fin (Fintype.card X), i ∈ w.toList := fun i ↦ by
      simpa using List.mem_map_of_mem (f := e) ((hmem (e.symm i)).mpr (Finset.mem_univ _))
    have hlen : w.toList.length = Fintype.card X := by
      have hfs : w.toList.toFinset = Finset.univ := by ext i; simp [hmem_w i]
      rw [← List.toFinset_card_of_nodup hnd_w, hfs, Finset.card_univ, Fintype.card_fin]
    let g : Fin (Fintype.card X) → Fin (Fintype.card X) :=
      fun i ↦ w.toList.get (finCongr hlen.symm i)
    let σ : Equiv.Perm (Fin (Fintype.card X)) := Equiv.ofBijective g
      (Finite.injective_iff_bijective.mp fun i j hij ↦
        (finCongr hlen.symm).injective ((List.nodup_iff_injective_get.mp hnd_w) hij))
    refine hσ σ (FreeMonoid.ext (List.ext_get (by simp [hlen]) fun i hi _ ↦ ?_))
    simp only [List.get_eq_getElem, List.getElem_ofFn, σ, g]; rfl

private lemma satisfiesPoly_of_isMultilinearOn_transfer {R A B X : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [Fintype X] {f : FreeAlgebra R X}
    (hf : FreeAlgebra.IsMultilinearOn Finset.univ f)
    (htransfer : ∀ c : Equiv.Perm (Fin (Fintype.card X)) → R,
      Algebra.SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c) →
      Algebra.SatisfiesPoly R B (FreeAlgebra.multilinearPoly R c))
    (hsat : Algebra.SatisfiesPoly R A f) : Algebra.SatisfiesPoly R B f := fun v ↦ by
  let e := Fintype.equivFin X; have hren := rename_equivFin_eq_multilinearPoly hf
  have hsatB := htransfer _ (hren ▸ hsat.rename e)
  rw [← show FreeAlgebra.rename e.symm (FreeAlgebra.rename e f) = f by
    rw [FreeAlgebra.rename_rename]; simp, hren, FreeAlgebra.lift_rename_apply]
  exact hsatB (v ∘ e.symm)

/-- **Lower-degree vanishing on central simple algebras**. -/
theorem satisfiesPoly_altRazmyslovCentralPoly_of_deg_lt (Z S : Type*) [Field Z] [Ring S]
    [IsSimpleRing S] [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S]
    {n : ℕ} (h : TauCeti.Algebra.deg Z S < n) :
    Algebra.SatisfiesPoly Z S (altRazmyslovCentralPoly Z n) := by
  let L := AlgebraicClosure Z
  obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z L S
  have : Module.Flat Z L := Module.Flat.of_free
  have hLS := eSplit.satisfiesPoly_iff.mpr (satisfiesPoly_altRazmyslovCentralPoly_matrix_of_lt L h)
  exact (show Algebra.SatisfiesPoly Z (L ⊗[Z] S) (altRazmyslovCentralPoly Z n) from fun v ↦ by
    rw [← lift_mapRingHom_algebraMap (S := L), mapRingHom_altRazmyslovCentralPoly]; exact hLS v
  ).of_injective Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeRight_injective (algebraMap Z L).injective)

/-- **Alternating Razmyslov central polynomial theorem for central simple algebras**. -/
theorem isCentralPoly_altRazmyslovCentralPoly_of_isSimpleRing (Z S : Type*) [Field Z] [Ring S]
    [IsSimpleRing S] [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S]
    {n : ℕ} (h : TauCeti.Algebra.deg Z S = n) :
    Algebra.IsCentralPoly Z S (altRazmyslovCentralPoly Z n) := by
  let L := AlgebraicClosure Z; have hn : 1 ≤ n := h ▸ TauCeti.Algebra.deg_pos Z S
  obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z L S
  have : Module.Flat Z L := Module.Flat.of_free
  let φ := (eSplit.restrictScalars Z).toAlgHom.comp
    (Algebra.TensorProduct.includeRight : S →ₐ[Z] L ⊗[Z] S)
  have hinj : Function.Injective φ :=
    eSplit.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap Z L).injective)
  refine ⟨wordCoeff_one_altRazmyslovCentralPoly Z n, fun v ↦ ?_, fun hsat ↦ ?_⟩
  · rw [Subalgebra.mem_center_iff]; intro s; apply hinj; rw [map_mul, map_mul]
    have hφ : φ (FreeAlgebra.lift Z v (altRazmyslovCentralPoly Z n)) =
        FreeAlgebra.lift L (φ ∘ v) (altRazmyslovCentralPoly L n) := by
      have h1 : φ (FreeAlgebra.lift Z v (altRazmyslovCentralPoly Z n)) =
          FreeAlgebra.lift Z (φ ∘ v) (altRazmyslovCentralPoly Z n) := by
        rw [← AlgHom.comp_apply]; congr 1; apply FreeAlgebra.hom_ext; ext x; simp
      rw [h1, ← mapRingHom_altRazmyslovCentralPoly (algebraMap Z L), lift_mapRingHom_algebraMap]
    rw [hφ]; subst h
    exact (Subalgebra.mem_center_iff.mp
      ((isCentralPoly_altRazmyslovCentralPoly_matrix L hn).2.1 (φ ∘ v))) (φ s)
  · have hLS_Z := satisfiesPoly_of_isMultilinearOn_transfer (B := L ⊗[Z] S)
      (isMultilinearOn_altRazmyslovCentralPoly Z n) (fun _ h ↦ h.baseChange_of_multilinear L) hsat
    have hLS : Algebra.SatisfiesPoly L (L ⊗[Z] S) (altRazmyslovCentralPoly L n) := fun v ↦ by
      rw [← mapRingHom_altRazmyslovCentralPoly (algebraMap Z L), lift_mapRingHom_algebraMap]
      exact hLS_Z v
    have hmat := eSplit.satisfiesPoly_iff.mp hLS; subst h
    exact (isCentralPoly_altRazmyslovCentralPoly_matrix L hn).2.2 hmat

/-- The **alternating Razmyslov central ideal** of a ring `A` at degree `n` inside
`Subring.center A`. -/
noncomputable def altRazmyslovCenterIdeal (A : Type*) [Ring A] (n : ℕ) :
    Ideal (Subring.center A) :=
  Ideal.span {z : Subring.center A |
    ∃ (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A),
      altRazmyslovEval n x y w = z.1}

/-- Definitional expansion of `altRazmyslovCenterIdeal`. -/
theorem altRazmyslovCenterIdeal_def (A : Type*) [Ring A] (n : ℕ) :
    altRazmyslovCenterIdeal A n = Ideal.span {z : Subring.center A |
      ∃ (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A),
        altRazmyslovEval n x y w = z.1} := by
  unfold altRazmyslovCenterIdeal; rfl

/-- The alternating Razmyslov central ideal is contained in `razmyslovCenterIdeal`. -/
theorem altRazmyslovCenterIdeal_le_razmyslovCenterIdeal (A : Type*) [Ring A] (n : ℕ) :
    altRazmyslovCenterIdeal A n ≤ razmyslovCenterIdeal A n := by
  rw [altRazmyslovCenterIdeal_def, razmyslovCenterIdeal_def, Ideal.span_le]
  rintro z ⟨x, y, w, hz⟩
  by_cases hn : n = 0
  · subst hn; simp only [altRazmyslovEval_zero] at hz
    have hz0 : z = 0 := Subtype.ext hz.symm
    rw [hz0]; exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨Option.elim' (capelliEval (n ^ 2 - 1)
      (x ∘ finCongr (sq_sub_one_add_one hn)) y) w, by simpa [altRazmyslovEval, hn] using hz⟩

/-- For every prime `PI`-ring `A`, `altRazmyslovCenterIdeal A (Algebra.piDegree A)` is nonzero. -/
theorem altRazmyslovCenterIdeal_ne_bot_of_isPrimeRing (A : Type*) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    altRazmyslovCenterIdeal A (Algebra.piDegree A) ≠ ⊥ := by
  intro hbot
  let Q := IsPrimeRing.PosnerQuotient A; let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  have hpos := posner_classical_order_theorem (A := A)
  have _ : IsSimpleRing Q := hpos.1; have _ : Algebra.IsCentral ZQ Q := hpos.2.2.2.1
  have _ : FiniteDimensional ZQ Q := hpos.2.2.2.2.1
  have hcent := isCentralPoly_altRazmyslovCentralPoly_of_isSimpleRing ZQ Q hpos.2.2.2.2.2.2.2.1
  have halg_eq : (Ring.toIntAlgebra Q) = (inferInstance : Algebra ℤ Q) := Subsingleton.elim _ _
  have hsatA : Algebra.SatisfiesPoly ℤ A (altRazmyslovCentralPoly ℤ (Algebra.piDegree A)) :=
    fun v ↦ by
    let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
    have hmemQ : FreeAlgebra.lift ℤ (ι ∘ v) (altRazmyslovCentralPoly ℤ (Algebra.piDegree A)) ∈
        Subalgebra.center ZQ Q := by
      have hmem1 := hcent.2.1 (ι ∘ v)
      rw [← mapRingHom_altRazmyslovCentralPoly (Int.castRingHom ZQ), lift_mapRingHom_int,
        halg_eq] at hmem1; exact hmem1
    have hmemA : FreeAlgebra.lift ℤ v (altRazmyslovCentralPoly ℤ (Algebra.piDegree A)) ∈
        Subring.center A := by
      rw [Subring.mem_center_iff]; intro a
      apply IsPrimeRing.numeratorRingHom_centerNonZero_injective A
      rw [map_mul, map_mul, ringHom_map_lift_int]
      simpa [ι, halg_eq] using Subalgebra.mem_center_iff.mp hmemQ (ι a)
    have hz : (⟨FreeAlgebra.lift ℤ v (altRazmyslovCentralPoly ℤ (Algebra.piDegree A)), hmemA⟩ :
        Subring.center A) ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A) := by
      rw [altRazmyslovCenterIdeal_def]
      exact Ideal.subset_span ⟨_, _, _, (lift_altRazmyslovCentralPoly _ _).symm⟩
    rw [hbot, Ideal.mem_bot] at hz; exact congrArg Subtype.val hz
  have hsatQ_int := (satisfiesPoly_int_posnerQuotient_iff _).mpr hsatA
  exact hcent.2.2 fun v ↦ by
    rw [← mapRingHom_altRazmyslovCentralPoly (Int.castRingHom ZQ), lift_mapRingHom_int]
    simpa [halg_eq] using hsatQ_int v

end AltRazmyslovDef

/-! ### 2. Matrix Multilinear Identities and the `(n ^ 2 + 1)`-Alternating Cramer Identity -/

section MatrixIdentitiesAndCramer

/-- A ring `A` satisfies all multilinear integer polynomial identities of
`Matrix (Fin n) (Fin n) ℤ`. -/
def SatisfiesMatrixMultilinearIdentities (A : Type*) [Ring A] (n : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Equiv.Perm (Fin m) → ℤ),
    Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) ℤ) (FreeAlgebra.multilinearPoly ℤ c) →
    Algebra.SatisfiesPoly ℤ A (FreeAlgebra.multilinearPoly ℤ c)

/-- Definitional unfolding of `SatisfiesMatrixMultilinearIdentities`. -/
theorem satisfiesMatrixMultilinearIdentities_def (A : Type*) [Ring A] (n : ℕ) :
    SatisfiesMatrixMultilinearIdentities A n ↔
      ∀ (m : ℕ) (c : Equiv.Perm (Fin m) → ℤ),
        Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) ℤ) (FreeAlgebra.multilinearPoly ℤ c) →
        Algebra.SatisfiesPoly ℤ A (FreeAlgebra.multilinearPoly ℤ c) := Iff.rfl

private lemma satisfiesPoly_multilinearPoly_matrix_of_int {R : Type*} [CommRing R] {n m : ℕ}
    {c : Equiv.Perm (Fin m) → ℤ}
    (h : Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) ℤ) (FreeAlgebra.multilinearPoly ℤ c)) :
    Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) R) (FreeAlgebra.multilinearPoly ℤ c) := by
  intro v
  have hv : ∀ i : Fin m, v i = ∑ p : Fin n × Fin n, v i p.1 p.2 • Matrix.single p.1 p.2 (1 : R) :=
    fun i ↦ matrix_eq_sum_single (v i)
  rw [FreeAlgebra.lift_multilinearPoly]
  have haux : ∀ (r : ℕ) (g : Fin r → Fin m),
      (List.ofFn fun i : Fin r ↦ v (g i)).prod =
        ∑ f : Fin r → Fin n × Fin n, (∏ i : Fin r, v (g i) (f i).1 (f i).2) •
          (List.ofFn fun i : Fin r ↦ Matrix.single (f i).1 (f i).2 (1 : R)).prod := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro g
      rw [List.ofFn_succ, List.prod_cons, hv (g 0),
        show (List.ofFn fun i ↦ v (g i.succ)) = List.ofFn fun i ↦ v ((g ∘ Fin.succ) i) from rfl,
        ih (g ∘ Fin.succ), Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Fin n × Fin n) _ _ fun p ↦ ?_
      simp [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
  have hprod : ∀ σ : Equiv.Perm (Fin m),
      (List.ofFn fun i : Fin m ↦ v (σ i)).prod =
        ∑ f : Fin m → Fin n × Fin n, (∏ i : Fin m, v i (f i).1 (f i).2) •
          (List.ofFn fun i : Fin m ↦ Matrix.single (f (σ i)).1 (f (σ i)).2 (1 : R)).prod := by
    intro σ; rw [haux m σ]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)) _ _ fun f ↦ ?_
    have hp : (∏ i : Fin m, v (σ i) (f i).1 (f i).2) =
        ∏ i : Fin m, v i (f (σ.symm i)).1 (f (σ.symm i)).2 := by
      simpa using Equiv.prod_comp σ (fun i ↦ v i (f (σ.symm i)).1 (f (σ.symm i)).2)
    rw [hp]; congr 1
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp))
  simp_rw [hprod, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  let φ := (Int.castRingHom R).mapMatrix (m := Fin n)
  have hcast : ∀ σ : Equiv.Perm (Fin m),
      c σ • (∏ i : Fin m, v i (f i).1 (f i).2) •
        (List.ofFn fun i : Fin m ↦ Matrix.single (f (σ i)).1 (f (σ i)).2 (1 : R)).prod =
      (∏ i : Fin m, v i (f i).1 (f i).2) •
        φ (c σ • (List.ofFn fun i : Fin m ↦
          Matrix.single (f (σ i)).1 (f (σ i)).2 (1 : ℤ)).prod) := fun σ ↦ by
    rw [smul_comm, map_zsmul]; congr 2
    rw [map_list_prod, List.map_ofFn]
    exact (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by
      ext a b; simp [φ, RingHom.mapMatrix_apply, Matrix.single_apply]))).symm
  simp_rw [hcast, ← Finset.smul_sum, ← map_sum]
  have hz := h (fun i ↦ Matrix.single (f i).1 (f i).2 (1 : ℤ))
  rw [FreeAlgebra.lift_multilinearPoly] at hz
  rw [hz, map_zero, smul_zero]

/-- Every prime `PI`-ring `A` satisfies all multilinear integer identities of `M_n(ℤ)` at
`n = Algebra.piDegree A`. -/
theorem satisfiesMatrixMultilinearIdentities_of_isPrimeRing (A : Type*) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] :
    SatisfiesMatrixMultilinearIdentities A (Algebra.piDegree A) := by
  intro m c hmat
  let Q := IsPrimeRing.PosnerQuotient A
  let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  have hpos := posner_classical_order_theorem (A := A)
  have _ : IsSimpleRing Q := hpos.1
  have _ : Algebra.IsCentral ZQ Q := hpos.2.2.2.1
  have _ : FiniteDimensional ZQ Q := hpos.2.2.2.2.1
  let L := AlgebraicClosure ZQ
  have hdeg : TauCeti.Algebra.deg ZQ Q = Algebra.piDegree A := hpos.2.2.2.2.2.2.2.1
  obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed ZQ L Q
  have : Module.Flat ZQ L := Module.Flat.of_free
  have hmatL' : Algebra.SatisfiesPoly ℤ
      (Matrix (Fin (TauCeti.Algebra.deg ZQ Q)) (Fin (TauCeti.Algebra.deg ZQ Q)) L)
      (FreeAlgebra.multilinearPoly ℤ c) := hdeg ▸ satisfiesPoly_multilinearPoly_matrix_of_int hmat
  have hLQ : Algebra.SatisfiesPoly ℤ (L ⊗[ZQ] Q) (FreeAlgebra.multilinearPoly ℤ c) := fun v ↦ by
    apply eSplit.injective; rw [map_zero]
    change eSplit.toRingHom _ = 0
    rw [ringHom_map_lift_int]; exact hmatL' (eSplit.toRingHom ∘ v)
  have hQ : Algebra.SatisfiesPoly ℤ Q (FreeAlgebra.multilinearPoly ℤ c) := fun v ↦ by
    apply Algebra.TensorProduct.includeRight_injective (R := ZQ) (A := L) (B := Q)
      (algebraMap ZQ L).injective
    rw [map_zero]
    change (Algebra.TensorProduct.includeRight (R := ZQ) (A := L) (B := Q)).toRingHom _ = 0
    rw [ringHom_map_lift_int]; exact hLQ _
  exact (satisfiesPoly_int_posnerQuotient_iff _).mp (by
    have halg : (Ring.toIntAlgebra Q) = (inferInstance : Algebra ℤ Q) := Subsingleton.elim _ _
    simpa [halg] using hQ)

/-- `SatisfiesMatrixMultilinearIdentities` is preserved under commutative base change `S ⊗[R] A`. -/
theorem satisfiesMatrixMultilinearIdentities_baseChange {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] {n : ℕ}
    (hA : SatisfiesMatrixMultilinearIdentities A n) :
    SatisfiesMatrixMultilinearIdentities (S ⊗[R] A) n := by
  intro m c hmat
  have hR_c : Algebra.SatisfiesPoly R A (FreeAlgebra.multilinearPoly R (fun σ ↦ (c σ : R))) := by
    intro v; have h1 := hA m c hmat v; rw [FreeAlgebra.lift_multilinearPoly] at h1 ⊢
    simpa [Int.cast_smul_eq_zsmul] using h1
  intro v; have h1 := hR_c.baseChange_of_multilinear S v
  rw [FreeAlgebra.lift_multilinearPoly] at h1 ⊢; simpa [Int.cast_smul_eq_zsmul] using h1

/-- `SatisfiesMatrixMultilinearIdentities` is preserved along surjective ring homomorphisms. -/
theorem satisfiesMatrixMultilinearIdentities_of_surjective {A B : Type*} [Ring A] [Ring B]
    {n : ℕ} (φ : A →+* B) (hφ : Function.Surjective φ)
    (hA : SatisfiesMatrixMultilinearIdentities A n) :
    SatisfiesMatrixMultilinearIdentities B n := by
  intro m c hmat v
  choose u hu using fun i ↦ hφ (v i)
  have hmap := ringHom_map_lift_int φ u (FreeAlgebra.multilinearPoly ℤ c)
  rw [hA m c hmat u, map_zero, show φ ∘ u = v from funext hu] at hmap
  exact hmap.symm

/-- Transfer of any multilinear integer identity of `M_n(ℤ)` to a ring satisfying
`SatisfiesMatrixMultilinearIdentities A n`. -/
theorem satisfiesPoly_of_satisfiesMatrixMultilinearIdentities {X A : Type*} [Fintype X] [Ring A]
    {n : ℕ} (hA : SatisfiesMatrixMultilinearIdentities A n) {f : FreeAlgebra ℤ X}
    (hf : FreeAlgebra.IsMultilinearOn Finset.univ f)
    (hmat : Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) ℤ) f) :
    Algebra.SatisfiesPoly ℤ A f :=
  satisfiesPoly_of_isMultilinearOn_transfer hf (fun c hc ↦ hA _ c hc) hmat

/-- Every ring satisfying `SatisfiesMatrixMultilinearIdentities A n` satisfies the Capelli
identity `capelliFreePoly ℤ (n ^ 2)`. -/
theorem satisfiesPoly_capelli_of_satisfiesMatrixMultilinearIdentities {A : Type*} [Ring A]
    {n : ℕ} (hA : SatisfiesMatrixMultilinearIdentities A n) :
    Algebra.SatisfiesPoly ℤ A (capelliFreePoly ℤ (n ^ 2)) :=
  satisfiesPoly_of_satisfiesMatrixMultilinearIdentities hA
    (isMultilinearOn_capelliFreePoly ℤ (n ^ 2))
    ((capelli_matrix_vanishes_iff ℤ n (n ^ 2)).mpr le_rfl)

private lemma isMultilinearOn_rename_mul_ι {R X Y : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    {p : FreeAlgebra R X} (hp : FreeAlgebra.IsMultilinearOn Finset.univ p)
    (e : X → Y) (t₀ : Y) (he : Function.Injective e) (hne : ∀ z, e z ≠ t₀)
    (hcov : ∀ t : Y, t = t₀ ∨ ∃ z, e z = t) :
    FreeAlgebra.IsMultilinearOn Finset.univ (FreeAlgebra.rename e p * FreeAlgebra.ι R t₀) := by
  classical
  intro u hu
  rw [freeAlgebra_eq_sum_wordCoeff p, map_sum, Finset.sum_mul] at hu
  have hex : ∃ s ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff.support,
      u = FreeMonoid.ofList (s.toList.map e ++ [t₀]) := by
    by_contra hno; push Not at hno; apply hu
    rw [FreeAlgebra.wordCoeff_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
    let l := FreeMonoid.ofList (s.toList.map e ++ [t₀])
    have hren : FreeAlgebra.rename e (FreeAlgebra.wordCoeff p s •
        (s.toList.map (FreeAlgebra.ι R)).prod) * FreeAlgebra.ι R t₀ =
        FreeAlgebra.wordCoeff p s • (l.toList.map (FreeAlgebra.ι R)).prod := by
      rw [map_smul, smul_mul_assoc]; congr 1
      change FreeAlgebra.rename e ((s.toList.map (FreeAlgebra.ι R)).prod) * FreeAlgebra.ι R t₀ =
        ((s.toList.map e ++ [t₀]).map (FreeAlgebra.ι R)).prod
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      congr 1; induction s.toList with | nil => simp | cons _ _ ih => simp [map_mul, ih]
    rw [hren]
    simp [show u.toList ≠ l.toList from fun h ↦ hno s hs (FreeMonoid.ext h)]
  obtain ⟨s, hs, rfl⟩ := hex
  obtain ⟨hnd, hmem⟩ := hp s (by simpa [FreeAlgebra.wordCoeff_def] using hs)
  refine ⟨List.nodup_append.mpr ⟨hnd.map he, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩,
    fun t ↦ ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ ?_⟩⟩
  · rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; rw [List.mem_singleton.mp hy]; exact hne z
  · rcases hcov t with rfl | ⟨z, rfl⟩
    · simp
    · exact List.mem_append_left _ (List.mem_map_of_mem ((hmem z).mpr (Finset.mem_univ _)))

private lemma isMultilinearOn_ι_mul_rename {R X Y : Type*} [CommSemiring R] [Fintype X] [Fintype Y]
    {p : FreeAlgebra R X} (hp : FreeAlgebra.IsMultilinearOn Finset.univ p)
    (e : X → Y) (t₀ : Y) (he : Function.Injective e) (hne : ∀ z, e z ≠ t₀)
    (hcov : ∀ t : Y, t = t₀ ∨ ∃ z, e z = t) :
    FreeAlgebra.IsMultilinearOn Finset.univ (FreeAlgebra.ι R t₀ * FreeAlgebra.rename e p) := by
  classical
  intro u hu
  rw [freeAlgebra_eq_sum_wordCoeff p, map_sum, Finset.mul_sum] at hu
  have hex : ∃ s ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff.support,
      u = FreeMonoid.ofList (t₀ :: s.toList.map e) := by
    by_contra hno; push Not at hno; apply hu
    rw [FreeAlgebra.wordCoeff_sum]; refine Finset.sum_eq_zero fun s hs ↦ ?_
    let l := FreeMonoid.ofList (t₀ :: s.toList.map e)
    have hren : FreeAlgebra.ι R t₀ * FreeAlgebra.rename e (FreeAlgebra.wordCoeff p s •
        (s.toList.map (FreeAlgebra.ι R)).prod) =
        FreeAlgebra.wordCoeff p s • (l.toList.map (FreeAlgebra.ι R)).prod := by
      rw [map_smul, mul_smul_comm]; congr 1
      change FreeAlgebra.ι R t₀ * FreeAlgebra.rename e ((s.toList.map (FreeAlgebra.ι R)).prod) =
        ((t₀ :: s.toList.map e).map (FreeAlgebra.ι R)).prod
      rw [List.map_cons, List.prod_cons]
      congr 1; induction s.toList with | nil => simp | cons _ _ ih => simp [map_mul, ih]
    rw [hren]
    simp [show u.toList ≠ l.toList from fun h ↦ hno s hs (FreeMonoid.ext h)]
  obtain ⟨s, hs, rfl⟩ := hex
  obtain ⟨hnd, hmem⟩ := hp s (by simpa [FreeAlgebra.wordCoeff_def] using hs)
  refine ⟨List.nodup_cons.mpr ⟨fun h ↦ by rcases List.mem_map.mp h with ⟨z, _, hz⟩; exact hne z hz,
      hnd.map he⟩, fun t ↦ ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ ?_⟩⟩
  rcases hcov t with rfl | ⟨z, rfl⟩
  · simp
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((hmem z).mpr (Finset.mem_univ _)))

/-- Every evaluation of `razmyslovCentralPoly ℤ n` in a ring satisfying
`SatisfiesMatrixMultilinearIdentities A n` lies in `Subring.center A`. -/
theorem razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities {A : Type*}
    [Ring A] {n : ℕ} (hA : SatisfiesMatrixMultilinearIdentities A n) (v : RazmyslovVar n → A) :
    FreeAlgebra.lift ℤ v (razmyslovCentralPoly ℤ n) ∈ Subring.center A := by
  let g := FreeAlgebra.rename (some : RazmyslovVar n → Option (RazmyslovVar n))
    (razmyslovCentralPoly ℤ n)
  let comm : FreeAlgebra ℤ (Option (RazmyslovVar n)) :=
    g * FreeAlgebra.ι ℤ none - FreeAlgebra.ι ℤ none * g
  have hcov : ∀ t : Option (RazmyslovVar n), t = none ∨ ∃ z, some z = t :=
    fun t ↦ by cases t with | none => exact Or.inl rfl | some z => exact Or.inr ⟨z, rfl⟩
  have hml : FreeAlgebra.IsMultilinearOn Finset.univ comm := fun w hw ↦ by
    have h1 := isMultilinearOn_rename_mul_ι (isMultilinearOn_razmyslovCentralPoly ℤ n)
      some none (Option.some_injective _) (fun _ ↦ Option.some_ne_none _) hcov
    have h2 := isMultilinearOn_ι_mul_rename (isMultilinearOn_razmyslovCentralPoly ℤ n)
      some none (Option.some_injective _) (fun _ ↦ Option.some_ne_none _) hcov
    rw [show FreeAlgebra.wordCoeff comm w = FreeAlgebra.wordCoeff (g * FreeAlgebra.ι ℤ none) w -
        FreeAlgebra.wordCoeff (FreeAlgebra.ι ℤ none * g) w by
      simp [comm, FreeAlgebra.wordCoeff_sub]]
      at hw
    by_cases h10 : FreeAlgebra.wordCoeff (g * FreeAlgebra.ι ℤ none) w = 0
    · rw [h10, zero_sub, neg_ne_zero] at hw; exact h2 w hw
    · exact h1 w h10
  have hmat : Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) ℤ) comm := fun u ↦ by
    simp only [comm, g, map_sub, map_mul, FreeAlgebra.lift_rename_apply, FreeAlgebra.lift_ι_apply,
      sub_eq_zero]
    exact (Subalgebra.mem_center_iff.mp
      (razmyslovCentralPoly_eval_mem_center (u ∘ some)) (u none)).symm
  rw [Subring.mem_center_iff]; intro a
  have h0 := satisfiesPoly_of_satisfiesMatrixMultilinearIdentities hA hml hmat (Option.elim' a v)
  simp only [comm, g, map_sub, map_mul, FreeAlgebra.lift_rename_apply, FreeAlgebra.lift_ι_apply,
    Option.elim'_none, sub_eq_zero] at h0
  exact h0.symm

/-- Every evaluation of `altRazmyslovEval n` in a ring satisfying
`SatisfiesMatrixMultilinearIdentities A n` lies in `Subring.center A`. -/
theorem altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities {A : Type*} [Ring A]
    {n : ℕ} (hA : SatisfiesMatrixMultilinearIdentities A n)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n x y w ∈ Subring.center A := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [altRazmyslovEval]; simp only [hn, ↓reduceDIte]
    exact razmyslovCentralPoly_eval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _

/-- **The `(n ^ 2 + 1)`-alternating Cramer identity on matrix rings**: for any commutative ring
`R` and `n ≥ 1`,
`altRazmyslovEval n x y w * a = ∑ i, altRazmyslovEval n (Function.update x i a) y w * x i`. -/
theorem altRazmyslov_cramer_matrix {R : Type*} [CommRing R] {n : ℕ} (_hn : 1 ≤ n)
    (a : Matrix (Fin n) (Fin n) R) (x : Fin (n ^ 2) → Matrix (Fin n) (Fin n) R)
    (y : Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R)
    (w : AltRazmyslovRestVar n → Matrix (Fin n) (Fin n) R) :
    altRazmyslovEval n x y w * a =
      ∑ i : Fin (n ^ 2), altRazmyslovEval n (Function.update x i a) y w * x i := by
  let Δ : (Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R) → Matrix (Fin n) (Fin n) R := fun u ↦
    altRazmyslovEval n (u ∘ Fin.succ) y w * u 0 -
      ∑ i : Fin (n ^ 2), altRazmyslovEval n (Function.update (u ∘ Fin.succ) i (u 0)) y w * u i.succ
  have hΔ_zero_eq0 : ∀ (u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R) (j : Fin (n ^ 2)),
      u 0 = u j.succ → Δ u = 0 := fun u j hu0 ↦ by
    dsimp only [Δ]; rw [Finset.sum_eq_single j]
    · have hupd : Function.update (u ∘ Fin.succ) j (u 0) = u ∘ Fin.succ := by
        funext k; by_cases hk : k = j <;> simp [hk, hu0]
      rw [hupd, hu0, sub_self]
    · intro k _ hkj
      have heq : Function.update (u ∘ Fin.succ) k (u 0) k =
          Function.update (u ∘ Fin.succ) k (u 0) j := by simp [hkj.symm, hu0]
      rw [altRazmyslovEval_eq_zero_of_eq hkj heq, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hΔ_zero_of_eq : ∀ (u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R)
      {p q : Fin (n ^ 2 + 1)}, p ≠ q → u p = u q → Δ u = 0 := fun u p q hpq hu ↦ by
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
      · exact absurd rfl hpq
      · exact hΔ_zero_eq0 u j hu
    · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
      · exact hΔ_zero_eq0 u i hu.symm
      · have hij : i ≠ j := fun h ↦ hpq (congrArg Fin.succ h)
        dsimp only [Δ]
        rw [altRazmyslovEval_eq_zero_of_eq hij hu, zero_mul, zero_sub, neg_eq_zero]
        have hpair : ∑ k : Fin (n ^ 2),
            altRazmyslovEval n (Function.update (u ∘ Fin.succ) k (u 0)) y w * u k.succ =
            altRazmyslovEval n (Function.update (u ∘ Fin.succ) i (u 0)) y w * u i.succ +
              altRazmyslovEval n (Function.update (u ∘ Fin.succ) j (u 0)) y w * u j.succ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            ← add_assoc]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
              altRazmyslovEval n (Function.update (u ∘ Fin.succ) k (u 0)) y w * u k.succ = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
              have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              rw [altRazmyslovEval_eq_zero_of_eq hij (by simp [hki.symm, hkj.symm, hu]), zero_mul]
          rw [hrest, add_zero]
        rw [hpair, ← hu, ← add_mul]
        have hswap : Function.update (u ∘ Fin.succ) j (u 0) =
            Function.update (u ∘ Fin.succ) i (u 0) ∘ Equiv.swap i j := by
          funext k; by_cases hk1 : k = i
          · subst hk1; simp [hij, hij.symm, hu]
          · by_cases hk2 : k = j
            · subst hk2; simp
            · simp [hk1, hk2, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
        rw [hswap, altRazmyslovEval_perm, Equiv.Perm.sign_swap hij]; simp
  have hupd0 : ∀ (u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R) M,
      Function.update u 0 M ∘ Fin.succ = u ∘ Fin.succ := fun u M ↦ by
    funext i; simp [Fin.succ_ne_zero]
  have hupds : ∀ (u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R) (j : Fin (n ^ 2)) M,
      Function.update u j.succ M ∘ Fin.succ = Function.update (u ∘ Fin.succ) j M := fun u j M ↦ by
    funext i; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, (Fin.succ_injective _).ne hij]
  have hΔ_add : ∀ (u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R) (k : Fin (n ^ 2 + 1))
      (M₁ M₂ : Matrix (Fin n) (Fin n) R),
      Δ (Function.update u k (M₁ + M₂)) =
        Δ (Function.update u k M₁) + Δ (Function.update u k M₂) := by
    intro u k M₁ M₂; dsimp only [Δ]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simp_rw [hupd0, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        mul_add, altRazmyslovEval_update_add, add_mul, Finset.sum_add_distrib]; abel
    · simp_rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, hupds,
        altRazmyslovEval_update_add, add_mul]
      have hterm : ∀ i : Fin (n ^ 2),
          altRazmyslovEval n
            (Function.update (Function.update (u ∘ Fin.succ) j (M₁ + M₂)) i (u 0)) y w *
            Function.update u j.succ (M₁ + M₂) i.succ =
          altRazmyslovEval n (Function.update (Function.update (u ∘ Fin.succ) j M₁) i (u 0)) y w *
            Function.update u j.succ M₁ i.succ +
          altRazmyslovEval n (Function.update (Function.update (u ∘ Fin.succ) j M₂) i (u 0)) y w *
            Function.update u j.succ M₂ i.succ := fun i ↦ by
        have hi : ∀ M, Function.update u j.succ M i.succ = Function.update (u ∘ Fin.succ) j M i :=
          fun M ↦ congrFun (hupds u j M) i
        simp_rw [hi]
        by_cases hij : i = j
        · subst hij; simp [mul_add]
        · simp_rw [Function.update_comm (Ne.symm hij), Function.update_of_ne hij,
            altRazmyslovEval_update_add, add_mul]
      simp_rw [hterm, Finset.sum_add_distrib]; abel
  have hΔ_smul : ∀ (u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R) (k : Fin (n ^ 2 + 1))
      (r : R) (M : Matrix (Fin n) (Fin n) R),
      Δ (Function.update u k (r • M)) = r • Δ (Function.update u k M) := by
    intro u k r M; dsimp only [Δ]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · simp_rw [hupd0, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
        mul_smul_comm, altRazmyslovEval_update_smul, smul_mul_assoc, ← Finset.smul_sum, smul_sub]
    · simp_rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, hupds,
        altRazmyslovEval_update_smul, smul_mul_assoc, smul_sub]
      congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ∀ N, Function.update u j.succ N i.succ = Function.update (u ∘ Fin.succ) j N i :=
        fun N ↦ congrFun (hupds u j N) i
      simp_rw [hi]
      by_cases hij : i = j
      · subst hij; simp
      · simp_rw [Function.update_comm (Ne.symm hij), Function.update_of_ne hij,
          altRazmyslovEval_update_smul, smul_mul_assoc]
  have hbasis : ∀ (r : ℕ), r ≤ n ^ 2 + 1 →
      ∀ u : Fin (n ^ 2 + 1) → Matrix (Fin n) (Fin n) R,
      (∀ k : Fin (n ^ 2 + 1), r ≤ k.1 → ∃ p : Fin n × Fin n, u k = Matrix.single p.1 p.2 1) →
      Δ u = 0 := by
    intro r; induction r with
    | zero =>
      intro _ u hu
      choose f hf using fun k ↦ hu k (Nat.zero_le _)
      have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
        have hcard := Fintype.card_le_of_injective f hinj
        simp only [Fintype.card_prod, Fintype.card_fin] at hcard; rw [sq] at hcard; omega
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      obtain ⟨p, q, hfpq, hpq⟩ := hnotinj
      exact hΔ_zero_of_eq u hpq (by rw [hf p, hf q, hfpq])
    | succ r ih =>
      intro hr u hu
      let k₀ : Fin (n ^ 2 + 1) := ⟨r, by omega⟩
      rw [show u = Function.update u k₀ (u k₀) by funext k; simp, matrix_eq_sum_single (u k₀)]
      have hsum_Δ : ∀ s : Finset (Fin n × Fin n),
          Δ (Function.update u k₀ (∑ p ∈ s, (u k₀ p.1 p.2) • Matrix.single p.1 p.2 1)) = 0 := by
        intro s; induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty]; simpa using hΔ_smul u k₀ 0 0
        | @insert p s hp ihs =>
          rw [Finset.sum_insert hp, hΔ_add, ihs, add_zero, hΔ_smul]
          have hz : Δ (Function.update u k₀ (Matrix.single p.1 p.2 1)) = 0 :=
            ih (by omega) _ fun k hk ↦ by
              by_cases hkk : k = k₀
              · subst hkk; exact ⟨p, by simp⟩
              · have hne : k.1 ≠ r := fun h ↦ hkk (Fin.ext h)
                simpa [hkk] using hu k (by omega)
          rw [hz, smul_zero]
      exact hsum_Δ Finset.univ
  have h0 := hbasis (n ^ 2 + 1) le_rfl (Fin.cons a x) fun k hk ↦ absurd k.2 (by omega)
  have hcons : Fin.cons a x ∘ Fin.succ = x := by funext i; simp
  simpa [Δ, hcons, sub_eq_zero] using h0

/-- **The `(n ^ 2 + 1)`-alternating Cramer identity on general PI rings**: holds in every ring `A`
satisfying `SatisfiesMatrixMultilinearIdentities A n` (`n ≥ 1`). -/
theorem altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities {A : Type*} [Ring A] {n : ℕ}
    (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n) (a : A) (x : Fin (n ^ 2) → A)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    altRazmyslovEval n x y w * a =
      ∑ i : Fin (n ^ 2), altRazmyslovEval n (Function.update x i a) y w * x i := by
  let swapIdx (i : Fin (n ^ 2)) : AltRazmyslovVar n → Option (AltRazmyslovVar n)
    | Sum.inl (Sum.inl j) => if j = i then none else some (Sum.inl (Sum.inl j))
    | Sum.inl (Sum.inr j) => some (Sum.inl (Sum.inr j))
    | Sum.inr r => some (Sum.inr r)
  have hswap_inj : ∀ i : Fin (n ^ 2), Function.Injective (swapIdx i) := fun i a b hab ↦ by
    rcases a with (j | j) | r <;> rcases b with (j' | j') | r' <;>
      simp only [swapIdx] at hab <;> try (split_ifs at hab <;> simp_all)
    all_goals simp_all
  let cramerPoly : FreeAlgebra ℤ (Option (AltRazmyslovVar n)) :=
    FreeAlgebra.rename some (altRazmyslovCentralPoly ℤ n) * FreeAlgebra.ι ℤ none -
      ∑ i : Fin (n ^ 2),
        FreeAlgebra.rename (swapIdx i) (altRazmyslovCentralPoly ℤ n) *
          FreeAlgebra.ι ℤ (some (Sum.inl (Sum.inl i)))
  have hml : FreeAlgebra.IsMultilinearOn Finset.univ cramerPoly := fun u hu ↦ by
    rw [show FreeAlgebra.wordCoeff cramerPoly u =
        FreeAlgebra.wordCoeff (FreeAlgebra.rename some (altRazmyslovCentralPoly ℤ n) *
          FreeAlgebra.ι ℤ none) u -
        ∑ i : Fin (n ^ 2), FreeAlgebra.wordCoeff
          (FreeAlgebra.rename (swapIdx i) (altRazmyslovCentralPoly ℤ n) *
            FreeAlgebra.ι ℤ (some (Sum.inl (Sum.inl i)))) u by
      simp [cramerPoly, FreeAlgebra.wordCoeff_sub, FreeAlgebra.wordCoeff_sum]] at hu
    by_cases h0 : FreeAlgebra.wordCoeff (FreeAlgebra.rename some (altRazmyslovCentralPoly ℤ n) *
        FreeAlgebra.ι ℤ none) u = 0
    · rw [h0, zero_sub, neg_ne_zero] at hu
      have hex : ∃ i : Fin (n ^ 2), FreeAlgebra.wordCoeff
          (FreeAlgebra.rename (swapIdx i) (altRazmyslovCentralPoly ℤ n) *
            FreeAlgebra.ι ℤ (some (Sum.inl (Sum.inl i)))) u ≠ 0 := by
        by_contra hno; push Not at hno; exact hu (Finset.sum_eq_zero fun i _ ↦ hno i)
      obtain ⟨i, hi⟩ := hex
      refine isMultilinearOn_rename_mul_ι (isMultilinearOn_altRazmyslovCentralPoly ℤ n)
        (swapIdx i) (some (Sum.inl (Sum.inl i))) (hswap_inj i) ?_ ?_ u hi
      · rintro ((j | j) | r)
        · simp only [swapIdx]; split_ifs with hji <;> simp [hji]
        · simp [swapIdx]
        · simp [swapIdx]
      · rintro (_ | ((j | j) | r))
        · exact Or.inr ⟨Sum.inl (Sum.inl i), by simp [swapIdx]⟩
        · by_cases hji : j = i
          · exact Or.inl (by rw [hji])
          · exact Or.inr ⟨Sum.inl (Sum.inl j), by simp [swapIdx, hji]⟩
        · exact Or.inr ⟨Sum.inl (Sum.inr j), by simp [swapIdx]⟩
        · exact Or.inr ⟨Sum.inr r, by simp [swapIdx]⟩
    · exact isMultilinearOn_rename_mul_ι (isMultilinearOn_altRazmyslovCentralPoly ℤ n)
        some none (Option.some_injective _) (fun _ ↦ Option.some_ne_none _)
        (fun t ↦ by cases t with | none => exact Or.inl rfl | some z => exact Or.inr ⟨z, rfl⟩) u h0
  have hmat : Algebra.SatisfiesPoly ℤ (Matrix (Fin n) (Fin n) ℤ) cramerPoly := fun v ↦ by
    simp only [cramerPoly, map_sub, map_sum, map_mul, FreeAlgebra.lift_rename_apply,
      FreeAlgebra.lift_ι_apply, lift_altRazmyslovCentralPoly, sub_eq_zero]
    rw [altRazmyslov_cramer_matrix hn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; funext j; simp only [Function.comp_apply, swapIdx]
    by_cases hji : j = i <;> simp [hji]
  have h0 := satisfiesPoly_of_satisfiesMatrixMultilinearIdentities hA hml hmat
    (Option.elim' a (Sum.elim (Sum.elim x y) w))
  simp only [cramerPoly, map_sub, map_sum, map_mul, FreeAlgebra.lift_rename_apply,
    FreeAlgebra.lift_ι_apply, lift_altRazmyslovCentralPoly, Function.comp_apply,
    Option.elim'_none, Option.elim'_some, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h0
  rw [h0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; funext j; simp only [swapIdx]
  by_cases hji : j = i <;> simp [hji]

end MatrixIdentitiesAndCramer

/-! ### 3. Concrete Non-Degenerate Witnesses -/

example :
    Algebra.IsCentralPoly ℤ (Matrix (Fin 2) (Fin 2) ℤ) (altRazmyslovCentralPoly ℤ 2) ∧
      Algebra.IsCentralPoly (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))
        (altRazmyslovCentralPoly (ZMod 2) 2) ∧
      Algebra.SatisfiesPoly ℤ (Matrix (Fin 1) (Fin 1) ℤ) (altRazmyslovCentralPoly ℤ 2) :=
  ⟨isCentralPoly_altRazmyslovCentralPoly_matrix ℤ (by omega),
   isCentralPoly_altRazmyslovCentralPoly_matrix (ZMod 2) (by omega),
   satisfiesPoly_altRazmyslovCentralPoly_matrix_of_lt ℤ (by omega)⟩

end PaperLib.RingTheory.PolynomialIdentity
